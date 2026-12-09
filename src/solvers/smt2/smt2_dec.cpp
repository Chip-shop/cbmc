/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "smt2_dec.h"

#include <util/exception_utils.h>
#include <util/invariant.h>
#include <util/message.h>
#include <util/run.h>
#include <util/tempfile.h>

#include "smt2_dec_fds.h"
#include "smt2irep.h"
#include "smt2_tokenizer.h"

#include <algorithm>
#include <array>
#include <climits>
#include <cstdint>
#include <chrono>
#include <cerrno>
#include <cctype>
#include <cstring>
#include <fstream>
#include <new>
#include <optional>
#include <sstream>
#include <string_view>
#include <stdexcept>
#include <system_error>

// the live transport is Linux-only (pipe2, close_range)
#ifdef __linux__
#  include <csignal>
#  include <fcntl.h>
#  include <poll.h>
#  include <sys/syscall.h>
#  include <sys/types.h>
#  include <sys/wait.h>
#  include <unistd.h>
#endif

namespace
{
struct smt2_stream_failuret
{
  std::ios::iostate state;
  int file_error;
};

void check_smt2_stream(const std::ios &stream, int file_error = 0)
{
  if(!stream.good())
    throw smt2_stream_failuret{stream.rdstate(), file_error};
}

/// Keep the converter's stream and formatting while routing footer writes.
class smt2_footer_outputt
{
public:
  smt2_footer_outputt(std::ostream &out, std::streambuf &footer)
    : out(out), body(out.rdbuf(&footer))
  {
  }

  ~smt2_footer_outputt()
  {
    out.rdbuf(body);
  }

  smt2_footer_outputt(const smt2_footer_outputt &) = delete;
  smt2_footer_outputt &operator=(const smt2_footer_outputt &) = delete;

private:
  std::ostream &out;
  std::streambuf *const body;
};
} // namespace

std::string smt2_dect::decision_procedure_text() const
{
  // clang-format off
  return "SMT2 " + logic + (use_FPA_theory ? " (with FPA)" : "") + " using " +
    (solver==solvert::GENERIC?"Generic":
     solver==solvert::BITWUZLA?"Bitwuzla":
     solver==solvert::BOOLECTOR?"Boolector":
     solver==solvert::CPROVER_SMT2?"CPROVER SMT2":
     solver==solvert::CVC5?"CVC5":
     solver==solvert::MATHSAT?"MathSAT":
     solver==solvert::YICES?"Yices":
     solver==solvert::Z3?"Z3":
     "(unknown)");
  // clang-format on
}

/// Whether the start of the solver diagnostics \p path reports a failed
/// allocation.
static bool reports_out_of_memory(const std::string &path)
{
  char text[4096] = {};
  std::ifstream(path).read(text, sizeof(text) - 1);
  for(char &c : text)
    c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
  return std::strstr(text, "out of memory") || std::strstr(text, "bad_alloc") ||
         std::strstr(text, "cannot allocate memory");
}

decision_proceduret::resultt smt2_dect::dec_solve(const exprt &assumption)
{
  ++number_of_solver_calls;
  if(query_output_failed)
    return resultt::D_ERROR;

  messaget log{message_handler};
  const auto output_error = [&](const char *stage) -> messaget::mstreamt &
  {
    query_output_failed = true;
    return log.error() << "SMT2 query output failed while " << stage << ": ";
  };
  const auto checked_output = [&](
                                const char *stage,
                                const auto &operation,
                                const char *allocation_diagnostic = nullptr)
  {
    try
    {
      operation();
      return true;
    }
    catch(const smt2_stream_failuret &failure)
    {
      auto &message = output_error(stage);
      message << "stream set";
      if(failure.state & std::ios::badbit)
        message << " badbit";
      if(failure.state & std::ios::failbit)
        message << " failbit";
      if(failure.state & std::ios::eofbit)
        message << " eofbit";
      if(failure.file_error)
        message << " (" << failure.file_error << ": "
                << std::error_code(failure.file_error, std::generic_category())
                     .message()
                << ')';
      message << messaget::eom;
    }
    catch(const std::bad_alloc &)
    {
      query_allocation_failed = true;
      if(allocation_diagnostic)
      {
        query_output_failed = true;
        log.error() << allocation_diagnostic << messaget::eom;
      }
      else
        output_error(stage) << "out of memory" << messaget::eom;
    }
    catch(const std::length_error &error)
    {
      output_error(stage) << error.what() << messaget::eom;
    }
    catch(const std::ios::failure &error)
    {
      output_error(stage) << error.what() << messaget::eom;
    }
    catch(const system_exceptiont &error)
    {
      output_error(stage) << error.what() << messaget::eom;
    }
    catch(...)
    {
      query_output_failed = true;
      throw;
    }
    return false;
  };

  // Assertion and assumption conversion append to this body across solves.
  const auto &generated_output =
    use_element_queries() ? array_body : stringstream;
  const auto check_body = [&]
  {
    // a continuation (see smt2_dect(base, ...)): the base body must have
    // been written completely
    if(body_prefix != nullptr)
    {
      body_prefix->rethrow_allocation_failure();
      if(prefix_state != std::ios::goodbit)
        throw smt2_stream_failuret{prefix_state, 0};
    }
    generated_output.rethrow_allocation_failure();
    check_smt2_stream(out);
  };
  bool added_assumption = false;
  const auto finish = [&](resultt result)
  {
    sample_rows = false;
    if(added_assumption)
      assumptions.pop_back();
    return result;
  };

  if(!checked_output(
       "generating the SMT2 body",
       [&]
       {
         check_body();
         if(assumption.is_not_nil())
         {
           assumptions.push_back(convert(assumption));
           added_assumption = true;
         }
         check_body();
       },
       "SMT2 query output failed: out of memory while generating SMT2 body"))
    return finish(resultt::D_ERROR);

  // a live session runs the one solve of a continuation (no element queries,
  // no row phases) as a scope
  if(live != nullptr)
  {
    std::optional<smt2_output_streamt> footer;
    if(!checked_output(
         "generating the SMT2 footer",
         [&]
         {
           check_smt2_stream(out);
           footer.emplace();
           const smt2_footer_outputt redirect(out, *footer->rdbuf());
           emit_exit = false;
           write_footer(true, false);
           emit_exit = true;
           // the typed allocation failure first, as for the body
           footer->rethrow_allocation_failure();
           check_smt2_stream(out);
         }))
    {
      emit_exit = true;
      live->kill();
      return finish(resultt::D_ERROR);
    }
    // e.g., std::bad_alloc propagates, and the session cannot be reused
    try
    {
      return finish(live_solve(*footer));
    }
    catch(...)
    {
      live->kill();
      throw;
    }
  }

  std::optional<std::array<temporary_filet, 3>> files;
  if(!checked_output(
       "creating the SMT2 solver temporary files",
       [&]
       {
         files.emplace(std::array<temporary_filet, 3>{
           temporary_filet{"smt2_dec_problem_", ""},
           temporary_filet{"smt2_dec_stdout_", ""},
           temporary_filet{"smt2_dec_stderr_", ""}});
       }))
    return finish(resultt::D_ERROR);
  // named references: lambdas cannot capture structured bindings in C++17
  const auto &temp_file_problem = (*files)[0];
  const auto &temp_file_stdout = (*files)[1];
  const auto &temp_file_stderr = (*files)[2];

  const auto write_problem = [&](bool get_model, bool exact_rows)
  {
    std::optional<smt2_output_streamt> footer;
    if(!checked_output(
         "generating the SMT2 footer",
         [&]
         {
           check_smt2_stream(out);
           footer.emplace();
           const smt2_footer_outputt redirect(out, *footer->rdbuf());
           write_footer(get_model, exact_rows);
           check_smt2_stream(out);
         }))
      return false;

    std::ofstream problem_out;
    const auto file_operation = [&](const auto &operation)
    {
      errno = 0;
      operation();
      check_smt2_stream(problem_out, errno);
    };
    if(!checked_output(
         "opening the SMT2 problem file",
         [&]
         {
           const auto filename = temp_file_problem();
           file_operation([&] { problem_out.open(filename); });
         }))
      return false;
    if(
      use_element_queries() &&
      !checked_output(
        "writing the SMT2 header and array prelude",
        [&]
        {
          file_operation([&] { write_header(problem_out); });
          file_operation([&] { write_array_prelude(problem_out); });
        }))
      return false;
    return checked_output(
             "writing the SMT2 body and footer",
             [&]
             {
               if(body_prefix != nullptr)
                 file_operation([&] { body_prefix->write_to(problem_out); });
               file_operation([&] { generated_output.write_to(problem_out); });
               file_operation([&] { footer->write_to(problem_out); });
               file_operation([&] { problem_out.flush(); });
             }) &&
           checked_output(
             "closing the SMT2 problem file",
             [&] { file_operation([&] { problem_out.close(); }); });
  };

  std::vector<std::string> argv;
  std::string stdin_filename;

  auto solver_binary_name = [this](const std::string &solver_name)
  {
    if(solver_binary_or_empty.empty())
      return solver_name;
    else
      return solver_binary_or_empty;
  };

  switch(solver)
  {
  case solvert::BITWUZLA:
    argv = {solver_binary_name("bitwuzla"), temp_file_problem()};
    break;

  case solvert::BOOLECTOR:
    argv = {solver_binary_name("boolector"), "--smt2", temp_file_problem()};
    break;

  case solvert::CPROVER_SMT2:
    argv = {solver_binary_name("smt2_solver")};
    stdin_filename = temp_file_problem();
    break;

  case solvert::CVC5:
    argv = {
      solver_binary_name("cvc5"), "--lang", "smtlib", temp_file_problem()};
    break;

  case solvert::MATHSAT:
    // The options below were recommended by Alberto Griggio
    // on 10 July 2013

    argv = {
      solver_binary_name("mathsat"),
      "-input=smt2",
      "-preprocessor.toplevel_propagation=true",
      "-preprocessor.simplification=7",
      "-dpll.branching_random_frequency=0.01",
      "-dpll.branching_random_invalidate_phase_cache=true",
      "-dpll.restart_strategy=3",
      "-dpll.glucose_var_activity=true",
      "-dpll.glucose_learnt_minimization=true",
      "-theory.bv.eager=true",
      "-theory.bv.bit_blast_mode=1",
      "-theory.bv.delay_propagated_eqs=true",
      "-theory.fp.mode=1",
      "-theory.fp.bit_blast_mode=2",
      "-theory.arr.mode=1"};

    stdin_filename = temp_file_problem();
    break;

  case solvert::YICES:
    //    command = "yices -smt -e "   // Calling convention for older versions
    // Convention for 2.2.1
    argv = {solver_binary_name("yices-smt2"), temp_file_problem()};
    break;

  case solvert::Z3:
    argv = {solver_binary_name("z3"), "-smt2", temp_file_problem()};
    break;

  case solvert::GENERIC:
    PRECONDITION(!solver_binary_or_empty.empty());
    argv = {solver_binary_or_empty, temp_file_problem()};
    break;
  }

  auto solve = [&](bool get_model, bool exact_rows)
  {
    if(!write_problem(get_model, exact_rows))
      return resultt::D_ERROR;
    const int status = run(
      argv[0], argv, stdin_filename, temp_file_stdout(), temp_file_stderr());
    // a failed solve whose solver reported a failed allocation on stderr, e.g.
    // Yices: 'Out of memory', Z3: '(error "out of memory")', C++: bad_alloc,
    // GMP (e.g. inside Yices) and ENOMEM text: 'Cannot allocate memory'
    const auto checked = [&](resultt result) {
      if(
        result == resultt::D_ERROR && status != 0 &&
        reports_out_of_memory(temp_file_stderr()))
        solver_allocation_failed = true;
      return result;
    };
    std::ifstream in(temp_file_stdout());
    if(use_element_queries())
    {
      // BTOR frontends return 10/20. A solver can print a verdict and
      // subsequently fail (e.g. while printing a model).
      std::string verdict;
      std::getline(in, verdict);
      if(status == 20 && verdict == "unsat")
        return resultt::D_UNSATISFIABLE;
      if(status == 10 && verdict == "sat")
      {
        if(!get_model)
          return resultt::D_SATISFIABLE;
        in.clear();
        in.seekg(0);
        return checked(read_result(in));
      }
      std::string diagnostic;
      std::getline(std::ifstream{temp_file_stderr()}, diagnostic);
      messaget{message_handler}.error()
        << argv[0] << " returned status " << status << " (" << verdict << ") "
        << diagnostic << messaget::eom;
      return checked(resultt::D_ERROR);
    }
    if(status < 0)
    {
      messaget{message_handler}.error() << "error running SMT2 solver"
                                       << messaget::eom;
      return resultt::D_ERROR;
    }
    return checked(read_result(in));
  };

  // Query values only on SAT. Some SMT-LIB frontends reject get-value
  // after UNSAT, and finite memories can have many model elements.
  auto result = solve(!use_element_queries(), false);
  // Omitting row consistency is a relaxation: UNSAT is final, SAT requires
  // the exact encoding. Avoid constructing pairwise constraints for a cone
  // whose property is already decided without any row observations.
  if(!row_terms.empty() && result == resultt::D_SATISFIABLE)
  {
    sample_rows = true;
    result = solve(false, true);
    if(result == resultt::D_UNSATISFIABLE)
    {
      sample_rows = false;
      result = solve(false, true);
    }
  }
  if(use_element_queries() && result == resultt::D_SATISFIABLE)
  {
    result = solve(true, true);
    if(result == resultt::D_UNSATISFIABLE)
    {
      messaget{message_handler}.error()
        << "SMT2 solver returned inconsistent results during model extraction"
        << messaget::eom;
      result = resultt::D_ERROR;
    }
  }
  return finish(result);
}

static std::string drop_quotes(std::string src)
{
  if(src.size() >= 2 && src.front() == '|' && src.back() == '|')
    return std::string(src, 1, src.size() - 2);
  else
    return src;
}

decision_proceduret::resultt smt2_dect::read_result(std::istream &in)
{
  std::string line;
  decision_proceduret::resultt res=resultt::D_ERROR;

  boolean_assignment.clear();
  boolean_assignment.resize(no_boolean_variables, false);

  typedef std::unordered_map<irep_idt, irept> valuest;
  valuest parsed_values;

  while(in)
  {
    auto parsed_opt = smt2irep(in, message_handler);

    if(!parsed_opt.has_value())
      break;

    const auto &parsed = parsed_opt.value();

    if(parsed.id()=="sat")
      res=resultt::D_SATISFIABLE;
    else if(parsed.id()=="unsat")
      res=resultt::D_UNSATISFIABLE;
    else if(parsed.id() == "unknown")
    {
      messaget log{message_handler};
      log.error() << "SMT2 solver returned \"unknown\"" << messaget::eom;
      return decision_proceduret::resultt::D_ERROR;
    }
    else if(
      parsed.id().empty() && parsed.get_sub().size() == 1 &&
      parsed.get_sub().front().get_sub().size() == 2)
    {
      const irept &s0=parsed.get_sub().front().get_sub()[0];
      const irept &s1=parsed.get_sub().front().get_sub()[1];

      // Examples:
      // ( (B0 true) )
      // ( (|__CPROVER_pipe_count#1| (_ bv0 32)) )
      // ( (|some_integer| 0) )
      // ( (|some_integer| (- 10)) )

      parsed_values[s0.id()] = s1;
    }
    else if(
      parsed.id().empty() && parsed.get_sub().size() == 2 &&
      parsed.get_sub().front().id() == "error")
    {
      // We ignore errors after UNSAT because get-value after check-sat
      // returns unsat will give an error.
      if(res != resultt::D_UNSATISFIABLE)
      {
        const auto &message = id2string(parsed.get_sub()[1].id());
        messaget log{message_handler};
        log.error() << "SMT2 solver returned error message:\n"
                    << "\t" << messaget::quote_begin << message
                    << messaget::quote_end << messaget::eom;
        return decision_proceduret::resultt::D_ERROR;
      }
    }
  }

  // If the result is not satisfiable don't bother updating the assignments and
  // values (since we didn't get any), just return.
  if(res != resultt::D_SATISFIABLE)
    return res;

  for(auto &assignment : identifier_map)
  {
    const auto id = convert_identifier(assignment.first);
    const auto &type = assignment.second.type;
    if(!use_element_queries())
    {
      assignment.second.value = parse_rec(parsed_values[drop_quotes(id)], type);
      continue;
    }
    auto read_value = [&](const std::string &name, const typet &expected) {
      auto it = parsed_values.find(name);
      if(it == parsed_values.end())
        return exprt{nil_exprt{}};
      return parse_rec(it->second, expected);
    };

    if(type.id() == ID_array)
    {
      const auto read_array = [&](const auto &self, const std::string &name,
                                  const array_typet &array_type) -> exprt {
        const auto size = model_array_size(array_type);
        const auto &element = array_type.element_type();
        exprt::operandst cells;
        cells.reserve(size);
        for(std::size_t i = 0; i < size; ++i)
        {
          const auto cell_id = model_element_id(name, i);
          auto cell = element.id() == ID_array
                        ? self(self, cell_id, to_array_type(element))
                        : read_value(cell_id, element);
          if(cell.is_nil())
          {
            messaget{message_handler}.error()
              << "missing SMT2 model element " << cell_id << messaget::eom;
            return nil_exprt{};
          }
          cells.push_back(std::move(cell));
        }
        return array_exprt{std::move(cells), array_type};
      };
      assignment.second.value = read_array(read_array, id, to_array_type(type));
      if(assignment.second.value.is_nil())
        return resultt::D_ERROR;
    }
    else
    {
      assignment.second.value = read_value(drop_quotes(id), type);
      if(smt2_identifiers.count(id) && assignment.second.value.is_nil())
      {
        messaget{message_handler}.error()
          << "missing or invalid SMT2 model value for " << id << messaget::eom;
        return resultt::D_ERROR;
      }
    }
  }

  // Booleans
  for(unsigned v=0; v<no_boolean_variables; v++)
  {
    const std::string boolean_identifier =
      convert_identifier("B" + std::to_string(v));
      const auto found_parsed_value =
        parsed_values.find(drop_quotes(boolean_identifier));
      if(found_parsed_value != parsed_values.end())
      {
        const irept &value = found_parsed_value->second;

        const auto decoded = parse_rec(value, bool_typet{});
        if(decoded.is_nil())
        {
          messaget log{message_handler};
          log.error() << "SMT2 solver returned non-constant value for variable "
                      << boolean_identifier << messaget::eom;
          return decision_proceduret::resultt::D_ERROR;
        }
        boolean_assignment[v] = decoded.is_true();
      }
      else
      {
        // Work out the value based on what set_to was called with.
        const auto found_set_value = set_values.find(boolean_identifier);
        if(found_set_value != set_values.end())
          boolean_assignment[v] = found_set_value->second;
        else
        {
          messaget{message_handler}.error()
            << "missing SMT2 model value for Boolean " << boolean_identifier
            << messaget::eom;
          return resultt::D_ERROR;
        }
      }
  }

  return res;
}

// ----------------------------------------------------------------------
// live sessions (Linux only)

#ifdef __linux__
smt2_fds_closedt smt2_close_fds_from(int first)
{
  // the system call, not the glibc wrapper (glibc 2.34 and later)
#  ifdef SYS_close_range
  if(syscall(SYS_close_range, first, ~0U, 0) == 0)
    return smt2_fds_closedt::CLOSE_RANGE;
#  endif
  const long open_max = sysconf(_SC_OPEN_MAX);
  if(open_max < 0)
    return smt2_fds_closedt::FAILED;
  for(long fd = first; fd < open_max; fd++)
    close(static_cast<int>(fd));
  return smt2_fds_closedt::LOOP;
}

/// The one owned solver child of a session and its two pipe ends. Every
/// write and read is non-blocking and bounded by an absolute deadline;
/// cleanup only ever signals the owned child (pid > 0) and reaps it.
class smt2_live_sessiont::processt
{
public:
  ~processt()
  {
    kill();
  }

  bool start(const std::vector<std::string> &argv)
  {
    // with 0, 1 and 2 open, the pipe ends are above 2, and dup2 clears
    // their close-on-exec flag
    for(int fd : {STDIN_FILENO, STDOUT_FILENO, STDERR_FILENO})
      if(fcntl(fd, F_GETFD) < 0)
        return false;
    // prepared before the fork: the child only redirects and executes
    std::vector<char *> args;
    for(const auto &arg : argv)
      args.push_back(const_cast<char *>(arg.c_str()));
    args.push_back(nullptr);
    int in[2], out[2];
    if(pipe2(in, O_CLOEXEC) != 0)
      return false;
    if(pipe2(out, O_CLOEXEC) != 0)
    {
      close(in[0]);
      close(in[1]);
      return false;
    }
    const pid_t child = fork();
    if(child == 0)
    {
      // only stdin, stdout and stderr reach the solver
      if(
        dup2(in[0], STDIN_FILENO) >= 0 && dup2(out[1], STDOUT_FILENO) >= 0 &&
        smt2_close_fds_from(STDERR_FILENO + 1) != smt2_fds_closedt::FAILED)
      {
        execvp(args[0], args.data());
      }
      _exit(127);
    }
    close(in[0]);
    close(out[1]);
    if(child < 0)
    {
      close(in[1]);
      close(out[0]);
      return false;
    }
    pid = child;
    to_child = in[1];
    from_child = out[0];
    return set_non_blocking(to_child) && set_non_blocking(from_child);
  }

  /// Write \p data. What the child writes meanwhile is appended to
  /// \p received, so that neither side blocks on a full pipe.
  bool write_all(
    const char *data,
    std::size_t size,
    std::chrono::steady_clock::time_point deadline,
    std::string &received)
  {
    // A dead reader must fail this write, not end the process: SIGPIPE is
    // blocked for the write, and only a signal that this write raised is
    // consumed. Without the pending state, nothing is written.
    // The caller's mask is restored on every path, also when reading the
    // child's output throws (std::bad_alloc).
    sigset_t pipe_signal, previous, pending;
    sigemptyset(&pipe_signal);
    sigaddset(&pipe_signal, SIGPIPE);
    if(sigprocmask(SIG_BLOCK, &pipe_signal, &previous) != 0)
      return false;
    struct restore_maskt
    {
      const sigset_t &mask;
      ~restore_maskt()
      {
        sigprocmask(SIG_SETMASK, &mask, nullptr);
      }
    } restore_mask{previous};
    sigemptyset(&pending);
    if(sigpending(&pending) != 0 || sigismember(&pending, SIGPIPE) < 0)
      return false;
    const bool was_pending = sigismember(&pending, SIGPIPE) == 1;
    bool ok = true, broken_pipe = false;
    std::size_t done = 0;
    while(ok && done < size)
    {
      if(std::chrono::steady_clock::now() >= deadline)
        return false;
      const auto written = ::write(to_child, data + done, size - done);
      if(written > 0)
        done += static_cast<std::size_t>(written);
      else if(written < 0 && (errno == EAGAIN || errno == EWOULDBLOCK))
        ok = wait(deadline, true, received);
      else if(!(written < 0 && errno == EINTR))
      {
        broken_pipe = written < 0 && errno == EPIPE;
        ok = false;
      }
    }
    if(broken_pipe && !was_pending)
    {
      const struct timespec zero = {0, 0};
      while(sigtimedwait(&pipe_signal, nullptr, &zero) < 0 && errno == EINTR)
      {
      }
    }
    return ok;
  }

  /// Append what the child writes, waiting until \p deadline. False on
  /// EOF, an error or the deadline.
  bool read_some(
    std::string &received,
    std::chrono::steady_clock::time_point deadline)
  {
    const std::size_t before = received.size();
    while(received.size() == before)
      if(!wait(deadline, false, received))
        return false;
    return true;
  }

  void kill()
  {
    if(to_child >= 0)
      close(to_child);
    if(from_child >= 0)
      close(from_child);
    to_child = from_child = -1;
    if(pid > 0)
    {
      ::kill(pid, SIGKILL);
      int status;
      while(waitpid(pid, &status, 0) < 0 && errno == EINTR)
      {
      }
      pid = -1;
    }
  }

  bool running() const
  {
    return pid > 0;
  }

private:
  pid_t pid = -1;
  int to_child = -1, from_child = -1;

  /// Wait until the child's output arrives, or, if \p writing, until the
  /// child takes input; the output is read in both cases. False on the
  /// deadline, EOF or an error; appending the output may throw.
  bool wait(
    std::chrono::steady_clock::time_point deadline,
    bool writing,
    std::string &received)
  {
    while(true)
    {
      // rounded up: only a deadline that has passed ends the wait
      const auto left = std::chrono::ceil<std::chrono::milliseconds>(
        deadline - std::chrono::steady_clock::now());
      if(left.count() <= 0)
        return false;
      const short out_event = writing ? POLLOUT : 0;
      struct pollfd p[2] = {{from_child, POLLIN, 0}, {to_child, out_event, 0}};
      const int ready = poll(
        p,
        writing ? 2 : 1,
        static_cast<int>(std::min<std::int64_t>(left.count(), INT_MAX)));
      if(ready < 0 && errno != EINTR)
        return false;
      if(ready <= 0)
        continue;
      if(p[0].revents != 0)
      {
        // output, or EOF or an error, which fails the read
        char buffer[1 << 16];
        const auto got = ::read(from_child, buffer, sizeof(buffer));
        if(got == 0 || (got < 0 && errno != EINTR && errno != EAGAIN))
          return false;
        if(got > 0)
        {
          received.append(buffer, static_cast<std::size_t>(got));
          if(!writing)
            return true;
        }
      }
      if(writing && (p[1].revents & POLLOUT))
        return true;
      if(writing && p[1].revents != 0)
        return false; // POLLHUP, POLLERR or POLLNVAL
    }
  }

  static bool set_non_blocking(int fd)
  {
    const int flags = fcntl(fd, F_GETFL);
    return flags >= 0 && fcntl(fd, F_SETFL, flags | O_NONBLOCK) >= 0;
  }
};
#else
class smt2_live_sessiont::processt
{
public:
  bool start(const std::vector<std::string> &)
  {
    return false;
  }
  bool write_all(
    const char *,
    std::size_t,
    std::chrono::steady_clock::time_point,
    std::string &)
  {
    return false;
  }
  bool read_some(std::string &, std::chrono::steady_clock::time_point)
  {
    return false;
  }
  void kill()
  {
  }
  bool running() const
  {
    return false;
  }
};
#endif

smt2_live_sessiont::smt2_live_sessiont(const std::vector<std::string> &argv)
  : process(std::make_unique<processt>())
{
  if(!process->start(argv))
    kill();
}

smt2_live_sessiont::~smt2_live_sessiont()
{
  kill();
}

bool smt2_live_sessiont::ok() const
{
  return process != nullptr && process->running();
}

void smt2_live_sessiont::kill()
{
  if(process != nullptr)
    process->kill();
  process.reset();
}

bool smt2_live_sessiont::send(std::string_view text)
{
  try
  {
    if(ok() && process->write_all(text.data(), text.size(), deadline, pending))
      return true;
  }
  catch(...)
  {
    kill();
    throw;
  }
  deadline_passed = std::chrono::steady_clock::now() >= deadline;
  kill();
  return false;
}

bool smt2_live_sessiont::drained() const
{
  return frame.depth == 0 && !frame.in_atom && !frame.in_string &&
         !frame.in_bar &&
         pending.find_first_not_of(" \t\r\n") == std::string::npos;
}

/// The bytes of \p stream from \p from on, without a copy
static std::string_view
tail(const smt2_output_streamt &stream, std::size_t from)
{
  return from < stream.size()
           ? std::string_view{stream.data() + from, stream.size() - from}
           : std::string_view{};
}

/// Move the complete top-level S-expressions and atoms at the front of
/// pending into \p dest. The scan resumes where the previous call stopped,
/// so a long reply is scanned once.
void smt2_live_sessiont::take_responses(std::vector<std::string> &dest)
{
  auto &f = frame;
  std::size_t consumed = 0;
  auto complete = [&](std::size_t end)
  {
    dest.push_back(pending.substr(f.start, end - f.start));
    consumed = end;
  };
  for(; f.scanned < pending.size(); f.scanned++)
  {
    const std::size_t i = f.scanned;
    const char c = pending[i];
    if(f.in_string)
    {
      if(f.escape)
        f.escape = false;
      else if(c == '\\')
        f.escape = true;
      else if(c == '"')
      {
        f.in_string = false;
        if(f.depth == 0)
          complete(i + 1);
      }
      continue;
    }
    if(f.in_bar)
    {
      if(c == '|')
        f.in_bar = false;
      continue;
    }
    const bool space = c == ' ' || c == '\n' || c == '\r' || c == '\t';
    if(f.in_atom && (space || c == '(' || c == ')'))
    {
      f.in_atom = false;
      complete(i);
    }
    if(space)
      continue;
    if(f.depth == 0 && !f.in_atom)
      f.start = i;
    if(c == '"')
      f.in_string = true;
    else if(c == '|')
      f.in_bar = true;
    else if(c == '(')
      f.depth++;
    else if(c == ')')
    {
      if(f.depth == 0)
      {
        f.malformed = true;
        break;
      }
      if(--f.depth == 0)
        complete(i + 1);
    }
    else if(f.depth == 0)
      f.in_atom = true;
  }
  pending.erase(0, consumed);
  f.scanned -= consumed;
  f.start = f.start >= consumed ? f.start - consumed : 0;
}

bool smt2_live_sessiont::receive(
  std::size_t responses,
  std::vector<std::string> &dest)
{
  try
  {
    while(ok() && dest.size() < responses)
    {
      // also answers that arrived while writing count only in time
      deadline_passed = std::chrono::steady_clock::now() >= deadline;
      if(deadline_passed)
        break;
      take_responses(dest);
      if(frame.malformed)
        break;
      if(dest.size() >= responses)
        break;
      if(!process->read_some(pending, deadline))
      {
        deadline_passed = std::chrono::steady_clock::now() >= deadline;
        break;
      }
    }
  }
  catch(...)
  {
    kill();
    throw;
  }
  // exactly the expected answers, and nothing after them
  if(ok() && dest.size() == responses && !frame.malformed && drained())
    return true;
  kill();
  return false;
}

/// One complete S-expression, read with the SMT2 reader, or nothing
static std::optional<irept> parse_exactly(std::string_view text)
{
  std::istringstream in{std::string{text}};
  null_message_handlert null_message_handler;
  auto parsed = smt2irep(in, null_message_handler);
  if(!parsed.has_value() || !(in >> std::ws).eof())
    return {};
  return parsed;
}

/// A list of an atom \p head and one more element
static bool is_pair_of(const irept &expr, const char *head)
{
  return expr.id().empty() && expr.get_sub().size() == 2 &&
         expr.get_sub()[0].id() == head && expr.get_sub()[0].get_sub().empty();
}

/// The acknowledgement that follows each scope change: exactly (:name
/// <string or symbol>), tokenized, as the S-expression reader rejects keywords
static const char scope_ack[] = "(get-info :name)\n";
static bool is_scope_ack(const std::string &response)
{
  std::istringstream in(response);
  smt2_tokenizert t(in);
  try
  {
    const bool open = t.next_token() == smt2_tokenizert::OPEN;
    const auto key = t.next_token(), name = t.next_token();
    return open && key == smt2_tokenizert::KEYWORD && key.text == "name" &&
           (name == smt2_tokenizert::STRING_LITERAL ||
            name == smt2_tokenizert::SYMBOL) &&
           t.next_token() == smt2_tokenizert::CLOSE &&
           t.next_token() == smt2_tokenizert::END_OF_FILE;
  }
  catch(const smt2_tokenizert::smt2_errort &)
  {
    return false;
  }
}

bool smt2_dect::end_live_query()
{
  if(live == nullptr || !live_scope)
    return true;
  // the scope counts as closed only once the pop is acknowledged; any
  // other exit, also by an exception, ends the session
  try
  {
    std::vector<std::string> responses;
    if(
      live->send(std::string("(pop 1)\n") + scope_ack) &&
      live->receive(1, responses) && is_scope_ack(responses[0]))
    {
      live_scope = false;
      return true;
    }
  }
  catch(...)
  {
    live->kill();
    throw;
  }
  live->kill();
  return false;
}

decision_proceduret::resultt
smt2_dect::live_solve(const smt2_output_streamt &footer)
{
  auto &session = *live;
  messaget log{message_handler};
  auto fail = [&](const std::string &what)
  {
    log.error() << "SMT2 live session: " << what << messaget::eom;
    session.kill();
    return resultt::D_ERROR;
  };
  if(!session.ok())
    return fail("no solver process");
  // The caller's deadline (set_deadline) covers sending the base (once per
  // session), the query scope and body, the solve and the answers.

  // the commands that answer: one check-sat and the get-value lines, each
  // of one identifier, read from the footer's buffer
  std::vector<std::string> value_ids;
  bool check_sat = false;
  {
    const std::string_view text(footer.data(), footer.size());
    for(std::size_t at = 0; at < text.size();)
    {
      const auto end = text.find('\n', at);
      const auto line =
        text.substr(at, end == text.npos ? text.npos : end - at);
      if(line.substr(0, 10) == "(check-sat")
        check_sat = true;
      else if(line.substr(0, 10) == "(get-value")
      {
        const auto request = parse_exactly(line);
        if(
          !request.has_value() || !is_pair_of(*request, "get-value") ||
          request->get_sub()[1].get_sub().size() != 1)
        {
          return fail("unexpected get-value request");
        }
        value_ids.push_back(
          drop_quotes(id2string(request->get_sub()[1].get_sub()[0].id())));
      }
      at = end == text.npos ? text.size() : end + 1;
    }
  }
  if(!check_sat)
    return fail("the footer has no check-sat");

  std::size_t acks = 0;
  if(!session.primed)
  {
    if(!session.send(tail(*body_prefix, 0)))
      return fail("sending the base failed");
    session.primed = true;
  }
  if(!live_scope)
  {
    if(!session.send(std::string("(push 1)\n") + scope_ack))
      return fail("sending failed");
    live_scope = true;
    acks++;
  }
  if(!session.send(tail(stringstream, live_sent)))
    return fail("sending the query failed");
  live_sent = stringstream.size();
  if(
    !session.send(std::string("(push 1)\n") + scope_ack) ||
    !session.send(tail(footer, 0)) ||
    !session.send(std::string("(pop 1)\n") + scope_ack))
  {
    return fail("sending the solve failed");
  }

  // acks, the solve's ack, the status, the values, the pop's ack
  const std::size_t values = value_ids.size();
  const std::size_t expected = acks + 1 + 1 + values + 1;
  std::vector<std::string> responses;
  if(!session.receive(expected, responses))
    return fail("no complete answer before the deadline");

  std::size_t at = 0;
  for(std::size_t i = 0; i < acks + 1; i++)
    if(!is_scope_ack(responses[at++]))
      return fail("unexpected answer to a scope change");
  const auto &status = responses[at++];
  if(status != "sat" && status != "unsat")
    return fail("unexpected check-sat answer: " + status.substr(0, 80));
  std::string answer = status + "\n";
  for(std::size_t i = 0; i < values; i++)
  {
    const auto &value = responses[at++];
    // after sat ((<the requested identifier> <value>)); after unsat
    // (error <message>)
    const auto parsed = parse_exactly(value);
    const bool expected_answer =
      parsed.has_value() &&
      (status == "sat"
         ? parsed->id().empty() && parsed->get_sub().size() == 1 &&
             parsed->get_sub()[0].id().empty() &&
             parsed->get_sub()[0].get_sub().size() == 2 &&
             drop_quotes(id2string(parsed->get_sub()[0].get_sub()[0].id())) ==
               value_ids[i] &&
             parsed->get_sub()[0].get_sub()[0].get_sub().empty()
         : is_pair_of(*parsed, "error") &&
             parsed->get_sub()[1].get_sub().empty());
    if(!expected_answer)
      return fail(
        "unexpected get-value answer to " + value_ids[i] + ": " +
        value.substr(0, 80));
    if(status == "sat")
      answer += value + "\n";
  }
  if(!is_scope_ack(responses[at]))
    return fail("unexpected answer to the solve's pop");

  std::istringstream in(answer);
  const auto result = read_result(in);
  if(result == resultt::D_ERROR)
    return fail("the model could not be read");
  return result;
}

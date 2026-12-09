// Author: Diffblue Ltd.

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>
#include <util/tempdir.h>

#include <solvers/smt2/smt2_dec.h>
#include <testing-utils/use_catch.h>

#ifdef __linux__
#  include <linux/filter.h>
#  include <linux/seccomp.h>
#  include <solvers/smt2/smt2_dec_fds.h>
#  include <sys/prctl.h>
#  include <sys/stat.h>
#  include <sys/syscall.h>
#  include <sys/wait.h>

#  include <chrono>
#  include <csignal>
#  include <cstddef>
#  include <fcntl.h>
#  include <fstream>
#  include <iostream>
#  include <poll.h>
#  include <set>
#  include <string>
#  include <unistd.h>
#  include <vector>

using clockt = std::chrono::steady_clock;

struct smt2_live_session_probet
{
  // everything the solver writes until EOF, as answers
  static std::vector<std::string> answers(smt2_live_sessiont &session)
  {
    std::vector<std::string> dest;
    session.receive(1000000, dest);
    return dest;
  }

  static bool send(smt2_live_sessiont &session, const std::string &text)
  {
    return session.send(text);
  }
};

// Answers like `yices-smt2 --incremental`: acknowledges (get-info :name),
// answers sat once it has seen the symbol b (only in the base), then
// ((ID VALUE)) for each (get-value (ID)), and an error after unsat. A mode
// alters one answer: "rename" (a value for another name), "bad-error" (a
// malformed error), "bad-pop", "partial-pop", "extra-pop" (a stray ')',
// an incomplete or a complete extra answer after the fourth
// acknowledgement, which closes the query), "slow-pop" (that
// acknowledgement comes late).
static std::string fake_program(const std::string &mode)
{
  const std::string is = "\"" + mode + "\" == ";
  return "/[ (|]b[ )|]/ { seen = 1 }\n"
         "/^\\(get-info :name\\)/ { if(++acks == 4 && " +
         is +
         "\"slow-pop\") system(\"sleep 2\");"
         " print \"(:name \\\"fake\\\")\";"
         " if(acks == 4 && " +
         is +
         "\"bad-pop\") print \")\";"
         " if(acks == 4 && " +
         is +
         "\"partial-pop\") print \"(unexpected\";"
         " if(acks == 4 && " +
         is +
         "\"extra-pop\") print \"(unexpected)\" }\n"
         "/^\\(check-sat\\)/ { print (seen ? \"sat\" : \"unsat\") }\n"
         "/^\\(get-value \\(/ && !seen { print (" +
         is +
         "\"bad-error\" ? \"(error (bad))\" : \"(error \\\"no model\\\")\") }\n"
         "/^\\(get-value \\(/ && seen { id = $0;"
         " sub(/^\\(get-value \\(/, \"\", id); sub(/\\)\\)$/, \"\", id);"
         " v = id ~ /^v/ ? \"#x00000000\" : id ~ /^B[0-9]/ ? \"true\""
         " : \"#b0011\"; print \"((\" (" +
         is +
         "\"rename\" ? \"y\" : id) \" \" v \"))\" }\n"
         "{ fflush() }";
}

static std::shared_ptr<smt2_live_sessiont>
fake_session(const std::string &mode = "")
{
  return std::make_shared<smt2_live_sessiont>(
    std::vector<std::string>{"awk", fake_program(mode)});
}

struct solvedt
{
  decision_proceduret::resultt result;
  exprt value;
  bool closed;
  bool out_of_memory;
};

// A base with b = 1 (4 bits, unless \p without_b) and \p wide 32-bit
// symbols, and a query on top of it for x = 3 on a live session
static solvedt solve_on(
  const std::shared_ptr<smt2_live_sessiont> &session,
  clockt::time_point deadline,
  std::size_t wide = 0,
  bool without_b = false)
{
  symbol_tablet symbol_table;
  const namespacet ns(symbol_table);
  // errors, e.g., of the live session, go to the test log
  stream_message_handlert message_handler(std::cerr);
  smt2_dect base(
    ns, "base", "", "QF_AUFBV", smt2_dect::solvert::YICES, "", message_handler);
  const symbol_exprt x{"x", unsignedbv_typet{4}};
  if(!without_b)
    base.set_to_true(
      equal_exprt{symbol_exprt{"b", x.type()}, from_integer(1, x.type())});
  for(std::size_t i = 0; i < wide; i++)
    base.set_to_true(equal_exprt{
      symbol_exprt{"v" + std::to_string(i), unsignedbv_typet{32}},
      from_integer(0, unsignedbv_typet{32})});
  smt2_dect query(base, message_handler);
  query.set_live_session(session);
  session->set_deadline(deadline);
  query.set_to_true(equal_exprt{x, from_integer(3, x.type())});
  solvedt solved;
  solved.result = query();
  solved.value = query.get(x);
  solved.closed = query.end_live_query();
  solved.out_of_memory = query.solver_out_of_memory();
  return solved;
}

using resultt = decision_proceduret::resultt;
static const auto three = from_integer(3, unsignedbv_typet{4});
static const std::size_t wide = 20000;

SCENARIO(
  "smt2_dect continues from a base on a live session",
  "[core][solvers][smt2]")
{
  const auto deadline = [] { return clockt::now() + std::chrono::seconds{20}; };
  GIVEN("a live session that answers as expected")
  {
    auto session = fake_session();
    THEN("the base is replayed, and the answer and model are read")
    {
      auto solved = solve_on(session, deadline());
      REQUIRE(solved.result == resultt::D_SATISFIABLE);
      REQUIRE(solved.value == three);
      REQUIRE(solved.closed);
      REQUIRE(session->ok());
      AND_THEN("the next check has its own deadline, also on this child")
      {
        REQUIRE(solve_on(session, deadline()).result == resultt::D_SATISFIABLE);
        auto late = solve_on(session, clockt::now() - std::chrono::seconds{1});
        REQUIRE(late.result == resultt::D_ERROR);
        REQUIRE(session->timed_out());
        REQUIRE_FALSE(session->ok());
      }
    }
    THEN("answers far beyond a pipe's capacity during the query do not block")
    {
      auto solved = solve_on(session, deadline(), wide);
      REQUIRE(solved.result == resultt::D_SATISFIABLE);
      REQUIRE(solved.value == three);
      REQUIRE(solved.closed);
    }
  }
  GIVEN("a live session whose solver could not start")
  {
    auto session = std::make_shared<smt2_live_sessiont>(
      std::vector<std::string>{"/nonexistent/solver"});
    THEN("a solve fails; out of memory only if the starter says so")
    {
      auto solved = solve_on(session, deadline());
      REQUIRE(solved.result == resultt::D_ERROR);
      REQUIRE_FALSE(solved.out_of_memory);
      session->start_out_of_memory = true;
      solved = solve_on(session, deadline());
      REQUIRE(solved.result == resultt::D_ERROR);
      REQUIRE(solved.out_of_memory);
    }
  }
  GIVEN("a live session with a wrong answer")
  {
    THEN("a value of another name ends the session; a new one works")
    {
      auto session = fake_session("rename");
      REQUIRE(solve_on(session, deadline()).result == resultt::D_ERROR);
      REQUIRE_FALSE(session->ok());
      REQUIRE_FALSE(session->timed_out());
      REQUIRE(
        solve_on(fake_session(), deadline()).result == resultt::D_SATISFIABLE);
    }
    THEN("a malformed error after unsat is rejected")
    {
      auto session = fake_session("bad-error");
      REQUIRE(
        solve_on(session, deadline(), 0, true).result == resultt::D_ERROR);
      REQUIRE(
        solve_on(fake_session(), deadline(), 0, true).result ==
        resultt::D_UNSATISFIABLE);
    }
    THEN("anything after the query's last acknowledgement fails the query")
    {
      for(const auto mode : {"bad-pop", "partial-pop", "extra-pop"})
      {
        auto session = fake_session(mode);
        auto solved = solve_on(session, deadline());
        REQUIRE(solved.result == resultt::D_SATISFIABLE);
        REQUIRE_FALSE(solved.closed);
        REQUIRE_FALSE(session->ok());
      }
    }
    THEN("closing the query does not renew the check's deadline")
    {
      auto session = fake_session("slow-pop");
      auto solved = solve_on(session, clockt::now() + std::chrono::seconds{1});
      REQUIRE(solved.result == resultt::D_SATISFIABLE);
      REQUIRE_FALSE(solved.closed);
      REQUIRE(session->timed_out());
    }
  }
}

TEST_CASE(
  "the wide fixture blocks a writer that does not read",
  "[core][solvers][smt2]")
{
  int in[2], out[2];
  REQUIRE(pipe(in) == 0);
  REQUIRE(pipe(out) == 0);
  const std::string program = fake_program("");
  const pid_t child = fork();
  if(child == 0)
  {
    dup2(in[0], STDIN_FILENO);
    dup2(out[1], STDOUT_FILENO);
    execlp("awk", "awk", program.c_str(), nullptr);
    _exit(127);
  }
  close(in[0]);
  close(out[1]);
  fcntl(in[1], F_SETFL, O_NONBLOCK);
  std::string requests = "(declare-fun b () (_ BitVec 4))\n(check-sat)\n";
  for(std::size_t i = 0; i < wide; i++)
    requests += "(get-value (v" + std::to_string(i) + "))\n";
  std::size_t done = 0;
  for(const auto until = clockt::now() + std::chrono::seconds{2};
      done < requests.size() && clockt::now() < until;)
  {
    const auto written =
      write(in[1], requests.data() + done, requests.size() - done);
    if(written > 0)
      done += static_cast<std::size_t>(written);
    struct pollfd p = {in[1], POLLOUT, 0};
    poll(&p, 1, 100);
  }
  kill(child, SIGKILL);
  waitpid(child, nullptr, 0);
  close(in[1]);
  close(out[0]);
  REQUIRE(done < requests.size());
}

// a one-shot fake solver: sat iff the problem file declares b once and
// has one check-sat, with a marker file that shows that it ran
static std::string one_shot_solver(temp_dirt &dir)
{
  const std::string path = dir("fake-solver");
  std::ofstream(path)
    << "#!/bin/sh\ntouch " << dir("ran") << "\nexec awk '"
    << "/-fun b / { decls++ } /^\\(check-sat\\)/ { checks++ }"
       " /^\\(get-value \\(/ { id = $0; sub(/^\\(get-value \\(/, \"\", id);"
       " sub(/\\)\\)$/, \"\", id); ids[n++] = id }"
       " END { ok = decls == 1 && checks == 1;"
       " print (ok ? \"sat\" : \"unsat\"); for(i = 0; i < n; i++)"
       " print (ok ? \"((\" ids[i] \" \" (ids[i] ~ /^B[0-9]/ ? \"true\""
       " : \"#b0011\") \"))\" : \"(error \\\"no model\\\")\") }"
    << "' \"$1\"\n";
  chmod(path.c_str(), 0700);
  return path;
}

struct failing_baset : smt2_dect
{
  using smt2_dect::smt2_dect;
  void fail_body()
  {
    stringstream.setstate(std::ios::badbit);
  }
};

TEST_CASE(
  "smt2_dect continues from a base in one solver run",
  "[core][solvers][smt2]")
{
  temp_dirt dir("smt2_dec_XXXXXX");
  const std::string solver = one_shot_solver(dir);
  symbol_tablet symbol_table;
  const namespacet ns(symbol_table);
  stream_message_handlert message_handler(std::cerr);
  failing_baset base(
    ns,
    "base",
    "",
    "QF_AUFBV",
    smt2_dect::solvert::YICES,
    solver,
    message_handler);
  const symbol_exprt x{"x", unsignedbv_typet{4}};
  base.set_to_true(
    equal_exprt{symbol_exprt{"b", x.type()}, from_integer(1, x.type())});
  SECTION("the problem is the base, the query and one footer")
  {
    smt2_dect query(base, message_handler);
    query.set_to_true(equal_exprt{x, from_integer(3, x.type())});
    REQUIRE(query() == resultt::D_SATISFIABLE);
    REQUIRE(query.get(x) == three);
  }
  SECTION("a failed base fails the query before the solver runs")
  {
    base.fail_body();
    smt2_dect query(base, message_handler);
    query.set_to_true(equal_exprt{x, from_integer(3, x.type())});
    REQUIRE(query() == resultt::D_ERROR);
    REQUIRE(access(dir("ran").c_str(), F_OK) != 0);
  }
}

// a solver that fails as Yices does under an address-space limit
static std::string failing_solver(
  temp_dirt &dir,
  const std::string &message,
  const std::string &verdict = "")
{
  const std::string path = dir("failing-solver");
  std::ofstream(path) << "#!/bin/sh\n"
                      << (verdict.empty() ? "" : "echo " + verdict + "\n")
                      << "echo '" << message << "' >&2\nexit 16\n";
  chmod(path.c_str(), 0700);
  return path;
}

TEST_CASE(
  "smt2_dect reports a solver that ran out of memory",
  "[core][solvers][smt2]")
{
  temp_dirt dir("smt2_dec_XXXXXX");
  symbol_tablet symbol_table;
  const namespacet ns(symbol_table);
  stream_message_handlert message_handler(std::cerr);
  const symbol_exprt x{"x", unsignedbv_typet{4}};
  SECTION("out of memory")
  {
    smt2_dect solver(
      ns,
      "",
      "",
      "QF_AUFBV",
      smt2_dect::solvert::YICES,
      failing_solver(dir, "Out of memory"),
      message_handler);
    solver.set_to_true(equal_exprt{x, from_integer(3, x.type())});
    REQUIRE(solver() == resultt::D_ERROR);
    REQUIRE(solver.solver_out_of_memory());
    REQUIRE_FALSE(solver.query_out_of_memory());
  }
  SECTION("an allocation failure in GMP")
  {
    smt2_dect solver(
      ns,
      "",
      "",
      "QF_AUFBV",
      smt2_dect::solvert::YICES,
      failing_solver(dir, "GNU MP: Cannot allocate memory (size=8)"),
      message_handler);
    solver.set_to_true(equal_exprt{x, from_integer(3, x.type())});
    REQUIRE(solver() == resultt::D_ERROR);
    REQUIRE(solver.solver_out_of_memory());
  }
  SECTION("an accepted verdict despite the message")
  {
    smt2_dect solver(
      ns,
      "",
      "",
      "QF_AUFBV",
      smt2_dect::solvert::YICES,
      failing_solver(dir, "Out of memory", "unsat"),
      message_handler);
    solver.set_to_true(equal_exprt{x, from_integer(3, x.type())});
    REQUIRE(solver() == resultt::D_UNSATISFIABLE);
    REQUIRE_FALSE(solver.solver_out_of_memory());
  }
  SECTION("another failure")
  {
    smt2_dect solver(
      ns,
      "",
      "",
      "QF_AUFBV",
      smt2_dect::solvert::YICES,
      failing_solver(dir, "syntax error"),
      message_handler);
    solver.set_to_true(equal_exprt{x, from_integer(3, x.type())});
    REQUIRE(solver() == resultt::D_ERROR);
    REQUIRE_FALSE(solver.solver_out_of_memory());
  }
}

// the descriptors in an `ls -l /proc/self/fd` listing, without the one of
// the listing itself (a target that ends in /fd)
static std::set<int> listed_fds(const std::vector<std::string> &words)
{
  std::set<int> fds;
  for(std::size_t i = 1; i + 1 < words.size(); i++)
  {
    const auto &target = words[i + 1];
    const bool own =
      target.size() >= 3 && target.compare(target.size() - 3, 3, "/fd") == 0;
    if(words[i] == "->" && !own)
      fds.insert(std::stoi(words[i - 1]));
  }
  return fds;
}

static std::vector<std::string> split(const std::string &text)
{
  std::vector<std::string> words;
  std::size_t at = 0;
  while((at = text.find_first_not_of(" \n", at)) != std::string::npos)
  {
    const auto end = text.find_first_of(" \n", at);
    words.push_back(text.substr(at, end - at));
    at = end;
  }
  return words;
}

// the probe, exec'd as the solver of a session
static std::set<int> session_fds()
{
  smt2_live_sessiont session{{"ls", "-l", "/proc/self/fd"}};
  return listed_fds(smt2_live_session_probet::answers(session));
}

TEST_CASE(
  "a live solver inherits only stdin, stdout and stderr",
  "[core][solvers][smt2]")
{
  const std::set<int> standard{0, 1, 2};
  const int leaked = dup(STDIN_FILENO); // not close-on-exec
  REQUIRE(leaked > 2);
  SECTION("the probe sees a descriptor that is not closed")
  {
    int out[2];
    REQUIRE(pipe(out) == 0);
    const pid_t child = fork();
    if(child == 0)
    {
      dup2(out[1], STDOUT_FILENO);
      close(out[0]);
      close(out[1]);
      execlp("ls", "ls", "-l", "/proc/self/fd", nullptr);
      _exit(127);
    }
    close(out[1]);
    std::string listing;
    char buffer[4096];
    ssize_t got;
    while((got = read(out[0], buffer, sizeof(buffer))) > 0)
      listing.append(buffer, static_cast<std::size_t>(got));
    close(out[0]);
    waitpid(child, nullptr, 0);
    REQUIRE(listed_fds(split(listing)).count(leaked) == 1);
  }
  SECTION("with the close_range system call")
  {
    const pid_t child = fork();
    if(child == 0)
      _exit(static_cast<int>(smt2_close_fds_from(3)));
    int status;
    waitpid(child, &status, 0);
    // the release gate requires the system call; elsewhere it is reported
    if(WEXITSTATUS(status) != int(smt2_fds_closedt::CLOSE_RANGE))
      WARN("the close_range system call is not available; the loop ran");
    REQUIRE(WEXITSTATUS(status) != int(smt2_fds_closedt::FAILED));
    REQUIRE(session_fds() == standard);
  }
#  ifdef SYS_close_range
  SECTION("when the system call reports ENOSYS")
  {
    // as on Linux before 5.9: a seccomp filter in a child of the test
    const pid_t child = fork();
    if(child == 0)
    {
      struct sock_filter filter[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(struct seccomp_data, nr)),
        BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, SYS_close_range, 0, 1),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | ENOSYS),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)};
      struct sock_fprog program = {
        static_cast<unsigned short>(sizeof(filter) / sizeof(filter[0])),
        filter};
      if(
        prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 ||
        syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &program) != 0)
      {
        _exit(77);
      }
      const bool closed =
        fcntl(leaked, F_GETFD) >= 0 &&
        smt2_close_fds_from(leaked) == smt2_fds_closedt::LOOP &&
        fcntl(leaked, F_GETFD) < 0;
      _exit(closed && session_fds() == standard ? 0 : 1);
    }
    int status;
    waitpid(child, &status, 0);
    REQUIRE(WIFEXITED(status));
    if(WEXITSTATUS(status) == 77)
      WARN("SKIPPED: seccomp is not available, the ENOSYS path is untested");
    else
      REQUIRE(WEXITSTATUS(status) == 0);
  }
#  endif
  close(leaked);
}

TEST_CASE(
  "a live session keeps the caller's SIGPIPE state",
  "[core][solvers][smt2]")
{
  auto pending = []
  {
    sigset_t set;
    sigemptyset(&set);
    return sigpending(&set) == 0 && sigismember(&set, SIGPIPE) == 1;
  };
  auto blocked = []
  {
    sigset_t set;
    sigprocmask(SIG_SETMASK, nullptr, &set);
    return sigismember(&set, SIGPIPE) == 1;
  };
  auto write_to_exited_child = []
  {
    smt2_live_sessiont session{{"true"}};
    usleep(200000);
    return smt2_live_session_probet::send(session, std::string(1 << 20, ' '));
  };
  sigset_t pipe_signal;
  sigemptyset(&pipe_signal);
  sigaddset(&pipe_signal, SIGPIPE);
  SECTION("blocked, with a SIGPIPE pending on entry")
  {
    sigprocmask(SIG_BLOCK, &pipe_signal, nullptr);
    raise(SIGPIPE);
    REQUIRE_FALSE(write_to_exited_child());
    REQUIRE(pending());
    REQUIRE(blocked());
    const struct timespec zero = {0, 0};
    sigtimedwait(&pipe_signal, nullptr, &zero);
    sigprocmask(SIG_UNBLOCK, &pipe_signal, nullptr);
  }
  SECTION("unblocked")
  {
    REQUIRE_FALSE(write_to_exited_child());
    REQUIRE_FALSE(pending());
    REQUIRE_FALSE(blocked());
  }
}
#endif

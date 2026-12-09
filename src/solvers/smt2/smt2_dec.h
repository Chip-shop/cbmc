/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_SOLVERS_SMT2_SMT2_DEC_H
#define CPROVER_SOLVERS_SMT2_SMT2_DEC_H

#include "smt2_conv.h"

#include <chrono>
#include <memory>
#include <string>
#include <string_view>
#include <vector>

class message_handlert;

/// One live solver process (e.g., `yices-smt2 --incremental`) that receives
/// a base body once and then one scoped query after another (see
/// smt2_dect::set_live_session). All writes and reads of a check are
/// bounded by the deadline that the caller sets for it; every scope change
/// is acknowledged and every answer is checked exactly. On a timeout, EOF,
/// write failure or unexpected answer, the owned child is killed and
/// reaped, and the session stays dead. Linux only; elsewhere the session
/// never starts. Requires file descriptors 0, 1 and 2 to be open.
class smt2_live_sessiont
{
public:
  explicit smt2_live_sessiont(const std::vector<std::string> &argv);
  ~smt2_live_sessiont();
  smt2_live_sessiont(const smt2_live_sessiont &) = delete;
  smt2_live_sessiont &operator=(const smt2_live_sessiont &) = delete;

  /// The solver process runs and no answer was wrong
  bool ok() const;
  /// The session ended because a deadline passed
  bool timed_out() const
  {
    return deadline_passed;
  }
  /// Set by whoever started the session when its solver process could not
  /// start for lack of memory; a failed solve on it then counts as out of
  /// memory (smt2_dect::solver_out_of_memory)
  bool start_out_of_memory = false;
  /// Bound every write and read until the next call, e.g., one check
  void set_deadline(std::chrono::steady_clock::time_point _deadline)
  {
    deadline = _deadline;
  }

private:
  friend class smt2_dect;
  friend struct smt2_live_session_probet; // the unit test
  class processt;
  std::unique_ptr<processt> process;
  std::chrono::steady_clock::time_point deadline =
    std::chrono::steady_clock::time_point::max();
  bool deadline_passed = false;
  // the base body has been sent
  bool primed = false;
  // received bytes that do not form a complete answer yet, and the state
  // of the scan over them
  std::string pending;
  struct framet
  {
    std::size_t scanned = 0, start = 0, depth = 0;
    bool in_string = false, in_bar = false, in_atom = false, escape = false;
    // a ')' without a '(' was received
    bool malformed = false;
  } frame;

  /// Write \p text, reading what the solver answers meanwhile
  bool send(std::string_view text);
  /// Read until \p dest holds \p responses complete top-level answers
  bool receive(std::size_t responses, std::vector<std::string> &dest);
  /// Nothing but whitespace was received after the last answer taken
  bool drained() const;
  void kill();
  void take_responses(std::vector<std::string> &dest);
};

class smt2_stringstreamt
{
protected:
  smt2_output_streamt stringstream;
};

/*! \brief Decision procedure interface for various SMT 2.x solvers
*/
class smt2_dect : protected smt2_stringstreamt, public smt2_convt
{
public:
  smt2_dect(
    const namespacet &_ns,
    const std::string &_benchmark,
    const std::string &_notes,
    const std::string &_logic,
    solvert _solver,
    const std::string &_solver_binary_or_empty,
    message_handlert &_message_handler)
    : smt2_convt(_ns, _benchmark, _notes, _logic, _solver, stringstream),
      solver_binary_or_empty(_solver_binary_or_empty),
      message_handler(_message_handler)
  {
  }

  /// Continue from the conversion of \p base, e.g., one query on top of a
  /// resident base. This object writes its own conversion to its own body and
  /// writes the body of \p base before it in each query. \p base must
  /// outlive this object and must not be used while it exists.
  smt2_dect(const smt2_dect &base, message_handlert &_message_handler)
    : smt2_stringstreamt(),
      smt2_convt(base),
      solver_binary_or_empty(base.solver_binary_or_empty),
      message_handler(_message_handler),
      body_prefix(original_body(base)),
      // before the redirection below clears the stream state
      prefix_state(base.stringstream.rdstate()),
      base_rdbuf(out.rdbuf(stringstream.rdbuf()))
  {
  }

  ~smt2_dect() override
  {
    // fallback: a query scope that end_live_query did not close leaves
    // the session in an unknown state
    if(live != nullptr && live_scope)
      live->kill();
    if(body_prefix != nullptr)
    {
      // rdbuf() clears the state; keep a failed base failed
      out.rdbuf(base_rdbuf);
      out.setstate(prefix_state);
    }
  }

  std::string decision_procedure_text() const override;

  /// True if writing the SMT2 query failed because an allocation failed
  /// (`std::bad_alloc`). The failure is latched: that solve and every later
  /// one return D_ERROR, so this remains true.
  bool query_out_of_memory() const
  {
    return query_allocation_failed;
  }

  /// True if a solver process exited with an error after reporting that it
  /// ran out of memory, e.g. under an address-space limit, or if the live
  /// session's solver could not start for lack of memory.
  bool solver_out_of_memory() const
  {
    return solver_allocation_failed || (live && live->start_out_of_memory);
  }

  /// Run the solves of this continuation on \p session instead of a solver process per solve. The
  /// query is one scope on the session; each solve is a nested scope.
  void set_live_session(std::shared_ptr<smt2_live_sessiont> session)
  {
    PRECONDITION(body_prefix != nullptr);
    live = std::move(session);
  }

  /// the size of the SMT2 body written so far
  std::size_t body_size() const
  {
    return stringstream.size();
  }

  /// Close the query's scope on the live session and check the answer;
  /// false (and the session is dead) when that fails
  bool end_live_query();

protected:
  std::string solver_binary_or_empty;
  message_handlert &message_handler;
  resultt dec_solve(const exprt &) override;

  resultt read_result(std::istream &in);

private:
  // Once output fails, the cached formula may lack part of an assertion.
  bool query_output_failed = false;
  // The output failure was a std::bad_alloc.
  bool query_allocation_failed = false;
  // A solver process reported running out of memory.
  bool solver_allocation_failed = false;
  // continuing from a base (see above)
  static const smt2_output_streamt *original_body(const smt2_dect &base)
  {
    // one original file-based base, checked before any redirection
    PRECONDITION(base.body_prefix == nullptr);
    PRECONDITION(!base.use_element_queries());
    return &base.stringstream;
  }
  const smt2_output_streamt *body_prefix = nullptr;
  std::ios::iostate prefix_state = std::ios::goodbit;
  std::streambuf *base_rdbuf = nullptr;
  // a live session (see set_live_session)
  std::shared_ptr<smt2_live_sessiont> live;
  std::size_t live_sent = 0;
  bool live_scope = false;
  resultt live_solve(const smt2_output_streamt &footer);
};

#endif // CPROVER_SOLVERS_SMT2_SMT2_DEC_H

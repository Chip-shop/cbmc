/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/


#ifndef CPROVER_SOLVERS_SMT2_SMT2_DEC_H
#define CPROVER_SOLVERS_SMT2_SMT2_DEC_H

#include "smt2_conv.h"

class message_handlert;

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

  std::string decision_procedure_text() const override;

  /// True if writing the SMT2 query failed because an allocation failed
  /// (`std::bad_alloc`). The failure is latched: that solve and every later
  /// one return D_ERROR, so this remains true.
  bool query_out_of_memory() const
  {
    return query_allocation_failed;
  }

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
};

#endif // CPROVER_SOLVERS_SMT2_SMT2_DEC_H

/*******************************************************************\

Module: SMT2 live sessions: file descriptors of the solver process

\*******************************************************************/

/// \file
/// Internal to smt2_dec.cpp and its unit test; not part of the interface.

#ifndef CPROVER_SOLVERS_SMT2_SMT2_DEC_FDS_H
#define CPROVER_SOLVERS_SMT2_SMT2_DEC_FDS_H

enum class smt2_fds_closedt
{
  CLOSE_RANGE,
  LOOP,
  FAILED
};

/// Close the file descriptors from \p first upwards: with the close_range
/// system call, or, where it fails (e.g., ENOSYS before Linux 5.9), one by
/// one. Called in the child of a live session before exec. Returns the
/// path taken.
smt2_fds_closedt smt2_close_fds_from(int first);

#endif // CPROVER_SOLVERS_SMT2_SMT2_DEC_FDS_H

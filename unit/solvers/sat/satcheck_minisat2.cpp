/*******************************************************************\

Module: Unit tests for satcheck_minisat2

Author: Peter Schrammel

\*******************************************************************/

/// \file
/// Unit tests for satcheck_minisat2

#ifdef HAVE_MINISAT2

#  include <testing-utils/use_catch.h>

#  include <solvers/prop/literal.h>
#  include <solvers/sat/satcheck_minisat2.h>
#  include <util/cout_message.h>

SCENARIO("satcheck_minisat2", "[core][solvers][sat][satcheck_minisat2]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);

  GIVEN("A satisfiable formula f")
  {
    satcheck_minisat_no_simplifiert satcheck(message_handler);
    literalt f = satcheck.new_variable();
    satcheck.l_set_to_true(f);

    THEN("is indeed satisfiable")
    {
      REQUIRE(satcheck.prop_solve() == propt::resultt::P_SATISFIABLE);
    }
    THEN("is unsatisfiable under a false assumption")
    {
      bvt assumptions;
      assumptions.push_back(const_literal(false));
      REQUIRE(
        satcheck.prop_solve(assumptions) == propt::resultt::P_UNSATISFIABLE);
    }
  }

  GIVEN("An unsatisfiable formula f && !f")
  {
    satcheck_minisat_no_simplifiert satcheck(message_handler);
    literalt f = satcheck.new_variable();
    satcheck.l_set_to_true(satcheck.land(f, !f));

    THEN("is indeed unsatisfiable")
    {
      REQUIRE(satcheck.prop_solve() == propt::resultt::P_UNSATISFIABLE);
    }
  }

  GIVEN("An unsatisfiable formula false implied by a")
  {
    satcheck_minisat_no_simplifiert satcheck(message_handler);
    literalt a = satcheck.new_variable();
    literalt a_implies_false = satcheck.lor(!a, const_literal(false));
    satcheck.l_set_to_true(a_implies_false);

    THEN("is indeed unsatisfiable under assumption a")
    {
      bvt assumptions;
      assumptions.push_back(a);
      REQUIRE(
        satcheck.prop_solve(assumptions) == propt::resultt::P_UNSATISFIABLE);
    }
    THEN("is still unsatisfiable under assumption a and true")
    {
      bvt assumptions;
      assumptions.push_back(const_literal(true));
      assumptions.push_back(a);
      REQUIRE(
        satcheck.prop_solve(assumptions) == propt::resultt::P_UNSATISFIABLE);
    }
    THEN("becomes satisfiable when assumption a is lifted")
    {
      bvt assumptions;
      REQUIRE(
        satcheck.prop_solve(assumptions) == propt::resultt::P_SATISFIABLE);
    }
  }
}

#  ifndef _WIN32
#    include <signal.h>
#    include <unistd.h>

static void test_alarm_handler(int, siginfo_t *, void *)
{
}

/// the SIGALRM action is the test's: its handler, flags and mask
static bool test_action_installed()
{
  struct sigaction action = {};
  sigaction(SIGALRM, nullptr, &action);
  return (action.sa_flags & SA_SIGINFO) != 0 &&
         action.sa_sigaction == test_alarm_handler &&
         sigismember(&action.sa_mask, SIGUSR1) == 1;
}

SCENARIO(
  "satcheck_minisat2 time limit",
  "[core][solvers][sat][satcheck_minisat2]")
{
  console_message_handlert message_handler;
  message_handler.set_verbosity(0);
  struct sigaction previous = {}, action = {};
  action.sa_sigaction = test_alarm_handler;
  action.sa_flags = SA_SIGINFO;
  sigemptyset(&action.sa_mask);
  sigaddset(&action.sa_mask, SIGUSR1);
  sigaction(SIGALRM, &action, &previous);

  GIVEN("11 pigeons in 10 holes, enabled by a guard")
  {
    satcheck_minisat_no_simplifiert satcheck(message_handler);
    const literalt guard = satcheck.new_variable();
    std::vector<bvt> in(11);
    for(auto &pigeon : in)
    {
      for(int hole = 0; hole < 10; hole++)
        pigeon.push_back(satcheck.new_variable());
      bvt clause = pigeon;
      clause.push_back(!guard);
      satcheck.lcnf(clause);
    }
    for(int hole = 0; hole < 10; hole++)
      for(std::size_t i = 0; i < in.size(); i++)
        for(std::size_t j = i + 1; j < in.size(); j++)
          satcheck.lcnf({!in[i][hole], !in[j][hole]});
    satcheck.set_time_limit_seconds(1);

    THEN("an interrupted solve cancels its alarm and restores the action")
    {
      REQUIRE(satcheck.prop_solve({guard}) == propt::resultt::P_ERROR);
      REQUIRE(alarm(0) == 0);
      REQUIRE(test_action_installed());
    }
    THEN("so does a solve that finishes")
    {
      REQUIRE(satcheck.prop_solve({!guard}) == propt::resultt::P_SATISFIABLE);
      REQUIRE(alarm(0) == 0);
      REQUIRE(test_action_installed());
    }
  }

  sigaction(SIGALRM, &previous, nullptr);
}
#  endif

#endif

/*******************************************************************\

Module: Unit test for run.h/run.cpp

Author: Michael Tautschnig

\*******************************************************************/

#include <testing-utils/use_catch.h>

#include <util/run.h>
#include <util/tempfile.h>

#include <fstream>
#include <sstream>

#ifdef __linux__
#  include <fcntl.h>
#  include <pthread.h>
#  include <sys/resource.h>
#  include <unistd.h>

#  include <cstring>

// While set, a forked child gets a soft address-space limit at its current
// size, so that any allocation of new memory in it fails.
static bool limit_forked_child = false;

struct limit_forked_childt
{
  limit_forked_childt()
  {
    limit_forked_child = true;
  }
  ~limit_forked_childt()
  {
    limit_forked_child = false;
  }
};

static void limit_child_to_current_size()
{
  if(!limit_forked_child)
    return;
  char status[4096] = {};
  const int fd = open("/proc/self/status", O_RDONLY);
  if(fd < 0)
    return;
  const auto size = read(fd, status, sizeof(status) - 1);
  close(fd);
  const char *vm = size > 0 ? std::strstr(status, "VmSize:") : nullptr;
  if(vm == nullptr)
    return;
  rlimit limit;
  getrlimit(RLIMIT_AS, &limit);
  limit.rlim_cur = static_cast<rlim_t>(std::strtoull(vm + 7, nullptr, 10)) * 1024;
  setrlimit(RLIMIT_AS, &limit);
}
#endif

SCENARIO("shell_quote() escaping", "[core][util][run]")
{
#ifdef _WIN32
  REQUIRE(shell_quote("foo.bar") == "foo.bar");
  REQUIRE(shell_quote("foo&bar") == "\"foo&bar\"");
  REQUIRE(shell_quote("foo(bar)") == "\"foo(bar)\"");
  REQUIRE(shell_quote("foo\"bar") == "\"foo\"\"bar\"");
#else
  REQUIRE(shell_quote("foo.bar") == "foo.bar");
  REQUIRE(shell_quote("foo/bar") == "foo/bar");
  REQUIRE(shell_quote("--foo") == "--foo");
  REQUIRE(shell_quote("") == "''");
  REQUIRE(shell_quote("foo\nbar") == "'foo\nbar'");
  REQUIRE(shell_quote("foo(bar)") == "'foo(bar)'");
  REQUIRE(shell_quote("foo'bar") == "'foo'\\'''bar'");
#endif
}

SCENARIO("run() error reporting", "[core][util][run]")
{
  GIVEN("A command invoking a non-existent executable")
  {
    temporary_filet tmp_stderr("tmp.txt", "");

    int result =
      run("no-such-binary", {"no-such-binary"}, "", "", tmp_stderr());

    THEN("run returns a non-zero exit code")
    {
      REQUIRE(result != 0);
    }
    THEN("run provides an error message")
    {
      std::ifstream read_output{tmp_stderr()};
      std::string line;
      REQUIRE(std::getline(read_output, line));
#ifdef _WIN32
      // strip terminating \r
      REQUIRE(
        Catch::trim(line) == "The system cannot find the file specified.");
#else
      REQUIRE(line == "execvp no-such-binary failed");
#endif
    }
  }
}

#ifdef __linux__
SCENARIO(
  "run() starts a child that cannot allocate before exec",
  "[core][util][run]")
{
  static bool registered = false;
  if(!registered)
  {
    pthread_atfork(nullptr, nullptr, limit_child_to_current_size);
    registered = true;
  }
  // arguments too large for the free memory the child inherits, within the
  // exec limits (128 KiB per argument, ARG_MAX in total)
  std::vector<std::string> argv{"printf", "%s"};
  std::string large;
  for(char c = 'a'; c < 'a' + 15; ++c)
  {
    argv.emplace_back(120 << 10, c);
    large += argv.back();
  }

  GIVEN("output redirected to a file")
  {
    temporary_filet tmp_stdout("tmp.txt", "");
    int result;
    {
      limit_forked_childt limit;
      result = run("printf", argv, "", tmp_stdout(), "");
    }
    REQUIRE(result == 0);
    std::ifstream in{tmp_stdout()};
    std::stringstream text;
    text << in.rdbuf();
    REQUIRE(text.str() == large);
  }
  GIVEN("output to a stream")
  {
    std::ostringstream text;
    int result;
    {
      limit_forked_childt limit;
      result = run("printf", argv, "", text, "");
    }
    REQUIRE(result == 0);
    REQUIRE(text.str() == large);
  }
}
#endif

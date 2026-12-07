// Author: lichye

/// \file
/// SMT2 in-memory output stream.

#ifndef CPROVER_SOLVERS_SMT2_SMT2_OUTPUT_STREAM_H
#define CPROVER_SOLVERS_SMT2_SMT2_OUTPUT_STREAM_H

#include <exception>
#include <new>
#include <sstream>

/// Retain an allocation exception that ostream reports only as badbit.
/// The solver can inspect it after assertion conversion and before writing a
/// problem file, even if the stream state has been cleared in the meantime.
class smt2_output_streamt : public std::ostream
{
public:
  smt2_output_streamt() : std::ostream(nullptr)
  {
    rdbuf(&buffer);
  }

  /// A copy starts empty: a continuing smt2_dect writes its own suffix
  smt2_output_streamt(const smt2_output_streamt &) : smt2_output_streamt()
  {
  }

  std::string str() const
  {
    return buffer.str();
  }

  void str(const std::string &value)
  {
    buffer.str(value);
  }

  /// Write the append-only output directly from its buffer.
  void write_to(std::ostream &destination) const
  {
    buffer.write_to(destination);
  }

  /// The number of bytes written so far
  std::size_t size() const
  {
    return buffer.size();
  }

  /// The bytes written so far (valid until the next write)
  const char *data() const
  {
    return buffer.data();
  }

  void rethrow_allocation_failure() const
  {
    if(buffer.allocation_failure)
      std::rethrow_exception(buffer.allocation_failure);
  }

private:
  struct buffert final : std::stringbuf
  {
    buffert() : std::stringbuf(std::ios::out)
    {
    }

    std::exception_ptr allocation_failure;

    void write_to(std::ostream &destination) const
    {
      if(pptr() != pbase())
        destination.write(pbase(), pptr() - pbase());
    }

    std::size_t size() const
    {
      return static_cast<std::size_t>(pptr() - pbase());
    }

    const char *data() const
    {
      return pbase();
    }

  protected:
    int_type overflow(int_type c) override
    try
    {
      return std::stringbuf::overflow(c);
    }
    catch(const std::bad_alloc &)
    {
      allocation_failure = std::current_exception();
      throw;
    }

    std::streamsize xsputn(const char *s, std::streamsize count) override
    try
    {
      return std::stringbuf::xsputn(s, count);
    }
    catch(const std::bad_alloc &)
    {
      allocation_failure = std::current_exception();
      throw;
    }
  };

  buffert buffer;
};

#endif // CPROVER_SOLVERS_SMT2_SMT2_OUTPUT_STREAM_H

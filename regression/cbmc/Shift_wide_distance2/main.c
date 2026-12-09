int main()
{
  // a 64-bit distance of at least 2^32 for a 32-bit operand
  unsigned x;
  unsigned long long d;
  __CPROVER_assume(d >= 0x100000000ull);
  __CPROVER_assert((x << d) == 0, "x << d is 0");
  __CPROVER_assert((x >> d) == 0, "x >> d is 0");
  return 0;
}

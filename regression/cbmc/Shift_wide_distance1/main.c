int main()
{
  // a 65-bit distance of at least 2^64: the shift stages of the bit-level encoding
  unsigned __int128 x = 1;
  unsigned __CPROVER_bitvector[65] d;
  __CPROVER_assume(d >= ((unsigned __CPROVER_bitvector[65])1 << 64));
  __CPROVER_assert((x << d) == 0, "x << d is 0");

  // a constant distance above INT_MAX
  unsigned long long y;
  __CPROVER_assert((y << 0x80000000ull) == 0, "y << 2^31 is 0");
  __CPROVER_assert((y >> 0x80000000ull) == 0, "y >> 2^31 is 0");
  return 0;
}

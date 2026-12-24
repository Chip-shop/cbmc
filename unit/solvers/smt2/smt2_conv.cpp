// Author: Diffblue Ltd.

/// \file
/// Unit tests for smt2_convt

#include <util/arith_tools.h>
#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/c_types.h>
#include <util/ieee_float.h>
#include <util/invariant.h>
#include <util/mathematical_expr.h>
#include <util/mathematical_types.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/run.h>
#include <util/std_expr.h>
#include <util/symbol_table.h>
#include <util/tempfile.h>

#include <solvers/smt2/smt2_conv.h>
#include <solvers/smt2/smt2_dec.h>
#include <solvers/smt2/smt2_output_stream.h>
#include <solvers/smt2/smt2_parser.h>
#include <testing-utils/use_catch.h>

#include <algorithm>
#include <array>
#include <filesystem>
#include <fstream>
#include <sstream>

#ifdef __linux__
#  include <sys/resource.h>
#  include <sys/wait.h>

#  include <unistd.h>
#endif

TEST_CASE("SMT2 body stream keeps unclassified failures", "[core][solvers][smt2]")
{
  smt2_output_streamt out;
  out << "(assert (= x " << 1 << "))\n";
  CHECK(out.str() == "(assert (= x 1))\n");

  out.setstate(std::ios::badbit);
  CHECK(out.bad());
  CHECK_NOTHROW(out.rethrow_allocation_failure());

  out.clear();
  out.str({});
  out << "(check-sat)\n";
  CHECK(out.str() == "(check-sat)\n");
}

TEST_CASE(
  "SMT2 body stream can be replayed while growing",
  "[core][solvers][smt2]")
{
  smt2_output_streamt body;
  std::ostringstream first, second, third;
  body.write_to(first);
  CHECK(first.good());
  CHECK(first.str().empty());

  body << "(assert true)\n";
  body.write_to(first);
  body.write_to(second);
  CHECK(first.str() == "(assert true)\n");
  CHECK(second.str() == first.str());

  body << "(assert false)\n";
  body.write_to(third);
  CHECK(third.str() == "(assert true)\n(assert false)\n");
}

TEST_CASE(
  "smt2_convt::convert_identifier character escaping.",
  "[core][solvers][smt2]")
{
  const std::string no_escaping_characters =
    "abcdefghijklmnopqrstuvwxyz0123456789$";
  CHECK(
    smt2_convt::convert_identifier(no_escaping_characters) ==
    no_escaping_characters);
  CHECK(smt2_convt::convert_identifier("\\") == "|&92;|");
  CHECK(smt2_convt::convert_identifier("|") == "|&124;|");
  CHECK(smt2_convt::convert_identifier("&") == "&");
}

/// Helper: extract the "(assert ...)" line from SMT2 output of set_to
static std::string get_assert(const exprt &red_expr)
{
  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  std::ostringstream out;
  smt2_convt conv(ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out);
  conv.set_to(red_expr, true);
  std::string result = out.str();
  auto pos = result.find("(assert ");
  REQUIRE(pos != std::string::npos);
  // strip trailing newline
  auto end = result.find_last_not_of('\n');
  return result.substr(pos, end - pos + 1);
}

TEST_CASE("smt2_convt reduction operators", "[core][solvers][smt2]")
{
  unsignedbv_typet u2(2);
  symbol_exprt sym("x", u2);

  SECTION("reduction_and")
  {
    REQUIRE(get_assert(reduction_and_exprt{sym}) == "(assert (= x (_ bv3 2)))");
  }

  SECTION("reduction_nand")
  {
    REQUIRE(
      get_assert(reduction_nand_exprt{sym}) ==
      "(assert (not (= x (_ bv3 2))))");
  }

  SECTION("reduction_or")
  {
    REQUIRE(
      get_assert(reduction_or_exprt{sym}) == "(assert (not (= x (_ bv0 2))))");
  }

  SECTION("reduction_nor")
  {
    REQUIRE(get_assert(reduction_nor_exprt{sym}) == "(assert (= x (_ bv0 2)))");
  }

  SECTION("reduction_xor")
  {
    REQUIRE(
      get_assert(reduction_xor_exprt{sym}) ==
      "(assert (let ((?rop x)) "
      "(= (bvxor ((_ extract 0 0) ?rop) ((_ extract 1 1) ?rop)) #b1)))");
  }

  SECTION("reduction_xnor")
  {
    REQUIRE(
      get_assert(reduction_xnor_exprt{sym}) ==
      "(assert (not (let ((?rop x)) "
      "(= (bvxor ((_ extract 0 0) ?rop) ((_ extract 1 1) ?rop)) #b1))))");
  }

  SECTION("reduction_xor 1-bit")
  {
    symbol_exprt sym1("y", unsignedbv_typet(1));
    REQUIRE(get_assert(reduction_xor_exprt{sym1}) == "(assert (= y #b1))");
  }

  SECTION("reduction_and 1-bit")
  {
    symbol_exprt sym1("y", unsignedbv_typet(1));
    REQUIRE(
      get_assert(reduction_and_exprt{sym1}) == "(assert (= y (_ bv1 1)))");
  }

  SECTION("reduction_or 1-bit")
  {
    symbol_exprt sym1("y", unsignedbv_typet(1));
    REQUIRE(
      get_assert(reduction_or_exprt{sym1}) == "(assert (not (= y (_ bv0 1))))");
  }
}

TEST_CASE(
  "smt2_convt no unary concat for zero-width operand",
  "[core][solvers][smt2]")
{
  unsignedbv_typet u8{8};
  unsignedbv_typet u0{0};
  symbol_exprt x{"x", u8};
  symbol_exprt z{"z", u0};

  // concat of a zero-width and a non-zero-width operand should emit
  // the non-zero-width operand directly, not (concat x)
  concatenation_exprt concat{{z, x}, u8};
  REQUIRE(get_assert(equal_exprt{concat, x}) == "(assert (= x x))");
}

TEST_CASE("smt2_convt range encoding", "[core][solvers][smt2]")
{
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  null_message_handlert message_handler;
  smt2_dect smt2_dec(
    ns,
    "unit test",
    "",
    "QF_AUFBV",
    smt2_dect::solvert::Z3,
    "",
    message_handler);

  GIVEN("An unsatisfiable formula over range-typed variables")
  {
    integer_range_typet range_type{0, 2}; // {0,...,2}
    symbol_exprt a{"a", range_type};
    smt2_dec << notequal_exprt{a, from_integer(0, range_type)};
    smt2_dec << notequal_exprt{a, from_integer(1, range_type)};
    smt2_dec << notequal_exprt{a, from_integer(2, range_type)};

    THEN("the SMT2 solver says it's UNSAT")
    {
      REQUIRE(smt2_dec() == decision_proceduret::resultt::D_UNSATISFIABLE);
    }
  }
}

TEST_CASE(
  "smt2_convt::flatten2bv FPA-encoded float constant",
  "[core][solvers][smt2]")
{
  // Drive `flatten2bv` on a `floatbv` constant under a solver that
  // enables the SMT-LIB FloatingPoint theory (use_FPA_theory == true).
  // This pins the constant branch of the new flatten2bv handler:
  // the constant's IEEE-754 interchange bit pattern is emitted as a
  // bit-vector literal.  Without the fix, the back-end aborts here
  // with `INVARIANT(!use_FPA_theory, ...)`.
  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  // CPROVER_SMT2 sets use_FPA_theory = true at construction time.
  smt2_convt conv{
    ns, "test", "", "QF_AUFBV", smt2_convt::solvert::CPROVER_SMT2, out};

  // double 1.0 -> 0x3FF0000000000000 = 4607182418800017408.
  ieee_float_valuet f{ieee_float_spect::double_precision()};
  f.from_double(1.0);
  const constant_exprt fp_const = f.to_expr();

  // Place the constant in a single-member union so that the back-end
  // takes a flat-of-float path:
  //   convert_typecast(union -> bv64)
  //     -> convert_expr(union_exprt)
  //     -> convert_union
  //     -> flatten2bv(float)  <- exercises the new code
  const union_typet u_type{
    {struct_union_typet::componentt{"d", fp_const.type()}}};
  const union_exprt u_expr{"d", fp_const, u_type};

  const unsignedbv_typet u64{64};
  const constant_exprt expected =
    from_integer(mp_integer{"4607182418800017408"}, u64);

  conv.set_to(equal_exprt{typecast_exprt{u_expr, u64}, expected}, true);

  REQUIRE(out.str().find("(_ bv4607182418800017408 64)") != std::string::npos);
}

/// Helper: build an application of a CPROVER string/regex built-in function
/// over the given SMT-LIB-native operands.
static function_application_exprt string_builtin_app(
  const irep_idt &fn,
  std::vector<exprt> args,
  const typet &codomain)
{
  std::vector<typet> domain;
  for(const auto &a : args)
    domain.push_back(a.type());
  return function_application_exprt{
    symbol_exprt{fn, mathematical_function_typet{domain, codomain}},
    std::move(args)};
}

TEST_CASE(
  "smt2_convt string and regex operator lowering",
  "[core][solvers][smt2]")
{
  const typet string_type{ID_string};
  const typet regex_type{ID_regex};
  const symbol_exprt s1{"s1", string_type};
  const symbol_exprt s2{"s2", string_type};

  SECTION("string literal escapes only the double quote")
  {
    // value is: a " b \ c  -- the backslash must stay literal. Wrap in a
    // boolean op so set_to does not attempt a (width-based) equality split.
    const constant_exprt c{"a\"b\\c", string_type};
    const auto contains_c = string_builtin_app(
      ID_cprover_string_contains_func, {s1, c}, bool_typet{});
    REQUIRE(
      get_assert(contains_c) == "(assert (str.contains s1 \"a\"\"b\\c\"))");
  }

  SECTION("concat lowers to str.++")
  {
    const auto concat =
      string_builtin_app(ID_cprover_string_concat_func, {s1, s2}, string_type);
    const auto contains_concat = string_builtin_app(
      ID_cprover_string_contains_func, {concat, s1}, bool_typet{});
    REQUIRE(
      get_assert(contains_concat) ==
      "(assert (str.contains (str.++ s1 s2) s1))");
  }

  SECTION("contains lowers to str.contains")
  {
    const auto contains = string_builtin_app(
      ID_cprover_string_contains_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(contains) == "(assert (str.contains s1 s2))");
  }

  SECTION("is_prefix lowers to str.prefixof")
  {
    const auto pref = string_builtin_app(
      ID_cprover_string_is_prefix_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(pref) == "(assert (str.prefixof s1 s2))");
  }

  SECTION("in_regex/to_regex lower to str.in_re/str.to_re")
  {
    const auto re =
      string_builtin_app(ID_cprover_string_to_regex_func, {s2}, regex_type);
    const auto in = string_builtin_app(
      ID_cprover_string_in_regex_func, {s1, re}, bool_typet{});
    REQUIRE(get_assert(in) == "(assert (str.in_re s1 (str.to_re s2)))");
  }

  SECTION("regex star lowers to re.*")
  {
    const auto re =
      string_builtin_app(ID_cprover_string_to_regex_func, {s1}, regex_type);
    const auto star =
      string_builtin_app(ID_cprover_regex_star_func, {re}, regex_type);
    const auto in = string_builtin_app(
      ID_cprover_string_in_regex_func, {s2, star}, bool_typet{});
    REQUIRE(get_assert(in) == "(assert (str.in_re s2 (re.* (str.to_re s1))))");
  }

  SECTION("startswith/endswith swap operands to prefixof/suffixof")
  {
    const auto sw = string_builtin_app(
      ID_cprover_string_startswith_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(sw) == "(assert (str.prefixof s2 s1))");
    const auto ew = string_builtin_app(
      ID_cprover_string_endswith_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(ew) == "(assert (str.suffixof s2 s1))");
  }

  SECTION("is_empty lowers to equality with the empty string")
  {
    const auto empty =
      string_builtin_app(ID_cprover_string_is_empty_func, {s1}, bool_typet{});
    REQUIRE(get_assert(empty) == "(assert (= s1 \"\"))");
  }

  SECTION("index_of defaults the start offset to 0 / passes it through")
  {
    const typet int_type{ID_integer};
    // 2-arg form: offset padded with 0; wrapped so set_to sees a boolean.
    const auto idx2 =
      string_builtin_app(ID_cprover_string_index_of_func, {s1, s2}, int_type);
    const auto at2 =
      string_builtin_app(ID_cprover_string_char_at_func, {s1, idx2}, s1.type());
    const auto c2 = string_builtin_app(
      ID_cprover_string_contains_func, {at2, s1}, bool_typet{});
    REQUIRE(
      get_assert(c2) ==
      "(assert (str.contains (str.at s1 (str.indexof s1 s2 0)) s1))");
    // 3-arg form: explicit offset (here str.len s2) passed through.
    const auto len =
      string_builtin_app(ID_cprover_string_length_func, {s2}, int_type);
    const auto idx3 = string_builtin_app(
      ID_cprover_string_index_of_func, {s1, s2, len}, int_type);
    const auto at3 =
      string_builtin_app(ID_cprover_string_char_at_func, {s1, idx3}, s1.type());
    const auto c3 = string_builtin_app(
      ID_cprover_string_contains_func, {at3, s1}, bool_typet{});
    REQUIRE(
      get_assert(c3) ==
      "(assert (str.contains (str.at s1 (str.indexof s1 s2 (str.len s2))) "
      "s1))");
  }

  SECTION("regex opt/diff lower to re.opt/re.diff")
  {
    const auto re1 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s1}, regex_type);
    const auto re2 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s2}, regex_type);
    const auto opt =
      string_builtin_app(ID_cprover_regex_opt_func, {re1}, regex_type);
    const auto in_opt = string_builtin_app(
      ID_cprover_string_in_regex_func, {s2, opt}, bool_typet{});
    REQUIRE(
      get_assert(in_opt) == "(assert (str.in_re s2 (re.opt (str.to_re s1))))");
    const auto diff =
      string_builtin_app(ID_cprover_regex_diff_func, {re1, re2}, regex_type);
    const auto in_diff = string_builtin_app(
      ID_cprover_string_in_regex_func, {s1, diff}, bool_typet{});
    REQUIRE(
      get_assert(in_diff) ==
      "(assert (str.in_re s1 (re.diff (str.to_re s1) (str.to_re s2))))");
  }

  SECTION("string operators substring/char_at/replace/length/equal")
  {
    const typet int_type{ID_integer};
    const exprt c0 = from_integer(0, int_type);
    const exprt c3 = from_integer(3, int_type);
    const auto substr = string_builtin_app(
      ID_cprover_string_substring_func, {s1, c0, c3}, string_type);
    const auto c_sub = string_builtin_app(
      ID_cprover_string_contains_func, {substr, s1}, bool_typet{});
    REQUIRE(
      get_assert(c_sub) == "(assert (str.contains (str.substr s1 0 3) s1))");

    const auto at =
      string_builtin_app(ID_cprover_string_char_at_func, {s1, c0}, string_type);
    const auto c_at = string_builtin_app(
      ID_cprover_string_contains_func, {at, s1}, bool_typet{});
    REQUIRE(get_assert(c_at) == "(assert (str.contains (str.at s1 0) s1))");

    const auto repl = string_builtin_app(
      ID_cprover_string_replace_func, {s1, s2, s1}, string_type);
    const auto c_repl = string_builtin_app(
      ID_cprover_string_contains_func, {repl, s2}, bool_typet{});
    REQUIRE(
      get_assert(c_repl) ==
      "(assert (str.contains (str.replace s1 s2 s1) s2))");

    const auto len =
      string_builtin_app(ID_cprover_string_length_func, {s2}, int_type);
    const auto at_len = string_builtin_app(
      ID_cprover_string_char_at_func, {s1, len}, string_type);
    const auto c_len = string_builtin_app(
      ID_cprover_string_contains_func, {at_len, s1}, bool_typet{});
    REQUIRE(
      get_assert(c_len) ==
      "(assert (str.contains (str.at s1 (str.len s2)) s1))");

    const auto eq =
      string_builtin_app(ID_cprover_string_equal_func, {s1, s2}, bool_typet{});
    REQUIRE(get_assert(eq) == "(assert (= s1 s2))");
  }

  SECTION("regex range/concat/plus/union/inter/comp operators")
  {
    const auto re1 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s1}, regex_type);
    const auto re2 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s2}, regex_type);
    auto in = [&](const exprt &re)
    {
      return string_builtin_app(
        ID_cprover_string_in_regex_func, {s1, re}, bool_typet{});
    };
    REQUIRE(
      get_assert(in(string_builtin_app(
        ID_cprover_regex_range_func, {s1, s2}, regex_type))) ==
      "(assert (str.in_re s1 (re.range s1 s2)))");
    REQUIRE(
      get_assert(in(string_builtin_app(
        ID_cprover_regex_concat_func, {re1, re2}, regex_type))) ==
      "(assert (str.in_re s1 (re.++ (str.to_re s1) (str.to_re s2))))");
    REQUIRE(
      get_assert(in(
        string_builtin_app(ID_cprover_regex_plus_func, {re1}, regex_type))) ==
      "(assert (str.in_re s1 (re.+ (str.to_re s1))))");
    REQUIRE(
      get_assert(in(string_builtin_app(
        ID_cprover_regex_union_func, {re1, re2}, regex_type))) ==
      "(assert (str.in_re s1 (re.union (str.to_re s1) (str.to_re s2))))");
    REQUIRE(
      get_assert(in(string_builtin_app(
        ID_cprover_regex_inter_func, {re1, re2}, regex_type))) ==
      "(assert (str.in_re s1 (re.inter (str.to_re s1) (str.to_re s2))))");
    REQUIRE(
      get_assert(in(
        string_builtin_app(ID_cprover_regex_comp_func, {re1}, regex_type))) ==
      "(assert (str.in_re s1 (re.comp (str.to_re s1))))");
  }

  SECTION("nullary regex operators all/allchar/none")
  {
    auto in = [&](const irep_idt &id)
    {
      return string_builtin_app(
        ID_cprover_string_in_regex_func,
        {s1, string_builtin_app(id, {}, regex_type)},
        bool_typet{});
    };
    REQUIRE(
      get_assert(in(ID_cprover_regex_all_func)) ==
      "(assert (str.in_re s1 re.all))");
    REQUIRE(
      get_assert(in(ID_cprover_regex_allchar_func)) ==
      "(assert (str.in_re s1 re.allchar))");
    REQUIRE(
      get_assert(in(ID_cprover_regex_none_func)) ==
      "(assert (str.in_re s1 re.none))");
  }

  SECTION("re.loop lowers to the indexed ((_ re.loop lo hi) r) operator")
  {
    const typet int_type{ID_integer};
    const auto re1 =
      string_builtin_app(ID_cprover_string_to_regex_func, {s1}, regex_type);
    const auto loop = string_builtin_app(
      ID_cprover_regex_loop_func,
      {re1, from_integer(2, int_type), from_integer(5, int_type)},
      regex_type);
    const auto in = string_builtin_app(
      ID_cprover_string_in_regex_func, {s1, loop}, bool_typet{});
    REQUIRE(
      get_assert(in) ==
      "(assert (str.in_re s1 ((_ re.loop 2 5) (str.to_re s1))))");
  }

  SECTION("refined-string (array) operand is rejected by the soundness guard")
  {
    // An application carrying the refined-string (char-array) representation
    // must not be lowered natively here -- it requires --refine-strings.
    const array_typet char_array{
      unsignedbv_typet{8}, from_integer(4, size_type())};
    const symbol_exprt arr{"arr", char_array};
    const auto contains = string_builtin_app(
      ID_cprover_string_contains_func, {arr, s2}, bool_typet{});
    REQUIRE_THROWS(get_assert(contains));
  }
}

TEST_CASE(
  "smt2_convt mathematical integer div/mod truncate toward zero",
  "[core][solvers][smt2]")
{
  const typet string_type{ID_string};
  const typet int_type{ID_integer};
  const symbol_exprt s1{"s1", string_type};

  // Wrap the (Int-returning) div/mod inside a boolean str.contains so set_to
  // emits a plain assertion we can pin exactly.
  auto in_str = [&](const exprt &idx)
  {
    const auto at = string_builtin_app(
      ID_cprover_string_char_at_func, {s1, idx}, string_type);
    return string_builtin_app(
      ID_cprover_string_contains_func, {at, s1}, bool_typet{});
  };

  SECTION("integer div truncates toward zero ((-3) div 2 is -1, not -2)")
  {
    const div_exprt d{from_integer(-3, int_type), from_integer(2, int_type)};
    REQUIRE(
      get_assert(in_str(d)) ==
      "(assert (str.contains (str.at s1 (let ((?da (- 3)) (?db 2)) (let ((?dq "
      "(div (ite (< ?da 0) (- ?da) ?da) (ite (< ?db 0) (- ?db) ?db)))) (ite (= "
      "(< ?da 0) (< ?db 0)) ?dq (- ?dq))))) s1))");
  }

  SECTION("integer mod takes the sign of the dividend ((-3) mod 2 is -1)")
  {
    const mod_exprt m{from_integer(-3, int_type), from_integer(2, int_type)};
    REQUIRE(
      get_assert(in_str(m)) ==
      "(assert (str.contains (str.at s1 (let ((?ma (- 3)) (?mb 2)) (let ((?mr "
      "(mod (ite (< ?ma 0) (- ?ma) ?ma) (ite (< ?mb 0) (- ?mb) ?mb)))) (ite (< "
      "?ma 0) (- ?mr) ?mr)))) s1))");
  }

  SECTION("natural div/mod use plain SMT-LIB div/mod")
  {
    const typet nat_type{ID_natural};
    const div_exprt d{from_integer(7, nat_type), from_integer(3, nat_type)};
    REQUIRE(
      get_assert(in_str(d)) ==
      "(assert (str.contains (str.at s1 (div 7 3)) s1))");
    const mod_exprt m{from_integer(7, nat_type), from_integer(3, nat_type)};
    REQUIRE(
      get_assert(in_str(m)) ==
      "(assert (str.contains (str.at s1 (mod 7 3)) s1))");
  }
}

TEST_CASE(
  "smt2_convt declares a regex-typed value with the RegLan sort",
  "[core][solvers][smt2]")
{
  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  std::ostringstream out;
  smt2_convt conv(ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out);
  const symbol_exprt s{"s", typet{ID_string}};
  const symbol_exprt re{"re", typet{ID_regex}};
  const auto in =
    string_builtin_app(ID_cprover_string_in_regex_func, {s, re}, bool_typet{});
  conv.set_to(in, true);
  REQUIRE(out.str().find("RegLan") != std::string::npos);
}

/// Subclass exposing the protected \ref smt2_convt::walk_array_tree method so
/// the array-model parse direction can be exercised directly.
class array_tree_smt2_convt : public smt2_convt
{
public:
  using smt2_convt::smt2_convt;
  using smt2_convt::walk_array_tree;
};

/// Helper: build an irept node carrying just an id.
static irept smt_node(const irep_idt &id)
{
  irept node;
  node.id(id);
  return node;
}

TEST_CASE(
  "smt2_convt::walk_array_tree skips non-constant store indices",
  "[core][solvers][smt2]")
{
  // A solver may return an array model whose store term carries a
  // non-constant index (e.g. for unbounded or non-integer-keyed arrays).
  // walk_array_tree must skip such an entry rather than abort in
  // to_constant_expr, while still collecting the well-formed entries.
  //
  // Put invariants into throwing mode: without the is_constant() guard,
  // to_constant_expr fails via an INVARIANT that aborts the unit binary by
  // default; throwing mode turns that into an exception REQUIRE_NOTHROW can
  // report as a clean test failure.
  const cbmc_invariants_should_throwt invariants_throw;

  // The index is parsed against type.size().type(); a bool-typed size makes
  // a plain symbol index parse to a non-constant (nil) expression, which is
  // the case the guard handles. (parse_rec coerces arithmetic index types to
  // constants, so a non-constant index can only arise from a non-arithmetic
  // index type.)
  const signedbv_typet element_type{32};
  const array_typet array_type{element_type, symbol_exprt{"n", bool_typet{}}};

  // (as const <type> 0): a well-formed default entry, collected at index -1
  // without going through index parsing.
  irept as_const_header;
  as_const_header.get_sub().push_back(smt_node("as"));
  as_const_header.get_sub().push_back(smt_node("const"));
  as_const_header.get_sub().push_back(irept{}); // type info, unused here
  irept as_const_node;
  as_const_node.get_sub().push_back(as_const_header);
  as_const_node.get_sub().push_back(smt_node("0")); // default value 0

  // (store (as const <type> 0) x 7): the index "x" is a plain symbol, so it
  // parses to a non-constant under the bool-typed index type and must be
  // dropped.
  irept store_node;
  store_node.get_sub().push_back(smt_node("store"));
  store_node.get_sub().push_back(as_const_node);
  store_node.get_sub().push_back(smt_node("x")); // non-constant index
  store_node.get_sub().push_back(smt_node("7")); // value, must not survive

  symbol_tablet symbol_table;
  namespacet ns{symbol_table};
  std::ostringstream out;
  array_tree_smt2_convt conv{
    ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out};

  std::unordered_map<int64_t, exprt> operands_map;
  REQUIRE_NOTHROW(conv.walk_array_tree(&operands_map, store_node, array_type));

  // The non-constant store was dropped; only the well-formed default remains.
  REQUIRE(operands_map.size() == 1);
  REQUIRE(operands_map.count(-1) == 1);
}

TEST_CASE(
  "smt2_convt::set_to of a self-referential equality",
  "[core][solvers][smt2]")
{
  // x == (x & y): a constraint on x, not a definition of x
  unsignedbv_typet u2(2);
  symbol_exprt x("x", u2), y("y", u2);

  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  std::ostringstream out;
  smt2_convt conv(ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out);
  conv.set_to(equal_exprt{x, bitand_exprt{x, y}}, true);
  std::string result = out.str();

  // x must be declared, not defined in terms of itself
  REQUIRE(result.find("(define-fun x ") == std::string::npos);
  REQUIRE(result.find("(declare-fun x () (_ BitVec 2))") != std::string::npos);
  REQUIRE(result.find("(assert (= x (bvand x y)))") != std::string::npos);

  SECTION("an equality without self-reference is still a definition")
  {
    std::ostringstream out2;
    smt2_convt conv2(
      ns, "test", "", "QF_BV", smt2_convt::solvert::GENERIC, out2);
    symbol_exprt z("z", u2);
    conv2.set_to(equal_exprt{z, bitand_exprt{x, y}}, true);
    REQUIRE(
      out2.str().find("(define-fun z () (_ BitVec 2) (bvand x y))") !=
      std::string::npos);
  }
}

class model_smt2_dect : public smt2_dect
{
public:
  using smt2_dect::smt2_dect;
  using smt2_dect::read_result;

  void fail_query_output()
  {
    out << "(assert (= |incomplete";
    out.setstate(std::ios::badbit);
  }

  void clear_query_stream_errors()
  {
    out.clear();
  }

  /// Append to the query body until the stream fails, writing at most
  /// \p limit bytes. Returns true if the stream failed.
  bool grow_query_body(std::size_t limit)
  {
    std::array<char, 64 * 1024> spaces;
    spaces.fill(' ');
    for(std::size_t size = 0; size < limit && out.good(); size += spaces.size())
      out.write(spaces.data(), spaces.size());
    return !out.good();
  }
};

#ifndef _WIN32
/// An executable script \p file that records each start in \p marker and
/// then runs \p body.
static void write_solver_script(
  const temporary_filet &file,
  const temporary_filet &marker,
  const std::string &body)
{
  {
    std::ofstream script(file());
    script << "#!/bin/sh\n"
           << "echo started >> " << shell_quote(marker()) << '\n'
           << body;
    script.close();
    REQUIRE(script.good());
  }
  std::filesystem::permissions(
    file(),
    std::filesystem::perms::owner_exec,
    std::filesystem::perm_options::add);
}

TEST_CASE(
  "Failed SMT2 query output prevents solver start",
  "[core][solvers][smt2]")
{
  symbol_tablet symbols;
  namespacet ns{symbols};
  null_message_handlert messages;
  temporary_filet script{"smt2-output-test-solver-", ""};
  temporary_filet marker{"smt2-output-test-marker-", ""};
  const bool element_queries = GENERATE(false, true);
  const auto backend = element_queries ? smt2_convt::solvert::BITWUZLA
                                       : smt2_convt::solvert::YICES;
  {
    std::ofstream file(script());
    file << "#!/bin/sh\n"
         << "echo started >> " << shell_quote(marker()) << '\n'
         << "echo unsat\nexit 20\n";
    file.close();
    REQUIRE(file.good());
  }
  std::filesystem::permissions(
    script(),
    std::filesystem::perms::owner_exec,
    std::filesystem::perm_options::add);
  model_smt2_dect solver(ns, "unit", "", "QF_BV", backend, script(), messages);
  solver.fail_query_output();
  CHECK(solver() == decision_proceduret::resultt::D_ERROR);
  CHECK_FALSE(solver.query_out_of_memory());
  solver.clear_query_stream_errors();
  CHECK(solver() == decision_proceduret::resultt::D_ERROR);
  CHECK_FALSE(solver.query_out_of_memory());
  CHECK(std::filesystem::file_size(marker()) == 0);
}

TEST_CASE(
  "Failed SMT2 model query prevents a second solver start",
  "[core][solvers][smt2]")
{
  symbol_tablet symbols;
  namespacet ns{symbols};
  null_message_handlert messages;
  temporary_filet script{"smt2-model-test-solver-", ""};
  temporary_filet marker{"smt2-model-test-marker-", ""};
  {
    std::ofstream file(script());
    file << "#!/bin/sh\n"
         << "echo started >> " << shell_quote(marker()) << '\n'
         << "unlink \"$1\" && mkdir \"$1\" || exit 1\n"
         << "echo sat\nexit 10\n";
    file.close();
    REQUIRE(file.good());
  }
  std::filesystem::permissions(
    script(),
    std::filesystem::perms::owner_exec,
    std::filesystem::perm_options::add);
  model_smt2_dect solver(
    ns, "unit", "", "QF_BV", smt2_convt::solvert::BITWUZLA, script(), messages);
  CHECK(solver() == decision_proceduret::resultt::D_ERROR);
  CHECK_FALSE(solver.query_out_of_memory());
  solver.clear_query_stream_errors();
  CHECK(solver() == decision_proceduret::resultt::D_ERROR);
  CHECK_FALSE(solver.query_out_of_memory());
  CHECK(
    std::filesystem::file_size(marker()) == std::string{"started\n"}.size());
}

TEST_CASE(
  "SMT2 solver failures are not reported as out of memory",
  "[core][solvers][smt2]")
{
  symbol_tablet symbols;
  namespacet ns{symbols};
  null_message_handlert messages;
  temporary_filet script{"smt2-failure-test-solver-", ""};
  temporary_filet marker{"smt2-failure-test-marker-", ""};
  const std::string reply = GENERATE(
    std::string{"echo unknown\n"},
    std::string{"echo '(error \"failed\")'\nexit 1\n"},
    std::string{"exit 1\n"});
  write_solver_script(script, marker, reply);
  model_smt2_dect solver(
    ns, "unit", "", "QF_BV", smt2_convt::solvert::YICES, script(), messages);
  CHECK(solver() == decision_proceduret::resultt::D_ERROR);
  CHECK_FALSE(solver.query_out_of_memory());
  CHECK(
    std::filesystem::file_size(marker()) == std::string{"started\n"}.size());
}
#endif

#ifdef __linux__
TEST_CASE(
  "SMT2 query body allocation failure is reported as out of memory",
  "[core][solvers][smt2]")
{
  // The address-space limit applies to the whole process, so the query runs
  // in a child process.
  symbol_tablet symbols;
  namespacet ns{symbols};
  null_message_handlert messages;
  temporary_filet script{"smt2-allocation-test-solver-", ""};
  temporary_filet marker{"smt2-allocation-test-marker-", ""};
  write_solver_script(script, marker, "echo unsat\n");
  const bool element_queries = GENERATE(false, true);
  const auto backend = element_queries ? smt2_convt::solvert::BITWUZLA
                                       : smt2_convt::solvert::YICES;

  const pid_t child = fork();
  REQUIRE(child != -1);
  if(child == 0)
  {
    // Exit status bit k is set if check k fails.
    int failed = 0;
    {
      model_smt2_dect solver(
        ns, "unit", "", "QF_BV", backend, script(), messages);

      // Allow 8 MiB more address space. Growing the query body then fails
      // to allocate its buffer, whatever the buffer's growth policy.
      constexpr std::size_t margin = 8 * 1024 * 1024;
      std::ifstream statm("/proc/self/statm");
      rlim_t pages;
      rlimit limit;
      if(!(statm >> pages) || getrlimit(RLIMIT_AS, &limit) != 0)
        _exit(64);
      limit.rlim_cur = std::min<rlim_t>(
        pages * sysconf(_SC_PAGESIZE) + margin, limit.rlim_cur);
      if(setrlimit(RLIMIT_AS, &limit) != 0)
        _exit(64);
      if(!solver.grow_query_body(16 * margin))
        _exit(65);

      solver.set_to_true(symbol_exprt{"flag", bool_typet{}});
      if(solver() != decision_proceduret::resultt::D_ERROR)
        failed |= 1;
      if(!solver.query_out_of_memory())
        failed |= 2;
      // The failure is latched for a reused solver.
      solver.clear_query_stream_errors();
      if(solver() != decision_proceduret::resultt::D_ERROR)
        failed |= 4;
      if(!solver.query_out_of_memory())
        failed |= 8;
    }
    _exit(failed);
  }

  int status;
  REQUIRE(waitpid(child, &status, 0) == child);
  REQUIRE(WIFEXITED(status));
  CHECK(WEXITSTATUS(status) == 0);
  // The solver never started.
  CHECK(std::filesystem::file_size(marker()) == 0);
}
#endif

TEST_CASE("SMT scalar and array element model replies", "[core][solvers][smt2]")
{
  symbol_tablet symbols;
  namespacet ns{symbols};
  null_message_handlert messages;
  model_smt2_dect solver(
    ns, "unit", "", "QF_AUFBV", smt2_convt::solvert::BITWUZLA, "", messages);
  const unsignedbv_typet bit{1};
  const auto zero = from_integer(0, bit);
  const symbol_exprt a{"a", array_typet{bit, from_integer(2, unsignedbv_typet{8})}};
  const auto handle = solver.handle(equal_exprt{index_exprt{a, zero}, zero});
  const std::string prefix = "sat\n((B0 #b0))\n((|&model element a 0| #b1))\n";
  using resultt = decision_proceduret::resultt;
  SECTION("the Boolean handle and a one-bit word keep their types")
  {
    std::istringstream reply(prefix + "((|&model element a 1| #b0))\n");
    REQUIRE(solver.read_result(reply) == resultt::D_SATISFIABLE);
    REQUIRE(solver.get(handle).is_false());
    const auto value = solver.get(a);
    REQUIRE(value.operands().size() == 2);
    REQUIRE(value.operands()[0] == from_integer(1, bit));
    REQUIRE(value.operands()[1] == zero);
  }
  SECTION("a truncated element reply is an error")
  {
    std::istringstream reply(prefix);
    REQUIRE(solver.read_result(reply) == resultt::D_ERROR);
  }
}

TEST_CASE("BTOR nested array extensionality and models", "[.][solvers][smt2][btor]")
{
  symbol_tablet symbols;
  namespacet ns{symbols};
  null_message_handlert messages;
  const unsignedbv_typet index_type{4}, word{2};
  const auto zero = from_integer(0, index_type);
  const auto one = from_integer(1, index_type);
  array_typet row{word, from_integer(2, index_type)};
  row.index_type_nonconst() = index_type;
  array_typet matrix{row, from_integer(2, index_type)};
  matrix.index_type_nonconst() = index_type;
  symbol_exprt a{"matrix", matrix}, b{"row", row};
  const index_exprt a0{a, zero};
  const auto backend = GENERATE(smt2_convt::solvert::BOOLECTOR, smt2_convt::solvert::BITWUZLA);
  {
    smt2_dect solver(ns, "unit", "", "QF_AUFBV", backend, "", messages);
    using resultt = decision_proceduret::resultt;
    SECTION("equal rows are interchangeable in a whole-array update")
    {
      solver << equal_exprt{a0, b};
      solver << notequal_exprt{with_exprt{a, zero, b}, a};
      REQUIRE(solver() == resultt::D_UNSATISFIABLE);
    }
    SECTION("reconstruct the two coordinates without transposition")
    {
      const auto high = from_integer(3, word);
      const auto low = from_integer(0, word);
      solver << equal_exprt{index_exprt{a0, one}, high};
      solver << equal_exprt{index_exprt{index_exprt{a, one}, zero}, low};
      REQUIRE(solver() == resultt::D_SATISFIABLE);
      const auto value = solver.get(a);
      REQUIRE(value.operands().size() == 2);
      REQUIRE(value.operands()[0].operands().at(1) == high);
      REQUIRE(value.operands()[1].operands().at(0) == low);
    }
    SECTION("an unguarded SMT read beyond the declared row retains its value")
    {
      // CBMC's SMT array index is a full bit-vector. A finite-row witness
      // cannot meet this constraint; the unrestricted encoding must retry.
      const auto far = from_integer(12, index_type);
      solver << notequal_exprt{index_exprt{a0, far}, from_integer(0, word)};
      REQUIRE(solver() == resultt::D_SATISFIABLE);
    }
  }
}

TEST_CASE(
  "smt2_convt stores a Boolean into a bit-vector array element",
  "[core][solvers][smt2]")
{
  // Yices declares the elements of a Boolean array as (_ BitVec 1)
  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  std::ostringstream out;
  smt2_convt conv(ns, "test", "", "QF_AUFBV", smt2_convt::solvert::YICES, out);
  const unsignedbv_typet index_type{8};
  array_typet array_type{bool_typet{}, from_integer(2, index_type)};
  array_type.index_type_nonconst() = index_type;
  const symbol_exprt a{"a", array_type}, b{"b", array_type};
  const symbol_exprt d{"d", bool_typet{}};
  conv.set_to_true(
    equal_exprt{b, with_exprt{a, from_integer(0, index_type), d}});

  // the declarations and the assertion, with sorts checked by the parser
  std::istringstream lines{out.str()};
  std::string text, line;
  while(std::getline(lines, line))
    if(
      line.rfind("(declare-fun", 0) == 0 || line.rfind("(define-fun", 0) == 0 ||
      line.rfind("(assert", 0) == 0)
      text += line + '\n';
  REQUIRE(text.find("(store ") != std::string::npos);
  std::istringstream in{text};
  smt2_parsert parser{in};
  REQUIRE_NOTHROW(parser.parse());
}

TEST_CASE(
  "smt2_convt stores a Boolean into a flattened array element",
  "[core][solvers][smt2]")
{
  // without datatypes, an array member of a struct is a bit-vector
  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  std::ostringstream out;
  smt2_convt conv(ns, "test", "", "QF_AUFBV", smt2_convt::solvert::YICES, out);
  const unsignedbv_typet index_type{8};
  array_typet array_type{bool_typet{}, from_integer(2, index_type)};
  array_type.index_type_nonconst() = index_type;
  const struct_typet struct_type{{{"a", array_type}}};
  const symbol_exprt s{"s", struct_type}, t{"t", struct_type};
  const symbol_exprt i{"i", index_type}, d{"d", bool_typet{}};
  conv.set_to_true(equal_exprt{
    t,
    struct_exprt{{with_exprt{member_exprt{s, "a", array_type}, i, d}},
                 struct_type}});

  std::istringstream lines{out.str()};
  std::string text, line;
  while(std::getline(lines, line))
    if(
      line.rfind("(declare-fun", 0) == 0 || line.rfind("(define-fun", 0) == 0 ||
      line.rfind("(assert", 0) == 0)
      text += line + '\n';
  REQUIRE(text.find("distance?") != std::string::npos);
  std::istringstream in{text};
  smt2_parsert parser{in};
  REQUIRE_NOTHROW(parser.parse());
}

TEST_CASE(
  "smt2_convt lowers popcount of an element of an array literal",
  "[core][solvers][smt2]")
{
  // The array literal is defined as given, i.e., prior to simplification.
  symbol_tablet symbol_table;
  namespacet ns(symbol_table);
  std::ostringstream out;
  smt2_convt conv(ns, "test", "", "QF_AUFBV", smt2_convt::solvert::YICES, out);
  const unsignedbv_typet type{8};
  const symbol_exprt a{"a", type}, i{"i", type}, r{"r", type};
  const array_typet array_type{type, from_integer(2, type)};
  const array_exprt array{
    {plus_exprt{a, from_integer(0, type)}, a}, array_type};
  REQUIRE_NOTHROW(conv.set_to_true(
    equal_exprt{r, popcount_exprt{index_exprt{array, i}, type}}));
}

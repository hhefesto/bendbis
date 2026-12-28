import Base
import ./Cb.bend as Cb
import ./Load.bend as Ld
import ./Leaf.bend as Lf

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Native: the machine's double for the floating point libraries bendbis
# knows, in the C lane only. A library's def stays its definition: the
# checker reads it, vanilla bend runs it, and bendbis runs it too unless
# the library is one of the table's below, byte for byte. Then the spin the
# emitter writes for the def (Em4's unit.spin: the def on its unboxed
# words, an F64 as its two U32s) gets a body of a few lines of C on a
# double instead of the Bend code's, and nothing else changes: callers,
# lays and every other def are as before.
#
# What makes a native right is a square, as DESIGN's adjunction states it:
# the native's answer is the def's on every input, bit for bit, NaNs
# included (each library's NaN rule is written out below as its Bend code
# has it). The gate (test/native/) runs each native against the def as
# bendbis compiles it with BENDBIS_NATIVE=off and as vanilla bend runs it,
# on chosen and random bit patterns.
#
# A library is known by the bytes of every file its meaning rests on (the
# file and its imports, Base aside): a fingerprint (FNV-1a and djb2 over the
# bytes, and the length) for each. If one file differs at all, the library
# gets no natives and its Bend code runs: an edit can make a build slower,
# never wrong. After an edit, the gate is run again and the fingerprints
# here are updated (BENDBIS_NATIVE=show prints them).
#
# The C: x86-64's SSE2 arithmetic (what clang emits for double and float
# on x86-64 with no -march: no x87, no FMA; each native is one IEEE
# operation per statement, so there is nothing to contract), round to
# nearest even (bendbis never changes the rounding mode).
#
# BENDBIS_NATIVE: unset or "on", the natives; "off", none (the Bend code
# everywhere, the C as before natives existed); "show", the natives and,
# on stderr, each file's fingerprint and which libraries matched.

# Fingerprints
# ------------

def fp.go(xs: List<&2, U32>, a: U32, b: U32, n: U32) -> String:
  match xs:
    case Nil{}:
      U32.show(a) ++ "." ++ U32.show(b) ++ "." ++ U32.show(n)
    case Con{+x, r}:
      fp.go(r, U32.mul(U32.xor(a, x), 16777619), U32.add(U32.mul(b, 33), x), U32.add(n, 1))

def fp(xs: List<&2, U32>) -> String:
  fp.go(xs, 2166136261, 5381, 0)

# a loaded file: its fingerprint, its namespace (its defs' keys are
# ns:name), its path
type Fp is Data:
  Fp{fp: String, ns: String, path: String}

def fps.put(s: Maybe<&2, List<&2, U32>>, ns: String, path: String, acc: List<&2, Fp>) -> List<&2, Fp>:
  match s:
    case None{}:
      acc
    case Some{xs}:
      Fp{fp(xs), ns, path} <> acc

def fps.go(frs: List<&2, Ld.Fr>, acc: List<&2, Fp>) -> IO(List<&2, Fp>):
  match frs:
    case Nil{}:
      IO.pure(List<&2, Fp>, acc)
    case Con{Ld.Fr{+p, ns, al, ds, txt, fid}, r}:
      do IO<List<&2, Fp>>:
        s : Maybe<&2, List<&2, U32>> <- Ld.slurp(p)
        fps.go(r, fps.put(s, ns, p, acc))

# the namespace of the file with fingerprint k, if one was loaded (the
# list is a program's files: a hundred or so, read a few times)
def fp.ns(fs: List<&2, Fp>, +k: String) -> Maybe<&2, String>:
  match fs:
    case Nil{}:
      None{}
    case Con{Fp{f, ns, path}, r}:
      Bool.pick(Maybe<&2, String>, String.eq(f, k), Some{ns}, fp.ns(r, k))

def fps.all(+fs: List<&2, Fp>, ks: List<&2, String>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, r}:
      Bool.and(Maybe.is_some(&2, String, fp.ns(fs, k)), fps.all(fs, r))

# The C
# -----

# where an F64's two words are: a library's type is Bits{lo, hi} (LO) or
# F64{hi, lo} (HI); the spin's parameters r0.. are the fields in order, and
# its answer o[0], o[1] too
type Lay is Data:
  Lay{xlo: String, xhi: String, ylo: String, yhi: String, olo: String, ohi: String}

def LO() -> Lay:
  Lay{"r0", "r1", "r2", "r3", "o[0]", "o[1]"}

def HI() -> Lay:
  Lay{"r1", "r0", "r3", "r2", "o[1]", "o[0]"}

def P1() -> String:
  ", u32 r0"

def P2() -> String:
  ", u32 r0, u32 r1"

def P4() -> String:
  ", u32 r0, u32 r1, u32 r2, u32 r3"

def DBL() -> String:
  "  union { u64 u; double d; } x, y, z;"

def ld.x(+l: Lay) -> String:
  match l:
    case Lay{xlo, xhi, ylo, yhi, olo, ohi}:
      "  x.u = (u64)" ++ xhi ++ " << 32 | " ++ xlo ++ ";"

def ld.y(+l: Lay) -> String:
  match l:
    case Lay{xlo, xhi, ylo, yhi, olo, ohi}:
      "  y.u = (u64)" ++ yhi ++ " << 32 | " ++ ylo ++ ";"

def st.z(+l: Lay) -> List<&2, String>:
  match l:
    case Lay{xlo, xhi, ylo, yhi, olo, ohi}:
      ["  " ++ olo ++ " = (u32)z.u;", "  " ++ ohi ++ " = (u32)(z.u >> 32);", "  return 1;", "}"]

def what(+w: String) -> String:
  "  /* bendbis native (src/Native.bend): " ++ w ++ " */"

# IEEE 754's NaN rule of bend-collections' f64 and bendbis's lib/F64.bend:
# a NaN answer is the canonical quiet NaN, whatever the operands. The test
# is marked unlikely (here and in sse.pick): unmarked, clang made it a
# conditional move on the bits, the number out of its float register and
# back at every operation; marked, a branch never taken where no NaN is
def CANON() -> String:
  "  if (__builtin_expect(z.d != z.d, 0)) z.u = 0x7FF8000000000000ull;"

# z = x OP y
def c.bin(+l: Lay, w: String, op: String) -> List<&2, String>:
  List.append(&2, String, [what(w), DBL(), ld.x(l), ld.y(l), "  z.d = x.d " ++ op ++ " y.d;", CANON()], st.z(l))

# z = F(x)
def c.un(+l: Lay, w: String, f: String) -> List<&2, String>:
  List.append(&2, String, [what(w), DBL(), ld.x(l), "  z.d = " ++ f ++ "(x.d);", CANON()], st.z(l))

# a comparison: 1 or 0 (false on a NaN, but != true)
def c.cmp(+l: Lay, w: String, op: String) -> List<&2, String>:
  [what(w), DBL(), ld.x(l), ld.y(l), "  o[0] = (u32)(x.d " ++ op ++ " y.d);", "  return 1;", "}"]

def c.is_nan(+l: Lay, w: String) -> List<&2, String>:
  [what(w), DBL(), ld.x(l), "  o[0] = (u32)(x.d != x.d);", "  return 1;", "}"]

# a U32 made a double (exact)
def c.of_u32(+l: Lay, w: String) -> List<&2, String>:
  List.append(&2, String, [what(w), DBL(), "  z.d = (double)r0;"], st.z(l))

# bend-libm's Sse: x86's SSE2 NaN rule for d OP s (the destination d, the
# source s): a NaN operand comes out quieted, d's before s's; an invalid
# operation on numbers gives the real indefinite (0xFFF8...)
def sse.pick(op: String) -> List<&2, String>:
  ["  if (__builtin_expect(x.d != x.d, 0)) z.u = x.u | 0x0008000000000000ull;",
   "  else if (__builtin_expect(y.d != y.d, 0)) z.u = y.u | 0x0008000000000000ull;",
   "  else { z.d = x.d " ++ op ++ " y.d; if (__builtin_expect(z.d != z.d, 0)) z.u = 0xFFF8000000000000ull; }"]

def c.sse(+l: Lay, w: String, op: String) -> List<&2, String>:
  List.concat(&2, String, [[what(w), DBL(), ld.x(l), ld.y(l)], sse.pick(op), st.z(l)])

# bend-libm's Float32: binary32 by x86's cvtsd2ss and cvtss2sd
def c.to_bits(+l: Lay, w: String) -> List<&2, String>:
  [what(w), DBL(), "  union { u32 u; float f; } w;", ld.x(l), "  w.f = (float)x.d;", "  o[0] = w.u;", "  return 1;", "}"]

def c.of_bits(+l: Lay, w: String) -> List<&2, String>:
  List.append(&2, String, [what(w), DBL(), "  union { u32 u; float f; } w;", "  w.u = r0;", "  z.d = (double)w.f;"], st.z(l))

def c.round(+l: Lay, w: String) -> List<&2, String>:
  List.append(&2, String, [what(w), DBL(), ld.x(l), "  z.d = (double)(float)x.d;"], st.z(l))

# round(S.OP(round(a), round(b)))
def c.f32(+l: Lay, w: String, op: String) -> List<&2, String>:
  List.concat(&2, String, [[what(w), DBL(), ld.x(l), ld.y(l), "  x.d = (double)(float)x.d;", "  y.d = (double)(float)y.d;"], sse.pick(op), ["  z.d = (double)(float)z.d;"], st.z(l)])

# The table
# ---------

# a native: its def's name in its file, the spin's parameters it answers
# for (as Em4 writes them), its C body (the lines after the head's "{")
type Nd is Data:
  Nd{name: String, params: String, body: List<&2, String>}

# a library: its name, the fingerprints of the files its meaning rests on
# (the first is the file its defs are in), its natives
type Nl is Data:
  Nl{name: String, fps: List<&2, String>, defs: List<&2, Nd>}

# bend-collections' src/math/f64.bend and its imports: num, u64, w64,
# natural, pow2 (bend-collections 4a2821d, bend-libm 66d59f6's pin; the
# same bytes as AASpectra's flake reads)
def FPS.D() -> List<&2, String>:
  ["4289942830.225565444.38587", "2532015067.592232781.2722", "2360082322.1386862924.3111", "226349224.1655734438.22621", "383469783.629879707.10600", "1302552054.804576850.665"]

def D.bin(+n: String, +op: String) -> Nd:
  Nd{n, P4(), c.bin(LO(), "bend-collections f64." ++ n, op)}

def D.un(+n: String, +f: String) -> Nd:
  Nd{n, P2(), c.un(LO(), "bend-collections f64." ++ n, f)}

def D.cmp(+n: String, +op: String) -> Nd:
  Nd{n, P4(), c.cmp(LO(), "bend-collections f64." ++ n, op)}

def LIB.D() -> Nl:
  Nl{"bend-collections f64", FPS.D(), [
    D.bin("add", "+"), D.bin("sub", "-"), D.bin("mul", "*"), D.bin("div", "/"),
    D.un("sqrt", "__builtin_sqrt"), D.un("trunc", "__builtin_trunc"),
    D.un("floor", "__builtin_floor"), D.un("ceil", "__builtin_ceil"),
    D.un("round", "__builtin_rint"),
    D.cmp("lt", "<"), D.cmp("le", "<="), D.cmp("eq", "=="),
    Nd{"is_nan", P2(), c.is_nan(LO(), "bend-collections f64.is_nan")},
    Nd{"of_u32", P1(), c.of_u32(LO(), "bend-collections f64.of_u32")}]}

def S.op(+n: String, +op: String) -> Nd:
  Nd{n, P4(), c.sse(LO(), "bend-libm Sse." ++ n, op)}

def LIB.S() -> Nl:
  Nl{"bend-libm Sse", "237133081.1862271269.1789" <> FPS.D(), [
    S.op("add", "+"), S.op("sub", "-"), S.op("mul", "*"), S.op("div", "/")]}

def F.op(+n: String, +op: String) -> Nd:
  Nd{n, P4(), c.f32(LO(), "bend-libm Float32." ++ n, op)}

def LIB.F() -> Nl:
  Nl{"bend-libm Float32", "519855792.1988200784.6924" <> ("237133081.1862271269.1789" <> FPS.D()), [
    Nd{"to_bits", P2(), c.to_bits(LO(), "bend-libm Float32.to_bits")},
    Nd{"of_bits", P1(), c.of_bits(LO(), "bend-libm Float32.of_bits")},
    Nd{"round", P2(), c.round(LO(), "bend-libm Float32.round")},
    F.op("add", "+"), F.op("sub", "-"), F.op("mul", "*"), F.op("div", "/")]}

def B.bin(+n: String, +op: String) -> Nd:
  Nd{n, P4(), c.bin(HI(), "bendbis lib/F64." ++ n, op)}

def B.cmp(+n: String, +op: String) -> Nd:
  Nd{n, P4(), c.cmp(HI(), "bendbis lib/F64." ++ n, op)}

# bendbis's own F64 (`import F64`), lib/F64.bend (Base only)
def LIB.B() -> Nl:
  Nl{"bendbis lib/F64", ["2863428970.2433697858.25742"], [
    B.bin("add", "+"), B.bin("sub", "-"), B.bin("mul", "*"), B.bin("div", "/"),
    Nd{"sqrt", P2(), c.un(HI(), "bendbis lib/F64.sqrt", "__builtin_sqrt")},
    B.cmp("is_eq", "=="), B.cmp("is_ne", "!="), B.cmp("is_lt", "<"),
    B.cmp("is_le", "<="), B.cmp("is_gt", ">"), B.cmp("is_ge", ">=")]}

# bend-libm's word/f64.bend: a number in one word of 48 bits (a Nat in the
# term itself: sign, 9 bits of exponent, 38 of fraction), every operation
# binary64's on the exact operands and rounded to the word. A spin's
# number is its Term (r0, r1), its answer o[0]; the C is the def's, step
# for step: the word made a double (w.ld: to_real), the operation as
# bend-collections' native has it, the double rounded to the word (w.st:
# of_real; every NaN is the word's one NaN, so no canonical NaN between)
def PT1() -> String:
  ", Term r0"

def PT2() -> String:
  ", Term r0, Term r1"

# V.u = the binary64 of the word T
def w.ld(v: String, +t: String) -> String:
  "  { u64 m = " ++ t ++ " & 0x7FFFFFFFFFFFull, E = m >> 38; " ++ v ++ ".u = (" ++ t ++ " >> 47 & 1) << 63 | (E == 0 ? 0ull : E == 511 ? 2047ull : E + 776) << 52 | (m & 0x3FFFFFFFFFull) << 14; }"

# o[0] = the word nearest z (ties to even; below the least normal a zero,
# past the largest an infinity)
def w.st() -> List<&2, String>:
  ["  { u64 f = z.u & 0xFFFFFFFFFFFFFull, s = z.u >> 63 << 47, t = f & 16383, r = (f >> 14) + (u64)(t > 8192 || (t == 8192 && (f >> 14 & 1)));",
   "    u32 c = (u32)(z.u >> 52) & 2047;",
   "    if (__builtin_expect(c - 777u < 510u, 1)) o[0] = s + ((u64)(c - 776u) << 38) + r;",
   "    else if (c == 2047) o[0] = f == 0 ? s + 0x7FC000000000ull : 0x7FE000000000ull;",
   "    else if (c > 1286) o[0] = s + 0x7FC000000000ull;",
   "    else if (c == 776) o[0] = r == 1ull << 38 ? s + (1ull << 38) : s;",
   "    else o[0] = s; }",
   "  return 1;", "}"]

def W.what(n: String) -> String:
  what("bend-libm word f64." ++ n)

def W.bin(+n: String, +op: String) -> Nd:
  Nd{n, PT2(), List.append(&2, String, [W.what(n), DBL(), w.ld("x", "r0"), w.ld("y", "r1"), "  z.d = x.d " ++ op ++ " y.d;"], w.st())}

def W.un(+n: String, +f: String) -> Nd:
  Nd{n, PT1(), List.append(&2, String, [W.what(n), DBL(), w.ld("x", "r0"), "  z.d = " ++ f ++ "(x.d);"], w.st())}

def W.cmp(+n: String, +op: String) -> Nd:
  Nd{n, PT2(), [W.what(n), DBL(), w.ld("x", "r0"), w.ld("y", "r1"), "  o[0] = (u32)(x.d " ++ op ++ " y.d);", "  return 1;", "}"]}

# an answer that is one expression of the words
def W.is(+n: String, +ps: String, +c: String) -> Nd:
  Nd{n, ps, [W.what(n), "  o[0] = " ++ c ++ ";", "  return 1;", "}"]}

# word/f64.bend (bend-libm), then what it converts through:
# bend-collections' f64 and its imports (FPS.D)
def LIB.W() -> Nl:
  Nl{"bend-libm word f64", "3072009451.2154612375.8829" <> FPS.D(), [
    W.bin("add", "+"), W.bin("sub", "-"), W.bin("mul", "*"), W.bin("div", "/"),
    W.un("sqrt", "__builtin_sqrt"), W.un("trunc", "__builtin_trunc"),
    W.un("floor", "__builtin_floor"), W.un("ceil", "__builtin_ceil"),
    W.un("round", "__builtin_rint"),
    W.cmp("lt", "<"), W.cmp("le", "<="), W.cmp("eq", "=="),
    Nd{"to_real", PT1(), [W.what("to_real"), DBL(), w.ld("z", "r0"), "  o[0] = (u32)z.u;", "  o[1] = (u32)(z.u >> 32);", "  return 1;", "}"]},
    Nd{"word_hi", PT1(), [W.what("word_hi"), DBL(), w.ld("z", "r0"), "  o[0] = (u32)(z.u >> 32);", "  return 1;", "}"]},
    Nd{"word_lo", PT1(), [W.what("word_lo"), "  o[0] = (u32)(r0 << 14);", "  return 1;", "}"]},
    Nd{"of_real", P2(), List.append(&2, String, [W.what("of_real"), DBL(), "  z.u = (u64)r1 << 32 | r0;"], w.st())},
    Nd{"of_bits", P2(), List.append(&2, String, [W.what("of_bits"), DBL(), "  z.u = (u64)r0 << 32 | r1;"], w.st())},
    Nd{"of_u32", P1(), List.append(&2, String, [W.what("of_u32"), DBL(), "  z.d = (double)r0;"], w.st())},
    W.is("signbit", PT1(), "(u32)(r0 >> 47 & 1)"),
    W.is("mag", PT1(), "r0 & 0x7FFFFFFFFFFFull"),
    W.is("neg", PT1(), "(r0 & 0xFFFFFFFFFFFFull) ^ 0x800000000000ull"),
    W.is("abs", PT1(), "r0 & 0x7FFFFFFFFFFFull"),
    W.is("copysign", PT2(), "(r0 & 0x7FFFFFFFFFFFull) | (r1 & 0x800000000000ull)"),
    W.is("is_nan", PT1(), "(u32)((r0 & 0x7FFFFFFFFFFFull) > 0x7FC000000000ull)"),
    W.is("is_inf", PT1(), "(u32)((r0 & 0x7FFFFFFFFFFFull) == 0x7FC000000000ull)"),
    W.is("is_finite", PT1(), "(u32)((r0 & 0x7FFFFFFFFFFFull) < 0x7FC000000000ull)"),
    W.is("is_zero", PT1(), "(u32)((r0 & 0x7FFFFFFFFFFFull) == 0)")]}

def LIBS() -> List<&2, Nl>:
  [LIB.D(), LIB.S(), LIB.F(), LIB.B(), LIB.W()]

# The natives, as entries of the emitter's map (Cb.Bk's ef, keyed
# "native " ++ the def's key: no def's key has a space)
# -----------------------------------------------------------------

def key(ns: String, name: String) -> String:
  "native " ++ ns ++ ":" ++ name

def nds.put(+ns: String, ds: List<&2, Nd>, m: Map<&2, Cb.Ef>) -> Map<&2, Cb.Ef>:
  match ds:
    case Nil{}:
      m
    case Con{Nd{name, params, body}, r}:
      nds.put(ns, r, Map.set(&2, Cb.Ef, m, key(ns, name), Cb.Ef{params, String.join(body, "\n"), None{}}))

def nl.ns(+fs: List<&2, Fp>, ks: List<&2, String>) -> Maybe<&2, String>:
  match ks:
    case Nil{}:
      None{}
    case Con{+k, r}:
      Bool.pick(Maybe<&2, String>, fps.all(fs, k <> r), fp.ns(fs, k), None{})

def nl.at(ns: Maybe<&2, String>, ds: List<&2, Nd>, m: Map<&2, Cb.Ef>) -> Map<&2, Cb.Ef>:
  match ns:
    case None{}:
      m
    case Some{n}:
      nds.put(n, ds, m)

def nls.put(+fs: List<&2, Fp>, ls: List<&2, Nl>, m: Map<&2, Cb.Ef>) -> Map<&2, Cb.Ef>:
  match ls:
    case Nil{}:
      m
    case Con{Nl{name, ks, ds}, r}:
      nls.put(fs, r, nl.at(nl.ns(fs, ks), ds, m))

# BENDBIS_NATIVE=show's lines
def show.fps(fs: List<&2, Fp>) -> List<&2, String>:
  match fs:
    case Nil{}:
      []
    case Con{Fp{f, ns, path}, r}:
      ("native: file " ++ f ++ " " ++ path ++ " (" ++ ns ++ ")") <> show.fps(r)

def show.nl.at(+name: String, ns: Maybe<&2, String>) -> String:
  match ns:
    case None{}:
      "native: library " ++ name ++ ": no (a file missing or not as gated)"
    case Some{n}:
      "native: library " ++ name ++ ": yes, in " ++ n

def show.nls(+fs: List<&2, Fp>, ls: List<&2, Nl>) -> List<&2, String>:
  match ls:
    case Nil{}:
      []
    case Con{Nl{name, ks, ds}, r}:
      show.nl.at(name, nl.ns(fs, ks)) <> show.nls(fs, r)

def show(z: Bool, +fs: List<&2, Fp>) -> IO(Unit):
  match z:
    case False{}:
      IO.pure(Unit, Unit{})
    case True{}:
      IO.print_err(String.join(List.append(&2, String, show.fps(fs), show.nls(fs, LIBS())), "\n"))

def mode.of(r: Result<&1, &1, U32 & String, String>) -> String:
  match r:
    case Done{v}:
      v
    case Fail{e}:
      "on"

# Huge pages
# ----------
#
# The runtime reserves its heap and its stack with mmap and the kernel
# backs them with 4 KB pages: a program whose values are lists walks a
# heap of many such pages, and a miss of the address cache (the TLB) at
# every few nodes was a fifth of a fit's time (AASpectra's project 11:
# 383 million misses in 19 s; 19.8 s -> 15.6 s with this, the same bytes).
# So with the natives on, the C asks for 2 MB pages (madvise's
# MADV_HUGEPAGE: transparent huge pages, where the kernel has them on
# "madvise" or "always"; elsewhere the call fails and nothing changes).
# The runtime's text is upstream's, untouched: the shim goes in its first
# hole, after the includes, and names mmap. Only the anonymous mappings
# (the heap, the stack), and only on Linux, off the GPU's compilers.
# BENDBIS_NATIVE=off: no shim, the C as upstream's.

def THP.KEY() -> String:
  "bendbis thp"

def THP.C() -> String:
  String.join([
    "",
    "// bendbis (src/Native.bend): the heap and the stack on 2 MB pages",
    "#if !defined(__METAL_VERSION__) && !BEND_RTC && defined(__linux__) && defined(MADV_HUGEPAGE)",
    "static void* bendbis_mmap(void* at, size_t n, int prot, int flags, int fd, off_t off) {",
    "  void* p = mmap(at, n, prot, flags, fd, off);",
    "  if (p != MAP_FAILED && (flags & MAP_ANON) != 0) {",
    "    madvise(p, n, MADV_HUGEPAGE);",
    "  }",
    "  return p;",
    "}",
    "#define mmap bendbis_mmap",
    "#endif",
    ""], "\n")

def thp.put(m: Map<&2, Cb.Ef>) -> Map<&2, Cb.Ef>:
  Map.set(&2, Cb.Ef, m, THP.KEY(), Cb.Ef{"", THP.C(), None{}})

def natives.go(+md: String, +fs: List<&2, Fp>, +m: Map<&2, Cb.Ef>) -> IO(Map<&2, Cb.Ef>):
  do IO<Map<&2, Cb.Ef>>:
    u : Unit <- show(String.eq(md, "show"), fs)
    return Bool.pick(Map<&2, Cb.Ef>, String.eq(md, "off"), m, thp.put(nls.put(fs, LIBS(), m)))

# the emitter's map with the natives of each library loaded as gated
def natives(frs: List<&2, Ld.Fr>, m: Map<&2, Cb.Ef>) -> IO(Map<&2, Cb.Ef>):
  do IO<Map<&2, Cb.Ef>>:
    r : Result<&1, &1, U32 & String, String> <- IO.get_env("BENDBIS_NATIVE")
    l : Result<&1, &1, U32 & String, String> <- IO.get_env("BENDBIS_LEAF")
    fs : List<&2, Fp> <- fps.go(frs, Nil{})
    natives.go(mode.of(r), fs, Lf.put(l, m))

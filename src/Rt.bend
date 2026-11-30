import Base
import ../lib/F64.bend as F

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Rt: the runtime's natives, on the values a run holds (milestone 4)
# ===================================================================
#
# Base declares some functions as laws with no body: F32's arithmetic, its
# comparisons, F32.show, F32.bits, U32.to_f32, F32.to_u32, F32.from_nat.
# bend.ts's evaluator leaves a call of one stuck (a pure main prints it so),
# and comp.ts's runtime answers it (its NATIVE table, the JS lane that
# `bend FILE` runs). These are the meanings of those answers, as functions
# of the literals' bits, written once here so that the evaluator
# (Wnf.bend, in a run) and the laws (lib/SPEC.bend) speak of the same thing.
#
# An F32 is its 32 bits. The JS lane holds an F32 as a double whose value is
# an F32's (Math.fround after each operation); a double holds the exact sum,
# difference, product, quotient and square root of two F32s rounded once
# more than an F32 could hold, so rounding it again to an F32 is the
# correctly rounded result (2p + 2 <= 53, p = 24), the one Base's F32
# operations on the host's floats give. A NaN read back as bits is
# 0x7FC00000 (JavaScriptCore purifies every NaN it holds), so every NaN an
# operation gives is that one.

def QNAN() -> U32:
  2143289344

def is_nan(+u: U32) -> Bool:
  Bool.and(U32.is_eq((u .&. 2139095040 : U32), 2139095040), U32.is_ne((u .&. 8388607 : U32), 0))

def canon(+u: U32) -> U32:
  Bool.pick(U32, is_nan(u), QNAN(), u)

def of(u: U32) -> F32:
  F.f32.of_bits(u)

def bits(x: F32) -> U32:
  canon(F.f32.bits(x))

# Arithmetic
# ----------

# Math.pow's IEEE fix-up (comp.ts): pow(1, y) and pow(-1, +-inf) are 1
def pow.one(+a: U32, +b: U32) -> Bool:
  Bool.or(U32.is_eq(a, 1065353216), Bool.and(U32.is_eq(a, 3212836864), U32.is_eq((b .&. 2147483647 : U32), 2139095040)))

def pow(+a: U32, +b: U32) -> U32:
  Bool.pick(U32, pow.one(a, b), 1065353216, bits(F32.pow(of(a), of(b))))

# F32.add (code 1), sub, mul, div, mod, pow, atan2 (7)
def f2(+n: U32, +a: U32, +b: U32) -> U32:
  match n:
    case 1:
      bits(F32.add(of(a), of(b)))
    case 2:
      bits(F32.sub(of(a), of(b)))
    case 3:
      bits(F32.mul(of(a), of(b)))
    case 4:
      bits(F32.div(of(a), of(b)))
    case 5:
      bits(F32.mod(of(a), of(b)))
    case 6:
      pow(a, b)
    case _:
      bits(F32.atan2(of(a), of(b)))

# F32.is_eq (code 11), is_ne, is_lt, is_le, is_gt, is_ge (16)
def cmp(+n: U32, +a: U32, +b: U32) -> Bool:
  match n:
    case 11:
      F32.is_eq(of(a), of(b))
    case 12:
      F32.is_ne(of(a), of(b))
    case 13:
      F32.is_lt(of(a), of(b))
    case 14:
      F32.is_le(of(a), of(b))
    case 15:
      F32.is_gt(of(a), of(b))
    case _:
      F32.is_ge(of(a), of(b))

# F32.neg (code 21), abs, sqrt, exp, log, log2, log10, sin, cos, tan, asin,
# acos, atan, sinh, cosh, tanh, floor, ceil, trunc (39)
def f1(+n: U32, +a: U32) -> U32:
  match n:
    case 21:
      canon((a .^. 2147483648 : U32))
    case 22:
      canon((a .&. 2147483647 : U32))
    case 23:
      bits(F32.sqrt(of(a)))
    case 24:
      bits(F32.exp(of(a)))
    case 25:
      bits(F32.log(of(a)))
    case 26:
      bits(F32.log2(of(a)))
    case 27:
      bits(F32.log10(of(a)))
    case 28:
      bits(F32.sin(of(a)))
    case 29:
      bits(F32.cos(of(a)))
    case 30:
      bits(F32.tan(of(a)))
    case 31:
      bits(F32.asin(of(a)))
    case 32:
      bits(F32.acos(of(a)))
    case 33:
      bits(F32.atan(of(a)))
    case 34:
      bits(F32.sinh(of(a)))
    case 35:
      bits(F32.cosh(of(a)))
    case 36:
      bits(F32.tanh(of(a)))
    case 37:
      bits(F32.floor(of(a)))
    case 38:
      bits(F32.ceil(of(a)))
    case _:
      bits(F32.trunc(of(a)))

# (Bend evaluates both arms of a Bool.pick: an arm computed from a U32
# difference of the wrong sign would shift or loop by 2^32 - d, so such
# choices below are matches, each arm only as asked.)

def to_u32.sh(z: Bool, +ex: U32, +m: U32) -> U32:
  match z:
    case True{}:
      (m << U32.to_nat((ex - 150 : U32)) : U32)
    case False{}:
      (m >> U32.to_nat((150 - ex : U32)) : U32)

# comp.ts's F32.to_u32: floor(x) for 1 <= x < 2^32, else 0 (NaN too)
def to_u32.at(z: Bool, +ex: U32, +m: U32) -> U32:
  match z:
    case True{}:
      to_u32.sh(U32.is_ge(ex, 150), ex, m)
    case False{}:
      0

def to_u32(+a: U32) -> U32:
  +ex = ((a >> 23n : U32) .&. 255 : U32)
  to_u32.at(Bool.and(U32.is_eq((a >> 31n : U32), 0), Bool.and(U32.is_ge(ex, 127), U32.is_lt(ex, 159))), ex, ((a .&. 8388607 : U32) .|. 8388608 : U32))

# Math.fround(u), u a U32 or a Nat below 2^32
def of_u32(u: U32) -> U32:
  bits(U32.to_f32(u))

# Decimals to the nearest F32, rounded once (bend.ts's f32_round)
# ---------------------------------------------------------------

# (-1)^s * m * 2^(e - OFF) to the nearest F32's bits, ties to even
def round32(+s: U32, m: List<&2, U32>, e: U32) -> U32:
  match m:
    case Nil{}:
      s
    case Con{h, t}:
      F.enc32(s, F.rd(F.fmt32(), Con{h, t}, e))

def of_nat.qr(r: Nat & Nat) -> U32:
  (q, m) = r
  round32(0, F.big.of2(U32.from_nat(q), U32.from_nat(m)), F.OFF())

# Math.fround(n), n a Nat up to 2^48 - 1, rounded once
def of_nat(n: Nat) -> U32:
  of_nat.qr(Nat.divmod(n, Nat.mul(65536n, 65536n)))

def pow10(+k: Nat) -> List<&2, U32>:
  F.big.mul(F.big.pow5(k, F.big.one()), F.big.shl(U32.from_nat(k), F.big.one()))

# a / b * 2^(e - OFF) by its quotient's bits and a sticky bit (F64's dec.down)
def dn.q(+e: U32, d: F.Qr) -> U32:
  match d:
    case F.Qr{q, r}:
      round32(0, F.big.add(F.big.shl(1, q), Bool.pick(List<&2, U32>, F.big.is_zero(r), Nil{}, F.big.one())), e)

def dn.at(+a: List<&2, U32>, +b: List<&2, U32>, +e: U32) -> U32:
  dn.q(e, F.big.divmod(a, b, U32.to_nat(((F.big.bits(a) - F.big.bits(b) : U32) + 1 : U32))))

def dn.s(d: List<&2, U32>, b: List<&2, U32>, +e10: U32, +s: U32) -> U32:
  dn.at(F.big.shl(s, d), b, ((e10 - s : U32) - 1 : U32))

# d * 10^(e10 - OFF), e10 < OFF: d * 2^s / 5^k, 30 bits of quotient or more
def dn(+d: List<&2, U32>, +e10: U32) -> U32:
  +b = F.big.pow5(U32.to_nat((F.OFF() - e10 : U32)), F.big.one())
  +bd = F.big.bits(d)
  +bn = (30 + F.big.bits(b) : U32)
  dn.s(d, b, e10, Bool.pick(U32, U32.is_gt(bn, bd), (bn - bd : U32), 0))

def dec32.fin(c: Bool, d: List<&2, U32>, +e10: U32) -> U32:
  match c:
    case True{}:
      round32(0, F.big.mul(d, F.big.pow5(U32.to_nat((e10 - F.OFF() : U32)), F.big.one())), e10)
    case False{}:
      dn(d, e10)

# past 10^40 infinity, below 10^-46 zero (under half the least subnormal,
# 1.4e-45), else the exact value rounded
def dec32.range(hi: Bool, lo: Bool, d: List<&2, U32>, +e10: U32) -> U32:
  match hi lo:
    case True{} _:
      2139095040
    case False{} True{}:
      0
    case False{} False{}:
      dec32.fin(U32.is_ge(e10, F.OFF()), d, e10)

# d * 10^(e10 - OFF), d below 10^nd, to the nearest F32's bits (positive)
def dec32(d: List<&2, U32>, +nd: U32, +e10: U32) -> U32:
  match d:
    case Nil{}:
      0
    case d:
      +u = (e10 + nd : U32)
      dec32.range(U32.is_ge(u, (F.OFF() + 41 : U32)), U32.is_le(u, (F.OFF() - 47 : U32)), d, e10)

# F32.show (comp.ts's f32_show)
# -----------------------------
#
# f32_show(x) is the shortest x.toExponential(p - 1), p = 1..9, that
# f32_round reads back as x, then printed as JS prints that Number: the
# digits less their trailing zeros, positional from 1e-7 to 1e21, else
# d.ddde+N. Signed exponents below are held offset by 1000.

def E0() -> U32:
  1000

# 10^(eo - 1000) * den <= num: x >= 10^E for x = num / den
def ge.p10.at(z: Bool, +num: List<&2, U32>, +den: List<&2, U32>, +eo: U32) -> Bool:
  match z:
    case True{}:
      F.big.le(F.big.mul(den, pow10(U32.to_nat((eo - E0() : U32)))), num)
    case False{}:
      F.big.le(den, F.big.mul(num, pow10(U32.to_nat((E0() - eo : U32)))))

def ge.p10(+num: List<&2, U32>, +den: List<&2, U32>, +eo: U32) -> Bool:
  ge.p10.at(U32.is_ge(eo, E0()), num, den, eo)

# the greatest E (from eo up, fuel steps) with 10^E <= x (z: 10^(eo+1) <= x)
def mag.go(fuel: Nat, z: Bool, +num: List<&2, U32>, +den: List<&2, U32>, +eo: U32) -> U32:
  match fuel z:
    case 1n+p True{}:
      mag.go(p, ge.p10(num, den, (eo + 2 : U32)), num, den, (eo + 1 : U32))
    case _ _:
      eo

# floor(log10 x), from below: log10 2 > 77/256, so the guess is at most it
def mag(+num: List<&2, U32>, +den: List<&2, U32>) -> U32:
  +d = ((F.big.bits(num) - F.big.bits(den) : U32) - 1 : U32)
  +g = Bool.pick(U32, U32.is_ge(d, 2147483648), (E0() - ((((0 - d : U32) * 78 : U32) + 255 : U32) / 256 : U32) : U32), (E0() + ((d * 77 : U32) / 256 : U32) : U32))
  mag.go(8n, ge.p10(num, den, (g - 1 : U32)), num, den, (g - 2 : U32))

# a / b rounded, a tie up (toExponential: the larger n)
def rnd.qr(+b: List<&2, U32>, d: F.Qr) -> U32:
  match d:
    case F.Qr{+q, r}:
      Bool.pick(U32, F.big.le(b, F.big.shl(1, r)), (F.big.lo32(q) + 1 : U32), F.big.lo32(q))

def rnd(+a: List<&2, U32>, +b: List<&2, U32>) -> U32:
  rnd.qr(b, F.big.divmod(a, b, U32.to_nat(((F.big.bits(a) - F.big.bits(b) : U32) + 1 : U32))))

# x / 10^(ko - 1000) rounded
def rnd.in(z: Bool, +num: List<&2, U32>, +den: List<&2, U32>, +ko: U32) -> U32:
  match z:
    case True{}:
      rnd(num, F.big.mul(den, pow10(U32.to_nat((ko - E0() : U32)))))
    case False{}:
      rnd(F.big.mul(num, pow10(U32.to_nat((E0() - ko : U32)))), den)

def rnd.at(+num: List<&2, U32>, +den: List<&2, U32>, +ko: U32) -> U32:
  rnd.in(U32.is_ge(ko, E0()), num, den, ko)

def p10u(+p: U32) -> U32:
  U32.from_nat(Nat.pow(10n, U32.to_nat(p)))

# x.toExponential(p - 1): its digits n (10^(p-1) <= n < 10^p) and the
# exponent E of its first (offset)
type Te is Data:
  Te{n: U32, eo: U32}

def te.fix(+n: U32, +p: U32, +eo: U32) -> Te:
  Bool.pick(Te, U32.is_eq(n, p10u(p)), Te{p10u((p - 1 : U32)), (eo + 1 : U32)}, Te{n, eo})

def te(+num: List<&2, U32>, +den: List<&2, U32>, +eo: U32, +p: U32) -> Te:
  te.fix(rnd.at(num, den, ((eo + 1 : U32) - p : U32)), p, eo)

# whether n * 10^(E - p + 1) reads back as the F32 bits u (positive)
def te.ok(t: Te, +p: U32, +u: U32) -> Bool:
  match t:
    case Te{+n, +eo}:
      U32.is_eq(dec32(F.big.of2(0, n), p, ((F.OFF() + ((eo + 1 : U32) - p : U32) : U32) - E0() : U32)), u)

# the first p from p up that reads back (z: p's reads back; t: p's)
def sh.go(fuel: Nat, z: Bool, +t: Te, +num: List<&2, U32>, +den: List<&2, U32>, +eo: U32, +p: U32, +u: U32) -> Te & U32:
  match fuel z:
    case 1n+q False{}:
      +t2 = te(num, den, eo, (p + 1 : U32))
      sh.go(q, te.ok(t2, (p + 1 : U32), u), t2, num, den, eo, (p + 1 : U32), u)
    case _ _:
      (t, p)

def str.cps(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{c}, t}:
      c <> str.cps(t)

# the digits less their trailing zeros
def strip.go(ds: List<&2, U32>) -> List<&2, U32>:
  match ds:
    case Con{48, t}:
      strip.go(t)
    case ds:
      ds

def strip(ds: List<&2, U32>) -> List<&2, U32>:
  List.reverse(&2, U32, strip.go(List.reverse(&2, U32, ds)))

def zeros(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      48 <> zeros(p)

def len(xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{x, t}:
      (1 + len(t) : U32)

def take(n: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match n xs:
    case 1n+p Con{x, t}:
      x <> take(p, t)
    case _ _:
      Nil{}

def drop(n: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match n xs:
    case 1n+p Con{x, t}:
      drop(p, t)
    case _ xs:
      xs

# d.ddd (or d alone), then e+N / e-N, N = E
def fmt.exp(+ds: List<&2, U32>, +eo: U32) -> List<&2, U32>:
  +mant = Bool.pick(List<&2, U32>, U32.is_le(len(ds), 1), ds, List.append(&2, U32, take(1n, ds), 46 <> drop(1n, ds)))
  +sg = Bool.pick(U32, U32.is_ge(eo, E0()), 43, 45)
  +ab = Bool.pick(U32, U32.is_ge(eo, E0()), (eo - E0() : U32), (E0() - eo : U32))
  List.append(&2, U32, mant, 101 <> sg <> str.cps(U32.show(ab)))

# JS's Number to String for 0.d1..dj * 10^N (no = N + 1000)
def fmt.small(z: Bool, +ds: List<&2, U32>, +no: U32) -> List<&2, U32>:
  match z:
    case True{}:
      48 <> 46 <> List.append(&2, U32, zeros(U32.to_nat((E0() - no : U32))), ds)
    case False{}:
      fmt.exp(ds, (no - 1 : U32))

def fmt.mid(z: Bool, +ds: List<&2, U32>, +no: U32) -> List<&2, U32>:
  match z:
    case True{}:
      List.append(&2, U32, take(U32.to_nat((no - E0() : U32)), ds), 46 <> drop(U32.to_nat((no - E0() : U32)), ds))
    case False{}:
      fmt.small(Bool.and(U32.is_gt(no, (E0() - 6 : U32)), U32.is_le(no, E0())), ds, no)

def fmt.int(z: Bool, +ds: List<&2, U32>, +j: U32, +no: U32) -> List<&2, U32>:
  match z:
    case True{}:
      List.append(&2, U32, ds, zeros(U32.to_nat((no - (E0() + j : U32) : U32))))
    case False{}:
      fmt.mid(Bool.and(U32.is_gt(no, E0()), U32.is_le(no, (E0() + 21 : U32))), ds, no)

def fmt(+ds: List<&2, U32>, +no: U32) -> List<&2, U32>:
  +j = len(ds)
  fmt.int(Bool.and(U32.is_le((E0() + j : U32), no), U32.is_le(no, (E0() + 21 : U32))), ds, j, no)

def show.te(r: Te & U32) -> List<&2, U32>:
  (t, p) = r
  match t:
    case Te{+n, +eo}:
      fmt(strip(str.cps(U32.show(n))), (eo + 1 : U32))

def show.nd(+num: List<&2, U32>, +den: List<&2, U32>, +u: U32) -> List<&2, U32>:
  +eo = mag(num, den)
  +t = te(num, den, eo, 1)
  show.te(sh.go(8n, te.ok(t, 1, u), t, num, den, eo, 1, u))

# a positive finite F32, m * 2^(e - OFF): num / den
def show.fin(z: Bool, +m: List<&2, U32>, +e: U32, +u: U32) -> List<&2, U32>:
  match z:
    case True{}:
      show.nd(F.big.shl((e - F.OFF() : U32), m), F.big.one(), u)
    case False{}:
      show.nd(m, F.big.shl((F.OFF() - e : U32), F.big.one()), u)

def show.v(x: F.Fv, +u: U32) -> List<&2, U32>:
  match x:
    case F.FNaN{}:
      [110, 97, 110]
    case F.FInf{s}:
      [105, 110, 102]
    case F.FZero{s}:
      [48]
    case F.FFin{s, +m, +e}:
      show.fin(U32.is_ge(e, F.OFF()), m, e, u)

# f32_show: "nan", "inf", "-inf", "0", "-0", or the digits
def show(+u: U32) -> List<&2, U32>:
  +a = (u .&. 2147483647 : U32)
  +body = show.v(F.f32.view(a), a)
  Bool.pick(List<&2, U32>, Bool.and(U32.is_eq((u >> 31n : U32), 1), Bool.not(is_nan(u))), 45 <> body, body)

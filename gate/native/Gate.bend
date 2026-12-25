import Base
import ../../../bend-collections/src/math/f64.bend as D
import ../../../bend-libm/Sse.bend as S
import ../../../bend-libm/Float32.bend as F
import ../../lib/F64.bend as B

# The natives' gate (src/Native.bend): every def that has a native, on
# chosen and drawn bit patterns, one line a pair x y: the inputs, then each
# def's answer as its bits. Run by vanilla bend (the defs' Bend code), by
# bendbis with BENDBIS_NATIVE=off (the same) and by bendbis with the
# natives: the three outputs must be the same bytes (gate/native/gate.sh).
#
#   Gate SEED N    SEED 0: the 32 x 32 chosen pairs; else N drawn pairs
#
# The libraries are the ones beside bendbis's checkout (~/src/bend-collections
# at 4a2821d, ~/src/bend-libm at 66d59f6, the pins of AASpectra's flake),
# and bendbis's own lib/F64.bend.

# xorshift32
def rng(+x: U32) -> U32:
  +a = U32.xor(x, U32.shln(x, 13n))
  +b = U32.xor(a, U32.shrn(a, 17n))
  U32.xor(b, U32.shln(b, 5n))

# zeros, infinities, NaNs (quiet, signaling, both signs, payloads), the
# subnormal and normal ends, ties for rint and for rounding to binary32,
# binary32's ends
def SPECS() -> List<&2, D.F64>:
  [D.of_bits(0, 0), D.of_bits(2147483648, 0), D.of_bits(2146435072, 0), D.of_bits(4293918720, 0),
   D.of_bits(2146959360, 0), D.of_bits(4294443008, 0), D.of_bits(2146435072, 1), D.of_bits(2146751137, 305419896),
   D.of_bits(4294705152, 7), D.of_bits(0, 1), D.of_bits(1048575, 4294967295), D.of_bits(1048576, 0),
   D.of_bits(2146435071, 4294967295), D.of_bits(1072693248, 0), D.of_bits(3220176896, 0), D.of_bits(1071644672, 0),
   D.of_bits(1128267776, 0), D.of_bits(1072693248, 1), D.of_bits(1206910975, 3758096384), D.of_bits(916455424, 0),
   D.of_bits(915406848, 0), D.of_bits(1073217536, 0), D.of_bits(1074003968, 0), D.of_bits(3221487616, 0),
   D.of_bits(1071644672, 1), D.of_bits(1128267775, 4294967295), D.of_bits(1106247679, 4292870144), D.of_bits(940572672, 0),
   D.of_bits(940572671, 3758096384), D.of_bits(1206910975, 4026531840), D.of_bits(2146959359, 4294967295), D.of_bits(1017118720, 0)]

def spec.of(r: Maybe<&2, D.F64>) -> D.F64:
  match r:
    case None{}:
      D.of_bits(0, 0)
    case Some{v}:
      v

def spec(+i: U32) -> D.F64:
  spec.of(List.get(&2, D.F64, SPECS(), U32.to_nat(U32.mod(i, 32))))

# the sign, the fraction's top 20 bits, and an exponent field e
def with.e(+a: U32, +e: U32) -> U32:
  U32.or(U32.and(a, 2148532223), U32.shln(e, 20n))

# exponents near 1's (990..1056)
def v.mid(+a: U32, +b: U32, +t: U32) -> D.F64:
  D.of_bits(with.e(a, U32.add(990, U32.mod(t, 67))), b)

# subnormal or the least normal exponent
def v.tiny(+a: U32, +b: U32) -> D.F64:
  D.of_bits(U32.and(a, 2149580799), b)

# exponents 2030..2047: near overflow, infinities, NaNs with payloads
def v.big(+a: U32, +b: U32, +t: U32) -> D.F64:
  D.of_bits(with.e(a, U32.add(2030, U32.mod(t, 18))), b)

# binary32 values (exponents 870..1154: its subnormals to past its range)
def v.f32(+a: U32, +b: U32, +t: U32) -> D.F64:
  D.of_bits(with.e(a, U32.add(870, U32.mod(t, 285))), U32.and(b, 3758096384))

# near binary32's ties: the bit below its last, and maybe a sticky bit
def v.tie(+a: U32, +b: U32, +t: U32) -> D.F64:
  D.of_bits(with.e(a, U32.add(870, U32.mod(t, 285))), U32.or(U32.or(U32.and(b, 3758096384), 268435456), U32.and(U32.shrn(t, 9n), 1)))

# near whole numbers (exponents 1023..1082)
def v.int(+a: U32, +b: U32, +t: U32) -> D.F64:
  D.of_bits(with.e(a, U32.add(1023, U32.mod(t, 60))), U32.and(b, 4294963200))

def val(+a: U32, +b: U32, +c: U32) -> D.F64:
  +k = U32.mod(c, 8)
  +t = U32.shrn(c, 3n)
  Bool.pick(D.F64, U32.is_eq(k, 0), D.of_bits(a, b), Bool.pick(D.F64, U32.is_eq(k, 1), v.mid(a, b, t), Bool.pick(D.F64, U32.is_eq(k, 2), v.tiny(a, b), Bool.pick(D.F64, U32.is_eq(k, 3), v.big(a, b, t), Bool.pick(D.F64, U32.is_eq(k, 4), v.f32(a, b, t), Bool.pick(D.F64, U32.is_eq(k, 5), spec(t), Bool.pick(D.F64, U32.is_eq(k, 6), v.tie(a, b, t), v.int(a, b, t))))))))

# y: drawn, or x itself, or near -x (a cancellation)
def near(+x: D.F64, +d: U32) -> D.F64:
  D.of_bits(U32.xor(D.word_hi(x), 2147483648), U32.xor(D.word_lo(x), U32.and(d, 255)))

def pick.y(+x: D.F64, +y: D.F64, +d: U32) -> D.F64:
  +k = U32.mod(U32.shrn(d, 20n), 8)
  Bool.pick(D.F64, U32.is_eq(k, 0), near(x, d), Bool.pick(D.F64, U32.is_eq(k, 1), x, y))

def f(+v: D.F64) -> String:
  U32.show(D.word_hi(v)) ++ " " ++ U32.show(D.word_lo(v))

def b(v: Bool) -> String:
  U32.show(Bool.to_u32(v))

def fb(+v: B.F64) -> String:
  U32.show(B.bits.hi(v)) ++ " " ++ U32.show(B.bits.lo(v))

def to.b(+v: D.F64) -> B.F64:
  B.lit(D.word_hi(v), D.word_lo(v))

# lib/F64.bend's natives
def line.b(+x: B.F64, +y: B.F64) -> String:
  String.join([fb(B.add(x, y)), fb(B.sub(x, y)), fb(B.mul(x, y)), fb(B.div(x, y)), fb(B.sqrt(x)), b(B.is_eq(x, y)), b(B.is_ne(x, y)), b(B.is_lt(x, y)), b(B.is_le(x, y)), b(B.is_gt(x, y)), b(B.is_ge(x, y))], " ")

def line.d(+x: D.F64, +y: D.F64) -> String:
  String.join([f(x), f(y), f(D.add(x, y)), f(D.sub(x, y)), f(D.mul(x, y)), f(D.div(x, y)), f(D.sqrt(x)), f(D.trunc(x)), f(D.floor(x)), f(D.ceil(x)), f(D.round(x)), b(D.lt(x, y)), b(D.le(x, y)), b(D.eq(x, y)), b(D.is_nan(x)), f(D.of_u32(D.word_lo(x))), f(S.add(x, y)), f(S.sub(x, y)), f(S.mul(x, y)), f(S.div(x, y)), U32.show(F.to_bits(x)), f(F.of_bits(D.word_lo(x))), f(F.of_bits(D.word_hi(x))), f(F.round(x)), f(F.add(x, y)), f(F.sub(x, y)), f(F.mul(x, y)), f(F.div(x, y))], " ")

def line(+x: D.F64, +y: D.F64) -> String:
  line.d(x, y) ++ " " ++ line.b(to.b(x), to.b(y))

def grid.row(+x: D.F64, ys: List<&2, D.F64>) -> IO(Unit):
  match ys:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+y, r}:
      do IO<Unit>:
        IO.print(line(x, y))
        grid.row(x, r)

def grid(xs: List<&2, D.F64>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+x, r}:
      do IO<Unit>:
        grid.row(x, SPECS())
        grid(r)

def run(n: Nat, +s: U32) -> IO(Unit):
  match n:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+m:
      +a1 = rng(s)
      +b1 = rng(a1)
      +c1 = rng(b1)
      +a2 = rng(c1)
      +b2 = rng(a2)
      +c2 = rng(b2)
      +d = rng(c2)
      +x = val(a1, b1, c1)
      do IO<Unit>:
        IO.print(line(x, pick.y(x, val(a2, b2, c2), d)))
        run(m, d)

def num(r: Maybe<&2, U32>) -> U32:
  match r:
    case None{}:
      0
    case Some{v}:
      v

def start.at(z: Bool, +seed: U32, n: Nat) -> IO(Unit):
  match z:
    case True{}:
      grid(SPECS())
    case False{}:
      run(n, seed)

def start(+seed: U32, n: Nat) -> IO(Unit):
  start.at(U32.is_eq(seed, 0), seed, n)

def share(xs: List<String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case Con{x, t}:
      x <> share(t)

# the arguments past the program's name
def go(xs: List<&2, String>) -> IO(Unit):
  match xs:
    case Con{p, Con{s, Con{n, r}}}:
      start(num(U32.read(s)), U32.to_nat(num(U32.read(n))))
    case _:
      grid(SPECS())

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(share(args))

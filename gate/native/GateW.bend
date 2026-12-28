import Base
import ../../../bend-libm/word/f64.bend as D
import ../../../bend-collections/src/math/f64.bend as R

# The gate of the one-word number's natives (src/Native.bend's LIB.W:
# bend-libm's word/f64.bend): every def that has a native, on chosen and
# drawn words, one line a pair x y: the inputs, then each def's answer.
# Run by vanilla bend (the defs' Bend code), by bendbis with
# BENDBIS_NATIVE=off (the same) and by bendbis with the natives: the three
# outputs must be the same bytes (gate/native/gate.sh, on copies of the
# libraries laid out as the checkouts are: bendbis, bend-collections and
# bend-libm side by side).
#
#   GateW SEED N    SEED 0: the chosen pairs; else N drawn pairs
#
# Not parallel in itself: a seed is one chain of drawn numbers; gate.sh
# runs the seeds side by side.

# xorshift32
def rng(+x: U32) -> U32:
  +a = U32.xor(x, U32.shln(x, 13n))
  +b = U32.xor(a, U32.shrn(a, 17n))
  U32.xor(b, U32.shln(b, 5n))

def P32() -> Nat:
  Nat.mul(65536n, 65536n)

def P38() -> Nat:
  Nat.mul(524288n, 524288n)

# any word: a's low 16 bits over b
def w.raw(+a: U32, +b: U32) -> D.F64:
  Nat.add(Nat.mul(U32.to_nat(U32.and(a, 65535)), P32()), U32.to_nat(b))

# the word of sign s (a's bit 15), exponent field e and the fraction
# a's low 6 bits over b
def w.at(+a: U32, +b: U32, +e: U32) -> D.F64:
  Nat.add(Nat.mul(U32.to_nat(U32.and(U32.shrn(a, 15n), 1)), Nat.mul(P38(), 512n)), Nat.add(Nat.mul(U32.to_nat(e), P38()), Nat.add(Nat.mul(U32.to_nat(U32.and(a, 63)), P32()), U32.to_nat(b))))

# zeros, ones, the ends of the range, the infinities, the NaN, the words
# no operation makes (E = 0 with a fraction, E = 511 with another, the
# NaN with a sign), whole numbers and halves
def SPECS() -> List<&2, D.F64>:
  [w.at(0, 0, 0), w.at(32768, 0, 0), w.at(0, 0, 247), w.at(32768, 0, 247),
   w.at(0, 0, 1), w.at(63, 4294967295, 510), w.at(0, 0, 511), w.at(32768, 0, 511),
   w.at(32, 0, 511), w.at(32800, 0, 511), w.at(0, 1, 0), w.at(63, 4294967295, 0),
   w.at(0, 1, 511), w.at(0, 0, 248), w.at(0, 0, 246), w.at(32, 0, 247),
   w.at(0, 0, 285), w.at(0, 0, 286), w.at(63, 4294967295, 1), w.at(0, 0, 510),
   w.at(32, 0, 248), w.at(16, 0, 248), w.at(32800, 0, 246), w.at(0, 1, 247),
   w.at(63, 4294967295, 246), w.at(0, 0, 284), w.at(32768, 1, 285), w.at(21, 1431655765, 249),
   w.at(0, 0, 124), w.at(0, 0, 379), w.at(32768, 0, 1), w.at(63, 4294967294, 510)]

def spec.of(r: Maybe<&2, D.F64>) -> D.F64:
  match r:
    case None{}:
      w.at(0, 0, 0)
    case Some{v}:
      v

def spec(+i: U32) -> D.F64:
  spec.of(List.get(&2, D.F64, SPECS(), U32.to_nat(U32.mod(i, 32))))

# a drawn word: any; near 1 (products and sums stay in range); the least
# exponents; the largest (overflow, infinities, NaNs); few fraction bits
# (exact answers and ties); a chosen one; near whole numbers; near the
# square roots of the ends (products at the ends)
def val(+a: U32, +b: U32, +c: U32) -> D.F64:
  +k = U32.mod(c, 8)
  +t = U32.shrn(c, 3n)
  Bool.pick(D.F64, U32.is_eq(k, 0), w.raw(a, b), Bool.pick(D.F64, U32.is_eq(k, 1), w.at(a, b, U32.add(215, U32.mod(t, 65))), Bool.pick(D.F64, U32.is_eq(k, 2), w.at(a, b, U32.mod(t, 4)), Bool.pick(D.F64, U32.is_eq(k, 3), w.at(a, b, U32.add(505, U32.mod(t, 7))), Bool.pick(D.F64, U32.is_eq(k, 4), w.at(U32.and(a, 4294967232), U32.and(b, 4293918720), U32.add(230, U32.mod(t, 40))), Bool.pick(D.F64, U32.is_eq(k, 5), spec(t), Bool.pick(D.F64, U32.is_eq(k, 6), w.at(a, U32.and(b, 4294963200), U32.add(247, U32.mod(t, 54))), w.at(a, b, Bool.pick(U32, U32.is_eq(U32.and(t, 1), 0), U32.add(120, U32.mod(t, 8)), U32.add(375, U32.mod(t, 8)))))))))))

# y: drawn, or x itself, or near -x (a cancellation)
def near(+x: D.F64, +d: U32) -> D.F64:
  D.neg(Nat.add(Nat.mul(Nat.div(x, 256n), 256n), U32.to_nat(U32.and(d, 255))))

def pick.y(+x: D.F64, +y: D.F64, +d: U32) -> D.F64:
  +k = U32.mod(U32.shrn(d, 20n), 8)
  Bool.pick(D.F64, U32.is_eq(k, 0), near(x, d), Bool.pick(D.F64, U32.is_eq(k, 1), x, y))

# a binary64 to round to the word: any; its exponent field at the word's
# least (776, 777), at its largest (1286, 1287), 2047, near 1; and its
# low 14 bits at a tie, beside one, or all its fraction ones (the carry)
def with.e(+a: U32, +e: U32) -> U32:
  U32.or(U32.and(a, 2148532223), U32.shln(e, 20n))

def low(+b: U32, +t: U32) -> U32:
  +k = U32.mod(t, 6)
  +h = U32.and(b, 4294950912)
  Bool.pick(U32, U32.is_eq(k, 0), b, Bool.pick(U32, U32.is_eq(k, 1), U32.or(h, 8192), Bool.pick(U32, U32.is_eq(k, 2), U32.or(h, 8191), Bool.pick(U32, U32.is_eq(k, 3), U32.or(h, 8193), Bool.pick(U32, U32.is_eq(k, 4), h, U32.or(b, 4294959104))))))

def hi64(+a: U32, +c: U32) -> U32:
  +k = U32.mod(c, 8)
  +t = U32.shrn(c, 3n)
  Bool.pick(U32, U32.is_eq(k, 0), a, Bool.pick(U32, U32.is_eq(k, 1), with.e(a, U32.add(770, U32.mod(t, 10))), Bool.pick(U32, U32.is_eq(k, 2), with.e(a, U32.add(1282, U32.mod(t, 8))), Bool.pick(U32, U32.is_eq(k, 3), with.e(a, 2047), Bool.pick(U32, U32.is_eq(k, 4), with.e(U32.or(a, 1048575), U32.add(774, U32.mod(t, 5))), Bool.pick(U32, U32.is_eq(k, 5), with.e(U32.or(a, 1048575), U32.add(1284, U32.mod(t, 4))), Bool.pick(U32, U32.is_eq(k, 6), with.e(U32.and(a, 4293918720), 2047), with.e(a, U32.add(990, U32.mod(t, 67))))))))))

def n(+v: Nat) -> String:
  U32.show(U32.from_nat(Nat.div(v, P32()))) ++ ":" ++ U32.show(U32.from_nat(Nat.mod(v, P32())))

def b(v: Bool) -> String:
  U32.show(Bool.to_u32(v))

def r(+v: R.F64) -> String:
  U32.show(R.word_hi(v)) ++ ":" ++ U32.show(R.word_lo(v))

# the natives: the word's, then the roundings of the binary64 h:l
def line(+x: D.F64, +y: D.F64, +h: U32, +l: U32) -> String:
  String.join([n(x), n(y), n(D.add(x, y)), n(D.sub(x, y)), n(D.mul(x, y)), n(D.div(x, y)), n(D.sqrt(x)), n(D.trunc(x)), n(D.floor(x)), n(D.ceil(x)), n(D.round(x)), b(D.lt(x, y)), b(D.le(x, y)), b(D.eq(x, y)), b(D.is_nan(x)), b(D.is_inf(x)), b(D.is_finite(x)), b(D.is_zero(x)), b(D.signbit(x)), n(D.mag(x)), n(D.neg(x)), n(D.abs(x)), n(D.copysign(x, y)), r(D.to_real(x)), U32.show(D.word_hi(x)), U32.show(D.word_lo(x)), U32.show(h), U32.show(l), n(D.of_bits(h, l)), n(D.of_real(R.of_bits(h, l))), n(D.of_u32(l))], " ")

# the binary64 a chosen pair rounds: x's and y's own words, crossed and
# shifted, so the chosen words' ends are the binary64's too
def grid.row(+x: D.F64, ys: List<&2, D.F64>, +i: U32) -> IO(Unit):
  match ys:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+y, t}:
      do IO<Unit>:
        IO.print(line(x, y, hi64(U32.xor(D.word_hi(x), U32.mul(i, 2654435761)), i), low(D.word_lo(y), i)))
        grid.row(x, t, U32.add(i, 1))

def grid(xs: List<&2, D.F64>, +i: U32) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+x, t}:
      do IO<Unit>:
        grid.row(x, SPECS(), i)
        grid(t, U32.add(i, 32))

def run(k: Nat, +s: U32) -> IO(Unit):
  match k:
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
      +h = rng(d)
      +l = rng(h)
      +c3 = rng(l)
      +x = val(a1, b1, c1)
      do IO<Unit>:
        IO.print(line(x, pick.y(x, val(a2, b2, c2), d), hi64(h, c3), low(l, U32.shrn(c3, 12n))))
        run(m, c3)

def num(v: Maybe<&2, U32>) -> U32:
  match v:
    case None{}:
      0
    case Some{u}:
      u

def start.at(z: Bool, +seed: U32, k: Nat) -> IO(Unit):
  match z:
    case True{}:
      grid(SPECS(), 0)
    case False{}:
      run(k, seed)

def start(+seed: U32, k: Nat) -> IO(Unit):
  start.at(U32.is_eq(seed, 0), seed, k)

def share(xs: List<String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case Con{x, t}:
      x <> share(t)

# the arguments past the program's name
def go(xs: List<&2, String>) -> IO(Unit):
  match xs:
    case Con{p, Con{s, Con{k, t}}}:
      start(num(U32.read(s)), U32.to_nat(num(U32.read(k))))
    case _:
      grid(SPECS(), 0)

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(share(args))

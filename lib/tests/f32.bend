import Base
import ../F64.bend as F
import ../SPEC.bend as S

# lib/tests/f32.bend N: Base's F32 natives (add, sub, mul, div, sqrt, neg,
# is_lt, is_eq) against SPEC.bend's s32 operations, as the executor runs
# them: built by upstream to C (`bend f32.bend -o f32`) and to JS (`-o
# f32.js`, run by node), each a gate of its own. On F32's specials (every
# pair) and N pseudo-random pairs in each of three sections (random bits;
# exponents near each other; exponents at the ends of the range). A result
# is the spec's when its bits are, or both are NaN (IEEE 754 leaves a NaN's
# payload and sign to the executor: S.s32.same). Prints each input where
# they differ, then "C checks, D differ".

def xs(+x: U32) -> U32:
  +a = (x .^. (x << 13n : U32) : U32)
  +b = (a .^. (a >> 17n : U32) : U32)
  (b .^. (b << 5n : U32) : U32)

def hx.go(k: Nat, +x: U32, acc: String) -> String:
  match k:
    case 0n:
      acc
    case 1n+p:
      +d = (x .&. 15 : U32)
      hx.go(p, (x >> 4n : U32), SCon{Chr{(d + 48 + Bool.to_u32((d > 9 : U32)) * 39 : U32)}, acc})

def hx(x: U32) -> String:
  hx.go(8n, x, SNil{})

type T is Data:
  T{n: U32, d: U32, out: String}

def t.zero() -> T:
  T{0, 0, ""}

def t.one(name: String, +a: U32, +b: U32, +got: U32, +want: U32, ok: Bool) -> T:
  match ok:
    case True{}:
      T{1, 0, ""}
    case False{}:
      T{1, 1, name ++ " " ++ hx(a) ++ " " ++ hx(b) ++ " got " ++ hx(got) ++ " want " ++ hx(want) ++ "\n"}

def t.add(x: T, y: T) -> T:
  match x y:
    case T{n, d, o} T{m, e, p}:
      T{(n + m : U32), (d + e : U32), o ++ p}

def f(+u: U32) -> F32:
  F.f32.of_bits(u)

def bits(x: F32) -> U32:
  F.f32.bits(x)

def op(name: String, +a: U32, +b: U32, +got: U32, +want: U32) -> T:
  t.one(name, a, b, got, want, S.s32.same(got, want))

def bo(name: String, +a: U32, +b: U32, got: Bool, want: Bool) -> T:
  +g = Bool.to_u32(got)
  +w = Bool.to_u32(want)
  t.one(name, a, b, g, w, U32.is_eq(g, w))

def pair(+a: U32, +b: U32) -> T:
  t.add(op("add", a, b, bits(F32.add(f(a), f(b))), S.s32.add(a, b)),
  t.add(op("sub", a, b, bits(F32.sub(f(a), f(b))), S.s32.sub(a, b)),
  t.add(op("mul", a, b, bits(F32.mul(f(a), f(b))), S.s32.mul(a, b)),
  t.add(op("div", a, b, bits(F32.div(f(a), f(b))), S.s32.div(a, b)),
  t.add(op("sqrt", a, b, bits(F32.sqrt(f(a))), S.s32.sqrt(a)),
  t.add(op("neg", a, b, bits(F32.neg(f(a))), S.s32.neg(a)),
  t.add(bo("lt", a, b, F32.is_lt(f(a), f(b)), S.s32.lt(a, b)),
        bo("eq", a, b, F32.is_eq(f(a), f(b)), S.s32.eq(a, b)))))))))

# +-0, the least subnormal, the greatest subnormal, the least normal, 1,
# -1, 1 + ulp, 1 - ulp/2, the greatest finite, +-inf, a quiet NaN, 2, 0.5,
# 2^-24 (half an ulp of 1), 2^-23, 2^23, 2^24, pi, 0.1, -2, a subnormal
# and a NaN with sign and payload, 3, 1/3, a signaling NaN, the greatest
# subnormal negated
def specials() -> List<&2, U32>:
  [0, 2147483648, 1, 8388607, 8388608, 1065353216, 3212836864, 1065353217,
   1065353215, 2139095039, 2139095040, 4286578688, 2143289344, 1073741824, 1056964608,
   864026624, 872415232, 1258291200, 1266679808, 1078530011, 1036831949, 3221225472,
   4194304, 4290772993, 1077936128, 1051372203, 2139095041, 2155872255]

def sp.in(+a: U32, ys: List<&2, U32>) -> T:
  match ys:
    case Nil{}:
      t.zero()
    case Con{+b, t}:
      t.add(pair(a, b), sp.in(a, t))

def sp.out(ws: List<&2, U32>, +all: List<&2, U32>) -> T:
  match ws:
    case Nil{}:
      t.zero()
    case Con{+a, t}:
      t.add(sp.in(a, all), sp.out(t, all))

# r's sign and fraction, with exponent ex
def at(+r: U32, +ex: U32) -> U32:
  ((r .&. 2155872255 : U32) .|. ((ex .&. 255 : U32) << 23n : U32) : U32)

def ends(+r: U32) -> U32:
  Bool.pick(U32, U32.is_eq((r .&. 32 : U32), 0), (r .&. 15 : U32), (254 - (r .&. 15 : U32) : U32))

# mode 0: random bits; 1: exponents near each other; 2: at the ends
def gen(mode: Nat, +s1: U32, +s2: U32) -> T:
  match mode:
    case 0n:
      pair(s1, s2)
    case 1n:
      +e = (100 + (s2 .&. 31 : U32) : U32)
      pair(at(s1, e), at(s2, ((e + ((s2 >> 8n : U32) .&. 63 : U32) : U32) - 31 : U32)))
    case _:
      pair(at(s1, ends(s2)), at(s2, ends((s2 >> 8n : U32))))

def rnd(+n: Nat, +mode: Nat, +s: U32) -> T:
  match n:
    case 0n:
      t.zero()
    case 1n+p:
      +s1 = xs(s)
      +s2 = xs(s1)
      t.add(gen(mode, s1, s2), rnd(p, mode, s2))

def go(+n: Nat) -> T:
  t.add(sp.out(specials(), specials()),
  t.add(rnd(n, 0n, 2463534242),
  t.add(rnd(n, 1n, 88172645), rnd(n, 2n, 521288629))))

def show(t: T) -> String:
  match t:
    case T{n, d, o}:
      o ++ U32.show(n) ++ " checks, " ++ U32.show(d) ++ " differ\n"

def arg(args: List<String>) -> Nat:
  match args:
    case Con{p, Con{a, t}}:
      U32.to_nat(Maybe.default(&2, U32, U32.read(a), 100))
    case _:
      100n

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    IO.write(show(go(arg(args))))

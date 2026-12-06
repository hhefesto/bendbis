import Base
import ./Gemm.bend as G

# ana's own matrix product (./Gemm.bend is ana's bend/Bang/Gemm.bend, as
# it is), driven as the trainer drives it: C <- 1.0*A*B, n by n by n, on
# one store (A at 0, B after it, C after both), at 2^lv leaves under one
# `!`, reps times over. A's and B's cells are made from their places; the
# answer is every bit of C folded into one number, so two compilers that
# print the same number computed the same cells.

def cell(+p: U32) -> F32:
  F32.mul(U32.to_f32(U32.and(U32.xor(U32.mul(p, 2654435761), U32.shrn(U32.mul(p, 40503), 7n)), 1023)), 0.0009765625)

def fill(n: Nat, +i: U32, s: Array<F32>) -> Array<F32>:
  match n:
    case 0n:
      s
    case 1n+p:
      fill(p, U32.inc(i), Array.set(F32, s, i, cell(i)))

def sum.st(+acc: U32, r: Array<F32> & F32) -> Array<F32> & U32:
  (s, x) = r
  (s, U32.add(U32.mul(acc, 31), F32.bits(x)))

def sum.at(+i: U32, r: Array<F32> & U32) -> Array<F32> & U32:
  (s, +acc) = r
  sum.st(acc, Array.get(F32, s, i))

def sum(n: Nat, +i: U32, r: Array<F32> & U32) -> Array<F32> & U32:
  match n:
    case 0n:
      r
    case 1n+p:
      sum(p, U32.inc(i), sum.at(i, r))

def snd(r: Array<F32> & U32) -> U32:
  (s, x) = r
  x

def reps(r: Nat, +lv: Nat, +n: U32, s: Array<F32>) -> Array<F32>:
  match r:
    case 0n:
      s
    case 1n+p:
      reps(p, lv, n, G.gemm.bang(lv, 0, 0, n, n, n, 1, 1.0, 0, n, 0, U32.mul(n, n), n, 0, 0.0, U32.mul(2, U32.mul(n, n)), n, 0, s))

# d: the store's depth (2^d cells, at least 3*n*n)
def run(+d: Nat, +n: U32, +lv: Nat, +r: Nat) -> U32:
  +nn = U32.mul(n, n)
  snd(sum(U32.to_nat(nn), U32.mul(2, nn), (reps(r, lv, n, fill(U32.to_nat(U32.mul(2, nn)), 0, Array.new(F32, d, 0.0))), 0)))

def main() -> IO(Unit):
  IO.print(U32.show(run(18n, 256, 6n, 4n)))

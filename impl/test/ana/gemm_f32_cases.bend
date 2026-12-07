import Base
import ./Gemm.bend as G

# ana's matrix product (./Gemm.bend) on small shapes that take each of
# its paths: tiles of 8, of 4 and single cells; k a multiple of 4 and
# not; A and B plain and transposed; alpha and beta 1.0, 0.0 and other;
# two matrices in a batch; one leaf and many. One line a case: every bit
# of the store after it, folded into one number.

def cell(+p: U32) -> F32:
  F32.sub(F32.mul(U32.to_f32(U32.and(U32.xor(U32.mul(p, 2654435761), U32.shrn(U32.mul(p, 40503), 7n)), 1023)), 0.0009765625), 0.37)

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

def say(+name: String, r: Array<F32> & U32) -> IO(Array<F32>):
  (s, x) = r
  do IO<Array<F32>>:
    IO.print(name ++ " " ++ U32.show(x))
    return s

# C <- alpha*op(A)*op(B) + beta*C: A at 0 (rows 32 apart), B at 8192, C at 16384, a matrix 2048 cells after the one before
def one(+name: String, +wm: U32, +lv: Nat, +ta: U32, +tb: U32, +m: U32, +n: U32, +k: U32, +nb: U32, +al: F32, +be: F32, s: Array<F32>) -> IO(Array<F32>):
  say(name, sum(32768n, 0, (G.gemm.bang.w(wm, lv, ta, tb, m, n, k, nb, al, 0, 32, 2048, 8192, 32, 2048, be, 16384, 32, 2048, s), 0)))

def main() -> IO(Unit):
  do IO<Unit>:
    s0 : Array<F32> <- IO.pure(Array<F32>, fill(32768n, 0, Array.new(F32, 15n, 0.0)))
    s1 : Array<F32> <- one("tiles of 8, k 16", 8, 3n, 0, 0, 24, 16, 16, 1, 1.0, 0.0, s0)
    s2 : Array<F32> <- one("tiles of 8, k 13, beta", 8, 2n, 0, 0, 16, 24, 13, 1, 0.5, 0.25, s1)
    s3 : Array<F32> <- one("tiles of 4, k 12", 8, 3n, 0, 0, 12, 20, 12, 1, 1.0, 0.0, s2)
    s4 : Array<F32> <- one("tiles of 4, k 7, A transposed", 8, 0n, 1, 0, 12, 20, 7, 1, 2.0, 1.0, s3)
    s5 : Array<F32> <- one("cells, k 5, B transposed", 8, 4n, 0, 1, 7, 5, 5, 1, 1.0, 0.0, s4)
    s6 : Array<F32> <- one("cells, both transposed, beta", 8, 1n, 1, 1, 9, 11, 10, 1, 0.75, 0.5, s5)
    s7 : Array<F32> <- one("tiles of 8 asked as 4", 4, 3n, 0, 0, 16, 16, 16, 1, 1.0, 0.0, s6)
    s8 : Array<F32> <- one("tiles of 8 asked as 1", 1, 5n, 0, 0, 16, 16, 9, 1, 1.0, 0.0, s7)
    s9 : Array<F32> <- one("a batch of 3", 8, 3n, 0, 0, 16, 8, 8, 3, 1.0, 0.0, s8)
    s10 : Array<F32> <- one("a batch of 2, transposed, beta", 8, 6n, 1, 1, 8, 12, 6, 2, 1.5, 0.125, s9)
    IO.print("done")

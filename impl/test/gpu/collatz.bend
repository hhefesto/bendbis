import Base

# The steps each of 2^18 numbers takes to reach 1 by n/2 and 3n+1, summed
# by halves: the lanes' work differs from one to the next.

def step(+n: U32, even: Bool) -> U32:
  match even:
    case True{}:
      U32.shr(n)
    case False{}:
      (n * 3 + 1 : U32)

def steps(fuel: Nat, +n: U32, +acc: U32, done: Bool) -> U32:
  match fuel done:
    case 0n d:
      acc
    case 1n+f True{}:
      acc
    case 1n+f False{}:
      +m = step(n, U32.is_even(n))
      steps(f, m, (acc + 1 : U32), U32.is_le(m, 1))

# the sum over the 2^d numbers from lo on
def range(+d: Nat, +lo: U32) -> U32:
  match d:
    case 0n:
      steps(1000n, lo, 0, U32.is_le(lo, 1))
    case 1n+p:
      a b = range(p, lo) range(p, (lo + U32.shln(1, p) : U32))
      (a + b : U32)

def main() -> IO(Unit):
  IO.print(U32.show(range!(18n, 1)))

import Base

# Two `!` calls side by side (one may find the GPU taken, and runs on
# the CPU), a `!` through a def that only calls on, a `!` on a def that
# does not fork (one lane), a small tree (fewer leaves than lanes), and a
# `!` on a def of lists, which is not for the GPU.

def leaf(n: Nat, +x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      leaf(p, (x * 1664525 + 1013904223 : U32))

def tree(+d: Nat, +x: U32) -> U32:
  match d:
    case 0n:
      leaf(1000n, x)
    case 1n+p:
      a b = tree(p, (x * 2 : U32)) tree(p, (x * 2 + 1 : U32))
      (a .^. b : U32)

def wrap(d: Nat) -> U32:
  tree(d, 7)

def lsum(xs: List<U32>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      lsum(t, (acc + h : U32))

def both(d: Nat, n: Nat) -> U32:
  a b = wrap!(d) leaf!(n, 3)
  (a + b : U32)

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(U32.show(both(10n, 100000n)))
    IO.print(U32.show(tree!(3n, 1)))
    IO.print(U32.show(leaf!(50000n, 9)))
    IO.print(U32.show(lsum!([1, 2, 3], 0)))

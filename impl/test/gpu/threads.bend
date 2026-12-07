import Base

# A `!` from the main thread, which starts the card; then, twice, a `!`
# that is the later call of a parallel let whose first call keeps its
# thread busy, so another thread takes the `!`: the card must take calls
# from that thread too (rt/runtime.c, bb_gpu_on).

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

def late(n: Nat, d: Nat) -> U32:
  a b = leaf(n, 5) tree!(d, 3)
  (a + b : U32)

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(U32.show(tree!(4n, 1)))
    IO.print(U32.show(late(400000000n, 6n)))
    IO.print(U32.show(late(400000000n, 7n)))

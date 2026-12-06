import Base

# A tree of 2^16 leaves, each a loop of 4096 steps: work that splits
# evenly. The `!` hands the tree to the GPU.

def leaf(n: Nat, +x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      leaf(p, (x * 1664525 + 1013904223 : U32))

def tree(+d: Nat, +x: U32) -> U32:
  match d:
    case 0n:
      leaf(4096n, x)
    case 1n+p:
      a b = tree(p, (x * 2 : U32)) tree(p, (x * 2 + 1 : U32))
      (a .^. b : U32)

def main() -> IO(Unit):
  IO.print(U32.show(tree!(16n, 1)))

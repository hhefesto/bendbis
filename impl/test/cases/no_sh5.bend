import Base

# a constant put where the head was, then a smaller second argument:
# the first argument is not unchanged
def f(xs: List<&2, Nat>, m: Nat) -> Nat:
  match xs m:
    case Nil{} k:
      0n
    case Con{h, t} 0n:
      0n
    case Con{h, t} 1n+k:
      f(Con{7n, t}, k)

def main() -> Nat:
  f([1n, 2n, 3n], 4n)

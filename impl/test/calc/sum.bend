import Base

# Forks and nothing else, on Nat: 2^4 leaves.

def sum(+n: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+p:
      a b = sum(p) sum(p)
      Nat.add(a, b)

def val() -> Nat:
  sum!(4n)

def main() -> IO(Unit):
  IO.print(Nat.show(val()))

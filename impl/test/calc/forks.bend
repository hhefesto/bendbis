import Base

# Forks and nothing else: 2^n leaves, each join one Bool.and. The
# calculus's steps for it grow with 2^n alone, so they can be counted for
# small n and known for a large one (test/model.sh).

def all(+n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      a b = all(p) all(p)
      Bool.and(a, b)

def val() -> Bool:
  all(4n)

def main() -> IO(Unit):
  IO.print(Bool.show(val()))

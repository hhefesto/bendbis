import Base

# A loop, a match on a Bool that is computed, a let, and a fork of two loops.

def step(+n: Nat, small: Bool) -> Nat:
  match small:
    case True{}:
      Nat.double(n)
    case False{}:
      Nat.sub(n, 3n)

def walk(k: Nat, +n: Nat) -> Nat:
  match k:
    case 0n:
      n
    case 1n+p:
      +m = step(n, Nat.is_lt(n, 10n))
      walk(p, m)

def both(+k: Nat) -> Nat:
  a b = walk(k, 1n) walk(k, 2n)
  Nat.add(Nat.double(a), b)

def val() -> Nat:
  both!(7n)

def main() -> IO(Unit):
  IO.print(Nat.show(val()))

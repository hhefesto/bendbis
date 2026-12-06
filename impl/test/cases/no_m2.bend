import Base

# does a helper that does NOT shrink get refused?
law ev:
  for f: Nat
  for n: Nat
  Bool

def od(f: Nat, n: Nat) -> Bool:
  ev(1n+f, n)

def ev(f, n):
  match f:
    case 0n:
      True{}
    case 1n+g:
      od(g, n)

def main() -> Bool:
  ev(5n, 3n)

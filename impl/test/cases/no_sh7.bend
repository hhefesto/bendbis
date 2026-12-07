import Base

type T is Data:
  L{}
  N{+a: T, +b: T}

# N{c, c} is not the column's constructor on its fields, nor a field
def f(t: T) -> Nat:
  match t:
    case L{}:
      0n
    case N{a, b}:
      match b:
        case L{}:
          0n
        case N{+c, d}:
          f(N{c, c})

def main() -> Nat:
  f(N{L{}, N{L{}, L{}}})

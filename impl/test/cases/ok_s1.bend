import Base

type Shape is Data:
  Circle{r: U32}
  Square{s: U32}

def area(x: Shape) -> U32:
  match x:
    case Circle{+r}:
      U32.mul(r, r)
    case Square{+s}:
      U32.mul(s, s)

def pick(x: Nat, b: Bool) -> Nat:
  match b:
    case True{}:
      x
    case False{}:
      Nat.add(x, 1n)

def main() -> U32:
  area(Square{5})

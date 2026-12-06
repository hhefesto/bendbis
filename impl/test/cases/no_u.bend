import Base

law t1:
  {U32.add(40, 2) == 42 : U32}

def t1():
  {==}

law t2:
  {U32.mul(123456, 7890) == 974067840 : U32}

def t2():
  {==}

type T is Data:
  T{x: Sigma<&2, &2, Nat, _ => Nat>}

def g(+t: T) -> Nat:
  match t:
    case T{(a, b)}:
      Nat.add(a, b)

def main() -> U32:
  x = 3
  y = U32{WCon{True{}, Word.zero(31n)}}
  (x * 100000 + y : U32)

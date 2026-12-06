import Base

def loop(n: Nat, +acc: Nat) -> Nat:
  match n:
    case 0n:
      acc
    case 1n+p:
      loop(p, Nat.add(acc, Nat.mod(Nat.mul(acc, 3n), 7n)))

def build(+n: Nat) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{p, build(p)}

def len(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{h, t}:
      1n+len(t)

def get(+xs: List<&2, Nat>, +i: Nat, +n: Nat, +acc: Nat) -> Nat:
  match n:
    case 0n:
      acc
    case 1n+p:
      get(xs, i, p, Nat.add(acc, Maybe.default(&2, Nat, List.get(&2, Nat, xs, i), 0n)))

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(Nat.show(loop(30000000n, 1n)))
    IO.print(Nat.show(len(build(3000000n))))

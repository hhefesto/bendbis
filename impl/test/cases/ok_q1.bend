import Base

type T is Data:
  A{x: Nat, -y: Nat, +z: Bool}
  B{}

def main() -> (Nat & (Bool & String)) & (List<&2, Char> & Maybe<&2, T>):
  ((1n, (True{}, "a\"b\t\u{1}é")), (['x', '\n', '\''], Some{A{3n, 4n, False{}}}))

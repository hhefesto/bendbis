import Base

def pw(n: Nat, +b: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+p:
      Nat.mul(b, pw(p, b))

def main() -> IO(Unit):
  IO.print(Nat.show(pw(14n, 10n)) ++ " " ++ F32.show(8.673617379884035e-19) ++ " " ++ U32.show(F32.bits(8.673617379884035e-19)) ++ " " ++ F32.show(0.1) ++ " " ++ F32.show(16777217.0) ++ " " ++ F32.show(1.0e10)++ " " ++ F32.show(F32.div(1.0, 3.0)) ++ " " ++ F32.show(F32.div(0.0, 0.0)) ++ " " ++ F32.show(F32.div(F32.neg(1.0), 0.0)) ++ " " ++ F32.show(1.0e-40) ++ " " ++ F32.show(123456.789) ++ " " ++ F32.show(1.0e21)++ " " ++ F32.show(1.0e22) ++ " " ++ F32.show(1.5e-7) ++ " " ++ F32.show(F32.neg(0.0)))

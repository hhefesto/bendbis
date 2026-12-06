import Base

def sh(x: F32) -> String:
  U32.show(F32.bits(x)) ++ " "

def bo(b: Bool) -> String:
  Bool.pick(String, b, "T", "F")

def un(+x: F32) -> String:
  sh(F32.neg(x)) ++ sh(F32.abs(x)) ++ sh(F32.sqrt(x)) ++ sh(F32.exp(x)) ++ sh(F32.log(x)) ++ sh(F32.log2(x)) ++ sh(F32.log10(x)) ++ sh(F32.sin(x)) ++ sh(F32.cos(x)) ++ sh(F32.tan(x)) ++ sh(F32.asin(x)) ++ sh(F32.acos(x)) ++ sh(F32.atan(x)) ++ sh(F32.sinh(x)) ++ sh(F32.cosh(x)) ++ sh(F32.tanh(x)) ++ sh(F32.floor(x)) ++ sh(F32.ceil(x)) ++ sh(F32.trunc(x)) ++ sh(F32.square(x)) ++ sh(F32.round(x)) ++ sh(U32.to_f32(F32.to_u32(F32.mul(x, 1000.0)))) ++ Nat.show(F32.to_nat(F32.mul(x, 1.0e12))) ++ " " ++ F32.show(x) ++ " "

def bi(+x: F32, +y: F32) -> String:
  sh(F32.add(x, y)) ++ sh(F32.sub(x, y)) ++ sh(F32.mul(x, y)) ++ sh(F32.div(x, y)) ++ sh(F32.mod(x, y)) ++ sh(F32.pow(x, y)) ++ sh(F32.atan2(x, y)) ++ sh(F32.min(x, y)) ++ sh(F32.max(x, y)) ++ sh(F32.hypot(x, y)) ++ bo(F32.is_eq(x, y)) ++ bo(F32.is_ne(x, y)) ++ bo(F32.is_lt(x, y)) ++ bo(F32.is_le(x, y)) ++ bo(F32.is_gt(x, y)) ++ bo(F32.is_ge(x, y)) ++ sh(F32.lerp(x, y, 0.25)) ++ sh(F32.clamp(x, y, 2.0))

def lp(n: Nat, +x: F32, +y: F32) -> IO(Unit):
  match n:
    case 0n:
      IO.print("end " ++ sh(F32.from_nat(16777217n)) ++ sh(F32.pi) ++ sh(F32.div(1.0, 0.0)))
    case 1n+p:
      do IO<Unit>:
        IO.print(un(x) ++ "| " ++ bi(x, y))
        lp(p, F32.mul(x, 1.61), F32.add(F32.mul(y, 0.77), 0.013))

def main() -> IO(Unit):
  lp(12n, 0.011, 0.93)

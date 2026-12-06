import Base
import F64

def show(x: F64.F64) -> String:
  match x:
    case F64.F64{hi, lo}:
      U32.show(hi) ++ " " ++ U32.show(lo)

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(show(F64.abs(F64.neg(F64.from_u32(5)))))
    IO.print(show(F64.neg(F64.neg(F64.from_u32(5)))))
    IO.print(show(F64.abs(F64.lit(2147483648, 0))))
    IO.print(show(F64.neg(F64.lit(2146959360, 1))))
    IO.print(Bool.show(F64.is_nan(F64.lit(2146959360, 1))))
    IO.print(Bool.show(F64.is_nan(F64.lit(2146435072, 0))))
    IO.print(Bool.show(F64.is_nan(F64.neg(F64.lit(2146435072, 1)))))
    IO.print(show(F64.from_u32(0)))
    IO.print(show(F64.from_u32(1)))
    IO.print(show(F64.from_u32(2147483648)))

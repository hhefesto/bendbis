import Base
import F64

def show(x: F64.F64) -> String:
  match x:
    case F64.F64{hi, lo}:
      U32.show(hi) ++ " " ++ U32.show(lo)

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(show(F64.from_u32(3)))
    IO.print(show(F64.neg(F64.from_u32(4294967295))))
    IO.print(Bool.show(F64.is_lt(F64.from_u32(2), F64.from_u32(3))))
    IO.print(Bool.show(F64.is_lt(F64.neg(F64.from_u32(2)), F64.neg(F64.from_u32(3)))))
    IO.print(Bool.show(F64.is_eq(F64.lit(0, 0), F64.lit(2147483648, 0))))
    IO.print(Bool.show(F64.is_eq(F64.lit(2146959360, 0), F64.lit(2146959360, 0))))

import Base
import F64

# the six comparisons at signed zeros, a NaN, the infinities and numbers
def row(+a: F64.F64, +b: F64.F64) -> String:
  Bool.show(F64.is_eq(a, b)) ++ " " ++ Bool.show(F64.is_ne(a, b)) ++ " " ++ Bool.show(F64.is_lt(a, b)) ++ " " ++ Bool.show(F64.is_le(a, b)) ++ " " ++ Bool.show(F64.is_gt(a, b)) ++ " " ++ Bool.show(F64.is_ge(a, b))

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(row(F64.lit(0, 0), F64.lit(2147483648, 0)))
    IO.print(row(F64.lit(2146959360, 0), F64.lit(2146959360, 0)))
    IO.print(row(F64.lit(2146959360, 0), F64.from_u32(1)))
    IO.print(row(F64.lit(2146435072, 0), F64.lit(4293918720, 0)))
    IO.print(row(F64.from_u32(7), F64.from_u32(9)))
    IO.print(row(F64.neg(F64.from_u32(7)), F64.neg(F64.from_u32(9))))
    IO.print(row(F64.from_u32(4294967295), F64.lit(1106247679, 4292870144)))
    IO.print(row(F64.lit(0, 1), F64.lit(0, 0)))

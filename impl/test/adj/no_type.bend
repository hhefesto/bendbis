import Base
import F64

# a U32 where an F64 is asked: refused
def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(Bool.show(F64.is_lt(3, F64.from_u32(4))))

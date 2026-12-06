import Base
import F64

# F64.add is not in impl/lib/F64.bend yet: refused
def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(Bool.show(F64.is_nan(F64.add(F64.from_u32(3), F64.from_u32(4)))))

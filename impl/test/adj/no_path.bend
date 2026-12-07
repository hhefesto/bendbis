import Base
import F64
import ./d.x/a.bend as A

# an import path with a dot in a directory's name: upstream refuses it, in the file and in what G makes of it, and so does bendbis
def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(Bool.show(F64.is_lt(F64.from_u32(A.one()), F64.from_u32(4))))

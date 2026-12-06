import Base
import F64

# an F64 inside a datatype of the program's, and a recursion over a list
type Seen is Data:
  Seen{+best: F64.F64, +count: U32}

def show(x: F64.F64) -> String:
  match x:
    case F64.F64{hi, lo}:
      U32.show(hi) ++ " " ++ U32.show(lo)

def pick(lt: Bool, a: F64.F64, x: F64.F64) -> F64.F64:
  match lt:
    case True{}:
      x
    case False{}:
      a

def step(s: Seen, +x: F64.F64) -> Seen:
  match s:
    case Seen{+best, count}:
      Seen{pick(F64.is_lt(best, x), best, x), (count + 1 : U32)}

def scan(xs: List<&2, F64.F64>, s: Seen) -> Seen:
  match xs:
    case Nil{}:
      s
    case Con{+x, r}:
      scan(r, step(s, x))

def out(s: Seen) -> String:
  match s:
    case Seen{best, count}:
      show(best) ++ " of " ++ U32.show(count)

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(out(scan([F64.from_u32(3), F64.from_u32(11), F64.neg(F64.from_u32(40)), F64.from_u32(10)], Seen{F64.neg(F64.from_u32(1)), 0})))
    IO.print(out(scan([F64.from_u32(3)], Seen{F64.lit(2146959360, 0), 0})))

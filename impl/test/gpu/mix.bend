import Base

# Every operation the device has, in a tree of threes whose joins are
# tasks too (so the tree takes a round a level): the GPU must answer bit
# for bit what one core answers.

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

def cmpv(c: Cmp) -> U32:
  match c:
    case LT{}:
      1
    case EQ{}:
      2
    case GT{}:
      3

def ops(+x: U32, +n: Nat) -> U32:
  +a = (x * 2654435761 + 12345 : U32)
  +b = (a / 7 + a % 13 - x : U32)
  +c = (a .&. b .|. a .^. 4042322160 : U32)
  +d = (U32.not(c) << 3n : U32)
  +e = (U32.inc(d) >> 2n : U32)
  +k = Nat.add(Nat.mul(n, 3n), Nat.mod(U32.to_nat(a), 1000n))
  +j = Nat.sub(Nat.double(k), Nat.div(k, 3n))
  +h = (U32.from_nat(Nat.max(j, Nat.min(k, 77n))) + cmpv(Nat.cmp(k, 500n)) * 16 + cmpv(U32.cmp(b, c)) : U32)
  +g = pick(Bool.and(Nat.is_lt(k, 900n), Bool.or(U32.is_even(e), Bool.not(U32.is_gt(d, e)))), U32.shl(h), U32.shr(h))
  (a + b * 3 + c * 5 + d * 7 + e * 11 + g * 13 + U32.shrn(a, Nat.mod(k, 40n)) + U32.shln(b, Nat.mod(j, 40n)) + U32.div(a, U32.and(e, 3)) + U32.mod(b, U32.and(d, 24)) : U32)

def loop(k: Nat, +x: U32, +n: Nat) -> U32:
  match k:
    case 0n:
      x
    case 1n+p:
      loop(p, ops(x, n), 1n+n)

def fin(a: U32, b: U32, c: U32) -> U32:
  loop(8n, (a + b * 31 + c * 961 : U32), 5n)

def tri(+d: Nat, +x: U32) -> U32:
  match d:
    case 0n:
      loop(64n, x, 0n)
    case 1n+p:
      a b c = tri(p, (x * 3 : U32)) tri(p, (x * 3 + 1 : U32)) tri(p, (x * 3 + 2 : U32))
      fin(a, b, c)

def main() -> IO(Unit):
  IO.print(U32.show(tri!(7n, 1)))

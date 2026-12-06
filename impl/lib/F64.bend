import Base

# F64 in plain Bend: IEEE 754 binary64, its 64 bits as two U32, the sign
# and the exponent in hi.
#
# Here: the type, lit, neg, abs, is_nan, the six comparisons, from_u32.
# NOT here yet (a program that calls them is refused): add, sub, mul, div,
# sqrt, from_f32, to_f32, and the reading of a decimal literal.

type F64 is Data:
  F64{+hi: U32, +lo: U32}

# the F64 of two words
def lit(hi: U32, lo: U32) -> F64:
  F64{hi, lo}

def neg(a: F64) -> F64:
  match a:
    case F64{hi, lo}:
      F64{(hi .^. 2147483648 : U32), lo}

def abs(a: F64) -> F64:
  match a:
    case F64{hi, lo}:
      F64{(hi .&. 2147483647 : U32), lo}

def is_nan(a: F64) -> Bool:
  match a:
    case F64{hi, lo}:
      +m = (hi .&. 2147483647 : U32)
      (m > 2146435072 : U32) || U32.is_eq(m, 2146435072) && U32.is_ne(lo, 0)

def is_zero(a: F64) -> Bool:
  match a:
    case F64{hi, lo}:
      U32.is_eq((hi .&. 2147483647 : U32), 0) && U32.is_eq(lo, 0)

# a's bits below b's, as one 64-bit number
def bits_lt(ah: U32, al: U32, bh: U32, bl: U32) -> Bool:
  +x = ah
  +y = bh
  (x < y : U32) || U32.is_eq(x, y) && (al < bl : U32)

def same(a: F64, b: F64) -> Bool:
  match a b:
    case F64{ah, al} F64{bh, bl}:
      U32.is_eq(ah, bh) && U32.is_eq(al, bl)

def is_eq(a: F64, b: F64) -> Bool:
  +x = a
  +y = b
  Bool.not(is_nan(x)) && Bool.not(is_nan(y)) && (same(x, y) || is_zero(x) && is_zero(y))

def is_ne(a: F64, b: F64) -> Bool:
  Bool.not(is_eq(a, b))

def lt.sign(na: Bool, nb: Bool, ah: U32, al: U32, bh: U32, bl: U32) -> Bool:
  match na nb:
    case True{} False{}:
      True{}
    case False{} True{}:
      False{}
    case False{} False{}:
      bits_lt(ah, al, bh, bl)
    case True{} True{}:
      bits_lt(bh, bl, ah, al)

# below, for two numbers that are not NaN and not both zero
def lt.num(a: F64, b: F64) -> Bool:
  match a b:
    case F64{ah, al} F64{bh, bl}:
      lt.sign(U32.is_ge(ah, 2147483648), U32.is_ge(bh, 2147483648), ah, al, bh, bl)

def is_lt(a: F64, b: F64) -> Bool:
  +x = a
  +y = b
  Bool.not(is_nan(x)) && Bool.not(is_nan(y)) && Bool.not(is_zero(x) && is_zero(y)) && lt.num(x, y)

def is_gt(a: F64, b: F64) -> Bool:
  is_lt(b, a)

def is_le(a: F64, b: F64) -> Bool:
  +x = a
  +y = b
  is_lt(x, y) || is_eq(x, y)

def is_ge(a: F64, b: F64) -> Bool:
  is_le(b, a)

# n as an F64, exactly: 1.m * 2^p, p the place of n's highest bit
def from.bits(+n: U32, +p: Nat) -> F64:
  +m = (n .^. U32.shln(1, p) : U32)
  F64{(U32.shln(U32.from_nat(Nat.add(1023n, p)), 20n) .|. U32.shrn(U32.shln(m, Nat.sub(32n, p)), 12n) : U32), U32.shln(m, Nat.sub(52n, p))}

def from.nz(zero: Bool, +n: U32) -> F64:
  match zero:
    case True{}:
      F64{0, 0}
    case False{}:
      from.bits(n, U32.log2(n))

def from_u32(n: U32) -> F64:
  +m = n
  from.nz(U32.is_zero(m), m)


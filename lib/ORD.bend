import Base
import ./F64.bend as F
import ./SPEC.bend as S

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# ORD: toward OPEN.bend's is_lt and is_eq, each law proven (`bend
# lib/ORD.bend --verdict`). F64.bend orders two F64s by a key of their
# bits (U32 operations on literal masks); SPEC.bend by class, sign and
# exact value. The proofs read an F64's hi as its fields, 20 bits of
# fraction, 11 of exponent and the sign (w.app), and every U32 operation
# on a literal mask as an operation on the fields.

# Words: append, all ones, compare
# --------------------------------

# a then b: a's bits low, b's high
def w.app(m: Nat, n: Nat, a: Word(m), b: Word(n)) -> Word(Nat.add(m, n)):
  match m:
    case 0n:
      match a:
        case WNil{}:
          b
    case 1n+p:
      match a:
        case WCon{x, t}:
          WCon{x, w.app(p, n, t, b)}

def w.ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, w.ones(p)}

def limb(d: Cmp, c: Cmp) -> Cmp:
  F.big.cmp.limb(d, c)

law limb.eq:
  for x: Cmp
  {x == limb(x, EQ{}) : Cmp}

def limb.eq(x):
  match x:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

law limb.fin:
  for x: Bool
  for y: Bool
  for d: Cmp
  for c: Cmp
  {limb(d, Word.cmp.fin(x, y, c)) == Word.cmp.fin(x, y, limb(d, c)) : Cmp}

def limb.fin(x, y, d, c):
  match d:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# comparing two appends: the high parts first, the low ones on a tie
law cmp.app:
  for m: Nat
  for +n: Nat
  for a: Word(m)
  for +b: Word(n)
  for c: Word(m)
  for +d: Word(n)
  {limb(Word.cmp(n, b, d), Word.cmp(m, a, c)) == Word.cmp(Nat.add(m, n), w.app(m, n, a, b), w.app(m, n, c, d)) : Cmp}

def cmp.app(m, n, a, b, c, d):
  match m:
    case 0n:
      match a c:
        case WNil{} WNil{}:
          Equal.sym(Cmp, Word.cmp(n, b, d), limb(Word.cmp(n, b, d), EQ{}), limb.eq(Word.cmp(n, b, d)))
    case 1n+(+p):
      match a c:
        case WCon{+x, +t} WCon{+y, +u}:
          %cmp.app(p, n, t, b, u, d) : {limb(Word.cmp(n, b, d), Word.cmp.fin(x, y, Word.cmp(p, t, u))) == Word.cmp.fin(x, y, _) : Cmp}
          limb.fin(x, y, Word.cmp(n, b, d), Word.cmp(p, t, u))

# bitwise operations on appends, part by part
law and.app:
  for m: Nat
  for +n: Nat
  for a: Word(m)
  for +b: Word(n)
  for c: Word(m)
  for +d: Word(n)
  {w.app(m, n, Word.and(m, a, c), Word.and(n, b, d)) == Word.and(Nat.add(m, n), w.app(m, n, a, b), w.app(m, n, c, d)) : Word(Nat.add(m, n))}

def and.app(m, n, a, b, c, d):
  match m:
    case 0n:
      match a c:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a c:
        case WCon{+x, +t} WCon{+y, +u}:
          %and.app(p, n, t, b, u, d) : {WCon{Bool.and(x, y), w.app(p, n, Word.and(p, t, u), Word.and(n, b, d))} == WCon{Bool.and(x, y), _} : Word(1n+Nat.add(p, n))}
          {==}

law or.app:
  for m: Nat
  for +n: Nat
  for a: Word(m)
  for +b: Word(n)
  for c: Word(m)
  for +d: Word(n)
  {w.app(m, n, Word.or(m, a, c), Word.or(n, b, d)) == Word.or(Nat.add(m, n), w.app(m, n, a, b), w.app(m, n, c, d)) : Word(Nat.add(m, n))}

def or.app(m, n, a, b, c, d):
  match m:
    case 0n:
      match a c:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a c:
        case WCon{+x, +t} WCon{+y, +u}:
          %or.app(p, n, t, b, u, d) : {WCon{Bool.or(x, y), w.app(p, n, Word.or(p, t, u), Word.or(n, b, d))} == WCon{Bool.or(x, y), _} : Word(1n+Nat.add(p, n))}
          {==}

law not.app:
  for m: Nat
  for +n: Nat
  for a: Word(m)
  for +b: Word(n)
  {w.app(m, n, Word.not(m, a), Word.not(n, b)) == Word.not(Nat.add(m, n), w.app(m, n, a, b)) : Word(Nat.add(m, n))}

def not.app(m, n, a, b):
  match m:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+(+p):
      match a:
        case WCon{+x, +t}:
          %not.app(p, n, t, b) : {WCon{Bool.not(x), w.app(p, n, Word.not(p, t), Word.not(n, b))} == WCon{Bool.not(x), _} : Word(1n+Nat.add(p, n))}
          {==}

# masks: and with zeros, and with ones, or with zeros
law and.zero:
  for +n: Nat
  for w: Word(n)
  {Word.zero(n) == Word.and(n, w, Word.zero(n)) : Word(n)}

def and.zero(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{x, +t}:
          match x:
            case True{}:
              %and.zero(p, t) : {WCon{False{}, Word.zero(p)} == WCon{False{}, _} : Word(1n+p)}
              {==}
            case False{}:
              %and.zero(p, t) : {WCon{False{}, Word.zero(p)} == WCon{False{}, _} : Word(1n+p)}
              {==}

law and.ones:
  for +n: Nat
  for +w: Word(n)
  {w == Word.and(n, w, w.ones(n)) : Word(n)}

def and.ones(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{x, +t}:
          match x:
            case True{}:
              %and.ones(p, t) : {WCon{True{}, t} == WCon{True{}, _} : Word(1n+p)}
              {==}
            case False{}:
              %and.ones(p, t) : {WCon{False{}, t} == WCon{False{}, _} : Word(1n+p)}
              {==}

law or.zero:
  for +n: Nat
  for +w: Word(n)
  {w == Word.or(n, w, Word.zero(n)) : Word(n)}

def or.zero(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{x, +t}:
          match x:
            case True{}:
              %or.zero(p, t) : {WCon{True{}, t} == WCon{True{}, _} : Word(1n+p)}
              {==}
            case False{}:
              %or.zero(p, t) : {WCon{False{}, t} == WCon{False{}, _} : Word(1n+p)}
              {==}

law or.zero_l:
  for +n: Nat
  for +w: Word(n)
  {w == Word.or(n, Word.zero(n), w) : Word(n)}

def or.zero_l(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+x, +t}:
          %or.zero_l(p, t) : {WCon{x, t} == WCon{x, _} : Word(1n+p)}
          {==}

law and.false:
  for +x: Bool
  {False{} == Bool.and(x, False{}) : Bool}

def and.false(x):
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

law or.true:
  for +x: Bool
  {True{} == Bool.or(x, True{}) : Bool}

def or.true(x):
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

# the other order: flip
# --------------------

def flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

law flip.fin:
  for c: Cmp
  for +x: Bool
  for +y: Bool
  {flip(Word.cmp.fin(x, y, c)) == Word.cmp.fin(y, x, flip(c)) : Cmp}

def flip.fin(c, x, y):
  match c:
    case LT{}:
      {==}
    case GT{}:
      {==}
    case EQ{}:
      match x y:
        case False{} False{}:
          {==}
        case False{} True{}:
          {==}
        case True{} False{}:
          {==}
        case True{} True{}:
          {==}

law cmp.flip:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {flip(Word.cmp(n, a, b)) == Word.cmp(n, b, a) : Cmp}

def cmp.flip(n, a, b):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +t} WCon{+y, +u}:
          %cmp.flip(p, t, u) : {flip(Word.cmp.fin(x, y, Word.cmp(p, t, u))) == Word.cmp.fin(y, x, _) : Cmp}
          flip.fin(Word.cmp(p, t, u), x, y)

law not.fin:
  for c: Cmp
  for +x: Bool
  for +y: Bool
  {flip(Word.cmp.fin(x, y, c)) == Word.cmp.fin(Bool.not(x), Bool.not(y), flip(c)) : Cmp}

def not.fin(c, x, y):
  match c:
    case LT{}:
      {==}
    case GT{}:
      {==}
    case EQ{}:
      match x y:
        case False{} False{}:
          {==}
        case False{} True{}:
          {==}
        case True{} False{}:
          {==}
        case True{} True{}:
          {==}

# not reverses the order
law cmp.not:
  for +n: Nat
  for +a: Word(n)
  for +b: Word(n)
  {flip(Word.cmp(n, a, b)) == Word.cmp(n, Word.not(n, a), Word.not(n, b)) : Cmp}

def cmp.not(n, a, b):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +t} WCon{+y, +u}:
          %cmp.not(p, t, u) : {flip(Word.cmp.fin(x, y, Word.cmp(p, t, u))) == Word.cmp.fin(Bool.not(x), Bool.not(y), _) : Cmp}
          not.fin(Word.cmp(p, t, u), x, y)

law limb.flip:
  for d: Cmp
  for +c: Cmp
  {limb(flip(d), flip(c)) == flip(limb(d, c)) : Cmp}

def limb.flip(d, c):
  match d:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# An F64's hi by its fields
# -------------------------

# f the fraction's high 20 bits, e the exponent, s the sign (also any
# U32, read this way: a lo too)
def hi.of(f: Word(20n), e: Word(11n), s: Bool) -> U32:
  U32{w.app(20n, 12n, f, w.app(11n, 1n, e, WCon{s, WNil{}}))}

law hi.and:
  for +f: Word(20n)
  for +e: Word(11n)
  for +s: Bool
  for +g: Word(20n)
  for +d: Word(11n)
  for +t: Bool
  {hi.of(Word.and(20n, f, g), Word.and(11n, e, d), Bool.and(s, t)) == U32.and(hi.of(f, e, s), hi.of(g, d, t)) : U32}

def hi.and(f, e, s, g, d, t):
  %and.app(20n, 12n, f, w.app(11n, 1n, e, WCon{s, WNil{}}), g, w.app(11n, 1n, d, WCon{t, WNil{}})) : {hi.of(Word.and(20n, f, g), Word.and(11n, e, d), Bool.and(s, t)) == U32{_} : U32}
  %and.app(11n, 1n, e, WCon{s, WNil{}}, d, WCon{t, WNil{}}) : {hi.of(Word.and(20n, f, g), Word.and(11n, e, d), Bool.and(s, t)) == U32{w.app(20n, 12n, Word.and(20n, f, g), _)} : U32}
  {==}

law hi.or:
  for +f: Word(20n)
  for +e: Word(11n)
  for +s: Bool
  for +g: Word(20n)
  for +d: Word(11n)
  for +t: Bool
  {hi.of(Word.or(20n, f, g), Word.or(11n, e, d), Bool.or(s, t)) == U32.or(hi.of(f, e, s), hi.of(g, d, t)) : U32}

def hi.or(f, e, s, g, d, t):
  %or.app(20n, 12n, f, w.app(11n, 1n, e, WCon{s, WNil{}}), g, w.app(11n, 1n, d, WCon{t, WNil{}})) : {hi.of(Word.or(20n, f, g), Word.or(11n, e, d), Bool.or(s, t)) == U32{_} : U32}
  %or.app(11n, 1n, e, WCon{s, WNil{}}, d, WCon{t, WNil{}}) : {hi.of(Word.or(20n, f, g), Word.or(11n, e, d), Bool.or(s, t)) == U32{w.app(20n, 12n, Word.or(20n, f, g), _)} : U32}
  {==}

law hi.not:
  for +f: Word(20n)
  for +e: Word(11n)
  for +s: Bool
  {hi.of(Word.not(20n, f), Word.not(11n, e), Bool.not(s)) == U32.not(hi.of(f, e, s)) : U32}

def hi.not(f, e, s):
  %not.app(20n, 12n, f, w.app(11n, 1n, e, WCon{s, WNil{}})) : {hi.of(Word.not(20n, f), Word.not(11n, e), Bool.not(s)) == U32{_} : U32}
  %not.app(11n, 1n, e, WCon{s, WNil{}}) : {hi.of(Word.not(20n, f), Word.not(11n, e), Bool.not(s)) == U32{w.app(20n, 12n, Word.not(20n, f), _)} : U32}
  {==}

# the sign first, then the exponent, then the fraction
law hi.cmp:
  for +f: Word(20n)
  for +e: Word(11n)
  for +s: Bool
  for +g: Word(20n)
  for +d: Word(11n)
  for +t: Bool
  {limb(limb(Bool.cmp(s, t), Word.cmp(11n, e, d)), Word.cmp(20n, f, g)) == U32.cmp(hi.of(f, e, s), hi.of(g, d, t)) : Cmp}

def hi.cmp(f, e, s, g, d, t):
  %cmp.app(20n, 12n, f, w.app(11n, 1n, e, WCon{s, WNil{}}), g, w.app(11n, 1n, d, WCon{t, WNil{}})) : {limb(limb(Bool.cmp(s, t), Word.cmp(11n, e, d)), Word.cmp(20n, f, g)) == _ : Cmp}
  %cmp.app(11n, 1n, e, WCon{s, WNil{}}, d, WCon{t, WNil{}}) : {limb(limb(Bool.cmp(s, t), Word.cmp(11n, e, d)), Word.cmp(20n, f, g)) == limb(_, Word.cmp(20n, f, g)) : Cmp}
  {==}

# the literal masks
law lit.masks:
  {(0 : U32) == hi.of(Word.zero(20n), Word.zero(11n), False{}) : U32}

def lit.masks():
  {==}

law lit.sign:
  {(2147483648 : U32) == hi.of(Word.zero(20n), Word.zero(11n), True{}) : U32}

def lit.sign():
  {==}

law lit.abs:
  {(2147483647 : U32) == hi.of(w.ones(20n), w.ones(11n), False{}) : U32}

def lit.abs():
  {==}

law lit.frac:
  {(1048575 : U32) == hi.of(w.ones(20n), Word.zero(11n), False{}) : U32}

def lit.frac():
  {==}

law lit.inf:
  {(2146435072 : U32) == hi.of(Word.zero(20n), w.ones(11n), False{}) : U32}

def lit.inf():
  {==}

law lit.e:
  {(2047 : U32) == U32{w.app(11n, 21n, w.ones(11n), Word.zero(21n))} : U32}

def lit.e():
  {==}

# The fields of a U32's operations on literal masks
# ------------------------------------------------

# the sign bit: hi .&. 2^31 is 0 just when s is not set
law dec.sign:
  for +f: Word(20n)
  for +e: Word(11n)
  for +s: Bool
  {Bool.not(s) == U32.is_eq(U32.and(hi.of(f, e, s), 2147483648), 0) : Bool}

def dec.sign(f, e, s):
  match s:
    case True{}:
      %hi.and(f, e, True{}, Word.zero(20n), Word.zero(11n), True{}) : {False{} == U32.is_eq(_, 0) : Bool}
      %and.zero(20n, f) : {False{} == U32.is_eq(hi.of(_, Word.and(11n, e, Word.zero(11n)), True{}), 0) : Bool}
      %and.zero(11n, e) : {False{} == U32.is_eq(hi.of(Word.zero(20n), _, True{}), 0) : Bool}
      {==}
    case False{}:
      %hi.and(f, e, False{}, Word.zero(20n), Word.zero(11n), True{}) : {True{} == U32.is_eq(_, 0) : Bool}
      %and.zero(20n, f) : {True{} == U32.is_eq(hi.of(_, Word.and(11n, e, Word.zero(11n)), False{}), 0) : Bool}
      %and.zero(11n, e) : {True{} == U32.is_eq(hi.of(Word.zero(20n), _, False{}), 0) : Bool}
      {==}

# hi .&. 0x7FFFFFFF: the sign cleared
law dec.abs:
  for +f: Word(20n)
  for +e: Word(11n)
  for +s: Bool
  {hi.of(f, e, False{}) == U32.and(hi.of(f, e, s), 2147483647) : U32}

def dec.abs(f, e, s):
  %hi.and(f, e, s, w.ones(20n), w.ones(11n), False{}) : {hi.of(f, e, False{}) == _ : U32}
  %and.ones(20n, f) : {hi.of(f, e, False{}) == hi.of(_, Word.and(11n, e, w.ones(11n)), Bool.and(s, False{})) : U32}
  %and.ones(11n, e) : {hi.of(f, e, False{}) == hi.of(f, _, Bool.and(s, False{})) : U32}
  %and.false(s) : {hi.of(f, e, False{}) == hi.of(f, e, _) : U32}
  {==}

# hi .&. 0xFFFFF: the fraction's high bits
law dec.frac:
  for +f: Word(20n)
  for +e: Word(11n)
  for +s: Bool
  {hi.of(f, Word.zero(11n), False{}) == U32.and(hi.of(f, e, s), 1048575) : U32}

def dec.frac(f, e, s):
  %hi.and(f, e, s, w.ones(20n), Word.zero(11n), False{}) : {hi.of(f, Word.zero(11n), False{}) == _ : U32}
  %and.ones(20n, f) : {hi.of(f, Word.zero(11n), False{}) == hi.of(_, Word.and(11n, e, Word.zero(11n)), Bool.and(s, False{})) : U32}
  %and.zero(11n, e) : {hi.of(f, Word.zero(11n), False{}) == hi.of(f, _, Bool.and(s, False{})) : U32}
  %and.false(s) : {hi.of(f, Word.zero(11n), False{}) == hi.of(f, Word.zero(11n), _) : U32}
  {==}

# hi .|. 2^31: the sign set
law dec.setsign:
  for +f: Word(20n)
  for +e: Word(11n)
  for +s: Bool
  {hi.of(f, e, True{}) == U32.or(hi.of(f, e, s), 2147483648) : U32}

def dec.setsign(f, e, s):
  %hi.or(f, e, s, Word.zero(20n), Word.zero(11n), True{}) : {hi.of(f, e, True{}) == _ : U32}
  %or.zero(20n, f) : {hi.of(f, e, True{}) == hi.of(_, Word.or(11n, e, Word.zero(11n)), Bool.or(s, True{})) : U32}
  %or.zero(11n, e) : {hi.of(f, e, True{}) == hi.of(f, _, Bool.or(s, True{})) : U32}
  %or.true(s) : {hi.of(f, e, True{}) == hi.of(f, e, _) : U32}
  {==}

# hi >> 20: the exponent, then the sign, low
law dec.sh20:
  for f: Word(20n)
  for e: Word(11n)
  for s: Bool
  {U32{w.app(11n, 21n, e, w.app(1n, 20n, WCon{s, WNil{}}, Word.zero(20n)))} == U32.shrn(hi.of(f, e, s), 20n) : U32}

def dec.sh20(f, e, s):
  match f e:
    case WCon{f0,WCon{f1,WCon{f2,WCon{f3,WCon{f4,WCon{f5,WCon{f6,WCon{f7,WCon{f8,WCon{f9,WCon{f10,WCon{f11,WCon{f12,WCon{f13,WCon{f14,WCon{f15,WCon{f16,WCon{f17,WCon{f18,WCon{f19,WNil{}}}}}}}}}}}}}}}}}}}}} WCon{e0,WCon{e1,WCon{e2,WCon{e3,WCon{e4,WCon{e5,WCon{e6,WCon{e7,WCon{e8,WCon{e9,WCon{e10,WNil{}}}}}}}}}}}}:
      {==}

# (hi >> 20) .&. 2047: the exponent
law dec.ex:
  for +f: Word(20n)
  for +e: Word(11n)
  for +s: Bool
  {U32{w.app(11n, 21n, e, Word.zero(21n))} == U32.and(U32.shrn(hi.of(f, e, s), 20n), 2047) : U32}

def dec.ex(f, e, s):
  %dec.sh20(f, e, s) : {U32{w.app(11n, 21n, e, Word.zero(21n))} == U32.and(_, 2047) : U32}
  %and.app(11n, 21n, e, w.app(1n, 20n, WCon{s, WNil{}}, Word.zero(20n)), w.ones(11n), Word.zero(21n)) : {U32{w.app(11n, 21n, e, Word.zero(21n))} == U32{_} : U32}
  %and.ones(11n, e) : {U32{w.app(11n, 21n, e, Word.zero(21n))} == U32{w.app(11n, 21n, _, Word.and(21n, w.app(1n, 20n, WCon{s, WNil{}}, Word.zero(20n)), Word.zero(21n)))} : U32}
  %and.zero(21n, w.app(1n, 20n, WCon{s, WNil{}}, Word.zero(20n))) : {U32{w.app(11n, 21n, e, Word.zero(21n))} == U32{w.app(11n, 21n, e, _)} : U32}
  {==}

# NaN: F64.bend's is_nan is SPEC.bend's cls.nan
# --------------------------------------------

law nan.go:
  for c: Bool
  for c2: Bool
  for z: Bool
  for +s: U32
  for +mh: U32
  for +lo: U32
  for +m: List<&2, U32>
  for +e: U32
  {Bool.and(c, Bool.not(z)) == F.is_nan.v(Bool.pick(F.Fv, c, F.view.special(s, z), Bool.pick(F.Fv, c2, F.view.sub(s, mh, lo, z), F.FFin{s, m, e}))) : Bool}

def nan.go(c, c2, z, s, mh, lo, m, e):
  match c:
    case True{}:
      match z:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      match c2:
        case True{}:
          match z:
            case True{}:
              {==}
            case False{}:
              {==}
        case False{}:
          {==}

law nan.same:
  for x: F.F64
  {S.cls.nan(x) == F.is_nan(x) : Bool}

def nan.same(x):
  match x:
    case F.F64{+hi, +lo}:
      nan.go(U32.is_eq(((hi >> 20n : U32) .&. 2047 : U32), 2047), U32.is_eq(((hi >> 20n : U32) .&. 2047 : U32), 0), U32.is_eq(((hi .&. 1048575 : U32) .|. lo : U32), 0), (hi .&. 2147483648 : U32), (hi .&. 1048575 : U32), lo, F.big.of2(((hi .&. 1048575 : U32) .|. 1048576 : U32), lo), ((F.OFF() + ((hi >> 20n : U32) .&. 2047 : U32) : U32) - 1075 : U32))

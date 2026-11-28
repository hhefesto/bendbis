import Base

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# NUM: facts about Base's Nat, Word and U32 that the F64 proofs (OPEN.bend's
# laws, toward LAWS.bend) stand on, each proven (`bend lib/NUM.bend
# --verdict`). Base defines U32 as U32{Word(32n)}, its operations as Word's
# (bit by bit, the least significant bit first), so what a U32 operation
# computes is provable from Base itself, with no axiom: Word.to_nat reads a
# word as the natural it encodes, and each law here says an operation is
# the Nat operation it stands for.
#
# A law is stated as "the Nat side == the Word side": a proof rewrites the
# Word side's recursive call into its Nat value (%ih : {... == f(_)}), and
# what is left is a law about Nat.

# Word.cmp is Nat.cmp of the values
# ---------------------------------
#
# Word.cmp reads the high bits first (the tail, Word.cmp.fin's t) and the
# bit at hand when they tie; on values, the bit is the low one of
# 2x + bit. The four lemmas: Nat.cmp of 2a + i and 2b + j, for each pair
# of bits, is Word.cmp.fin(i, j, Nat.cmp(a, b)).

law cmp.d00:
  for a: Nat
  for b: Nat
  {Nat.cmp(Nat.double(a), Nat.double(b)) == Word.cmp.fin(False{}, False{}, Nat.cmp(a, b)) : Cmp}

def cmp.d00(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      cmp.d00(p, q)

law cmp.d01:
  for a: Nat
  for b: Nat
  {Nat.cmp(Nat.double(a), 1n+Nat.double(b)) == Word.cmp.fin(False{}, True{}, Nat.cmp(a, b)) : Cmp}

def cmp.d01(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      cmp.d01(p, q)

law cmp.d10:
  for a: Nat
  for b: Nat
  {Nat.cmp(1n+Nat.double(a), Nat.double(b)) == Word.cmp.fin(True{}, False{}, Nat.cmp(a, b)) : Cmp}

def cmp.d10(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      cmp.d10(p, q)

law cmp.d11:
  for a: Nat
  for b: Nat
  {Nat.cmp(1n+Nat.double(a), 1n+Nat.double(b)) == Word.cmp.fin(True{}, True{}, Nat.cmp(a, b)) : Cmp}

def cmp.d11(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      cmp.d11(p, q)

law w.cmp:
  for n: Nat
  for a: Word(n)
  for b: Word(n)
  {Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b)) == Word.cmp(n, a, b) : Cmp}

def w.cmp(n, a, b):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          %w.cmp(p, at, bt) : {Nat.cmp(Nat.double(Word.to_nat(p, at)), Nat.double(Word.to_nat(p, bt))) == Word.cmp.fin(False{}, False{}, _) : Cmp}
          cmp.d00(Word.to_nat(p, at), Word.to_nat(p, bt))
        case WCon{False{}, +at} WCon{True{}, +bt}:
          %w.cmp(p, at, bt) : {Nat.cmp(Nat.double(Word.to_nat(p, at)), 1n+Nat.double(Word.to_nat(p, bt))) == Word.cmp.fin(False{}, True{}, _) : Cmp}
          cmp.d01(Word.to_nat(p, at), Word.to_nat(p, bt))
        case WCon{True{}, +at} WCon{False{}, +bt}:
          %w.cmp(p, at, bt) : {Nat.cmp(1n+Nat.double(Word.to_nat(p, at)), Nat.double(Word.to_nat(p, bt))) == Word.cmp.fin(True{}, False{}, _) : Cmp}
          cmp.d10(Word.to_nat(p, at), Word.to_nat(p, bt))
        case WCon{True{}, +at} WCon{True{}, +bt}:
          %w.cmp(p, at, bt) : {Nat.cmp(1n+Nat.double(Word.to_nat(p, at)), 1n+Nat.double(Word.to_nat(p, bt))) == Word.cmp.fin(True{}, True{}, _) : Cmp}
          cmp.d11(Word.to_nat(p, at), Word.to_nat(p, bt))

# U32.cmp, and so U32.is_eq, is_lt, ..., are Nat's on U32.to_nat
law u32.cmp:
  for a: U32
  for b: U32
  {Nat.cmp(U32.to_nat(a), U32.to_nat(b)) == U32.cmp(a, b) : Cmp}

def u32.cmp(a, b):
  match a b:
    case U32{x} U32{y}:
      w.cmp(32n, x, y)

# Nat's arithmetic: Base's Nat.add recurses on its first argument,
# Nat.mul on its first (adding the second), Nat.pow on its exponent
# ----------------------------------------------------------------------

law add.zero_r:
  for +a: Nat
  {Nat.add(a, 0n) == a : Nat}

def add.zero_r(a):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      %add.zero_r(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

law add.succ_r:
  for +a: Nat
  for +b: Nat
  {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}

def add.succ_r(a, b):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      %add.succ_r(p, b) : {1n+Nat.add(p, 1n+b) == 1n+_ : Nat}
      {==}

law add.comm:
  for +a: Nat
  for +b: Nat
  {Nat.add(a, b) == Nat.add(b, a) : Nat}

def add.comm(a, b):
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add.zero_r(b))
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add.succ_r(b, p)) : {1n+Nat.add(p, b) == _ : Nat}
      %add.comm(p, b) : {1n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

law add.assoc:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}

def add.assoc(a, b, c):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      %add.assoc(p, b, c) : {1n+Nat.add(Nat.add(p, b), c) == 1n+_ : Nat}
      {==}

law double.add:
  for +a: Nat
  {Nat.double(a) == Nat.add(a, a) : Nat}

def double.add(a):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), add.succ_r(p, p)) : {2n+Nat.double(p) == 1n+_ : Nat}
      %double.add(p) : {2n+Nat.double(p) == 2n+_ : Nat}
      {==}

law add.swap:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}

def add.swap(a, b, c):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(b, 1n+Nat.add(p, c)), 1n+Nat.add(b, Nat.add(p, c)), add.succ_r(b, Nat.add(p, c))) : {1n+Nat.add(p, Nat.add(b, c)) == _ : Nat}
      %add.swap(p, b, c) : {1n+Nat.add(p, Nat.add(b, c)) == 1n+_ : Nat}
      {==}

law mul.zero_r:
  for +a: Nat
  {Nat.mul(a, 0n) == 0n : Nat}

def mul.zero_r(a):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      mul.zero_r(p)

law mul.succ_r:
  for +a: Nat
  for +b: Nat
  {Nat.mul(a, 1n+b) == Nat.add(a, Nat.mul(a, b)) : Nat}

def mul.succ_r(a, b):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.mul(p, 1n+b), Nat.add(p, Nat.mul(p, b)), mul.succ_r(p, b)) : {1n+Nat.add(b, _) == 1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))) : Nat}
      %add.swap(b, p, Nat.mul(p, b)) : {1n+Nat.add(b, Nat.add(p, Nat.mul(p, b))) == 1n+_ : Nat}
      {==}

law mul.comm:
  for +a: Nat
  for +b: Nat
  {Nat.mul(a, b) == Nat.mul(b, a) : Nat}

def mul.comm(a, b):
  match a:
    case 0n:
      Equal.sym(Nat, Nat.mul(b, 0n), 0n, mul.zero_r(b))
    case 1n+(+p):
      %Equal.sym(Nat, Nat.mul(b, 1n+p), Nat.add(b, Nat.mul(b, p)), mul.succ_r(b, p)) : {Nat.add(b, Nat.mul(p, b)) == _ : Nat}
      %mul.comm(p, b) : {Nat.add(b, Nat.mul(p, b)) == Nat.add(b, _) : Nat}
      {==}

law mul.distrib_r:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.mul(Nat.add(a, b), c) == Nat.add(Nat.mul(a, c), Nat.mul(b, c)) : Nat}

def mul.distrib_r(a, b, c):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.mul(Nat.add(p, b), c), Nat.add(Nat.mul(p, c), Nat.mul(b, c)), mul.distrib_r(p, b, c)) : {Nat.add(c, _) == Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.mul(b, c)) : Nat}
      %add.assoc(c, Nat.mul(p, c), Nat.mul(b, c)) : {_ == Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.mul(b, c)) : Nat}
      {==}

law mul.assoc:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.mul(Nat.mul(a, b), c) == Nat.mul(a, Nat.mul(b, c)) : Nat}

def mul.assoc(a, b, c):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      %mul.assoc(p, b, c) : {Nat.mul(Nat.add(b, Nat.mul(p, b)), c) == Nat.add(Nat.mul(b, c), _) : Nat}
      mul.distrib_r(b, Nat.mul(p, b), c)

# Nat.cmp: adding on the left keeps it
law cmp.add_l:
  for +c: Nat
  for +a: Nat
  for +b: Nat
  {Nat.cmp(Nat.add(c, a), Nat.add(c, b)) == Nat.cmp(a, b) : Cmp}

def cmp.add_l(c, a, b):
  match c:
    case 0n:
      {==}
    case 1n+(+p):
      cmp.add_l(p, a, b)

import Base
import ./NUM.bend as N

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# BN: binary naturals, the values the F64 proofs (OPEN.bend's laws) reason
# about, each law proven (`bend lib/BN.bend --verdict`).
#
# Why not Nat: Bend's checker normalizes a goal's terms, and Nat is unary,
# so a goal that holds 2^20 (F64.bend's OFF) or 2^52 as a Nat overflows
# the checker's stack (measured: Nat.add(x, Nat.pow(2n, 20n)) against
# itself, after one step of reduction, overflows; 2^10 does not). A Bn
# holds 2^52 in 53 constructors. Laws here are stated on Bn; their proofs
# go through Nat (bn.nat) only on variables, where nothing is computed.
#
# A Bn is read least significant bit first, and may end in zero bits
# (Bo{Bz{}} is 0 too): bn.cmp compares values, so "a equals b" is
# bn.cmp(a, b) == EQ{}, not a == b.

type Bn is Data:
  Bz{}
  Bo{t: Bn}
  Bi{t: Bn}

# the value, unary (only ever on variables)
def bn.nat(x: Bn) -> Nat:
  match x:
    case Bz{}:
      0n
    case Bo{t}:
      Nat.double(bn.nat(t))
    case Bi{t}:
      1n+Nat.double(bn.nat(t))

# compare values: the higher bits first, as Word.cmp does
def bn.cmp(a: Bn, b: Bn) -> Cmp:
  match a b:
    case Bz{} Bz{}:
      EQ{}
    case Bz{} Bo{t}:
      bn.cmp(Bz{}, t)
    case Bz{} Bi{t}:
      LT{}
    case Bo{s} Bz{}:
      bn.cmp(s, Bz{})
    case Bi{s} Bz{}:
      GT{}
    case Bo{s} Bo{t}:
      Word.cmp.fin(False{}, False{}, bn.cmp(s, t))
    case Bo{s} Bi{t}:
      Word.cmp.fin(False{}, True{}, bn.cmp(s, t))
    case Bi{s} Bo{t}:
      Word.cmp.fin(True{}, False{}, bn.cmp(s, t))
    case Bi{s} Bi{t}:
      Word.cmp.fin(True{}, True{}, bn.cmp(s, t))

# a word's value as a Bn: its bits, as they are
def bn.of_w(n: Nat, w: Word(n)) -> Bn:
  match n:
    case 0n:
      Bz{}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Bo{bn.of_w(p, t)}
        case WCon{True{}, t}:
          Bi{bn.of_w(p, t)}

def bn.of_u32(x: U32) -> Bn:
  match x:
    case U32{w}:
      bn.of_w(32n, w)

# bn.cmp is Nat.cmp of the values
# -------------------------------

law z.d:
  for +x: Nat
  {Nat.cmp(0n, Nat.double(x)) == Nat.cmp(0n, x) : Cmp}

def z.d(x):
  match x:
    case 0n:
      {==}
    case 1n+p:
      {==}

law z.dr:
  for +x: Nat
  {Nat.cmp(Nat.double(x), 0n) == Nat.cmp(x, 0n) : Cmp}

def z.dr(x):
  match x:
    case 0n:
      {==}
    case 1n+p:
      {==}

law bn.cmp.nat:
  for a: Bn
  for b: Bn
  {Nat.cmp(bn.nat(a), bn.nat(b)) == bn.cmp(a, b) : Cmp}

def bn.cmp.nat(a, b):
  match a b:
    case Bz{} Bz{}:
      {==}
    case Bz{} Bo{+t}:
      %bn.cmp.nat(Bz{}, t) : {Nat.cmp(0n, Nat.double(bn.nat(t))) == _ : Cmp}
      z.d(bn.nat(t))
    case Bz{} Bi{t}:
      {==}
    case Bo{+s} Bz{}:
      %bn.cmp.nat(s, Bz{}) : {Nat.cmp(Nat.double(bn.nat(s)), 0n) == _ : Cmp}
      z.dr(bn.nat(s))
    case Bi{s} Bz{}:
      {==}
    case Bo{+s} Bo{+t}:
      %bn.cmp.nat(s, t) : {Nat.cmp(Nat.double(bn.nat(s)), Nat.double(bn.nat(t))) == Word.cmp.fin(False{}, False{}, _) : Cmp}
      N.cmp.d00(bn.nat(s), bn.nat(t))
    case Bo{+s} Bi{+t}:
      %bn.cmp.nat(s, t) : {Nat.cmp(Nat.double(bn.nat(s)), 1n+Nat.double(bn.nat(t))) == Word.cmp.fin(False{}, True{}, _) : Cmp}
      N.cmp.d01(bn.nat(s), bn.nat(t))
    case Bi{+s} Bo{+t}:
      %bn.cmp.nat(s, t) : {Nat.cmp(1n+Nat.double(bn.nat(s)), Nat.double(bn.nat(t))) == Word.cmp.fin(True{}, False{}, _) : Cmp}
      N.cmp.d10(bn.nat(s), bn.nat(t))
    case Bi{+s} Bi{+t}:
      %bn.cmp.nat(s, t) : {Nat.cmp(1n+Nat.double(bn.nat(s)), 1n+Nat.double(bn.nat(t))) == Word.cmp.fin(True{}, True{}, _) : Cmp}
      N.cmp.d11(bn.nat(s), bn.nat(t))

# a word's Bn has the word's value
law bn.of_w.nat:
  for n: Nat
  for w: Word(n)
  {bn.nat(bn.of_w(n, w)) == Word.to_nat(n, w) : Nat}

def bn.of_w.nat(n, w):
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{False{}, +t}:
          %bn.of_w.nat(p, t) : {Nat.double(bn.nat(bn.of_w(p, t))) == Nat.double(_) : Nat}
          {==}
        case WCon{True{}, +t}:
          %bn.of_w.nat(p, t) : {1n+Nat.double(bn.nat(bn.of_w(p, t))) == 1n+Nat.double(_) : Nat}
          {==}

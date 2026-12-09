import Base
import ../Arr.bend as A

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# ARR: the laws of bendbis's array (lib/Arr.bend) against its meaning,
# the list of its cells (DESIGN.md, "ana-fit", the array type). Each law is
# proven: `bend lib/ana/ARR.bend --verdict` (upstream 0e2f38f7, and 2.0.39).
#
# What an Arr's operations do at each level of its tree is an operation on
# the list: a Br node's list is its halves' lists appended, and a read or
# a write at index i goes to the low half when i is below the low half's
# cells h, else to the high half at i - h (Arr.bend's down). get.app and
# set.app say that is List.get and List.set on the appended list, for
# every list and index; two.get and two.set say it of a Br node whose low
# half has h cells. At a leaf, the operation is Base's Array.get or
# Array.set (Base's own meaning, lib/ana/STORE.bend). An Arr of one leaf is
# a Base array, operation for operation (one.get, one.set): the store of a
# program that fits one leaf holds the bits it holds on Base's Array.

# a list of F32s, every cell Data (Array.to_list answers a linear list)
def l2(xs: List<F32>) -> List<&2, F32>:
  match xs:
    case Nil{}:
      Nil{}
    case h <> t:
      h <> l2(t)

# the list an Arr's tree means
def list(t: A.Tr<F32>) -> List<&2, F32>:
  match t:
    case A.Lf{a}:
      l2(Array.to_list(~F32, a))
    case A.Br{lo, hi}:
      List.append(&2, F32, list(lo), list(hi))

# Reading an appended list
# ------------------------

law get.app:
  for xs: List<&2, F32>
  for ys: List<&2, F32>
  for i: Nat
  {List.get(&2, F32, List.append(&2, F32, xs, ys), i) == Bool.pick(Maybe<&2, F32>, Nat.is_lt(i, List.length(&2, F32, xs)), List.get(&2, F32, xs, i), List.get(&2, F32, ys, Nat.sub(i, List.length(&2, F32, xs)))) : Maybe<&2, F32>}

def get.app(xs, ys, i):
  match xs:
    case Nil{}:
      match i:
        case 0n:
          {==}
        case 1n+p:
          {==}
    case h <> t:
      match i:
        case 0n:
          {==}
        case 1n+p:
          get.app(t, ys, p)

# Writing an appended list
# ------------------------

law pick.con:
  for c: Bool
  for h: F32
  for xs: List<&2, F32>
  for ys: List<&2, F32>
  {h <> Bool.pick(List<&2, F32>, c, xs, ys) == Bool.pick(List<&2, F32>, c, h <> xs, h <> ys) : List<&2, F32>}

def pick.con(c, h, xs, ys):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

law set.app:
  for +xs: List<&2, F32>
  for +ys: List<&2, F32>
  for +i: Nat
  for +v: F32
  {List.set(&2, F32, List.append(&2, F32, xs, ys), i, v) == Bool.pick(List<&2, F32>, Nat.is_lt(i, List.length(&2, F32, xs)), List.append(&2, F32, List.set(&2, F32, xs, i, v), ys), List.append(&2, F32, xs, List.set(&2, F32, ys, Nat.sub(i, List.length(&2, F32, xs)), v))) : List<&2, F32>}

def set.app(xs, ys, i, v):
  match xs:
    case Nil{}:
      match i:
        case 0n:
          {==}
        case 1n+ +p:
          {==}
    case +h <> +t:
      match i:
        case 0n:
          {==}
        case 1n+ +p:
          %pick.con(Nat.is_lt(p, List.length(&2, F32, t)), h, List.append(&2, F32, List.set(&2, F32, t, p, v), ys), List.append(&2, F32, t, List.set(&2, F32, ys, Nat.sub(p, List.length(&2, F32, t)), v))) : {h <> List.set(&2, F32, List.append(&2, F32, t, ys), p, v) == _ : List<&2, F32>}
          %set.app(t, ys, p, v) : {h <> List.set(&2, F32, List.append(&2, F32, t, ys), p, v) == h <> _ : List<&2, F32>}
          {==}

# A Br level is a read or write of the appended list
# ---------------------------------------------------

# a Br node whose low half holds h cells: cell i is the low half's cell i
# when i < h, else the high half's cell i - h (what down does)
law two.get:
  for lo: A.Tr<F32>
  for hi: A.Tr<F32>
  for h: Nat
  for +i: Nat
  for e: {List.length(&2, F32, list(lo)) == h : Nat}
  {List.get(&2, F32, list(A.Br{lo, hi}), i) == Bool.pick(Maybe<&2, F32>, Nat.is_lt(i, h), List.get(&2, F32, list(lo), i), List.get(&2, F32, list(hi), Nat.sub(i, h))) : Maybe<&2, F32>}

def two.get(lo, hi, h, i, e):
  %e : {List.get(&2, F32, list(A.Br{lo, hi}), i) == Bool.pick(Maybe<&2, F32>, Nat.is_lt(i, _), List.get(&2, F32, list(lo), i), List.get(&2, F32, list(hi), Nat.sub(i, _))) : Maybe<&2, F32>}
  get.app(list(lo), list(hi), i)

# and the write (what down does, then the write)
law two.set:
  for lo: A.Tr<F32>
  for hi: A.Tr<F32>
  for h: Nat
  for +i: Nat
  for +v: F32
  for e: {List.length(&2, F32, list(lo)) == h : Nat}
  {List.set(&2, F32, list(A.Br{lo, hi}), i, v) == Bool.pick(List<&2, F32>, Nat.is_lt(i, h), List.append(&2, F32, List.set(&2, F32, list(lo), i, v), list(hi)), List.append(&2, F32, list(lo), List.set(&2, F32, list(hi), Nat.sub(i, h), v))) : List<&2, F32>}

def two.set(lo, hi, h, i, v, e):
  %e : {List.set(&2, F32, list(A.Br{lo, hi}), i, v) == Bool.pick(List<&2, F32>, Nat.is_lt(i, _), List.append(&2, F32, List.set(&2, F32, list(lo), i, v), list(hi)), List.append(&2, F32, list(lo), List.set(&2, F32, list(hi), Nat.sub(i, _), v))) : List<&2, F32>}
  set.app(list(lo), list(hi), i, v)

# Down and back up
# ----------------

# a leaf in focus, put back in its place
def plug(f: A.Fo<F32>) -> A.Tr<F32>:
  match f:
    case A.Fo{a, i, u}:
      A.up(~F32, u, A.Lf{a})

# going down to a leaf and back up, the leaf unchanged, rebuilds the tree
# (whatever the index): a read leaves the store as it found it, and a
# write changes only the leaf it reached
law down.up:
  for t: A.Tr<F32>
  for +hs: List<&2, Nat>
  for +i: Nat
  for z: Bool
  for u: A.Up<F32>
  {plug(A.down(~F32, t, hs, i, z, u)) == A.up(~F32, u, t) : A.Tr<F32>}

def down.up(t, hs, i, z, u):
  match t hs z:
    case A.Lf{a} _ _:
      {==}
    case A.Br{lo, hi} Con{+h, +r} True{}:
      down.up(lo, r, i, A.low(r, i), A.ULo{hi, u})
    case A.Br{lo, hi} Con{+h, +r} False{}:
      down.up(hi, r, Nat.sub(i, h), A.low(r, Nat.sub(i, h)), A.UHi{lo, u})
    case A.Br{lo, hi} Nil{} _:
      down.up(lo, Nil{}, i, True{}, A.ULo{hi, u})

# One leaf is Base's Array
# ------------------------

law snd.one:
  for r: Array<F32> & F32
  {Pair.snd(A.Arr<F32>, F32, A.get.one(~F32, r)) == Pair.snd(Array<F32>, F32, r) : F32}

def snd.one(r):
  match r:
    case (a, x):
      {==}

# a read of an Arr of one leaf reads what Array.get reads
law one.get:
  for a: Array<F32>
  for u: U32
  {Pair.snd(A.Arr<F32>, F32, A.get(~F32, A.One{a}, u)) == Pair.snd(Array<F32>, F32, Array.get(F32, a, u)) : F32}

def one.get(a, u):
  snd.one(Array.get(F32, a, u))

# and a write is Array.set
law one.set:
  for a: Array<F32>
  for u: U32
  for v: F32
  {A.set(~F32, A.One{a}, u, v) == A.One{Array.set(F32, a, u, v)} : A.Arr<F32>}

def one.set(a, u, v):
  {==}

law min.self:
  for d: Nat
  {d == Nat.min(d, d) : Nat}

def min.self(d):
  match d:
    case 0n:
      {==}
    case 1n+p:
      %min.self(p) : {1n+p == 1n+_ : Nat}
      {==}

law sub.self:
  for d: Nat
  {0n == Nat.sub(d, d) : Nat}

def sub.self(d):
  match d:
    case 0n:
      {==}
    case 1n+p:
      sub.self(p)

# a new store that fits one leaf is Array.new's
law one.new:
  for +d: Nat
  for v: F32
  {A.new(~F32, d, d, v) == A.One{Array.new(F32, d, v)} : A.Arr<F32>}

def one.new(d, v):
  %min.self(d) : {A.new.at(~F32, Nat.sub(d, _), d, _, v) == A.One{Array.new(F32, d, v)} : A.Arr<F32>}
  %sub.self(d) : {A.new.at(~F32, _, d, d, v) == A.One{Array.new(F32, d, v)} : A.Arr<F32>}
  {==}

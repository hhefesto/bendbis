import Base

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# STORE: what ana's store means (DESIGN.md, "ana-fit", item b). ana keeps
# its whole model, gradients and optimizer state in one Array<F32> and
# reads and writes it by U32 offsets (Dense/Io.bend, Bulk.bend), so the
# store's meaning is the first thing every faster executor must keep.
#
# The model. An array is a binary tree whose leaves are its cells; a cell
# is named by a path, the directions from the root (False: the low half,
# True: the high half; a path that ends early goes low). The meaning of an
# array is the total function from paths to cells, `at`; `put` is the
# function updated at one path. Base's Array.get and Array.set name a
# cell by a U32 index instead: on an array of depth d, index i is the path
# of i's d low bits, the high bit first (`bits`), so indices wrap mod 2^d.
#
# The laws, in Elliott's sense (the meaning of an operation is the
# operation on meanings):
#
#   at(put(a, p, v), q) = v if p and q reach the same cell, else at(a, q)
#   at(new(d, v), p)    = v
#   get(a, i)           = (a, at(a, bits(d, i)))    a of depth d
#   set(a, i, v)        = put(a, bits(d, i), v)     a of depth d
#
# The first two are proven here for every array, path and value. The last
# two are proven by computation at depths 0, 1 and 2 for every index (and
# a wrapped one), every cell and every value symbolic; at greater depths
# they are tested (lib/ana/tests/store.bend, compiled, against a log of
# writes). `bend lib/ana/STORE.bend --verdict` (upstream 0e2f38f7).
#
# The wall (`wall.*`, last): at depth 32, Base's Array.size wraps to 0 (a
# U32 holds 2^32 as 0), and Base's get and set then walk the high half at
# every node, so indices 0 and 5 name one cell. Base's own definition, the
# reference meaning G, is not the store model past depth 31: lifting the
# runtime's depth cap to 32 (2^32 F32 cells) would make a compiled array
# disagree with G. A store past 2^31 cells needs a new addition with its
# own definition (DESIGN.md, ana-fit, item 4), not a lifted cap.

# The model
# ---------

# the cell a path reaches
def at(a: Array<F32>, p: List<Bool>) -> F32:
  match a p:
    case ALeaf{x} _:
      x
    case ANode{xs, ys} Nil{}:
      at(xs, Nil{})
    case ANode{xs, ys} Con{False{}, t}:
      at(xs, t)
    case ANode{xs, ys} Con{True{}, t}:
      at(ys, t)

# the array whose cell at p is v, every other cell a's
def put(a: Array<F32>, p: List<Bool>, v: F32) -> Array<F32>:
  match a p:
    case ALeaf{x} _:
      ALeaf{v}
    case ANode{xs, ys} Nil{}:
      ANode{put(xs, Nil{}, v), ys}
    case ANode{xs, ys} Con{False{}, t}:
      ANode{put(xs, t, v), ys}
    case ANode{xs, ys} Con{True{}, t}:
      ANode{xs, put(ys, t, v)}

# whether two paths reach the same cell of a (an end goes low)
def same(a: Array<F32>, p: List<Bool>, q: List<Bool>) -> Bool:
  match a p q:
    case ALeaf{x} _ _:
      True{}
    case ANode{xs, ys} Nil{} Nil{}:
      same(xs, Nil{}, Nil{})
    case ANode{xs, ys} Nil{} Con{False{}, u}:
      same(xs, Nil{}, u)
    case ANode{xs, ys} Con{False{}, t} Nil{}:
      same(xs, t, Nil{})
    case ANode{xs, ys} Con{False{}, t} Con{False{}, u}:
      same(xs, t, u)
    case ANode{xs, ys} Con{True{}, t} Con{True{}, u}:
      same(ys, t, u)
    case ANode{xs, ys} _ _:
      False{}

# an index's path at depth d: its d low bits, the high bit first (read
# with shifts and masks, not with Base's compare-and-subtract walk)
def bits(d: Nat, +i: U32) -> List<Bool>:
  match d:
    case 0n:
      Nil{}
    case 1n+ +k:
      U32.is_eq(U32.and(U32.shrn(i, k), 1), 1) <> bits(k, i)

# The laws over every array
# -------------------------

# set's meaning is the function updated at one path
law at.put:
  for a: Array<F32>
  for p: List<Bool>
  for q: List<Bool>
  for v: F32
  {at(put(a, p, v), q) == Bool.pick(F32, same(a, p, q), v, at(a, q)) : F32}

def at.put(a, p, q, v):
  match a:
    case ALeaf{x}:
      {==}
    case ANode{xs, ys}:
      match p q:
        case Nil{} Nil{}:
          at.put(xs, Nil{}, Nil{}, v)
        case Nil{} Con{False{}, u}:
          at.put(xs, Nil{}, u, v)
        case Nil{} Con{True{}, u}:
          {==}
        case Con{False{}, t} Nil{}:
          at.put(xs, t, Nil{}, v)
        case Con{False{}, t} Con{False{}, u}:
          at.put(xs, t, u, v)
        case Con{False{}, t} Con{True{}, u}:
          {==}
        case Con{True{}, t} Nil{}:
          {==}
        case Con{True{}, t} Con{False{}, u}:
          {==}
        case Con{True{}, t} Con{True{}, u}:
          at.put(ys, t, u, v)

# a path reaches its own cell
law same.refl:
  for a: Array<F32>
  for p: List<Bool>
  {same(a, p, p) == True{} : Bool}

def same.refl(a, p):
  match a:
    case ALeaf{x}:
      {==}
    case ANode{xs, ys}:
      match p:
        case Nil{}:
          same.refl(xs, Nil{})
        case Con{False{}, t}:
          same.refl(xs, t)
        case Con{True{}, t}:
          same.refl(ys, t)

# so a cell reads what was put there
law at.put.same:
  for a: Array<F32>
  for p: List<Bool>
  for v: F32
  {at(put(a, p, v), p) == v : F32}

def at.put.same(a, p, v):
  match a:
    case ALeaf{x}:
      {==}
    case ANode{xs, ys}:
      match p:
        case Nil{}:
          at.put.same(xs, Nil{}, v)
        case Con{False{}, t}:
          at.put.same(xs, t, v)
        case Con{True{}, t}:
          at.put.same(ys, t, v)

# a new array is the constant function
law at.new:
  for d: Nat
  for v: F32
  for p: List<Bool>
  {at(Array.new(F32, d, v), p) == v : F32}

def at.new(d, v, p):
  match d:
    case 0n:
      {==}
    case 1n+k:
      match p:
        case Nil{}:
          at.new(k, v, Nil{})
        case Con{False{}, t}:
          at.new(k, v, t)
        case Con{True{}, t}:
          at.new(k, v, t)

# Base's get and set are the model, by computation at depths 0 to 2
# -----------------------------------------------------------------

def A0(x: F32) -> Array<F32>:
  ALeaf{x}

def A1(x0: F32, x1: F32) -> Array<F32>:
  ANode{ALeaf{x0}, ALeaf{x1}}

def A2(x0: F32, x1: F32, x2: F32, x3: F32) -> Array<F32>:
  ANode{A1(x0, x1), A1(x2, x3)}

law get.d0.i0:
  for x: F32
  {Array.get(F32, A0(x), 0) == (A0(x), at(A0(x), bits(0n, 0))) : Array<F32> & F32}

def get.d0.i0(x):
  {==}

law get.d0.i7:
  for x: F32
  {Array.get(F32, A0(x), 7) == (A0(x), at(A0(x), bits(0n, 7))) : Array<F32> & F32}

def get.d0.i7(x):
  {==}

law set.d0.i0:
  for x: F32
  for v: F32
  {Array.set(F32, A0(x), 0, v) == put(A0(x), bits(0n, 0), v) : Array<F32>}

def set.d0.i0(x, v):
  {==}

law get.d1.i0:
  for x0: F32
  for x1: F32
  {Array.get(F32, A1(x0, x1), 0) == (A1(x0, x1), at(A1(x0, x1), bits(1n, 0))) : Array<F32> & F32}

def get.d1.i0(x0, x1):
  {==}

law get.d1.i1:
  for x0: F32
  for x1: F32
  {Array.get(F32, A1(x0, x1), 1) == (A1(x0, x1), at(A1(x0, x1), bits(1n, 1))) : Array<F32> & F32}

def get.d1.i1(x0, x1):
  {==}

law get.d1.i6:
  for x0: F32
  for x1: F32
  {Array.get(F32, A1(x0, x1), 6) == (A1(x0, x1), at(A1(x0, x1), bits(1n, 6))) : Array<F32> & F32}

def get.d1.i6(x0, x1):
  {==}

law set.d1.i0:
  for x0: F32
  for x1: F32
  for v: F32
  {Array.set(F32, A1(x0, x1), 0, v) == put(A1(x0, x1), bits(1n, 0), v) : Array<F32>}

def set.d1.i0(x0, x1, v):
  {==}

law set.d1.i1:
  for x0: F32
  for x1: F32
  for v: F32
  {Array.set(F32, A1(x0, x1), 1, v) == put(A1(x0, x1), bits(1n, 1), v) : Array<F32>}

def set.d1.i1(x0, x1, v):
  {==}

law set.d1.i3:
  for x0: F32
  for x1: F32
  for v: F32
  {Array.set(F32, A1(x0, x1), 3, v) == put(A1(x0, x1), bits(1n, 3), v) : Array<F32>}

def set.d1.i3(x0, x1, v):
  {==}

law get.d2.i0:
  for x0: F32
  for x1: F32
  for x2: F32
  for x3: F32
  {Array.get(F32, A2(x0, x1, x2, x3), 0) == (A2(x0, x1, x2, x3), at(A2(x0, x1, x2, x3), bits(2n, 0))) : Array<F32> & F32}

def get.d2.i0(x0, x1, x2, x3):
  {==}

law get.d2.i1:
  for x0: F32
  for x1: F32
  for x2: F32
  for x3: F32
  {Array.get(F32, A2(x0, x1, x2, x3), 1) == (A2(x0, x1, x2, x3), at(A2(x0, x1, x2, x3), bits(2n, 1))) : Array<F32> & F32}

def get.d2.i1(x0, x1, x2, x3):
  {==}

law get.d2.i2:
  for x0: F32
  for x1: F32
  for x2: F32
  for x3: F32
  {Array.get(F32, A2(x0, x1, x2, x3), 2) == (A2(x0, x1, x2, x3), at(A2(x0, x1, x2, x3), bits(2n, 2))) : Array<F32> & F32}

def get.d2.i2(x0, x1, x2, x3):
  {==}

law get.d2.i3:
  for x0: F32
  for x1: F32
  for x2: F32
  for x3: F32
  {Array.get(F32, A2(x0, x1, x2, x3), 3) == (A2(x0, x1, x2, x3), at(A2(x0, x1, x2, x3), bits(2n, 3))) : Array<F32> & F32}

def get.d2.i3(x0, x1, x2, x3):
  {==}

law get.d2.i6:
  for x0: F32
  for x1: F32
  for x2: F32
  for x3: F32
  {Array.get(F32, A2(x0, x1, x2, x3), 6) == (A2(x0, x1, x2, x3), at(A2(x0, x1, x2, x3), bits(2n, 6))) : Array<F32> & F32}

def get.d2.i6(x0, x1, x2, x3):
  {==}

law set.d2.i0:
  for x0: F32
  for x1: F32
  for x2: F32
  for x3: F32
  for v: F32
  {Array.set(F32, A2(x0, x1, x2, x3), 0, v) == put(A2(x0, x1, x2, x3), bits(2n, 0), v) : Array<F32>}

def set.d2.i0(x0, x1, x2, x3, v):
  {==}

law set.d2.i1:
  for x0: F32
  for x1: F32
  for x2: F32
  for x3: F32
  for v: F32
  {Array.set(F32, A2(x0, x1, x2, x3), 1, v) == put(A2(x0, x1, x2, x3), bits(2n, 1), v) : Array<F32>}

def set.d2.i1(x0, x1, x2, x3, v):
  {==}

law set.d2.i2:
  for x0: F32
  for x1: F32
  for x2: F32
  for x3: F32
  for v: F32
  {Array.set(F32, A2(x0, x1, x2, x3), 2, v) == put(A2(x0, x1, x2, x3), bits(2n, 2), v) : Array<F32>}

def set.d2.i2(x0, x1, x2, x3, v):
  {==}

law set.d2.i3:
  for x0: F32
  for x1: F32
  for x2: F32
  for x3: F32
  for v: F32
  {Array.set(F32, A2(x0, x1, x2, x3), 3, v) == put(A2(x0, x1, x2, x3), bits(2n, 3), v) : Array<F32>}

def set.d2.i3(x0, x1, x2, x3, v):
  {==}

law set.d2.i5:
  for x0: F32
  for x1: F32
  for x2: F32
  for x3: F32
  for v: F32
  {Array.set(F32, A2(x0, x1, x2, x3), 5, v) == put(A2(x0, x1, x2, x3), bits(2n, 5), v) : Array<F32>}

def set.d2.i5(x0, x1, x2, x3, v):
  {==}

# The wall: Base's Array past depth 31 is not the model
# -----------------------------------------------------

# 2^32 cells: Base's size wraps to 0
law wall.size:
  for x: F32
  {Pair.snd(Array<F32>, U32, Array.size(F32, Array.new(F32, 32n, x))) == 0 : U32}

def wall.size(x):
  {==}

# the model keeps indices 0 and 5 apart at depth 32 ...
law wall.model:
  for x: F32
  {same(Array.new(F32, 32n, x), bits(32n, 0), bits(32n, 5)) == False{} : Bool}

def wall.model(x):
  {==}

# ... and Base's get and set do not: a write to 0 is read at 5
law wall.base:
  for x: F32
  for v: F32
  {Pair.snd(Array<F32>, F32, Array.get(F32, Array.set(F32, Array.new(F32, 32n, x), 0, v), 5)) == v : F32}

def wall.base(x, v):
  {==}

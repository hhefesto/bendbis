import Base

# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream
# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE.
#
# Arr: bendbis's array, for ana's store (DESIGN.md, "ana-fit", the array
# type). Import it as `import PATH/Arr.bend as Arr`: the type is
# Arr.Arr<T>, the operations Arr.new(~T, d, l, v), Arr.get(~T, x, u),
# Arr.set(~T, x, u, v), Arr.get.n, Arr.set.n, Arr.size, Arr.clone,
# Arr.to_list, Arr.on.io (the
# operations are templates, ~T, as Base's Array.to_list is: a compiled
# array needs its element type closed).
#
# Meaning. An Arr<T> of n cells (n = 2^d, any depth d) means the list of
# its n cells, `list(x)`, and index i (a Nat, any size) names cell i mod n:
#
#   get.n(x, i) = (x, cell i mod n of list(x))           List.get
#   list(set.n(x, i, v)) = list(x), cell i mod n now v    List.set
#   list(new(d, l, v)) = 2^d copies of v
#
# and get(x, u), set(x, u, v) are get.n, set.n at U32.to_nat(u). A Base
# Array<T> of depth d <= 31 means the same list (Array.to_list), U32
# indices mod 2^d; an Arr of one leaf is that array, One{a}, and get and
# set on it are Array.get and Array.set themselves (one.get, one.set), so a
# program whose store fits one leaf holds the bits it holds on Base's
# Array, at Base's speed (lib/tests/arrbench.bend). Past one leaf the Arr
# goes where Base's Array cannot: Base's Array.size is a U32, so at depth 32
# it wraps to 0 and index 0 aliases index 5 (lib/ana/STORE.bend, wall.*);
# an Arr's size is a Nat.
#
# Representation (plain Bend: G is the identity, and it runs on upstream
# bend as it is). One{a}, a Base array; or Big{n, hs, t}: n cells in a
# perfect binary tree t whose Br nodes split it in halves and whose leaves
# are Base arrays of one depth (Lf), hs each Br level's half size, the
# root's first. A read or write goes down the Br levels by comparing the
# index with the half size (the low half when below it, else the high half
# at the index minus it), then Array.get or Array.set in the leaf.
#
# Proven (lib/ana/ARR.bend, --verdict): every Br level keeps the list
# meaning (get.app, set.app: an append's cell is the left list's when the
# index is below its length, else the right list's at the index minus it;
# two.get, two.set: a Br node whose low half has h cells), and one.get,
# one.set. Tested on compiled builds (lib/tests/arr.bend): the whole law
# against a log of writes, at 16 depths and leaf splits, with mutants.

type Tr<-T: Type> is Type:
  Lf{a: Array<T>}
  Br{lo: Tr<T>, hi: Tr<T>}

type Arr<-T: Type> is Type:
  One{a: Array<T>}
  Big{n: Nat, hs: List<&2, Nat>, t: Tr<T>}

# whether index i goes to the low half at the level hs starts with
def low(hs: List<&2, Nat>, +i: Nat) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{h, r}:
      Nat.is_lt(i, h)

# 2^d
def pow2(d: Nat) -> Nat:
  match d:
    case 0n:
      1n
    case 1n+p:
      Nat.double(pow2(p))

# New
# ---

def new.tr(~T: Data, k: Nat, +ld: Nat, +v: T) -> Tr<T>:
  match k:
    case 0n:
      Lf{Array.new(T, ld, v)}
    case 1n+ +p:
      Br{new.tr(~T, p, ld, v), new.tr(~T, p, ld, v)}

# the half sizes of k levels over leaves of s cells, the root's first
def new.hs(k: Nat, +s: Nat, acc: List<&2, Nat>) -> List<&2, Nat>:
  match k:
    case 0n:
      acc
    case 1n+p:
      new.hs(p, Nat.double(s), s <> acc)

def new.at(~T: Data, k: Nat, +d: Nat, +ld: Nat, +v: T) -> Arr<T>:
  match k:
    case 0n:
      One{Array.new(T, d, v)}
    case 1n+ +p:
      Big{pow2(d), new.hs(1n+p, pow2(ld), Nil{}), new.tr(~T, 1n+p, ld, v)}

# 2^d cells, each v, in leaves of 2^min(d, l) cells (compiled, a leaf's
# depth plus log2 of T's words per cell is at most 31: l = 31 for F32)
def new(~T: Data, +d: Nat, +l: Nat, +v: T) -> Arr<T>:
  +ld = Nat.min(d, l)
  new.at(~T, Nat.sub(d, ld), d, ld, v)

# Down to a leaf and back up
# --------------------------
#
# A read or a write past one leaf goes down the Br levels to the leaf of
# its index (down: at each level the low half when the index is below the
# half size, else the high half at the index minus it), keeping the way
# back (Up: each Br above, with its other half), works on the leaf, and
# rebuilds the tree on the way up (up). Both are a tail call a level, so
# a compiled read is a loop with no call, and Arr.get on one leaf stays
# Array.get inlined (lib/tests/arrbench.bend).

type Up<-T: Type> is Type:
  UTop{}
  ULo{hi: Tr<T>, up: Up<T>}
  UHi{lo: Tr<T>, up: Up<T>}

# a leaf in focus: its array, the index in it, the way up
type Fo<-T: Type> is Type:
  Fo{a: Array<T>, i: Nat, up: Up<T>}

# down to the leaf of index i (z = low(hs, i))
def down(~T: Type, t: Tr<T>, +hs: List<&2, Nat>, +i: Nat, z: Bool, u: Up<T>) -> Fo<T>:
  match t hs z:
    case Lf{a} _ _:
      Fo{a, i, u}
    case Br{lo, hi} Con{+h, +r} True{}:
      down(~T, lo, r, i, low(r, i), ULo{hi, u})
    case Br{lo, hi} Con{+h, +r} False{}:
      +j = Nat.sub(i, h)
      down(~T, hi, r, j, low(r, j), UHi{lo, u})
    case Br{lo, hi} Nil{} _:
      down(~T, lo, Nil{}, i, True{}, ULo{hi, u})

# the tree rebuilt around t
def up(~T: Type, u: Up<T>, t: Tr<T>) -> Tr<T>:
  match u:
    case UTop{}:
      t
    case ULo{hi, r}:
      up(~T, r, Br{t, hi})
    case UHi{lo, r}:
      up(~T, r, Br{lo, t})

# Read
# ----

def get.up(~T: Type, +n: Nat, +hs: List<&2, Nat>, u: Up<T>, r: Array<T> & T) -> Arr<T> & T:
  (a, v) = r
  (Big{n, hs, up(~T, u, Lf{a})}, v)

def get.fo(~T: Data, +n: Nat, +hs: List<&2, Nat>, f: Fo<T>) -> Arr<T> & T:
  match f:
    case Fo{a, +i, u}:
      get.up(~T, n, hs, u, Array.get(T, a, U32.from_nat(i)))

def get.one(~T: Type, r: Array<T> & T) -> Arr<T> & T:
  (a, v) = r
  (One{a}, v)

def get.at(~T: Data, +n: Nat, +hs: List<&2, Nat>, t: Tr<T>, +j: Nat) -> Arr<T> & T:
  get.fo(~T, n, hs, down(~T, t, hs, j, low(hs, j), UTop{}))

# cell i mod n (one leaf: Array.get wraps mod 2^d, and 2^d divides 2^32)
def get.n(~T: Data, x: Arr<T>, +i: Nat) -> Arr<T> & T:
  match x:
    case One{a}:
      get.one(~T, Array.get(T, a, U32.from_nat(i)))
    case Big{+n, +hs, t}:
      get.at(~T, n, hs, t, Nat.mod(i, n))

# cell u mod n; one leaf: Array.get itself
def get(~T: Data, x: Arr<T>, +u: U32) -> Arr<T> & T:
  match x:
    case One{a}:
      get.one(~T, Array.get(T, a, u))
    case Big{+n, +hs, t}:
      get.at(~T, n, hs, t, Nat.mod(U32.to_nat(u), n))

# Write
# -----

def set.fo(~T: Type, +n: Nat, +hs: List<&2, Nat>, f: Fo<T>, v: T) -> Arr<T>:
  match f:
    case Fo{a, +i, u}:
      Big{n, hs, up(~T, u, Lf{Array.set(T, a, U32.from_nat(i), v)})}

def set.at(~T: Type, +n: Nat, +hs: List<&2, Nat>, t: Tr<T>, +j: Nat, v: T) -> Arr<T>:
  set.fo(~T, n, hs, down(~T, t, hs, j, low(hs, j), UTop{}), v)

# cell i mod n set to v
def set.n(~T: Type, x: Arr<T>, +i: Nat, v: T) -> Arr<T>:
  match x:
    case One{a}:
      One{Array.set(T, a, U32.from_nat(i), v)}
    case Big{+n, +hs, t}:
      set.at(~T, n, hs, t, Nat.mod(i, n), v)

# cell u mod n set to v; one leaf: Array.set itself
def set(~T: Type, x: Arr<T>, +u: U32, v: T) -> Arr<T>:
  match x:
    case One{a}:
      One{Array.set(T, a, u, v)}
    case Big{+n, +hs, t}:
      set.at(~T, n, hs, t, Nat.mod(U32.to_nat(u), n), v)

# Size and leaves
# ---------------

def size.one(~T: Type, r: Array<T> & U32) -> Arr<T> & Nat:
  (a, s) = r
  (One{a}, U32.to_nat(s))

# n, the cells
def size(~T: Type, x: Arr<T>) -> Arr<T> & Nat:
  match x:
    case One{a}:
      size.one(~T, Array.size(T, a))
    case Big{+n, hs, t}:
      (Big{n, hs, t}, n)

# Copies (Array.clone's): two Arrs, each the cells of x
def clone.lf(~T: Type, r: Array<T> & Array<T>) -> Tr<T> & Tr<T>:
  (a, b) = r
  (Lf{a}, Lf{b})

def clone.br(~T: Type, l: Tr<T> & Tr<T>, h: Tr<T> & Tr<T>) -> Tr<T> & Tr<T>:
  (l1, l2) = l
  (h1, h2) = h
  (Br{l1, h1}, Br{l2, h2})

def clone.tr(~T: Data, t: Tr<T>) -> Tr<T> & Tr<T>:
  match t:
    case Lf{a}:
      clone.lf(~T, Array.clone(T, a))
    case Br{lo, hi}:
      clone.br(~T, clone.tr(~T, lo), clone.tr(~T, hi))

def clone.one(~T: Type, r: Array<T> & Array<T>) -> Arr<T> & Arr<T>:
  (a, b) = r
  (One{a}, One{b})

def clone.big(~T: Type, +n: Nat, +hs: List<&2, Nat>, r: Tr<T> & Tr<T>) -> Arr<T> & Arr<T>:
  (a, b) = r
  (Big{n, hs, a}, Big{n, hs, b})

def clone(~T: Data, x: Arr<T>) -> Arr<T> & Arr<T>:
  match x:
    case One{a}:
      clone.one(~T, Array.clone(T, a))
    case Big{+n, +hs, t}:
      clone.big(~T, n, hs, clone.tr(~T, t))

# the cells in order (Array.to_list's)
def tr.list(~T: Type, t: Tr<T>) -> List<T>:
  match t:
    case Lf{a}:
      Array.to_list(~T, a)
    case Br{lo, hi}:
      List.append(&1, T, tr.list(~T, lo), tr.list(~T, hi))

def to_list(~T: Type, x: Arr<T>) -> List<T>:
  match x:
    case One{a}:
      Array.to_list(~T, a)
    case Big{n, hs, t}:
      tr.list(~T, t)

# a leaf's cells, past one leaf: the last level's half size
def leaf.cells(hs: List<&2, Nat>, +n: Nat) -> Nat:
  match hs:
    case Nil{}:
      n
    case Con{h, r}:
      leaf.cells(r, h)

# The leaf a bulk operation runs on
# ---------------------------------
#
# on.io(x, i, f): f run on the leaf that holds cell i mod n (One: the whole
# array), every other leaf kept; its meaning is that leaf's cells replaced
# by f's answer's. An operation whose cells all lie in one leaf (ana's bulk
# ops: a product or an einsum over regions of the store) runs on that leaf
# at the offsets minus the leaf's first cell.

def on.fo(~T: Type, +n: Nat, +hs: List<&2, Nat>, fo: Fo<T>, f: Array<T> -> IO(Array<T>)) -> IO(Arr<T>):
  match fo:
    case Fo{a, i, u}:
      IO.bind(Array<T>, Arr<T>, f(a), b => IO.pure(Arr<T>, Big{n, hs, up(~T, u, Lf{b})}))

def on.big(~T: Type, +n: Nat, +hs: List<&2, Nat>, t: Tr<T>, +j: Nat, f: Array<T> -> IO(Array<T>)) -> IO(Arr<T>):
  on.fo(~T, n, hs, down(~T, t, hs, j, low(hs, j), UTop{}), f)

def on.io(~T: Type, x: Arr<T>, +i: Nat, f: Array<T> -> IO(Array<T>)) -> IO(Arr<T>):
  match x:
    case One{a}:
      IO.bind(Array<T>, Arr<T>, f(a), b => IO.pure(Arr<T>, One{b}))
    case Big{+n, +hs, t}:
      on.big(~T, n, hs, t, Nat.mod(i, n), f)

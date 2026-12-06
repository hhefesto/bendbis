import Base

# ana's matrix product (ana: bend/Bang/Gemm.bend, the trainer's `!`
# kernel), in what this Bend has: the same 4×4 tile, its 16 sums kept in
# a record through a loop of q, a leaf of consecutive tiles, a tree of
# 2^k leaves under one `!`. This Bend has no F32 and no arrays (README),
# so a cell is a U32 made from its place (`at`) where ana reads its store,
# a step is acc + x·y on U32, and a tile's 16 sums are folded into one
# number where ana writes them to C; the leaves' numbers are added.

type F4 is Data:
  F4{x0: U32, x1: U32, x2: U32, x3: U32}

type A16 is Data:
  A16{c00: U32, c01: U32, c02: U32, c03: U32, c10: U32, c11: U32, c12: U32, c13: U32,
      c20: U32, c21: U32, c22: U32, c23: U32, c30: U32, c31: U32, c32: U32, c33: U32}

# the cell at place p
def at(+p: U32) -> U32:
  U32.xor(U32.mul(p, 2654435761), U32.shrn(U32.mul(p, 40503), 7n))

# acc + x·y, the definition's step
def mac1(+acc: U32, +x: U32, +y: U32) -> U32:
  U32.add(acc, U32.mul(x, y))

# four cells from p, st apart
def ld4(+p: U32, +st: U32) -> F4:
  F4{at(p), at(U32.add(p, st)), at(U32.add(p, U32.mul(2, st))), at(U32.add(p, U32.mul(3, st)))}

# the 16 sums, one step of q further
def mac(fa: F4, fb: F4, acc: A16) -> A16:
  match fa fb acc:
    case F4{+a0, +a1, +a2, +a3} F4{+b0, +b1, +b2, +b3} A16{c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33}:
      A16{mac1(c00, a0, b0), mac1(c01, a0, b1), mac1(c02, a0, b2), mac1(c03, a0, b3),
          mac1(c10, a1, b0), mac1(c11, a1, b1), mac1(c12, a1, b2), mac1(c13, a1, b3),
          mac1(c20, a2, b0), mac1(c21, a2, b1), mac1(c22, a2, b2), mac1(c23, a2, b3),
          mac1(c30, a3, b0), mac1(c31, a3, b1), mac1(c32, a3, b2), mac1(c33, a3, b3)}

# one step of q: four of op(A)'s column at pa, four of op(B)'s row at pb
def tile.step(+pa: U32, +pb: U32, +ais: U32, +bjs: U32, acc: A16) -> A16:
  mac(ld4(pa, ais), ld4(pb, bjs), acc)

# n steps of q of a tile from op(A)'s cell pa and op(B)'s cell pb
def tile.go(n: Nat, +pa: U32, +pb: U32, +ais: U32, +aqs: U32, +bqs: U32, +bjs: U32, acc: A16) -> A16:
  match n:
    case 0n:
      acc
    case 1n+p:
      tile.go(p, U32.add(pa, aqs), U32.add(pb, bqs), ais, aqs, bqs, bjs, tile.step(pa, pb, ais, bjs, acc))

def a16.zero() -> A16:
  A16{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}

def put4(+c: U32, y0: U32, y1: U32, y2: U32, y3: U32, s: U32) -> U32:
  U32.add(U32.mul(U32.add(U32.mul(U32.add(U32.mul(U32.add(U32.mul(U32.add(s, c), 31), y0), 31), y1), 31), y2), 31), y3)

# a tile's 16 sums and their cells, into one number
def tile.put(+c: U32, +ldc: U32, acc: A16, s: U32) -> U32:
  match acc:
    case A16{c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33}:
      put4(U32.add(c, U32.mul(3, ldc)), c30, c31, c32, c33,
        put4(U32.add(c, U32.mul(2, ldc)), c20, c21, c22, c23,
          put4(U32.add(c, ldc), c10, c11, c12, c13,
            put4(c, c00, c01, c02, c03, s))))

# The product's shape: tm×tn tiles of 4×4, k steps of q; op(A) n·k wide
# cells from 0, op(B) after them, C after both
type Gm is Data:
  Gm{tm: U32, tn: U32, k: U32, bo: U32, co: U32, ldc: U32}

# tile u = (ti, tj)
def unit(+u: U32, +g: Gm, s: U32) -> U32:
  match g:
    case Gm{+tm, +tn, +k, +bo, +co, +ldc}:
      +i = U32.mul(U32.div(u, tn), 4)
      +j = U32.mul(U32.mod(u, tn), 4)
      tile.put(U32.add(co, U32.add(U32.mul(i, ldc), j)), ldc,
        tile.go(U32.to_nat(k), U32.mul(i, k), U32.add(bo, j), k, 1, ldc, 1, a16.zero()), s)

# a leaf: n tiles from u
def leaf.go(n: Nat, +u: U32, +g: Gm, s: U32) -> U32:
  match n:
    case 0n:
      s
    case 1n+p:
      leaf.go(p, U32.inc(u), g, unit(u, g, s))

# k fork levels over the tiles [lo, lo + w·2^k)
def tree(+k: Nat, +lo: U32, +w: U32, +g: Gm) -> U32:
  match k:
    case 0n:
      leaf.go(U32.to_nat(w), lo, g, 0)
    case 1n+p:
      x y = tree(p, lo, w, g) tree(p, U32.add(lo, U32.shln(w, p)), w, g)
      U32.add(x, y)

# m×m by m×m, m = 4·2^t: 4^t tiles at 2^lv leaves
def gemm(+lv: Nat, +t: Nat) -> U32:
  +tm = U32.shln(1, t)
  +m = U32.mul(4, tm)
  tree(lv, 0, U32.shrn(U32.mul(tm, tm), lv), Gm{tm, tm, m, U32.mul(m, m), U32.mul(2, U32.mul(m, m)), m})

def main() -> IO(Unit):
  IO.print(U32.show(gemm!(8n, 5n)))

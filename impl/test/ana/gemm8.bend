import Base

# ana's matrix product at its widest tile (ana: bend/Bang/Gemm.bend,
# t8.*): an 8×8 tile, its 64 sums a record of 8 rows of 8 kept through a
# loop of q, a leaf of consecutive tiles, a tree of 2^k leaves under one
# `!`. As gemm.bend: no F32 and no arrays in this Bend, so a cell is a
# U32 made from its place, a step is acc + x·y on U32, and a tile's sums
# are folded into one number.

type F8 is Data:
  F8{x0: U32, x1: U32, x2: U32, x3: U32, x4: U32, x5: U32, x6: U32, x7: U32}

# an 8×8 tile's sums, a row of 8 each
type A64 is Data:
  A64{r0: F8, r1: F8, r2: F8, r3: F8, r4: F8, r5: F8, r6: F8, r7: F8}

# the cell at place p
def at(+p: U32) -> U32:
  U32.xor(U32.mul(p, 2654435761), U32.shrn(U32.mul(p, 40503), 7n))

# acc + x·y, the definition's step
def mac1(+acc: U32, +x: U32, +y: U32) -> U32:
  U32.add(acc, U32.mul(x, y))

# eight cells from p, st apart
def ld8(+p: U32, +st: U32) -> F8:
  F8{at(p), at(U32.add(p, st)), at(U32.add(p, U32.mul(2, st))), at(U32.add(p, U32.mul(3, st))),
     at(U32.add(p, U32.mul(4, st))), at(U32.add(p, U32.mul(5, st))), at(U32.add(p, U32.mul(6, st))), at(U32.add(p, U32.mul(7, st)))}

# a row of 8 sums, one step of q further: a of op(A), b0..b7 of op(B)
def mac8(+a: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +b6: U32, +b7: U32, row: F8) -> F8:
  match row:
    case F8{c0, c1, c2, c3, c4, c5, c6, c7}:
      F8{mac1(c0, a, b0), mac1(c1, a, b1), mac1(c2, a, b2), mac1(c3, a, b3),
         mac1(c4, a, b4), mac1(c5, a, b5), mac1(c6, a, b6), mac1(c7, a, b7)}

# the 64 sums, one step of q further
def mac64(fa: F8, fb: F8, acc: A64) -> A64:
  match fa fb acc:
    case F8{+a0, +a1, +a2, +a3, +a4, +a5, +a6, +a7} F8{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7} A64{r0, r1, r2, r3, r4, r5, r6, r7}:
      A64{mac8(a0, b0, b1, b2, b3, b4, b5, b6, b7, r0), mac8(a1, b0, b1, b2, b3, b4, b5, b6, b7, r1),
          mac8(a2, b0, b1, b2, b3, b4, b5, b6, b7, r2), mac8(a3, b0, b1, b2, b3, b4, b5, b6, b7, r3),
          mac8(a4, b0, b1, b2, b3, b4, b5, b6, b7, r4), mac8(a5, b0, b1, b2, b3, b4, b5, b6, b7, r5),
          mac8(a6, b0, b1, b2, b3, b4, b5, b6, b7, r6), mac8(a7, b0, b1, b2, b3, b4, b5, b6, b7, r7)}

# one step of q: eight of op(A)'s column at pa, eight of op(B)'s row at pb
def t8.step(+pa: U32, +pb: U32, +ais: U32, +bjs: U32, acc: A64) -> A64:
  mac64(ld8(pa, ais), ld8(pb, bjs), acc)

# n steps of q of a tile from op(A)'s cell pa and op(B)'s cell pb
def t8.go(n: Nat, +pa: U32, +pb: U32, +ais: U32, +aqs: U32, +bqs: U32, +bjs: U32, acc: A64) -> A64:
  match n:
    case 0n:
      acc
    case 1n+p:
      t8.go(p, U32.add(pa, aqs), U32.add(pb, bqs), ais, aqs, bqs, bjs, t8.step(pa, pb, ais, bjs, acc))

def f8.zero() -> F8:
  F8{0, 0, 0, 0, 0, 0, 0, 0}

def a64.zero() -> A64:
  A64{f8.zero(), f8.zero(), f8.zero(), f8.zero(), f8.zero(), f8.zero(), f8.zero(), f8.zero()}

def put4(+c: U32, y0: U32, y1: U32, y2: U32, y3: U32, s: U32) -> U32:
  U32.add(U32.mul(U32.add(U32.mul(U32.add(U32.mul(U32.add(U32.mul(U32.add(s, c), 31), y0), 31), y1), 31), y2), 31), y3)

def put8(+c: U32, row: F8, s: U32) -> U32:
  match row:
    case F8{y0, y1, y2, y3, y4, y5, y6, y7}:
      put4(U32.add(c, 4), y4, y5, y6, y7, put4(c, y0, y1, y2, y3, s))

# a tile's 64 sums and their cells, into one number
def t8.put(+c: U32, +ldc: U32, acc: A64, s: U32) -> U32:
  match acc:
    case A64{r0, r1, r2, r3, r4, r5, r6, r7}:
      put8(U32.add(c, U32.mul(7, ldc)), r7, put8(U32.add(c, U32.mul(6, ldc)), r6,
        put8(U32.add(c, U32.mul(5, ldc)), r5, put8(U32.add(c, U32.mul(4, ldc)), r4,
          put8(U32.add(c, U32.mul(3, ldc)), r3, put8(U32.add(c, U32.mul(2, ldc)), r2,
            put8(U32.add(c, ldc), r1, put8(c, r0, s))))))))

# The product's shape: tm×tn tiles of 8×8, k steps of q; op(A) n·k wide
# cells from 0, op(B) after them, C after both
type Gm is Data:
  Gm{tm: U32, tn: U32, k: U32, bo: U32, co: U32, ldc: U32}

# tile u = (ti, tj)
def unit(+u: U32, +g: Gm, s: U32) -> U32:
  match g:
    case Gm{+tm, +tn, +k, +bo, +co, +ldc}:
      +i = U32.mul(U32.div(u, tn), 8)
      +j = U32.mul(U32.mod(u, tn), 8)
      t8.put(U32.add(co, U32.add(U32.mul(i, ldc), j)), ldc,
        t8.go(U32.to_nat(k), U32.mul(i, k), U32.add(bo, j), k, 1, ldc, 1, a64.zero()), s)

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

# m×m by m×m, m = 4·2^t (8·2^(t-1)): 4^(t-1) tiles at 2^lv leaves
def gemm(+lv: Nat, +t: Nat) -> U32:
  +tm = U32.shrn(U32.shln(1, t), 1n)
  +m = U32.mul(8, tm)
  tree(lv, 0, U32.shrn(U32.mul(tm, tm), lv), Gm{tm, tm, m, U32.mul(m, m), U32.mul(2, U32.mul(m, m)), m})

def main() -> IO(Unit):
  IO.print(U32.show(gemm!(8n, 5n)))

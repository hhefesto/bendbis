import Base

# ana's state scan (ana: bend/Bang/GlaScan.bend, the trainer's `!`
# kernel for GLA's state across chunks), in what this Bend has: a block
# of 16 lanes side by side that share their decay, their 16 states kept
# in a record through a loop along jj,
#
#   s[jj+1] = e(jj) · s[jj] + u[jj]
#
# a leaf of consecutive blocks, a tree of 2^k leaves under one `!`. As
# gemm.bend: no F32 and no arrays in this Bend, so a cell is a U32 made
# from its place (ana's exp(B) is the cell at the decay's place), and a
# block's last states are folded into one number.

type S16 is Data:
  S16{s0: U32, s1: U32, s2: U32, s3: U32, s4: U32, s5: U32, s6: U32, s7: U32,
      s8: U32, s9: U32, s10: U32, s11: U32, s12: U32, s13: U32, s14: U32, s15: U32}

# the cell at place p
def at(+p: U32) -> U32:
  U32.xor(U32.mul(p, 2654435761), U32.shrn(U32.mul(p, 40503), 7n))

# one lane's step: e·s + u
def lane(+e: U32, s: U32, u: U32) -> U32:
  U32.add(U32.mul(e, s), u)

# a block's step: the decay e, the 16 u cells from a
def blk.step(+e: U32, +a: U32, st: S16) -> S16:
  match st:
    case S16{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15}:
      S16{lane(e, s0, at(a)), lane(e, s1, at(U32.add(a, 1))), lane(e, s2, at(U32.add(a, 2))), lane(e, s3, at(U32.add(a, 3))),
          lane(e, s4, at(U32.add(a, 4))), lane(e, s5, at(U32.add(a, 5))), lane(e, s6, at(U32.add(a, 6))), lane(e, s7, at(U32.add(a, 7))),
          lane(e, s8, at(U32.add(a, 8))), lane(e, s9, at(U32.add(a, 9))), lane(e, s10, at(U32.add(a, 10))), lane(e, s11, at(U32.add(a, 11))),
          lane(e, s12, at(U32.add(a, 12))), lane(e, s13, at(U32.add(a, 13))), lane(e, s14, at(U32.add(a, 14))), lane(e, s15, at(U32.add(a, 15)))}

# n steps along jj of a block: its decay from bc, cc apart; its u cells from a, hh2 apart
def blk.go(n: Nat, +bc: U32, +cc: U32, +a: U32, +hh2: U32, st: S16) -> S16:
  match n:
    case 0n:
      st
    case 1n+p:
      blk.go(p, U32.add(bc, cc), cc, U32.add(a, hh2), hh2, blk.step(at(bc), a, st))

def put4(+c: U32, y0: U32, y1: U32, y2: U32, y3: U32, s: U32) -> U32:
  U32.add(U32.mul(U32.add(U32.mul(U32.add(U32.mul(U32.add(U32.mul(U32.add(s, c), 31), y0), 31), y1), 31), y2), 31), y3)

# a block's 16 last states and their place, into one number
def blk.put(+c: U32, st: S16, s: U32) -> U32:
  match st:
    case S16{s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15}:
      put4(U32.add(c, 12), s12, s13, s14, s15, put4(U32.add(c, 8), s8, s9, s10, s11,
        put4(U32.add(c, 4), s4, s5, s6, s7, put4(c, s0, s1, s2, s3, s))))

def s16.of(+a: U32) -> S16:
  S16{at(a), at(U32.add(a, 1)), at(U32.add(a, 2)), at(U32.add(a, 3)), at(U32.add(a, 4)), at(U32.add(a, 5)), at(U32.add(a, 6)), at(U32.add(a, 7)),
      at(U32.add(a, 8)), at(U32.add(a, 9)), at(U32.add(a, 10)), at(U32.add(a, 11)), at(U32.add(a, 12)), at(U32.add(a, 13)), at(U32.add(a, 14)), at(U32.add(a, 15))}

# block u: its J steps
def unit(+u: U32, +j: U32, s: U32) -> U32:
  +a = U32.mul(u, 16)
  blk.put(a, blk.go(U32.to_nat(j), U32.mul(u, 7), 3, U32.add(a, 1000003), 4099, s16.of(a)), s)

# a leaf: n blocks from u
def leaf.go(n: Nat, +u: U32, +j: U32, s: U32) -> U32:
  match n:
    case 0n:
      s
    case 1n+p:
      leaf.go(p, U32.inc(u), j, unit(u, j, s))

# k fork levels over the blocks [lo, lo + w·2^k)
def tree(+k: Nat, +lo: U32, +w: U32, +j: U32) -> U32:
  match k:
    case 0n:
      leaf.go(U32.to_nat(w), lo, j, 0)
    case 1n+p:
      x y = tree(p, lo, w, j) tree(p, U32.add(lo, U32.shln(w, p)), w, j)
      U32.add(x, y)

# 2^t blocks of 16 lanes, 256 steps each, at 2^lv leaves
def scan(+lv: Nat, +t: Nat) -> U32:
  tree(lv, 0, U32.shrn(U32.shln(1, t), lv), 256)

def main() -> IO(Unit):
  IO.print(U32.show(scan!(8n, 10n)))

import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./KEq.bend as E

# LAW (lanes.more): a lane more never takes longer.
#
# A run's time on 1 + k lanes is its span and the rest of its work shared
# among the lanes: Nat.div(work - span, 1 + k). So the law is that Base's
# division gives no more by a divisor one larger (div.mono).
#
# Base divides by counting (Nat.divmod.go): m steps are left to the next
# turn of the quotient d, and r were taken since the last. Said with the
# turn's length kept apart, bp = m + r, that is dv below (dv.eq). Two such
# counts on one number, the second with the longer turn, keep one of two
# things true at every step (Inv): their quotients are the same and the
# second has as far to go to its next turn, or the second's quotient is
# behind. So at the end the second's quotient is no more (mono).

# Order
# -----

def le.refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      le.refl(p)

def le.suc(a: Nat) -> {Nat.is_le(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      le.suc(p)

def le.pred(a: Nat, b: Nat, h: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      E.no({Nat.is_le(1n+p, 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      le.pred(p, q, h)

def le.trans(a: Nat, b: Nat, c: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n 0n 0n:
      {==}
    case 0n 0n 1n+u:
      {==}
    case 0n 1n+q 0n:
      {==}
    case 0n 1n+q 1n+u:
      {==}
    case 1n+p 0n 0n:
      E.no({Nat.is_le(1n+p, 0n) == True{} : Bool}, h1)
    case 1n+p 0n 1n+u:
      E.no({Nat.is_le(1n+p, 1n+u) == True{} : Bool}, h1)
    case 1n+p 1n+q 0n:
      E.no({Nat.is_le(1n+p, 0n) == True{} : Bool}, h2)
    case 1n+p 1n+q 1n+u:
      le.trans(p, q, u, h1, h2)

def le.add.l(s: Nat, -a: Nat, -b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.add(s, a), Nat.add(s, b)) == True{} : Bool}:
  match s:
    case 0n:
      h
    case 1n+p:
      le.add.l(p, a, b, h)

# a is at most b: they are the same, or a is under b.
type Sp<-a: Nat, -b: Nat> is Data:
  SEq{+e: {a == b : Nat}}
  SLt{+e: {Nat.is_le(1n+a, b) == True{} : Bool}}

def sp.suc(-a: Nat, -b: Nat, s: Sp<a, b>) -> Sp<1n+a, 1n+b>:
  match s:
    case SEq{e}:
      SEq{N.cong.suc(a, b, e)}
    case SLt{e}:
      SLt{e}

def le.split(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> Sp<a, b>:
  match a b:
    case 0n 0n:
      SEq{{==}}
    case 0n 1n+q:
      SLt{G.le.zero(q)}
    case 1n+p 0n:
      E.no(Sp<1n+p, 0n>, h)
    case 1n+p 1n+q:
      sp.suc(p, q, le.split(p, q, h))

# Division, with the turn's length kept apart
# -------------------------------------------

def dv(n: Nat, m: Nat, d: Nat, +bp: Nat) -> Nat:
  match n m:
    case 0n c:
      d
    case 1n+p 0n:
      dv(p, bp, 1n+d, bp)
    case 1n+p 1n+c:
      dv(p, c, d, bp)

def dv.eq(n: Nat, +m: Nat, d: Nat, +r: Nat) -> {Nat.div.go(Nat.divmod.go(n, m, d, r)) == dv(n, m, d, Nat.add(m, r)) : Nat}:
  match n m:
    case 0n c:
      {==}
    case 1n+p 0n:
      %G.add.zero(r) : {Nat.div.go(Nat.divmod.go(p, r, 1n+d, 0n)) == dv(p, r, 1n+d, _) : Nat}
      dv.eq(p, r, 1n+d, 0n)
    case 1n+p 1n+c:
      %G.add.succ(c, r) : {Nat.div.go(Nat.divmod.go(p, c, d, 1n+r)) == dv(p, c, d, _) : Nat}
      dv.eq(p, c, d, 1n+r)

# Two counts, the second with the longer turn
# -------------------------------------------

# The first count is at (m, d), its turn bp long; the second at (m2, d2).
type Inv<-m: Nat, -m2: Nat, -d: Nat, -d2: Nat, -bp: Nat> is Data:
  Same{+e: {d2 == d : Nat}, +h1: {Nat.is_le(m, m2) == True{} : Bool}}
  Behind{+hd: {Nat.is_le(1n+d2, d) == True{} : Bool}, +hm: {Nat.is_le(m, bp) == True{} : Bool}}

# Both turn.
def inv.tt(-d: Nat, -d2: Nat, +bp: Nat, -bp2: Nat, i: Inv<0n, 0n, d, d2, bp>, h2: {Nat.is_le(bp, bp2) == True{} : Bool}) -> Inv<bp, bp2, 1n+d, 1n+d2, bp>:
  match i:
    case Same{e, h1}:
      Same{N.cong.suc(d2, d, e), h2}
    case Behind{hd, hm}:
      Behind{hd, le.refl(bp)}

# The first turns, the second does not: it falls behind.
def inv.same(+d: Nat, -d2: Nat, e: {d2 == d : Nat}) -> {Nat.is_le(d2, d) == True{} : Bool}:
  %Equal.sym(Nat, d2, d, e) : {Nat.is_le(_, d) == True{} : Bool}
  le.refl(d)

def inv.tn(+d: Nat, +d2: Nat, +bp: Nat, -c: Nat, i: Inv<0n, 1n+c, d, d2, bp>) -> Inv<bp, c, 1n+d, d2, bp>:
  match i:
    case Same{e, h1}:
      Behind{inv.same(d, d2, e), le.refl(bp)}
    case Behind{hd, hm}:
      Behind{le.pred(d2, d, hd), le.refl(bp)}

# The second turns, the first does not: it was behind, and may catch up.
def inv.nt.sp(+c: Nat, -d: Nat, -d2: Nat, +bp: Nat, +bp2: Nat, s: Sp<1n+d2, d>, +hm: {Nat.is_le(1n+c, bp) == True{} : Bool}, h2: {Nat.is_le(bp, bp2) == True{} : Bool}) -> Inv<c, bp2, d, 1n+d2, bp>:
  match s:
    case SEq{e}:
      Same{e, le.trans(c, bp, bp2, le.pred(c, bp, hm), h2)}
    case SLt{e}:
      Behind{e, le.pred(c, bp, hm)}

def inv.nt(+c: Nat, +d: Nat, +d2: Nat, +bp: Nat, +bp2: Nat, i: Inv<1n+c, 0n, d, d2, bp>, h2: {Nat.is_le(bp, bp2) == True{} : Bool}) -> Inv<c, bp2, d, 1n+d2, bp>:
  match i:
    case Same{e, h1}:
      E.no(Inv<c, bp2, d, 1n+d2, bp>, h1)
    case Behind{+hd, +hm}:
      inv.nt.sp(c, d, d2, bp, bp2, le.split(1n+d2, d, hd), hm, h2)

# Neither turns.
def inv.nn(+c: Nat, -c2: Nat, -d: Nat, -d2: Nat, +bp: Nat, i: Inv<1n+c, 1n+c2, d, d2, bp>) -> Inv<c, c2, d, d2, bp>:
  match i:
    case Same{e, h1}:
      Same{e, h1}
    case Behind{hd, hm}:
      Behind{hd, le.pred(c, bp, hm)}

def inv.end(+d: Nat, +d2: Nat, -m: Nat, -m2: Nat, -bp: Nat, i: Inv<m, m2, d, d2, bp>) -> {Nat.is_le(d2, d) == True{} : Bool}:
  match i:
    case Same{e, h1}:
      inv.same(d, d2, e)
    case Behind{hd, hm}:
      le.pred(d2, d, hd)

def mono(n: Nat, +m: Nat, +m2: Nat, +d: Nat, +d2: Nat, +bp: Nat, +bp2: Nat, i: Inv<m, m2, d, d2, bp>, +h2: {Nat.is_le(bp, bp2) == True{} : Bool}) -> {Nat.is_le(dv(n, m2, d2, bp2), dv(n, m, d, bp)) == True{} : Bool}:
  match n m m2:
    case 0n c c2:
      inv.end(d, d2, c, c2, bp, i)
    case 1n+p 0n 0n:
      mono(p, bp, bp2, 1n+d, 1n+d2, bp, bp2, inv.tt(d, d2, bp, bp2, i, h2), h2)
    case 1n+p 0n 1n+c2:
      mono(p, bp, c2, 1n+d, d2, bp, bp2, inv.tn(d, d2, bp, c2, i), h2)
    case 1n+p 1n+c 0n:
      mono(p, c, bp2, d, 1n+d2, bp, bp2, inv.nt(c, d, d2, bp, bp2, i, h2), h2)
    case 1n+p 1n+c 1n+c2:
      mono(p, c, c2, d, d2, bp, bp2, inv.nn(c, c2, d, d2, bp, i), h2)

# Division by a divisor one larger gives no more.
def div.mono(+x: Nat, +k: Nat) -> {Nat.is_le(Nat.div(x, 1n+1n+k), Nat.div(x, 1n+k)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.div(x, 1n+1n+k), dv(x, 1n+k, 0n, Nat.add(1n+k, 0n)), dv.eq(x, 1n+k, 0n, 0n)) : {Nat.is_le(_, Nat.div(x, 1n+k)) == True{} : Bool}
  %Equal.sym(Nat, Nat.div(x, 1n+k), dv(x, k, 0n, Nat.add(k, 0n)), dv.eq(x, k, 0n, 0n)) : {Nat.is_le(dv(x, 1n+k, 0n, Nat.add(1n+k, 0n)), _) == True{} : Bool}
  mono(x, k, 1n+k, 0n, 0n, Nat.add(k, 0n), Nat.add(1n+k, 0n), Same{{==}, le.suc(k)}, le.suc(Nat.add(k, 0n)))

# LAW (lanes.more).
def lanes.more(+k: Nat, r: S.Run) -> {Nat.is_le(S.time(1n+k, r), S.time(k, r)) == True{} : Bool}:
  match r:
    case S.Run{o, +w, +s}:
      le.add.l(s, Nat.div(Nat.sub(w, s), 1n+1n+k), Nat.div(Nat.sub(w, s), 1n+k), div.mono(Nat.sub(w, s), k))

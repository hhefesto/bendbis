import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Shift.bend as H
import ./Sub.bend as U
import ./Closed.bend as Cl
import ./Uses.bend as Us

# A step keeps a term closed and affine (next.k), in a book whose bodies
# are. Of any such book: no typing is asked, so this holds of a book with
# its dead parts forgotten too. Closed and affine go through a
# substitution (cl.sub, af.sub), so through the walk of a case tree (wk),
# a function on its argument (fire.k) and a step (step.k).

# Closed, under a shift and a substitution
# ----------------------------------------

def lt.sh(+c: Nat, +i: Nat, +d: Nat, +e: {Nat.is_lt(i, d) == True{} : Bool}) -> {Nat.is_lt(H.sh(c, i, 1n), 1n+d) == True{} : Bool}:
  match c i d:
    case 0n a b:
      %N.add1r(a) : {Nat.is_lt(_, 1n+b) == True{} : Bool}
      e
    case 1n+k 0n b:
      {==}
    case 1n+k 1n+a 0n:
      Us.no({Nat.is_lt(1n+H.sh(k, a, 1n), 1n) == True{} : Bool}, e)
    case 1n+k 1n+a 1n+b:
      lt.sh(k, a, b, e)

# A term closed at d, shifted, is closed at d + 1.
def cl.up(+y: S.Tm, +c: Nat, +d: Nat, +e: {Cl.cl(y, d) == True{} : Bool}) -> {Cl.cl(S.shift(y, c, 1n), 1n+d) == True{} : Bool}:
  match y:
    case S.Var{+i}:
      %H.vsh(c, i, 1n) : {Cl.cl(_, 1n+d) == True{} : Bool}
      lt.sh(c, i, d, e)
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, +tb}:
      Us.and.i(Cl.cl(S.shift(ta, c, 1n), 1n+d), Cl.cl(S.shift(tb, c, 1n), 1n+d), cl.up(ta, c, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, d), e)), cl.up(tb, c, d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, d), e)))
    case S.Let{tq, +ta, +tb}:
      Us.and.i(Cl.cl(S.shift(ta, c, 1n), 1n+d), Cl.cl(S.shift(tb, 1n+c, 1n), 1n+1n+d), cl.up(ta, c, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, 1n+d), e)), cl.up(tb, 1n+c, 1n+d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, 1n+d), e)))
    case S.Typ{+ta}:
      cl.up(ta, c, d, e)
    case S.Min{+ta, +tb}:
      Us.and.i(Cl.cl(S.shift(ta, c, 1n), 1n+d), Cl.cl(S.shift(tb, c, 1n), 1n+d), cl.up(ta, c, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, d), e)), cl.up(tb, c, d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, d), e)))
    case S.All{tq, +ta, +tb}:
      Us.and.i(Cl.cl(S.shift(ta, c, 1n), 1n+d), Cl.cl(S.shift(tb, 1n+c, 1n), 1n+1n+d), cl.up(ta, c, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, 1n+d), e)), cl.up(tb, 1n+c, 1n+d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, 1n+d), e)))
    case S.Lam{tq, +ta}:
      cl.up(ta, 1n+c, 1n+d, e)
    case S.Ap{tq, +ta, +tb}:
      Us.and.i(Cl.cl(S.shift(ta, c, 1n), 1n+d), Cl.cl(S.shift(tb, c, 1n), 1n+d), cl.up(ta, c, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, d), e)), cl.up(tb, c, d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, d), e)))
    case S.Sig{tq, +ta, +tb}:
      Us.and.i(Cl.cl(S.shift(ta, c, 1n), 1n+d), Cl.cl(S.shift(tb, 1n+c, 1n), 1n+1n+d), cl.up(ta, c, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, 1n+d), e)), cl.up(tb, 1n+c, 1n+d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, 1n+d), e)))
    case S.Tup{tq, +ta, +tb}:
      Us.and.i(Cl.cl(S.shift(ta, c, 1n), 1n+d), Cl.cl(S.shift(tb, c, 1n), 1n+d), cl.up(ta, c, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, d), e)), cl.up(tb, c, d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, d), e)))
    case S.Prj{+ta}:
      cl.up(ta, c, d, e)
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, +ta, +tb}:
      Us.and.i(Cl.cl(S.shift(ta, c, 1n), 1n+d), Cl.cl(S.shift(tb, c, 1n), 1n+d), cl.up(ta, c, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, d), e)), cl.up(tb, c, d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, d), e)))
    case S.Efq{}:
      {==}
    case S.Eql{+ta, +tb, +tc}:
      Us.and.i(Cl.cl(S.shift(ta, c, 1n), 1n+d), Bool.and(Cl.cl(S.shift(tb, c, 1n), 1n+d), Cl.cl(S.shift(tc, c, 1n), 1n+d)), cl.up(ta, c, d, G.and.l(Cl.cl(ta, d), Bool.and(Cl.cl(tb, d), Cl.cl(tc, d)), e)), Us.and.i(Cl.cl(S.shift(tb, c, 1n), 1n+d), Cl.cl(S.shift(tc, c, 1n), 1n+d), cl.up(tb, c, d, G.and.l(Cl.cl(tb, d), Cl.cl(tc, d), G.and.r(Cl.cl(ta, d), Bool.and(Cl.cl(tb, d), Cl.cl(tc, d)), e))), cl.up(tc, c, d, G.and.r(Cl.cl(tb, d), Cl.cl(tc, d), G.and.r(Cl.cl(ta, d), Bool.and(Cl.cl(tb, d), Cl.cl(tc, d)), e)))))
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, +tb, +tc}:
      Us.and.i(Cl.cl(S.shift(ta, c, 1n), 1n+d), Bool.and(Cl.cl(S.shift(tb, 1n+1n+c, 1n), 1n+1n+1n+d), Cl.cl(S.shift(tc, c, 1n), 1n+d)), cl.up(ta, c, d, G.and.l(Cl.cl(ta, d), Bool.and(Cl.cl(tb, 1n+1n+d), Cl.cl(tc, d)), e)), Us.and.i(Cl.cl(S.shift(tb, 1n+1n+c, 1n), 1n+1n+1n+d), Cl.cl(S.shift(tc, c, 1n), 1n+d), cl.up(tb, 1n+1n+c, 1n+1n+d, G.and.l(Cl.cl(tb, 1n+1n+d), Cl.cl(tc, d), G.and.r(Cl.cl(ta, d), Bool.and(Cl.cl(tb, 1n+1n+d), Cl.cl(tc, d)), e))), cl.up(tc, c, d, G.and.r(Cl.cl(tb, 1n+1n+d), Cl.cl(tc, d), G.and.r(Cl.cl(ta, d), Bool.and(Cl.cl(tb, 1n+1n+d), Cl.cl(tc, d)), e)))))

# ts are m terms, each closed at d.
def cov(ts: List<&2, S.Tm>, m: Nat, +d: Nat) -> Bool:
  match ts m:
    case Nil{} 0n:
      True{}
    case Nil{} 1n+k:
      False{}
    case Con{x, r} 0n:
      False{}
    case Con{x, r} 1n+k:
      Bool.and(Cl.cl(x, d), cov(r, k, d))

def cov.lift(+ts: List<&2, S.Tm>, +m: Nat, +d: Nat, +e: {cov(ts, m, d) == True{} : Bool}) -> {cov(S.sb.lift(ts), m, 1n+d) == True{} : Bool}:
  match ts m:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+k:
      e
    case Con{+x, +r} 0n:
      e
    case Con{+x, +r} 1n+k:
      Us.and.i(Cl.cl(S.shift(x, 0n, 1n), 1n+d), cov(S.sb.lift(r), k, 1n+d), cl.up(x, 0n, d, G.and.l(Cl.cl(x, d), cov(r, k, d), e)), cov.lift(r, k, d, G.and.r(Cl.cl(x, d), cov(r, k, d), e)))

# under a binder: the binder's own variable, and ts shifted
def cov.up(+ts: List<&2, S.Tm>, +m: Nat, +d: Nat, +e: {cov(ts, m, d) == True{} : Bool}) -> {cov(S.Var{0n} <> S.sb.lift(ts), 1n+m, 1n+d) == True{} : Bool}:
  cov.lift(ts, m, d, e)

def at.cl(+ts: List<&2, S.Tm>, +i: Nat, +m: Nat, +d: Nat, -n: Nat, +hi: {Nat.is_lt(i, m) == True{} : Bool}, +hs: {cov(ts, m, d) == True{} : Bool}) -> {Cl.cl(S.sb.at(ts, i, n), d) == True{} : Bool}:
  match ts i m:
    case Nil{} a 0n:
      Us.clash({Cl.cl(S.Var{Nat.add(a, n)}, d) == True{} : Bool}, Nat.is_lt(a, 0n), hi, N.lt0(a))
    case Nil{} a 1n+k:
      Us.no({Cl.cl(S.Var{Nat.add(a, n)}, d) == True{} : Bool}, hs)
    case Con{+x, +r} 0n 0n:
      Us.no({Cl.cl(x, d) == True{} : Bool}, hs)
    case Con{+x, +r} 0n 1n+k:
      G.and.l(Cl.cl(x, d), cov(r, k, d), hs)
    case Con{+x, +r} 1n+a 0n:
      Us.no({Cl.cl(S.sb.at(r, a, n), d) == True{} : Bool}, hs)
    case Con{+x, +r} 1n+a 1n+k:
      at.cl(r, a, k, d, n, hi, G.and.r(Cl.cl(x, d), cov(r, k, d), hs))

# A term closed at m, its m variables given terms closed at d, is closed
# at d.
def cl.sub(+u: S.Tm, +ts: List<&2, S.Tm>, +m: Nat, +d: Nat, +n: Nat, +e: {Cl.cl(u, m) == True{} : Bool}, +hs: {cov(ts, m, d) == True{} : Bool}) -> {Cl.cl(S.sub(u, S.Sb{ts, n}), d) == True{} : Bool}:
  match u:
    case S.Var{+i}:
      at.cl(ts, i, m, d, n, e, hs)
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, +tb}:
      Us.and.i(Cl.cl(S.sub(ta, S.Sb{ts, n}), d), Cl.cl(S.sub(tb, S.Sb{ts, n}), d), cl.sub(ta, ts, m, d, n, G.and.l(Cl.cl(ta, m), Cl.cl(tb, m), e), hs), cl.sub(tb, ts, m, d, n, G.and.r(Cl.cl(ta, m), Cl.cl(tb, m), e), hs))
    case S.Let{tq, +ta, +tb}:
      Us.and.i(Cl.cl(S.sub(ta, S.Sb{ts, n}), d), Cl.cl(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n}), 1n+d), cl.sub(ta, ts, m, d, n, G.and.l(Cl.cl(ta, m), Cl.cl(tb, 1n+m), e), hs), cl.sub(tb, S.Var{0n} <> S.sb.lift(ts), 1n+m, 1n+d, 1n+n, G.and.r(Cl.cl(ta, m), Cl.cl(tb, 1n+m), e), cov.up(ts, m, d, hs)))
    case S.Typ{+ta}:
      cl.sub(ta, ts, m, d, n, e, hs)
    case S.Min{+ta, +tb}:
      Us.and.i(Cl.cl(S.sub(ta, S.Sb{ts, n}), d), Cl.cl(S.sub(tb, S.Sb{ts, n}), d), cl.sub(ta, ts, m, d, n, G.and.l(Cl.cl(ta, m), Cl.cl(tb, m), e), hs), cl.sub(tb, ts, m, d, n, G.and.r(Cl.cl(ta, m), Cl.cl(tb, m), e), hs))
    case S.All{tq, +ta, +tb}:
      Us.and.i(Cl.cl(S.sub(ta, S.Sb{ts, n}), d), Cl.cl(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n}), 1n+d), cl.sub(ta, ts, m, d, n, G.and.l(Cl.cl(ta, m), Cl.cl(tb, 1n+m), e), hs), cl.sub(tb, S.Var{0n} <> S.sb.lift(ts), 1n+m, 1n+d, 1n+n, G.and.r(Cl.cl(ta, m), Cl.cl(tb, 1n+m), e), cov.up(ts, m, d, hs)))
    case S.Lam{tq, +ta}:
      cl.sub(ta, S.Var{0n} <> S.sb.lift(ts), 1n+m, 1n+d, 1n+n, e, cov.up(ts, m, d, hs))
    case S.Ap{tq, +ta, +tb}:
      Us.and.i(Cl.cl(S.sub(ta, S.Sb{ts, n}), d), Cl.cl(S.sub(tb, S.Sb{ts, n}), d), cl.sub(ta, ts, m, d, n, G.and.l(Cl.cl(ta, m), Cl.cl(tb, m), e), hs), cl.sub(tb, ts, m, d, n, G.and.r(Cl.cl(ta, m), Cl.cl(tb, m), e), hs))
    case S.Sig{tq, +ta, +tb}:
      Us.and.i(Cl.cl(S.sub(ta, S.Sb{ts, n}), d), Cl.cl(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n}), 1n+d), cl.sub(ta, ts, m, d, n, G.and.l(Cl.cl(ta, m), Cl.cl(tb, 1n+m), e), hs), cl.sub(tb, S.Var{0n} <> S.sb.lift(ts), 1n+m, 1n+d, 1n+n, G.and.r(Cl.cl(ta, m), Cl.cl(tb, 1n+m), e), cov.up(ts, m, d, hs)))
    case S.Tup{tq, +ta, +tb}:
      Us.and.i(Cl.cl(S.sub(ta, S.Sb{ts, n}), d), Cl.cl(S.sub(tb, S.Sb{ts, n}), d), cl.sub(ta, ts, m, d, n, G.and.l(Cl.cl(ta, m), Cl.cl(tb, m), e), hs), cl.sub(tb, ts, m, d, n, G.and.r(Cl.cl(ta, m), Cl.cl(tb, m), e), hs))
    case S.Prj{+ta}:
      cl.sub(ta, ts, m, d, n, e, hs)
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, +ta, +tb}:
      Us.and.i(Cl.cl(S.sub(ta, S.Sb{ts, n}), d), Cl.cl(S.sub(tb, S.Sb{ts, n}), d), cl.sub(ta, ts, m, d, n, G.and.l(Cl.cl(ta, m), Cl.cl(tb, m), e), hs), cl.sub(tb, ts, m, d, n, G.and.r(Cl.cl(ta, m), Cl.cl(tb, m), e), hs))
    case S.Efq{}:
      {==}
    case S.Eql{+ta, +tb, +tc}:
      Us.and.i(Cl.cl(S.sub(ta, S.Sb{ts, n}), d), Bool.and(Cl.cl(S.sub(tb, S.Sb{ts, n}), d), Cl.cl(S.sub(tc, S.Sb{ts, n}), d)), cl.sub(ta, ts, m, d, n, G.and.l(Cl.cl(ta, m), Bool.and(Cl.cl(tb, m), Cl.cl(tc, m)), e), hs), Us.and.i(Cl.cl(S.sub(tb, S.Sb{ts, n}), d), Cl.cl(S.sub(tc, S.Sb{ts, n}), d), cl.sub(tb, ts, m, d, n, G.and.l(Cl.cl(tb, m), Cl.cl(tc, m), G.and.r(Cl.cl(ta, m), Bool.and(Cl.cl(tb, m), Cl.cl(tc, m)), e)), hs), cl.sub(tc, ts, m, d, n, G.and.r(Cl.cl(tb, m), Cl.cl(tc, m), G.and.r(Cl.cl(ta, m), Bool.and(Cl.cl(tb, m), Cl.cl(tc, m)), e)), hs)))
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, +tb, +tc}:
      Us.and.i(Cl.cl(S.sub(ta, S.Sb{ts, n}), d), Bool.and(Cl.cl(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(S.Var{0n} <> S.sb.lift(ts)), 1n+1n+n}), 1n+1n+d), Cl.cl(S.sub(tc, S.Sb{ts, n}), d)), cl.sub(ta, ts, m, d, n, G.and.l(Cl.cl(ta, m), Bool.and(Cl.cl(tb, 1n+1n+m), Cl.cl(tc, m)), e), hs), Us.and.i(Cl.cl(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(S.Var{0n} <> S.sb.lift(ts)), 1n+1n+n}), 1n+1n+d), Cl.cl(S.sub(tc, S.Sb{ts, n}), d), cl.sub(tb, S.Var{0n} <> S.sb.lift(S.Var{0n} <> S.sb.lift(ts)), 1n+1n+m, 1n+1n+d, 1n+1n+n, G.and.l(Cl.cl(tb, 1n+1n+m), Cl.cl(tc, m), G.and.r(Cl.cl(ta, m), Bool.and(Cl.cl(tb, 1n+1n+m), Cl.cl(tc, m)), e)), cov.up(S.Var{0n} <> S.sb.lift(ts), 1n+m, 1n+d, cov.up(ts, m, d, hs))), cl.sub(tc, ts, m, d, n, G.and.r(Cl.cl(tb, 1n+1n+m), Cl.cl(tc, m), G.and.r(Cl.cl(ta, m), Bool.and(Cl.cl(tb, 1n+1n+m), Cl.cl(tc, m)), e)), hs)))

# Affine, under a shift and a substitution
# ----------------------------------------

def c.and(-a: Bool, -b: Bool, -c: Bool, -d: Bool, e: {a == b : Bool}, f: {c == d : Bool}) -> {Bool.and(a, c) == Bool.and(b, d) : Bool}:
  %e : {Bool.and(a, c) == Bool.and(_, d) : Bool}
  %f : {Bool.and(a, c) == Bool.and(a, _) : Bool}
  {==}

def c.or(-l: Bool, -a: Bool, -b: Bool, e: {a == b : Bool}) -> {Bool.or(l, a) == Bool.or(l, b) : Bool}:
  %e : {Bool.or(l, a) == Bool.or(l, _) : Bool}
  {==}

def c.allows(-q: S.Q, -a: Nat, -b: Nat, e: {a == b : Nat}) -> {S.q.allows(q, a) == S.q.allows(q, b) : Bool}:
  %e : {S.q.allows(q, a) == S.q.allows(q, _) : Bool}
  {==}

def c.con(-a: Bool, -b: Bool, -x: List<&2, Bool>, -y: List<&2, Bool>, e: {a == b : Bool}, f: {x == y : List<&2, Bool>}) -> {a <> x == b <> y : List<&2, Bool>}:
  %e : {a <> x == _ <> y : List<&2, Bool>}
  %f : {a <> x == a <> _ : List<&2, Bool>}
  {==}

# A shift leaves a term as affine as it was.
def af.up(+y: S.Tm, +c: Nat) -> {S.affine(y) == S.affine(S.shift(y, c, 1n)) : Bool}:
  match y:
    case S.Var{+i}:
      %H.vsh(c, i, 1n) : {True{} == S.affine(_) : Bool}
      {==}
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, tb}:
      af.up(ta, c)
    case S.Let{+tq, +ta, +tb}:
      c.and(S.q.allows(tq, S.uses(tb, 0n)), S.q.allows(tq, S.uses(S.shift(tb, 1n+c, 1n), 0n)), Bool.and(Bool.or(Bool.not(S.q.live(tq)), S.affine(ta)), S.affine(tb)), Bool.and(Bool.or(Bool.not(S.q.live(tq)), S.affine(S.shift(ta, c, 1n))), S.affine(S.shift(tb, 1n+c, 1n))),
        c.allows(tq, S.uses(tb, 0n), S.uses(S.shift(tb, 1n+c, 1n), 0n), Us.same(tb, 1n+c, 0n)),
        c.and(Bool.or(Bool.not(S.q.live(tq)), S.affine(ta)), Bool.or(Bool.not(S.q.live(tq)), S.affine(S.shift(ta, c, 1n))), S.affine(tb), S.affine(S.shift(tb, 1n+c, 1n)), c.or(Bool.not(S.q.live(tq)), S.affine(ta), S.affine(S.shift(ta, c, 1n)), af.up(ta, c)), af.up(tb, 1n+c)))
    case S.Typ{ta}:
      {==}
    case S.Min{+ta, +tb}:
      c.and(S.affine(ta), S.affine(S.shift(ta, c, 1n)), S.affine(tb), S.affine(S.shift(tb, c, 1n)), af.up(ta, c), af.up(tb, c))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{+tq, +ta}:
      c.and(S.q.allows(tq, S.uses(ta, 0n)), S.q.allows(tq, S.uses(S.shift(ta, 1n+c, 1n), 0n)), S.affine(ta), S.affine(S.shift(ta, 1n+c, 1n)),
        c.allows(tq, S.uses(ta, 0n), S.uses(S.shift(ta, 1n+c, 1n), 0n), Us.same(ta, 1n+c, 0n)),
        af.up(ta, 1n+c))
    case S.Ap{+tq, +ta, +tb}:
      c.and(S.affine(ta), S.affine(S.shift(ta, c, 1n)), Bool.or(Bool.not(S.q.live(tq)), S.affine(tb)), Bool.or(Bool.not(S.q.live(tq)), S.affine(S.shift(tb, c, 1n))), af.up(ta, c), c.or(Bool.not(S.q.live(tq)), S.affine(tb), S.affine(S.shift(tb, c, 1n)), af.up(tb, c)))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{+tq, +ta, +tb}:
      c.and(Bool.or(Bool.not(S.q.live(tq)), S.affine(ta)), Bool.or(Bool.not(S.q.live(tq)), S.affine(S.shift(ta, c, 1n))), S.affine(tb), S.affine(S.shift(tb, c, 1n)), c.or(Bool.not(S.q.live(tq)), S.affine(ta), S.affine(S.shift(ta, c, 1n)), af.up(ta, c)), af.up(tb, c))
    case S.Prj{+ta}:
      af.up(ta, c)
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, +ta, +tb}:
      c.and(S.affine(ta), S.affine(S.shift(ta, c, 1n)), S.affine(tb), S.affine(S.shift(tb, c, 1n)), af.up(ta, c), af.up(tb, c))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, tb, +tc}:
      c.and(S.affine(ta), S.affine(S.shift(ta, c, 1n)), S.affine(tc), S.affine(S.shift(tc, c, 1n)), af.up(ta, c), af.up(tc, c))

# which of ts are affine
def afs(ts: List<&2, S.Tm>) -> List<&2, Bool>:
  match ts:
    case Nil{}:
      []
    case Con{x, r}:
      S.affine(x) <> afs(r)

def afs.lift(+ts: List<&2, S.Tm>) -> {afs(ts) == afs(S.sb.lift(ts)) : List<&2, Bool>}:
  match ts:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      c.con(S.affine(x), S.affine(S.shift(x, 0n, 1n)), afs(r), afs(S.sb.lift(r)), af.up(x, 0n), afs.lift(r))

def at.af(+ts: List<&2, S.Tm>, +i: Nat, -n: Nat, +e: {Us.wat(afs(ts), i) == True{} : Bool}) -> {S.affine(S.sb.at(ts, i, n)) == True{} : Bool}:
  match ts i:
    case Nil{} a:
      {==}
    case Con{+x, +r} 0n:
      e
    case Con{+x, +r} 1n+a:
      at.af(r, a, n, e)

# quiet under a binder: the binder's own variable is affine, and ts
# shifted are as affine as ts
def hq.up(+f: S.Tm, +ts: List<&2, S.Tm>, +e: {Us.quiet(afs(ts), True{}, f, 1n) == True{} : Bool}) -> {Us.quiet(afs(S.Var{0n} <> S.sb.lift(ts)), True{}, f, 0n) == True{} : Bool}:
  %afs.lift(ts) : {Us.quiet(_, True{}, f, 1n) == True{} : Bool}
  e

# An affine term stays affine, its variables given terms that are affine
# wherever the variable runs (quiet).
def af.sub(+u: S.Tm, +ts: List<&2, S.Tm>, +n: Nat, +ha: {S.affine(u) == True{} : Bool}, +hq: {Us.quiet(afs(ts), True{}, u, 0n) == True{} : Bool}) -> {S.affine(S.sub(u, S.Sb{ts, n})) == True{} : Bool}:
  match u:
    case S.Var{+i}:
      at.af(ts, i, n, Us.q.var(i, afs(ts), hq))
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, +tb}:
      af.sub(ta, ts, n, ha, Us.q.ann(afs(ts), ta, tb, 0n, hq))
    case S.Let{S.Q0{}, +ta, +tb}:
      %Us.us(tb, 1n, S.Sb{ts, n}, 0n, {==}) : {Bool.and(S.q.allows(S.Q0{}, _), S.affine(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n}))) == True{} : Bool}
      Us.and.i(S.q.allows(S.Q0{}, S.uses(tb, 0n)), S.affine(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n})), G.and.l(S.q.allows(S.Q0{}, S.uses(tb, 0n)), S.affine(tb), ha),
        af.sub(tb, S.Var{0n} <> S.sb.lift(ts), 1n+n, G.and.r(S.q.allows(S.Q0{}, S.uses(tb, 0n)), S.affine(tb), ha), hq.up(tb, ts, Us.q.let.r(afs(ts), S.Q0{}, ta, tb, 0n, hq))))
    case S.Let{S.Q1{}, +ta, +tb}:
      %Us.us(tb, 1n, S.Sb{ts, n}, 0n, {==}) : {Bool.and(S.q.allows(S.Q1{}, _), Bool.and(S.affine(S.sub(ta, S.Sb{ts, n})), S.affine(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n})))) == True{} : Bool}
      Us.and.i(S.q.allows(S.Q1{}, S.uses(tb, 0n)), Bool.and(S.affine(S.sub(ta, S.Sb{ts, n})), S.affine(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n}))), G.and.l(S.q.allows(S.Q1{}, S.uses(tb, 0n)), Bool.and(S.affine(ta), S.affine(tb)), ha),
        Us.and.i(S.affine(S.sub(ta, S.Sb{ts, n})), S.affine(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n})),
          af.sub(ta, ts, n, G.and.l(S.affine(ta), S.affine(tb), G.and.r(S.q.allows(S.Q1{}, S.uses(tb, 0n)), Bool.and(S.affine(ta), S.affine(tb)), ha)), Us.q.let.l(afs(ts), S.Q1{}, ta, tb, 0n, hq)),
          af.sub(tb, S.Var{0n} <> S.sb.lift(ts), 1n+n, G.and.r(S.affine(ta), S.affine(tb), G.and.r(S.q.allows(S.Q1{}, S.uses(tb, 0n)), Bool.and(S.affine(ta), S.affine(tb)), ha)), hq.up(tb, ts, Us.q.let.r(afs(ts), S.Q1{}, ta, tb, 0n, hq)))))
    case S.Let{S.Q2{}, +ta, +tb}:
      %Us.us(tb, 1n, S.Sb{ts, n}, 0n, {==}) : {Bool.and(S.q.allows(S.Q2{}, _), Bool.and(S.affine(S.sub(ta, S.Sb{ts, n})), S.affine(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n})))) == True{} : Bool}
      Us.and.i(S.q.allows(S.Q2{}, S.uses(tb, 0n)), Bool.and(S.affine(S.sub(ta, S.Sb{ts, n})), S.affine(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n}))), G.and.l(S.q.allows(S.Q2{}, S.uses(tb, 0n)), Bool.and(S.affine(ta), S.affine(tb)), ha),
        Us.and.i(S.affine(S.sub(ta, S.Sb{ts, n})), S.affine(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n})),
          af.sub(ta, ts, n, G.and.l(S.affine(ta), S.affine(tb), G.and.r(S.q.allows(S.Q2{}, S.uses(tb, 0n)), Bool.and(S.affine(ta), S.affine(tb)), ha)), Us.q.let.l(afs(ts), S.Q2{}, ta, tb, 0n, hq)),
          af.sub(tb, S.Var{0n} <> S.sb.lift(ts), 1n+n, G.and.r(S.affine(ta), S.affine(tb), G.and.r(S.q.allows(S.Q2{}, S.uses(tb, 0n)), Bool.and(S.affine(ta), S.affine(tb)), ha)), hq.up(tb, ts, Us.q.let.r(afs(ts), S.Q2{}, ta, tb, 0n, hq)))))
    case S.Typ{ta}:
      {==}
    case S.Min{+ta, +tb}:
      Us.and.i(S.affine(S.sub(ta, S.Sb{ts, n})), S.affine(S.sub(tb, S.Sb{ts, n})),
        af.sub(ta, ts, n, G.and.l(S.affine(ta), S.affine(tb), ha), Us.q.min.l(afs(ts), ta, tb, 0n, hq)),
        af.sub(tb, ts, n, G.and.r(S.affine(ta), S.affine(tb), ha), Us.q.min.r(afs(ts), ta, tb, 0n, hq)))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{+tq, +ta}:
      %Us.us(ta, 1n, S.Sb{ts, n}, 0n, {==}) : {Bool.and(S.q.allows(tq, _), S.affine(S.sub(ta, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n}))) == True{} : Bool}
      Us.and.i(S.q.allows(tq, S.uses(ta, 0n)), S.affine(S.sub(ta, S.Sb{S.Var{0n} <> S.sb.lift(ts), 1n+n})), G.and.l(S.q.allows(tq, S.uses(ta, 0n)), S.affine(ta), ha),
        af.sub(ta, S.Var{0n} <> S.sb.lift(ts), 1n+n, G.and.r(S.q.allows(tq, S.uses(ta, 0n)), S.affine(ta), ha), hq.up(ta, ts, Us.q.lam(afs(ts), tq, ta, 0n, hq))))
    case S.Ap{S.Q0{}, +ta, +tb}:
      Us.and.i(S.affine(S.sub(ta, S.Sb{ts, n})), True{}, af.sub(ta, ts, n, G.and.l(S.affine(ta), True{}, ha), Us.q.ap.l(afs(ts), S.Q0{}, ta, tb, 0n, hq)), {==})
    case S.Ap{S.Q1{}, +ta, +tb}:
      Us.and.i(S.affine(S.sub(ta, S.Sb{ts, n})), S.affine(S.sub(tb, S.Sb{ts, n})),
        af.sub(ta, ts, n, G.and.l(S.affine(ta), S.affine(tb), ha), Us.q.ap.l(afs(ts), S.Q1{}, ta, tb, 0n, hq)),
        af.sub(tb, ts, n, G.and.r(S.affine(ta), S.affine(tb), ha), Us.q.ap.r(afs(ts), S.Q1{}, ta, tb, 0n, hq)))
    case S.Ap{S.Q2{}, +ta, +tb}:
      Us.and.i(S.affine(S.sub(ta, S.Sb{ts, n})), S.affine(S.sub(tb, S.Sb{ts, n})),
        af.sub(ta, ts, n, G.and.l(S.affine(ta), S.affine(tb), ha), Us.q.ap.l(afs(ts), S.Q2{}, ta, tb, 0n, hq)),
        af.sub(tb, ts, n, G.and.r(S.affine(ta), S.affine(tb), ha), Us.q.ap.r(afs(ts), S.Q2{}, ta, tb, 0n, hq)))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{S.Q0{}, +ta, +tb}:
      af.sub(tb, ts, n, ha, Us.q.tup.r(afs(ts), S.Q0{}, ta, tb, 0n, hq))
    case S.Tup{S.Q1{}, +ta, +tb}:
      Us.and.i(S.affine(S.sub(ta, S.Sb{ts, n})), S.affine(S.sub(tb, S.Sb{ts, n})),
        af.sub(ta, ts, n, G.and.l(S.affine(ta), S.affine(tb), ha), Us.q.tup.l(afs(ts), S.Q1{}, ta, tb, 0n, hq)),
        af.sub(tb, ts, n, G.and.r(S.affine(ta), S.affine(tb), ha), Us.q.tup.r(afs(ts), S.Q1{}, ta, tb, 0n, hq)))
    case S.Tup{S.Q2{}, +ta, +tb}:
      Us.and.i(S.affine(S.sub(ta, S.Sb{ts, n})), S.affine(S.sub(tb, S.Sb{ts, n})),
        af.sub(ta, ts, n, G.and.l(S.affine(ta), S.affine(tb), ha), Us.q.tup.l(afs(ts), S.Q2{}, ta, tb, 0n, hq)),
        af.sub(tb, ts, n, G.and.r(S.affine(ta), S.affine(tb), ha), Us.q.tup.r(afs(ts), S.Q2{}, ta, tb, 0n, hq)))
    case S.Prj{+ta}:
      af.sub(ta, ts, n, ha, Us.q.prj(afs(ts), ta, 0n, hq))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{+tk, +ta, +tb}:
      Us.and.i(S.affine(S.sub(ta, S.Sb{ts, n})), S.affine(S.sub(tb, S.Sb{ts, n})),
        af.sub(ta, ts, n, G.and.l(S.affine(ta), S.affine(tb), ha), Us.q.mat.l(afs(ts), tk, ta, tb, 0n, hq)),
        af.sub(tb, ts, n, G.and.r(S.affine(ta), S.affine(tb), ha), Us.q.mat.r(afs(ts), tk, ta, tb, 0n, hq)))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, +tb, +tc}:
      Us.and.i(S.affine(S.sub(ta, S.Sb{ts, n})), S.affine(S.sub(tc, S.Sb{ts, n})),
        af.sub(ta, ts, n, G.and.l(S.affine(ta), S.affine(tc), ha), Us.q.rwt.l(afs(ts), ta, tb, tc, 0n, hq)),
        af.sub(tc, ts, n, G.and.r(S.affine(ta), S.affine(tc), ha), Us.q.rwt.r(afs(ts), ta, tb, tc, 0n, hq)))

# Good: closed and affine
# -----------------------

def good(+t: S.Tm) -> Bool:
  Bool.and(Cl.cl(t, 0n), S.affine(t))

def g.i(+t: S.Tm, c: {Cl.cl(t, 0n) == True{} : Bool}, a: {S.affine(t) == True{} : Bool}) -> {good(t) == True{} : Bool}:
  Us.and.i(Cl.cl(t, 0n), S.affine(t), c, a)

def g.c(+t: S.Tm, g: {good(t) == True{} : Bool}) -> {Cl.cl(t, 0n) == True{} : Bool}:
  G.and.l(Cl.cl(t, 0n), S.affine(t), g)

def g.a(+t: S.Tm, g: {good(t) == True{} : Bool}) -> {S.affine(t) == True{} : Bool}:
  G.and.r(Cl.cl(t, 0n), S.affine(t), g)

# what a result owes: a leaf of a walk, a step
def okw(w: S.W) -> Bool:
  match w:
    case S.Need{}:
      True{}
    case S.Leaf{t}:
      good(t)
    case S.Stuck{}:
      True{}

def okm(o: Maybe<&2, S.Tm>) -> Bool:
  match o:
    case None{}:
      True{}
    case Some{t}:
      good(t)

def okw.if(c: Bool, -w: S.W, k: {c == True{} : Bool} -> {okw(w) == True{} : Bool}) -> {okw(S.w.if(c, w)) == True{} : Bool}:
  match c:
    case True{}:
      k({==})
    case False{}:
      {==}

def okw.pick(c: Bool, -a: S.W, -b: S.W, ea: {okw(a) == True{} : Bool}, eb: {okw(b) == True{} : Bool}) -> {okw(S.w.pick(c, a, b)) == True{} : Bool}:
  match c:
    case True{}:
      ea
    case False{}:
      eb

def okm.if(c: Bool, -u: S.Tm, k: {c == True{} : Bool} -> {good(u) == True{} : Bool}) -> {okm(S.step.if(c, u)) == True{} : Bool}:
  match c:
    case True{}:
      k({==})
    case False{}:
      {==}

def leaf.okm(w: S.W, e: {okw(w) == True{} : Bool}) -> {okm(S.step.leaf(w)) == True{} : Bool}:
  match w:
    case S.Need{}:
      {==}
    case S.Leaf{t}:
      e
    case S.Stuck{}:
      {==}

def pick.good(c: Bool, -a: S.Tm, -b: S.Tm, ea: {good(a) == True{} : Bool}, eb: {good(b) == True{} : Bool}) -> {good(Bool.pick(S.Tm, c, a, b)) == True{} : Bool}:
  match c:
    case True{}:
      ea
    case False{}:
      eb

# l holds, and: not l, or z. So z.
def or.strip(l: Bool, -z: Bool, el: {l == True{} : Bool}, e: {Bool.or(Bool.not(l), z) == True{} : Bool}) -> {z == True{} : Bool}:
  match l:
    case True{}:
      e
    case False{}:
      Us.no({z == True{} : Bool}, el)

# A function on an argument.
def ap.i(+q: S.Q, +f: S.Tm, +x: S.Tm, +gf: {good(f) == True{} : Bool}, cx: {Cl.cl(x, 0n) == True{} : Bool}, ax: {Bool.or(Bool.not(S.q.live(q)), S.affine(x)) == True{} : Bool}) -> {good(S.Ap{q, f, x}) == True{} : Bool}:
  Us.and.i(Bool.and(Cl.cl(f, 0n), Cl.cl(x, 0n)), Bool.and(S.affine(f), Bool.or(Bool.not(S.q.live(q)), S.affine(x))),
    Us.and.i(Cl.cl(f, 0n), Cl.cl(x, 0n), g.c(f, gf), cx),
    Us.and.i(S.affine(f), Bool.or(Bool.not(S.q.live(q)), S.affine(x)), g.a(f, gf), ax))

def ap.i2(+q: S.Q, +f: S.Tm, +x: S.Tm, +gf: {good(f) == True{} : Bool}, +gx: {good(x) == True{} : Bool}) -> {good(S.Ap{q, f, x}) == True{} : Bool}:
  ap.i(q, f, x, gf, g.c(x, gx), Us.or.r(Bool.not(S.q.live(q)), S.affine(x), g.a(x, gx)))

def ap.f(+q: S.Q, +f: S.Tm, +x: S.Tm, +g: {good(S.Ap{q, f, x}) == True{} : Bool}) -> {good(f) == True{} : Bool}:
  g.i(f, G.and.l(Cl.cl(f, 0n), Cl.cl(x, 0n), g.c(S.Ap{q, f, x}, g)), G.and.l(S.affine(f), Bool.or(Bool.not(S.q.live(q)), S.affine(x)), g.a(S.Ap{q, f, x}, g)))

def ap.c(+q: S.Q, +f: S.Tm, +x: S.Tm, g: {good(S.Ap{q, f, x}) == True{} : Bool}) -> {Cl.cl(x, 0n) == True{} : Bool}:
  G.and.r(Cl.cl(f, 0n), Cl.cl(x, 0n), g.c(S.Ap{q, f, x}, g))

def ap.a(+q: S.Q, +f: S.Tm, +x: S.Tm, g: {good(S.Ap{q, f, x}) == True{} : Bool}) -> {Bool.or(Bool.not(S.q.live(q)), S.affine(x)) == True{} : Bool}:
  G.and.r(S.affine(f), Bool.or(Bool.not(S.q.live(q)), S.affine(x)), g.a(S.Ap{q, f, x}, g))

# Arguments: each closed, and affine if it is live.
def okxs(xs: List<&2, S.Arg>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{S.Arg{q, +x}, r}:
      Bool.and(Bool.and(Cl.cl(x, 0n), Bool.or(Bool.not(S.q.live(q)), S.affine(x))), okxs(r))

def x.i(+q: S.Q, +x: S.Tm, +r: List<&2, S.Arg>, cx: {Cl.cl(x, 0n) == True{} : Bool}, ax: {Bool.or(Bool.not(S.q.live(q)), S.affine(x)) == True{} : Bool}, hr: {okxs(r) == True{} : Bool}) -> {okxs(S.Arg{q, x} <> r) == True{} : Bool}:
  Us.and.i(Bool.and(Cl.cl(x, 0n), Bool.or(Bool.not(S.q.live(q)), S.affine(x))), okxs(r), Us.and.i(Cl.cl(x, 0n), Bool.or(Bool.not(S.q.live(q)), S.affine(x)), cx, ax), hr)

def x.c(+q: S.Q, +x: S.Tm, +r: List<&2, S.Arg>, hx: {okxs(S.Arg{q, x} <> r) == True{} : Bool}) -> {Cl.cl(x, 0n) == True{} : Bool}:
  G.and.l(Cl.cl(x, 0n), Bool.or(Bool.not(S.q.live(q)), S.affine(x)), G.and.l(Bool.and(Cl.cl(x, 0n), Bool.or(Bool.not(S.q.live(q)), S.affine(x))), okxs(r), hx))

def x.a(+q: S.Q, +x: S.Tm, +r: List<&2, S.Arg>, hx: {okxs(S.Arg{q, x} <> r) == True{} : Bool}) -> {Bool.or(Bool.not(S.q.live(q)), S.affine(x)) == True{} : Bool}:
  G.and.r(Cl.cl(x, 0n), Bool.or(Bool.not(S.q.live(q)), S.affine(x)), G.and.l(Bool.and(Cl.cl(x, 0n), Bool.or(Bool.not(S.q.live(q)), S.affine(x))), okxs(r), hx))

def x.r(+q: S.Q, +x: S.Tm, +r: List<&2, S.Arg>, hx: {okxs(S.Arg{q, x} <> r) == True{} : Bool}) -> {okxs(r) == True{} : Bool}:
  G.and.r(Bool.and(Cl.cl(x, 0n), Bool.or(Bool.not(S.q.live(q)), S.affine(x))), okxs(r), hx)

def sp.good(xs: List<&2, S.Arg>, +t: S.Tm, +gt: {good(t) == True{} : Bool}, +hx: {okxs(xs) == True{} : Bool}) -> {good(S.spine(xs, t)) == True{} : Bool}:
  match xs:
    case Nil{}:
      gt
    case Con{S.Arg{+q, +x}, +r}:
      sp.good(r, S.Ap{q, t, x}, ap.i(q, t, x, gt, x.c(q, x, r, hx), x.a(q, x, r, hx)), x.r(q, x, r, hx))

# a live pair's first field is as live as the pair
def fl.live(r: S.Q, -q: S.Q, lq: {S.q.live(q) == True{} : Bool}) -> {S.q.live(r) == S.q.live(S.q.fld(r, q)) : Bool}:
  match r:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      Equal.sym(Bool, S.q.live(q), True{}, lq)
    case S.Q2{}:
      {==}

# A live pair, split: its two fields are arguments.
def xs.split(+q: S.Q, +r: S.Q, +a: S.Tm, +b: S.Tm, +s: List<&2, S.Arg>, +lq: {S.q.live(q) == True{} : Bool}, +hx: {okxs(S.Arg{q, S.Tup{r, a, b}} <> s) == True{} : Bool}) -> {okxs(S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> s) == True{} : Bool}:
  x.i(S.q.fld(r, q), a, S.Arg{q, b} <> s,
    G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), x.c(q, S.Tup{r, a, b}, s, hx)),
    (%fl.live(r, q, lq) : {Bool.or(Bool.not(_), S.affine(a)) == True{} : Bool}; G.and.l(Bool.or(Bool.not(S.q.live(r)), S.affine(a)), S.affine(b), or.strip(S.q.live(q), S.affine(S.Tup{r, a, b}), lq, x.a(q, S.Tup{r, a, b}, s, hx)))),
    x.i(q, b, s,
      G.and.r(Cl.cl(a, 0n), Cl.cl(b, 0n), x.c(q, S.Tup{r, a, b}, s, hx)),
      Us.or.r(Bool.not(S.q.live(q)), S.affine(b), G.and.r(Bool.or(Bool.not(S.q.live(r)), S.affine(a)), S.affine(b), or.strip(S.q.live(q), S.affine(S.Tup{r, a, b}), lq, x.a(q, S.Tup{r, a, b}, s, hx)))),
      x.r(q, S.Tup{r, a, b}, s, hx)))

# The walk of a case tree
# -----------------------

# A leaf: the tree's term under the values, on the arguments left.
def leaf.good(+u: S.Tm, +e: List<&2, S.Tm>, +xs: List<&2, S.Arg>, +m: Nat, +hc: {Cl.cl(u, m) == True{} : Bool}, +ha: {S.affine(u) == True{} : Bool}, +hs: {cov(e, m, 0n) == True{} : Bool}, +hq: {Us.quiet(afs(e), True{}, u, 0n) == True{} : Bool}, +hx: {okxs(xs) == True{} : Bool}) -> {good(S.spine(xs, S.sub(u, S.Sb{e, 0n}))) == True{} : Bool}:
  sp.good(xs, S.sub(u, S.Sb{e, 0n}), g.i(S.sub(u, S.Sb{e, 0n}), cl.sub(u, e, m, 0n, 0n, hc, hs), af.sub(u, e, 0n, ha, hq)), hx)

# A lambda takes an argument as live as itself: so the argument is affine,
# or the lambda does not use it.
def lam.ok(+p: S.Q, +q: S.Q, ax: Bool, -n: Nat, es: {S.same(S.q.live(p), S.q.live(q)) == True{} : Bool}, al: {S.q.allows(p, n) == True{} : Bool}, ox: {Bool.or(Bool.not(S.q.live(q)), ax) == True{} : Bool}) -> {Bool.or(ax, Nat.is_eq(n, 0n)) == True{} : Bool}:
  match p q:
    case S.Q0{} S.Q0{}:
      Us.or.r(ax, Nat.is_eq(n, 0n), al)
    case S.Q0{} S.Q1{}:
      Us.no({Bool.or(ax, Nat.is_eq(n, 0n)) == True{} : Bool}, es)
    case S.Q0{} S.Q2{}:
      Us.no({Bool.or(ax, Nat.is_eq(n, 0n)) == True{} : Bool}, es)
    case S.Q1{} S.Q0{}:
      Us.no({Bool.or(ax, Nat.is_eq(n, 0n)) == True{} : Bool}, es)
    case S.Q1{} S.Q1{}:
      Us.or.l(ax, Nat.is_eq(n, 0n), ox)
    case S.Q1{} S.Q2{}:
      Us.or.l(ax, Nat.is_eq(n, 0n), ox)
    case S.Q2{} S.Q0{}:
      Us.no({Bool.or(ax, Nat.is_eq(n, 0n)) == True{} : Bool}, es)
    case S.Q2{} S.Q1{}:
      Us.or.l(ax, Nat.is_eq(n, 0n), ox)
    case S.Q2{} S.Q2{}:
      Us.or.l(ax, Nat.is_eq(n, 0n), ox)

# a variable handed on as an argument: affine, if the argument is live
def arg.ok(q: S.Q, +v: Nat, +e: List<&2, S.Tm>, +hq: {Us.quiet(afs(e), S.q.live(q), S.Var{v}, 0n) == True{} : Bool}) -> {Bool.or(Bool.not(S.q.live(q)), S.affine(S.sb.at(e, v, 0n))) == True{} : Bool}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      at.af(e, v, 0n, Us.q.var(v, afs(e), hq))
    case S.Q2{}:
      at.af(e, v, 0n, Us.q.var(v, afs(e), hq))

# The walk of a closed affine tree, on values and arguments that are
# closed, and affine where they run, leaves it at a good term.
def wk(+t: S.Tm, +e: List<&2, S.Tm>, +xs: List<&2, S.Arg>, +m: Nat, +hc: {Cl.cl(t, m) == True{} : Bool}, +ha: {S.affine(t) == True{} : Bool}, +hs: {cov(e, m, 0n) == True{} : Bool}, +hq: {Us.quiet(afs(e), True{}, t, 0n) == True{} : Bool}, +hx: {okxs(xs) == True{} : Bool}) -> {okw(S.walk(t, e, xs)) == True{} : Bool}:
  match t xs:
    case S.Lam{+p, +f} Nil{}:
      {==}
    case S.Lam{+p, +f} Con{S.Arg{+q, +x}, +r}:
      okw.if(Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))), S.walk(f, x <> e, r),
        ec => wk(f, x <> e, r, 1n+m, hc, G.and.r(S.q.allows(p, S.uses(f, 0n)), S.affine(f), ha),
          Us.and.i(Cl.cl(x, 0n), cov(e, m, 0n), x.c(q, x, r, hx), hs),
          Us.and.i(Bool.or(S.affine(x), Nat.is_eq(Us.cu(True{}, f, 0n), 0n)), Us.quiet(afs(e), True{}, f, 1n),
            lam.ok(p, q, S.affine(x), S.uses(f, 0n), G.and.l(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x)), ec), G.and.l(S.q.allows(p, S.uses(f, 0n)), S.affine(f), ha), x.a(q, x, r, hx)),
            Us.q.lam(afs(e), p, f, 0n, hq)),
          x.r(q, x, r, hx)))
    case S.Prj{+h} Nil{}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Tup{+r, +a, +b}}, +s}:
      okw.if(S.q.live(q), S.walk(h, e, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> s),
        lq => wk(h, e, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> s, m, hc, ha, hs, Us.q.prj(afs(e), h, 0n, hq), xs.split(q, r, a, b, s, lq, hx)))
    case S.Prj{+h} Con{S.Arg{+q, S.Var{+i}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Ref{+r}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Ann{+y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Let{+l, +y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Typ{+y}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Min{+y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.All{+l, +y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Lam{+l, +y}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Ap{+l, +y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Sig{+l, +y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Prj{+y}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Enu{+ks}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Lab{+l}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Mat{+l, +y, +z}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Efq{}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Eql{+y, +z, +o}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Rfl{}}, +s}:
      {==}
    case S.Prj{+h} Con{S.Arg{+q, S.Rwt{+y, +z, +o}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Nil{}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Lab{+j}}, +s}:
      okw.if(S.q.live(q), S.w.pick(Nat.is_eq(j, k), S.walk(h, e, s), S.walk(mm, e, S.Arg{q, S.Lab{j}} <> s)),
        lq => okw.pick(Nat.is_eq(j, k), S.walk(h, e, s), S.walk(mm, e, S.Arg{q, S.Lab{j}} <> s),
          wk(h, e, s, m, G.and.l(Cl.cl(h, m), Cl.cl(mm, m), hc), G.and.l(S.affine(h), S.affine(mm), ha), hs, Us.q.mat.l(afs(e), k, h, mm, 0n, hq), x.r(q, S.Lab{j}, s, hx)),
          wk(mm, e, S.Arg{q, S.Lab{j}} <> s, m, G.and.r(Cl.cl(h, m), Cl.cl(mm, m), hc), G.and.r(S.affine(h), S.affine(mm), ha), hs, Us.q.mat.r(afs(e), k, h, mm, 0n, hq), hx)))
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Var{+i}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Ref{+r}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Ann{+y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Let{+l, +y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Typ{+y}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Min{+y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.All{+l, +y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Lam{+l, +y}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Ap{+l, +y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Sig{+l, +y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Tup{+l, +y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Prj{+y}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Enu{+ks}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Mat{+l, +y, +z}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Efq{}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Eql{+y, +z, +o}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Rfl{}}, +s}:
      {==}
    case S.Mat{+k, +h, +mm} Con{S.Arg{+q, S.Rwt{+y, +z, +o}}, +s}:
      {==}
    case S.Efq{} Nil{}:
      {==}
    case S.Efq{} Con{S.Arg{q, x}, s}:
      {==}
    case S.Ap{+q, +f, S.Var{+v}} +s:
      okw.pick(S.takes(S.head(f)), S.walk(f, e, S.Arg{q, S.sb.at(e, v, 0n)} <> s), S.Leaf{S.spine(s, S.sub(S.Ap{q, f, S.Var{v}}, S.Sb{e, 0n}))},
        wk(f, e, S.Arg{q, S.sb.at(e, v, 0n)} <> s, m, G.and.l(Cl.cl(f, m), Nat.is_lt(v, m), hc), G.and.l(S.affine(f), Bool.or(Bool.not(S.q.live(q)), S.affine(S.Var{v})), ha), hs, Us.q.ap.l(afs(e), q, f, S.Var{v}, 0n, hq),
          x.i(q, S.sb.at(e, v, 0n), s, at.cl(e, v, m, 0n, 0n, G.and.r(Cl.cl(f, m), Nat.is_lt(v, m), hc), hs), arg.ok(q, v, e, Us.q.ap.r(afs(e), q, f, S.Var{v}, 0n, hq)), hx)),
        leaf.good(S.Ap{q, f, S.Var{v}}, e, s, m, hc, ha, hs, hq, hx))
    case S.Ap{+q, +f, S.Ref{+r}} +s:
      leaf.good(S.Ap{q, f, S.Ref{r}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Ann{+y, +z}} +s:
      leaf.good(S.Ap{q, f, S.Ann{y, z}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Let{+l, +y, +z}} +s:
      leaf.good(S.Ap{q, f, S.Let{l, y, z}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Typ{+y}} +s:
      leaf.good(S.Ap{q, f, S.Typ{y}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Min{+y, +z}} +s:
      leaf.good(S.Ap{q, f, S.Min{y, z}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.All{+l, +y, +z}} +s:
      leaf.good(S.Ap{q, f, S.All{l, y, z}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Lam{+l, +y}} +s:
      leaf.good(S.Ap{q, f, S.Lam{l, y}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Ap{+l, +y, +z}} +s:
      leaf.good(S.Ap{q, f, S.Ap{l, y, z}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Sig{+l, +y, +z}} +s:
      leaf.good(S.Ap{q, f, S.Sig{l, y, z}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Tup{+l, +y, +z}} +s:
      leaf.good(S.Ap{q, f, S.Tup{l, y, z}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Prj{+y}} +s:
      leaf.good(S.Ap{q, f, S.Prj{y}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Enu{+ks}} +s:
      leaf.good(S.Ap{q, f, S.Enu{ks}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Lab{+l}} +s:
      leaf.good(S.Ap{q, f, S.Lab{l}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Mat{+l, +y, +z}} +s:
      leaf.good(S.Ap{q, f, S.Mat{l, y, z}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Efq{}} +s:
      leaf.good(S.Ap{q, f, S.Efq{}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Eql{+y, +z, +o}} +s:
      leaf.good(S.Ap{q, f, S.Eql{y, z, o}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Rfl{}} +s:
      leaf.good(S.Ap{q, f, S.Rfl{}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ap{+q, +f, S.Rwt{+y, +z, +o}} +s:
      leaf.good(S.Ap{q, f, S.Rwt{y, z, o}}, e, s, m, hc, ha, hs, hq, hx)
    case S.Var{+i} +s:
      leaf.good(S.Var{i}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ref{+r} +s:
      leaf.good(S.Ref{r}, e, s, m, hc, ha, hs, hq, hx)
    case S.Ann{+y, +z} +s:
      leaf.good(S.Ann{y, z}, e, s, m, hc, ha, hs, hq, hx)
    case S.Let{+l, +y, +z} +s:
      leaf.good(S.Let{l, y, z}, e, s, m, hc, ha, hs, hq, hx)
    case S.Typ{+y} +s:
      leaf.good(S.Typ{y}, e, s, m, hc, ha, hs, hq, hx)
    case S.Min{+y, +z} +s:
      leaf.good(S.Min{y, z}, e, s, m, hc, ha, hs, hq, hx)
    case S.All{+l, +y, +z} +s:
      leaf.good(S.All{l, y, z}, e, s, m, hc, ha, hs, hq, hx)
    case S.Sig{+l, +y, +z} +s:
      leaf.good(S.Sig{l, y, z}, e, s, m, hc, ha, hs, hq, hx)
    case S.Tup{+l, +y, +z} +s:
      leaf.good(S.Tup{l, y, z}, e, s, m, hc, ha, hs, hq, hx)
    case S.Enu{+ks} +s:
      leaf.good(S.Enu{ks}, e, s, m, hc, ha, hs, hq, hx)
    case S.Lab{+l} +s:
      leaf.good(S.Lab{l}, e, s, m, hc, ha, hs, hq, hx)
    case S.Eql{+y, +z, +o} +s:
      leaf.good(S.Eql{y, z, o}, e, s, m, hc, ha, hs, hq, hx)
    case S.Rfl{} +s:
      leaf.good(S.Rfl{}, e, s, m, hc, ha, hs, hq, hx)
    case S.Rwt{+y, +z, +o} +s:
      leaf.good(S.Rwt{y, z, o}, e, s, m, hc, ha, hs, hq, hx)

# A call
# ------

# A book whose bodies are good.
def gbk(bk: S.Book) -> Bool:
  match bk:
    case Nil{}:
      True{}
    case Con{S.Def{T, +v}, r}:
      Bool.and(good(v), gbk(r))

def okd(d: Maybe<&2, S.Def>) -> Bool:
  match d:
    case None{}:
      True{}
    case Some{S.Def{T, v}}:
      good(v)

def gb.get(bk: S.Book, k: Nat, +e: {gbk(bk) == True{} : Bool}) -> {okd(List.get(&2, S.Def, bk, k)) == True{} : Bool}:
  match bk k:
    case Nil{} j:
      {==}
    case Con{S.Def{T, +v}, +r} 0n:
      G.and.l(good(v), gbk(r), e)
    case Con{S.Def{T, +v}, +r} 1n+j:
      gb.get(r, j, G.and.r(good(v), gbk(r), e))

def cg.k(d: Maybe<&2, S.Def>, +xs: List<&2, S.Arg>, +hd: {okd(d) == True{} : Bool}, +hx: {okxs(xs) == True{} : Bool}) -> {okw(S.call.go(d, xs)) == True{} : Bool}:
  match d:
    case None{}:
      {==}
    case Some{S.Def{T, +v}}:
      wk(v, [], xs, 0n, g.c(v, hd), g.a(v, hd), {==}, {==}, hx)

def ca.k(h: S.Tm, +bk: S.Book, +xs: List<&2, S.Arg>, +gb: {gbk(bk) == True{} : Bool}, +hx: {okxs(xs) == True{} : Bool}) -> {okw(S.call.at(h, bk, xs)) == True{} : Bool}:
  match h:
    case S.Ref{+k}:
      cg.k(List.get(&2, S.Def, bk, k), xs, gb.get(bk, k, gb), hx)
    case S.Var{+i}:
      {==}
    case S.Ann{+y, +z}:
      {==}
    case S.Let{+l, +y, +z}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.Min{+y, +z}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Ap{+l, +y, +z}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Tup{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Lab{+l}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+y, +z, +o}:
      {==}

def args.ok(+t: S.Tm, +xs: List<&2, S.Arg>, +hc: {Cl.cl(t, 0n) == True{} : Bool}, +ha: {S.affine(t) == True{} : Bool}, +hx: {okxs(xs) == True{} : Bool}) -> {okxs(S.args(t, xs)) == True{} : Bool}:
  match t:
    case S.Ap{+q, +f, +x}:
      args.ok(f, S.Arg{q, x} <> xs, G.and.l(Cl.cl(f, 0n), Cl.cl(x, 0n), hc), G.and.l(S.affine(f), Bool.or(Bool.not(S.q.live(q)), S.affine(x)), ha),
        x.i(q, x, xs, G.and.r(Cl.cl(f, 0n), Cl.cl(x, 0n), hc), G.and.r(S.affine(f), Bool.or(Bool.not(S.q.live(q)), S.affine(x)), ha), hx))
    case S.Var{+i}:
      hx
    case S.Ref{+r}:
      hx
    case S.Ann{+y, +z}:
      hx
    case S.Let{+l, +y, +z}:
      hx
    case S.Typ{+y}:
      hx
    case S.Min{+y, +z}:
      hx
    case S.All{+l, +y, +z}:
      hx
    case S.Lam{+l, +y}:
      hx
    case S.Sig{+l, +y, +z}:
      hx
    case S.Tup{+l, +y, +z}:
      hx
    case S.Prj{+y}:
      hx
    case S.Enu{+ks}:
      hx
    case S.Lab{+l}:
      hx
    case S.Mat{+l, +y, +z}:
      hx
    case S.Efq{}:
      hx
    case S.Eql{+y, +z, +o}:
      hx
    case S.Rfl{}:
      hx
    case S.Rwt{+y, +z, +o}:
      hx

# The walk of a good call leaves its tree at a good term.
def call.k(+bk: S.Book, +t: S.Tm, +gb: {gbk(bk) == True{} : Bool}, +gt: {good(t) == True{} : Bool}) -> {okw(S.call(bk, t)) == True{} : Bool}:
  ca.k(S.head(t), bk, S.args(t, []), gb, args.ok(t, [], g.c(t, gt), g.a(t, gt), {==}))

# A function on its argument
# --------------------------

# a term with a term for its variable 0
def inst.good(+f: S.Tm, +v: S.Tm, cf: {Cl.cl(f, 1n) == True{} : Bool}, af: {S.affine(f) == True{} : Bool}, cv: {Cl.cl(v, 0n) == True{} : Bool}, w: {Bool.or(S.affine(v), Nat.is_eq(S.uses(f, 0n), 0n)) == True{} : Bool}) -> {good(S.inst(f, v)) == True{} : Bool}:
  g.i(S.inst(f, v),
    cl.sub(f, [v], 1n, 0n, 0n, cf, Us.and.i(Cl.cl(v, 0n), True{}, cv, {==})),
    af.sub(f, [v], 0n, af, Us.and.i(Bool.or(S.affine(v), Nat.is_eq(S.uses(f, 0n), 0n)), True{}, w, {==})))

def fire.k(+f: S.Tm, +q: S.Q, +x: S.Tm, +bk: S.Book, +gb: {gbk(bk) == True{} : Bool}, +gf: {good(f) == True{} : Bool}, +cx: {Cl.cl(x, 0n) == True{} : Bool}, +ax: {Bool.or(Bool.not(S.q.live(q)), S.affine(x)) == True{} : Bool}) -> {okm(S.fire(f, q, x, bk)) == True{} : Bool}:
  match f x:
    case S.Lam{+p, +g} +y:
      okm.if(Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(y))), S.inst(g, y),
        ec => inst.good(g, y, g.c(S.Lam{p, g}, gf), G.and.r(S.q.allows(p, S.uses(g, 0n)), S.affine(g), g.a(S.Lam{p, g}, gf)), cx,
          lam.ok(p, q, S.affine(y), S.uses(g, 0n), G.and.l(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(y)), ec), G.and.l(S.q.allows(p, S.uses(g, 0n)), S.affine(g), g.a(S.Lam{p, g}, gf)), ax)))
    case S.Prj{+h} S.Tup{+r, +a, +b}:
      okm.if(S.q.live(q), S.Ap{q, S.Ap{S.q.fld(r, q), h, a}, b},
        lq => sp.good(S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> [], h, gf, xs.split(q, r, a, b, [], lq, x.i(q, S.Tup{r, a, b}, [], cx, ax, {==}))))
    case S.Prj{+h} S.Var{+i}:
      {==}
    case S.Prj{+h} S.Ref{+r}:
      {==}
    case S.Prj{+h} S.Ann{+y, +z}:
      {==}
    case S.Prj{+h} S.Let{+l, +y, +z}:
      {==}
    case S.Prj{+h} S.Typ{+y}:
      {==}
    case S.Prj{+h} S.Min{+y, +z}:
      {==}
    case S.Prj{+h} S.All{+l, +y, +z}:
      {==}
    case S.Prj{+h} S.Lam{+l, +y}:
      {==}
    case S.Prj{+h} S.Ap{+l, +y, +z}:
      {==}
    case S.Prj{+h} S.Sig{+l, +y, +z}:
      {==}
    case S.Prj{+h} S.Prj{+y}:
      {==}
    case S.Prj{+h} S.Enu{+ks}:
      {==}
    case S.Prj{+h} S.Lab{+l}:
      {==}
    case S.Prj{+h} S.Mat{+l, +y, +z}:
      {==}
    case S.Prj{+h} S.Efq{}:
      {==}
    case S.Prj{+h} S.Eql{+y, +z, +o}:
      {==}
    case S.Prj{+h} S.Rfl{}:
      {==}
    case S.Prj{+h} S.Rwt{+y, +z, +o}:
      {==}
    case S.Mat{+k, +h, +mm} S.Lab{+j}:
      okm.if(S.q.live(q), Bool.pick(S.Tm, Nat.is_eq(j, k), h, S.Ap{q, mm, S.Lab{j}}),
        lq => pick.good(Nat.is_eq(j, k), h, S.Ap{q, mm, S.Lab{j}},
          g.i(h, G.and.l(Cl.cl(h, 0n), Cl.cl(mm, 0n), g.c(S.Mat{k, h, mm}, gf)), G.and.l(S.affine(h), S.affine(mm), g.a(S.Mat{k, h, mm}, gf))),
          ap.i(q, mm, S.Lab{j}, g.i(mm, G.and.r(Cl.cl(h, 0n), Cl.cl(mm, 0n), g.c(S.Mat{k, h, mm}, gf)), G.and.r(S.affine(h), S.affine(mm), g.a(S.Mat{k, h, mm}, gf))), {==}, Us.or.r(Bool.not(S.q.live(q)), True{}, {==}))))
    case S.Mat{+k, +h, +mm} S.Var{+i}:
      {==}
    case S.Mat{+k, +h, +mm} S.Ref{+r}:
      {==}
    case S.Mat{+k, +h, +mm} S.Ann{+y, +z}:
      {==}
    case S.Mat{+k, +h, +mm} S.Let{+l, +y, +z}:
      {==}
    case S.Mat{+k, +h, +mm} S.Typ{+y}:
      {==}
    case S.Mat{+k, +h, +mm} S.Min{+y, +z}:
      {==}
    case S.Mat{+k, +h, +mm} S.All{+l, +y, +z}:
      {==}
    case S.Mat{+k, +h, +mm} S.Lam{+l, +y}:
      {==}
    case S.Mat{+k, +h, +mm} S.Ap{+l, +y, +z}:
      {==}
    case S.Mat{+k, +h, +mm} S.Sig{+l, +y, +z}:
      {==}
    case S.Mat{+k, +h, +mm} S.Tup{+l, +y, +z}:
      {==}
    case S.Mat{+k, +h, +mm} S.Prj{+y}:
      {==}
    case S.Mat{+k, +h, +mm} S.Enu{+ks}:
      {==}
    case S.Mat{+k, +h, +mm} S.Mat{+l, +y, +z}:
      {==}
    case S.Mat{+k, +h, +mm} S.Efq{}:
      {==}
    case S.Mat{+k, +h, +mm} S.Eql{+y, +z, +o}:
      {==}
    case S.Mat{+k, +h, +mm} S.Rfl{}:
      {==}
    case S.Mat{+k, +h, +mm} S.Rwt{+y, +z, +o}:
      {==}
    case S.Ref{+k} +y:
      leaf.okm(S.call(bk, S.Ap{q, S.Ref{k}, y}), call.k(bk, S.Ap{q, S.Ref{k}, y}, gb, ap.i(q, S.Ref{k}, y, gf, cx, ax)))
    case S.Ap{+p, +g, +z} +y:
      leaf.okm(S.call(bk, S.Ap{q, S.Ap{p, g, z}, y}), call.k(bk, S.Ap{q, S.Ap{p, g, z}, y}, gb, ap.i(q, S.Ap{p, g, z}, y, gf, cx, ax)))
    case S.Var{+i} x2:
      {==}
    case S.Ann{+y, +z} x2:
      {==}
    case S.Let{+l, +y, +z} x2:
      {==}
    case S.Typ{+y} x2:
      {==}
    case S.Min{+y, +z} x2:
      {==}
    case S.All{+l, +y, +z} x2:
      {==}
    case S.Sig{+l, +y, +z} x2:
      {==}
    case S.Tup{+l, +y, +z} x2:
      {==}
    case S.Enu{+ks} x2:
      {==}
    case S.Lab{+l} x2:
      {==}
    case S.Efq{} x2:
      {==}
    case S.Eql{+y, +z, +o} x2:
      {==}
    case S.Rfl{} x2:
      {==}
    case S.Rwt{+y, +z, +o} x2:
      {==}

# A step
# ------

def ap.k(sf: Maybe<&2, S.Tm>, vf: Bool, wx: Bool, sx: Maybe<&2, S.Tm>, +q: S.Q, +f: S.Tm, +x: S.Tm, -bk: S.Book, +hf: {okm(sf) == True{} : Bool}, hx: {wx == True{} : Bool} -> {okm(sx) == True{} : Bool}, hfire: {okm(S.fire(f, q, x, bk)) == True{} : Bool}, +gf: {good(f) == True{} : Bool}, cx: {Cl.cl(x, 0n) == True{} : Bool}, ax: {Bool.or(Bool.not(S.q.live(q)), S.affine(x)) == True{} : Bool}) -> {okm(S.step.ap(sf, vf, wx, sx, q, f, x, bk)) == True{} : Bool}:
  match sf vf wx sx:
    case Some{+g} v w y:
      ap.i(q, g, x, hf, cx, ax)
    case None{} False{} w y:
      {==}
    case None{} True{} True{} None{}:
      {==}
    case None{} True{} True{} Some{+y}:
      ap.i2(q, f, y, gf, hx({==}))
    case None{} True{} False{} y:
      hfire

def let.cv(+q: S.Q, +v: S.Tm, +f: S.Tm, g: {good(S.Let{q, v, f}) == True{} : Bool}) -> {Cl.cl(v, 0n) == True{} : Bool}:
  G.and.l(Cl.cl(v, 0n), Cl.cl(f, 1n), g.c(S.Let{q, v, f}, g))

def let.cf(+q: S.Q, +v: S.Tm, +f: S.Tm, g: {good(S.Let{q, v, f}) == True{} : Bool}) -> {Cl.cl(f, 1n) == True{} : Bool}:
  G.and.r(Cl.cl(v, 0n), Cl.cl(f, 1n), g.c(S.Let{q, v, f}, g))

def let.al(+q: S.Q, +v: S.Tm, +f: S.Tm, g: {good(S.Let{q, v, f}) == True{} : Bool}) -> {S.q.allows(q, S.uses(f, 0n)) == True{} : Bool}:
  G.and.l(S.q.allows(q, S.uses(f, 0n)), Bool.and(Bool.or(Bool.not(S.q.live(q)), S.affine(v)), S.affine(f)), g.a(S.Let{q, v, f}, g))

def let.ov(+q: S.Q, +v: S.Tm, +f: S.Tm, g: {good(S.Let{q, v, f}) == True{} : Bool}) -> {Bool.or(Bool.not(S.q.live(q)), S.affine(v)) == True{} : Bool}:
  G.and.l(Bool.or(Bool.not(S.q.live(q)), S.affine(v)), S.affine(f), G.and.r(S.q.allows(q, S.uses(f, 0n)), Bool.and(Bool.or(Bool.not(S.q.live(q)), S.affine(v)), S.affine(f)), g.a(S.Let{q, v, f}, g)))

def let.af(+q: S.Q, +v: S.Tm, +f: S.Tm, g: {good(S.Let{q, v, f}) == True{} : Bool}) -> {S.affine(f) == True{} : Bool}:
  G.and.r(Bool.or(Bool.not(S.q.live(q)), S.affine(v)), S.affine(f), G.and.r(S.q.allows(q, S.uses(f, 0n)), Bool.and(Bool.or(Bool.not(S.q.live(q)), S.affine(v)), S.affine(f)), g.a(S.Let{q, v, f}, g)))

def let.i(+q: S.Q, +v: S.Tm, +f: S.Tm, +gv: {good(v) == True{} : Bool}, cf: {Cl.cl(f, 1n) == True{} : Bool}, al: {S.q.allows(q, S.uses(f, 0n)) == True{} : Bool}, af: {S.affine(f) == True{} : Bool}) -> {good(S.Let{q, v, f}) == True{} : Bool}:
  Us.and.i(Bool.and(Cl.cl(v, 0n), Cl.cl(f, 1n)), Bool.and(S.q.allows(q, S.uses(f, 0n)), Bool.and(Bool.or(Bool.not(S.q.live(q)), S.affine(v)), S.affine(f))),
    Us.and.i(Cl.cl(v, 0n), Cl.cl(f, 1n), g.c(v, gv), cf),
    Us.and.i(S.q.allows(q, S.uses(f, 0n)), Bool.and(Bool.or(Bool.not(S.q.live(q)), S.affine(v)), S.affine(f)), al, Us.and.i(Bool.or(Bool.not(S.q.live(q)), S.affine(v)), S.affine(f), Us.or.r(Bool.not(S.q.live(q)), S.affine(v), g.a(v, gv)), af)))

# a let's value is affine, or the let does not use it
def let.ok(q: S.Q, av: Bool, -n: Nat, al: {S.q.allows(q, n) == True{} : Bool}, ov: {Bool.or(Bool.not(S.q.live(q)), av) == True{} : Bool}) -> {Bool.or(av, Nat.is_eq(n, 0n)) == True{} : Bool}:
  match q:
    case S.Q0{}:
      Us.or.r(av, Nat.is_eq(n, 0n), al)
    case S.Q1{}:
      Us.or.l(av, Nat.is_eq(n, 0n), ov)
    case S.Q2{}:
      Us.or.l(av, Nat.is_eq(n, 0n), ov)

def let.k(wv: Bool, sv: Maybe<&2, S.Tm>, c: Bool, +q: S.Q, +v: S.Tm, +f: S.Tm, hv: {wv == True{} : Bool} -> {okm(sv) == True{} : Bool}, hi: {good(S.inst(f, v)) == True{} : Bool}, cf: {Cl.cl(f, 1n) == True{} : Bool}, al: {S.q.allows(q, S.uses(f, 0n)) == True{} : Bool}, af: {S.affine(f) == True{} : Bool}) -> {okm(S.step.let(wv, sv, c, q, v, f)) == True{} : Bool}:
  match wv sv:
    case True{} None{}:
      {==}
    case True{} Some{+w}:
      let.i(q, w, f, hv({==}), cf, al, af)
    case False{} y:
      okm.if(c, S.inst(f, v), ec => hi)

def tup.i(+q: S.Q, +a: S.Tm, +b: S.Tm, ca: {Cl.cl(a, 0n) == True{} : Bool}, oa: {Bool.or(Bool.not(S.q.live(q)), S.affine(a)) == True{} : Bool}, +gb: {good(b) == True{} : Bool}) -> {good(S.Tup{q, a, b}) == True{} : Bool}:
  Us.and.i(Bool.and(Cl.cl(a, 0n), Cl.cl(b, 0n)), Bool.and(Bool.or(Bool.not(S.q.live(q)), S.affine(a)), S.affine(b)),
    Us.and.i(Cl.cl(a, 0n), Cl.cl(b, 0n), ca, g.c(b, gb)),
    Us.and.i(Bool.or(Bool.not(S.q.live(q)), S.affine(a)), S.affine(b), oa, g.a(b, gb)))

def tup.i2(+q: S.Q, +a: S.Tm, +b: S.Tm, +ga: {good(a) == True{} : Bool}, +gb: {good(b) == True{} : Bool}) -> {good(S.Tup{q, a, b}) == True{} : Bool}:
  tup.i(q, a, b, g.c(a, ga), Us.or.r(Bool.not(S.q.live(q)), S.affine(a), g.a(a, ga)), gb)

def tup.k(wa: Bool, sa: Maybe<&2, S.Tm>, sb: Maybe<&2, S.Tm>, +q: S.Q, +a: S.Tm, +b: S.Tm, ha: {wa == True{} : Bool} -> {okm(sa) == True{} : Bool}, +hb: {okm(sb) == True{} : Bool}, ca: {Cl.cl(a, 0n) == True{} : Bool}, oa: {Bool.or(Bool.not(S.q.live(q)), S.affine(a)) == True{} : Bool}, +gb: {good(b) == True{} : Bool}) -> {okm(S.step.tup(wa, False{}, sa, sb, q, a, b)) == True{} : Bool}:
  match wa sa sb:
    case False{} y Some{+d}:
      tup.i(q, a, d, ca, oa, hb)
    case False{} y None{}:
      {==}
    case True{} Some{+c} y:
      tup.i2(q, c, b, ha({==}), gb)
    case True{} None{} y:
      {==}

def rwt.k(se: Maybe<&2, S.Tm>, +e0: S.Tm, +P: S.Tm, +f: S.Tm, +he: {okm(se) == True{} : Bool}, +gt: {good(S.Rwt{e0, P, f}) == True{} : Bool}) -> {okm(S.step.rwt(se, P, f)) == True{} : Bool}:
  match se:
    case None{}:
      {==}
    case Some{+d}:
      Us.and.i(Bool.and(Cl.cl(d, 0n), Bool.and(Cl.cl(P, 2n), Cl.cl(f, 0n))), Bool.and(S.affine(d), S.affine(f)),
        Us.and.i(Cl.cl(d, 0n), Bool.and(Cl.cl(P, 2n), Cl.cl(f, 0n)), g.c(d, he), G.and.r(Cl.cl(e0, 0n), Bool.and(Cl.cl(P, 2n), Cl.cl(f, 0n)), g.c(S.Rwt{e0, P, f}, gt))),
        Us.and.i(S.affine(d), S.affine(f), g.a(d, he), G.and.r(S.affine(e0), S.affine(f), g.a(S.Rwt{e0, P, f}, gt))))

def rwt.k2(+e0: S.Tm, +P: S.Tm, +f: S.Tm, +bk: S.Book, +he: {okm(S.step(e0, False{}, bk)) == True{} : Bool}, +gt: {good(S.Rwt{e0, P, f}) == True{} : Bool}) -> {okm(S.step(S.Rwt{e0, P, f}, False{}, bk)) == True{} : Bool}:
  match e0:
    case S.Rfl{}:
      g.i(f, G.and.r(Cl.cl(P, 2n), Cl.cl(f, 0n), G.and.l(Bool.and(Cl.cl(P, 2n), Cl.cl(f, 0n)), S.affine(f), gt)), G.and.r(Bool.and(Cl.cl(P, 2n), Cl.cl(f, 0n)), S.affine(f), gt))
    case S.Var{+i}:
      rwt.k(S.step(S.Var{i}, False{}, bk), S.Var{i}, P, f, he, gt)
    case S.Ref{+r}:
      rwt.k(S.step(S.Ref{r}, False{}, bk), S.Ref{r}, P, f, he, gt)
    case S.Ann{+y, +z}:
      rwt.k(S.step(S.Ann{y, z}, False{}, bk), S.Ann{y, z}, P, f, he, gt)
    case S.Let{+l, +y, +z}:
      rwt.k(S.step(S.Let{l, y, z}, False{}, bk), S.Let{l, y, z}, P, f, he, gt)
    case S.Typ{+y}:
      rwt.k(S.step(S.Typ{y}, False{}, bk), S.Typ{y}, P, f, he, gt)
    case S.Min{+y, +z}:
      rwt.k(S.step(S.Min{y, z}, False{}, bk), S.Min{y, z}, P, f, he, gt)
    case S.All{+l, +y, +z}:
      rwt.k(S.step(S.All{l, y, z}, False{}, bk), S.All{l, y, z}, P, f, he, gt)
    case S.Lam{+l, +y}:
      rwt.k(S.step(S.Lam{l, y}, False{}, bk), S.Lam{l, y}, P, f, he, gt)
    case S.Ap{+l, +y, +z}:
      rwt.k(S.step(S.Ap{l, y, z}, False{}, bk), S.Ap{l, y, z}, P, f, he, gt)
    case S.Sig{+l, +y, +z}:
      rwt.k(S.step(S.Sig{l, y, z}, False{}, bk), S.Sig{l, y, z}, P, f, he, gt)
    case S.Tup{+l, +y, +z}:
      rwt.k(S.step(S.Tup{l, y, z}, False{}, bk), S.Tup{l, y, z}, P, f, he, gt)
    case S.Prj{+y}:
      rwt.k(S.step(S.Prj{y}, False{}, bk), S.Prj{y}, P, f, he, gt)
    case S.Enu{+ks}:
      rwt.k(S.step(S.Enu{ks}, False{}, bk), S.Enu{ks}, P, f, he, gt)
    case S.Lab{+l}:
      rwt.k(S.step(S.Lab{l}, False{}, bk), S.Lab{l}, P, f, he, gt)
    case S.Mat{+l, +y, +z}:
      rwt.k(S.step(S.Mat{l, y, z}, False{}, bk), S.Mat{l, y, z}, P, f, he, gt)
    case S.Efq{}:
      rwt.k(S.step(S.Efq{}, False{}, bk), S.Efq{}, P, f, he, gt)
    case S.Eql{+y, +z, +o}:
      rwt.k(S.step(S.Eql{y, z, o}, False{}, bk), S.Eql{y, z, o}, P, f, he, gt)
    case S.Rwt{+y, +z, +o}:
      rwt.k(S.step(S.Rwt{y, z, o}, False{}, bk), S.Rwt{y, z, o}, P, f, he, gt)

def min.i(+a: S.Tm, +b: S.Tm, +ga: {good(a) == True{} : Bool}, +gb: {good(b) == True{} : Bool}) -> {good(S.Min{a, b}) == True{} : Bool}:
  Us.and.i(Bool.and(Cl.cl(a, 0n), Cl.cl(b, 0n)), Bool.and(S.affine(a), S.affine(b)),
    Us.and.i(Cl.cl(a, 0n), Cl.cl(b, 0n), g.c(a, ga), g.c(b, gb)),
    Us.and.i(S.affine(a), S.affine(b), g.a(a, ga), g.a(b, gb)))

# the meet of two quantities is a label, or their Min
def qgo.good(x: Maybe<&2, S.Q>, y: Maybe<&2, S.Q>, -i: Nat, -j: Nat) -> {good(S.qmin.go(x, y, S.Lab{i}, S.Lab{j})) == True{} : Bool}:
  match x y:
    case None{} None{}:
      {==}
    case None{} Some{S.Q0{}}:
      {==}
    case None{} Some{S.Q1{}}:
      {==}
    case None{} Some{S.Q2{}}:
      {==}
    case Some{S.Q0{}} None{}:
      {==}
    case Some{S.Q0{}} Some{S.Q0{}}:
      {==}
    case Some{S.Q0{}} Some{S.Q1{}}:
      {==}
    case Some{S.Q0{}} Some{S.Q2{}}:
      {==}
    case Some{S.Q1{}} None{}:
      {==}
    case Some{S.Q1{}} Some{S.Q0{}}:
      {==}
    case Some{S.Q1{}} Some{S.Q1{}}:
      {==}
    case Some{S.Q1{}} Some{S.Q2{}}:
      {==}
    case Some{S.Q2{}} None{}:
      {==}
    case Some{S.Q2{}} Some{S.Q0{}}:
      {==}
    case Some{S.Q2{}} Some{S.Q1{}}:
      {==}
    case Some{S.Q2{}} Some{S.Q2{}}:
      {==}

def meet.lab.k(+i: Nat, b: S.Tm) -> {okm(S.meet(S.Lab{i}, b)) == True{} : Bool}:
  match b:
    case S.Lab{+l}:
      okm.if(Bool.and(S.mem(S.QS(), i), S.mem(S.QS(), l)), S.qmin(S.Lab{i}, S.Lab{l}), ec => qgo.good(S.q.of(S.Lab{i}), S.q.of(S.Lab{l}), i, l))
    case S.Var{+i}:
      {==}
    case S.Ref{+r}:
      {==}
    case S.Ann{+y, +z}:
      {==}
    case S.Let{+l, +y, +z}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.Min{+y, +z}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Ap{+l, +y, +z}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Tup{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+y, +z, +o}:
      {==}

def meet.k(a: S.Tm, +b: S.Tm) -> {okm(S.meet(a, b)) == True{} : Bool}:
  match a:
    case S.Lab{+l}:
      meet.lab.k(l, b)
    case S.Var{+i}:
      {==}
    case S.Ref{+r}:
      {==}
    case S.Ann{+y, +z}:
      {==}
    case S.Let{+l, +y, +z}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.Min{+y, +z}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Ap{+l, +y, +z}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Tup{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+y, +z, +o}:
      {==}

def min.k(sa: Maybe<&2, S.Tm>, va: Bool, sb: Maybe<&2, S.Tm>, +a: S.Tm, +b: S.Tm, +ha: {okm(sa) == True{} : Bool}, +hb: {okm(sb) == True{} : Bool}, +ga: {good(a) == True{} : Bool}, +gb: {good(b) == True{} : Bool}) -> {okm(S.step.min(sa, va, sb, a, b)) == True{} : Bool}:
  match sa va sb:
    case Some{+c} v y:
      min.i(c, b, ha, gb)
    case None{} False{} y:
      {==}
    case None{} True{} Some{+d}:
      min.i(a, d, ga, hb)
    case None{} True{} None{}:
      meet.k(a, b)

# A step of a good term, in a good book, is to a good term.
def step.k(+t: S.Tm, +bk: S.Book, +gb: {gbk(bk) == True{} : Bool}, +gt: {good(t) == True{} : Bool}) -> {okm(S.step(t, False{}, bk)) == True{} : Bool}:
  match t:
    case S.Ann{+x, +T}:
      g.i(x, G.and.l(Cl.cl(x, 0n), Cl.cl(T, 0n), g.c(S.Ann{x, T}, gt)), g.a(S.Ann{x, T}, gt))
    case S.Ref{+k}:
      leaf.okm(S.call(bk, S.Ref{k}), call.k(bk, S.Ref{k}, gb, gt))
    case S.Ap{+q, +f, +x}:
      ap.k(S.step(f, False{}, bk), S.val(f, False{}, bk), Bool.and(S.q.live(q), Bool.not(S.val(x, False{}, bk))), S.step(x, False{}, bk), q, f, x, bk,
        step.k(f, bk, gb, ap.f(q, f, x, gt)),
        ew => step.k(x, bk, gb, g.i(x, ap.c(q, f, x, gt), or.strip(S.q.live(q), S.affine(x), G.and.l(S.q.live(q), Bool.not(S.val(x, False{}, bk)), ew), ap.a(q, f, x, gt)))),
        fire.k(f, q, x, bk, gb, ap.f(q, f, x, gt), ap.c(q, f, x, gt), ap.a(q, f, x, gt)),
        ap.f(q, f, x, gt), ap.c(q, f, x, gt), ap.a(q, f, x, gt))
    case S.Let{+q, +v, +f}:
      let.k(Bool.and(S.q.live(q), Bool.not(S.val(v, False{}, bk))), S.step(v, False{}, bk), Bool.or(Bool.not(S.q.eq(q, S.Q2{})), S.data(v)), q, v, f,
        ew => step.k(v, bk, gb, g.i(v, let.cv(q, v, f, gt), or.strip(S.q.live(q), S.affine(v), G.and.l(S.q.live(q), Bool.not(S.val(v, False{}, bk)), ew), let.ov(q, v, f, gt)))),
        inst.good(f, v, let.cf(q, v, f, gt), let.af(q, v, f, gt), let.cv(q, v, f, gt), let.ok(q, S.affine(v), S.uses(f, 0n), let.al(q, v, f, gt), let.ov(q, v, f, gt))),
        let.cf(q, v, f, gt), let.al(q, v, f, gt), let.af(q, v, f, gt))
    case S.Tup{+q, +a, +b}:
      tup.k(Bool.and(S.q.live(q), Bool.not(S.val(a, False{}, bk))), S.step(a, False{}, bk), S.step(b, False{}, bk), q, a, b,
        ew => step.k(a, bk, gb, g.i(a, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), g.c(S.Tup{q, a, b}, gt)), or.strip(S.q.live(q), S.affine(a), G.and.l(S.q.live(q), Bool.not(S.val(a, False{}, bk)), ew), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.affine(a)), S.affine(b), g.a(S.Tup{q, a, b}, gt))))),
        step.k(b, bk, gb, g.i(b, G.and.r(Cl.cl(a, 0n), Cl.cl(b, 0n), g.c(S.Tup{q, a, b}, gt)), G.and.r(Bool.or(Bool.not(S.q.live(q)), S.affine(a)), S.affine(b), g.a(S.Tup{q, a, b}, gt)))),
        G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), g.c(S.Tup{q, a, b}, gt)),
        G.and.l(Bool.or(Bool.not(S.q.live(q)), S.affine(a)), S.affine(b), g.a(S.Tup{q, a, b}, gt)),
        g.i(b, G.and.r(Cl.cl(a, 0n), Cl.cl(b, 0n), g.c(S.Tup{q, a, b}, gt)), G.and.r(Bool.or(Bool.not(S.q.live(q)), S.affine(a)), S.affine(b), g.a(S.Tup{q, a, b}, gt))))
    case S.Rwt{+e0, +P, +f}:
      rwt.k2(e0, P, f, bk, step.k(e0, bk, gb, g.i(e0, G.and.l(Cl.cl(e0, 0n), Bool.and(Cl.cl(P, 2n), Cl.cl(f, 0n)), g.c(S.Rwt{e0, P, f}, gt)), G.and.l(S.affine(e0), S.affine(f), g.a(S.Rwt{e0, P, f}, gt)))), gt)
    case S.Min{+a, +b}:
      min.k(S.step(a, False{}, bk), S.val(a, False{}, bk), S.step(b, False{}, bk), a, b,
        step.k(a, bk, gb, g.i(a, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), g.c(S.Min{a, b}, gt)), G.and.l(S.affine(a), S.affine(b), g.a(S.Min{a, b}, gt)))),
        step.k(b, bk, gb, g.i(b, G.and.r(Cl.cl(a, 0n), Cl.cl(b, 0n), g.c(S.Min{a, b}, gt)), G.and.r(S.affine(a), S.affine(b), g.a(S.Min{a, b}, gt)))),
        g.i(a, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), g.c(S.Min{a, b}, gt)), G.and.l(S.affine(a), S.affine(b), g.a(S.Min{a, b}, gt))),
        g.i(b, G.and.r(Cl.cl(a, 0n), Cl.cl(b, 0n), g.c(S.Min{a, b}, gt)), G.and.r(S.affine(a), S.affine(b), g.a(S.Min{a, b}, gt))))
    case S.Var{+i}:
      {==}
    case S.Typ{+y}:
      {==}
    case S.All{+l, +y, +z}:
      {==}
    case S.Lam{+l, +y}:
      {==}
    case S.Sig{+l, +y, +z}:
      {==}
    case S.Prj{+y}:
      {==}
    case S.Enu{+ks}:
      {==}
    case S.Lab{+l}:
      {==}
    case S.Mat{+l, +y, +z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{+y, +z, +o}:
      {==}
    case S.Rfl{}:
      {==}

def ng.k(v: Bool, s: Maybe<&2, S.Tm>, -t: S.Tm, hs: {okm(s) == True{} : Bool}, gt: {good(t) == True{} : Bool}) -> {good(S.next.go(v, s, t)) == True{} : Bool}:
  match v s:
    case False{} Some{u}:
      hs
    case False{} None{}:
      gt
    case True{} y:
      gt

# A good term's next term is good.
def next.k(+bk: S.Book, +t: S.Tm, +gb: {gbk(bk) == True{} : Bool}, +gt: {good(t) == True{} : Bool}) -> {good(S.next(False{}, bk, t)) == True{} : Bool}:
  ng.k(S.val(t, False{}, bk), S.step(t, False{}, bk), t, step.k(t, bk, gb, gt), gt)

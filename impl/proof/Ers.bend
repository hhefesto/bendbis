import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Shift.bend as H
import ./Sub.bend as U
import ./Closed.bend as Cl
import ./Uses.bend as Us
import ./Keep.bend as K

# Forgetting a term's dead parts (S.erase): twice is once (idem); it goes
# through a shift (es); it leaves a term as closed (cl.e), its variables
# as used (ue), the term as affine (ae) and as much data (de) as it was.
# And through a substitution (subl): a term and its erasure, their
# variables given values that agree once their dead parts are forgotten,
# agree so too. A value may be anything where its variable does not run
# (quiet), if it is no variable: a dead argument that is a variable stays
# (S.erase.dead).

# Small facts
# -----------

# a dead argument, forgotten twice
def dd(x: S.Tm) -> {S.erase.dead(S.erase.dead(x)) == S.erase.dead(x) : S.Tm}:
  match x:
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

# of a term with its dead parts forgotten
def d.e(x: S.Tm) -> {S.erase.dead(S.erase(x)) == S.erase.dead(x) : S.Tm}:
  match x:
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

# t is no variable
def nv(t: S.Tm) -> Bool:
  match t:
    case S.Var{i}:
      False{}
    case u:
      True{}

# what is no variable is forgotten whole
def d.rfl(x: S.Tm, e: {nv(x) == True{} : Bool}) -> {S.erase.dead(x) == S.Rfl{} : S.Tm}:
  match x:
    case S.Var{+i}:
      Us.no({S.Var{i} == S.Rfl{} : S.Tm}, e)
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

# a closed term is no variable
def cl.nv(x: S.Tm, e: {Cl.cl(x, 0n) == True{} : Bool}) -> {nv(x) == True{} : Bool}:
  match x:
    case S.Var{+i}:
      Us.clash({False{} == True{} : Bool}, Nat.is_lt(i, 0n), e, N.lt0(i))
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

# Twice is once
# -------------

def if.idem(l: Bool, -v: S.Tm, ih: {S.erase(S.erase(v)) == S.erase(v) : S.Tm}) -> {S.erase.if(l, S.erase(S.erase.if(l, S.erase(v)))) == S.erase.if(l, S.erase(v)) : S.Tm}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

def arg.idem(l: Bool, +x: S.Tm, ih: {S.erase(S.erase(x)) == S.erase(x) : S.Tm}) -> {S.erase.arg(l, S.erase(S.erase.arg(l, S.erase(x), S.erase.dead(x))), S.erase.dead(S.erase.arg(l, S.erase(x), S.erase.dead(x)))) == S.erase.arg(l, S.erase(x), S.erase.dead(x)) : S.Tm}:
  match l:
    case True{}:
      ih
    case False{}:
      dd(x)

def idem(+t: S.Tm) -> {S.erase(S.erase(t)) == S.erase(t) : S.Tm}:
  match t:
    case S.Var{i}:
      {==}
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, tb}:
      T.e1(u => S.Ann{u, S.Rfl{}}, S.erase(S.erase(ta)), S.erase(ta), idem(ta))
    case S.Let{+tq, +ta, +tb}:
      T.e2(u => w => S.Let{tq, u, w}, S.erase.if(S.q.live(tq), S.erase(S.erase.if(S.q.live(tq), S.erase(ta)))), S.erase.if(S.q.live(tq), S.erase(ta)), S.erase(S.erase(tb)), S.erase(tb), if.idem(S.q.live(tq), ta, idem(ta)), idem(tb))
    case S.Typ{ta}:
      {==}
    case S.Min{+ta, +tb}:
      T.e2(u => w => S.Min{u, w}, S.erase(S.erase(ta)), S.erase(ta), S.erase(S.erase(tb)), S.erase(tb), idem(ta), idem(tb))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{tq, +ta}:
      T.e1(u => S.Lam{tq, u}, S.erase(S.erase(ta)), S.erase(ta), idem(ta))
    case S.Ap{+tq, +ta, +tb}:
      T.e2(u => w => S.Ap{tq, u, w}, S.erase(S.erase(ta)), S.erase(ta), S.erase.arg(S.q.live(tq), S.erase(S.erase.arg(S.q.live(tq), S.erase(tb), S.erase.dead(tb))), S.erase.dead(S.erase.arg(S.q.live(tq), S.erase(tb), S.erase.dead(tb)))), S.erase.arg(S.q.live(tq), S.erase(tb), S.erase.dead(tb)), idem(ta), arg.idem(S.q.live(tq), tb, idem(tb)))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{+tq, +ta, +tb}:
      T.e2(u => w => S.Tup{tq, u, w}, S.erase.if(S.q.live(tq), S.erase(S.erase.if(S.q.live(tq), S.erase(ta)))), S.erase.if(S.q.live(tq), S.erase(ta)), S.erase(S.erase(tb)), S.erase(tb), if.idem(S.q.live(tq), ta, idem(ta)), idem(tb))
    case S.Prj{+ta}:
      T.e1(u => S.Prj{u}, S.erase(S.erase(ta)), S.erase(ta), idem(ta))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, +ta, +tb}:
      T.e2(u => w => S.Mat{tk, u, w}, S.erase(S.erase(ta)), S.erase(ta), S.erase(S.erase(tb)), S.erase(tb), idem(ta), idem(tb))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, tb, +tc}:
      T.e2(u => w => S.Rwt{u, S.Rfl{}, w}, S.erase(S.erase(ta)), S.erase(ta), S.erase(S.erase(tc)), S.erase(tc), idem(ta), idem(tc))

# Through a shift
# ---------------

def ev(b: Bool, -i: Nat) -> {S.shift.var(b, i, 1n) == S.erase(S.shift.var(b, i, 1n)) : S.Tm}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def dv(b: Bool, -i: Nat) -> {S.shift.var(b, i, 1n) == S.erase.dead(S.shift.var(b, i, 1n)) : S.Tm}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a dead argument, shifted
def ds(x: S.Tm, +c: Nat) -> {S.shift(S.erase.dead(x), c, 1n) == S.erase.dead(S.shift(x, c, 1n)) : S.Tm}:
  match x:
    case S.Var{+i}:
      dv(Nat.is_lt(i, c), i)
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

def if.shift(l: Bool, -v: S.Tm, -c: Nat, ih: {S.shift(S.erase(v), c, 1n) == S.erase(S.shift(v, c, 1n)) : S.Tm}) -> {S.shift(S.erase.if(l, S.erase(v)), c, 1n) == S.erase.if(l, S.erase(S.shift(v, c, 1n))) : S.Tm}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

def arg.shift(l: Bool, +x: S.Tm, +c: Nat, ih: {S.shift(S.erase(x), c, 1n) == S.erase(S.shift(x, c, 1n)) : S.Tm}) -> {S.shift(S.erase.arg(l, S.erase(x), S.erase.dead(x)), c, 1n) == S.erase.arg(l, S.erase(S.shift(x, c, 1n)), S.erase.dead(S.shift(x, c, 1n))) : S.Tm}:
  match l:
    case True{}:
      ih
    case False{}:
      ds(x, c)

# A shift of the erasure is the erasure of the shift.
def es(+t: S.Tm, +c: Nat) -> {S.shift(S.erase(t), c, 1n) == S.erase(S.shift(t, c, 1n)) : S.Tm}:
  match t:
    case S.Var{+i}:
      ev(Nat.is_lt(i, c), i)
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, tb}:
      T.e1(u => S.Ann{u, S.Rfl{}}, S.shift(S.erase(ta), c, 1n), S.erase(S.shift(ta, c, 1n)), es(ta, c))
    case S.Let{+tq, +ta, +tb}:
      T.e2(u => w => S.Let{tq, u, w}, S.shift(S.erase.if(S.q.live(tq), S.erase(ta)), c, 1n), S.erase.if(S.q.live(tq), S.erase(S.shift(ta, c, 1n))), S.shift(S.erase(tb), 1n+c, 1n), S.erase(S.shift(tb, 1n+c, 1n)), if.shift(S.q.live(tq), ta, c, es(ta, c)), es(tb, 1n+c))
    case S.Typ{ta}:
      {==}
    case S.Min{+ta, +tb}:
      T.e2(u => w => S.Min{u, w}, S.shift(S.erase(ta), c, 1n), S.erase(S.shift(ta, c, 1n)), S.shift(S.erase(tb), c, 1n), S.erase(S.shift(tb, c, 1n)), es(ta, c), es(tb, c))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{tq, +ta}:
      T.e1(u => S.Lam{tq, u}, S.shift(S.erase(ta), 1n+c, 1n), S.erase(S.shift(ta, 1n+c, 1n)), es(ta, 1n+c))
    case S.Ap{+tq, +ta, +tb}:
      T.e2(u => w => S.Ap{tq, u, w}, S.shift(S.erase(ta), c, 1n), S.erase(S.shift(ta, c, 1n)), S.shift(S.erase.arg(S.q.live(tq), S.erase(tb), S.erase.dead(tb)), c, 1n), S.erase.arg(S.q.live(tq), S.erase(S.shift(tb, c, 1n)), S.erase.dead(S.shift(tb, c, 1n))), es(ta, c), arg.shift(S.q.live(tq), tb, c, es(tb, c)))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{+tq, +ta, +tb}:
      T.e2(u => w => S.Tup{tq, u, w}, S.shift(S.erase.if(S.q.live(tq), S.erase(ta)), c, 1n), S.erase.if(S.q.live(tq), S.erase(S.shift(ta, c, 1n))), S.shift(S.erase(tb), c, 1n), S.erase(S.shift(tb, c, 1n)), if.shift(S.q.live(tq), ta, c, es(ta, c)), es(tb, c))
    case S.Prj{+ta}:
      T.e1(u => S.Prj{u}, S.shift(S.erase(ta), c, 1n), S.erase(S.shift(ta, c, 1n)), es(ta, c))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, +ta, +tb}:
      T.e2(u => w => S.Mat{tk, u, w}, S.shift(S.erase(ta), c, 1n), S.erase(S.shift(ta, c, 1n)), S.shift(S.erase(tb), c, 1n), S.erase(S.shift(tb, c, 1n)), es(ta, c), es(tb, c))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, tb, +tc}:
      T.e2(u => w => S.Rwt{u, S.Rfl{}, w}, S.shift(S.erase(ta), c, 1n), S.erase(S.shift(ta, c, 1n)), S.shift(S.erase(tc), c, 1n), S.erase(S.shift(tc, c, 1n)), es(ta, c), es(tc, c))

# Closed, used, affine, data: as before
# -------------------------------------

def if.cl(l: Bool, -v: S.Tm, -d: Nat, h: {Cl.cl(S.erase(v), d) == True{} : Bool}) -> {Cl.cl(S.erase.if(l, S.erase(v)), d) == True{} : Bool}:
  match l:
    case True{}:
      h
    case False{}:
      {==}

def cl.d(x: S.Tm, -d: Nat, e: {Cl.cl(x, d) == True{} : Bool}) -> {Cl.cl(S.erase.dead(x), d) == True{} : Bool}:
  match x:
    case S.Var{+i}:
      e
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

def arg.cl(l: Bool, -x: S.Tm, -d: Nat, hx: {Cl.cl(S.erase(x), d) == True{} : Bool}, hd: {Cl.cl(S.erase.dead(x), d) == True{} : Bool}) -> {Cl.cl(S.erase.arg(l, S.erase(x), S.erase.dead(x)), d) == True{} : Bool}:
  match l:
    case True{}:
      hx
    case False{}:
      hd

# A closed term's erasure is closed.
def cl.e(+t: S.Tm, +d: Nat, +e: {Cl.cl(t, d) == True{} : Bool}) -> {Cl.cl(S.erase(t), d) == True{} : Bool}:
  match t:
    case S.Var{+i}:
      e
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, +tb}:
      Us.and.i(Cl.cl(S.erase(ta), d), True{}, cl.e(ta, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, d), e)), {==})
    case S.Let{+tq, +ta, +tb}:
      Us.and.i(Cl.cl(S.erase.if(S.q.live(tq), S.erase(ta)), d), Cl.cl(S.erase(tb), 1n+d), if.cl(S.q.live(tq), ta, d, cl.e(ta, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, 1n+d), e))), cl.e(tb, 1n+d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, 1n+d), e)))
    case S.Typ{ta}:
      {==}
    case S.Min{+ta, +tb}:
      Us.and.i(Cl.cl(S.erase(ta), d), Cl.cl(S.erase(tb), d), cl.e(ta, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, d), e)), cl.e(tb, d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, d), e)))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{tq, +ta}:
      cl.e(ta, 1n+d, e)
    case S.Ap{+tq, +ta, +tb}:
      Us.and.i(Cl.cl(S.erase(ta), d), Cl.cl(S.erase.arg(S.q.live(tq), S.erase(tb), S.erase.dead(tb)), d), cl.e(ta, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, d), e)), arg.cl(S.q.live(tq), tb, d, cl.e(tb, d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, d), e)), cl.d(tb, d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, d), e))))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{+tq, +ta, +tb}:
      Us.and.i(Cl.cl(S.erase.if(S.q.live(tq), S.erase(ta)), d), Cl.cl(S.erase(tb), d), if.cl(S.q.live(tq), ta, d, cl.e(ta, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, d), e))), cl.e(tb, d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, d), e)))
    case S.Prj{+ta}:
      cl.e(ta, d, e)
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, +ta, +tb}:
      Us.and.i(Cl.cl(S.erase(ta), d), Cl.cl(S.erase(tb), d), cl.e(ta, d, G.and.l(Cl.cl(ta, d), Cl.cl(tb, d), e)), cl.e(tb, d, G.and.r(Cl.cl(ta, d), Cl.cl(tb, d), e)))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, +tb, +tc}:
      Us.and.i(Cl.cl(S.erase(ta), d), Cl.cl(S.erase(tc), d), cl.e(ta, d, G.and.l(Cl.cl(ta, d), Bool.and(Cl.cl(tb, 1n+1n+d), Cl.cl(tc, d)), e)), cl.e(tc, d, G.and.r(Cl.cl(tb, 1n+1n+d), Cl.cl(tc, d), G.and.r(Cl.cl(ta, d), Bool.and(Cl.cl(tb, 1n+1n+d), Cl.cl(tc, d)), e))))

def if.uses(l: Bool, -v: S.Tm, -j: Nat, ih: {S.uses(v, j) == S.uses(S.erase(v), j) : Nat}) -> {S.uses.if(l, S.uses(v, j)) == S.uses.if(l, S.uses(S.erase.if(l, S.erase(v)), j)) : Nat}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

def arg.uses(l: Bool, -x: S.Tm, -j: Nat, ih: {S.uses(x, j) == S.uses(S.erase(x), j) : Nat}) -> {S.uses.if(l, S.uses(x, j)) == S.uses.if(l, S.uses(S.erase.arg(l, S.erase(x), S.erase.dead(x)), j)) : Nat}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

# A variable is used in the erasure as in the term.
def ue(+t: S.Tm, +j: Nat) -> {S.uses(t, j) == S.uses(S.erase(t), j) : Nat}:
  match t:
    case S.Var{i}:
      {==}
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, tb}:
      ue(ta, j)
    case S.Let{+tq, +ta, +tb}:
      Us.c.add(S.uses.if(S.q.live(tq), S.uses(ta, j)), S.uses.if(S.q.live(tq), S.uses(S.erase.if(S.q.live(tq), S.erase(ta)), j)), S.uses(tb, 1n+j), S.uses(S.erase(tb), 1n+j), if.uses(S.q.live(tq), ta, j, ue(ta, j)), ue(tb, 1n+j))
    case S.Typ{ta}:
      {==}
    case S.Min{+ta, +tb}:
      Us.c.add(S.uses(ta, j), S.uses(S.erase(ta), j), S.uses(tb, j), S.uses(S.erase(tb), j), ue(ta, j), ue(tb, j))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{tq, +ta}:
      ue(ta, 1n+j)
    case S.Ap{+tq, +ta, +tb}:
      Us.c.add(S.uses(ta, j), S.uses(S.erase(ta), j), S.uses.if(S.q.live(tq), S.uses(tb, j)), S.uses.if(S.q.live(tq), S.uses(S.erase.arg(S.q.live(tq), S.erase(tb), S.erase.dead(tb)), j)), ue(ta, j), arg.uses(S.q.live(tq), tb, j, ue(tb, j)))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{+tq, +ta, +tb}:
      Us.c.add(S.uses.if(S.q.live(tq), S.uses(ta, j)), S.uses.if(S.q.live(tq), S.uses(S.erase.if(S.q.live(tq), S.erase(ta)), j)), S.uses(tb, j), S.uses(S.erase(tb), j), if.uses(S.q.live(tq), ta, j, ue(ta, j)), ue(tb, j))
    case S.Prj{+ta}:
      ue(ta, j)
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, +ta, +tb}:
      Us.c.add(S.uses(ta, j), S.uses(S.erase(ta), j), S.uses(tb, j), S.uses(S.erase(tb), j), ue(ta, j), ue(tb, j))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, tb, +tc}:
      Us.c.add(S.uses(ta, j), S.uses(S.erase(ta), j), S.uses(tc, j), S.uses(S.erase(tc), j), ue(ta, j), ue(tc, j))

def if.aff(l: Bool, -v: S.Tm, ih: {S.affine(v) == S.affine(S.erase(v)) : Bool}) -> {Bool.or(Bool.not(l), S.affine(v)) == Bool.or(Bool.not(l), S.affine(S.erase.if(l, S.erase(v)))) : Bool}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

def arg.aff(l: Bool, -x: S.Tm, ih: {S.affine(x) == S.affine(S.erase(x)) : Bool}) -> {Bool.or(Bool.not(l), S.affine(x)) == Bool.or(Bool.not(l), S.affine(S.erase.arg(l, S.erase(x), S.erase.dead(x)))) : Bool}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

# The erasure is as affine as the term.
def ae(+t: S.Tm) -> {S.affine(t) == S.affine(S.erase(t)) : Bool}:
  match t:
    case S.Var{i}:
      {==}
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, tb}:
      ae(ta)
    case S.Let{+tq, +ta, +tb}:
      K.c.and(S.q.allows(tq, S.uses(tb, 0n)), S.q.allows(tq, S.uses(S.erase(tb), 0n)), Bool.and(Bool.or(Bool.not(S.q.live(tq)), S.affine(ta)), S.affine(tb)), Bool.and(Bool.or(Bool.not(S.q.live(tq)), S.affine(S.erase.if(S.q.live(tq), S.erase(ta)))), S.affine(S.erase(tb))),
        K.c.allows(tq, S.uses(tb, 0n), S.uses(S.erase(tb), 0n), ue(tb, 0n)),
        K.c.and(Bool.or(Bool.not(S.q.live(tq)), S.affine(ta)), Bool.or(Bool.not(S.q.live(tq)), S.affine(S.erase.if(S.q.live(tq), S.erase(ta)))), S.affine(tb), S.affine(S.erase(tb)), if.aff(S.q.live(tq), ta, ae(ta)), ae(tb)))
    case S.Typ{ta}:
      {==}
    case S.Min{+ta, +tb}:
      K.c.and(S.affine(ta), S.affine(S.erase(ta)), S.affine(tb), S.affine(S.erase(tb)), ae(ta), ae(tb))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{+tq, +ta}:
      K.c.and(S.q.allows(tq, S.uses(ta, 0n)), S.q.allows(tq, S.uses(S.erase(ta), 0n)), S.affine(ta), S.affine(S.erase(ta)), K.c.allows(tq, S.uses(ta, 0n), S.uses(S.erase(ta), 0n), ue(ta, 0n)), ae(ta))
    case S.Ap{+tq, +ta, +tb}:
      K.c.and(S.affine(ta), S.affine(S.erase(ta)), Bool.or(Bool.not(S.q.live(tq)), S.affine(tb)), Bool.or(Bool.not(S.q.live(tq)), S.affine(S.erase.arg(S.q.live(tq), S.erase(tb), S.erase.dead(tb)))), ae(ta), arg.aff(S.q.live(tq), tb, ae(tb)))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{+tq, +ta, +tb}:
      K.c.and(Bool.or(Bool.not(S.q.live(tq)), S.affine(ta)), Bool.or(Bool.not(S.q.live(tq)), S.affine(S.erase.if(S.q.live(tq), S.erase(ta)))), S.affine(tb), S.affine(S.erase(tb)), if.aff(S.q.live(tq), ta, ae(ta)), ae(tb))
    case S.Prj{+ta}:
      ae(ta)
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, +ta, +tb}:
      K.c.and(S.affine(ta), S.affine(S.erase(ta)), S.affine(tb), S.affine(S.erase(tb)), ae(ta), ae(tb))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, tb, +tc}:
      K.c.and(S.affine(ta), S.affine(S.erase(ta)), S.affine(tc), S.affine(S.erase(tc)), ae(ta), ae(tc))

def if.data(l: Bool, -a: S.Tm, ih: {S.data(a) == S.data(S.erase(a)) : Bool}) -> {Bool.or(Bool.not(l), S.data(a)) == Bool.or(Bool.not(l), S.data(S.erase.if(l, S.erase(a)))) : Bool}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

# The erasure is data where the term is.
def de(+t: S.Tm) -> {S.data(t) == S.data(S.erase(t)) : Bool}:
  match t:
    case S.Tup{+tq, +ta, +tb}:
      K.c.and(Bool.or(Bool.not(S.q.live(tq)), S.data(ta)), Bool.or(Bool.not(S.q.live(tq)), S.data(S.erase.if(S.q.live(tq), S.erase(ta)))), S.data(tb), S.data(S.erase(tb)), if.data(S.q.live(tq), ta, de(ta)), de(tb))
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

# The head of a call: a node of a case tree in the erasure where it is in
# the term.
def th(+f: S.Tm) -> {S.takes(S.head(f)) == S.takes(S.head(S.erase(f))) : Bool}:
  match f:
    case S.Ap{tq, +ta, tb}:
      th(ta)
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

def hd.e(+t: S.Tm) -> {S.head(S.erase(t)) == S.erase(S.head(t)) : S.Tm}:
  match t:
    case S.Ap{tq, +ta, tb}:
      hd.e(ta)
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

# Through a substitution
# ----------------------

# A value and its flag: whether it stands, its dead parts forgotten, where
# the erasure runs (else what stands there is nothing: {==}).
type FE is Data:
  FE{+fl: Bool, +x: S.Tm}

# the values; what stands for them in the erasure; the flags
def e1(fe: List<&2, FE>) -> List<&2, S.Tm>:
  match fe:
    case Nil{}:
      []
    case Con{FE{fl, x}, r}:
      x <> e1(r)

def e2(fe: List<&2, FE>) -> List<&2, S.Tm>:
  match fe:
    case Nil{}:
      []
    case Con{FE{fl, x}, r}:
      S.erase.if(fl, S.erase(x)) <> e2(r)

def fls(fe: List<&2, FE>) -> List<&2, Bool>:
  match fe:
    case Nil{}:
      []
    case Con{FE{fl, x}, r}:
      fl <> fls(r)

# a value with no flag is no variable
def nvs(fe: List<&2, FE>) -> Bool:
  match fe:
    case Nil{}:
      True{}
    case Con{FE{fl, x}, r}:
      Bool.and(Bool.or(fl, nv(x)), nvs(r))

# the values under a binder
def lft(fe: List<&2, FE>) -> List<&2, FE>:
  match fe:
    case Nil{}:
      []
    case Con{FE{fl, x}, r}:
      FE{fl, S.shift(x, 0n, 1n)} <> lft(r)

def l1(fe: List<&2, FE>) -> {e1(lft(fe)) == S.sb.lift(e1(fe)) : List<&2, S.Tm>}:
  match fe:
    case Nil{}:
      {==}
    case Con{FE{fl, +x}, +r}:
      U.e.con(S.shift(x, 0n, 1n), S.shift(x, 0n, 1n), e1(lft(r)), S.sb.lift(e1(r)), {==}, l1(r))

def l2(fe: List<&2, FE>) -> {e2(lft(fe)) == S.sb.lift(e2(fe)) : List<&2, S.Tm>}:
  match fe:
    case Nil{}:
      {==}
    case Con{FE{+fl, +x}, +r}:
      U.e.con(S.erase.if(fl, S.erase(S.shift(x, 0n, 1n))), S.shift(S.erase.if(fl, S.erase(x)), 0n, 1n), e2(lft(r)), S.sb.lift(e2(r)),
        Equal.sym(S.Tm, S.shift(S.erase.if(fl, S.erase(x)), 0n, 1n), S.erase.if(fl, S.erase(S.shift(x, 0n, 1n))), if.shift(fl, x, 0n, es(x, 0n))),
        l2(r))

def l3(fe: List<&2, FE>) -> {fls(fe) == fls(lft(fe)) : List<&2, Bool>}:
  match fe:
    case Nil{}:
      {==}
    case Con{FE{+fl, x}, +r}:
      K.c.con(fl, fl, fls(r), fls(lft(r)), {==}, l3(r))

def nvv(b: Bool, -i: Nat) -> {False{} == nv(S.shift.var(b, i, 1n)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def nv.s(x: S.Tm) -> {nv(x) == nv(S.shift(x, 0n, 1n)) : Bool}:
  match x:
    case S.Var{+i}:
      nvv(Nat.is_lt(i, 0n), i)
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

def l4(fe: List<&2, FE>, +e: {nvs(fe) == True{} : Bool}) -> {nvs(lft(fe)) == True{} : Bool}:
  match fe:
    case Nil{}:
      {==}
    case Con{FE{+fl, +x}, +r}:
      Us.and.i(Bool.or(fl, nv(S.shift(x, 0n, 1n))), nvs(lft(r)),
        (%nv.s(x) : {Bool.or(fl, _) == True{} : Bool}; G.and.l(Bool.or(fl, nv(x)), nvs(r), e)),
        l4(r, G.and.r(Bool.or(fl, nv(x)), nvs(r), e)))

# Where a variable runs, its two values agree, their dead parts forgotten.
def a.live(fe: List<&2, FE>, i: Nat, -n: Nat, +e: {Us.wat(fls(fe), i) == True{} : Bool}) -> {S.erase(S.sb.at(e2(fe), i, n)) == S.erase(S.sb.at(e1(fe), i, n)) : S.Tm}:
  match fe i:
    case Nil{} a:
      {==}
    case Con{FE{+fl, +x}, +r} 0n:
      %Equal.sym(Bool, fl, True{}, e) : {S.erase(S.erase.if(_, S.erase(x))) == S.erase(x) : S.Tm}
      idem(x)
    case Con{FE{+fl, +x}, +r} 1n+a:
      a.live(r, a, n, e)

def dd1(fl: Bool, +x: S.Tm, h: {Bool.or(fl, nv(x)) == True{} : Bool}) -> {S.erase.dead(S.erase.if(fl, S.erase(x))) == S.erase.dead(x) : S.Tm}:
  match fl:
    case True{}:
      d.e(x)
    case False{}:
      Equal.sym(S.Tm, S.erase.dead(x), S.Rfl{}, d.rfl(x, h))

# As a dead argument, anywhere: both forgotten, or both the same variable.
def a.dead(fe: List<&2, FE>, i: Nat, -n: Nat, +e: {nvs(fe) == True{} : Bool}) -> {S.erase.dead(S.sb.at(e2(fe), i, n)) == S.erase.dead(S.sb.at(e1(fe), i, n)) : S.Tm}:
  match fe i:
    case Nil{} a:
      {==}
    case Con{FE{+fl, +x}, +r} 0n:
      dd1(fl, x, G.and.l(Bool.or(fl, nv(x)), nvs(r), e))
    case Con{FE{+fl, +x}, +r} 1n+a:
      a.dead(r, a, n, G.and.r(Bool.or(fl, nv(x)), nvs(r), e))

def dsub(x: S.Tm, +fe: List<&2, FE>, -n: Nat, +hn: {nvs(fe) == True{} : Bool}) -> {S.erase.dead(S.sub(S.erase.dead(x), S.Sb{e2(fe), n})) == S.erase.dead(S.sub(x, S.Sb{e1(fe), n})) : S.Tm}:
  match x:
    case S.Var{+i}:
      a.dead(fe, i, n, hn)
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

# quiet under a binder: the binder's own variable has its flag, and the
# values shifted have the flags they had
def hq.up(+f: S.Tm, +fe: List<&2, FE>, +e: {Us.quiet(fls(fe), True{}, f, 1n) == True{} : Bool}) -> {Us.quiet(fls(FE{True{}, S.Var{0n}} <> lft(fe)), True{}, f, 0n) == True{} : Bool}:
  %l3(fe) : {Us.quiet(_, True{}, f, 1n) == True{} : Bool}
  e

def subl.up(-f: S.Tm, +fe: List<&2, FE>, -n: Nat, ih: {S.erase(S.sub(S.erase(f), S.Sb{S.Var{0n} <> e2(lft(fe)), 1n+n})) == S.erase(S.sub(f, S.Sb{S.Var{0n} <> e1(lft(fe)), 1n+n})) : S.Tm}) -> {S.erase(S.sub(S.erase(f), S.Sb{S.Var{0n} <> S.sb.lift(e2(fe)), 1n+n})) == S.erase(S.sub(f, S.Sb{S.Var{0n} <> S.sb.lift(e1(fe)), 1n+n})) : S.Tm}:
  %l2(fe) : {S.erase(S.sub(S.erase(f), S.Sb{S.Var{0n} <> _, 1n+n})) == S.erase(S.sub(f, S.Sb{S.Var{0n} <> S.sb.lift(e1(fe)), 1n+n})) : S.Tm}
  %l1(fe) : {S.erase(S.sub(S.erase(f), S.Sb{S.Var{0n} <> e2(lft(fe)), 1n+n})) == S.erase(S.sub(f, S.Sb{S.Var{0n} <> _, 1n+n})) : S.Tm}
  ih

# A term and its erasure, under values that agree where their variables
# run, agree once their dead parts are forgotten.
def subl(+u: S.Tm, +fe: List<&2, FE>, -n: Nat, +hq: {Us.quiet(fls(fe), True{}, u, 0n) == True{} : Bool}, +hn: {nvs(fe) == True{} : Bool}) -> {S.erase(S.sub(S.erase(u), S.Sb{e2(fe), n})) == S.erase(S.sub(u, S.Sb{e1(fe), n})) : S.Tm}:
  match u:
    case S.Var{+i}:
      a.live(fe, i, n, Us.q.var(i, fls(fe), hq))
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, +tb}:
      T.e1(u => S.Ann{u, S.Rfl{}}, S.erase(S.sub(S.erase(ta), S.Sb{e2(fe), n})), S.erase(S.sub(ta, S.Sb{e1(fe), n})), subl(ta, fe, n, Us.q.ann(fls(fe), ta, tb, 0n, hq), hn))
    case S.Let{S.Q0{}, +ta, +tb}:
      T.e1(u => S.Let{S.Q0{}, S.Rfl{}, u}, S.erase(S.sub(S.erase(tb), S.Sb{S.Var{0n} <> S.sb.lift(e2(fe)), 1n+n})), S.erase(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(e1(fe)), 1n+n})), subl.up(tb, fe, n, subl(tb, FE{True{}, S.Var{0n}} <> lft(fe), 1n+n, hq.up(tb, fe, Us.q.let.r(fls(fe), S.Q0{}, ta, tb, 0n, hq)), l4(fe, hn))))
    case S.Let{S.Q1{}, +ta, +tb}:
      T.e2(u => w => S.Let{S.Q1{}, u, w}, S.erase(S.sub(S.erase(ta), S.Sb{e2(fe), n})), S.erase(S.sub(ta, S.Sb{e1(fe), n})), S.erase(S.sub(S.erase(tb), S.Sb{S.Var{0n} <> S.sb.lift(e2(fe)), 1n+n})), S.erase(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(e1(fe)), 1n+n})), subl(ta, fe, n, Us.q.let.l(fls(fe), S.Q1{}, ta, tb, 0n, hq), hn), subl.up(tb, fe, n, subl(tb, FE{True{}, S.Var{0n}} <> lft(fe), 1n+n, hq.up(tb, fe, Us.q.let.r(fls(fe), S.Q1{}, ta, tb, 0n, hq)), l4(fe, hn))))
    case S.Let{S.Q2{}, +ta, +tb}:
      T.e2(u => w => S.Let{S.Q2{}, u, w}, S.erase(S.sub(S.erase(ta), S.Sb{e2(fe), n})), S.erase(S.sub(ta, S.Sb{e1(fe), n})), S.erase(S.sub(S.erase(tb), S.Sb{S.Var{0n} <> S.sb.lift(e2(fe)), 1n+n})), S.erase(S.sub(tb, S.Sb{S.Var{0n} <> S.sb.lift(e1(fe)), 1n+n})), subl(ta, fe, n, Us.q.let.l(fls(fe), S.Q2{}, ta, tb, 0n, hq), hn), subl.up(tb, fe, n, subl(tb, FE{True{}, S.Var{0n}} <> lft(fe), 1n+n, hq.up(tb, fe, Us.q.let.r(fls(fe), S.Q2{}, ta, tb, 0n, hq)), l4(fe, hn))))
    case S.Typ{ta}:
      {==}
    case S.Min{+ta, +tb}:
      T.e2(u => w => S.Min{u, w}, S.erase(S.sub(S.erase(ta), S.Sb{e2(fe), n})), S.erase(S.sub(ta, S.Sb{e1(fe), n})), S.erase(S.sub(S.erase(tb), S.Sb{e2(fe), n})), S.erase(S.sub(tb, S.Sb{e1(fe), n})), subl(ta, fe, n, Us.q.min.l(fls(fe), ta, tb, 0n, hq), hn), subl(tb, fe, n, Us.q.min.r(fls(fe), ta, tb, 0n, hq), hn))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{+tq, +ta}:
      T.e1(u => S.Lam{tq, u}, S.erase(S.sub(S.erase(ta), S.Sb{S.Var{0n} <> S.sb.lift(e2(fe)), 1n+n})), S.erase(S.sub(ta, S.Sb{S.Var{0n} <> S.sb.lift(e1(fe)), 1n+n})), subl.up(ta, fe, n, subl(ta, FE{True{}, S.Var{0n}} <> lft(fe), 1n+n, hq.up(ta, fe, Us.q.lam(fls(fe), tq, ta, 0n, hq)), l4(fe, hn))))
    case S.Ap{S.Q0{}, +ta, +tb}:
      T.e2(u => w => S.Ap{S.Q0{}, u, w}, S.erase(S.sub(S.erase(ta), S.Sb{e2(fe), n})), S.erase(S.sub(ta, S.Sb{e1(fe), n})), S.erase.dead(S.sub(S.erase.dead(tb), S.Sb{e2(fe), n})), S.erase.dead(S.sub(tb, S.Sb{e1(fe), n})), subl(ta, fe, n, Us.q.ap.l(fls(fe), S.Q0{}, ta, tb, 0n, hq), hn), dsub(tb, fe, n, hn))
    case S.Ap{S.Q1{}, +ta, +tb}:
      T.e2(u => w => S.Ap{S.Q1{}, u, w}, S.erase(S.sub(S.erase(ta), S.Sb{e2(fe), n})), S.erase(S.sub(ta, S.Sb{e1(fe), n})), S.erase(S.sub(S.erase(tb), S.Sb{e2(fe), n})), S.erase(S.sub(tb, S.Sb{e1(fe), n})), subl(ta, fe, n, Us.q.ap.l(fls(fe), S.Q1{}, ta, tb, 0n, hq), hn), subl(tb, fe, n, Us.q.ap.r(fls(fe), S.Q1{}, ta, tb, 0n, hq), hn))
    case S.Ap{S.Q2{}, +ta, +tb}:
      T.e2(u => w => S.Ap{S.Q2{}, u, w}, S.erase(S.sub(S.erase(ta), S.Sb{e2(fe), n})), S.erase(S.sub(ta, S.Sb{e1(fe), n})), S.erase(S.sub(S.erase(tb), S.Sb{e2(fe), n})), S.erase(S.sub(tb, S.Sb{e1(fe), n})), subl(ta, fe, n, Us.q.ap.l(fls(fe), S.Q2{}, ta, tb, 0n, hq), hn), subl(tb, fe, n, Us.q.ap.r(fls(fe), S.Q2{}, ta, tb, 0n, hq), hn))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{S.Q0{}, +ta, +tb}:
      T.e1(u => S.Tup{S.Q0{}, S.Rfl{}, u}, S.erase(S.sub(S.erase(tb), S.Sb{e2(fe), n})), S.erase(S.sub(tb, S.Sb{e1(fe), n})), subl(tb, fe, n, Us.q.tup.r(fls(fe), S.Q0{}, ta, tb, 0n, hq), hn))
    case S.Tup{S.Q1{}, +ta, +tb}:
      T.e2(u => w => S.Tup{S.Q1{}, u, w}, S.erase(S.sub(S.erase(ta), S.Sb{e2(fe), n})), S.erase(S.sub(ta, S.Sb{e1(fe), n})), S.erase(S.sub(S.erase(tb), S.Sb{e2(fe), n})), S.erase(S.sub(tb, S.Sb{e1(fe), n})), subl(ta, fe, n, Us.q.tup.l(fls(fe), S.Q1{}, ta, tb, 0n, hq), hn), subl(tb, fe, n, Us.q.tup.r(fls(fe), S.Q1{}, ta, tb, 0n, hq), hn))
    case S.Tup{S.Q2{}, +ta, +tb}:
      T.e2(u => w => S.Tup{S.Q2{}, u, w}, S.erase(S.sub(S.erase(ta), S.Sb{e2(fe), n})), S.erase(S.sub(ta, S.Sb{e1(fe), n})), S.erase(S.sub(S.erase(tb), S.Sb{e2(fe), n})), S.erase(S.sub(tb, S.Sb{e1(fe), n})), subl(ta, fe, n, Us.q.tup.l(fls(fe), S.Q2{}, ta, tb, 0n, hq), hn), subl(tb, fe, n, Us.q.tup.r(fls(fe), S.Q2{}, ta, tb, 0n, hq), hn))
    case S.Prj{+ta}:
      T.e1(u => S.Prj{u}, S.erase(S.sub(S.erase(ta), S.Sb{e2(fe), n})), S.erase(S.sub(ta, S.Sb{e1(fe), n})), subl(ta, fe, n, Us.q.prj(fls(fe), ta, 0n, hq), hn))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{+tk, +ta, +tb}:
      T.e2(u => w => S.Mat{tk, u, w}, S.erase(S.sub(S.erase(ta), S.Sb{e2(fe), n})), S.erase(S.sub(ta, S.Sb{e1(fe), n})), S.erase(S.sub(S.erase(tb), S.Sb{e2(fe), n})), S.erase(S.sub(tb, S.Sb{e1(fe), n})), subl(ta, fe, n, Us.q.mat.l(fls(fe), tk, ta, tb, 0n, hq), hn), subl(tb, fe, n, Us.q.mat.r(fls(fe), tk, ta, tb, 0n, hq), hn))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, +tb, +tc}:
      T.e2(u => w => S.Rwt{u, S.Rfl{}, w}, S.erase(S.sub(S.erase(ta), S.Sb{e2(fe), n})), S.erase(S.sub(ta, S.Sb{e1(fe), n})), S.erase(S.sub(S.erase(tc), S.Sb{e2(fe), n})), S.erase(S.sub(tc, S.Sb{e1(fe), n})), subl(ta, fe, n, Us.q.rwt.l(fls(fe), ta, tb, tc, 0n, hq), hn), subl(tc, fe, n, Us.q.rwt.r(fls(fe), ta, tb, tc, 0n, hq), hn))

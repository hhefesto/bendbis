import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Shift.bend as H
import ./Sub.bend as U

# The live uses of a variable (S.uses), under a shift and under a
# substitution. A shift at c leaves no use of c (gone) and takes the uses
# of j to those of where j goes (same); a substitution under d binders
# leaves the uses of the d variables they bind as they were (us), for what
# it puts in was shifted past them. A lemma is read {plain == composed}.

# Small facts
# -----------

def no(-X: Type, e: {False{} == True{} : Bool}) -> X:
  Empty.absurd(X, (%e : G.So(Bool.not(_)); Unit{}))

def clash(-X: Type, -b: Bool, e1: {b == True{} : Bool}, e2: {b == False{} : Bool}) -> X:
  no(X, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, e2), e1))

def IsSuc(n: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+p:
      Unit

def suc.no(-X: Type, -n: Nat, e: {1n+n == 0n : Nat}) -> X:
  Empty.absurd(X, (%e : IsSuc(_); Unit{}))

# a sum that is zero: both parts are
def add.zl(a: Nat, -b: Nat, e: {Nat.add(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+k:
      suc.no({1n+k == 0n : Nat}, Nat.add(k, b), e)

def add.zr(a: Nat, -b: Nat, e: {Nat.add(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  match a:
    case 0n:
      e
    case 1n+k:
      suc.no({b == 0n : Nat}, Nat.add(k, b), e)

def c.add(-a: Nat, -b: Nat, -c: Nat, -d: Nat, e: {a == b : Nat}, f: {c == d : Nat}) -> {Nat.add(a, c) == Nat.add(b, d) : Nat}:
  %e : {Nat.add(a, c) == Nat.add(_, d) : Nat}
  %f : {Nat.add(a, c) == Nat.add(a, _) : Nat}
  {==}

def c.uif(-l: Bool, -a: Nat, -b: Nat, e: {a == b : Nat}) -> {S.uses.if(l, a) == S.uses.if(l, b) : Nat}:
  %e : {S.uses.if(l, a) == S.uses.if(l, _) : Nat}
  {==}

def uz1(l: Bool) -> {0n == Nat.add(S.uses.if(l, 0n), 0n) : Nat}:
  match l:
    case True{}:
      {==}
    case False{}:
      {==}

def uz2(l: Bool) -> {0n == Nat.add(0n, S.uses.if(l, 0n)) : Nat}:
  match l:
    case True{}:
      {==}
    case False{}:
      {==}

# Under a shift
# -------------

# no variable goes to c
def gone.v(+c: Nat, +i: Nat) -> {False{} == Nat.is_eq(c, H.sh(c, i, 1n)) : Bool}:
  match c i:
    case 0n j:
      %N.add1r(j) : {False{} == Nat.is_eq(0n, _) : Bool}
      {==}
    case 1n+d 0n:
      {==}
    case 1n+d 1n+j:
      gone.v(d, j)

# and two go to one only if they are one
def sh.eq(+c: Nat, +j: Nat, +i: Nat) -> {Nat.is_eq(j, i) == Nat.is_eq(H.sh(c, j, 1n), H.sh(c, i, 1n)) : Bool}:
  match c j i:
    case 0n a b:
      %N.add1r(a) : {Nat.is_eq(a, b) == Nat.is_eq(_, Nat.add(b, 1n)) : Bool}
      %N.add1r(b) : {Nat.is_eq(a, b) == Nat.is_eq(1n+a, _) : Bool}
      {==}
    case 1n+d 0n 0n:
      {==}
    case 1n+d 0n 1n+b:
      {==}
    case 1n+d 1n+a 0n:
      {==}
    case 1n+d 1n+a 1n+b:
      sh.eq(d, a, b)

# A shift at c leaves no use of c.
def gone(+y: S.Tm, +c: Nat) -> {0n == S.uses(S.shift(y, c, 1n), c) : Nat}:
  match y:
    case S.Var{i}:
      %H.vsh(c, i, 1n) : {0n == S.uses(_, c) : Nat}
      %gone.v(c, i) : {0n == S.uses.var(_) : Nat}
      {==}
    case S.Ref{tk}:
      {==}
    case S.Ann{ta, tb}:
      gone(ta, c)
    case S.Let{tq, ta, tb}:
      Equal.trans(Nat, 0n, Nat.add(S.uses.if(S.q.live(tq), 0n), 0n), Nat.add(S.uses.if(S.q.live(tq), S.uses(S.shift(ta, c, 1n), c)), S.uses(S.shift(tb, 1n+c, 1n), 1n+c)), uz1(S.q.live(tq)), c.add(S.uses.if(S.q.live(tq), 0n), S.uses.if(S.q.live(tq), S.uses(S.shift(ta, c, 1n), c)), 0n, S.uses(S.shift(tb, 1n+c, 1n), 1n+c), c.uif(S.q.live(tq), 0n, S.uses(S.shift(ta, c, 1n), c), gone(ta, c)), gone(tb, 1n+c)))
    case S.Typ{ta}:
      {==}
    case S.Min{ta, tb}:
      c.add(0n, S.uses(S.shift(ta, c, 1n), c), 0n, S.uses(S.shift(tb, c, 1n), c), gone(ta, c), gone(tb, c))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{tq, ta}:
      gone(ta, 1n+c)
    case S.Ap{tq, ta, tb}:
      Equal.trans(Nat, 0n, Nat.add(0n, S.uses.if(S.q.live(tq), 0n)), Nat.add(S.uses(S.shift(ta, c, 1n), c), S.uses.if(S.q.live(tq), S.uses(S.shift(tb, c, 1n), c))), uz2(S.q.live(tq)), c.add(0n, S.uses(S.shift(ta, c, 1n), c), S.uses.if(S.q.live(tq), 0n), S.uses.if(S.q.live(tq), S.uses(S.shift(tb, c, 1n), c)), gone(ta, c), c.uif(S.q.live(tq), 0n, S.uses(S.shift(tb, c, 1n), c), gone(tb, c))))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{tq, ta, tb}:
      Equal.trans(Nat, 0n, Nat.add(S.uses.if(S.q.live(tq), 0n), 0n), Nat.add(S.uses.if(S.q.live(tq), S.uses(S.shift(ta, c, 1n), c)), S.uses(S.shift(tb, c, 1n), c)), uz1(S.q.live(tq)), c.add(S.uses.if(S.q.live(tq), 0n), S.uses.if(S.q.live(tq), S.uses(S.shift(ta, c, 1n), c)), 0n, S.uses(S.shift(tb, c, 1n), c), c.uif(S.q.live(tq), 0n, S.uses(S.shift(ta, c, 1n), c), gone(ta, c)), gone(tb, c)))
    case S.Prj{ta}:
      gone(ta, c)
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, ta, tb}:
      c.add(0n, S.uses(S.shift(ta, c, 1n), c), 0n, S.uses(S.shift(tb, c, 1n), c), gone(ta, c), gone(tb, c))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{ta, tb, tc}:
      c.add(0n, S.uses(S.shift(ta, c, 1n), c), 0n, S.uses(S.shift(tc, c, 1n), c), gone(ta, c), gone(tc, c))

# The uses of j are those of where it goes.
def same(+y: S.Tm, +c: Nat, +j: Nat) -> {S.uses(y, j) == S.uses(S.shift(y, c, 1n), H.sh(c, j, 1n)) : Nat}:
  match y:
    case S.Var{i}:
      %H.vsh(c, i, 1n) : {S.uses.var(Nat.is_eq(j, i)) == S.uses(_, H.sh(c, j, 1n)) : Nat}
      %sh.eq(c, j, i) : {S.uses.var(Nat.is_eq(j, i)) == S.uses.var(_) : Nat}
      {==}
    case S.Ref{tk}:
      {==}
    case S.Ann{ta, tb}:
      same(ta, c, j)
    case S.Let{tq, ta, tb}:
      c.add(S.uses.if(S.q.live(tq), S.uses(ta, j)), S.uses.if(S.q.live(tq), S.uses(S.shift(ta, c, 1n), H.sh(c, j, 1n))), S.uses(tb, 1n+j), S.uses(S.shift(tb, 1n+c, 1n), H.sh(1n+c, 1n+j, 1n)), c.uif(S.q.live(tq), S.uses(ta, j), S.uses(S.shift(ta, c, 1n), H.sh(c, j, 1n)), same(ta, c, j)), same(tb, 1n+c, 1n+j))
    case S.Typ{ta}:
      {==}
    case S.Min{ta, tb}:
      c.add(S.uses(ta, j), S.uses(S.shift(ta, c, 1n), H.sh(c, j, 1n)), S.uses(tb, j), S.uses(S.shift(tb, c, 1n), H.sh(c, j, 1n)), same(ta, c, j), same(tb, c, j))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{tq, ta}:
      same(ta, 1n+c, 1n+j)
    case S.Ap{tq, ta, tb}:
      c.add(S.uses(ta, j), S.uses(S.shift(ta, c, 1n), H.sh(c, j, 1n)), S.uses.if(S.q.live(tq), S.uses(tb, j)), S.uses.if(S.q.live(tq), S.uses(S.shift(tb, c, 1n), H.sh(c, j, 1n))), same(ta, c, j), c.uif(S.q.live(tq), S.uses(tb, j), S.uses(S.shift(tb, c, 1n), H.sh(c, j, 1n)), same(tb, c, j)))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{tq, ta, tb}:
      c.add(S.uses.if(S.q.live(tq), S.uses(ta, j)), S.uses.if(S.q.live(tq), S.uses(S.shift(ta, c, 1n), H.sh(c, j, 1n))), S.uses(tb, j), S.uses(S.shift(tb, c, 1n), H.sh(c, j, 1n)), c.uif(S.q.live(tq), S.uses(ta, j), S.uses(S.shift(ta, c, 1n), H.sh(c, j, 1n)), same(ta, c, j)), same(tb, c, j))
    case S.Prj{ta}:
      same(ta, c, j)
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, ta, tb}:
      c.add(S.uses(ta, j), S.uses(S.shift(ta, c, 1n), H.sh(c, j, 1n)), S.uses(tb, j), S.uses(S.shift(tb, c, 1n), H.sh(c, j, 1n)), same(ta, c, j), same(tb, c, j))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{ta, tb, tc}:
      c.add(S.uses(ta, j), S.uses(S.shift(ta, c, 1n), H.sh(c, j, 1n)), S.uses(tc, j), S.uses(S.shift(tc, c, 1n), H.sh(c, j, 1n)), same(ta, c, j), same(tc, c, j))

# From 0: j goes to the next.
def same0(+y: S.Tm, +j: Nat) -> {S.uses(y, j) == S.uses(S.shift(y, 0n, 1n), 1n+j) : Nat}:
  %N.add1(j) : {S.uses(y, j) == S.uses(S.shift(y, 0n, 1n), _) : Nat}
  same(y, 0n, j)

# Under a substitution
# --------------------

# What a substitution under d binders gives for variable i uses j, one of
# the d, only where i is j.
def us.v(+d: Nat, +i: Nat, +s: S.Sb, +j: Nat, hj: {Nat.is_lt(j, d) == True{} : Bool}) -> {S.uses.var(Nat.is_eq(j, i)) == S.uses(S.sb.look(U.ups(d, s), i), j) : Nat}:
  match d i j:
    case 0n a b:
      clash({S.uses.var(Nat.is_eq(b, a)) == S.uses(S.sb.look(s, a), b) : Nat}, Nat.is_lt(b, 0n), hj, N.lt0(b))
    case 1n+e 0n b:
      %U.up.zr(U.ups(e, s)) : {S.uses.var(Nat.is_eq(b, 0n)) == S.uses(_, b) : Nat}
      {==}
    case 1n+e 1n+a 0n:
      %Equal.sym(S.Tm, S.sb.look(S.sb.up(U.ups(e, s)), 1n+a), S.shift(S.sb.look(U.ups(e, s), a), 0n, 1n), U.up.s(U.ups(e, s), a)) : {0n == S.uses(_, 0n) : Nat}
      gone(S.sb.look(U.ups(e, s), a), 0n)
    case 1n+e 1n+a 1n+b:
      %Equal.sym(S.Tm, S.sb.look(S.sb.up(U.ups(e, s)), 1n+a), S.shift(S.sb.look(U.ups(e, s), a), 0n, 1n), U.up.s(U.ups(e, s), a)) : {S.uses.var(Nat.is_eq(b, a)) == S.uses(_, 1n+b) : Nat}
      Equal.trans(Nat, S.uses.var(Nat.is_eq(b, a)), S.uses(S.sb.look(U.ups(e, s), a), b), S.uses(S.shift(S.sb.look(U.ups(e, s), a), 0n, 1n), 1n+b),
        us.v(e, a, s, b, hj),
        same0(S.sb.look(U.ups(e, s), a), b))

# A substitution under d binders leaves the uses of the d as they were.
def us(+u: S.Tm, +d: Nat, +s: S.Sb, +j: Nat, +hj: {Nat.is_lt(j, d) == True{} : Bool}) -> {S.uses(u, j) == S.uses(S.sub(u, U.ups(d, s)), j) : Nat}:
  match u:
    case S.Var{i}:
      us.v(d, i, s, j, hj)
    case S.Ref{tk}:
      {==}
    case S.Ann{ta, tb}:
      us(ta, d, s, j, hj)
    case S.Let{tq, ta, tb}:
      c.add(S.uses.if(S.q.live(tq), S.uses(ta, j)), S.uses.if(S.q.live(tq), S.uses(S.sub(ta, U.ups(d, s)), j)), S.uses(tb, 1n+j), S.uses(S.sub(tb, U.ups(1n+d, s)), 1n+j), c.uif(S.q.live(tq), S.uses(ta, j), S.uses(S.sub(ta, U.ups(d, s)), j), us(ta, d, s, j, hj)), us(tb, 1n+d, s, 1n+j, hj))
    case S.Typ{ta}:
      {==}
    case S.Min{ta, tb}:
      c.add(S.uses(ta, j), S.uses(S.sub(ta, U.ups(d, s)), j), S.uses(tb, j), S.uses(S.sub(tb, U.ups(d, s)), j), us(ta, d, s, j, hj), us(tb, d, s, j, hj))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{tq, ta}:
      us(ta, 1n+d, s, 1n+j, hj)
    case S.Ap{tq, ta, tb}:
      c.add(S.uses(ta, j), S.uses(S.sub(ta, U.ups(d, s)), j), S.uses.if(S.q.live(tq), S.uses(tb, j)), S.uses.if(S.q.live(tq), S.uses(S.sub(tb, U.ups(d, s)), j)), us(ta, d, s, j, hj), c.uif(S.q.live(tq), S.uses(tb, j), S.uses(S.sub(tb, U.ups(d, s)), j), us(tb, d, s, j, hj)))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{tq, ta, tb}:
      c.add(S.uses.if(S.q.live(tq), S.uses(ta, j)), S.uses.if(S.q.live(tq), S.uses(S.sub(ta, U.ups(d, s)), j)), S.uses(tb, j), S.uses(S.sub(tb, U.ups(d, s)), j), c.uif(S.q.live(tq), S.uses(ta, j), S.uses(S.sub(ta, U.ups(d, s)), j), us(ta, d, s, j, hj)), us(tb, d, s, j, hj))
    case S.Prj{ta}:
      us(ta, d, s, j, hj)
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, ta, tb}:
      c.add(S.uses(ta, j), S.uses(S.sub(ta, U.ups(d, s)), j), S.uses(tb, j), S.uses(S.sub(tb, U.ups(d, s)), j), us(ta, d, s, j, hj), us(tb, d, s, j, hj))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{ta, tb, tc}:
      c.add(S.uses(ta, j), S.uses(S.sub(ta, U.ups(d, s)), j), S.uses(tc, j), S.uses(S.sub(tc, U.ups(d, s)), j), us(ta, d, s, j, hj), us(tc, d, s, j, hj))

# Quiet
# -----

# The uses of j in t, where they count.
def cu(l: Bool, t: S.Tm, j: Nat) -> Nat:
  S.uses.if(l, S.uses(t, j))

# The variables from j on, one for each of ws, are quiet in t: each has
# its w, or no live use. (In a substitution's values, w says the value may
# stand where the variable runs.)
def quiet(ws: List<&2, Bool>, +l: Bool, +t: S.Tm, +j: Nat) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{w, r}:
      Bool.and(Bool.or(w, Nat.is_eq(cu(l, t, j), 0n)), quiet(r, l, t, 1n+j))

# the w of variable i: true past the list
def wat(ws: List<&2, Bool>, i: Nat) -> Bool:
  match ws i:
    case Nil{} j:
      True{}
    case Con{w, r} 0n:
      w
    case Con{w, r} 1n+j:
      wat(r, j)

def and.i(a: Bool, -b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      eb
    case False{}:
      ea

def or.f(w: Bool, e: {Bool.or(w, False{}) == True{} : Bool}) -> {w == True{} : Bool}:
  match w:
    case True{}:
      {==}
    case False{}:
      e

def or.l(a: Bool, -b: Bool, e: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      no({Bool.or(False{}, b) == True{} : Bool}, e)

def or.r(a: Bool, -b: Bool, e: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

# w, or a sum is zero: then w, or its part is
def orz.l(w: Bool, a: Nat, -b: Nat, e: {Bool.or(w, Nat.is_eq(Nat.add(a, b), 0n)) == True{} : Bool}) -> {Bool.or(w, Nat.is_eq(a, 0n)) == True{} : Bool}:
  match w a:
    case True{} k:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n+k:
      e

def orz.r(w: Bool, a: Nat, -b: Nat, e: {Bool.or(w, Nat.is_eq(Nat.add(a, b), 0n)) == True{} : Bool}) -> {Bool.or(w, Nat.is_eq(b, 0n)) == True{} : Bool}:
  match w a:
    case True{} k:
      {==}
    case False{} 0n:
      e
    case False{} 1n+k:
      no({Bool.or(False{}, Nat.is_eq(b, 0n)) == True{} : Bool}, e)

def eq.add0(i: Nat) -> {Nat.is_eq(Nat.add(i, 0n), i) == True{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      eq.add0(p)

# what quiet says of variable i
def q.at(ws: List<&2, Bool>, +i: Nat, +l: Bool, +t: S.Tm, +j: Nat, +e: {quiet(ws, l, t, j) == True{} : Bool}) -> {Bool.or(wat(ws, i), Nat.is_eq(cu(l, t, Nat.add(i, j)), 0n)) == True{} : Bool}:
  match ws i:
    case Nil{} a:
      {==}
    case Con{+w, +r} 0n:
      G.and.l(Bool.or(w, Nat.is_eq(cu(l, t, j), 0n)), quiet(r, l, t, 1n+j), e)
    case Con{+w, +r} 1n+a:
      %N.add.suc(a, j) : {Bool.or(wat(r, a), Nat.is_eq(cu(l, t, _), 0n)) == True{} : Bool}
      q.at(r, a, l, t, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(l, t, j), 0n)), quiet(r, l, t, 1n+j), e))

# A variable is used where it stands: so it has its w.
def q.var(+i: Nat, +ws: List<&2, Bool>, +e: {quiet(ws, True{}, S.Var{i}, 0n) == True{} : Bool}) -> {wat(ws, i) == True{} : Bool}:
  or.f(wat(ws, i), (%eq.add0(i) : {Bool.or(wat(ws, i), Nat.is_eq(S.uses.var(_), 0n)) == True{} : Bool}; q.at(ws, i, True{}, S.Var{i}, 0n, e)))

# Quiet in a term is quiet in its parts: one lemma a part.

def q.ann(ws: List<&2, Bool>, +a: S.Tm, +b: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Ann{a, b}, j) == True{} : Bool}) -> {quiet(ws, True{}, a, j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(True{}, a, j), 0n)), quiet(r, True{}, a, 1n+j),
        G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Ann{a, b}, j), 0n)), quiet(r, True{}, S.Ann{a, b}, 1n+j), e),
        q.ann(r, a, b, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Ann{a, b}, j), 0n)), quiet(r, True{}, S.Ann{a, b}, 1n+j), e)))

def q.lam(ws: List<&2, Bool>, +q: S.Q, +a: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Lam{q, a}, j) == True{} : Bool}) -> {quiet(ws, True{}, a, 1n+j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(True{}, a, 1n+j), 0n)), quiet(r, True{}, a, 1n+1n+j),
        G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Lam{q, a}, j), 0n)), quiet(r, True{}, S.Lam{q, a}, 1n+j), e),
        q.lam(r, q, a, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Lam{q, a}, j), 0n)), quiet(r, True{}, S.Lam{q, a}, 1n+j), e)))

def q.prj(ws: List<&2, Bool>, +a: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Prj{a}, j) == True{} : Bool}) -> {quiet(ws, True{}, a, j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(True{}, a, j), 0n)), quiet(r, True{}, a, 1n+j),
        G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Prj{a}, j), 0n)), quiet(r, True{}, S.Prj{a}, 1n+j), e),
        q.prj(r, a, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Prj{a}, j), 0n)), quiet(r, True{}, S.Prj{a}, 1n+j), e)))

def q.let.l(ws: List<&2, Bool>, +q: S.Q, +a: S.Tm, +b: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Let{q, a, b}, j) == True{} : Bool}) -> {quiet(ws, S.q.live(q), a, j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(S.q.live(q), a, j), 0n)), quiet(r, S.q.live(q), a, 1n+j),
        orz.l(w, S.uses.if(S.q.live(q), S.uses(a, j)), S.uses(b, 1n+j), G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Let{q, a, b}, j), 0n)), quiet(r, True{}, S.Let{q, a, b}, 1n+j), e)),
        q.let.l(r, q, a, b, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Let{q, a, b}, j), 0n)), quiet(r, True{}, S.Let{q, a, b}, 1n+j), e)))

def q.let.r(ws: List<&2, Bool>, +q: S.Q, +a: S.Tm, +b: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Let{q, a, b}, j) == True{} : Bool}) -> {quiet(ws, True{}, b, 1n+j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(True{}, b, 1n+j), 0n)), quiet(r, True{}, b, 1n+1n+j),
        orz.r(w, S.uses.if(S.q.live(q), S.uses(a, j)), S.uses(b, 1n+j), G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Let{q, a, b}, j), 0n)), quiet(r, True{}, S.Let{q, a, b}, 1n+j), e)),
        q.let.r(r, q, a, b, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Let{q, a, b}, j), 0n)), quiet(r, True{}, S.Let{q, a, b}, 1n+j), e)))

def q.min.l(ws: List<&2, Bool>, +a: S.Tm, +b: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Min{a, b}, j) == True{} : Bool}) -> {quiet(ws, True{}, a, j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(True{}, a, j), 0n)), quiet(r, True{}, a, 1n+j),
        orz.l(w, S.uses(a, j), S.uses(b, j), G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Min{a, b}, j), 0n)), quiet(r, True{}, S.Min{a, b}, 1n+j), e)),
        q.min.l(r, a, b, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Min{a, b}, j), 0n)), quiet(r, True{}, S.Min{a, b}, 1n+j), e)))

def q.min.r(ws: List<&2, Bool>, +a: S.Tm, +b: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Min{a, b}, j) == True{} : Bool}) -> {quiet(ws, True{}, b, j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(True{}, b, j), 0n)), quiet(r, True{}, b, 1n+j),
        orz.r(w, S.uses(a, j), S.uses(b, j), G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Min{a, b}, j), 0n)), quiet(r, True{}, S.Min{a, b}, 1n+j), e)),
        q.min.r(r, a, b, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Min{a, b}, j), 0n)), quiet(r, True{}, S.Min{a, b}, 1n+j), e)))

def q.ap.l(ws: List<&2, Bool>, +q: S.Q, +a: S.Tm, +b: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Ap{q, a, b}, j) == True{} : Bool}) -> {quiet(ws, True{}, a, j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(True{}, a, j), 0n)), quiet(r, True{}, a, 1n+j),
        orz.l(w, S.uses(a, j), S.uses.if(S.q.live(q), S.uses(b, j)), G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Ap{q, a, b}, j), 0n)), quiet(r, True{}, S.Ap{q, a, b}, 1n+j), e)),
        q.ap.l(r, q, a, b, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Ap{q, a, b}, j), 0n)), quiet(r, True{}, S.Ap{q, a, b}, 1n+j), e)))

def q.ap.r(ws: List<&2, Bool>, +q: S.Q, +a: S.Tm, +b: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Ap{q, a, b}, j) == True{} : Bool}) -> {quiet(ws, S.q.live(q), b, j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(S.q.live(q), b, j), 0n)), quiet(r, S.q.live(q), b, 1n+j),
        orz.r(w, S.uses(a, j), S.uses.if(S.q.live(q), S.uses(b, j)), G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Ap{q, a, b}, j), 0n)), quiet(r, True{}, S.Ap{q, a, b}, 1n+j), e)),
        q.ap.r(r, q, a, b, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Ap{q, a, b}, j), 0n)), quiet(r, True{}, S.Ap{q, a, b}, 1n+j), e)))

def q.tup.l(ws: List<&2, Bool>, +q: S.Q, +a: S.Tm, +b: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Tup{q, a, b}, j) == True{} : Bool}) -> {quiet(ws, S.q.live(q), a, j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(S.q.live(q), a, j), 0n)), quiet(r, S.q.live(q), a, 1n+j),
        orz.l(w, S.uses.if(S.q.live(q), S.uses(a, j)), S.uses(b, j), G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Tup{q, a, b}, j), 0n)), quiet(r, True{}, S.Tup{q, a, b}, 1n+j), e)),
        q.tup.l(r, q, a, b, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Tup{q, a, b}, j), 0n)), quiet(r, True{}, S.Tup{q, a, b}, 1n+j), e)))

def q.tup.r(ws: List<&2, Bool>, +q: S.Q, +a: S.Tm, +b: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Tup{q, a, b}, j) == True{} : Bool}) -> {quiet(ws, True{}, b, j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(True{}, b, j), 0n)), quiet(r, True{}, b, 1n+j),
        orz.r(w, S.uses.if(S.q.live(q), S.uses(a, j)), S.uses(b, j), G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Tup{q, a, b}, j), 0n)), quiet(r, True{}, S.Tup{q, a, b}, 1n+j), e)),
        q.tup.r(r, q, a, b, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Tup{q, a, b}, j), 0n)), quiet(r, True{}, S.Tup{q, a, b}, 1n+j), e)))

def q.mat.l(ws: List<&2, Bool>, +k: Nat, +a: S.Tm, +b: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Mat{k, a, b}, j) == True{} : Bool}) -> {quiet(ws, True{}, a, j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(True{}, a, j), 0n)), quiet(r, True{}, a, 1n+j),
        orz.l(w, S.uses(a, j), S.uses(b, j), G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Mat{k, a, b}, j), 0n)), quiet(r, True{}, S.Mat{k, a, b}, 1n+j), e)),
        q.mat.l(r, k, a, b, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Mat{k, a, b}, j), 0n)), quiet(r, True{}, S.Mat{k, a, b}, 1n+j), e)))

def q.mat.r(ws: List<&2, Bool>, +k: Nat, +a: S.Tm, +b: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Mat{k, a, b}, j) == True{} : Bool}) -> {quiet(ws, True{}, b, j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(True{}, b, j), 0n)), quiet(r, True{}, b, 1n+j),
        orz.r(w, S.uses(a, j), S.uses(b, j), G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Mat{k, a, b}, j), 0n)), quiet(r, True{}, S.Mat{k, a, b}, 1n+j), e)),
        q.mat.r(r, k, a, b, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Mat{k, a, b}, j), 0n)), quiet(r, True{}, S.Mat{k, a, b}, 1n+j), e)))

def q.rwt.l(ws: List<&2, Bool>, +a: S.Tm, +b: S.Tm, +c: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Rwt{a, b, c}, j) == True{} : Bool}) -> {quiet(ws, True{}, a, j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(True{}, a, j), 0n)), quiet(r, True{}, a, 1n+j),
        orz.l(w, S.uses(a, j), S.uses(c, j), G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Rwt{a, b, c}, j), 0n)), quiet(r, True{}, S.Rwt{a, b, c}, 1n+j), e)),
        q.rwt.l(r, a, b, c, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Rwt{a, b, c}, j), 0n)), quiet(r, True{}, S.Rwt{a, b, c}, 1n+j), e)))

def q.rwt.r(ws: List<&2, Bool>, +a: S.Tm, +b: S.Tm, +c: S.Tm, +j: Nat, +e: {quiet(ws, True{}, S.Rwt{a, b, c}, j) == True{} : Bool}) -> {quiet(ws, True{}, c, j) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu(True{}, c, j), 0n)), quiet(r, True{}, c, 1n+j),
        orz.r(w, S.uses(a, j), S.uses(c, j), G.and.l(Bool.or(w, Nat.is_eq(cu(True{}, S.Rwt{a, b, c}, j), 0n)), quiet(r, True{}, S.Rwt{a, b, c}, 1n+j), e)),
        q.rwt.r(r, a, b, c, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(True{}, S.Rwt{a, b, c}, j), 0n)), quiet(r, True{}, S.Rwt{a, b, c}, 1n+j), e)))

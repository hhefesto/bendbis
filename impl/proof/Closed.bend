import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T

# Closed, as a check: cl(t, d) is true exactly where a shift at d leaves
# t as it is (yes and no, below). So "the body is closed", which a def
# needs to unfold, can be asked of any def.

def cl(t: S.Tm, +d: Nat) -> Bool:
  match t:
    case S.Var{i}:
      Nat.is_lt(i, d)
    case S.Ref{k}:
      True{}
    case S.Ann{x, A}:
      Bool.and(cl(x, d), cl(A, d))
    case S.Let{q, v, f}:
      Bool.and(cl(v, d), cl(f, 1n+d))
    case S.Typ{q}:
      cl(q, d)
    case S.Min{a, b}:
      Bool.and(cl(a, d), cl(b, d))
    case S.All{q, A, B}:
      Bool.and(cl(A, d), cl(B, 1n+d))
    case S.Lam{q, f}:
      cl(f, 1n+d)
    case S.Ap{q, f, x}:
      Bool.and(cl(f, d), cl(x, d))
    case S.Sig{q, A, B}:
      Bool.and(cl(A, d), cl(B, 1n+d))
    case S.Tup{q, a, b}:
      Bool.and(cl(a, d), cl(b, d))
    case S.Prj{h}:
      cl(h, d)
    case S.Enu{ks}:
      True{}
    case S.Lab{k}:
      True{}
    case S.Mat{k, h, m}:
      Bool.and(cl(h, d), cl(m, d))
    case S.Efq{}:
      True{}
    case S.Eql{a, b, A}:
      Bool.and(cl(a, d), Bool.and(cl(b, d), cl(A, d)))
    case S.Rfl{}:
      True{}
    case S.Rwt{e, P, f}:
      Bool.and(cl(e, d), Bool.and(cl(P, 1n+1n+d), cl(f, d)))

def and.i(a: Bool, -b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      eb
    case False{}:
      ea

def yes(+t: S.Tm, +d: Nat, +e: {cl(t, d) == True{} : Bool}) -> {S.shift(t, d, 1n) == t : S.Tm}:
  match t:
    case S.Var{i}:
      %Equal.sym(Bool, Nat.is_lt(i, d), True{}, e) : {S.shift.var(_, i, 1n) == S.Var{i} : S.Tm}
      {==}
    case S.Ref{tk}:
      {==}
    case S.Ann{ta, tb}:
      T.e2(u => w => S.Ann{u, w}, S.shift(ta, d, 1n), ta, S.shift(tb, d, 1n), tb, yes(ta, d, G.and.l(cl(ta, d), cl(tb, d), e)), yes(tb, d, G.and.r(cl(ta, d), cl(tb, d), e)))
    case S.Let{tq, ta, tb}:
      T.e2(u => w => S.Let{tq, u, w}, S.shift(ta, d, 1n), ta, S.shift(tb, 1n+d, 1n), tb, yes(ta, d, G.and.l(cl(ta, d), cl(tb, 1n+d), e)), yes(tb, 1n+d, G.and.r(cl(ta, d), cl(tb, 1n+d), e)))
    case S.Typ{ta}:
      T.e1(u => S.Typ{u}, S.shift(ta, d, 1n), ta, yes(ta, d, e))
    case S.Min{ta, tb}:
      T.e2(u => w => S.Min{u, w}, S.shift(ta, d, 1n), ta, S.shift(tb, d, 1n), tb, yes(ta, d, G.and.l(cl(ta, d), cl(tb, d), e)), yes(tb, d, G.and.r(cl(ta, d), cl(tb, d), e)))
    case S.All{tq, ta, tb}:
      T.e2(u => w => S.All{tq, u, w}, S.shift(ta, d, 1n), ta, S.shift(tb, 1n+d, 1n), tb, yes(ta, d, G.and.l(cl(ta, d), cl(tb, 1n+d), e)), yes(tb, 1n+d, G.and.r(cl(ta, d), cl(tb, 1n+d), e)))
    case S.Lam{tq, ta}:
      T.e1(u => S.Lam{tq, u}, S.shift(ta, 1n+d, 1n), ta, yes(ta, 1n+d, e))
    case S.Ap{tq, ta, tb}:
      T.e2(u => w => S.Ap{tq, u, w}, S.shift(ta, d, 1n), ta, S.shift(tb, d, 1n), tb, yes(ta, d, G.and.l(cl(ta, d), cl(tb, d), e)), yes(tb, d, G.and.r(cl(ta, d), cl(tb, d), e)))
    case S.Sig{tq, ta, tb}:
      T.e2(u => w => S.Sig{tq, u, w}, S.shift(ta, d, 1n), ta, S.shift(tb, 1n+d, 1n), tb, yes(ta, d, G.and.l(cl(ta, d), cl(tb, 1n+d), e)), yes(tb, 1n+d, G.and.r(cl(ta, d), cl(tb, 1n+d), e)))
    case S.Tup{tq, ta, tb}:
      T.e2(u => w => S.Tup{tq, u, w}, S.shift(ta, d, 1n), ta, S.shift(tb, d, 1n), tb, yes(ta, d, G.and.l(cl(ta, d), cl(tb, d), e)), yes(tb, d, G.and.r(cl(ta, d), cl(tb, d), e)))
    case S.Prj{ta}:
      T.e1(u => S.Prj{u}, S.shift(ta, d, 1n), ta, yes(ta, d, e))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, ta, tb}:
      T.e2(u => w => S.Mat{tk, u, w}, S.shift(ta, d, 1n), ta, S.shift(tb, d, 1n), tb, yes(ta, d, G.and.l(cl(ta, d), cl(tb, d), e)), yes(tb, d, G.and.r(cl(ta, d), cl(tb, d), e)))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      T.e3(u => w => z => S.Eql{u, w, z}, S.shift(ta, d, 1n), ta, S.shift(tb, d, 1n), tb, S.shift(tc, d, 1n), tc, yes(ta, d, G.and.l(cl(ta, d), Bool.and(cl(tb, d), cl(tc, d)), e)), yes(tb, d, G.and.l(cl(tb, d), cl(tc, d), G.and.r(cl(ta, d), Bool.and(cl(tb, d), cl(tc, d)), e))), yes(tc, d, G.and.r(cl(tb, d), cl(tc, d), G.and.r(cl(ta, d), Bool.and(cl(tb, d), cl(tc, d)), e))))
    case S.Rfl{}:
      {==}
    case S.Rwt{ta, tb, tc}:
      T.e3(u => w => z => S.Rwt{u, w, z}, S.shift(ta, d, 1n), ta, S.shift(tb, 1n+1n+d, 1n), tb, S.shift(tc, d, 1n), tc, yes(ta, d, G.and.l(cl(ta, d), Bool.and(cl(tb, 1n+1n+d), cl(tc, d)), e)), yes(tb, 1n+1n+d, G.and.l(cl(tb, 1n+1n+d), cl(tc, d), G.and.r(cl(ta, d), Bool.and(cl(tb, 1n+1n+d), cl(tc, d)), e))), yes(tc, d, G.and.r(cl(tb, 1n+1n+d), cl(tc, d), G.and.r(cl(ta, d), Bool.and(cl(tb, 1n+1n+d), cl(tc, d)), e))))

def no.var(b: Bool, +i: Nat, e: {S.shift.var(b, i, 1n) == S.Var{i} : S.Tm}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, N.suc.ne(i, Equal.trans(Nat, 1n+i, Nat.add(i, 1n), i, N.add1r(i), T.var.inj(Nat.add(i, 1n), i, e))))

def no(+t: S.Tm, +d: Nat, +e: {S.shift(t, d, 1n) == t : S.Tm}) -> {cl(t, d) == True{} : Bool}:
  match t:
    case S.Var{i}:
      no.var(Nat.is_lt(i, d), i, e)
    case S.Ref{tk}:
      {==}
    case S.Ann{ta, tb}:
      and.i(cl(ta, d), cl(tb, d), no(ta, d, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Ann{ta, tb}, d, 1n), S.Ann{ta, tb}, e)), no(tb, d, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Ann{ta, tb}, d, 1n), S.Ann{ta, tb}, e)))
    case S.Let{tq, ta, tb}:
      and.i(cl(ta, d), cl(tb, 1n+d), no(ta, d, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Let{tq, ta, tb}, d, 1n), S.Let{tq, ta, tb}, e)), no(tb, 1n+d, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Let{tq, ta, tb}, d, 1n), S.Let{tq, ta, tb}, e)))
    case S.Typ{ta}:
      no(ta, d, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Typ{ta}, d, 1n), S.Typ{ta}, e))
    case S.Min{ta, tb}:
      and.i(cl(ta, d), cl(tb, d), no(ta, d, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Min{ta, tb}, d, 1n), S.Min{ta, tb}, e)), no(tb, d, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Min{ta, tb}, d, 1n), S.Min{ta, tb}, e)))
    case S.All{tq, ta, tb}:
      and.i(cl(ta, d), cl(tb, 1n+d), no(ta, d, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.All{tq, ta, tb}, d, 1n), S.All{tq, ta, tb}, e)), no(tb, 1n+d, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.All{tq, ta, tb}, d, 1n), S.All{tq, ta, tb}, e)))
    case S.Lam{tq, ta}:
      no(ta, 1n+d, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Lam{tq, ta}, d, 1n), S.Lam{tq, ta}, e))
    case S.Ap{tq, ta, tb}:
      and.i(cl(ta, d), cl(tb, d), no(ta, d, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Ap{tq, ta, tb}, d, 1n), S.Ap{tq, ta, tb}, e)), no(tb, d, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Ap{tq, ta, tb}, d, 1n), S.Ap{tq, ta, tb}, e)))
    case S.Sig{tq, ta, tb}:
      and.i(cl(ta, d), cl(tb, 1n+d), no(ta, d, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Sig{tq, ta, tb}, d, 1n), S.Sig{tq, ta, tb}, e)), no(tb, 1n+d, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Sig{tq, ta, tb}, d, 1n), S.Sig{tq, ta, tb}, e)))
    case S.Tup{tq, ta, tb}:
      and.i(cl(ta, d), cl(tb, d), no(ta, d, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Tup{tq, ta, tb}, d, 1n), S.Tup{tq, ta, tb}, e)), no(tb, d, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Tup{tq, ta, tb}, d, 1n), S.Tup{tq, ta, tb}, e)))
    case S.Prj{ta}:
      no(ta, d, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Prj{ta}, d, 1n), S.Prj{ta}, e))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, ta, tb}:
      and.i(cl(ta, d), cl(tb, d), no(ta, d, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Mat{tk, ta, tb}, d, 1n), S.Mat{tk, ta, tb}, e)), no(tb, d, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Mat{tk, ta, tb}, d, 1n), S.Mat{tk, ta, tb}, e)))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      and.i(cl(ta, d), Bool.and(cl(tb, d), cl(tc, d)), no(ta, d, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Eql{ta, tb, tc}, d, 1n), S.Eql{ta, tb, tc}, e)), and.i(cl(tb, d), cl(tc, d), no(tb, d, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Eql{ta, tb, tc}, d, 1n), S.Eql{ta, tb, tc}, e)), no(tc, d, Equal.cong(S.Tm, S.Tm, x => T.c3(x), S.shift(S.Eql{ta, tb, tc}, d, 1n), S.Eql{ta, tb, tc}, e))))
    case S.Rfl{}:
      {==}
    case S.Rwt{ta, tb, tc}:
      and.i(cl(ta, d), Bool.and(cl(tb, 1n+1n+d), cl(tc, d)), no(ta, d, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Rwt{ta, tb, tc}, d, 1n), S.Rwt{ta, tb, tc}, e)), and.i(cl(tb, 1n+1n+d), cl(tc, d), no(tb, 1n+1n+d, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Rwt{ta, tb, tc}, d, 1n), S.Rwt{ta, tb, tc}, e)), no(tc, d, Equal.cong(S.Tm, S.Tm, x => T.c3(x), S.shift(S.Rwt{ta, tb, tc}, d, 1n), S.Rwt{ta, tb, tc}, e))))

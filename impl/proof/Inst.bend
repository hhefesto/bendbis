import Base
import ../../Spec.bend as S
import ./Nat.bend as N
import ./Tm.bend as T
import ./Shift.bend as H
import ./Sub.bend as U

# Instantiation: f with v for its variable 0 (S.inst), against shifts and
# substitutions; a shift as a substitution; and a closed term.

# A shifted term has no variable d: a term put there is never seen. On a
# variable:
def ish.v(+d: Nat, +i: Nat, +w: S.Tm) -> {S.sb.look(U.ups(d, S.Sb{[w], 0n}), H.sh(d, i, 1n)) == S.Var{i} : S.Tm}:
  match d i:
    case 0n j:
      %N.add1r(j) : {S.sb.look(S.Sb{[w], 0n}, _) == S.Var{j} : S.Tm}
      T.e.var(Nat.add(j, 0n), j, N.add0(j))
    case 1n+e 0n:
      U.up.z(U.ups(e, S.Sb{[w], 0n}))
    case 1n+e 1n+j:
      Equal.trans(S.Tm,
        S.sb.look(S.sb.up(U.ups(e, S.Sb{[w], 0n})), 1n+H.sh(e, j, 1n)),
        S.shift(S.sb.look(U.ups(e, S.Sb{[w], 0n}), H.sh(e, j, 1n)), 0n, 1n),
        S.Var{1n+j},
        U.up.s(U.ups(e, S.Sb{[w], 0n}), H.sh(e, j, 1n)),
        Equal.trans(S.Tm,
          S.shift(S.sb.look(U.ups(e, S.Sb{[w], 0n}), H.sh(e, j, 1n)), 0n, 1n),
          S.shift(S.Var{j}, 0n, 1n),
          S.Var{1n+j},
          Equal.cong(S.Tm, S.Tm, x => S.shift(x, 0n, 1n), S.sb.look(U.ups(e, S.Sb{[w], 0n}), H.sh(e, j, 1n)), S.Var{j}, ish.v(e, j, w)),
          H.sv1(j)))

def ish.l(t: S.Tm, +d: Nat, w: S.Tm) -> S.Tm:
  S.sub(S.shift(t, d, 1n), U.ups(d, S.Sb{[w], 0n}))

# and on a term.
def ish(+t: S.Tm, +d: Nat, +w: S.Tm) -> {ish.l(t, d, w) == t : S.Tm}:
  match t:
    case S.Var{i}:
      %H.vsh(d, i, 1n) : {S.sub(_, U.ups(d, S.Sb{[w], 0n})) == S.Var{i} : S.Tm}
      ish.v(d, i, w)
    case S.Ref{tk}:
      {==}
    case S.Ann{ta, tb}:
      T.e2(u => w => S.Ann{u, w}, ish.l(ta, d, w), ta, ish.l(tb, d, w), tb, ish(ta, d, w), ish(tb, d, w))
    case S.Let{tq, ta, tb}:
      T.e2(u => w => S.Let{tq, u, w}, ish.l(ta, d, w), ta, ish.l(tb, 1n+d, w), tb, ish(ta, d, w), ish(tb, 1n+d, w))
    case S.Typ{ta}:
      T.e1(u => S.Typ{u}, ish.l(ta, d, w), ta, ish(ta, d, w))
    case S.Min{ta, tb}:
      T.e2(u => w => S.Min{u, w}, ish.l(ta, d, w), ta, ish.l(tb, d, w), tb, ish(ta, d, w), ish(tb, d, w))
    case S.All{tq, ta, tb}:
      T.e2(u => w => S.All{tq, u, w}, ish.l(ta, d, w), ta, ish.l(tb, 1n+d, w), tb, ish(ta, d, w), ish(tb, 1n+d, w))
    case S.Lam{tq, ta}:
      T.e1(u => S.Lam{tq, u}, ish.l(ta, 1n+d, w), ta, ish(ta, 1n+d, w))
    case S.Ap{tq, ta, tb}:
      T.e2(u => w => S.Ap{tq, u, w}, ish.l(ta, d, w), ta, ish.l(tb, d, w), tb, ish(ta, d, w), ish(tb, d, w))
    case S.Sig{tq, ta, tb}:
      T.e2(u => w => S.Sig{tq, u, w}, ish.l(ta, d, w), ta, ish.l(tb, 1n+d, w), tb, ish(ta, d, w), ish(tb, 1n+d, w))
    case S.Tup{tq, ta, tb}:
      T.e2(u => w => S.Tup{tq, u, w}, ish.l(ta, d, w), ta, ish.l(tb, d, w), tb, ish(ta, d, w), ish(tb, d, w))
    case S.Prj{ta}:
      T.e1(u => S.Prj{u}, ish.l(ta, d, w), ta, ish(ta, d, w))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, ta, tb}:
      T.e2(u => w => S.Mat{tk, u, w}, ish.l(ta, d, w), ta, ish.l(tb, d, w), tb, ish(ta, d, w), ish(tb, d, w))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      T.e3(u => w => z => S.Eql{u, w, z}, ish.l(ta, d, w), ta, ish.l(tb, d, w), tb, ish.l(tc, d, w), tc, ish(ta, d, w), ish(tb, d, w), ish(tc, d, w))
    case S.Rfl{}:
      {==}
    case S.Rwt{ta, tb, tc}:
      T.e3(u => w => z => S.Rwt{u, w, z}, ish.l(ta, d, w), ta, ish.l(tb, 1n+1n+d, w), tb, ish.l(tc, d, w), tc, ish(ta, d, w), ish(tb, 1n+1n+d, w), ish(tc, d, w))

def dropl.nil(m: Nat) -> {[] == U.dropl(m, []) : List<&2, S.Tm>}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      {==}

def cn.z(m: Nat) -> {m == U.cn(m, [], 0n) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      N.cong.suc(p, U.cn(p, [], 0n), cn.z(p))

def cts.inst(us: List<&2, S.Tm>, +m: Nat, +w: S.Tm) -> {us == U.cts(S.sb.lift(us), 1n+m, [w], 0n) : List<&2, S.Tm>}:
  match us:
    case Nil{}:
      dropl.nil(m)
    case Con{+u, r}:
      U.e.con(u, S.sub(S.shift(u, 0n, 1n), S.Sb{[w], 0n}), r, U.cts(S.sb.lift(r), 1n+m, [w], 0n),
        Equal.sym(S.Tm, S.sub(S.shift(u, 0n, 1n), S.Sb{[w], 0n}), u, ish(u, 0n, w)), cts.inst(r, m, w))

# A substitution goes inside an instantiation: under the binder for f,
# as it is for v.
def inst.sub(+f: S.Tm, +v: S.Tm, +s: S.Sb) -> {S.sub(S.inst(f, v), s) == S.inst(S.sub(f, S.sb.up(s)), S.sub(v, s)) : S.Tm}:
  match s:
    case S.Sb{+us, +m}:
      %U.cc(f, 0n, S.Sb{[v], 0n}, S.Sb{us, m}) : {_ == S.sub(S.sub(f, S.Sb{S.Var{0n} <> S.sb.lift(us), 1n+m}), S.Sb{[S.sub(v, S.Sb{us, m})], 0n}) : S.Tm}
      %U.cc(f, 0n, S.Sb{S.Var{0n} <> S.sb.lift(us), 1n+m}, S.Sb{[S.sub(v, S.Sb{us, m})], 0n}) : {S.sub(f, S.Sb{S.sub(v, S.Sb{us, m}) <> us, m}) == _ : S.Tm}
      %cts.inst(us, m, S.sub(v, S.Sb{us, m})) : {S.sub(f, S.Sb{S.sub(v, S.Sb{us, m}) <> us, m}) == S.sub(f, S.Sb{S.sub(v, S.Sb{us, m}) <> _, U.cn(m, [], 0n)}) : S.Tm}
      %cn.z(m) : {S.sub(f, S.Sb{S.sub(v, S.Sb{us, m}) <> us, m}) == S.sub(f, S.Sb{S.sub(v, S.Sb{us, m}) <> us, _}) : S.Tm}
      {==}

# A shift is a substitution: of nothing, one up.
def rs.v(+c: Nat, +i: Nat) -> {S.sb.look(U.ups(c, S.Sb{[], 1n}), i) == S.Var{H.sh(c, i, 1n)} : S.Tm}:
  match c i:
    case 0n j:
      {==}
    case 1n+e 0n:
      U.up.z(U.ups(e, S.Sb{[], 1n}))
    case 1n+e 1n+j:
      Equal.trans(S.Tm,
        S.sb.look(S.sb.up(U.ups(e, S.Sb{[], 1n})), 1n+j),
        S.shift(S.sb.look(U.ups(e, S.Sb{[], 1n}), j), 0n, 1n),
        S.Var{1n+H.sh(e, j, 1n)},
        U.up.s(U.ups(e, S.Sb{[], 1n}), j),
        Equal.trans(S.Tm,
          S.shift(S.sb.look(U.ups(e, S.Sb{[], 1n}), j), 0n, 1n),
          S.shift(S.Var{H.sh(e, j, 1n)}, 0n, 1n),
          S.Var{1n+H.sh(e, j, 1n)},
          Equal.cong(S.Tm, S.Tm, x => S.shift(x, 0n, 1n), S.sb.look(U.ups(e, S.Sb{[], 1n}), j), S.Var{H.sh(e, j, 1n)}, rs.v(e, j)),
          H.sv1(H.sh(e, j, 1n))))

def rs.l(t: S.Tm, +c: Nat) -> S.Tm:
  S.sub(t, U.ups(c, S.Sb{[], 1n}))

def rs.r(t: S.Tm, +c: Nat) -> S.Tm:
  S.shift(t, c, 1n)

def rs(+t: S.Tm, +c: Nat) -> {rs.l(t, c) == rs.r(t, c) : S.Tm}:
  match t:
    case S.Var{i}:
      %H.vsh(c, i, 1n) : {S.sb.look(U.ups(c, S.Sb{[], 1n}), i) == _ : S.Tm}
      rs.v(c, i)
    case S.Ref{tk}:
      {==}
    case S.Ann{ta, tb}:
      T.e2(u => w => S.Ann{u, w}, rs.l(ta, c), rs.r(ta, c), rs.l(tb, c), rs.r(tb, c), rs(ta, c), rs(tb, c))
    case S.Let{tq, ta, tb}:
      T.e2(u => w => S.Let{tq, u, w}, rs.l(ta, c), rs.r(ta, c), rs.l(tb, 1n+c), rs.r(tb, 1n+c), rs(ta, c), rs(tb, 1n+c))
    case S.Typ{ta}:
      T.e1(u => S.Typ{u}, rs.l(ta, c), rs.r(ta, c), rs(ta, c))
    case S.Min{ta, tb}:
      T.e2(u => w => S.Min{u, w}, rs.l(ta, c), rs.r(ta, c), rs.l(tb, c), rs.r(tb, c), rs(ta, c), rs(tb, c))
    case S.All{tq, ta, tb}:
      T.e2(u => w => S.All{tq, u, w}, rs.l(ta, c), rs.r(ta, c), rs.l(tb, 1n+c), rs.r(tb, 1n+c), rs(ta, c), rs(tb, 1n+c))
    case S.Lam{tq, ta}:
      T.e1(u => S.Lam{tq, u}, rs.l(ta, 1n+c), rs.r(ta, 1n+c), rs(ta, 1n+c))
    case S.Ap{tq, ta, tb}:
      T.e2(u => w => S.Ap{tq, u, w}, rs.l(ta, c), rs.r(ta, c), rs.l(tb, c), rs.r(tb, c), rs(ta, c), rs(tb, c))
    case S.Sig{tq, ta, tb}:
      T.e2(u => w => S.Sig{tq, u, w}, rs.l(ta, c), rs.r(ta, c), rs.l(tb, 1n+c), rs.r(tb, 1n+c), rs(ta, c), rs(tb, 1n+c))
    case S.Tup{tq, ta, tb}:
      T.e2(u => w => S.Tup{tq, u, w}, rs.l(ta, c), rs.r(ta, c), rs.l(tb, c), rs.r(tb, c), rs(ta, c), rs(tb, c))
    case S.Prj{ta}:
      T.e1(u => S.Prj{u}, rs.l(ta, c), rs.r(ta, c), rs(ta, c))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, ta, tb}:
      T.e2(u => w => S.Mat{tk, u, w}, rs.l(ta, c), rs.r(ta, c), rs.l(tb, c), rs.r(tb, c), rs(ta, c), rs(tb, c))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      T.e3(u => w => z => S.Eql{u, w, z}, rs.l(ta, c), rs.r(ta, c), rs.l(tb, c), rs.r(tb, c), rs.l(tc, c), rs.r(tc, c), rs(ta, c), rs(tb, c), rs(tc, c))
    case S.Rfl{}:
      {==}
    case S.Rwt{ta, tb, tc}:
      T.e3(u => w => z => S.Rwt{u, w, z}, rs.l(ta, c), rs.r(ta, c), rs.l(tb, 1n+1n+c), rs.r(tb, 1n+1n+c), rs.l(tc, c), rs.r(tc, c), rs(ta, c), rs(tb, 1n+1n+c), rs(tc, c))

# So a shift goes inside an instantiation as a substitution does.
def shift.inst(+f: S.Tm, +v: S.Tm, +c: Nat) -> {S.shift(S.inst(f, v), c, 1n) == S.inst(S.shift(f, 1n+c, 1n), S.shift(v, c, 1n)) : S.Tm}:
  %rs(S.inst(f, v), c) : {_ == S.inst(S.shift(f, 1n+c, 1n), S.shift(v, c, 1n)) : S.Tm}
  %rs(f, 1n+c) : {S.sub(S.inst(f, v), U.ups(c, S.Sb{[], 1n})) == S.inst(_, S.shift(v, c, 1n)) : S.Tm}
  %rs(v, c) : {S.sub(S.inst(f, v), U.ups(c, S.Sb{[], 1n})) == S.inst(S.sub(f, U.ups(1n+c, S.Sb{[], 1n})), _) : S.Tm}
  inst.sub(f, v, U.ups(c, S.Sb{[], 1n}))

# Closed terms
# ------------

# A term a shift at d leaves as it is has no variable from d on, and a
# substitution under d binders leaves it as it is too. On a variable:
def fx.v(+d: Nat, +i: Nat, +s: S.Sb, e: {H.sh(d, i, 1n) == i : Nat}) -> {S.sb.look(U.ups(d, s), i) == S.Var{i} : S.Tm}:
  match d i:
    case 0n j:
      Empty.absurd({S.sb.look(s, j) == S.Var{j} : S.Tm}, N.suc.ne(j, Equal.trans(Nat, 1n+j, Nat.add(j, 1n), j, N.add1r(j), e)))
    case 1n+c 0n:
      U.up.z(U.ups(c, s))
    case 1n+c 1n+j:
      Equal.trans(S.Tm,
        S.sb.look(S.sb.up(U.ups(c, s)), 1n+j),
        S.shift(S.sb.look(U.ups(c, s), j), 0n, 1n),
        S.Var{1n+j},
        U.up.s(U.ups(c, s), j),
        Equal.trans(S.Tm,
          S.shift(S.sb.look(U.ups(c, s), j), 0n, 1n),
          S.shift(S.Var{j}, 0n, 1n),
          S.Var{1n+j},
          Equal.cong(S.Tm, S.Tm, x => S.shift(x, 0n, 1n), S.sb.look(U.ups(c, s), j), S.Var{j}, fx.v(c, j, s, N.inj.suc(H.sh(c, j, 1n), j, e))),
          H.sv1(j)))

def fx.l(t: S.Tm, +d: Nat, s: S.Sb) -> S.Tm:
  S.sub(t, U.ups(d, s))

# and on a term.
def fx(+t: S.Tm, +d: Nat, +s: S.Sb, +e: {S.shift(t, d, 1n) == t : S.Tm}) -> {fx.l(t, d, s) == t : S.Tm}:
  match t:
    case S.Var{i}:
      fx.v(d, i, s, T.var.inj(H.sh(d, i, 1n), i, Equal.trans(S.Tm, S.Var{H.sh(d, i, 1n)}, S.shift(S.Var{i}, d, 1n), S.Var{i}, H.vsh(d, i, 1n), e)))
    case S.Ref{tk}:
      {==}
    case S.Ann{ta, tb}:
      T.e2(u => w => S.Ann{u, w}, fx.l(ta, d, s), ta, fx.l(tb, d, s), tb, fx(ta, d, s, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Ann{ta, tb}, d, 1n), S.Ann{ta, tb}, e)), fx(tb, d, s, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Ann{ta, tb}, d, 1n), S.Ann{ta, tb}, e)))
    case S.Let{tq, ta, tb}:
      T.e2(u => w => S.Let{tq, u, w}, fx.l(ta, d, s), ta, fx.l(tb, 1n+d, s), tb, fx(ta, d, s, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Let{tq, ta, tb}, d, 1n), S.Let{tq, ta, tb}, e)), fx(tb, 1n+d, s, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Let{tq, ta, tb}, d, 1n), S.Let{tq, ta, tb}, e)))
    case S.Typ{ta}:
      T.e1(u => S.Typ{u}, fx.l(ta, d, s), ta, fx(ta, d, s, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Typ{ta}, d, 1n), S.Typ{ta}, e)))
    case S.Min{ta, tb}:
      T.e2(u => w => S.Min{u, w}, fx.l(ta, d, s), ta, fx.l(tb, d, s), tb, fx(ta, d, s, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Min{ta, tb}, d, 1n), S.Min{ta, tb}, e)), fx(tb, d, s, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Min{ta, tb}, d, 1n), S.Min{ta, tb}, e)))
    case S.All{tq, ta, tb}:
      T.e2(u => w => S.All{tq, u, w}, fx.l(ta, d, s), ta, fx.l(tb, 1n+d, s), tb, fx(ta, d, s, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.All{tq, ta, tb}, d, 1n), S.All{tq, ta, tb}, e)), fx(tb, 1n+d, s, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.All{tq, ta, tb}, d, 1n), S.All{tq, ta, tb}, e)))
    case S.Lam{tq, ta}:
      T.e1(u => S.Lam{tq, u}, fx.l(ta, 1n+d, s), ta, fx(ta, 1n+d, s, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Lam{tq, ta}, d, 1n), S.Lam{tq, ta}, e)))
    case S.Ap{tq, ta, tb}:
      T.e2(u => w => S.Ap{tq, u, w}, fx.l(ta, d, s), ta, fx.l(tb, d, s), tb, fx(ta, d, s, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Ap{tq, ta, tb}, d, 1n), S.Ap{tq, ta, tb}, e)), fx(tb, d, s, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Ap{tq, ta, tb}, d, 1n), S.Ap{tq, ta, tb}, e)))
    case S.Sig{tq, ta, tb}:
      T.e2(u => w => S.Sig{tq, u, w}, fx.l(ta, d, s), ta, fx.l(tb, 1n+d, s), tb, fx(ta, d, s, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Sig{tq, ta, tb}, d, 1n), S.Sig{tq, ta, tb}, e)), fx(tb, 1n+d, s, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Sig{tq, ta, tb}, d, 1n), S.Sig{tq, ta, tb}, e)))
    case S.Tup{tq, ta, tb}:
      T.e2(u => w => S.Tup{tq, u, w}, fx.l(ta, d, s), ta, fx.l(tb, d, s), tb, fx(ta, d, s, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Tup{tq, ta, tb}, d, 1n), S.Tup{tq, ta, tb}, e)), fx(tb, d, s, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Tup{tq, ta, tb}, d, 1n), S.Tup{tq, ta, tb}, e)))
    case S.Prj{ta}:
      T.e1(u => S.Prj{u}, fx.l(ta, d, s), ta, fx(ta, d, s, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Prj{ta}, d, 1n), S.Prj{ta}, e)))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, ta, tb}:
      T.e2(u => w => S.Mat{tk, u, w}, fx.l(ta, d, s), ta, fx.l(tb, d, s), tb, fx(ta, d, s, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Mat{tk, ta, tb}, d, 1n), S.Mat{tk, ta, tb}, e)), fx(tb, d, s, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Mat{tk, ta, tb}, d, 1n), S.Mat{tk, ta, tb}, e)))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      T.e3(u => w => z => S.Eql{u, w, z}, fx.l(ta, d, s), ta, fx.l(tb, d, s), tb, fx.l(tc, d, s), tc, fx(ta, d, s, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Eql{ta, tb, tc}, d, 1n), S.Eql{ta, tb, tc}, e)), fx(tb, d, s, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Eql{ta, tb, tc}, d, 1n), S.Eql{ta, tb, tc}, e)), fx(tc, d, s, Equal.cong(S.Tm, S.Tm, x => T.c3(x), S.shift(S.Eql{ta, tb, tc}, d, 1n), S.Eql{ta, tb, tc}, e)))
    case S.Rfl{}:
      {==}
    case S.Rwt{ta, tb, tc}:
      T.e3(u => w => z => S.Rwt{u, w, z}, fx.l(ta, d, s), ta, fx.l(tb, 1n+1n+d, s), tb, fx.l(tc, d, s), tc, fx(ta, d, s, Equal.cong(S.Tm, S.Tm, x => T.c1(x), S.shift(S.Rwt{ta, tb, tc}, d, 1n), S.Rwt{ta, tb, tc}, e)), fx(tb, 1n+1n+d, s, Equal.cong(S.Tm, S.Tm, x => T.c2(x), S.shift(S.Rwt{ta, tb, tc}, d, 1n), S.Rwt{ta, tb, tc}, e)), fx(tc, d, s, Equal.cong(S.Tm, S.Tm, x => T.c3(x), S.shift(S.Rwt{ta, tb, tc}, d, 1n), S.Rwt{ta, tb, tc}, e)))

# A closed term (one a shift at 0 leaves as it is) is as it is under every
# substitution and every shift.
def closed.sub(+t: S.Tm, +s: S.Sb, +e: {S.shift(t, 0n, 1n) == t : S.Tm}) -> {S.sub(t, s) == t : S.Tm}:
  fx(t, 0n, s, e)

def closed.shift(+t: S.Tm, +c: Nat, +e: {S.shift(t, 0n, 1n) == t : S.Tm}) -> {S.shift(t, c, 1n) == t : S.Tm}:
  %rs(t, c) : {_ == t : S.Tm}
  fx(t, 0n, U.ups(c, S.Sb{[], 1n}), e)

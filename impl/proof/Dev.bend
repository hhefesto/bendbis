import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Par.bend as P
import ./Inv.bend as V
import ./Qmin.bend as Q
import ./Closed.bend as C
import ./ParSub.bend as PS

# The complete development of a term: every redex of it, at once. Every
# step from the term can step on to it (tri), and that is why two paths
# from one term meet. (Printed by impl/proof/dev.sh, which says how.)

# a def's name unfolds where the def is there and its body closed
def dev.ref(d: Maybe<&2, S.Def>, +k: Nat) -> S.Tm:
  match d:
    case None{}:
      S.Ref{k}
    case Some{S.Def{A, +v}}:
      Bool.pick(S.Tm, C.cl(v, 0n), v, S.Ref{k})

# An application, from its parts f and x and their developments df and
# dx: a lambda takes dx, a match on a pair its two fields, a match on a
# label its case or the next match.
def dev.prj(x: S.Tm, +q: S.Q, df: S.Tm, +dx: S.Tm) -> S.Tm:
  match x:
    case S.Tup{r, a, b}:
      S.Ap{q, S.Ap{S.q.fld(r, q), T.c1(df), T.c1(dx)}, T.c2(dx)}
    case o:
      S.Ap{q, df, dx}

def dev.mat(x: S.Tm, k: Nat, q: S.Q, +df: S.Tm, dx: S.Tm) -> S.Tm:
  match x:
    case S.Lab{j}:
      Bool.pick(S.Tm, Nat.is_eq(j, k), T.c1(df), S.Ap{q, T.c2(df), dx})
    case o:
      S.Ap{q, df, dx}

def dev.ap(f: S.Tm, x: S.Tm, q: S.Q, df: S.Tm, dx: S.Tm) -> S.Tm:
  match f:
    case S.Lam{r, g}:
      S.inst(T.c1(df), dx)
    case S.Prj{h}:
      dev.prj(x, q, df, dx)
    case S.Mat{k, h, m}:
      dev.mat(x, k, q, df, dx)
    case o:
      S.Ap{q, df, dx}

def dev.rwt(e: S.Tm, de: S.Tm, dP: S.Tm, df: S.Tm) -> S.Tm:
  match e:
    case S.Rfl{}:
      df
    case o:
      S.Rwt{de, dP, df}

def dev(+bk: S.Book, +t: S.Tm) -> S.Tm:
  match t:
    case S.Var{i}:
      S.Var{i}
    case S.Ref{k}:
      dev.ref(List.get(&2, S.Def, bk, k), k)
    case S.Ann{x, A}:
      dev(bk, x)
    case S.Let{q, v, f}:
      S.inst(dev(bk, f), dev(bk, v))
    case S.Typ{q}:
      S.Typ{dev(bk, q)}
    case S.Min{a, b}:
      S.qmin(dev(bk, a), dev(bk, b))
    case S.All{q, A, B}:
      S.All{q, dev(bk, A), dev(bk, B)}
    case S.Lam{q, f}:
      S.Lam{S.q.lin(q), dev(bk, f)}
    case S.Ap{q, f, x}:
      dev.ap(f, x, q, dev(bk, f), dev(bk, x))
    case S.Sig{q, A, B}:
      S.Sig{q, dev(bk, A), dev(bk, B)}
    case S.Tup{q, a, b}:
      S.Tup{q, dev(bk, a), dev(bk, b)}
    case S.Prj{h}:
      S.Prj{dev(bk, h)}
    case S.Enu{ks}:
      S.Enu{ks}
    case S.Lab{k}:
      S.Lab{k}
    case S.Mat{k, h, m}:
      S.Mat{k, dev(bk, h), dev(bk, m)}
    case S.Efq{}:
      S.Efq{}
    case S.Eql{a, b, A}:
      S.Eql{dev(bk, a), dev(bk, b), dev(bk, A)}
    case S.Rfl{}:
      S.Rfl{}
    case S.Rwt{e, P, f}:
      dev.rwt(e, dev(bk, e), dev(bk, P), dev(bk, f))

# Views
# -----

# What an application is to dev.ap: one of its three redexes, or none,
# and then dev.ap is the application of the two developments.
type ApV<-q: S.Q, -f: S.Tm, -x: S.Tm, -df: S.Tm, -dx: S.Tm> is Data:
  ApV.lam{r: S.Q, g: S.Tm, e: {S.Lam{r, g} == f : S.Tm}}
  ApV.prj{h: S.Tm, r: S.Q, a: S.Tm, b: S.Tm, ef: {S.Prj{h} == f : S.Tm}, ex: {S.Tup{r, a, b} == x : S.Tm}}
  ApV.mat{k: Nat, h: S.Tm, m: S.Tm, j: Nat, ef: {S.Mat{k, h, m} == f : S.Tm}, ex: {S.Lab{j} == x : S.Tm}}
  ApV.no{e: {S.Ap{q, df, dx} == dev.ap(f, x, q, df, dx) : S.Tm}}

def apv.prj(h: S.Tm, x: S.Tm, -q: S.Q, -df: S.Tm, -dx: S.Tm) -> ApV<q, S.Prj{h}, x, df, dx>:
  match x:
    case S.Tup{r, a, b}:
      ApV.prj{h, r, a, b, {==}, {==}}
    case S.Var{ti}:
      ApV.no{{==}}
    case S.Ref{tk}:
      ApV.no{{==}}
    case S.Ann{ta, tb}:
      ApV.no{{==}}
    case S.Let{tq, ta, tb}:
      ApV.no{{==}}
    case S.Typ{ta}:
      ApV.no{{==}}
    case S.Min{ta, tb}:
      ApV.no{{==}}
    case S.All{tq, ta, tb}:
      ApV.no{{==}}
    case S.Lam{tq, ta}:
      ApV.no{{==}}
    case S.Ap{tq, ta, tb}:
      ApV.no{{==}}
    case S.Sig{tq, ta, tb}:
      ApV.no{{==}}
    case S.Prj{ta}:
      ApV.no{{==}}
    case S.Enu{tks}:
      ApV.no{{==}}
    case S.Lab{tk}:
      ApV.no{{==}}
    case S.Mat{tk, ta, tb}:
      ApV.no{{==}}
    case S.Efq{}:
      ApV.no{{==}}
    case S.Eql{ta, tb, tc}:
      ApV.no{{==}}
    case S.Rfl{}:
      ApV.no{{==}}
    case S.Rwt{ta, tb, tc}:
      ApV.no{{==}}

def apv.mat(k: Nat, h: S.Tm, m: S.Tm, x: S.Tm, -q: S.Q, -df: S.Tm, -dx: S.Tm) -> ApV<q, S.Mat{k, h, m}, x, df, dx>:
  match x:
    case S.Lab{j}:
      ApV.mat{k, h, m, j, {==}, {==}}
    case S.Var{ti}:
      ApV.no{{==}}
    case S.Ref{tk}:
      ApV.no{{==}}
    case S.Ann{ta, tb}:
      ApV.no{{==}}
    case S.Let{tq, ta, tb}:
      ApV.no{{==}}
    case S.Typ{ta}:
      ApV.no{{==}}
    case S.Min{ta, tb}:
      ApV.no{{==}}
    case S.All{tq, ta, tb}:
      ApV.no{{==}}
    case S.Lam{tq, ta}:
      ApV.no{{==}}
    case S.Ap{tq, ta, tb}:
      ApV.no{{==}}
    case S.Sig{tq, ta, tb}:
      ApV.no{{==}}
    case S.Tup{tq, ta, tb}:
      ApV.no{{==}}
    case S.Prj{ta}:
      ApV.no{{==}}
    case S.Enu{tks}:
      ApV.no{{==}}
    case S.Mat{tk, ta, tb}:
      ApV.no{{==}}
    case S.Efq{}:
      ApV.no{{==}}
    case S.Eql{ta, tb, tc}:
      ApV.no{{==}}
    case S.Rfl{}:
      ApV.no{{==}}
    case S.Rwt{ta, tb, tc}:
      ApV.no{{==}}

def apv(f: S.Tm, x: S.Tm, -q: S.Q, -df: S.Tm, -dx: S.Tm) -> ApV<q, f, x, df, dx>:
  match f:
    case S.Lam{r, g}:
      ApV.lam{r, g, {==}}
    case S.Prj{h}:
      apv.prj(h, x, q, df, dx)
    case S.Mat{k, h, m}:
      apv.mat(k, h, m, x, q, df, dx)
    case S.Var{ti}:
      ApV.no{{==}}
    case S.Ref{tk}:
      ApV.no{{==}}
    case S.Ann{ta, tb}:
      ApV.no{{==}}
    case S.Let{tq, ta, tb}:
      ApV.no{{==}}
    case S.Typ{ta}:
      ApV.no{{==}}
    case S.Min{ta, tb}:
      ApV.no{{==}}
    case S.All{tq, ta, tb}:
      ApV.no{{==}}
    case S.Ap{tq, ta, tb}:
      ApV.no{{==}}
    case S.Sig{tq, ta, tb}:
      ApV.no{{==}}
    case S.Tup{tq, ta, tb}:
      ApV.no{{==}}
    case S.Enu{tks}:
      ApV.no{{==}}
    case S.Lab{tk}:
      ApV.no{{==}}
    case S.Efq{}:
      ApV.no{{==}}
    case S.Eql{ta, tb, tc}:
      ApV.no{{==}}
    case S.Rfl{}:
      ApV.no{{==}}
    case S.Rwt{ta, tb, tc}:
      ApV.no{{==}}

# What a rewrite is to dev.rwt: by {==}, or not.
type RwV<-e: S.Tm, -de: S.Tm, -dP: S.Tm, -df: S.Tm> is Data:
  RwV.rfl{k: {S.Rfl{} == e : S.Tm}}
  RwV.no{k: {S.Rwt{de, dP, df} == dev.rwt(e, de, dP, df) : S.Tm}}

def rwv(e: S.Tm, -de: S.Tm, -dP: S.Tm, -df: S.Tm) -> RwV<e, de, dP, df>:
  match e:
    case S.Rfl{}:
      RwV.rfl{{==}}
    case S.Var{ti}:
      RwV.no{{==}}
    case S.Ref{tk}:
      RwV.no{{==}}
    case S.Ann{ta, tb}:
      RwV.no{{==}}
    case S.Let{tq, ta, tb}:
      RwV.no{{==}}
    case S.Typ{ta}:
      RwV.no{{==}}
    case S.Min{ta, tb}:
      RwV.no{{==}}
    case S.All{tq, ta, tb}:
      RwV.no{{==}}
    case S.Lam{tq, ta}:
      RwV.no{{==}}
    case S.Ap{tq, ta, tb}:
      RwV.no{{==}}
    case S.Sig{tq, ta, tb}:
      RwV.no{{==}}
    case S.Tup{tq, ta, tb}:
      RwV.no{{==}}
    case S.Prj{ta}:
      RwV.no{{==}}
    case S.Enu{tks}:
      RwV.no{{==}}
    case S.Lab{tk}:
      RwV.no{{==}}
    case S.Mat{tk, ta, tb}:
      RwV.no{{==}}
    case S.Efq{}:
      RwV.no{{==}}
    case S.Eql{ta, tb, tc}:
      RwV.no{{==}}
    case S.Rwt{ta, tb, tc}:
      RwV.no{{==}}

# The triangle
# ------------

def mw(-bk: S.Book, -F: S.Tm -> S.Tm, -t: S.Tm, -t2: S.Tm, -u: S.Tm, -u2: S.Tm, et: {t == t2 : S.Tm}, eu: {u == u2 : S.Tm}, p: S.Par<bk, u2, F(t2)>) -> S.Par<bk, u, F(t)>:
  %Equal.sym(S.Tm, t, t2, et) : S.Par<bk, u, F(_)>
  %Equal.sym(S.Tm, u, u2, eu) : S.Par<bk, _, F(t2)>
  p

# a lambda's quantity, after a step, still steps to the plain one
def lin.ok(q: S.Q, r: S.Q, ok: {Bool.or(S.q.eq(r, q), S.q.eq(r, S.q.lin(q))) == True{} : Bool}) -> {Bool.or(S.q.eq(S.q.lin(q), r), S.q.eq(S.q.lin(q), S.q.lin(r))) == True{} : Bool}:
  match q r:
    case S.Q0{} S.Q0{}:
      {==}
    case S.Q0{} S.Q1{}:
      ok
    case S.Q0{} S.Q2{}:
      ok
    case S.Q1{} S.Q0{}:
      ok
    case S.Q1{} S.Q1{}:
      {==}
    case S.Q1{} S.Q2{}:
      {==}
    case S.Q2{} S.Q0{}:
      ok
    case S.Q2{} S.Q1{}:
      {==}
    case S.Q2{} S.Q2{}:
      {==}

# A def's name: it unfolds where its body is closed, and stays otherwise.
def tri.cl(-bk: S.Book, +k: Nat, A: S.Tm, +v: S.Tm, c: Bool, ec: {C.cl(v, 0n) == c : Bool}, at: {List.get(&2, S.Def, bk, k) == Some{S.Def{A, v}} : Maybe<&2, S.Def>}) -> S.Par<bk, S.Ref{k}, Bool.pick(S.Tm, c, v, S.Ref{k})>:
  match c:
    case True{}:
      S.Par.delta{k, A, v, at, C.yes(v, 0n, ec), {==}, {==}}
    case False{}:
      S.Par.ref{k, {==}, {==}}

def tri.ref(-bk: S.Book, +k: Nat, d: Maybe<&2, S.Def>, at: {List.get(&2, S.Def, bk, k) == d : Maybe<&2, S.Def>}) -> S.Par<bk, S.Ref{k}, dev.ref(d, k)>:
  match d:
    case None{}:
      S.Par.ref{k, {==}, {==}}
    case Some{S.Def{A, +v}}:
      tri.cl(bk, k, A, v, C.cl(v, 0n), {==}, at)

def tri.delta(+bk: S.Book, +k: Nat, -A: S.Tm, +v: S.Tm, at: {List.get(&2, S.Def, bk, k) == Some{S.Def{A, v}} : Maybe<&2, S.Def>}, +closed: {S.shift(v, 0n, 1n) == v : S.Tm}) -> S.Par<bk, v, dev.ref(List.get(&2, S.Def, bk, k), k)>:
  %Equal.sym(Maybe<&2, S.Def>, List.get(&2, S.Def, bk, k), Some{S.Def{A, v}}, at) : S.Par<bk, v, dev.ref(_, k)>
  %Equal.sym(Bool, C.cl(v, 0n), True{}, C.no(v, 0n, closed)) : S.Par<bk, v, Bool.pick(S.Tm, _, v, S.Ref{k})>
  P.refl(bk, v)

# An application whose function stepped from a lambda: beta.
def tri.beta(-bk: S.Book, +q: S.Q, -r: S.Q, -h: S.Tm, +g: S.Tm, +y: S.Tm, +df: S.Tm, +dx: S.Tm, +pf: S.Par<bk, S.Lam{r, h}, g>, i1: S.Par<bk, g, df>, i2: S.Par<bk, y, dx>) -> S.Par<bk, S.Ap{q, g, y}, S.inst(T.c1(df), dx)>:
  S.Par.beta{q, T.cq(g), T.c1(g), T.c1(df), y, dx,
    V.lam.in(bk, T.cq(g), T.c1(g), df, (%V.lam.is(bk, r, h, g, pf) : S.Par<bk, _, df>; i1)),
    i2,
    Equal.cong(S.Tm, S.Tm, w => S.Ap{q, w, y}, g, S.Lam{T.cq(g), T.c1(g)}, V.lam.is(bk, r, h, g, pf)),
    {==}}

# From a match on a pair, on what stepped from a pair: split.
def tri.split(-bk: S.Book, +q: S.Q, +r: S.Q, -h: S.Tm, -a: S.Tm, -b: S.Tm, +g: S.Tm, +y: S.Tm, +df: S.Tm, +dx: S.Tm, +pf: S.Par<bk, S.Prj{h}, g>, +px: S.Par<bk, S.Tup{r, a, b}, y>, i1: S.Par<bk, g, df>, +i2: S.Par<bk, y, dx>) -> S.Par<bk, S.Ap{q, g, y}, S.Ap{q, S.Ap{S.q.fld(r, q), T.c1(df), T.c1(dx)}, T.c2(dx)}>:
  S.Par.split{q, r, T.c1(g), T.c1(df), T.c1(y), T.c1(dx), T.c2(y), T.c2(dx),
    V.prj.in(bk, T.c1(g), df, (%V.prj.is(bk, h, g, pf) : S.Par<bk, _, df>; i1)),
    V.tup.fst(bk, r, T.c1(y), T.c2(y), dx, (%V.tup.is(bk, r, a, b, y, px) : S.Par<bk, _, dx>; i2)),
    V.tup.snd(bk, r, T.c1(y), T.c2(y), dx, (%V.tup.is(bk, r, a, b, y, px) : S.Par<bk, _, dx>; i2)),
    T.e2(u => w => S.Ap{q, u, w}, g, S.Prj{T.c1(g)}, y, S.Tup{r, T.c1(y), T.c2(y)}, V.prj.is(bk, h, g, pf), V.tup.is(bk, r, a, b, y, px)),
    {==}}

# From a match on a label, on what stepped from a label: hit or miss.
def tri.pick(-bk: S.Book, +q: S.Q, +j: Nat, +k: Nat, +g: S.Tm, -y: S.Tm, +df: S.Tm, -dx: S.Tm, c: Bool, ec: {Nat.is_eq(j, k) == c : Bool}, eg: {g == S.Mat{k, T.c1(g), T.c2(g)} : S.Tm}, ey: {y == S.Lab{j} : S.Tm}, edx: {dx == S.Lab{j} : S.Tm}, p1: S.Par<bk, T.c1(g), T.c1(df)>, p2: S.Par<bk, T.c2(g), T.c2(df)>) -> S.Par<bk, S.Ap{q, g, y}, Bool.pick(S.Tm, c, T.c1(df), S.Ap{q, T.c2(df), dx})>:
  match c:
    case True{}:
      S.Par.hit{q, k, T.c1(g), T.c1(df), T.c2(g), p1,
        T.e2(u => w => S.Ap{q, u, w}, g, S.Mat{k, T.c1(g), T.c2(g)}, y, S.Lab{k}, eg, (%N.eq.yes(j, k, ec) : {y == S.Lab{_} : S.Tm}; ey)),
        {==}}
    case False{}:
      S.Par.miss{q, j, k, T.c1(g), T.c2(g), T.c2(df), ec, p2,
        T.e2(u => w => S.Ap{q, u, w}, g, S.Mat{k, T.c1(g), T.c2(g)}, y, S.Lab{j}, eg, ey),
        Equal.cong(S.Tm, S.Tm, w => S.Ap{q, T.c2(df), w}, dx, S.Lab{j}, edx)}

def tri.mat(-bk: S.Book, +q: S.Q, +j: Nat, +k: Nat, -h: S.Tm, -m: S.Tm, +g: S.Tm, -y: S.Tm, +df: S.Tm, -dx: S.Tm, +pf: S.Par<bk, S.Mat{k, h, m}, g>, +px: S.Par<bk, S.Lab{j}, y>, +i1: S.Par<bk, g, df>, i2: S.Par<bk, y, dx>) -> S.Par<bk, S.Ap{q, g, y}, Bool.pick(S.Tm, Nat.is_eq(j, k), T.c1(df), S.Ap{q, T.c2(df), dx})>:
  tri.pick(bk, q, j, k, g, y, df, dx, Nat.is_eq(j, k), {==},
    V.mat.is(bk, k, h, m, g, pf),
    V.inv(bk, S.Lab{j}, y, px),
    V.inv(bk, S.Lab{j}, dx, (%V.inv(bk, S.Lab{j}, y, px) : S.Par<bk, _, dx>; i2)),
    V.mat.fst(bk, k, T.c1(g), T.c2(g), df, (%V.mat.is(bk, k, h, m, g, pf) : S.Par<bk, _, df>; i1)),
    V.mat.snd(bk, k, T.c1(g), T.c2(g), df, (%V.mat.is(bk, k, h, m, g, pf) : S.Par<bk, _, df>; i1)))

def tri.ap(-bk: S.Book, +q: S.Q, -f: S.Tm, -x: S.Tm, +g: S.Tm, +y: S.Tm, +df: S.Tm, +dx: S.Tm, v: ApV<q, f, x, df, dx>, +pf: S.Par<bk, f, g>, +px: S.Par<bk, x, y>, +i1: S.Par<bk, g, df>, +i2: S.Par<bk, y, dx>) -> S.Par<bk, S.Ap{q, g, y}, dev.ap(f, x, q, df, dx)>:
  match v:
    case ApV.no{e}:
      %e : S.Par<bk, S.Ap{q, g, y}, _>
      S.Par.ap{q, g, df, y, dx, i1, i2, {==}, {==}}
    case ApV.lam{r, h, +e}:
      %e : S.Par<bk, S.Ap{q, g, y}, dev.ap(_, x, q, df, dx)>
      tri.beta(bk, q, r, h, g, y, df, dx, (%Equal.sym(S.Tm, S.Lam{r, h}, f, e) : S.Par<bk, _, g>; pf), i1, i2)
    case ApV.prj{h, +r, a, b, +ef, +ex}:
      %ef : S.Par<bk, S.Ap{q, g, y}, dev.ap(_, x, q, df, dx)>
      %ex : S.Par<bk, S.Ap{q, g, y}, dev.ap(S.Prj{h}, _, q, df, dx)>
      tri.split(bk, q, r, h, a, b, g, y, df, dx, (%Equal.sym(S.Tm, S.Prj{h}, f, ef) : S.Par<bk, _, g>; pf), (%Equal.sym(S.Tm, S.Tup{r, a, b}, x, ex) : S.Par<bk, _, y>; px), i1, i2)
    case ApV.mat{+k, h, m, +j, +ef, +ex}:
      %ef : S.Par<bk, S.Ap{q, g, y}, dev.ap(_, x, q, df, dx)>
      %ex : S.Par<bk, S.Ap{q, g, y}, dev.ap(S.Mat{k, h, m}, _, q, df, dx)>
      tri.mat(bk, q, j, k, h, m, g, y, df, dx, (%Equal.sym(S.Tm, S.Mat{k, h, m}, f, ef) : S.Par<bk, _, g>; pf), (%Equal.sym(S.Tm, S.Lab{j}, x, ex) : S.Par<bk, _, y>; px), i1, i2)

def tri.rwt(-bk: S.Book, -e: S.Tm, +d: S.Tm, +R: S.Tm, +g: S.Tm, +de: S.Tm, +dP: S.Tm, +df: S.Tm, v: RwV<e, de, dP, df>, pe: S.Par<bk, e, d>, i1: S.Par<bk, d, de>, i2: S.Par<bk, R, dP>, i3: S.Par<bk, g, df>) -> S.Par<bk, S.Rwt{d, R, g}, dev.rwt(e, de, dP, df)>:
  match v:
    case RwV.rfl{+k}:
      %k : S.Par<bk, S.Rwt{d, R, g}, dev.rwt(_, de, dP, df)>
      S.Par.cast{R, g, df, i3,
        Equal.cong(S.Tm, S.Tm, w => S.Rwt{w, R, g}, d, S.Rfl{}, V.inv(bk, S.Rfl{}, d, (%Equal.sym(S.Tm, S.Rfl{}, e, k) : S.Par<bk, _, d>; pe))),
        {==}}
    case RwV.no{k}:
      %k : S.Par<bk, S.Rwt{d, R, g}, _>
      S.Par.rwt{d, de, R, dP, g, df, i1, i2, i3, {==}, {==}}

# Takahashi's triangle: whatever a term steps to steps on to the term's
# complete development.
def tri(+bk: S.Book, -t: S.Tm, -u: S.Tm, st: S.Par<bk, t, u>) -> S.Par<bk, u, dev(bk, t)>:
  match st:
    case S.Par.var{i, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Var{i}, u, S.Var{i}, et, eu, S.Par.var{i, {==}, {==}})
    case S.Par.ref{+k, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Ref{k}, u, S.Ref{k}, et, eu, tri.ref(bk, k, List.get(&2, S.Def, bk, k), {==}))
    case S.Par.ann{x, y, A, U, px, pT, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Ann{x, A}, u, S.Ann{y, U}, et, eu,
        S.Par.unann{y, dev(bk, x), U, tri(bk, x, y, px), {==}, {==}})
    case S.Par.let{q, v, w, f, g, pv, pf, et, eu}:
      mw(bk, z => dev(bk, z), t, S.Let{q, v, f}, u, S.Let{q, w, g}, et, eu,
        S.Par.unlet{q, w, dev(bk, v), g, dev(bk, f), tri(bk, v, w, pv), tri(bk, f, g, pf), {==}, {==}})
    case S.Par.typ{q, r, pq, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Typ{q}, u, S.Typ{r}, et, eu,
        S.Par.typ{r, dev(bk, q), tri(bk, q, r, pq), {==}, {==}})
    case S.Par.min{a, c, b, d, pa, pb, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Min{a, b}, u, S.Min{c, d}, et, eu,
        S.Par.meet{c, dev(bk, a), d, dev(bk, b), tri(bk, a, c, pa), tri(bk, b, d, pb), {==}, {==}})
    case S.Par.all{q, A, C, B, D, pA, pB, et, eu}:
      mw(bk, w => dev(bk, w), t, S.All{q, A, B}, u, S.All{q, C, D}, et, eu,
        S.Par.all{q, C, dev(bk, A), D, dev(bk, B), tri(bk, A, C, pA), tri(bk, B, D, pB), {==}, {==}})
    case S.Par.lam{+q, +r, f, g, pf, ok, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Lam{q, f}, u, S.Lam{r, g}, et, eu,
        S.Par.lam{r, S.q.lin(q), g, dev(bk, f), tri(bk, f, g, pf), lin.ok(q, r, ok), {==}, {==}})
    case S.Par.ap{+q, +f, +g, +x, +y, +pf, +px, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Ap{q, f, x}, u, S.Ap{q, g, y}, et, eu,
        tri.ap(bk, q, f, x, g, y, dev(bk, f), dev(bk, x), apv(f, x, q, dev(bk, f), dev(bk, x)), pf, px, tri(bk, f, g, pf), tri(bk, x, y, px)))
    case S.Par.sig{q, A, C, B, D, pA, pB, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Sig{q, A, B}, u, S.Sig{q, C, D}, et, eu,
        S.Par.sig{q, C, dev(bk, A), D, dev(bk, B), tri(bk, A, C, pA), tri(bk, B, D, pB), {==}, {==}})
    case S.Par.tup{q, a, c, b, d, pa, pb, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Tup{q, a, b}, u, S.Tup{q, c, d}, et, eu,
        S.Par.tup{q, c, dev(bk, a), d, dev(bk, b), tri(bk, a, c, pa), tri(bk, b, d, pb), {==}, {==}})
    case S.Par.prj{h, g, ph, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Prj{h}, u, S.Prj{g}, et, eu,
        S.Par.prj{g, dev(bk, h), tri(bk, h, g, ph), {==}, {==}})
    case S.Par.enu{ks, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Enu{ks}, u, S.Enu{ks}, et, eu, S.Par.enu{ks, {==}, {==}})
    case S.Par.lab{k, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Lab{k}, u, S.Lab{k}, et, eu, S.Par.lab{k, {==}, {==}})
    case S.Par.mat{k, h, g, m, o, ph, pm, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Mat{k, h, m}, u, S.Mat{k, g, o}, et, eu,
        S.Par.mat{k, g, dev(bk, h), o, dev(bk, m), tri(bk, h, g, ph), tri(bk, m, o, pm), {==}, {==}})
    case S.Par.efq{et, eu}:
      mw(bk, w => dev(bk, w), t, S.Efq{}, u, S.Efq{}, et, eu, S.Par.efq{{==}, {==}})
    case S.Par.eql{a, c, b, d, A, U, pa, pb, pT, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Eql{a, b, A}, u, S.Eql{c, d, U}, et, eu,
        S.Par.eql{c, dev(bk, a), d, dev(bk, b), U, dev(bk, A), tri(bk, a, c, pa), tri(bk, b, d, pb), tri(bk, A, U, pT), {==}, {==}})
    case S.Par.rfl{et, eu}:
      mw(bk, w => dev(bk, w), t, S.Rfl{}, u, S.Rfl{}, et, eu, S.Par.rfl{{==}, {==}})
    case S.Par.rwt{+e, +d, P, +R, f, +g, +pe, pP, pf, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Rwt{e, P, f}, u, S.Rwt{d, R, g}, et, eu,
        tri.rwt(bk, e, d, R, g, dev(bk, e), dev(bk, P), dev(bk, f), rwv(e, dev(bk, e), dev(bk, P), dev(bk, f)), pe, tri(bk, e, d, pe), tri(bk, P, R, pP), tri(bk, f, g, pf)))
    case S.Par.delta{+k, A, +v, at, closed, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Ref{k}, u, v, et, eu, tri.delta(bk, k, A, v, at, closed))
    case S.Par.unann{x, y, A, px, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Ann{x, A}, u, y, et, eu, tri(bk, x, y, px))
    case S.Par.unlet{q, v, w, f, g, pv, pf, et, eu}:
      mw(bk, z => dev(bk, z), t, S.Let{q, v, f}, u, S.inst(g, w), et, eu,
        PS.inst(bk, g, dev(bk, f), w, dev(bk, v), tri(bk, f, g, pf), tri(bk, v, w, pv)))
    case S.Par.beta{q, r, f, g, x, y, pf, px, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Ap{q, S.Lam{r, f}, x}, u, S.inst(g, y), et, eu,
        PS.inst(bk, g, dev(bk, f), y, dev(bk, x), tri(bk, f, g, pf), tri(bk, x, y, px)))
    case S.Par.split{+q, +r, +h, +g, +a, +c, b, d, ph, pa, pb, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}, u, S.Ap{q, S.Ap{S.q.fld(r, q), g, c}, d}, et, eu,
        S.Par.ap{q, S.Ap{S.q.fld(r, q), g, c}, S.Ap{S.q.fld(r, q), dev(bk, h), dev(bk, a)}, d, dev(bk, b),
          S.Par.ap{S.q.fld(r, q), g, dev(bk, h), c, dev(bk, a), tri(bk, h, g, ph), tri(bk, a, c, pa), {==}, {==}},
          tri(bk, b, d, pb), {==}, {==}})
    case S.Par.hit{q, +k, h, g, m, ph, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Ap{q, S.Mat{k, h, m}, S.Lab{k}}, u, g, et, eu,
        (%N.eq.reflr(k) : S.Par<bk, g, Bool.pick(S.Tm, _, dev(bk, h), S.Ap{q, dev(bk, m), S.Lab{k}})>; tri(bk, h, g, ph)))
    case S.Par.miss{+q, +j, k, h, m, o, ne, pm, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}, u, S.Ap{q, o, S.Lab{j}}, et, eu,
        (%Equal.sym(Bool, Nat.is_eq(j, k), False{}, ne) : S.Par<bk, S.Ap{q, o, S.Lab{j}}, Bool.pick(S.Tm, _, dev(bk, h), S.Ap{q, dev(bk, m), S.Lab{j}})>; S.Par.ap{q, o, dev(bk, m), S.Lab{j}, S.Lab{j}, tri(bk, m, o, pm), S.Par.lab{j, {==}, {==}}, {==}, {==}}))
    case S.Par.cast{P, f, g, pf, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Rwt{S.Rfl{}, P, f}, u, g, et, eu, tri(bk, f, g, pf))
    case S.Par.meet{a, +c, b, +d, pa, pb, et, eu}:
      mw(bk, w => dev(bk, w), t, S.Min{a, b}, u, S.qmin(c, d), et, eu,
        Q.qmin.par(bk, c, d, dev(bk, a), dev(bk, b), tri(bk, a, c, pa), tri(bk, b, d, pb)))

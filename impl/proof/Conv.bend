import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Inv.bend as V
import ./Dev.bend as D
import ./Joins.bend as J

# Conversion (S.Conv: two terms compute to one) is an equivalence, by
# joins; a term whose form only steps inside itself keeps its form; and
# two equality types that convert have sides that convert.

# The term a step starts from, from the step itself. (A path's ends are
# erased where a proof runs; this is how one is had again.)
def src(-bk: S.Book, -t: S.Tm, -u: S.Tm, p: S.Par<bk, t, u>) -> &t2: S.Tm -> {t2 == t : S.Tm}:
  match p:
    case S.Par.var{i, et, eu}:
      (S.Var{i}, Equal.sym(S.Tm, t, S.Var{i}, et))
    case S.Par.ref{k, et, eu}:
      (S.Ref{k}, Equal.sym(S.Tm, t, S.Ref{k}, et))
    case S.Par.ann{x, y, A, U, px, pT, et, eu}:
      (S.Ann{x, A}, Equal.sym(S.Tm, t, S.Ann{x, A}, et))
    case S.Par.let{q, v, w, f, g, pv, pf, et, eu}:
      (S.Let{q, v, f}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et))
    case S.Par.typ{q, r, pq, et, eu}:
      (S.Typ{q}, Equal.sym(S.Tm, t, S.Typ{q}, et))
    case S.Par.min{a, c, b, d, pa, pb, et, eu}:
      (S.Min{a, b}, Equal.sym(S.Tm, t, S.Min{a, b}, et))
    case S.Par.all{q, A, C, B, D, pA, pB, et, eu}:
      (S.All{q, A, B}, Equal.sym(S.Tm, t, S.All{q, A, B}, et))
    case S.Par.lam{q, p, f, g, pf, ok, et, eu}:
      (S.Lam{q, f}, Equal.sym(S.Tm, t, S.Lam{q, f}, et))
    case S.Par.ap{q, f, g, x, y, pf, px, et, eu}:
      (S.Ap{q, f, x}, Equal.sym(S.Tm, t, S.Ap{q, f, x}, et))
    case S.Par.sig{q, A, C, B, D, pA, pB, et, eu}:
      (S.Sig{q, A, B}, Equal.sym(S.Tm, t, S.Sig{q, A, B}, et))
    case S.Par.tup{q, a, c, b, d, pa, pb, et, eu}:
      (S.Tup{q, a, b}, Equal.sym(S.Tm, t, S.Tup{q, a, b}, et))
    case S.Par.prj{h, g, ph, et, eu}:
      (S.Prj{h}, Equal.sym(S.Tm, t, S.Prj{h}, et))
    case S.Par.enu{ks, et, eu}:
      (S.Enu{ks}, Equal.sym(S.Tm, t, S.Enu{ks}, et))
    case S.Par.lab{k, et, eu}:
      (S.Lab{k}, Equal.sym(S.Tm, t, S.Lab{k}, et))
    case S.Par.mat{k, h, g, m, n, ph, pm, et, eu}:
      (S.Mat{k, h, m}, Equal.sym(S.Tm, t, S.Mat{k, h, m}, et))
    case S.Par.efq{et, eu}:
      (S.Efq{}, Equal.sym(S.Tm, t, S.Efq{}, et))
    case S.Par.eql{a, c, b, d, A, U, pa, pb, pT, et, eu}:
      (S.Eql{a, b, A}, Equal.sym(S.Tm, t, S.Eql{a, b, A}, et))
    case S.Par.rfl{et, eu}:
      (S.Rfl{}, Equal.sym(S.Tm, t, S.Rfl{}, et))
    case S.Par.rwt{e, d, P, R, f, g, pe, pP, pf, et, eu}:
      (S.Rwt{e, P, f}, Equal.sym(S.Tm, t, S.Rwt{e, P, f}, et))
    case S.Par.delta{k, A, v, at, closed, et, eu}:
      (S.Ref{k}, Equal.sym(S.Tm, t, S.Ref{k}, et))
    case S.Par.unann{x, y, A, px, et, eu}:
      (S.Ann{x, A}, Equal.sym(S.Tm, t, S.Ann{x, A}, et))
    case S.Par.unlet{q, v, w, f, g, pv, pf, et, eu}:
      (S.Let{q, v, f}, Equal.sym(S.Tm, t, S.Let{q, v, f}, et))
    case S.Par.beta{q, p, f, g, x, y, pf, px, et, eu}:
      (S.Ap{q, S.Lam{p, f}, x}, Equal.sym(S.Tm, t, S.Ap{q, S.Lam{p, f}, x}, et))
    case S.Par.split{q, r, h, g, a, c, b, d, ph, pa, pb, et, eu}:
      (S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}, Equal.sym(S.Tm, t, S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}, et))
    case S.Par.hit{q, +k, h, g, m, ph, et, eu}:
      (S.Ap{q, S.Mat{k, h, m}, S.Lab{k}}, Equal.sym(S.Tm, t, S.Ap{q, S.Mat{k, h, m}, S.Lab{k}}, et))
    case S.Par.miss{q, j, k, h, m, n, ne, pm, et, eu}:
      (S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}, Equal.sym(S.Tm, t, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}, et))
    case S.Par.cast{P, f, g, pf, et, eu}:
      (S.Rwt{S.Rfl{}, P, f}, Equal.sym(S.Tm, t, S.Rwt{S.Rfl{}, P, f}, et))
    case S.Par.meet{a, c, b, d, pa, pb, et, eu}:
      (S.Min{a, b}, Equal.sym(S.Tm, t, S.Min{a, b}, et))

def pars.src(-bk: S.Book, -t: S.Tm, -u: S.Tm, ps: S.Pars<bk, t, u>, u2: S.Tm, eu: {u2 == u : S.Tm}) -> &t2: S.Tm -> {t2 == t : S.Tm}:
  match ps:
    case S.Pars.refl{e}:
      (u2, Equal.trans(S.Tm, u2, u, t, eu, Equal.sym(S.Tm, t, u, e)))
    case S.Pars.step{m, p, rest}:
      src(bk, t, m, p)

def pars.trans(-bk: S.Book, -a: S.Tm, -b: S.Tm, -c: S.Tm, p: S.Pars<bk, a, b>, q: S.Pars<bk, b, c>) -> S.Pars<bk, a, c>:
  match p:
    case S.Pars.refl{e}:
      %Equal.sym(S.Tm, a, b, e) : S.Pars<bk, _, c>
      q
    case S.Pars.step{m, s, rest}:
      S.Pars.step{m, s, pars.trans(bk, m, b, c, rest, q)}

# An equivalence
# --------------

def refl(-bk: S.Book, a: S.Tm) -> S.Conv<bk, a, a>:
  S.Conv{a, S.Pars.refl{{==}}, S.Pars.refl{{==}}}

def sym(-bk: S.Book, -a: S.Tm, -b: S.Tm, c: S.Conv<bk, a, b>) -> S.Conv<bk, b, a>:
  match c:
    case S.Conv{m, l, r}:
      S.Conv{m, r, l}

def trans.fin(-bk: S.Book, -a: S.Tm, -c: S.Tm, -m1: S.Tm, -m2: S.Tm, l1: S.Pars<bk, a, m1>, r2: S.Pars<bk, c, m2>, jr: &d: S.Tm -> (S.Pars<bk, m1, d> & S.Pars<bk, m2, d>)) -> S.Conv<bk, a, c>:
  (d, (k1, k2)) = jr
  S.Conv{d, pars.trans(bk, a, m1, d, l1, k1), pars.trans(bk, c, m2, d, r2, k2)}

def trans.go(+bk: S.Book, -a: S.Tm, -b: S.Tm, -c: S.Tm, -m1: S.Tm, +m2: S.Tm, l1: S.Pars<bk, a, m1>, r1: S.Pars<bk, b, m1>, l2: S.Pars<bk, b, m2>, r2: S.Pars<bk, c, m2>, sg: &b2: S.Tm -> {b2 == b : S.Tm}) -> S.Conv<bk, a, c>:
  (b2, eb) = sg
  trans.fin(bk, a, c, m1, m2, l1, r2,
    J.joins(bk, b, m1, m2, r1, m2, D.dev(bk, b2), {==}, Equal.cong(S.Tm, S.Tm, w => D.dev(bk, w), b, b2, Equal.sym(S.Tm, b2, b, eb)), l2))

# a converts with b and b with c: the two paths from b meet (joins).
def trans(+bk: S.Book, -a: S.Tm, -b: S.Tm, -c: S.Tm, c1: S.Conv<bk, a, b>, c2: S.Conv<bk, b, c>) -> S.Conv<bk, a, c>:
  match c1 c2:
    case S.Conv{+m1, l1, +r1} S.Conv{+m2, l2, r2}:
      trans.go(bk, a, b, c, m1, m2, l1, r1, l2, r2, pars.src(bk, b, m1, r1, m1, {==}))

# Forms that stay
# ---------------

# A form with no rule of its own steps only inside itself: every form
# but a def's name, an annotation, a let, a meet, an application and a
# rewrite (tags 1, 2, 3, 5, 8, 18).
def stn(+n: Nat) -> Bool:
  Bool.not(Bool.or(Nat.is_eq(n, 1n), Bool.or(Nat.is_eq(n, 2n), Bool.or(Nat.is_eq(n, 3n), Bool.or(Nat.is_eq(n, 5n), Bool.or(Nat.is_eq(n, 8n), Nat.is_eq(n, 18n)))))))

def tg(-t: S.Tm, -t2: S.Tm, -u: S.Tm, -u2: S.Tm, et: {t == t2 : S.Tm}, eu: {u == u2 : S.Tm}, x: {T.tag(t2) == T.tag(u2) : Nat}) -> {T.tag(t) == T.tag(u) : Nat}:
  %Equal.sym(S.Tm, t, t2, et) : {T.tag(_) == T.tag(u) : Nat}
  %Equal.sym(S.Tm, u, u2, eu) : {T.tag(t2) == T.tag(_) : Nat}
  x

def ng(-t: S.Tm, -t2: S.Tm, -u: S.Tm, et: {t == t2 : S.Tm}, s: {stn(T.tag(t)) == True{} : Bool}, n: {stn(T.tag(t2)) == False{} : Bool}) -> {T.tag(t) == T.tag(u) : Nat}:
  Empty.absurd({T.tag(t) == T.tag(u) : Nat}, (%Equal.trans(Bool, False{}, stn(T.tag(t2)), True{}, Equal.sym(Bool, stn(T.tag(t2)), False{}, n), (%et : {stn(T.tag(_)) == True{} : Bool}; s)) : G.So(Bool.not(_)); Unit{}))

def par.tag(-bk: S.Book, -t: S.Tm, -u: S.Tm, p: S.Par<bk, t, u>, s: {stn(T.tag(t)) == True{} : Bool}) -> {T.tag(t) == T.tag(u) : Nat}:
  match p:
    case S.Par.var{i, et, eu}:
      tg(t, S.Var{i}, u, S.Var{i}, et, eu, {==})
    case S.Par.ref{k, et, eu}:
      ng(t, S.Ref{k}, u, et, s, {==})
    case S.Par.ann{x, y, A, U, px, pT, et, eu}:
      ng(t, S.Ann{x, A}, u, et, s, {==})
    case S.Par.let{q, v, w, f, g, pv, pf, et, eu}:
      ng(t, S.Let{q, v, f}, u, et, s, {==})
    case S.Par.typ{q, r, pq, et, eu}:
      tg(t, S.Typ{q}, u, S.Typ{r}, et, eu, {==})
    case S.Par.min{a, c, b, d, pa, pb, et, eu}:
      ng(t, S.Min{a, b}, u, et, s, {==})
    case S.Par.all{q, A, C, B, D, pA, pB, et, eu}:
      tg(t, S.All{q, A, B}, u, S.All{q, C, D}, et, eu, {==})
    case S.Par.lam{q, r, f, g, pf, ok, et, eu}:
      tg(t, S.Lam{q, f}, u, S.Lam{r, g}, et, eu, {==})
    case S.Par.ap{q, f, g, x, y, pf, px, et, eu}:
      ng(t, S.Ap{q, f, x}, u, et, s, {==})
    case S.Par.sig{q, A, C, B, D, pA, pB, et, eu}:
      tg(t, S.Sig{q, A, B}, u, S.Sig{q, C, D}, et, eu, {==})
    case S.Par.tup{q, a, c, b, d, pa, pb, et, eu}:
      tg(t, S.Tup{q, a, b}, u, S.Tup{q, c, d}, et, eu, {==})
    case S.Par.prj{h, g, ph, et, eu}:
      tg(t, S.Prj{h}, u, S.Prj{g}, et, eu, {==})
    case S.Par.enu{ks, et, eu}:
      tg(t, S.Enu{ks}, u, S.Enu{ks}, et, eu, {==})
    case S.Par.lab{k, et, eu}:
      tg(t, S.Lab{k}, u, S.Lab{k}, et, eu, {==})
    case S.Par.mat{k, h, g, m, o, ph, pm, et, eu}:
      tg(t, S.Mat{k, h, m}, u, S.Mat{k, g, o}, et, eu, {==})
    case S.Par.efq{et, eu}:
      tg(t, S.Efq{}, u, S.Efq{}, et, eu, {==})
    case S.Par.eql{a, c, b, d, A, U, pa, pb, pT, et, eu}:
      tg(t, S.Eql{a, b, A}, u, S.Eql{c, d, U}, et, eu, {==})
    case S.Par.rfl{et, eu}:
      tg(t, S.Rfl{}, u, S.Rfl{}, et, eu, {==})
    case S.Par.rwt{e, d, P, R, f, g, pe, pP, pf, et, eu}:
      ng(t, S.Rwt{e, P, f}, u, et, s, {==})
    case S.Par.delta{k, A, v, at, closed, et, eu}:
      ng(t, S.Ref{k}, u, et, s, {==})
    case S.Par.unann{x, y, A, px, et, eu}:
      ng(t, S.Ann{x, A}, u, et, s, {==})
    case S.Par.unlet{q, v, w, f, g, pv, pf, et, eu}:
      ng(t, S.Let{q, v, f}, u, et, s, {==})
    case S.Par.beta{q, r, f, g, x, y, pf, px, et, eu}:
      ng(t, S.Ap{q, S.Lam{r, f}, x}, u, et, s, {==})
    case S.Par.split{q, r, h, g, a, c, b, d, ph, pa, pb, et, eu}:
      ng(t, S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}, u, et, s, {==})
    case S.Par.hit{q, k, h, g, m, ph, et, eu}:
      ng(t, S.Ap{q, S.Mat{k, h, m}, S.Lab{k}}, u, et, s, {==})
    case S.Par.miss{q, j, k, h, m, o, ne, pm, et, eu}:
      ng(t, S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}, u, et, s, {==})
    case S.Par.cast{P, f, g, pf, et, eu}:
      ng(t, S.Rwt{S.Rfl{}, P, f}, u, et, s, {==})
    case S.Par.meet{a, c, b, d, pa, pb, et, eu}:
      ng(t, S.Min{a, b}, u, et, s, {==})

def pars.tag(-bk: S.Book, -t: S.Tm, -u: S.Tm, ps: S.Pars<bk, t, u>, +s: {stn(T.tag(t)) == True{} : Bool}) -> {T.tag(t) == T.tag(u) : Nat}:
  match ps:
    case S.Pars.refl{e}:
      Equal.cong(S.Tm, Nat, w => T.tag(w), t, u, e)
    case S.Pars.step{m, +p, rest}:
      Equal.trans(Nat, T.tag(t), T.tag(m), T.tag(u), par.tag(bk, t, m, p, s),
        pars.tag(bk, m, u, rest, (%par.tag(bk, t, m, p, s) : {stn(_) == True{} : Bool}; s)))

def ne(a: Nat, -b: Nat, e: {a == b : Nat}, d: {Nat.is_eq(a, b) == False{} : Bool}) -> Empty:
  %Equal.trans(Bool, True{}, Nat.is_eq(a, a), False{}, N.eq.reflr(a), (%Equal.sym(Nat, a, b, e) : {Nat.is_eq(a, _) == False{} : Bool}; d)) : G.So(_)
  Unit{}

# Two terms of forms that stay, and not the same form, do not convert.
def clash(-bk: S.Book, -x: S.Tm, -y: S.Tm, c: S.Conv<bk, x, y>, +n: Nat, -k: Nat, en: {n == T.tag(x) : Nat}, ek: {T.tag(y) == k : Nat}, sx: {stn(T.tag(x)) == True{} : Bool}, sy: {stn(T.tag(y)) == True{} : Bool}, d: {Nat.is_eq(n, k) == False{} : Bool}) -> Empty:
  match c:
    case S.Conv{m, l, r}:
      ne(n, k, Equal.trans(Nat, n, T.tag(x), k, en, Equal.trans(Nat, T.tag(x), T.tag(m), k, pars.tag(bk, x, m, l, sx), Equal.trans(Nat, T.tag(m), T.tag(y), k, Equal.sym(Nat, T.tag(y), T.tag(m), pars.tag(bk, y, m, r, sy)), ek))), d)

# Equality types
# --------------

def eql.go(-bk: S.Book, -a: S.Tm, -b: S.Tm, -u: S.Tm, +m: S.Tm, pa: S.Par<bk, a, T.c1(m)>, pb: S.Par<bk, b, T.c2(m)>, r: {u == S.Eql{T.c1(u), T.c2(u), T.c3(u)} : S.Tm} & (S.Pars<bk, T.c1(m), T.c1(u)> & S.Pars<bk, T.c2(m), T.c2(u)>)) -> {u == S.Eql{T.c1(u), T.c2(u), T.c3(u)} : S.Tm} & (S.Pars<bk, a, T.c1(u)> & S.Pars<bk, b, T.c2(u)>):
  (eu, (qa, qb)) = r
  (eu, (S.Pars.step{T.c1(m), pa, qa}, S.Pars.step{T.c2(m), pb, qb}))

# A path from an equality type ends at one, its sides at the ends of
# paths from the sides.
def pars.eql(-bk: S.Book, -t: S.Tm, -u: S.Tm, ps: S.Pars<bk, t, u>, -a: S.Tm, -b: S.Tm, -A: S.Tm, +e: {t == S.Eql{a, b, A} : S.Tm}) -> {u == S.Eql{T.c1(u), T.c2(u), T.c3(u)} : S.Tm} & (S.Pars<bk, a, T.c1(u)> & S.Pars<bk, b, T.c2(u)>):
  match ps:
    case S.Pars.refl{k}:
      %Equal.trans(S.Tm, S.Eql{a, b, A}, t, u, Equal.sym(S.Tm, t, S.Eql{a, b, A}, e), k) : ({_ == S.Eql{T.c1(_), T.c2(_), T.c3(_)} : S.Tm} & (S.Pars<bk, a, T.c1(_)> & S.Pars<bk, b, T.c2(_)>))
      ({==}, (S.Pars.refl{{==}}, S.Pars.refl{{==}}))
    case S.Pars.step{+m, +p, rest}:
      eql.go(bk, a, b, u, m,
        V.eql.fst(bk, a, b, A, m, (%e : S.Par<bk, _, m>; p)),
        V.eql.snd(bk, a, b, A, m, (%e : S.Par<bk, _, m>; p)),
        pars.eql(bk, m, u, rest, T.c1(m), T.c2(m), T.c3(m), V.eql.is(bk, a, b, A, m, (%e : S.Par<bk, _, m>; p))))

def conv.eql.go(-bk: S.Book, -a: S.Tm, -b: S.Tm, -x: S.Tm, -y: S.Tm, +m: S.Tm, l: {m == S.Eql{T.c1(m), T.c2(m), T.c3(m)} : S.Tm} & (S.Pars<bk, a, T.c1(m)> & S.Pars<bk, b, T.c2(m)>), r: {m == S.Eql{T.c1(m), T.c2(m), T.c3(m)} : S.Tm} & (S.Pars<bk, x, T.c1(m)> & S.Pars<bk, y, T.c2(m)>)) -> S.Conv<bk, a, x> & S.Conv<bk, b, y>:
  (el, (la, lb)) = l
  (er, (ra, rb)) = r
  (S.Conv{T.c1(m), la, ra}, S.Conv{T.c2(m), lb, rb})

# Two equality types that convert have sides that convert.
def conv.eql(-bk: S.Book, -a: S.Tm, -b: S.Tm, -A: S.Tm, -x: S.Tm, -y: S.Tm, -X: S.Tm, c: S.Conv<bk, S.Eql{a, b, A}, S.Eql{x, y, X}>) -> S.Conv<bk, a, x> & S.Conv<bk, b, y>:
  match c:
    case S.Conv{+m, l, r}:
      conv.eql.go(bk, a, b, x, y, m, pars.eql(bk, S.Eql{a, b, A}, m, l, a, b, A, {==}), pars.eql(bk, S.Eql{x, y, X}, m, r, x, y, X, {==}))

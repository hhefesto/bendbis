import Base
import ../../Spec.bend as S
import ./Tm.bend as T
import ./Inv.bend as V
import ./Par.bend as P
import ./Qmin.bend as Q
import ./Conv.bend as K
import ./Walk.bend as W

# Kinds: only Data fits Data. A kind is Typ{q}, q a quantity; Typ{g} fits
# Typ{h} where g is at least h (S.Qge), and 2n, Data's quantity, is the
# top. So what is at least a quantity that converts with 2n converts with
# 2n (top), and what fits a type that converts with Data converts with
# Data (fits.data). Upstream has this of a claim about every substitution
# (its fits2); here it is a fact about the checker's own rule, Qge, and
# about the meet: a meet computes to 2n only where both its sides do
# (min.two).

# Labels
# ------

# A path from a label ends at it.
def pars.lab(-bk: S.Book, -k: Nat, -a: S.Tm, -u: S.Tm, ps: S.Pars<bk, a, u>, e: {S.Lab{k} == a : S.Tm}) -> {S.Lab{k} == u : S.Tm}:
  match ps:
    case S.Pars.refl{e2}:
      Equal.trans(S.Tm, S.Lab{k}, a, u, e, e2)
    case S.Pars.step{m, p, rest}:
      pars.lab(bk, k, m, u, rest, V.lab.to(bk, k, a, m, e, p))

# Two labels that convert are one.
def conv.lab(-bk: S.Book, -j: Nat, -k: Nat, c: S.Conv<bk, S.Lab{j}, S.Lab{k}>) -> {j == k : Nat}:
  match c:
    case S.Conv{m, l, r}:
      Equal.cong(S.Tm, Nat, z => T.cn(z), S.Lab{j}, S.Lab{k},
        Equal.trans(S.Tm, S.Lab{j}, m, S.Lab{k}, pars.lab(bk, j, S.Lab{j}, m, l, {==}), Equal.sym(S.Tm, S.Lab{k}, m, pars.lab(bk, k, S.Lab{k}, m, r, {==}))))

# What converts with a label computes to it.
def to.lab(-bk: S.Book, -x: S.Tm, -k: Nat, c: S.Conv<bk, x, S.Lab{k}>) -> S.Pars<bk, x, S.Lab{k}>:
  match c:
    case S.Conv{m, l, r}:
      %Equal.sym(S.Tm, S.Lab{k}, m, pars.lab(bk, k, S.Lab{k}, m, r, {==})) : S.Pars<bk, x, _>
      l

def of.lab(-bk: S.Book, -x: S.Tm, k: Nat, ps: S.Pars<bk, x, S.Lab{k}>) -> S.Conv<bk, x, S.Lab{k}>:
  S.Conv{S.Lab{k}, ps, S.Pars.refl{{==}}}

# Kinds
# -----

def typ.go(-bk: S.Book, -a: S.Tm, -u: S.Tm, +m: S.Tm, pa: S.Par<bk, a, T.c1(m)>, r: {u == S.Typ{T.c1(u)} : S.Tm} & S.Pars<bk, T.c1(m), T.c1(u)>) -> {u == S.Typ{T.c1(u)} : S.Tm} & S.Pars<bk, a, T.c1(u)>:
  (eu, qa) = r
  (eu, S.Pars.step{T.c1(m), pa, qa})

# A path from a kind ends at a kind, its quantity at the end of a path
# from the quantity.
def pars.typ(-bk: S.Book, -t: S.Tm, -u: S.Tm, ps: S.Pars<bk, t, u>, -a: S.Tm, +e: {t == S.Typ{a} : S.Tm}) -> {u == S.Typ{T.c1(u)} : S.Tm} & S.Pars<bk, a, T.c1(u)>:
  match ps:
    case S.Pars.refl{k}:
      %Equal.trans(S.Tm, S.Typ{a}, t, u, Equal.sym(S.Tm, t, S.Typ{a}, e), k) : ({_ == S.Typ{T.c1(_)} : S.Tm} & S.Pars<bk, a, T.c1(_)>)
      ({==}, S.Pars.refl{{==}})
    case S.Pars.step{+m, +p, rest}:
      typ.go(bk, a, u, m,
        V.typ.in(bk, a, m, (%e : S.Par<bk, _, m>; p)),
        pars.typ(bk, m, u, rest, T.c1(m), V.typ.is(bk, a, m, (%e : S.Par<bk, _, m>; p))))

def ctyp.go(-bk: S.Book, -a: S.Tm, -b: S.Tm, +m: S.Tm, l: {m == S.Typ{T.c1(m)} : S.Tm} & S.Pars<bk, a, T.c1(m)>, r: {m == S.Typ{T.c1(m)} : S.Tm} & S.Pars<bk, b, T.c1(m)>) -> S.Conv<bk, a, b>:
  (el, la) = l
  (er, rb) = r
  S.Conv{T.c1(m), la, rb}

# Two kinds that convert have quantities that convert,
def conv.typ(-bk: S.Book, -a: S.Tm, -b: S.Tm, c: S.Conv<bk, S.Typ{a}, S.Typ{b}>) -> S.Conv<bk, a, b>:
  match c:
    case S.Conv{+m, l, r}:
      ctyp.go(bk, a, b, m, pars.typ(bk, S.Typ{a}, m, l, a, {==}), pars.typ(bk, S.Typ{b}, m, r, b, {==}))

def typ.pars(-bk: S.Book, -a: S.Tm, -m: S.Tm, ps: S.Pars<bk, a, m>, +a2: S.Tm, +ea: {a2 == a : S.Tm}) -> S.Pars<bk, S.Typ{a}, S.Typ{m}>:
  match ps:
    case S.Pars.refl{e}:
      S.Pars.refl{Equal.cong(S.Tm, S.Tm, z => S.Typ{z}, a, m, e)}
    case S.Pars.step{+n, p, rest}:
      S.Pars.step{S.Typ{n},
        (%ea : S.Par<bk, S.Typ{_}, S.Typ{n}>; S.Par.typ{a2, n, (%Equal.sym(S.Tm, a2, a, ea) : S.Par<bk, _, n>; p), {==}, {==}}),
        typ.pars(bk, n, m, rest, n, {==})}

# and the other way.
def typ.conv(-bk: S.Book, +a: S.Tm, +b: S.Tm, c: S.Conv<bk, a, b>) -> S.Conv<bk, S.Typ{a}, S.Typ{b}>:
  match c:
    case S.Conv{+m, l, r}:
      S.Conv{S.Typ{m}, typ.pars(bk, a, m, l, a, {==}), typ.pars(bk, b, m, r, b, {==})}

# The meet
# --------

# What the meet of c and d is: d where c is 2n, c where d is 2n, 0n or 1n
# by the table, or the two of them, a meet still.
type QM<-c: S.Tm, -d: S.Tm> is Data:
  QM.r{e: {S.qmin(c, d) == d : S.Tm}, ec: {S.Lab{2n} == c : S.Tm}}
  QM.l{e: {S.qmin(c, d) == c : S.Tm}, ed: {S.Lab{2n} == d : S.Tm}}
  QM.lab{k: Nat, e: {S.qmin(c, d) == S.Lab{k} : S.Tm}, ne: {Nat.is_eq(k, 2n) == False{} : Bool}}
  QM.min{e: {S.qmin(c, d) == S.Min{c, d} : S.Tm}}

def qm(+c: S.Tm, +d: S.Tm, vc: Q.QV<c>, vd: Q.QV<d>) -> QM<c, d>:
  match vc vd:
    case Q.QV.q2{+ec} v:
      QM.r{(%ec : {S.qmin(_, d) == d : S.Tm}; Equal.sym(S.Tm, d, S.qmin(S.Lab{2n}, d), Q.q2l(d))), ec}
    case Q.QV.q0{+ec} v:
      QM.lab{0n, (%ec : {S.qmin(_, d) == S.Lab{0n} : S.Tm}; Equal.sym(S.Tm, S.Lab{0n}, S.qmin(S.Lab{0n}, d), Q.q0l(d))), {==}}
    case Q.QV.q1{+ec} Q.QV.q2{+ed}:
      QM.l{(%ed : {S.qmin(c, _) == c : S.Tm}; Equal.sym(S.Tm, c, S.qmin(c, S.Lab{2n}), Q.q2r(c))), ed}
    case Q.QV.q1{+ec} Q.QV.q0{+ed}:
      QM.lab{0n, (%ed : {S.qmin(c, _) == S.Lab{0n} : S.Tm}; Equal.sym(S.Tm, S.Lab{0n}, S.qmin(c, S.Lab{0n}), Q.q0r(c))), {==}}
    case Q.QV.q1{+ec} Q.QV.q1{+ed}:
      QM.lab{1n, (%ec : {S.qmin(_, d) == S.Lab{1n} : S.Tm}; (%ed : {S.qmin(S.Lab{1n}, _) == S.Lab{1n} : S.Tm}; {==})), {==}}
    case Q.QV.q1{ec} Q.QV.no{ed}:
      QM.min{(%ed : {S.qmin.go(S.q.of(c), _, c, d) == S.Min{c, d} : S.Tm}; (%ec : {S.qmin.go(S.q.of(_), None{}, c, d) == S.Min{c, d} : S.Tm}; {==}))}
    case Q.QV.no{+ec} Q.QV.q2{+ed}:
      QM.l{(%ed : {S.qmin(c, _) == c : S.Tm}; Equal.sym(S.Tm, c, S.qmin(c, S.Lab{2n}), Q.q2r(c))), ed}
    case Q.QV.no{+ec} Q.QV.q0{+ed}:
      QM.lab{0n, (%ed : {S.qmin(c, _) == S.Lab{0n} : S.Tm}; Equal.sym(S.Tm, S.Lab{0n}, S.qmin(c, S.Lab{0n}), Q.q0r(c))), {==}}
    case Q.QV.no{ec} Q.QV.q1{ed}:
      QM.min{(%ec : {S.qmin.go(_, S.q.of(d), c, d) == S.Min{c, d} : S.Tm}; (%ed : {S.qmin.go(None{}, S.q.of(_), c, d) == S.Min{c, d} : S.Tm}; {==}))}
    case Q.QV.no{ec} Q.QV.no{ed}:
      QM.min{(%ec : {S.qmin.go(_, S.q.of(d), c, d) == S.Min{c, d} : S.Tm}; (%ed : {S.qmin.go(None{}, _, c, d) == S.Min{c, d} : S.Tm}; {==}))}

# a path, from a term equal to its first, to 2n where it ends
def cast2(-bk: S.Book, -m: S.Tm, -m2: S.Tm, -u: S.Tm, em: {m == m2 : S.Tm}, eu: {u == S.Lab{2n} : S.Tm}, rest: S.Pars<bk, m, u>) -> S.Pars<bk, m2, S.Lab{2n}>:
  %em : S.Pars<bk, _, S.Lab{2n}>
  %eu : S.Pars<bk, m, _>
  rest

# a step on each side, before two paths to 2n
def pre2(-bk: S.Book, -a: S.Tm, -b: S.Tm, +c: S.Tm, +d: S.Tm, pa: S.Par<bk, a, c>, pb: S.Par<bk, b, d>, x: S.Pars<bk, c, S.Lab{2n}> & S.Pars<bk, d, S.Lab{2n}>) -> S.Pars<bk, a, S.Lab{2n}> & S.Pars<bk, b, S.Lab{2n}>:
  (qa, qb) = x
  (S.Pars.step{c, pa, qa}, S.Pars.step{d, pb, qb})

# two paths to 2n, from the two sides of a meet equal to another
def mv2(-bk: S.Book, -m: S.Tm, -c: S.Tm, -d: S.Tm, +em: {m == S.Min{c, d} : S.Tm}, x: S.Pars<bk, T.c1(m), S.Lab{2n}> & S.Pars<bk, T.c2(m), S.Lab{2n}>) -> S.Pars<bk, c, S.Lab{2n}> & S.Pars<bk, d, S.Lab{2n}>:
  (qa, qb) = x
  ((%Equal.cong(S.Tm, S.Tm, z => T.c1(z), m, S.Min{c, d}, em) : S.Pars<bk, _, S.Lab{2n}>; qa),
   (%Equal.cong(S.Tm, S.Tm, z => T.c2(z), m, S.Min{c, d}, em) : S.Pars<bk, _, S.Lab{2n}>; qb))

# The step went into the two sides: by the induction, from there.
def mt.in(-bk: S.Book, -a: S.Tm, -b: S.Tm, +m: S.Tm, e: {m == S.Min{T.c1(m), T.c2(m)} : S.Tm}, pa: S.Par<bk, a, T.c1(m)>, pb: S.Par<bk, b, T.c2(m)>, ih: {m == S.Min{T.c1(m), T.c2(m)} : S.Tm} -> (S.Pars<bk, T.c1(m), S.Lab{2n}> & S.Pars<bk, T.c2(m), S.Lab{2n}>)) -> S.Pars<bk, a, S.Lab{2n}> & S.Pars<bk, b, S.Lab{2n}>:
  pre2(bk, a, b, T.c1(m), T.c2(m), pa, pb, ih(e))

def mt.min(-bk: S.Book, -a: S.Tm, -b: S.Tm, +c: S.Tm, +d: S.Tm, -m: S.Tm, +em: {m == S.Min{c, d} : S.Tm}, pa: S.Par<bk, a, c>, pb: S.Par<bk, b, d>, ih: {m == S.Min{T.c1(m), T.c2(m)} : S.Tm} -> (S.Pars<bk, T.c1(m), S.Lab{2n}> & S.Pars<bk, T.c2(m), S.Lab{2n}>)) -> S.Pars<bk, a, S.Lab{2n}> & S.Pars<bk, b, S.Lab{2n}>:
  pre2(bk, a, b, c, d, pa, pb, mv2(bk, m, c, d, em, ih((%Equal.sym(S.Tm, m, S.Min{c, d}, em) : {_ == S.Min{T.c1(_), T.c2(_)} : S.Tm}; {==}))))

def mt.no(-X: Type, -bk: S.Book, k: Nat, -m: S.Tm, -u: S.Tm, em: {m == S.Lab{k} : S.Tm}, eu: {u == S.Lab{2n} : S.Tm}, rest: S.Pars<bk, m, u>, ne: {Nat.is_eq(k, 2n) == False{} : Bool}) -> X:
  Empty.absurd(X, K.ne(k, 2n, Equal.cong(S.Tm, Nat, z => T.cn(z), S.Lab{k}, S.Lab{2n},
    Equal.trans(S.Tm, S.Lab{k}, u, S.Lab{2n}, pars.lab(bk, k, m, u, rest, Equal.sym(S.Tm, m, S.Lab{k}, em)), eu)), ne))

# The step was the meet of what the two sides stepped to.
def mt.meet(-bk: S.Book, -a: S.Tm, -b: S.Tm, +c: S.Tm, +d: S.Tm, -m: S.Tm, -u: S.Tm, x: QM<c, d>, pa: S.Par<bk, a, c>, pb: S.Par<bk, b, d>, e: {m == S.qmin(c, d) : S.Tm}, ih: {m == S.Min{T.c1(m), T.c2(m)} : S.Tm} -> (S.Pars<bk, T.c1(m), S.Lab{2n}> & S.Pars<bk, T.c2(m), S.Lab{2n}>), rest: S.Pars<bk, m, u>, eu: {u == S.Lab{2n} : S.Tm}) -> S.Pars<bk, a, S.Lab{2n}> & S.Pars<bk, b, S.Lab{2n}>:
  match x:
    case QM.r{e2, ec}:
      (P.one(bk, a, S.Lab{2n}, (%Equal.sym(S.Tm, S.Lab{2n}, c, ec) : S.Par<bk, a, _>; pa)),
       S.Pars.step{d, pb, cast2(bk, m, d, u, Equal.trans(S.Tm, m, S.qmin(c, d), d, e, e2), eu, rest)})
    case QM.l{e2, ed}:
      (S.Pars.step{c, pa, cast2(bk, m, c, u, Equal.trans(S.Tm, m, S.qmin(c, d), c, e, e2), eu, rest)},
       P.one(bk, b, S.Lab{2n}, (%Equal.sym(S.Tm, S.Lab{2n}, d, ed) : S.Par<bk, b, _>; pb)))
    case QM.lab{k, e2, ne}:
      mt.no(S.Pars<bk, a, S.Lab{2n}> & S.Pars<bk, b, S.Lab{2n}>, bk, k, m, u, Equal.trans(S.Tm, m, S.qmin(c, d), S.Lab{k}, e, e2), eu, rest, ne)
    case QM.min{e2}:
      mt.min(bk, a, b, c, d, m, Equal.trans(S.Tm, m, S.qmin(c, d), S.Min{c, d}, e, e2), pa, pb, ih)

def mt.step(-bk: S.Book, -a: S.Tm, -b: S.Tm, +m: S.Tm, -u: S.Tm, iv: V.MinInv<bk, a, b, m>, ih: {m == S.Min{T.c1(m), T.c2(m)} : S.Tm} -> (S.Pars<bk, T.c1(m), S.Lab{2n}> & S.Pars<bk, T.c2(m), S.Lab{2n}>), rest: S.Pars<bk, m, u>, eu: {u == S.Lab{2n} : S.Tm}) -> S.Pars<bk, a, S.Lab{2n}> & S.Pars<bk, b, S.Lab{2n}>:
  match iv:
    case V.MinInv.in{e, pa, pb}:
      mt.in(bk, a, b, m, e, pa, pb, ih)
    case V.MinInv.meet{+c, +d, pa, pb, e}:
      mt.meet(bk, a, b, c, d, m, u, qm(c, d, Q.qv(c), Q.qv(d)), pa, pb, e, ih, rest, eu)

# A meet computes to 2n only where both its sides do. By induction on the
# path: its first step goes into the two sides, or is their meet, which is
# one of them where the other is 2n, and a meet still where neither is a
# quantity.
def min.two(-bk: S.Book, -t0: S.Tm, -u: S.Tm, ps: S.Pars<bk, t0, u>, -a: S.Tm, -b: S.Tm, et: {t0 == S.Min{a, b} : S.Tm}, +eu: {u == S.Lab{2n} : S.Tm}) -> S.Pars<bk, a, S.Lab{2n}> & S.Pars<bk, b, S.Lab{2n}>:
  match ps:
    case S.Pars.refl{e}:
      Empty.absurd(S.Pars<bk, a, S.Lab{2n}> & S.Pars<bk, b, S.Lab{2n}>,
        (%Equal.trans(S.Tm, S.Min{a, b}, t0, S.Lab{2n}, Equal.sym(S.Tm, t0, S.Min{a, b}, et), Equal.trans(S.Tm, t0, u, S.Lab{2n}, e, eu)) : T.At(5n, _); Unit{}))
    case S.Pars.step{+m, p, +rest}:
      mt.step(bk, a, b, m, u, V.inv(bk, S.Min{a, b}, m, (%et : S.Par<bk, _, m>; p)),
        e2 => min.two(bk, m, u, rest, T.c1(m), T.c2(m), e2, eu), rest, eu)

# and where both do, it does: by the meet of 2n and 2n.
def two(-bk: S.Book, +a: S.Tm, +b: S.Tm, pa: S.Pars<bk, a, S.Lab{2n}>, pb: S.Pars<bk, b, S.Lab{2n}>) -> S.Pars<bk, S.Min{a, b}, S.Lab{2n}>:
  K.pars.trans(bk, S.Min{a, b}, S.Min{S.Lab{2n}, b}, S.Lab{2n}, W.pars.plug(bk, W.MinL{b}, a, S.Lab{2n}, pa, a, {==}),
    K.pars.trans(bk, S.Min{S.Lab{2n}, b}, S.Min{S.Lab{2n}, S.Lab{2n}}, S.Lab{2n}, W.pars.plug(bk, W.MinR{S.Lab{2n}}, b, S.Lab{2n}, pb, b, {==}),
      P.one(bk, S.Min{S.Lab{2n}, S.Lab{2n}}, S.Lab{2n}, S.Par.meet{S.Lab{2n}, S.Lab{2n}, S.Lab{2n}, S.Lab{2n}, P.refl(bk, S.Lab{2n}), P.refl(bk, S.Lab{2n}), {==}, {==}})))

# 2n is the top
# -------------

def fst2(-bk: S.Book, -a: S.Tm, -b: S.Tm, x: S.Pars<bk, a, S.Lab{2n}> & S.Pars<bk, b, S.Lab{2n}>) -> S.Pars<bk, a, S.Lab{2n}>:
  (l, r) = x
  l

def snd2(-bk: S.Book, -a: S.Tm, -b: S.Tm, x: S.Pars<bk, a, S.Lab{2n}> & S.Pars<bk, b, S.Lab{2n}>) -> S.Pars<bk, b, S.Lab{2n}>:
  (l, r) = x
  r

# A quantity at least one that converts with 2n converts with 2n. By
# induction on how it is at least it (S.Qge).
def top(+bk: S.Book, -g: S.Tm, -h: S.Tm, ge: S.Qge<bk, g, h>, +c: S.Conv<bk, h, S.Lab{2n}>) -> S.Conv<bk, g, S.Lab{2n}>:
  match ge:
    case S.Qge.top{c0}:
      c0
    case S.Qge.zero{c0}:
      Empty.absurd(S.Conv<bk, g, S.Lab{2n}>, K.ne(0n, 2n, conv.lab(bk, 0n, 2n, K.trans(bk, S.Lab{0n}, h, S.Lab{2n}, K.sym(bk, h, S.Lab{0n}, c0), c)), {==}))
    case S.Qge.one{c0}:
      Empty.absurd(S.Conv<bk, g, S.Lab{2n}>, K.ne(1n, 2n, conv.lab(bk, 1n, 2n, K.trans(bk, S.Lab{1n}, h, S.Lab{2n}, K.sym(bk, h, S.Lab{1n}, c0), c)), {==}))
    case S.Qge.same{c0}:
      K.trans(bk, g, h, S.Lab{2n}, c0, c)
    case S.Qge.both{+a, +b, c0, l, r}:
      K.trans(bk, g, S.Min{a, b}, S.Lab{2n}, c0,
        of.lab(bk, S.Min{a, b}, 2n, two(bk, a, b, to.lab(bk, a, 2n, top(bk, a, h, l, c)), to.lab(bk, b, 2n, top(bk, b, h, r, c)))))
    case S.Qge.left{a, b, c0, l}:
      top(bk, g, a, l, of.lab(bk, a, 2n, fst2(bk, a, b,
        min.two(bk, S.Min{a, b}, S.Lab{2n}, to.lab(bk, S.Min{a, b}, 2n, K.trans(bk, S.Min{a, b}, h, S.Lab{2n}, K.sym(bk, h, S.Min{a, b}, c0), c)), a, b, {==}, {==}))))
    case S.Qge.right{a, b, c0, r}:
      top(bk, g, b, r, of.lab(bk, b, 2n, snd2(bk, a, b,
        min.two(bk, S.Min{a, b}, S.Lab{2n}, to.lab(bk, S.Min{a, b}, 2n, K.trans(bk, S.Min{a, b}, h, S.Lab{2n}, K.sym(bk, h, S.Min{a, b}, c0), c)), a, b, {==}, {==}))))

# Only Data fits Data
# -------------------

# What fits a type that converts with Data converts with Data. By
# induction on the fit: a kind fits a kind by its quantity (top); a set of
# labels and a function type are no kind.
def fits.data(+bk: S.Book, -U: S.Tm, -T0: S.Tm, f: S.Fits<bk, U, T0>, +c: S.Conv<bk, T0, S.T2()>) -> S.Conv<bk, U, S.T2()>:
  match f:
    case S.Fits.conv{c0}:
      K.trans(bk, U, T0, S.T2(), c0, c)
    case S.Fits.typ{+g, +h, ge, eU, eT}:
      %Equal.sym(S.Tm, U, S.Typ{g}, eU) : S.Conv<bk, _, S.T2()>
      typ.conv(bk, g, S.Lab{2n}, top(bk, g, h, ge, conv.typ(bk, h, S.Lab{2n}, (%eT : S.Conv<bk, _, S.T2()>; c))))
    case S.Fits.enu{ks, js, mm, eU, eT}:
      Empty.absurd(S.Conv<bk, U, S.T2()>, K.clash(bk, S.Enu{js}, S.T2(), (%eT : S.Conv<bk, _, S.T2()>; c), 12n, 4n, {==}, {==}, {==}, {==}, {==}))
    case S.Fits.all{q, a, b, x, y, dom, cod, eU, eT}:
      Empty.absurd(S.Conv<bk, U, S.T2()>, K.clash(bk, S.All{q, x, y}, S.T2(), (%eT : S.Conv<bk, _, S.T2()>; c), 6n, 4n, {==}, {==}, {==}, {==}, {==}))
    case S.Fits.trans{m, l, r}:
      fits.data(bk, U, m, l, fits.data(bk, m, T0, r, c))

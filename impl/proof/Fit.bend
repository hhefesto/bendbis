import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Inv.bend as V
import ./Closed.bend as C
import ./Conv.bend as K

# What U fits T says (upstream's fits_at and what follows from it): where
# T converts with a type X whose form stays, U converts with a type Y that
# fits X part by part (At). So what fits a function type is one, domain
# and codomain fitting (fits.all); and what fits a pair type converts with
# it (fits.sig).

# Sets of labels
# --------------

def no.ft(-X: Type, e: {False{} == True{} : Bool}) -> X:
  Empty.absurd(X, (%e : G.So(Bool.not(_)); Unit{}))

def mi.go(b: Bool, +k: Nat, +h: Nat, -t: List<&2, Nat>, -js: List<&2, Nat>, eb: {Nat.is_eq(k, h) == b : Bool}, hj: {S.mem(js, h) == True{} : Bool}, ih: {S.mem(t, k) == True{} : Bool} -> {S.mem(js, k) == True{} : Bool}, m: {Bool.or(b, S.mem(t, k)) == True{} : Bool}) -> {S.mem(js, k) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Nat, k, h, N.eq.yes(k, h, eb)) : {S.mem(js, _) == True{} : Bool}
      hj
    case False{}:
      ih(m)

# A label of ks is a label of js, where ks is within js.
def mem.in(ks: List<&2, Nat>, +js: List<&2, Nat>, +k: Nat, +w: {S.within(ks, js) == True{} : Bool}) -> {S.mem(ks, k) == True{} : Bool} -> {S.mem(js, k) == True{} : Bool}:
  match ks:
    case Nil{}:
      m => no.ft({S.mem(js, k) == True{} : Bool}, m)
    case Con{+h, +t}:
      m => mi.go(Nat.is_eq(k, h), k, h, t, js, {==}, G.and.l(S.mem(js, h), S.within(t, js), w), mem.in(t, js, k, G.and.r(S.mem(js, h), S.within(t, js), w)), m)

# Within is transitive.
def within.trans(ks: List<&2, Nat>, +js: List<&2, Nat>, +ls: List<&2, Nat>, +w1: {S.within(ks, js) == True{} : Bool}, +w2: {S.within(js, ls) == True{} : Bool}) -> {S.within(ks, ls) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      C.and.i(S.mem(ls, h), S.within(t, ls), mem.in(js, ls, h, w2)(G.and.l(S.mem(js, h), S.within(t, js), w1)), within.trans(t, js, ls, G.and.r(S.mem(js, h), S.within(t, js), w1), w2))

def md.go(b1: Bool, b2: Bool, +j: Nat, +h: Nat, +k: Nat, -t: List<&2, Nat>, e1: {Nat.is_eq(h, k) == b1 : Bool}, e2: {Nat.is_eq(j, h) == b2 : Bool}, ne: {Nat.is_eq(j, k) == False{} : Bool}, ih: {S.mem(t, j) == True{} : Bool} -> {S.mem(S.del(t, k), j) == True{} : Bool}, m: {Bool.or(b2, S.mem(t, j)) == True{} : Bool}) -> {S.mem(S.del.if(b1, h, t, S.del(t, k)), j) == True{} : Bool}:
  match b1 b2:
    case True{} True{}:
      Empty.absurd({S.mem(S.del.if(True{}, h, t, S.del(t, k)), j) == True{} : Bool}, K.ne(j, k, Equal.trans(Nat, j, h, k, N.eq.yes(j, h, e2), N.eq.yes(h, k, e1)), ne))
    case True{} False{}:
      m
    case False{} True{}:
      %Equal.sym(Bool, Nat.is_eq(j, h), True{}, e2) : {Bool.or(_, S.mem(S.del(t, k), j)) == True{} : Bool}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, Nat.is_eq(j, h), False{}, e2) : {Bool.or(_, S.mem(S.del(t, k), j)) == True{} : Bool}
      ih(m)

# A label of ks other than k is a label of ks without k.
def mem.del(ks: List<&2, Nat>, +k: Nat, +j: Nat, +ne: {Nat.is_eq(j, k) == False{} : Bool}) -> {S.mem(ks, j) == True{} : Bool} -> {S.mem(S.del(ks, k), j) == True{} : Bool}:
  match ks:
    case Nil{}:
      m => no.ft({False{} == True{} : Bool}, m)
    case Con{+h, +t}:
      m => md.go(Nat.is_eq(h, k), Nat.is_eq(j, h), j, h, k, t, {==}, {==}, ne, mem.del(t, k, j, ne), m)

# Forms
# -----

# the labels of a set of labels
def ce(t: S.Tm) -> List<&2, Nat>:
  match t:
    case S.Enu{ks}:
      ks
    case o:
      []

# A term whose form is a function type's is a function type; so of a pair
# type and of a set of labels.
def all.form(+X: S.Tm, e: {6n == T.tag(X) : Nat}) -> {X == S.All{T.cq(X), T.c1(X), T.c2(X)} : S.Tm}:
  match X:
    case S.Var{i}:
      Empty.absurd({S.Var{i} == S.All{T.cq(S.Var{i}), T.c1(S.Var{i}), T.c2(S.Var{i})} : S.Tm}, K.ne(6n, 0n, e, {==}))
    case S.Ref{k}:
      Empty.absurd({S.Ref{k} == S.All{T.cq(S.Ref{k}), T.c1(S.Ref{k}), T.c2(S.Ref{k})} : S.Tm}, K.ne(6n, 1n, e, {==}))
    case S.Ann{x, A}:
      Empty.absurd({S.Ann{x, A} == S.All{T.cq(S.Ann{x, A}), T.c1(S.Ann{x, A}), T.c2(S.Ann{x, A})} : S.Tm}, K.ne(6n, 2n, e, {==}))
    case S.Let{q, v, f}:
      Empty.absurd({S.Let{q, v, f} == S.All{T.cq(S.Let{q, v, f}), T.c1(S.Let{q, v, f}), T.c2(S.Let{q, v, f})} : S.Tm}, K.ne(6n, 3n, e, {==}))
    case S.Typ{q}:
      Empty.absurd({S.Typ{q} == S.All{T.cq(S.Typ{q}), T.c1(S.Typ{q}), T.c2(S.Typ{q})} : S.Tm}, K.ne(6n, 4n, e, {==}))
    case S.Min{a, b}:
      Empty.absurd({S.Min{a, b} == S.All{T.cq(S.Min{a, b}), T.c1(S.Min{a, b}), T.c2(S.Min{a, b})} : S.Tm}, K.ne(6n, 5n, e, {==}))
    case S.All{q, A, B}:
      {==}
    case S.Lam{q, f}:
      Empty.absurd({S.Lam{q, f} == S.All{T.cq(S.Lam{q, f}), T.c1(S.Lam{q, f}), T.c2(S.Lam{q, f})} : S.Tm}, K.ne(6n, 7n, e, {==}))
    case S.Ap{q, f, x}:
      Empty.absurd({S.Ap{q, f, x} == S.All{T.cq(S.Ap{q, f, x}), T.c1(S.Ap{q, f, x}), T.c2(S.Ap{q, f, x})} : S.Tm}, K.ne(6n, 8n, e, {==}))
    case S.Sig{q, A, B}:
      Empty.absurd({S.Sig{q, A, B} == S.All{T.cq(S.Sig{q, A, B}), T.c1(S.Sig{q, A, B}), T.c2(S.Sig{q, A, B})} : S.Tm}, K.ne(6n, 9n, e, {==}))
    case S.Tup{q, a, b}:
      Empty.absurd({S.Tup{q, a, b} == S.All{T.cq(S.Tup{q, a, b}), T.c1(S.Tup{q, a, b}), T.c2(S.Tup{q, a, b})} : S.Tm}, K.ne(6n, 10n, e, {==}))
    case S.Prj{h}:
      Empty.absurd({S.Prj{h} == S.All{T.cq(S.Prj{h}), T.c1(S.Prj{h}), T.c2(S.Prj{h})} : S.Tm}, K.ne(6n, 11n, e, {==}))
    case S.Enu{ks}:
      Empty.absurd({S.Enu{ks} == S.All{T.cq(S.Enu{ks}), T.c1(S.Enu{ks}), T.c2(S.Enu{ks})} : S.Tm}, K.ne(6n, 12n, e, {==}))
    case S.Lab{k}:
      Empty.absurd({S.Lab{k} == S.All{T.cq(S.Lab{k}), T.c1(S.Lab{k}), T.c2(S.Lab{k})} : S.Tm}, K.ne(6n, 13n, e, {==}))
    case S.Mat{k, h, m}:
      Empty.absurd({S.Mat{k, h, m} == S.All{T.cq(S.Mat{k, h, m}), T.c1(S.Mat{k, h, m}), T.c2(S.Mat{k, h, m})} : S.Tm}, K.ne(6n, 14n, e, {==}))
    case S.Efq{}:
      Empty.absurd({S.Efq{} == S.All{T.cq(S.Efq{}), T.c1(S.Efq{}), T.c2(S.Efq{})} : S.Tm}, K.ne(6n, 15n, e, {==}))
    case S.Eql{a, b, A}:
      Empty.absurd({S.Eql{a, b, A} == S.All{T.cq(S.Eql{a, b, A}), T.c1(S.Eql{a, b, A}), T.c2(S.Eql{a, b, A})} : S.Tm}, K.ne(6n, 16n, e, {==}))
    case S.Rfl{}:
      Empty.absurd({S.Rfl{} == S.All{T.cq(S.Rfl{}), T.c1(S.Rfl{}), T.c2(S.Rfl{})} : S.Tm}, K.ne(6n, 17n, e, {==}))
    case S.Rwt{e2, P, f}:
      Empty.absurd({S.Rwt{e2, P, f} == S.All{T.cq(S.Rwt{e2, P, f}), T.c1(S.Rwt{e2, P, f}), T.c2(S.Rwt{e2, P, f})} : S.Tm}, K.ne(6n, 18n, e, {==}))

def sig.form(+X: S.Tm, e: {9n == T.tag(X) : Nat}) -> {X == S.Sig{T.cq(X), T.c1(X), T.c2(X)} : S.Tm}:
  match X:
    case S.Var{i}:
      Empty.absurd({S.Var{i} == S.Sig{T.cq(S.Var{i}), T.c1(S.Var{i}), T.c2(S.Var{i})} : S.Tm}, K.ne(9n, 0n, e, {==}))
    case S.Ref{k}:
      Empty.absurd({S.Ref{k} == S.Sig{T.cq(S.Ref{k}), T.c1(S.Ref{k}), T.c2(S.Ref{k})} : S.Tm}, K.ne(9n, 1n, e, {==}))
    case S.Ann{x, A}:
      Empty.absurd({S.Ann{x, A} == S.Sig{T.cq(S.Ann{x, A}), T.c1(S.Ann{x, A}), T.c2(S.Ann{x, A})} : S.Tm}, K.ne(9n, 2n, e, {==}))
    case S.Let{q, v, f}:
      Empty.absurd({S.Let{q, v, f} == S.Sig{T.cq(S.Let{q, v, f}), T.c1(S.Let{q, v, f}), T.c2(S.Let{q, v, f})} : S.Tm}, K.ne(9n, 3n, e, {==}))
    case S.Typ{q}:
      Empty.absurd({S.Typ{q} == S.Sig{T.cq(S.Typ{q}), T.c1(S.Typ{q}), T.c2(S.Typ{q})} : S.Tm}, K.ne(9n, 4n, e, {==}))
    case S.Min{a, b}:
      Empty.absurd({S.Min{a, b} == S.Sig{T.cq(S.Min{a, b}), T.c1(S.Min{a, b}), T.c2(S.Min{a, b})} : S.Tm}, K.ne(9n, 5n, e, {==}))
    case S.All{q, A, B}:
      Empty.absurd({S.All{q, A, B} == S.Sig{T.cq(S.All{q, A, B}), T.c1(S.All{q, A, B}), T.c2(S.All{q, A, B})} : S.Tm}, K.ne(9n, 6n, e, {==}))
    case S.Lam{q, f}:
      Empty.absurd({S.Lam{q, f} == S.Sig{T.cq(S.Lam{q, f}), T.c1(S.Lam{q, f}), T.c2(S.Lam{q, f})} : S.Tm}, K.ne(9n, 7n, e, {==}))
    case S.Ap{q, f, x}:
      Empty.absurd({S.Ap{q, f, x} == S.Sig{T.cq(S.Ap{q, f, x}), T.c1(S.Ap{q, f, x}), T.c2(S.Ap{q, f, x})} : S.Tm}, K.ne(9n, 8n, e, {==}))
    case S.Sig{q, A, B}:
      {==}
    case S.Tup{q, a, b}:
      Empty.absurd({S.Tup{q, a, b} == S.Sig{T.cq(S.Tup{q, a, b}), T.c1(S.Tup{q, a, b}), T.c2(S.Tup{q, a, b})} : S.Tm}, K.ne(9n, 10n, e, {==}))
    case S.Prj{h}:
      Empty.absurd({S.Prj{h} == S.Sig{T.cq(S.Prj{h}), T.c1(S.Prj{h}), T.c2(S.Prj{h})} : S.Tm}, K.ne(9n, 11n, e, {==}))
    case S.Enu{ks}:
      Empty.absurd({S.Enu{ks} == S.Sig{T.cq(S.Enu{ks}), T.c1(S.Enu{ks}), T.c2(S.Enu{ks})} : S.Tm}, K.ne(9n, 12n, e, {==}))
    case S.Lab{k}:
      Empty.absurd({S.Lab{k} == S.Sig{T.cq(S.Lab{k}), T.c1(S.Lab{k}), T.c2(S.Lab{k})} : S.Tm}, K.ne(9n, 13n, e, {==}))
    case S.Mat{k, h, m}:
      Empty.absurd({S.Mat{k, h, m} == S.Sig{T.cq(S.Mat{k, h, m}), T.c1(S.Mat{k, h, m}), T.c2(S.Mat{k, h, m})} : S.Tm}, K.ne(9n, 14n, e, {==}))
    case S.Efq{}:
      Empty.absurd({S.Efq{} == S.Sig{T.cq(S.Efq{}), T.c1(S.Efq{}), T.c2(S.Efq{})} : S.Tm}, K.ne(9n, 15n, e, {==}))
    case S.Eql{a, b, A}:
      Empty.absurd({S.Eql{a, b, A} == S.Sig{T.cq(S.Eql{a, b, A}), T.c1(S.Eql{a, b, A}), T.c2(S.Eql{a, b, A})} : S.Tm}, K.ne(9n, 16n, e, {==}))
    case S.Rfl{}:
      Empty.absurd({S.Rfl{} == S.Sig{T.cq(S.Rfl{}), T.c1(S.Rfl{}), T.c2(S.Rfl{})} : S.Tm}, K.ne(9n, 17n, e, {==}))
    case S.Rwt{e2, P, f}:
      Empty.absurd({S.Rwt{e2, P, f} == S.Sig{T.cq(S.Rwt{e2, P, f}), T.c1(S.Rwt{e2, P, f}), T.c2(S.Rwt{e2, P, f})} : S.Tm}, K.ne(9n, 18n, e, {==}))

def enu.form(+X: S.Tm, e: {12n == T.tag(X) : Nat}) -> {X == S.Enu{ce(X)} : S.Tm}:
  match X:
    case S.Var{i}:
      Empty.absurd({S.Var{i} == S.Enu{ce(S.Var{i})} : S.Tm}, K.ne(12n, 0n, e, {==}))
    case S.Ref{k}:
      Empty.absurd({S.Ref{k} == S.Enu{ce(S.Ref{k})} : S.Tm}, K.ne(12n, 1n, e, {==}))
    case S.Ann{x, A}:
      Empty.absurd({S.Ann{x, A} == S.Enu{ce(S.Ann{x, A})} : S.Tm}, K.ne(12n, 2n, e, {==}))
    case S.Let{q, v, f}:
      Empty.absurd({S.Let{q, v, f} == S.Enu{ce(S.Let{q, v, f})} : S.Tm}, K.ne(12n, 3n, e, {==}))
    case S.Typ{q}:
      Empty.absurd({S.Typ{q} == S.Enu{ce(S.Typ{q})} : S.Tm}, K.ne(12n, 4n, e, {==}))
    case S.Min{a, b}:
      Empty.absurd({S.Min{a, b} == S.Enu{ce(S.Min{a, b})} : S.Tm}, K.ne(12n, 5n, e, {==}))
    case S.All{q, A, B}:
      Empty.absurd({S.All{q, A, B} == S.Enu{ce(S.All{q, A, B})} : S.Tm}, K.ne(12n, 6n, e, {==}))
    case S.Lam{q, f}:
      Empty.absurd({S.Lam{q, f} == S.Enu{ce(S.Lam{q, f})} : S.Tm}, K.ne(12n, 7n, e, {==}))
    case S.Ap{q, f, x}:
      Empty.absurd({S.Ap{q, f, x} == S.Enu{ce(S.Ap{q, f, x})} : S.Tm}, K.ne(12n, 8n, e, {==}))
    case S.Sig{q, A, B}:
      Empty.absurd({S.Sig{q, A, B} == S.Enu{ce(S.Sig{q, A, B})} : S.Tm}, K.ne(12n, 9n, e, {==}))
    case S.Tup{q, a, b}:
      Empty.absurd({S.Tup{q, a, b} == S.Enu{ce(S.Tup{q, a, b})} : S.Tm}, K.ne(12n, 10n, e, {==}))
    case S.Prj{h}:
      Empty.absurd({S.Prj{h} == S.Enu{ce(S.Prj{h})} : S.Tm}, K.ne(12n, 11n, e, {==}))
    case S.Enu{ks}:
      {==}
    case S.Lab{k}:
      Empty.absurd({S.Lab{k} == S.Enu{ce(S.Lab{k})} : S.Tm}, K.ne(12n, 13n, e, {==}))
    case S.Mat{k, h, m}:
      Empty.absurd({S.Mat{k, h, m} == S.Enu{ce(S.Mat{k, h, m})} : S.Tm}, K.ne(12n, 14n, e, {==}))
    case S.Efq{}:
      Empty.absurd({S.Efq{} == S.Enu{ce(S.Efq{})} : S.Tm}, K.ne(12n, 15n, e, {==}))
    case S.Eql{a, b, A}:
      Empty.absurd({S.Eql{a, b, A} == S.Enu{ce(S.Eql{a, b, A})} : S.Tm}, K.ne(12n, 16n, e, {==}))
    case S.Rfl{}:
      Empty.absurd({S.Rfl{} == S.Enu{ce(S.Rfl{})} : S.Tm}, K.ne(12n, 17n, e, {==}))
    case S.Rwt{e2, P, f}:
      Empty.absurd({S.Rwt{e2, P, f} == S.Enu{ce(S.Rwt{e2, P, f})} : S.Tm}, K.ne(12n, 18n, e, {==}))

# Two terms that step to one, both of forms that stay, are of one form.
def tag.of(-bk: S.Book, -a: S.Tm, -X: S.Tm, -m: S.Tm, l: S.Pars<bk, a, m>, r: S.Pars<bk, X, m>, +sa: {K.stn(T.tag(a)) == True{} : Bool}, +sx: {K.stn(T.tag(X)) == True{} : Bool}) -> {T.tag(a) == T.tag(X) : Nat}:
  Equal.trans(Nat, T.tag(a), T.tag(m), T.tag(X), K.pars.tag(bk, a, m, l, sa), Equal.sym(Nat, T.tag(X), T.tag(m), K.pars.tag(bk, X, m, r, sx)))

def conv.tag(-bk: S.Book, -a: S.Tm, -b: S.Tm, c: S.Conv<bk, a, b>, +sa: {K.stn(T.tag(a)) == True{} : Bool}, +sb: {K.stn(T.tag(b)) == True{} : Bool}) -> {T.tag(a) == T.tag(b) : Nat}:
  match c:
    case S.Conv{m, l, r}:
      tag.of(bk, a, b, m, l, r, sa, sb)

# Function types and pair types
# -----------------------------

def all.go(-bk: S.Book, -q: S.Q, -A: S.Tm, -B: S.Tm, -u: S.Tm, +m: S.Tm, pa: S.Par<bk, A, T.c1(m)>, pb: S.Par<bk, B, T.c2(m)>, r: {u == S.All{q, T.c1(u), T.c2(u)} : S.Tm} & (S.Pars<bk, T.c1(m), T.c1(u)> & S.Pars<bk, T.c2(m), T.c2(u)>)) -> {u == S.All{q, T.c1(u), T.c2(u)} : S.Tm} & (S.Pars<bk, A, T.c1(u)> & S.Pars<bk, B, T.c2(u)>):
  (eu, (qa, qb)) = r
  (eu, (S.Pars.step{T.c1(m), pa, qa}, S.Pars.step{T.c2(m), pb, qb}))

def pars.all(-bk: S.Book, -t: S.Tm, -u: S.Tm, ps: S.Pars<bk, t, u>, -q: S.Q, -A: S.Tm, -B: S.Tm, +e: {t == S.All{q, A, B} : S.Tm}) -> {u == S.All{q, T.c1(u), T.c2(u)} : S.Tm} & (S.Pars<bk, A, T.c1(u)> & S.Pars<bk, B, T.c2(u)>):
  match ps:
    case S.Pars.refl{k}:
      %Equal.trans(S.Tm, S.All{q, A, B}, t, u, Equal.sym(S.Tm, t, S.All{q, A, B}, e), k) : ({_ == S.All{q, T.c1(_), T.c2(_)} : S.Tm} & (S.Pars<bk, A, T.c1(_)> & S.Pars<bk, B, T.c2(_)>))
      ({==}, (S.Pars.refl{{==}}, S.Pars.refl{{==}}))
    case S.Pars.step{+m, +p, rest}:
      all.go(bk, q, A, B, u, m,
        V.all.fst(bk, q, A, B, m, (%e : S.Par<bk, _, m>; p)),
        V.all.snd(bk, q, A, B, m, (%e : S.Par<bk, _, m>; p)),
        pars.all(bk, m, u, rest, q, T.c1(m), T.c2(m), V.all.is(bk, q, A, B, m, (%e : S.Par<bk, _, m>; p))))

def all.fin(-bk: S.Book, -q: S.Q, -C: S.Tm, -D: S.Tm, -X: S.Tm, +m: S.Tm, l: {m == S.All{q, T.c1(m), T.c2(m)} : S.Tm} & (S.Pars<bk, C, T.c1(m)> & S.Pars<bk, D, T.c2(m)>), r: {m == S.All{T.cq(X), T.c1(m), T.c2(m)} : S.Tm} & (S.Pars<bk, T.c1(X), T.c1(m)> & S.Pars<bk, T.c2(X), T.c2(m)>), ex: {X == S.All{T.cq(X), T.c1(X), T.c2(X)} : S.Tm}) -> {X == S.All{q, T.c1(X), T.c2(X)} : S.Tm} & (S.Conv<bk, C, T.c1(X)> & S.Conv<bk, D, T.c2(X)>):
  (el, (lc, ld)) = l
  (er, (rc, rd)) = r
  ((%Equal.trans(S.Q, T.cq(X), T.cq(m), q, Equal.sym(S.Q, T.cq(m), T.cq(X), Equal.cong(S.Tm, S.Q, w => T.cq(w), m, S.All{T.cq(X), T.c1(m), T.c2(m)}, er)), Equal.cong(S.Tm, S.Q, w => T.cq(w), m, S.All{q, T.c1(m), T.c2(m)}, el)) : {X == S.All{_, T.c1(X), T.c2(X)} : S.Tm}; ex),
   (S.Conv{T.c1(m), lc, rc}, S.Conv{T.c2(m), ld, rd}))

# What converts with a all type and keeps its form is a all type, at the same
# quantity, part by part.
def conv.all.r(-bk: S.Book, -q: S.Q, -C: S.Tm, -D: S.Tm, +X: S.Tm, c: S.Conv<bk, S.All{q, C, D}, X>, +sx: {K.stn(T.tag(X)) == True{} : Bool}) -> {X == S.All{q, T.c1(X), T.c2(X)} : S.Tm} & (S.Conv<bk, C, T.c1(X)> & S.Conv<bk, D, T.c2(X)>):
  match c:
    case S.Conv{+m, +l, +r}:
      all.fin(bk, q, C, D, X, m,
        pars.all(bk, S.All{q, C, D}, m, l, q, C, D, {==}),
        pars.all(bk, X, m, r, T.cq(X), T.c1(X), T.c2(X), all.form(X, tag.of(bk, S.All{q, C, D}, X, m, l, r, {==}, sx))),
        all.form(X, tag.of(bk, S.All{q, C, D}, X, m, l, r, {==}, sx)))

def call.fin(-bk: S.Book, -q: S.Q, -A: S.Tm, -B: S.Tm, -p: S.Q, -C: S.Tm, -D: S.Tm, x: {S.All{p, C, D} == S.All{q, C, D} : S.Tm} & (S.Conv<bk, A, C> & S.Conv<bk, B, D>)) -> {p == q : S.Q} & (S.Conv<bk, A, C> & S.Conv<bk, B, D>):
  (e, cs) = x
  (Equal.cong(S.Tm, S.Q, w => T.cq(w), S.All{p, C, D}, S.All{q, C, D}, e), cs)

# Two all types that convert are at one quantity, and their parts convert
# (upstream's conv_bin).
def conv.all(-bk: S.Book, -q: S.Q, -A: S.Tm, -B: S.Tm, +p: S.Q, +C: S.Tm, +D: S.Tm, c: S.Conv<bk, S.All{q, A, B}, S.All{p, C, D}>) -> {p == q : S.Q} & (S.Conv<bk, A, C> & S.Conv<bk, B, D>):
  call.fin(bk, q, A, B, p, C, D, conv.all.r(bk, q, A, B, S.All{p, C, D}, c, {==}))

def sig.go(-bk: S.Book, -q: S.Q, -A: S.Tm, -B: S.Tm, -u: S.Tm, +m: S.Tm, pa: S.Par<bk, A, T.c1(m)>, pb: S.Par<bk, B, T.c2(m)>, r: {u == S.Sig{q, T.c1(u), T.c2(u)} : S.Tm} & (S.Pars<bk, T.c1(m), T.c1(u)> & S.Pars<bk, T.c2(m), T.c2(u)>)) -> {u == S.Sig{q, T.c1(u), T.c2(u)} : S.Tm} & (S.Pars<bk, A, T.c1(u)> & S.Pars<bk, B, T.c2(u)>):
  (eu, (qa, qb)) = r
  (eu, (S.Pars.step{T.c1(m), pa, qa}, S.Pars.step{T.c2(m), pb, qb}))

def pars.sig(-bk: S.Book, -t: S.Tm, -u: S.Tm, ps: S.Pars<bk, t, u>, -q: S.Q, -A: S.Tm, -B: S.Tm, +e: {t == S.Sig{q, A, B} : S.Tm}) -> {u == S.Sig{q, T.c1(u), T.c2(u)} : S.Tm} & (S.Pars<bk, A, T.c1(u)> & S.Pars<bk, B, T.c2(u)>):
  match ps:
    case S.Pars.refl{k}:
      %Equal.trans(S.Tm, S.Sig{q, A, B}, t, u, Equal.sym(S.Tm, t, S.Sig{q, A, B}, e), k) : ({_ == S.Sig{q, T.c1(_), T.c2(_)} : S.Tm} & (S.Pars<bk, A, T.c1(_)> & S.Pars<bk, B, T.c2(_)>))
      ({==}, (S.Pars.refl{{==}}, S.Pars.refl{{==}}))
    case S.Pars.step{+m, +p, rest}:
      sig.go(bk, q, A, B, u, m,
        V.sig.fst(bk, q, A, B, m, (%e : S.Par<bk, _, m>; p)),
        V.sig.snd(bk, q, A, B, m, (%e : S.Par<bk, _, m>; p)),
        pars.sig(bk, m, u, rest, q, T.c1(m), T.c2(m), V.sig.is(bk, q, A, B, m, (%e : S.Par<bk, _, m>; p))))

def sig.fin(-bk: S.Book, -q: S.Q, -C: S.Tm, -D: S.Tm, -X: S.Tm, +m: S.Tm, l: {m == S.Sig{q, T.c1(m), T.c2(m)} : S.Tm} & (S.Pars<bk, C, T.c1(m)> & S.Pars<bk, D, T.c2(m)>), r: {m == S.Sig{T.cq(X), T.c1(m), T.c2(m)} : S.Tm} & (S.Pars<bk, T.c1(X), T.c1(m)> & S.Pars<bk, T.c2(X), T.c2(m)>), ex: {X == S.Sig{T.cq(X), T.c1(X), T.c2(X)} : S.Tm}) -> {X == S.Sig{q, T.c1(X), T.c2(X)} : S.Tm} & (S.Conv<bk, C, T.c1(X)> & S.Conv<bk, D, T.c2(X)>):
  (el, (lc, ld)) = l
  (er, (rc, rd)) = r
  ((%Equal.trans(S.Q, T.cq(X), T.cq(m), q, Equal.sym(S.Q, T.cq(m), T.cq(X), Equal.cong(S.Tm, S.Q, w => T.cq(w), m, S.Sig{T.cq(X), T.c1(m), T.c2(m)}, er)), Equal.cong(S.Tm, S.Q, w => T.cq(w), m, S.Sig{q, T.c1(m), T.c2(m)}, el)) : {X == S.Sig{_, T.c1(X), T.c2(X)} : S.Tm}; ex),
   (S.Conv{T.c1(m), lc, rc}, S.Conv{T.c2(m), ld, rd}))

# What converts with a sig type and keeps its form is a sig type, at the same
# quantity, part by part.
def conv.sig.r(-bk: S.Book, -q: S.Q, -C: S.Tm, -D: S.Tm, +X: S.Tm, c: S.Conv<bk, S.Sig{q, C, D}, X>, +sx: {K.stn(T.tag(X)) == True{} : Bool}) -> {X == S.Sig{q, T.c1(X), T.c2(X)} : S.Tm} & (S.Conv<bk, C, T.c1(X)> & S.Conv<bk, D, T.c2(X)>):
  match c:
    case S.Conv{+m, +l, +r}:
      sig.fin(bk, q, C, D, X, m,
        pars.sig(bk, S.Sig{q, C, D}, m, l, q, C, D, {==}),
        pars.sig(bk, X, m, r, T.cq(X), T.c1(X), T.c2(X), sig.form(X, tag.of(bk, S.Sig{q, C, D}, X, m, l, r, {==}, sx))),
        sig.form(X, tag.of(bk, S.Sig{q, C, D}, X, m, l, r, {==}, sx)))

def csig.fin(-bk: S.Book, -q: S.Q, -A: S.Tm, -B: S.Tm, -p: S.Q, -C: S.Tm, -D: S.Tm, x: {S.Sig{p, C, D} == S.Sig{q, C, D} : S.Tm} & (S.Conv<bk, A, C> & S.Conv<bk, B, D>)) -> {p == q : S.Q} & (S.Conv<bk, A, C> & S.Conv<bk, B, D>):
  (e, cs) = x
  (Equal.cong(S.Tm, S.Q, w => T.cq(w), S.Sig{p, C, D}, S.Sig{q, C, D}, e), cs)

# Two sig types that convert are at one quantity, and their parts convert
# (upstream's conv_bin).
def conv.sig(-bk: S.Book, -q: S.Q, -A: S.Tm, -B: S.Tm, +p: S.Q, +C: S.Tm, +D: S.Tm, c: S.Conv<bk, S.Sig{q, A, B}, S.Sig{p, C, D}>) -> {p == q : S.Q} & (S.Conv<bk, A, C> & S.Conv<bk, B, D>):
  csig.fin(bk, q, A, B, p, C, D, conv.sig.r(bk, q, A, B, S.Sig{p, C, D}, c, {==}))

# Sets of labels
# --------------

def pars.enu(-bk: S.Book, -t: S.Tm, -u: S.Tm, ps: S.Pars<bk, t, u>, -ks: List<&2, Nat>, e: {t == S.Enu{ks} : S.Tm}) -> {u == S.Enu{ks} : S.Tm}:
  match ps:
    case S.Pars.refl{k}:
      Equal.trans(S.Tm, u, t, S.Enu{ks}, Equal.sym(S.Tm, t, u, k), e)
    case S.Pars.step{m, p, rest}:
      pars.enu(bk, m, u, rest, ks, V.enu.is(bk, ks, m, (%e : S.Par<bk, _, m>; p)))

# What converts with a set of labels and keeps its form is that set.
def conv.enu.r(-bk: S.Book, -js: List<&2, Nat>, +X: S.Tm, c: S.Conv<bk, S.Enu{js}, X>, +sx: {K.stn(T.tag(X)) == True{} : Bool}) -> {X == S.Enu{js} : S.Tm}:
  match c:
    case S.Conv{m, +l, +r}:
      Equal.trans(S.Tm, X, S.Enu{ce(X)}, S.Enu{js}, enu.form(X, tag.of(bk, S.Enu{js}, X, m, l, r, {==}, sx)),
        Equal.trans(S.Tm, S.Enu{ce(X)}, m, S.Enu{js},
          Equal.sym(S.Tm, m, S.Enu{ce(X)}, pars.enu(bk, X, m, r, ce(X), enu.form(X, tag.of(bk, S.Enu{js}, X, m, l, r, {==}, sx)))),
          pars.enu(bk, S.Enu{js}, m, l, js, {==})))

def conv.enu(-bk: S.Book, -ks: List<&2, Nat>, +js: List<&2, Nat>, c: S.Conv<bk, S.Enu{ks}, S.Enu{js}>) -> {js == ks : List<&2, Nat>}:
  Equal.cong(S.Tm, List<&2, Nat>, w => ce(w), S.Enu{js}, S.Enu{ks}, conv.enu.r(bk, ks, S.Enu{js}, c, {==}))

# Fitting, part by part
# ---------------------

# Y fits X part by part: they are one type; or kinds, Y fitting X; or
# sets of labels, Y's within X's; or function types at one quantity, X's
# domain fitting Y's and Y's codomain X's.
type At<-bk: S.Book, -Y: S.Tm, -X: S.Tm> is Data:
  At.refl{e: {Y == X : S.Tm}}
  At.typ{f: S.Fits<bk, Y, X>, tY: {T.tag(Y) == 4n : Nat}, tX: {T.tag(X) == 4n : Nat}}
  At.enu{ks: List<&2, Nat>, js: List<&2, Nat>, mm: {S.within(ks, js) == True{} : Bool}, eY: {Y == S.Enu{ks} : S.Tm}, eX: {X == S.Enu{js} : S.Tm}}
  At.all{q: S.Q, A: S.Tm, B: S.Tm, C: S.Tm, D: S.Tm, dom: S.Fits<bk, C, A>, cod: S.Fits<bk, B, D>, eY: {Y == S.All{q, A, B} : S.Tm}, eX: {X == S.All{q, C, D} : S.Tm}}

# The two are of one form,
def at.tag(-bk: S.Book, -Y: S.Tm, -X: S.Tm, a: At<bk, Y, X>) -> {T.tag(Y) == T.tag(X) : Nat}:
  match a:
    case At.refl{e}:
      Equal.cong(S.Tm, Nat, w => T.tag(w), Y, X, e)
    case At.typ{f, tY, tX}:
      Equal.trans(Nat, T.tag(Y), 4n, T.tag(X), tY, Equal.sym(Nat, T.tag(X), 4n, tX))
    case At.enu{ks, js, mm, eY, eX}:
      K.tg(Y, S.Enu{ks}, X, S.Enu{js}, eY, eX, {==})
    case At.all{q, A, B, C, D, dom, cod, eY, eX}:
      K.tg(Y, S.All{q, A, B}, X, S.All{q, C, D}, eY, eX, {==})

# so Y's form stays where X's does;
def at.s(-bk: S.Book, -Y: S.Tm, -X: S.Tm, a: At<bk, Y, X>, sx: {K.stn(T.tag(X)) == True{} : Bool}) -> {K.stn(T.tag(Y)) == True{} : Bool}:
  %Equal.sym(Nat, T.tag(Y), T.tag(X), at.tag(bk, Y, X, a)) : {K.stn(_) == True{} : Bool}
  sx

def tag4(-Y: S.Tm, -F: S.Tm, +n: Nat, eY: {Y == F : S.Tm}, tY: {T.tag(Y) == 4n : Nat}, en: {n == T.tag(F) : Nat}, d: {Nat.is_eq(n, 4n) == False{} : Bool}) -> Empty:
  K.ne(n, 4n, Equal.trans(Nat, n, T.tag(F), 4n, en, Equal.trans(Nat, T.tag(F), T.tag(Y), 4n, Equal.cong(S.Tm, Nat, w => T.tag(w), F, Y, Equal.sym(S.Tm, Y, F, eY)), tY)), d)

# and it is transitive.
def at.trans(-bk: S.Book, -Z: S.Tm, +Y: S.Tm, -X: S.Tm, a1: At<bk, Z, Y>, a2: At<bk, Y, X>) -> At<bk, Z, X>:
  match a1 a2:
    case At.refl{e} b:
      %Equal.sym(S.Tm, Z, Y, e) : At<bk, _, X>
      b
    case At.typ{f, tZ, tY} At.refl{e}:
      %e : At<bk, Z, _>
      At.typ{f, tZ, tY}
    case At.enu{ks, js, mm, eZ, eY} At.refl{e}:
      %e : At<bk, Z, _>
      At.enu{ks, js, mm, eZ, eY}
    case At.all{q, A, B, C, D, dom, cod, eZ, eY} At.refl{e}:
      %e : At<bk, Z, _>
      At.all{q, A, B, C, D, dom, cod, eZ, eY}
    case At.typ{f, tZ, tY} At.typ{f2, tY2, tX}:
      At.typ{S.Fits.trans{Y, f, f2}, tZ, tX}
    case At.typ{f, tZ, tY} At.enu{ks, js, mm, eY, eX}:
      Empty.absurd(At<bk, Z, X>, tag4(Y, S.Enu{ks}, 12n, eY, tY, {==}, {==}))
    case At.typ{f, tZ, tY} At.all{q, A, B, C, D, dom, cod, eY, eX}:
      Empty.absurd(At<bk, Z, X>, tag4(Y, S.All{q, A, B}, 6n, eY, tY, {==}, {==}))
    case At.enu{ks, js, mm, eZ, eY} At.typ{f2, tY2, tX}:
      Empty.absurd(At<bk, Z, X>, tag4(Y, S.Enu{js}, 12n, eY, tY2, {==}, {==}))
    case At.enu{+ks, +js, mm, eZ, +eY} At.enu{ks2, +js2, mm2, +eY2, eX}:
      At.enu{ks, js2, within.trans(ks, js, js2, mm, (%Equal.cong(S.Tm, List<&2, Nat>, w => ce(w), S.Enu{ks2}, S.Enu{js}, Equal.trans(S.Tm, S.Enu{ks2}, Y, S.Enu{js}, Equal.sym(S.Tm, Y, S.Enu{ks2}, eY2), eY)) : {S.within(_, js2) == True{} : Bool}; mm2)), eZ, eX}
    case At.enu{ks, js, mm, eZ, eY} At.all{q, A, B, C, D, dom, cod, eY2, eX}:
      Empty.absurd(At<bk, Z, X>, (%Equal.trans(S.Tm, S.Enu{js}, Y, S.All{q, A, B}, Equal.sym(S.Tm, Y, S.Enu{js}, eY), eY2) : T.At(12n, _); Unit{}))
    case At.all{q, A, B, C, D, dom, cod, eZ, eY} At.typ{f2, tY2, tX}:
      Empty.absurd(At<bk, Z, X>, tag4(Y, S.All{q, C, D}, 6n, eY, tY2, {==}, {==}))
    case At.all{q, A, B, C, D, dom, cod, eZ, eY} At.enu{ks2, js2, mm2, eY2, eX}:
      Empty.absurd(At<bk, Z, X>, (%Equal.trans(S.Tm, S.All{q, C, D}, Y, S.Enu{ks2}, Equal.sym(S.Tm, Y, S.All{q, C, D}, eY), eY2) : T.At(6n, _); Unit{}))
    case At.all{+q, A, B, C, +D, dom, cod, eZ, +eY} At.all{q2, +A2, B2, C2, D2, dom2, cod2, +eY2, eX}:
      At.all{q, A, B, C2, D2,
        S.Fits.trans{A2, dom2, (%Equal.cong(S.Tm, S.Tm, w => T.c1(w), S.All{q, C, D}, S.All{q2, A2, B2}, Equal.trans(S.Tm, S.All{q, C, D}, Y, S.All{q2, A2, B2}, Equal.sym(S.Tm, Y, S.All{q, C, D}, eY), eY2)) : S.Fits<bk, _, A>; dom)},
        S.Fits.trans{D, cod, (%Equal.cong(S.Tm, S.Tm, w => T.c2(w), S.All{q2, A2, B2}, S.All{q, C, D}, Equal.trans(S.Tm, S.All{q2, A2, B2}, Y, S.All{q, C, D}, Equal.sym(S.Tm, Y, S.All{q2, A2, B2}, eY2), eY)) : S.Fits<bk, _, D2>; cod2)},
        eZ,
        (%Equal.cong(S.Tm, S.Q, w => T.cq(w), S.All{q2, A2, B2}, S.All{q, C, D}, Equal.trans(S.Tm, S.All{q2, A2, B2}, Y, S.All{q, C, D}, Equal.sym(S.Tm, Y, S.All{q2, A2, B2}, eY2), eY)) : {X == S.All{_, C2, D2} : S.Tm}; eX)}

# What fits_at answers: a type Y that U converts with, fitting X part by
# part.
type AtR<-bk: S.Book, -U: S.Tm, -X: S.Tm> is Data:
  AtR{Y: S.Tm, c: S.Conv<bk, U, Y>, a: At<bk, Y, X>}

def at.w(-bk: S.Book, -U: S.Tm, -X: S.Tm, r: AtR<bk, U, X>) -> S.Tm:
  match r:
    case AtR{Y, c, a}:
      Y

def at.c(-bk: S.Book, -U: S.Tm, -X: S.Tm, r: AtR<bk, U, X>) -> S.Conv<bk, U, at.w(bk, U, X, r)>:
  match r:
    case AtR{Y, c, a}:
      c

def at.a(-bk: S.Book, -U: S.Tm, -X: S.Tm, r: AtR<bk, U, X>) -> At<bk, at.w(bk, U, X, r), X>:
  match r:
    case AtR{Y, c, a}:
      a

def fa.all(-bk: S.Book, +q: S.Q, +A: S.Tm, +B: S.Tm, +C: S.Tm, +D: S.Tm, +X: S.Tm, dom: S.Fits<bk, C, A>, cod: S.Fits<bk, B, D>, x: {X == S.All{q, T.c1(X), T.c2(X)} : S.Tm} & (S.Conv<bk, C, T.c1(X)> & S.Conv<bk, D, T.c2(X)>)) -> At<bk, S.All{q, A, B}, X>:
  (ex, (cc, cd)) = x
  At.all{q, A, B, T.c1(X), T.c2(X), S.Fits.trans{C, S.Fits.conv{K.sym(bk, C, T.c1(X), cc)}, dom}, S.Fits.trans{D, cod, S.Fits.conv{cd}}, {==}, ex}

def fa.tr(-bk: S.Book, -U: S.Tm, -M: S.Tm, -X: S.Tm, +r1: AtR<bk, M, X>, +r2: AtR<bk, U, at.w(bk, M, X, r1)>) -> AtR<bk, U, X>:
  AtR{at.w(bk, U, at.w(bk, M, X, r1), r2), at.c(bk, U, at.w(bk, M, X, r1), r2),
    at.trans(bk, at.w(bk, U, at.w(bk, M, X, r1), r2), at.w(bk, M, X, r1), X, at.a(bk, U, at.w(bk, M, X, r1), r2), at.a(bk, M, X, r1))}

# upstream's fits_at, its first half
def fits.at(+bk: S.Book, -U: S.Tm, -T0: S.Tm, f: S.Fits<bk, U, T0>, +X: S.Tm, +c: S.Conv<bk, T0, X>, +sx: {K.stn(T.tag(X)) == True{} : Bool}) -> AtR<bk, U, X>:
  match f:
    case S.Fits.conv{c0}:
      AtR{X, K.trans(bk, U, T0, X, c0, c), At.refl{{==}}}
    case S.Fits.typ{+g, +h, ge, eU, +eT}:
      AtR{S.Typ{g}, (%Equal.sym(S.Tm, U, S.Typ{g}, eU) : S.Conv<bk, _, S.Typ{g}>; K.refl(bk, S.Typ{g})),
        At.typ{S.Fits.trans{S.Typ{h}, S.Fits.typ{g, h, ge, {==}, {==}}, S.Fits.conv{(%eT : S.Conv<bk, _, X>; c)}}, {==},
          Equal.sym(Nat, 4n, T.tag(X), conv.tag(bk, S.Typ{h}, X, (%eT : S.Conv<bk, _, X>; c), {==}, sx))}}
    case S.Fits.enu{+ks, +js, mm, eU, eT}:
      AtR{S.Enu{ks}, (%Equal.sym(S.Tm, U, S.Enu{ks}, eU) : S.Conv<bk, _, S.Enu{ks}>; K.refl(bk, S.Enu{ks})),
        At.enu{ks, js, mm, {==}, conv.enu.r(bk, js, X, (%eT : S.Conv<bk, _, X>; c), sx)}}
    case S.Fits.all{+q, +A, +B, +C, +D, dom, cod, eU, eT}:
      AtR{S.All{q, A, B}, (%Equal.sym(S.Tm, U, S.All{q, A, B}, eU) : S.Conv<bk, _, S.All{q, A, B}>; K.refl(bk, S.All{q, A, B})),
        fa.all(bk, q, A, B, C, D, X, dom, cod, conv.all.r(bk, q, C, D, X, (%eT : S.Conv<bk, _, X>; c), sx))}
    case S.Fits.trans{M, +l, +r}:
      fa.tr(bk, U, M, X, fits.at(bk, M, T0, r, X, c, sx),
        fits.at(bk, U, M, l, at.w(bk, M, X, fits.at(bk, M, T0, r, X, c, sx)), at.c(bk, M, X, fits.at(bk, M, T0, r, X, c, sx)),
          at.s(bk, at.w(bk, M, X, fits.at(bk, M, T0, r, X, c, sx)), X, at.a(bk, M, X, fits.at(bk, M, T0, r, X, c, sx)), sx)))

# What fits a function type
# -------------------------

def Fall(-bk: S.Book, -p: S.Q, -A: S.Tm, -B: S.Tm, -q: S.Q, -C: S.Tm, -D: S.Tm) -> Type:
  {p == q : S.Q} & (S.Fits<bk, C, A> & S.Fits<bk, B, D>)

def fall.c(-bk: S.Book, -p: S.Q, -A: S.Tm, -B: S.Tm, -q: S.Q, -C: S.Tm, -D: S.Tm, x: {q == p : S.Q} & (S.Conv<bk, A, C> & S.Conv<bk, B, D>)) -> Fall(bk, p, A, B, q, C, D):
  (e, (ca, cb)) = x
  (Equal.sym(S.Q, q, p, e), (S.Fits.conv{K.sym(bk, A, C, ca)}, S.Fits.conv{cb}))

def fall.a(-bk: S.Book, -p: S.Q, -A: S.Tm, -B: S.Tm, -q: S.Q, -C: S.Tm, -D: S.Tm, -q2: S.Q, +A2: S.Tm, +B2: S.Tm, -C2: S.Tm, -D2: S.Tm, dom: S.Fits<bk, C2, A2>, cod: S.Fits<bk, B2, D2>, +eX: {S.All{q, C, D} == S.All{q2, C2, D2} : S.Tm}, x: {q2 == p : S.Q} & (S.Conv<bk, A, A2> & S.Conv<bk, B, B2>)) -> Fall(bk, p, A, B, q, C, D):
  (e, (ca, cb)) = x
  (Equal.trans(S.Q, p, q2, q, Equal.sym(S.Q, q2, p, e), Equal.cong(S.Tm, S.Q, w => T.cq(w), S.All{q2, C2, D2}, S.All{q, C, D}, Equal.sym(S.Tm, S.All{q, C, D}, S.All{q2, C2, D2}, eX))),
   (S.Fits.trans{A2, (%Equal.cong(S.Tm, S.Tm, w => T.c1(w), S.All{q2, C2, D2}, S.All{q, C, D}, Equal.sym(S.Tm, S.All{q, C, D}, S.All{q2, C2, D2}, eX)) : S.Fits<bk, _, A2>; dom), S.Fits.conv{K.sym(bk, A, A2, ca)}},
    S.Fits.trans{B2, S.Fits.conv{cb}, (%Equal.cong(S.Tm, S.Tm, w => T.c2(w), S.All{q2, C2, D2}, S.All{q, C, D}, Equal.sym(S.Tm, S.All{q, C, D}, S.All{q2, C2, D2}, eX)) : S.Fits<bk, B2, _>; cod)}))

def fall.at(+bk: S.Book, -p: S.Q, -A: S.Tm, -B: S.Tm, +q: S.Q, +C: S.Tm, +D: S.Tm, -Y: S.Tm, cy: S.Conv<bk, S.All{p, A, B}, Y>, a: At<bk, Y, S.All{q, C, D}>) -> Fall(bk, p, A, B, q, C, D):
  match a:
    case At.refl{e}:
      fall.c(bk, p, A, B, q, C, D, conv.all(bk, p, A, B, q, C, D, (%e : S.Conv<bk, S.All{p, A, B}, _>; cy)))
    case At.typ{f, tY, tX}:
      Empty.absurd(Fall(bk, p, A, B, q, C, D), K.ne(6n, 4n, tX, {==}))
    case At.enu{ks, js, mm, eY, eX}:
      Empty.absurd(Fall(bk, p, A, B, q, C, D), (%eX : T.At(6n, _); Unit{}))
    case At.all{+q2, +A2, +B2, C2, D2, dom, cod, eY, eX}:
      fall.a(bk, p, A, B, q, C, D, q2, A2, B2, C2, D2, dom, cod, eX, conv.all(bk, p, A, B, q2, A2, B2, (%eY : S.Conv<bk, S.All{p, A, B}, _>; cy)))

def fall.go(+bk: S.Book, -p: S.Q, -A: S.Tm, -B: S.Tm, +q: S.Q, +C: S.Tm, +D: S.Tm, r: AtR<bk, S.All{p, A, B}, S.All{q, C, D}>) -> Fall(bk, p, A, B, q, C, D):
  match r:
    case AtR{Y, cy, a}:
      fall.at(bk, p, A, B, q, C, D, Y, cy, a)

# What fits a function type is a function type at the same quantity, the
# domains fitting one way and the codomains the other (upstream's
# fits_all).
def fits.all(+bk: S.Book, -p: S.Q, -A: S.Tm, -B: S.Tm, +q: S.Q, +C: S.Tm, +D: S.Tm, f: S.Fits<bk, S.All{p, A, B}, S.All{q, C, D}>) -> Fall(bk, p, A, B, q, C, D):
  fall.go(bk, p, A, B, q, C, D, fits.at(bk, S.All{p, A, B}, S.All{q, C, D}, f, S.All{q, C, D}, K.refl(bk, S.All{q, C, D}), {==}))

# What fits a pair type converts with it: of the ways a type fits another,
# the three that are not conversion are between kinds, sets of labels and
# function types.
def fits.sig(+bk: S.Book, -U: S.Tm, -X: S.Tm, -q: S.Q, -A: S.Tm, -B: S.Tm, f: S.Fits<bk, U, X>, h: S.Conv<bk, X, S.Sig{q, A, B}>) -> S.Conv<bk, U, S.Sig{q, A, B}>:
  match f:
    case S.Fits.conv{c}:
      K.trans(bk, U, X, S.Sig{q, A, B}, c, h)
    case S.Fits.typ{g, k, ge, eU, eT}:
      Empty.absurd(S.Conv<bk, U, S.Sig{q, A, B}>, K.clash(bk, S.Typ{k}, S.Sig{q, A, B}, (%eT : S.Conv<bk, _, S.Sig{q, A, B}>; h), 4n, 9n, {==}, {==}, {==}, {==}, {==}))
    case S.Fits.enu{ks, js, ok, eU, eT}:
      Empty.absurd(S.Conv<bk, U, S.Sig{q, A, B}>, K.clash(bk, S.Enu{js}, S.Sig{q, A, B}, (%eT : S.Conv<bk, _, S.Sig{q, A, B}>; h), 12n, 9n, {==}, {==}, {==}, {==}, {==}))
    case S.Fits.all{q2, A2, B2, C, D, dom, cod, eU, eT}:
      Empty.absurd(S.Conv<bk, U, S.Sig{q, A, B}>, K.clash(bk, S.All{q2, C, D}, S.Sig{q, A, B}, (%eT : S.Conv<bk, _, S.Sig{q, A, B}>; h), 6n, 9n, {==}, {==}, {==}, {==}, {==}))
    case S.Fits.trans{M, l, r}:
      fits.sig(bk, U, M, q, A, B, l, fits.sig(bk, M, X, q, A, B, r, h))

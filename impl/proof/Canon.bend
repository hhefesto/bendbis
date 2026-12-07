import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Tm.bend as T
import ./Conv.bend as K
import ./Fit.bend as F
import ./Gen.bend as Gn
import ./Preserved.bend as Pr
import ./Walk.bend as W

# Canonical forms (upstream's value_fits, value_form, canon_enu): a closed
# value has the form its type asks for. A value's typing ends with the rule
# of its form, so its type is fitted by a type of that rule's form (vfit);
# a call that needs more arguments computes to a node of its def's case
# tree (Walk), which keeps the call's type (preserved) and is a function.
# What fits a type of a form that stays has that form (Fit), so the form
# of a value's type says which values it has (vform). LAW (empty): the
# type with no label has none.

# The form of a value's type
# --------------------------

# The form (T.tag) of the type the rule of t's form gives it: a kind (4n)
# for a type, a function type (6n) for a lambda, a match and a call that
# needs more arguments, a pair type (9n) for a pair, a set of labels (12n)
# for a label, an equality (16n) for {==}.
def vt(t: S.Tm) -> Nat:
  match t:
    case S.Var{i}:
      0n
    case S.Ref{r}:
      6n
    case S.Ann{y, z}:
      0n
    case S.Let{l, y, z}:
      0n
    case S.Typ{y}:
      4n
    case S.Min{y, z}:
      0n
    case S.All{l, y, z}:
      4n
    case S.Lam{l, y}:
      6n
    case S.Ap{l, y, z}:
      6n
    case S.Sig{l, y, z}:
      4n
    case S.Tup{l, y, z}:
      9n
    case S.Prj{y}:
      6n
    case S.Enu{ks}:
      4n
    case S.Lab{l}:
      12n
    case S.Mat{l, y, z}:
      6n
    case S.Efq{}:
      6n
    case S.Eql{y, z, o}:
      4n
    case S.Rfl{}:
      16n
    case S.Rwt{y, z, o}:
      0n

# each is a form that stays
def vt.s(t: S.Tm) -> {K.stn(vt(t)) == True{} : Bool}:
  match t:
    case S.Var{i}:
      {==}
    case S.Ref{r}:
      {==}
    case S.Ann{y, z}:
      {==}
    case S.Let{l, y, z}:
      {==}
    case S.Typ{y}:
      {==}
    case S.Min{y, z}:
      {==}
    case S.All{l, y, z}:
      {==}
    case S.Lam{l, y}:
      {==}
    case S.Ap{l, y, z}:
      {==}
    case S.Sig{l, y, z}:
      {==}
    case S.Tup{l, y, z}:
      {==}
    case S.Prj{y}:
      {==}
    case S.Enu{ks}:
      {==}
    case S.Lab{l}:
      {==}
    case S.Mat{l, y, z}:
      {==}
    case S.Efq{}:
      {==}
    case S.Eql{y, z, o}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{y, z, o}:
      {==}

# The forms a typing rule of their own gives a type of a form that stays:
# the types, and the terms that take no step of their own.
def fm(t: S.Tm) -> Bool:
  match t:
    case S.Var{i}:
      False{}
    case S.Ref{r}:
      False{}
    case S.Ann{y, z}:
      False{}
    case S.Let{l, y, z}:
      False{}
    case S.Typ{y}:
      True{}
    case S.Min{y, z}:
      False{}
    case S.All{l, y, z}:
      True{}
    case S.Lam{l, y}:
      True{}
    case S.Ap{l, y, z}:
      False{}
    case S.Sig{l, y, z}:
      True{}
    case S.Tup{l, y, z}:
      True{}
    case S.Prj{y}:
      True{}
    case S.Enu{ks}:
      True{}
    case S.Lab{l}:
      True{}
    case S.Mat{l, y, z}:
      True{}
    case S.Efq{}:
      True{}
    case S.Eql{y, z, o}:
      True{}
    case S.Rfl{}:
      True{}
    case S.Rwt{y, z, o}:
      False{}

# T0 is fitted by a type of form n.
type VF<-bk: S.Book, -n: Nat, -T0: S.Tm> is Data:
  VF{U: S.Tm, fit: S.Fits<bk, U, T0>, tg: {T.tag(U) == n : Nat}}

def vf.up(-bk: S.Book, -n: Nat, U0: S.Tm, -T0: S.Tm, x: VF<bk, n, U0>, fit: S.Fits<bk, U0, T0>) -> VF<bk, n, T0>:
  match x:
    case VF{U, f0, tg}:
      VF{U, S.Fits.trans{U0, f0, fit}, tg}

def vf.mv(-bk: S.Book, -t: S.Tm, -t2: S.Tm, -T0: S.Tm, e: {t == t2 : S.Tm}, x: VF<bk, vt(t2), T0>) -> VF<bk, vt(t), T0>:
  %Equal.sym(S.Tm, t, t2, e) : VF<bk, vt(_), T0>
  x

# a rule of another form
def nf(-X: Type, -t: S.Tm, -t2: S.Tm, et: {t == t2 : S.Tm}, s: {fm(t) == True{} : Bool}, n: {fm(t2) == False{} : Bool}) -> X:
  F.no.ft(X, Equal.trans(Bool, False{}, fm(t2), True{}, Equal.sym(Bool, fm(t2), False{}, n), (%et : {fm(_) == True{} : Bool}; s)))

# Generation, as far as the form: the typing of a term of such a form ends
# with the rule of the form, then any number of Typed.conv.
def gen(-bk: S.Book, -g: List<&2, S.Tm>, -t: S.Tm, -T0: S.Tm, d: S.Typed<bk, g, t, T0>, s: {fm(t) == True{} : Bool}) -> VF<bk, vt(t), T0>:
  match d:
    case S.Typed.var{i, a, at, et, eT}:
      nf(VF<bk, vt(t), T0>, t, S.Var{i}, et, s, {==})
    case S.Typed.ref{k, a, v, sb, at, et, eT}:
      nf(VF<bk, vt(t), T0>, t, S.Ref{k}, et, s, {==})
    case S.Typed.ann{x, dT, dx, et}:
      nf(VF<bk, vt(t), T0>, t, S.Ann{x, T0}, et, s, {==})
    case S.Typed.let{q, v, f, a, dv, dV, df, et}:
      nf(VF<bk, vt(t), T0>, t, S.Let{q, v, f}, et, s, {==})
    case S.Typed.typ{q, dq, et, eT}:
      vf.mv(bk, t, S.Typ{q}, T0, et, VF{S.T1(), Gn.fe(bk, S.T1(), T0, eT), {==}})
    case S.Typed.min{a, b, da, db, et, eT}:
      nf(VF<bk, vt(t), T0>, t, S.Min{a, b}, et, s, {==})
    case S.Typed.all{q, a, b, dA, dB, et, eT}:
      vf.mv(bk, t, S.All{q, a, b}, T0, et, VF{S.T1(), Gn.fe(bk, S.T1(), T0, eT), {==}})
    case S.Typed.lam{+p, q, +a, +b, f, lv, dA, df, et, eT}:
      vf.mv(bk, t, S.Lam{q, f}, T0, et, VF{S.All{p, a, b}, Gn.fe(bk, S.All{p, a, b}, T0, eT), {==}})
    case S.Typed.ap{q, f, x, a, b, df, dx, et, eT}:
      nf(VF<bk, vt(t), T0>, t, S.Ap{q, f, x}, et, s, {==})
    case S.Typed.sig{q, a, b, +k, dA, dB, et, eT}:
      vf.mv(bk, t, S.Sig{q, a, b}, T0, et, VF{S.Typ{k}, Gn.fe(bk, S.Typ{k}, T0, eT), {==}})
    case S.Typed.tup{+q, x, y, +a, +b, da, db, et, eT}:
      vf.mv(bk, t, S.Tup{q, x, y}, T0, et, VF{S.Sig{q, a, b}, Gn.fe(bk, S.Sig{q, a, b}, T0, eT), {==}})
    case S.Typed.prj{+q, +r, h, +a, +b, +mo, lv, dh, et, eT}:
      vf.mv(bk, t, S.Prj{h}, T0, et, VF{S.All{q, S.Sig{r, a, b}, mo}, Gn.fe(bk, S.All{q, S.Sig{r, a, b}, mo}, T0, eT), {==}})
    case S.Typed.enu{ks, et, eT}:
      vf.mv(bk, t, S.Enu{ks}, T0, et, VF{S.T2(), Gn.fe(bk, S.T2(), T0, eT), {==}})
    case S.Typed.lab{k, +ks, mm, et, eT}:
      vf.mv(bk, t, S.Lab{k}, T0, et, VF{S.Enu{ks}, Gn.fe(bk, S.Enu{ks}, T0, eT), {==}})
    case S.Typed.mat{+q, k, +ks, h, m, +mo, lv, mm, dh, dm, et, eT}:
      vf.mv(bk, t, S.Mat{k, h, m}, T0, et, VF{S.All{q, S.Enu{ks}, mo}, Gn.fe(bk, S.All{q, S.Enu{ks}, mo}, T0, eT), {==}})
    case S.Typed.efq{+q, +mo, lv, et, eT}:
      vf.mv(bk, t, S.Efq{}, T0, et, VF{S.All{q, S.Enu{[]}, mo}, Gn.fe(bk, S.All{q, S.Enu{[]}, mo}, T0, eT), {==}})
    case S.Typed.eql{x, y, a, dA, da, db, et, eT}:
      vf.mv(bk, t, S.Eql{x, y, a}, T0, et, VF{S.T2(), Gn.fe(bk, S.T2(), T0, eT), {==}})
    case S.Typed.rfl{+x, +y, +a, c, et, eT}:
      vf.mv(bk, t, S.Rfl{}, T0, et, VF{S.Eql{x, y, a}, Gn.fe(bk, S.Eql{x, y, a}, T0, eT), {==}})
    case S.Typed.rwt{e, mo, f, x, y, a, de, dP, fit, df, et}:
      nf(VF<bk, vt(t), T0>, t, S.Rwt{e, mo, f}, et, s, {==})
    case S.Typed.conv{+U0, d2, fit}:
      vf.up(bk, vt(t), U0, T0, gen(bk, g, t, U0, d2, s), fit)

# A value
# -------

# Computing keeps the type, along a path.
def pars.sr(+bk: S.Book, +w: S.WellTyped(bk), -g: List<&2, S.Tm>, -t: S.Tm, -u: S.Tm, -T0: S.Tm, ps: S.Pars<bk, t, u>, +d: S.Typed<bk, g, t, T0>) -> S.Typed<bk, g, u, T0>:
  match ps:
    case S.Pars.refl{e}:
      %e : S.Typed<bk, g, _, T0>
      d
    case S.Pars.step{m, +p, rest}:
      pars.sr(bk, w, g, m, u, T0, rest, Pr.sr(bk, w, g, t, m, T0, d, p))

# A node of a case tree is a lambda or a match: its type is fitted by a
# function type.
def vnode(-bk: S.Book, +u: S.Tm, -T0: S.Tm, tk: {S.takes(u) == True{} : Bool}, d: S.Typed<bk, [], u, T0>) -> VF<bk, 6n, T0>:
  match u:
    case S.Lam{q, f}:
      gen(bk, [], S.Lam{q, f}, T0, d, {==})
    case S.Prj{h}:
      gen(bk, [], S.Prj{h}, T0, d, {==})
    case S.Mat{k, h, m}:
      gen(bk, [], S.Mat{k, h, m}, T0, d, {==})
    case S.Efq{}:
      gen(bk, [], S.Efq{}, T0, d, {==})
    case S.Var{i}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.Ref{r}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.Ann{y, z}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.Let{l, y, z}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.Typ{y}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.Min{y, z}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.All{l, y, z}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.Ap{l, y, z}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.Sig{l, y, z}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.Tup{l, y, z}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.Enu{ks}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.Lab{l}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.Eql{y, z, o}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.Rfl{}:
      F.no.ft(VF<bk, 6n, T0>, tk)
    case S.Rwt{y, z, o}:
      F.no.ft(VF<bk, 6n, T0>, tk)

def vtook(+bk: S.Book, +w: S.WellTyped(bk), -t: S.Tm, -T0: S.Tm, +d: S.Typed<bk, [], t, T0>, x: W.Took<bk, t>) -> VF<bk, 6n, T0>:
  match x:
    case W.Took{+u, ps, tk}:
      vnode(bk, u, T0, tk, pars.sr(bk, w, [], t, u, T0, ps, d))

# A call that needs more arguments computes to a node, at the call's type.
def vcall(+bk: S.Book, +w: S.WellTyped(bk), -t: S.Tm, -T0: S.Tm, cw: S.W, nd: {S.w.need(cw) == True{} : Bool}, +d: S.Typed<bk, [], t, T0>, x: W.WP(bk, t, cw)) -> VF<bk, 6n, T0>:
  match cw:
    case S.Need{}:
      vtook(bk, w, t, T0, d, x)
    case S.Leaf{l}:
      F.no.ft(VF<bk, 6n, T0>, nd)
    case S.Stuck{}:
      F.no.ft(VF<bk, 6n, T0>, nd)

# The type of a closed value is fitted by a type of the value's form's.
def vfit(+bk: S.Book, +w: S.WellTyped(bk), +t: S.Tm, -T0: S.Tm, +v: {S.value(bk, t) == True{} : Bool}, +d: S.Typed<bk, [], t, T0>) -> VF<bk, vt(t), T0>:
  match t:
    case S.Ref{k}:
      vcall(bk, w, S.Ref{k}, T0, S.call(bk, S.Ref{k}), v, d, W.call(bk, w, S.Ref{k}))
    case S.Ap{q, f, x}:
      vcall(bk, w, S.Ap{q, f, x}, T0, S.call(bk, S.Ap{q, f, x}),
        G.and.r(Bool.and(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk))), S.w.need(S.call(bk, S.Ap{q, f, x})), v),
        d, W.call(bk, w, S.Ap{q, f, x}))
    case S.Typ{y}:
      gen(bk, [], S.Typ{y}, T0, d, {==})
    case S.All{l, y, z}:
      gen(bk, [], S.All{l, y, z}, T0, d, {==})
    case S.Lam{l, y}:
      gen(bk, [], S.Lam{l, y}, T0, d, {==})
    case S.Sig{l, y, z}:
      gen(bk, [], S.Sig{l, y, z}, T0, d, {==})
    case S.Tup{l, y, z}:
      gen(bk, [], S.Tup{l, y, z}, T0, d, {==})
    case S.Prj{y}:
      gen(bk, [], S.Prj{y}, T0, d, {==})
    case S.Enu{ks}:
      gen(bk, [], S.Enu{ks}, T0, d, {==})
    case S.Lab{l}:
      gen(bk, [], S.Lab{l}, T0, d, {==})
    case S.Mat{l, y, z}:
      gen(bk, [], S.Mat{l, y, z}, T0, d, {==})
    case S.Efq{}:
      gen(bk, [], S.Efq{}, T0, d, {==})
    case S.Eql{y, z, o}:
      gen(bk, [], S.Eql{y, z, o}, T0, d, {==})
    case S.Rfl{}:
      gen(bk, [], S.Rfl{}, T0, d, {==})
    case S.Var{i}:
      F.no.ft(VF<bk, vt(S.Var{i}), T0>, v)
    case S.Ann{y, z}:
      F.no.ft(VF<bk, vt(S.Ann{y, z}), T0>, v)
    case S.Let{l, y, z}:
      F.no.ft(VF<bk, vt(S.Let{l, y, z}), T0>, v)
    case S.Min{y, z}:
      F.no.ft(VF<bk, vt(S.Min{y, z}), T0>, v)
    case S.Rwt{y, z, o}:
      F.no.ft(VF<bk, vt(S.Rwt{y, z, o}), T0>, v)

# The form of a value's type
# --------------------------

def vform.fin(-n: Nat, -U: S.Tm, -Y: S.Tm, -X: S.Tm, tg: {T.tag(U) == n : Nat}, e1: {T.tag(U) == T.tag(Y) : Nat}, e2: {T.tag(Y) == T.tag(X) : Nat}) -> {n == T.tag(X) : Nat}:
  Equal.trans(Nat, n, T.tag(U), T.tag(X), Equal.sym(Nat, T.tag(U), n, tg), Equal.trans(Nat, T.tag(U), T.tag(Y), T.tag(X), e1, e2))

def vform.at(-bk: S.Book, -n: Nat, -U: S.Tm, -X: S.Tm, +tg: {T.tag(U) == n : Nat}, +sn: {K.stn(n) == True{} : Bool}, r: F.AtR<bk, U, X>, +sx: {K.stn(T.tag(X)) == True{} : Bool}) -> {n == T.tag(X) : Nat}:
  match r:
    case F.AtR{Y, c, +a}:
      vform.fin(n, U, Y, X, tg,
        F.conv.tag(bk, U, Y, c, (%Equal.sym(Nat, T.tag(U), n, tg) : {K.stn(_) == True{} : Bool}; sn), F.at.s(bk, Y, X, a, sx)),
        F.at.tag(bk, Y, X, a))

def vform.go(+bk: S.Book, +t: S.Tm, -T0: S.Tm, +X: S.Tm, r: VF<bk, vt(t), T0>, +c: S.Conv<bk, T0, X>, +sx: {K.stn(T.tag(X)) == True{} : Bool}) -> {vt(t) == T.tag(X) : Nat}:
  match r:
    case VF{U, fit, +tg}:
      vform.at(bk, vt(t), U, X, tg, vt.s(t), F.fits.at(bk, U, T0, fit, X, c, sx), sx)

# A closed value's type, where it converts with a type X of a form that
# stays, has the form of the value's (upstream: value_form).
def vform(+bk: S.Book, +w: S.WellTyped(bk), +t: S.Tm, -T0: S.Tm, +X: S.Tm, +v: {S.value(bk, t) == True{} : Bool}, +d: S.Typed<bk, [], t, T0>, +c: S.Conv<bk, T0, X>, +sx: {K.stn(T.tag(X)) == True{} : Bool}) -> {vt(t) == T.tag(X) : Nat}:
  vform.go(bk, t, T0, X, vfit(bk, w, t, T0, v, d), c, sx)

# LAW (empty)
# -----------

# A value whose type is a set of labels is a label; of the set with none,
# it is one of none.
def empty.go(+bk: S.Book, +t: S.Tm, d: S.Typed<bk, [], t, S.Enu{[]}>, e: {vt(t) == 12n : Nat}) -> Empty:
  match t:
    case S.Lab{k}:
      F.no.ft(Empty, Pr.lab.in(bk, [], k, [], d))
    case S.Var{i}:
      K.ne(vt(S.Var{i}), 12n, e, {==})
    case S.Ref{r}:
      K.ne(vt(S.Ref{r}), 12n, e, {==})
    case S.Ann{y, z}:
      K.ne(vt(S.Ann{y, z}), 12n, e, {==})
    case S.Let{l, y, z}:
      K.ne(vt(S.Let{l, y, z}), 12n, e, {==})
    case S.Typ{y}:
      K.ne(vt(S.Typ{y}), 12n, e, {==})
    case S.Min{y, z}:
      K.ne(vt(S.Min{y, z}), 12n, e, {==})
    case S.All{l, y, z}:
      K.ne(vt(S.All{l, y, z}), 12n, e, {==})
    case S.Lam{l, y}:
      K.ne(vt(S.Lam{l, y}), 12n, e, {==})
    case S.Ap{l, y, z}:
      K.ne(vt(S.Ap{l, y, z}), 12n, e, {==})
    case S.Sig{l, y, z}:
      K.ne(vt(S.Sig{l, y, z}), 12n, e, {==})
    case S.Tup{l, y, z}:
      K.ne(vt(S.Tup{l, y, z}), 12n, e, {==})
    case S.Prj{y}:
      K.ne(vt(S.Prj{y}), 12n, e, {==})
    case S.Enu{ks}:
      K.ne(vt(S.Enu{ks}), 12n, e, {==})
    case S.Mat{l, y, z}:
      K.ne(vt(S.Mat{l, y, z}), 12n, e, {==})
    case S.Efq{}:
      K.ne(vt(S.Efq{}), 12n, e, {==})
    case S.Eql{y, z, o}:
      K.ne(vt(S.Eql{y, z, o}), 12n, e, {==})
    case S.Rfl{}:
      K.ne(vt(S.Rfl{}), 12n, e, {==})
    case S.Rwt{y, z, o}:
      K.ne(vt(S.Rwt{y, z, o}), 12n, e, {==})

def empty(+bk: S.Book, +w: S.WellTyped(bk), +t: S.Tm, +v: {S.value(bk, t) == True{} : Bool}, +d: S.Typed<bk, [], t, S.Enu{[]}>) -> Empty:
  empty.go(bk, t, d, vform(bk, w, t, S.Enu{[]}, S.Enu{[]}, v, d, K.refl(bk, S.Enu{[]}), {==}))

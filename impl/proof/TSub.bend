import Base
import ../../Spec.bend as S
import ./Nat.bend as N
import ./Tm.bend as T
import ./Shift.bend as H
import ./Sub.bend as U
import ./Inst.bend as I
import ./Subs.bend as B
import ./Par.bend as P
import ./ParSub.bend as PS

# Typing survives a substitution (upstream's typed_sub): what has a type
# under G has the substituted type under D, where the substitution sends
# each variable of G to a term of its type under D. First for renamings,
# which gives weakening; then, with weakening, for every substitution.
# (Printed by impl/proof/tsub.sh, which says how.)
#
# A Bend function is called once, so "s is well typed from G into D" is
# not a function of the variable but data: how s was made (RenOk, SubOk),
# from which a variable's typing is computed (ren.look, sub.look).

# Steps, paths, conversions and fits under a substitution
# -------------------------------------------------------

def pl.refl(-bk: S.Book, +ts: List<&2, S.Tm>) -> PS.ParL<bk, ts, ts>:
  match ts:
    case Nil{}:
      PS.ParL.nil{{==}, {==}}
    case Con{+x, +r}:
      PS.ParL.con{x, x, r, r, P.refl(bk, x), pl.refl(bk, r), {==}, {==}}

def par.sub(-bk: S.Book, -t: S.Tm, -u: S.Tm, p: S.Par<bk, t, u>, s: S.Sb) -> S.Par<bk, S.sub(t, s), S.sub(u, s)>:
  match s:
    case S.Sb{+ts, +n}:
      PS.psub(bk, t, u, p, ts, ts, n, pl.refl(bk, ts))

def pars.sub(-bk: S.Book, -t: S.Tm, -u: S.Tm, ps: S.Pars<bk, t, u>, +s: S.Sb) -> S.Pars<bk, S.sub(t, s), S.sub(u, s)>:
  match ps:
    case S.Pars.refl{e}:
      S.Pars.refl{Equal.cong(S.Tm, S.Tm, w => S.sub(w, s), t, u, e)}
    case S.Pars.step{m, p, rest}:
      S.Pars.step{S.sub(m, s), par.sub(bk, t, m, p, s), pars.sub(bk, m, u, rest, s)}

def conv.sub(-bk: S.Book, -a: S.Tm, -b: S.Tm, c: S.Conv<bk, a, b>, +s: S.Sb) -> S.Conv<bk, S.sub(a, s), S.sub(b, s)>:
  match c:
    case S.Conv{m, l, r}:
      S.Conv{S.sub(m, s), pars.sub(bk, a, m, l, s), pars.sub(bk, b, m, r, s)}

# so under a shift by one
def conv.sh(-bk: S.Book, +a: S.Tm, +b: S.Tm, c: S.Conv<bk, a, b>) -> S.Conv<bk, S.shift(a, 0n, 1n), S.shift(b, 0n, 1n)>:
  %B.sh1(a) : S.Conv<bk, _, S.shift(b, 0n, 1n)>
  %B.sh1(b) : S.Conv<bk, S.sub(a, S.Sb{[], 1n}), _>
  conv.sub(bk, a, b, c, S.Sb{[], 1n})

def qge.sub(-bk: S.Book, -g: S.Tm, -h: S.Tm, q: S.Qge<bk, g, h>, +s: S.Sb) -> S.Qge<bk, S.sub(g, s), S.sub(h, s)>:
  match q:
    case S.Qge.top{c}:
      S.Qge.top{conv.sub(bk, g, S.Lab{2n}, c, s)}
    case S.Qge.zero{c}:
      S.Qge.zero{conv.sub(bk, h, S.Lab{0n}, c, s)}
    case S.Qge.one{c}:
      S.Qge.one{conv.sub(bk, h, S.Lab{1n}, c, s)}
    case S.Qge.same{c}:
      S.Qge.same{conv.sub(bk, g, h, c, s)}
    case S.Qge.both{a, b, c, l, r}:
      S.Qge.both{S.sub(a, s), S.sub(b, s), conv.sub(bk, g, S.Min{a, b}, c, s), qge.sub(bk, a, h, l, s), qge.sub(bk, b, h, r, s)}
    case S.Qge.left{a, b, c, l}:
      S.Qge.left{S.sub(a, s), S.sub(b, s), conv.sub(bk, h, S.Min{a, b}, c, s), qge.sub(bk, g, a, l, s)}
    case S.Qge.right{a, b, c, r}:
      S.Qge.right{S.sub(a, s), S.sub(b, s), conv.sub(bk, h, S.Min{a, b}, c, s), qge.sub(bk, g, b, r, s)}

# an equation of terms, under a substitution
def cs(-t: S.Tm, -t2: S.Tm, -s: S.Sb, e: {t == t2 : S.Tm}) -> {S.sub(t, s) == S.sub(t2, s) : S.Tm}:
  Equal.cong(S.Tm, S.Tm, w => S.sub(w, s), t, t2, e)

def fits.sub(-bk: S.Book, -X: S.Tm, -Y: S.Tm, f: S.Fits<bk, X, Y>, +s: S.Sb) -> S.Fits<bk, S.sub(X, s), S.sub(Y, s)>:
  match f:
    case S.Fits.conv{c}:
      S.Fits.conv{conv.sub(bk, X, Y, c, s)}
    case S.Fits.typ{g, h, ge, eU, eT}:
      S.Fits.typ{S.sub(g, s), S.sub(h, s), qge.sub(bk, g, h, ge, s), cs(X, S.Typ{g}, s, eU), cs(Y, S.Typ{h}, s, eT)}
    case S.Fits.enu{ks, js, mm, eU, eT}:
      S.Fits.enu{ks, js, mm, cs(X, S.Enu{ks}, s, eU), cs(Y, S.Enu{js}, s, eT)}
    case S.Fits.all{q, A, B, C, D, dom, cod, eU, eT}:
      S.Fits.all{q, S.sub(A, s), S.sub(B, S.sb.up(s)), S.sub(C, s), S.sub(D, S.sb.up(s)), fits.sub(bk, C, A, dom, s), fits.sub(bk, B, D, cod, S.sb.up(s)),
        cs(X, S.All{q, A, B}, s, eU), cs(Y, S.All{q, C, D}, s, eT)}
    case S.Fits.trans{M, l, r}:
      S.Fits.trans{S.sub(M, s), fits.sub(bk, X, M, l, s), fits.sub(bk, M, Y, r, s)}

# the kind a binder's domain needs
def kof(q: S.Q, -K: S.Tm, -s: S.Sb) -> {S.sub(S.kindof(q, K), s) == S.kindof(q, S.sub(K, s)) : S.Tm}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      {==}
    case S.Q2{}:
      {==}

# a typing, between terms equal to its two, each under the substitution
def mv(-bk: S.Book, -D: List<&2, S.Tm>, -t: S.Tm, -t2: S.Tm, -T: S.Tm, -T2: S.Tm, -s: S.Sb, et: {t == t2 : S.Tm}, eT: {T == T2 : S.Tm}, x: S.Typed<bk, D, S.sub(t2, s), S.sub(T2, s)>) -> S.Typed<bk, D, S.sub(t, s), S.sub(T, s)>:
  %Equal.sym(S.Tm, t, t2, et) : S.Typed<bk, D, S.sub(_, s), S.sub(T, s)>
  %Equal.sym(S.Tm, T, T2, eT) : S.Typed<bk, D, S.sub(t2, s), S.sub(_, s)>
  x

# The head of a context, and the rest
def un(m: Maybe<&2, S.Tm>) -> S.Tm:
  match m:
    case None{}:
      S.Efq{}
    case Some{x}:
      x

def IsNone(m: Maybe<&2, S.Tm>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{x}:
      Empty

def hd(-G: List<&2, S.Tm>, -A0: S.Tm, -G0: List<&2, S.Tm>, -A: S.Tm, eG: {G == A0 <> G0 : List<&2, S.Tm>}, at: {List.get(&2, S.Tm, G, 0n) == Some{A} : Maybe<&2, S.Tm>}) -> {A0 == A : S.Tm}:
  Equal.cong(Maybe<&2, S.Tm>, S.Tm, w => un(w), Some{A0}, Some{A}, (%eG : {List.get(&2, S.Tm, _, 0n) == Some{A} : Maybe<&2, S.Tm>}; at))

def tl(-G: List<&2, S.Tm>, -A0: S.Tm, -G0: List<&2, S.Tm>, -A: S.Tm, -j: Nat, eG: {G == A0 <> G0 : List<&2, S.Tm>}, at: {List.get(&2, S.Tm, G, 1n+j) == Some{A} : Maybe<&2, S.Tm>}) -> {List.get(&2, S.Tm, G0, j) == Some{A} : Maybe<&2, S.Tm>}:
  %eG : {List.get(&2, S.Tm, _, 1n+j) == Some{A} : Maybe<&2, S.Tm>}
  at

def at.nil(-G: List<&2, S.Tm>, -A: S.Tm, -j: Nat, eG: {G == [] : List<&2, S.Tm>}, at: {List.get(&2, S.Tm, G, j) == Some{A} : Maybe<&2, S.Tm>}) -> {None{} == Some{A} : Maybe<&2, S.Tm>}:
  %eG : {List.get(&2, S.Tm, _, j) == Some{A} : Maybe<&2, S.Tm>}
  at

# Renamings
# ---------

# s renames G into D: it is one up into a context one longer (wk), or a
# renaming under a binder (up).
type RenOk<-bk: S.Book, -D: List<&2, S.Tm>, -s: S.Sb, -G: List<&2, S.Tm>> is Data:
  RenOk.wk{-X: S.Tm, es: {s == S.Sb{[], 1n} : S.Sb}, eD: {D == X <> G : List<&2, S.Tm>}}
  RenOk.up{A: S.Tm, s0: S.Sb, -D0: List<&2, S.Tm>, -G0: List<&2, S.Tm>, ok: RenOk<bk, D0, s0, G0>, es: {s == S.sb.up(s0) : S.Sb}, eD: {D == S.sub(A, s0) <> D0 : List<&2, S.Tm>}, eG: {G == A <> G0 : List<&2, S.Tm>}}

# Where a renaming sends variable i of type A: to a variable j of D, whose
# type there is A renamed.
type RV<-D: List<&2, S.Tm>, -s: S.Sb, -i: Nat, -A: S.Tm> is Data:
  RV{j: Nat, B: S.Tm, ev: {S.sb.look(s, i) == S.Var{j} : S.Tm}, at: {List.get(&2, S.Tm, D, j) == Some{B} : Maybe<&2, S.Tm>}, eT: {S.shift(B, 0n, 1n+j) == S.sub(S.shift(A, 0n, 1n+i), s) : S.Tm}}

def rv.mv(-D: List<&2, S.Tm>, -D2: List<&2, S.Tm>, -s: S.Sb, -s2: S.Sb, -i: Nat, -A: S.Tm, -A2: S.Tm, es: {s == s2 : S.Sb}, eD: {D == D2 : List<&2, S.Tm>}, eA: {A2 == A : S.Tm}, x: RV<D2, s2, i, A2>) -> RV<D, s, i, A>:
  %Equal.sym(S.Sb, s, s2, es) : RV<D, _, i, A>
  %Equal.sym(List<&2, S.Tm>, D, D2, eD) : RV<_, s2, i, A>
  %eA : RV<D2, s2, i, _>
  x

def rv.wk(-X: S.Tm, -G: List<&2, S.Tm>, +i: Nat, +A: S.Tm, at: {List.get(&2, S.Tm, G, i) == Some{A} : Maybe<&2, S.Tm>}) -> RV<X <> G, S.Sb{[], 1n}, i, A>:
  RV{Nat.add(i, 1n), A, {==},
    (%N.add1r(i) : {List.get(&2, S.Tm, X <> G, _) == Some{A} : Maybe<&2, S.Tm>}; at),
    (%N.add1r(i) : {S.shift(A, 0n, 1n+_) == S.sub(S.shift(A, 0n, 1n+i), S.Sb{[], 1n}) : S.Tm};
     %Equal.sym(S.Tm, S.sub(S.shift(A, 0n, 1n+i), S.Sb{[], 1n}), S.shift(S.shift(A, 0n, 1n+i), 0n, 1n), B.sh1(S.shift(A, 0n, 1n+i))) : {S.shift(A, 0n, 1n+1n+i) == _ : S.Tm};
     Equal.sym(S.Tm, S.shift(S.shift(A, 0n, 1n+i), 0n, 1n), S.shift(A, 0n, 1n+1n+i), B.sa(A, 0n, 1n+i)))}

def rv.z(+A: S.Tm, +s0: S.Sb, -D0: List<&2, S.Tm>) -> RV<S.sub(A, s0) <> D0, S.sb.up(s0), 0n, A>:
  RV{0n, S.sub(A, s0), U.up.z(s0), {==}, Equal.sym(S.Tm, S.sub(S.shift(A, 0n, 1n), S.sb.up(s0)), S.shift(S.sub(A, s0), 0n, 1n), U.ss(A, 0n, s0))}

def rv.s(-X: S.Tm, -D0: List<&2, S.Tm>, +s0: S.Sb, +j: Nat, +A: S.Tm, r: RV<D0, s0, j, A>) -> RV<X <> D0, S.sb.up(s0), 1n+j, A>:
  match r:
    case RV{+j1, +B1, ev, at, eT}:
      RV{1n+j1, B1,
        Equal.trans(S.Tm, S.sb.look(S.sb.up(s0), 1n+j), S.shift(S.sb.look(s0, j), 0n, 1n), S.Var{1n+j1}, U.up.s(s0, j),
          Equal.trans(S.Tm, S.shift(S.sb.look(s0, j), 0n, 1n), S.shift(S.Var{j1}, 0n, 1n), S.Var{1n+j1},
            Equal.cong(S.Tm, S.Tm, w => S.shift(w, 0n, 1n), S.sb.look(s0, j), S.Var{j1}, ev), H.sv1(j1))),
        at,
        (%B.sa(A, 0n, 1n+j) : {S.shift(B1, 0n, 1n+1n+j1) == S.sub(_, S.sb.up(s0)) : S.Tm};
         %Equal.sym(S.Tm, S.sub(S.shift(S.shift(A, 0n, 1n+j), 0n, 1n), S.sb.up(s0)), S.shift(S.sub(S.shift(A, 0n, 1n+j), s0), 0n, 1n), U.ss(S.shift(A, 0n, 1n+j), 0n, s0)) : {S.shift(B1, 0n, 1n+1n+j1) == _ : S.Tm};
         %eT : {S.shift(B1, 0n, 1n+1n+j1) == S.shift(_, 0n, 1n) : S.Tm};
         Equal.sym(S.Tm, S.shift(S.shift(B1, 0n, 1n+j1), 0n, 1n), S.shift(B1, 0n, 1n+1n+j1), B.sa(B1, 0n, 1n+j1)))}

def ren.rv(-bk: S.Book, -D: List<&2, S.Tm>, -s: S.Sb, -G: List<&2, S.Tm>, ok: RenOk<bk, D, s, G>, +i: Nat, +A: S.Tm, at: {List.get(&2, S.Tm, G, i) == Some{A} : Maybe<&2, S.Tm>}) -> RV<D, s, i, A>:
  match ok i:
    case RenOk.wk{X, es, eD} j:
      rv.mv(D, X <> G, s, S.Sb{[], 1n}, j, A, A, es, eD, {==}, rv.wk(X, G, j, A, at))
    case RenOk.up{+A0, +s0, D0, G0, ok0, es, eD, eG} 0n:
      rv.mv(D, S.sub(A0, s0) <> D0, s, S.sb.up(s0), 0n, A, A0, es, eD, hd(G, A0, G0, A, eG, at), rv.z(A0, s0, D0))
    case RenOk.up{+A0, +s0, D0, G0, ok0, es, eD, eG} 1n+j:
      rv.mv(D, S.sub(A0, s0) <> D0, s, S.sb.up(s0), 1n+j, A, A, es, eD, {==},
        rv.s(S.sub(A0, s0), D0, s0, j, A, ren.rv(bk, D0, s0, G0, ok0, j, A, tl(G, A0, G0, A, j, eG, at))))

def rv.typed(-bk: S.Book, -D: List<&2, S.Tm>, -s: S.Sb, -i: Nat, -A: S.Tm, r: RV<D, s, i, A>) -> S.Typed<bk, D, S.sb.look(s, i), S.sub(S.shift(A, 0n, 1n+i), s)>:
  match r:
    case RV{j, B1, ev, at, eT}:
      S.Typed.var{j, B1, at, ev, Equal.sym(S.Tm, S.shift(B1, 0n, 1n+j), S.sub(S.shift(A, 0n, 1n+i), s), eT)}

def ren.look(-bk: S.Book, -D: List<&2, S.Tm>, -s: S.Sb, -G: List<&2, S.Tm>, ok: RenOk<bk, D, s, G>, +i: Nat, +A: S.Tm, at: {List.get(&2, S.Tm, G, i) == Some{A} : Maybe<&2, S.Tm>}) -> S.Typed<bk, D, S.sb.look(s, i), S.sub(S.shift(A, 0n, 1n+i), s)>:
  rv.typed(bk, D, s, i, A, ren.rv(bk, D, s, G, ok, i, A, at))

# Typing survives a renaming.
def ren(-bk: S.Book, -G: List<&2, S.Tm>, -t: S.Tm, -T: S.Tm, d: S.Typed<bk, G, t, T>, -D: List<&2, S.Tm>, +s: S.Sb, +ok: RenOk<bk, D, s, G>) -> S.Typed<bk, D, S.sub(t, s), S.sub(T, s)>:
  match d:
    case S.Typed.var{+i, +A, at, et, eT}:
      mv(bk, D, t, S.Var{i}, T, S.shift(A, 0n, 1n+i), s, et, eT, ren.look(bk, D, s, G, ok, i, A, at))
    case S.Typed.ref{k, +D0, v, +s0, at, et, eT}:
      S.Typed.ref{k, D0, v, U.comp(s0, s), at, cs(t, S.Ref{k}, s, et),
        Equal.trans(S.Tm, S.sub(T, s), S.sub(S.sub(D0, s0), s), S.sub(D0, U.comp(s0, s)), cs(T, S.sub(D0, s0), s, eT),
          Equal.sym(S.Tm, S.sub(D0, U.comp(s0, s)), S.sub(S.sub(D0, s0), s), U.cc(D0, 0n, s0, s)))}
    case S.Typed.ann{x, dT, dx, et}:
      S.Typed.ann{S.sub(x, s), ren(bk, G, T, S.T1(), dT, D, s, ok), ren(bk, G, x, T, dx, D, s, ok), cs(t, S.Ann{x, T}, s, et)}
    case S.Typed.let{q, +v, +f, V, dv, S.When.not{e}, df, et}:
      S.Typed.let{q, S.sub(v, s), S.sub(f, S.sb.up(s)), S.sub(V, s), ren(bk, G, v, V, dv, D, s, ok), S.When.not{e},
        (%I.inst.sub(f, v, s) : S.Typed<bk, D, _, S.sub(T, s)>; ren(bk, G, S.inst(f, v), T, df, D, s, ok)),
        cs(t, S.Let{q, v, f}, s, et)}
    case S.Typed.let{q, +v, +f, V, dv, S.When.so{dV}, df, et}:
      S.Typed.let{q, S.sub(v, s), S.sub(f, S.sb.up(s)), S.sub(V, s), ren(bk, G, v, V, dv, D, s, ok), S.When.so{ren(bk, G, V, S.T2(), dV, D, s, ok)},
        (%I.inst.sub(f, v, s) : S.Typed<bk, D, _, S.sub(T, s)>; ren(bk, G, S.inst(f, v), T, df, D, s, ok)),
        cs(t, S.Let{q, v, f}, s, et)}
    case S.Typed.typ{q, dq, et, eT}:
      S.Typed.typ{S.sub(q, s), ren(bk, G, q, S.Enu{S.QS()}, dq, D, s, ok), cs(t, S.Typ{q}, s, et), cs(T, S.T1(), s, eT)}
    case S.Typed.min{a, b, da, db, et, eT}:
      S.Typed.min{S.sub(a, s), S.sub(b, s), ren(bk, G, a, S.Enu{S.QS()}, da, D, s, ok), ren(bk, G, b, S.Enu{S.QS()}, db, D, s, ok),
        cs(t, S.Min{a, b}, s, et), cs(T, S.Enu{S.QS()}, s, eT)}
    case S.Typed.all{+q, +A, B, dA, dB, et, eT}:
      S.Typed.all{q, S.sub(A, s), S.sub(B, S.sb.up(s)),
        (%kof(q, S.T1(), s) : S.Typed<bk, D, S.sub(A, s), _>; ren(bk, G, A, S.kindof(q, S.T1()), dA, D, s, ok)),
        ren(bk, A <> G, B, S.T1(), dB, S.sub(A, s) <> D, S.sb.up(s), RenOk.up{A, s, D, G, ok, {==}, {==}, {==}}),
        cs(t, S.All{q, A, B}, s, et), cs(T, S.T1(), s, eT)}
    case S.Typed.lam{p, q, +A, B, f, lv, S.When.not{e}, df, et, eT}:
      S.Typed.lam{p, q, S.sub(A, s), S.sub(B, S.sb.up(s)), S.sub(f, S.sb.up(s)), lv, S.When.not{e},
        ren(bk, A <> G, f, B, df, S.sub(A, s) <> D, S.sb.up(s), RenOk.up{A, s, D, G, ok, {==}, {==}, {==}}),
        cs(t, S.Lam{q, f}, s, et), cs(T, S.All{p, A, B}, s, eT)}
    case S.Typed.lam{p, q, +A, B, f, lv, S.When.so{dA}, df, et, eT}:
      S.Typed.lam{p, q, S.sub(A, s), S.sub(B, S.sb.up(s)), S.sub(f, S.sb.up(s)), lv, S.When.so{ren(bk, G, A, S.T2(), dA, D, s, ok)},
        ren(bk, A <> G, f, B, df, S.sub(A, s) <> D, S.sb.up(s), RenOk.up{A, s, D, G, ok, {==}, {==}, {==}}),
        cs(t, S.Lam{q, f}, s, et), cs(T, S.All{p, A, B}, s, eT)}
    case S.Typed.ap{q, f, +x, A, +B, df, dx, et, eT}:
      S.Typed.ap{q, S.sub(f, s), S.sub(x, s), S.sub(A, s), S.sub(B, S.sb.up(s)), ren(bk, G, f, S.All{q, A, B}, df, D, s, ok), ren(bk, G, x, A, dx, D, s, ok),
        cs(t, S.Ap{q, f, x}, s, et),
        Equal.trans(S.Tm, S.sub(T, s), S.sub(S.inst(B, x), s), S.inst(S.sub(B, S.sb.up(s)), S.sub(x, s)), cs(T, S.inst(B, x), s, eT), I.inst.sub(B, x, s))}
    case S.Typed.sig{+q, +A, B, +k, dA, dB, et, eT}:
      S.Typed.sig{q, S.sub(A, s), S.sub(B, S.sb.up(s)), S.sub(k, s),
        (%kof(q, S.Typ{k}, s) : S.Typed<bk, D, S.sub(A, s), _>; ren(bk, G, A, S.kindof(q, S.Typ{k}), dA, D, s, ok)),
        (%U.ss(k, 0n, s) : S.Typed<bk, S.sub(A, s) <> D, S.sub(B, S.sb.up(s)), S.Typ{_}>; ren(bk, A <> G, B, S.Typ{S.shift(k, 0n, 1n)}, dB, S.sub(A, s) <> D, S.sb.up(s), RenOk.up{A, s, D, G, ok, {==}, {==}, {==}})),
        cs(t, S.Sig{q, A, B}, s, et), cs(T, S.Typ{k}, s, eT)}
    case S.Typed.tup{q, +a, b, A, +B, da, db, et, eT}:
      S.Typed.tup{q, S.sub(a, s), S.sub(b, s), S.sub(A, s), S.sub(B, S.sb.up(s)), ren(bk, G, a, A, da, D, s, ok),
        (%I.inst.sub(B, a, s) : S.Typed<bk, D, S.sub(b, s), _>; ren(bk, G, b, S.inst(B, a), db, D, s, ok)),
        cs(t, S.Tup{q, a, b}, s, et), cs(T, S.Sig{q, A, B}, s, eT)}
    case S.Typed.prj{+q, +r, h, A, B, +P, lv, dh, et, eT}:
      S.Typed.prj{q, r, S.sub(h, s), S.sub(A, s), S.sub(B, S.sb.up(s)), S.sub(P, S.sb.up(s)), lv,
        (%B.tup.sub(P, r, s) : S.Typed<bk, D, S.sub(h, s), S.All{S.q.fld(r, q), S.sub(A, s), S.All{q, S.sub(B, S.sb.up(s)), _}}>; ren(bk, G, h, S.All{S.q.fld(r, q), A, S.All{q, B, S.sub(P, S.sb.tup(r))}}, dh, D, s, ok)),
        cs(t, S.Prj{h}, s, et), cs(T, S.All{q, S.Sig{r, A, B}, P}, s, eT)}
    case S.Typed.enu{ks, et, eT}:
      S.Typed.enu{ks, cs(t, S.Enu{ks}, s, et), cs(T, S.T2(), s, eT)}
    case S.Typed.lab{k, ks, mm, et, eT}:
      S.Typed.lab{k, ks, mm, cs(t, S.Lab{k}, s, et), cs(T, S.Enu{ks}, s, eT)}
    case S.Typed.mat{q, +k, ks, h, m, +P, lv, mm, dh, dm, et, eT}:
      S.Typed.mat{q, k, ks, S.sub(h, s), S.sub(m, s), S.sub(P, S.sb.up(s)), lv, mm,
        (%I.inst.sub(P, S.Lab{k}, s) : S.Typed<bk, D, S.sub(h, s), _>; ren(bk, G, h, S.inst(P, S.Lab{k}), dh, D, s, ok)),
        ren(bk, G, m, S.All{q, S.Enu{S.del(ks, k)}, P}, dm, D, s, ok),
        cs(t, S.Mat{k, h, m}, s, et), cs(T, S.All{q, S.Enu{ks}, P}, s, eT)}
    case S.Typed.efq{q, P, lv, et, eT}:
      S.Typed.efq{q, S.sub(P, S.sb.up(s)), lv, cs(t, S.Efq{}, s, et), cs(T, S.All{q, S.Enu{[]}, P}, s, eT)}
    case S.Typed.eql{a, b, A, dA, da, db, et, eT}:
      S.Typed.eql{S.sub(a, s), S.sub(b, s), S.sub(A, s), ren(bk, G, A, S.T1(), dA, D, s, ok), ren(bk, G, a, A, da, D, s, ok), ren(bk, G, b, A, db, D, s, ok),
        cs(t, S.Eql{a, b, A}, s, et), cs(T, S.T2(), s, eT)}
    case S.Typed.rfl{a, b, A, c, et, eT}:
      S.Typed.rfl{S.sub(a, s), S.sub(b, s), S.sub(A, s), conv.sub(bk, a, b, c, s), cs(t, S.Rfl{}, s, et), cs(T, S.Eql{a, b, A}, s, eT)}
    case S.Typed.rwt{+e, +P, f, +a, +b, +A, de, dP, fit, df, et}:
      S.Typed.rwt{S.sub(e, s), S.sub(P, S.sb.up(S.sb.up(s))), S.sub(f, s), S.sub(a, s), S.sub(b, s), S.sub(A, s),
        ren(bk, G, e, S.Eql{a, b, A}, de, D, s, ok),
        (%U.ss(a, 0n, s) : S.Typed<bk, S.Eql{_, S.Var{0n}, S.shift(S.sub(A, s), 0n, 1n)} <> S.sub(A, s) <> D, S.sub(P, S.sb.up(S.sb.up(s))), S.T1()>;
         %U.ss(A, 0n, s) : S.Typed<bk, S.Eql{S.sub(S.shift(a, 0n, 1n), S.sb.up(s)), S.Var{0n}, _} <> S.sub(A, s) <> D, S.sub(P, S.sb.up(S.sb.up(s))), S.T1()>;
         %U.up.z(s) : S.Typed<bk, S.Eql{S.sub(S.shift(a, 0n, 1n), S.sb.up(s)), _, S.sub(S.shift(A, 0n, 1n), S.sb.up(s))} <> S.sub(A, s) <> D, S.sub(P, S.sb.up(S.sb.up(s))), S.T1()>;
         ren(bk, S.Eql{S.shift(a, 0n, 1n), S.Var{0n}, S.shift(A, 0n, 1n)} <> A <> G, P, S.T1(), dP,
           S.sub(S.Eql{S.shift(a, 0n, 1n), S.Var{0n}, S.shift(A, 0n, 1n)}, S.sb.up(s)) <> S.sub(A, s) <> D, S.sb.up(S.sb.up(s)),
           RenOk.up{S.Eql{S.shift(a, 0n, 1n), S.Var{0n}, S.shift(A, 0n, 1n)}, S.sb.up(s), S.sub(A, s) <> D, A <> G, RenOk.up{A, s, D, G, ok, {==}, {==}, {==}}, {==}, {==}, {==}})),
        (%U.ss(e, 0n, s) : S.Fits<bk, S.inst(S.inst(S.sub(P, S.sb.up(S.sb.up(s))), _), S.sub(b, s)), S.sub(T, s)>;
         %I.inst.sub(P, S.shift(e, 0n, 1n), S.sb.up(s)) : S.Fits<bk, S.inst(_, S.sub(b, s)), S.sub(T, s)>;
         %I.inst.sub(S.inst(P, S.shift(e, 0n, 1n)), b, s) : S.Fits<bk, _, S.sub(T, s)>;
         fits.sub(bk, S.inst(S.inst(P, S.shift(e, 0n, 1n)), b), T, fit, s)),
        (%I.inst.sub(P, S.Rfl{}, S.sb.up(s)) : S.Typed<bk, D, S.sub(f, s), S.inst(_, S.sub(a, s))>;
         %I.inst.sub(S.inst(P, S.Rfl{}), a, s) : S.Typed<bk, D, S.sub(f, s), _>;
         ren(bk, G, f, S.inst(S.inst(P, S.Rfl{}), a), df, D, s, ok)),
        cs(t, S.Rwt{e, P, f}, s, et)}
    case S.Typed.conv{U0, d2, fit}:
      S.Typed.conv{S.sub(U0, s), ren(bk, G, t, U0, d2, D, s, ok), fits.sub(bk, U0, T, fit, s)}

# Weakening: what is typed under G is typed, one up, under one type more.
def wk(-bk: S.Book, -G: List<&2, S.Tm>, +t: S.Tm, +T: S.Tm, d: S.Typed<bk, G, t, T>, -X: S.Tm) -> S.Typed<bk, X <> G, S.shift(t, 0n, 1n), S.shift(T, 0n, 1n)>:
  %B.sh1(t) : S.Typed<bk, X <> G, _, S.shift(T, 0n, 1n)>
  %B.sh1(T) : S.Typed<bk, X <> G, S.sub(t, S.Sb{[], 1n}), _>
  ren(bk, G, t, T, d, X <> G, S.Sb{[], 1n}, RenOk.wk{X, {==}, {==}})

# Substitutions
# -------------

# s is well typed from G into D: G is empty (nil); or s puts a term v of
# type A for variable 0 (inst); or it is nothing, into a context whose
# first type converts with G's (conv); or it is such a substitution under
# a binder (up).
type SubOk<-bk: S.Book, -D: List<&2, S.Tm>, -s: S.Sb, -G: List<&2, S.Tm>> is Data:
  SubOk.nil{eG: {G == [] : List<&2, S.Tm>}}
  SubOk.inst{v: S.Tm, A: S.Tm, dv: S.Typed<bk, D, v, A>, es: {s == S.Sb{[v], 0n} : S.Sb}, eG: {G == A <> D : List<&2, S.Tm>}}
  SubOk.conv{A: S.Tm, C: S.Tm, -G0: List<&2, S.Tm>, c: S.Conv<bk, C, A>, es: {s == S.Sb{[], 0n} : S.Sb}, eD: {D == C <> G0 : List<&2, S.Tm>}, eG: {G == A <> G0 : List<&2, S.Tm>}}
  SubOk.up{A: S.Tm, s0: S.Sb, -D0: List<&2, S.Tm>, -G0: List<&2, S.Tm>, ok: SubOk<bk, D0, s0, G0>, es: {s == S.sb.up(s0) : S.Sb}, eD: {D == S.sub(A, s0) <> D0 : List<&2, S.Tm>}, eG: {G == A <> G0 : List<&2, S.Tm>}}

def Look(-bk: S.Book, -D: List<&2, S.Tm>, -s: S.Sb, -i: Nat, -A: S.Tm) -> Type:
  S.Typed<bk, D, S.sb.look(s, i), S.sub(S.shift(A, 0n, 1n+i), s)>

def lk.mv(-bk: S.Book, -D: List<&2, S.Tm>, -D2: List<&2, S.Tm>, -s: S.Sb, -s2: S.Sb, -i: Nat, -A: S.Tm, -A2: S.Tm, es: {s == s2 : S.Sb}, eD: {D == D2 : List<&2, S.Tm>}, eA: {A2 == A : S.Tm}, x: Look(bk, D2, s2, i, A2)) -> Look(bk, D, s, i, A):
  %Equal.sym(S.Sb, s, s2, es) : Look(bk, D, _, i, A)
  %Equal.sym(List<&2, S.Tm>, D, D2, eD) : Look(bk, _, s2, i, A)
  %eA : Look(bk, D2, s2, i, _)
  x

def lk.inst.z(-bk: S.Book, -D: List<&2, S.Tm>, +v: S.Tm, +A: S.Tm, dv: S.Typed<bk, D, v, A>) -> Look(bk, D, S.Sb{[v], 0n}, 0n, A):
  %Equal.sym(S.Tm, S.sub(S.shift(A, 0n, 1n), S.Sb{[v], 0n}), A, I.ish(A, 0n, v)) : S.Typed<bk, D, v, _>
  dv

def lk.inst.s(-bk: S.Book, -D: List<&2, S.Tm>, +v: S.Tm, +j: Nat, +A: S.Tm, at: {List.get(&2, S.Tm, D, j) == Some{A} : Maybe<&2, S.Tm>}) -> Look(bk, D, S.Sb{[v], 0n}, 1n+j, A):
  S.Typed.var{j, A, at, T.e.var(Nat.add(j, 0n), j, N.add0(j)),
    (%B.sa(A, 0n, 1n+j) : {S.sub(_, S.Sb{[v], 0n}) == S.shift(A, 0n, 1n+j) : S.Tm}; I.ish(S.shift(A, 0n, 1n+j), 0n, v))}

def lk.conv.z(-bk: S.Book, -G0: List<&2, S.Tm>, +A: S.Tm, +C: S.Tm, c: S.Conv<bk, C, A>) -> Look(bk, C <> G0, S.Sb{[], 0n}, 0n, A):
  S.Typed.conv{S.shift(C, 0n, 1n), S.Typed.var{0n, C, {==}, {==}, {==}},
    S.Fits.conv{(%Equal.sym(S.Tm, S.sub(S.shift(A, 0n, 1n), S.Sb{[], 0n}), S.shift(A, 0n, 1n), B.sid(S.shift(A, 0n, 1n), 0n)) : S.Conv<bk, S.shift(C, 0n, 1n), _>; conv.sh(bk, C, A, c))}}

def lk.conv.s(-bk: S.Book, -G0: List<&2, S.Tm>, -C: S.Tm, +j: Nat, +A: S.Tm, at: {List.get(&2, S.Tm, G0, j) == Some{A} : Maybe<&2, S.Tm>}) -> Look(bk, C <> G0, S.Sb{[], 0n}, 1n+j, A):
  S.Typed.var{1n+j, A, at, T.e.var(1n+Nat.add(j, 0n), 1n+j, N.cong.suc(Nat.add(j, 0n), j, N.add0(j))), B.sid(S.shift(A, 0n, 1n+1n+j), 0n)}

def lk.up.z(-bk: S.Book, +A: S.Tm, +s0: S.Sb, -D0: List<&2, S.Tm>) -> Look(bk, S.sub(A, s0) <> D0, S.sb.up(s0), 0n, A):
  S.Typed.var{0n, S.sub(A, s0), {==}, U.up.z(s0), U.ss(A, 0n, s0)}

def lk.up.s(-bk: S.Book, -X: S.Tm, -D0: List<&2, S.Tm>, +s0: S.Sb, +j: Nat, +A: S.Tm, x: Look(bk, D0, s0, j, A)) -> Look(bk, X <> D0, S.sb.up(s0), 1n+j, A):
  %Equal.sym(S.Tm, S.sb.look(S.sb.up(s0), 1n+j), S.shift(S.sb.look(s0, j), 0n, 1n), U.up.s(s0, j)) : S.Typed<bk, X <> D0, _, S.sub(S.shift(A, 0n, 1n+1n+j), S.sb.up(s0))>
  %B.sa(A, 0n, 1n+j) : S.Typed<bk, X <> D0, S.shift(S.sb.look(s0, j), 0n, 1n), S.sub(_, S.sb.up(s0))>
  %Equal.sym(S.Tm, S.sub(S.shift(S.shift(A, 0n, 1n+j), 0n, 1n), S.sb.up(s0)), S.shift(S.sub(S.shift(A, 0n, 1n+j), s0), 0n, 1n), U.ss(S.shift(A, 0n, 1n+j), 0n, s0)) : S.Typed<bk, X <> D0, S.shift(S.sb.look(s0, j), 0n, 1n), _>
  wk(bk, D0, S.sb.look(s0, j), S.sub(S.shift(A, 0n, 1n+j), s0), x, X)

def sub.look(-bk: S.Book, -D: List<&2, S.Tm>, -s: S.Sb, -G: List<&2, S.Tm>, ok: SubOk<bk, D, s, G>, +i: Nat, +A: S.Tm, at: {List.get(&2, S.Tm, G, i) == Some{A} : Maybe<&2, S.Tm>}) -> Look(bk, D, s, i, A):
  match ok i:
    case SubOk.nil{eG} j:
      Empty.absurd(Look(bk, D, s, j, A), (%at.nil(G, A, j, eG, at) : IsNone(_); Unit{}))
    case SubOk.inst{+v, +A0, dv, es, eG} 0n:
      lk.mv(bk, D, D, s, S.Sb{[v], 0n}, 0n, A, A0, es, {==}, hd(G, A0, D, A, eG, at), lk.inst.z(bk, D, v, A0, dv))
    case SubOk.inst{+v, +A0, dv, es, eG} 1n+j:
      lk.mv(bk, D, D, s, S.Sb{[v], 0n}, 1n+j, A, A, es, {==}, {==}, lk.inst.s(bk, D, v, j, A, tl(G, A0, D, A, j, eG, at)))
    case SubOk.conv{+A0, +C, G0, c, es, eD, eG} 0n:
      lk.mv(bk, D, C <> G0, s, S.Sb{[], 0n}, 0n, A, A0, es, eD, hd(G, A0, G0, A, eG, at), lk.conv.z(bk, G0, A0, C, c))
    case SubOk.conv{+A0, +C, G0, c, es, eD, eG} 1n+j:
      lk.mv(bk, D, C <> G0, s, S.Sb{[], 0n}, 1n+j, A, A, es, eD, {==}, lk.conv.s(bk, G0, C, j, A, tl(G, A0, G0, A, j, eG, at)))
    case SubOk.up{+A0, +s0, D0, G0, ok0, es, eD, eG} 0n:
      lk.mv(bk, D, S.sub(A0, s0) <> D0, s, S.sb.up(s0), 0n, A, A0, es, eD, hd(G, A0, G0, A, eG, at), lk.up.z(bk, A0, s0, D0))
    case SubOk.up{+A0, +s0, D0, G0, ok0, es, eD, eG} 1n+j:
      lk.mv(bk, D, S.sub(A0, s0) <> D0, s, S.sb.up(s0), 1n+j, A, A, es, eD, {==},
        lk.up.s(bk, S.sub(A0, s0), D0, s0, j, A, sub.look(bk, D0, s0, G0, ok0, j, A, tl(G, A0, G0, A, j, eG, at))))

# Typing survives a substitution.
def sub(-bk: S.Book, -G: List<&2, S.Tm>, -t: S.Tm, -T: S.Tm, d: S.Typed<bk, G, t, T>, -D: List<&2, S.Tm>, +s: S.Sb, +ok: SubOk<bk, D, s, G>) -> S.Typed<bk, D, S.sub(t, s), S.sub(T, s)>:
  match d:
    case S.Typed.var{+i, +A, at, et, eT}:
      mv(bk, D, t, S.Var{i}, T, S.shift(A, 0n, 1n+i), s, et, eT, sub.look(bk, D, s, G, ok, i, A, at))
    case S.Typed.ref{k, +D0, v, +s0, at, et, eT}:
      S.Typed.ref{k, D0, v, U.comp(s0, s), at, cs(t, S.Ref{k}, s, et),
        Equal.trans(S.Tm, S.sub(T, s), S.sub(S.sub(D0, s0), s), S.sub(D0, U.comp(s0, s)), cs(T, S.sub(D0, s0), s, eT),
          Equal.sym(S.Tm, S.sub(D0, U.comp(s0, s)), S.sub(S.sub(D0, s0), s), U.cc(D0, 0n, s0, s)))}
    case S.Typed.ann{x, dT, dx, et}:
      S.Typed.ann{S.sub(x, s), sub(bk, G, T, S.T1(), dT, D, s, ok), sub(bk, G, x, T, dx, D, s, ok), cs(t, S.Ann{x, T}, s, et)}
    case S.Typed.let{q, +v, +f, V, dv, S.When.not{e}, df, et}:
      S.Typed.let{q, S.sub(v, s), S.sub(f, S.sb.up(s)), S.sub(V, s), sub(bk, G, v, V, dv, D, s, ok), S.When.not{e},
        (%I.inst.sub(f, v, s) : S.Typed<bk, D, _, S.sub(T, s)>; sub(bk, G, S.inst(f, v), T, df, D, s, ok)),
        cs(t, S.Let{q, v, f}, s, et)}
    case S.Typed.let{q, +v, +f, V, dv, S.When.so{dV}, df, et}:
      S.Typed.let{q, S.sub(v, s), S.sub(f, S.sb.up(s)), S.sub(V, s), sub(bk, G, v, V, dv, D, s, ok), S.When.so{sub(bk, G, V, S.T2(), dV, D, s, ok)},
        (%I.inst.sub(f, v, s) : S.Typed<bk, D, _, S.sub(T, s)>; sub(bk, G, S.inst(f, v), T, df, D, s, ok)),
        cs(t, S.Let{q, v, f}, s, et)}
    case S.Typed.typ{q, dq, et, eT}:
      S.Typed.typ{S.sub(q, s), sub(bk, G, q, S.Enu{S.QS()}, dq, D, s, ok), cs(t, S.Typ{q}, s, et), cs(T, S.T1(), s, eT)}
    case S.Typed.min{a, b, da, db, et, eT}:
      S.Typed.min{S.sub(a, s), S.sub(b, s), sub(bk, G, a, S.Enu{S.QS()}, da, D, s, ok), sub(bk, G, b, S.Enu{S.QS()}, db, D, s, ok),
        cs(t, S.Min{a, b}, s, et), cs(T, S.Enu{S.QS()}, s, eT)}
    case S.Typed.all{+q, +A, B, dA, dB, et, eT}:
      S.Typed.all{q, S.sub(A, s), S.sub(B, S.sb.up(s)),
        (%kof(q, S.T1(), s) : S.Typed<bk, D, S.sub(A, s), _>; sub(bk, G, A, S.kindof(q, S.T1()), dA, D, s, ok)),
        sub(bk, A <> G, B, S.T1(), dB, S.sub(A, s) <> D, S.sb.up(s), SubOk.up{A, s, D, G, ok, {==}, {==}, {==}}),
        cs(t, S.All{q, A, B}, s, et), cs(T, S.T1(), s, eT)}
    case S.Typed.lam{p, q, +A, B, f, lv, S.When.not{e}, df, et, eT}:
      S.Typed.lam{p, q, S.sub(A, s), S.sub(B, S.sb.up(s)), S.sub(f, S.sb.up(s)), lv, S.When.not{e},
        sub(bk, A <> G, f, B, df, S.sub(A, s) <> D, S.sb.up(s), SubOk.up{A, s, D, G, ok, {==}, {==}, {==}}),
        cs(t, S.Lam{q, f}, s, et), cs(T, S.All{p, A, B}, s, eT)}
    case S.Typed.lam{p, q, +A, B, f, lv, S.When.so{dA}, df, et, eT}:
      S.Typed.lam{p, q, S.sub(A, s), S.sub(B, S.sb.up(s)), S.sub(f, S.sb.up(s)), lv, S.When.so{sub(bk, G, A, S.T2(), dA, D, s, ok)},
        sub(bk, A <> G, f, B, df, S.sub(A, s) <> D, S.sb.up(s), SubOk.up{A, s, D, G, ok, {==}, {==}, {==}}),
        cs(t, S.Lam{q, f}, s, et), cs(T, S.All{p, A, B}, s, eT)}
    case S.Typed.ap{q, f, +x, A, +B, df, dx, et, eT}:
      S.Typed.ap{q, S.sub(f, s), S.sub(x, s), S.sub(A, s), S.sub(B, S.sb.up(s)), sub(bk, G, f, S.All{q, A, B}, df, D, s, ok), sub(bk, G, x, A, dx, D, s, ok),
        cs(t, S.Ap{q, f, x}, s, et),
        Equal.trans(S.Tm, S.sub(T, s), S.sub(S.inst(B, x), s), S.inst(S.sub(B, S.sb.up(s)), S.sub(x, s)), cs(T, S.inst(B, x), s, eT), I.inst.sub(B, x, s))}
    case S.Typed.sig{+q, +A, B, +k, dA, dB, et, eT}:
      S.Typed.sig{q, S.sub(A, s), S.sub(B, S.sb.up(s)), S.sub(k, s),
        (%kof(q, S.Typ{k}, s) : S.Typed<bk, D, S.sub(A, s), _>; sub(bk, G, A, S.kindof(q, S.Typ{k}), dA, D, s, ok)),
        (%U.ss(k, 0n, s) : S.Typed<bk, S.sub(A, s) <> D, S.sub(B, S.sb.up(s)), S.Typ{_}>; sub(bk, A <> G, B, S.Typ{S.shift(k, 0n, 1n)}, dB, S.sub(A, s) <> D, S.sb.up(s), SubOk.up{A, s, D, G, ok, {==}, {==}, {==}})),
        cs(t, S.Sig{q, A, B}, s, et), cs(T, S.Typ{k}, s, eT)}
    case S.Typed.tup{q, +a, b, A, +B, da, db, et, eT}:
      S.Typed.tup{q, S.sub(a, s), S.sub(b, s), S.sub(A, s), S.sub(B, S.sb.up(s)), sub(bk, G, a, A, da, D, s, ok),
        (%I.inst.sub(B, a, s) : S.Typed<bk, D, S.sub(b, s), _>; sub(bk, G, b, S.inst(B, a), db, D, s, ok)),
        cs(t, S.Tup{q, a, b}, s, et), cs(T, S.Sig{q, A, B}, s, eT)}
    case S.Typed.prj{+q, +r, h, A, B, +P, lv, dh, et, eT}:
      S.Typed.prj{q, r, S.sub(h, s), S.sub(A, s), S.sub(B, S.sb.up(s)), S.sub(P, S.sb.up(s)), lv,
        (%B.tup.sub(P, r, s) : S.Typed<bk, D, S.sub(h, s), S.All{S.q.fld(r, q), S.sub(A, s), S.All{q, S.sub(B, S.sb.up(s)), _}}>; sub(bk, G, h, S.All{S.q.fld(r, q), A, S.All{q, B, S.sub(P, S.sb.tup(r))}}, dh, D, s, ok)),
        cs(t, S.Prj{h}, s, et), cs(T, S.All{q, S.Sig{r, A, B}, P}, s, eT)}
    case S.Typed.enu{ks, et, eT}:
      S.Typed.enu{ks, cs(t, S.Enu{ks}, s, et), cs(T, S.T2(), s, eT)}
    case S.Typed.lab{k, ks, mm, et, eT}:
      S.Typed.lab{k, ks, mm, cs(t, S.Lab{k}, s, et), cs(T, S.Enu{ks}, s, eT)}
    case S.Typed.mat{q, +k, ks, h, m, +P, lv, mm, dh, dm, et, eT}:
      S.Typed.mat{q, k, ks, S.sub(h, s), S.sub(m, s), S.sub(P, S.sb.up(s)), lv, mm,
        (%I.inst.sub(P, S.Lab{k}, s) : S.Typed<bk, D, S.sub(h, s), _>; sub(bk, G, h, S.inst(P, S.Lab{k}), dh, D, s, ok)),
        sub(bk, G, m, S.All{q, S.Enu{S.del(ks, k)}, P}, dm, D, s, ok),
        cs(t, S.Mat{k, h, m}, s, et), cs(T, S.All{q, S.Enu{ks}, P}, s, eT)}
    case S.Typed.efq{q, P, lv, et, eT}:
      S.Typed.efq{q, S.sub(P, S.sb.up(s)), lv, cs(t, S.Efq{}, s, et), cs(T, S.All{q, S.Enu{[]}, P}, s, eT)}
    case S.Typed.eql{a, b, A, dA, da, db, et, eT}:
      S.Typed.eql{S.sub(a, s), S.sub(b, s), S.sub(A, s), sub(bk, G, A, S.T1(), dA, D, s, ok), sub(bk, G, a, A, da, D, s, ok), sub(bk, G, b, A, db, D, s, ok),
        cs(t, S.Eql{a, b, A}, s, et), cs(T, S.T2(), s, eT)}
    case S.Typed.rfl{a, b, A, c, et, eT}:
      S.Typed.rfl{S.sub(a, s), S.sub(b, s), S.sub(A, s), conv.sub(bk, a, b, c, s), cs(t, S.Rfl{}, s, et), cs(T, S.Eql{a, b, A}, s, eT)}
    case S.Typed.rwt{+e, +P, f, +a, +b, +A, de, dP, fit, df, et}:
      S.Typed.rwt{S.sub(e, s), S.sub(P, S.sb.up(S.sb.up(s))), S.sub(f, s), S.sub(a, s), S.sub(b, s), S.sub(A, s),
        sub(bk, G, e, S.Eql{a, b, A}, de, D, s, ok),
        (%U.ss(a, 0n, s) : S.Typed<bk, S.Eql{_, S.Var{0n}, S.shift(S.sub(A, s), 0n, 1n)} <> S.sub(A, s) <> D, S.sub(P, S.sb.up(S.sb.up(s))), S.T1()>;
         %U.ss(A, 0n, s) : S.Typed<bk, S.Eql{S.sub(S.shift(a, 0n, 1n), S.sb.up(s)), S.Var{0n}, _} <> S.sub(A, s) <> D, S.sub(P, S.sb.up(S.sb.up(s))), S.T1()>;
         %U.up.z(s) : S.Typed<bk, S.Eql{S.sub(S.shift(a, 0n, 1n), S.sb.up(s)), _, S.sub(S.shift(A, 0n, 1n), S.sb.up(s))} <> S.sub(A, s) <> D, S.sub(P, S.sb.up(S.sb.up(s))), S.T1()>;
         sub(bk, S.Eql{S.shift(a, 0n, 1n), S.Var{0n}, S.shift(A, 0n, 1n)} <> A <> G, P, S.T1(), dP,
           S.sub(S.Eql{S.shift(a, 0n, 1n), S.Var{0n}, S.shift(A, 0n, 1n)}, S.sb.up(s)) <> S.sub(A, s) <> D, S.sb.up(S.sb.up(s)),
           SubOk.up{S.Eql{S.shift(a, 0n, 1n), S.Var{0n}, S.shift(A, 0n, 1n)}, S.sb.up(s), S.sub(A, s) <> D, A <> G, SubOk.up{A, s, D, G, ok, {==}, {==}, {==}}, {==}, {==}, {==}})),
        (%U.ss(e, 0n, s) : S.Fits<bk, S.inst(S.inst(S.sub(P, S.sb.up(S.sb.up(s))), _), S.sub(b, s)), S.sub(T, s)>;
         %I.inst.sub(P, S.shift(e, 0n, 1n), S.sb.up(s)) : S.Fits<bk, S.inst(_, S.sub(b, s)), S.sub(T, s)>;
         %I.inst.sub(S.inst(P, S.shift(e, 0n, 1n)), b, s) : S.Fits<bk, _, S.sub(T, s)>;
         fits.sub(bk, S.inst(S.inst(P, S.shift(e, 0n, 1n)), b), T, fit, s)),
        (%I.inst.sub(P, S.Rfl{}, S.sb.up(s)) : S.Typed<bk, D, S.sub(f, s), S.inst(_, S.sub(a, s))>;
         %I.inst.sub(S.inst(P, S.Rfl{}), a, s) : S.Typed<bk, D, S.sub(f, s), _>;
         sub(bk, G, f, S.inst(S.inst(P, S.Rfl{}), a), df, D, s, ok)),
        cs(t, S.Rwt{e, P, f}, s, et)}
    case S.Typed.conv{U0, d2, fit}:
      S.Typed.conv{S.sub(U0, s), sub(bk, G, t, U0, d2, D, s, ok), fits.sub(bk, U0, T, fit, s)}

# So a body typed under A, at a term of type A, is typed (upstream's
# typed_inst);
def inst(-bk: S.Book, -G: List<&2, S.Tm>, -f: S.Tm, -B0: S.Tm, +v: S.Tm, +A: S.Tm, d: S.Typed<bk, A <> G, f, B0>, dv: S.Typed<bk, G, v, A>) -> S.Typed<bk, G, S.inst(f, v), S.inst(B0, v)>:
  sub(bk, A <> G, f, B0, d, G, S.Sb{[v], 0n}, SubOk.inst{v, A, dv, {==}, {==}})

# a term typed under A is typed under any C that converts with A
# (upstream's ctx_par);
def ctx(-bk: S.Book, -G: List<&2, S.Tm>, +t: S.Tm, +T: S.Tm, +A: S.Tm, +C: S.Tm, d: S.Typed<bk, A <> G, t, T>, c: S.Conv<bk, C, A>) -> S.Typed<bk, C <> G, t, T>:
  %B.sid(t, 0n) : S.Typed<bk, C <> G, _, T>
  %B.sid(T, 0n) : S.Typed<bk, C <> G, S.sub(t, S.Sb{[], 0n}), _>
  sub(bk, A <> G, t, T, d, C <> G, S.Sb{[], 0n}, SubOk.conv{A, C, G, c, {==}, {==}, {==}})

# and a term typed under nothing is typed, substituted, under anything.
def closed(-bk: S.Book, -t: S.Tm, -T: S.Tm, d: S.Typed<bk, [], t, T>, -D: List<&2, S.Tm>, +s: S.Sb) -> S.Typed<bk, D, S.sub(t, s), S.sub(T, s)>:
  sub(bk, [], t, T, d, D, s, SubOk.nil{{==}})

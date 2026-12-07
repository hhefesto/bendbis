#!/usr/bin/env bash
# kconv.sh: an authoring aid, not a proof. It prints impl/proof/KConv.bend:
# the kernel's conversion, quantity order and fitting say what the
# calculus's do. Where an operation matches on a term most forms fall to
# one last case, and a proof must name each: those are written once here.
# What it prints is checked like any proof:
# bend impl/proof/KConv.bend --verdict.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
o() {
  local skip=" $1 " pat="$2" body="$3" n f
  while read -r n f; do
    case "$skip" in *" $n "*) continue ;; esac
    printf '    case %s:\n      %s\n' "${pat//@/$f}" "${body//@/$f}"
  done < "$here/forms.txt"
}
PS='Maybe<&2, List<&2, Kn.TP>>'

cat <<'EOF'
import Base
import ../../Spec.bend as S
import ../Kernel.bend as Kn
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Par.bend as P
import ./Conv.bend as K
import ./KEq.bend as E
import ./Wnf.bend as Wn

# The kernel's conversion, quantity order and fitting (Kernel.bend: cv)
# say what the calculus's do (upstream's conv_sound, qge_sound,
# fits_sound): where an operation answers True, its two terms convert,
# or the one is at least the other, or the one fits the other; in a book
# whose bodies are closed.

# Conversion goes inside a term
# -----------------------------

# A term with one hole, at any part two weak heads are compared on.
type Cx is Data:
  TypQ{}
  MinL{+b: S.Tm}
  MinR{+a: S.Tm}
  AllA{+q: S.Q, +B: S.Tm}
  AllB{+q: S.Q, +A: S.Tm}
  LamB{+q: S.Q}
  ApL{+q: S.Q, +x: S.Tm}
  ApR{+q: S.Q, +f: S.Tm}
  SigA{+q: S.Q, +B: S.Tm}
  SigB{+q: S.Q, +A: S.Tm}
  TupL{+q: S.Q, +b: S.Tm}
  TupR{+q: S.Q, +a: S.Tm}
  PrjH{}
  MatH{+k: Nat, +m: S.Tm}
  MatM{+k: Nat, +h: S.Tm}
  EqlA{+b: S.Tm, +A: S.Tm}
  EqlB{+a: S.Tm, +A: S.Tm}
  EqlT{+a: S.Tm, +b: S.Tm}
  RwtE{+P: S.Tm, +f: S.Tm}
  RwtP{+e: S.Tm, +f: S.Tm}
  RwtF{+e: S.Tm, +P: S.Tm}

def plug(c: Cx, t: S.Tm) -> S.Tm:
  match c:
    case TypQ{}:
      S.Typ{t}
    case MinL{y}:
      S.Min{t, y}
    case MinR{x}:
      S.Min{x, t}
    case AllA{q, y}:
      S.All{q, t, y}
    case AllB{q, x}:
      S.All{q, x, t}
    case LamB{q}:
      S.Lam{q, t}
    case ApL{q, y}:
      S.Ap{q, t, y}
    case ApR{q, x}:
      S.Ap{q, x, t}
    case SigA{q, y}:
      S.Sig{q, t, y}
    case SigB{q, x}:
      S.Sig{q, x, t}
    case TupL{q, y}:
      S.Tup{q, t, y}
    case TupR{q, x}:
      S.Tup{q, x, t}
    case PrjH{}:
      S.Prj{t}
    case MatH{k, y}:
      S.Mat{k, t, y}
    case MatM{k, x}:
      S.Mat{k, x, t}
    case EqlA{y, z}:
      S.Eql{t, y, z}
    case EqlB{x, z}:
      S.Eql{x, t, z}
    case EqlT{x, y}:
      S.Eql{x, y, t}
    case RwtE{y, z}:
      S.Rwt{t, y, z}
    case RwtP{x, z}:
      S.Rwt{x, t, z}
    case RwtF{x, y}:
      S.Rwt{x, y, t}

# A step in the hole is a step of the whole,
def par.plug(-bk: S.Book, c: Cx, +a: S.Tm, +b: S.Tm, p: S.Par<bk, a, b>) -> S.Par<bk, plug(c, a), plug(c, b)>:
  match c:
    case TypQ{}:
      S.Par.typ{a, b, p, {==}, {==}}
    case MinL{+y}:
      S.Par.min{a, b, y, y, p, P.refl(bk, y), {==}, {==}}
    case MinR{+x}:
      S.Par.min{x, x, a, b, P.refl(bk, x), p, {==}, {==}}
    case AllA{+q, +y}:
      S.Par.all{q, a, b, y, y, p, P.refl(bk, y), {==}, {==}}
    case AllB{+q, +x}:
      S.Par.all{q, x, x, a, b, P.refl(bk, x), p, {==}, {==}}
    case LamB{+q}:
      S.Par.lam{q, q, a, b, p, P.q.refl(q), {==}, {==}}
    case ApL{+q, +y}:
      S.Par.ap{q, a, b, y, y, p, P.refl(bk, y), {==}, {==}}
    case ApR{+q, +x}:
      S.Par.ap{q, x, x, a, b, P.refl(bk, x), p, {==}, {==}}
    case SigA{+q, +y}:
      S.Par.sig{q, a, b, y, y, p, P.refl(bk, y), {==}, {==}}
    case SigB{+q, +x}:
      S.Par.sig{q, x, x, a, b, P.refl(bk, x), p, {==}, {==}}
    case TupL{+q, +y}:
      S.Par.tup{q, a, b, y, y, p, P.refl(bk, y), {==}, {==}}
    case TupR{+q, +x}:
      S.Par.tup{q, x, x, a, b, P.refl(bk, x), p, {==}, {==}}
    case PrjH{}:
      S.Par.prj{a, b, p, {==}, {==}}
    case MatH{+k, +y}:
      S.Par.mat{k, a, b, y, y, p, P.refl(bk, y), {==}, {==}}
    case MatM{+k, +x}:
      S.Par.mat{k, x, x, a, b, P.refl(bk, x), p, {==}, {==}}
    case EqlA{+y, +z}:
      S.Par.eql{a, b, y, y, z, z, p, P.refl(bk, y), P.refl(bk, z), {==}, {==}}
    case EqlB{+x, +z}:
      S.Par.eql{x, x, a, b, z, z, P.refl(bk, x), p, P.refl(bk, z), {==}, {==}}
    case EqlT{+x, +y}:
      S.Par.eql{x, x, y, y, a, b, P.refl(bk, x), P.refl(bk, y), p, {==}, {==}}
    case RwtE{+y, +z}:
      S.Par.rwt{a, b, y, y, z, z, p, P.refl(bk, y), P.refl(bk, z), {==}, {==}}
    case RwtP{+x, +z}:
      S.Par.rwt{x, x, a, b, z, z, P.refl(bk, x), p, P.refl(bk, z), {==}, {==}}
    case RwtF{+x, +y}:
      S.Par.rwt{x, x, y, y, a, b, P.refl(bk, x), P.refl(bk, y), p, {==}, {==}}

# so is a path (its first term comes after it, with an equation: see
# Joins),
def pars.plug(-bk: S.Book, +c: Cx, -a: S.Tm, -m: S.Tm, ps: S.Pars<bk, a, m>, +a2: S.Tm, +ea: {a2 == a : S.Tm}) -> S.Pars<bk, plug(c, a), plug(c, m)>:
  match ps:
    case S.Pars.refl{e}:
      S.Pars.refl{Equal.cong(S.Tm, S.Tm, z => plug(c, z), a, m, e)}
    case S.Pars.step{+n, p, rest}:
      S.Pars.step{plug(c, n),
        (%ea : S.Par<bk, plug(c, _), plug(c, n)>; par.plug(bk, c, a2, n, (%Equal.sym(S.Tm, a2, a, ea) : S.Par<bk, _, n>; p))),
        pars.plug(bk, c, n, m, rest, n, {==})}

# and so two terms that convert, put in one hole, convert.
def conv.plug(-bk: S.Book, +c: Cx, +a: S.Tm, +b: S.Tm, cv: S.Conv<bk, a, b>) -> S.Conv<bk, plug(c, a), plug(c, b)>:
  match cv:
    case S.Conv{+m, l, r}:
      S.Conv{plug(c, m), pars.plug(bk, c, a, m, l, a, {==}), pars.plug(bk, c, b, m, r, b, {==})}

# equal terms convert
def ceq(-bk: S.Book, +a: S.Tm, -b: S.Tm, e: {a == b : S.Tm}) -> S.Conv<bk, a, b>:
  %e : S.Conv<bk, a, _>
  K.refl(bk, a)

# a converts with m, which b is: so with b
def to.b(-bk: S.Book, -a: S.Tm, -b: S.Tm, -m: S.Tm, eb: {b == m : S.Tm}, c: S.Conv<bk, a, m>) -> S.Conv<bk, a, b>:
  %Equal.sym(S.Tm, b, m, eb) : S.Conv<bk, a, _>
  c

# Forms whose parts convert, convert: of two parts,
EOF
two() { # name former-with-@1-@2 ctxL(y) ctxR(x2) [extra params] [extra args in types]
  local n="$1" f="$2" cl="$3" cr="$4" xp="${5:-}"
  local a="${f//@1/x}"; a="${a//@2/y}"
  local m="${f//@1/x2}"; m="${m//@2/y}"
  local b="${f//@1/x2}"; b="${b//@2/y2}"
  cat <<EOF
def $n.conv(+bk: S.Book, ${xp}+x: S.Tm, +x2: S.Tm, +y: S.Tm, +y2: S.Tm, cx: S.Conv<bk, x, x2>, cy: S.Conv<bk, y, y2>) -> S.Conv<bk, $a, $b>:
  K.trans(bk, $a, $m, $b, conv.plug(bk, $cl, x, x2, cx), conv.plug(bk, $cr, y, y2, cy))

EOF
}
two min 'S.Min{@1, @2}' 'MinL{y}' 'MinR{x2}'
two all 'S.All{q, @1, @2}' 'AllA{q, y}' 'AllB{q, x2}' '+q: S.Q, '
two ap 'S.Ap{q, @1, @2}' 'ApL{q, y}' 'ApR{q, x2}' '+q: S.Q, '
two sig 'S.Sig{q, @1, @2}' 'SigA{q, y}' 'SigB{q, x2}' '+q: S.Q, '
two tup 'S.Tup{q, @1, @2}' 'TupL{q, y}' 'TupR{q, x2}' '+q: S.Q, '
two mat 'S.Mat{k, @1, @2}' 'MatH{k, y}' 'MatM{k, x2}' '+k: Nat, '
cat <<'EOF'
# of three,
def eql.conv(+bk: S.Book, +x: S.Tm, +x2: S.Tm, +y: S.Tm, +y2: S.Tm, +z: S.Tm, +z2: S.Tm, cx: S.Conv<bk, x, x2>, cy: S.Conv<bk, y, y2>, cz: S.Conv<bk, z, z2>) -> S.Conv<bk, S.Eql{x, y, z}, S.Eql{x2, y2, z2}>:
  K.trans(bk, S.Eql{x, y, z}, S.Eql{x2, y, z}, S.Eql{x2, y2, z2}, conv.plug(bk, EqlA{y, z}, x, x2, cx),
    K.trans(bk, S.Eql{x2, y, z}, S.Eql{x2, y2, z}, S.Eql{x2, y2, z2}, conv.plug(bk, EqlB{x2, z}, y, y2, cy), conv.plug(bk, EqlT{x2, y2}, z, z2, cz)))

def rwt.conv(+bk: S.Book, +x: S.Tm, +x2: S.Tm, +y: S.Tm, +y2: S.Tm, +z: S.Tm, +z2: S.Tm, cx: S.Conv<bk, x, x2>, cy: S.Conv<bk, y, y2>, cz: S.Conv<bk, z, z2>) -> S.Conv<bk, S.Rwt{x, y, z}, S.Rwt{x2, y2, z2}>:
  K.trans(bk, S.Rwt{x, y, z}, S.Rwt{x2, y, z}, S.Rwt{x2, y2, z2}, conv.plug(bk, RwtE{y, z}, x, x2, cx),
    K.trans(bk, S.Rwt{x2, y, z}, S.Rwt{x2, y2, z}, S.Rwt{x2, y2, z2}, conv.plug(bk, RwtP{x2, z}, y, y2, cy), conv.plug(bk, RwtF{x2, y2}, z, z2, cz)))

# and two lambdas of one quantity as conversion sees it: a + lambda
# steps to a plain one.
def lin.ok(q: S.Q) -> {Bool.or(S.q.eq(S.q.lin(q), q), S.q.eq(S.q.lin(q), S.q.lin(q))) == True{} : Bool}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      {==}
    case S.Q2{}:
      {==}

def lam.lin(-bk: S.Book, +q: S.Q, +x: S.Tm) -> S.Conv<bk, S.Lam{q, x}, S.Lam{S.q.lin(q), x}>:
  P.conv(bk, S.Lam{q, x}, S.Lam{S.q.lin(q), x}, S.Par.lam{q, S.q.lin(q), x, x, P.refl(bk, x), lin.ok(q), {==}, {==}})

def lam.conv(+bk: S.Book, +q: S.Q, +p: S.Q, +x: S.Tm, +x2: S.Tm, el: {S.q.lin(q) == S.q.lin(p) : S.Q}, cx: S.Conv<bk, x, x2>) -> S.Conv<bk, S.Lam{q, x}, S.Lam{p, x2}>:
  K.trans(bk, S.Lam{q, x}, S.Lam{S.q.lin(q), x}, S.Lam{p, x2}, lam.lin(bk, q, x),
    K.trans(bk, S.Lam{S.q.lin(q), x}, S.Lam{S.q.lin(q), x2}, S.Lam{p, x2}, conv.plug(bk, LamB{S.q.lin(q)}, x, x2, cx),
      (%Equal.sym(S.Q, S.q.lin(q), S.q.lin(p), el) : S.Conv<bk, S.Lam{_, x2}, S.Lam{p, x2}>; K.sym(bk, S.Lam{p, x2}, S.Lam{S.q.lin(p), x2}, lam.lin(bk, p, x2)))))

# Pairs of terms that convert
# ---------------------------

def AllC(-bk: S.Book, ps: List<&2, Kn.TP>) -> Type:
  match ps:
    case Nil{}:
      Unit
    case Con{Kn.TP{x, y}, r}:
      S.Conv<bk, x, y> & AllC(bk, r)

def NoPs(m: Maybe<&2, List<&2, Kn.TP>>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{x}:
      Empty

def ups(m: Maybe<&2, List<&2, Kn.TP>>) -> List<&2, Kn.TP>:
  match m:
    case None{}:
      []
    case Some{x}:
      x

# yes.if answers a list only where its test holds, and then its list
def yi.c(c: Bool, -xs: List<&2, Kn.TP>, -ps: List<&2, Kn.TP>, e: {Kn.yes.if(c, xs) == Some{ps} : Maybe<&2, List<&2, Kn.TP>>}) -> {c == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, (%e : NoPs(_); Unit{}))

def yi.x(c: Bool, -xs: List<&2, Kn.TP>, -ps: List<&2, Kn.TP>, e: {Kn.yes.if(c, xs) == Some{ps} : Maybe<&2, List<&2, Kn.TP>>}) -> {ps == xs : List<&2, Kn.TP>}:
  match c:
    case True{}:
      Equal.sym(List<&2, Kn.TP>, xs, ps, Equal.cong(Maybe<&2, List<&2, Kn.TP>>, List<&2, Kn.TP>, m => ups(m), Some{xs}, Some{ps}, e))
    case False{}:
      Empty.absurd({ps == xs : List<&2, Kn.TP>}, (%e : NoPs(_); Unit{}))

def allc.mv(-bk: S.Book, -ps: List<&2, Kn.TP>, -xs: List<&2, Kn.TP>, e: {ps == xs : List<&2, Kn.TP>}, h: AllC(bk, ps)) -> AllC(bk, xs):
  %e : AllC(bk, _)
  h

def h1(-bk: S.Book, -x: S.Tm, -x2: S.Tm, h: AllC(bk, [Kn.TP{x, x2}])) -> S.Conv<bk, x, x2>:
  (c1, u) = h
  c1

def one.conv(-bk: S.Book, +c: Cx, +x: S.Tm, +x2: S.Tm, h: AllC(bk, [Kn.TP{x, x2}])) -> S.Conv<bk, plug(c, x), plug(c, x2)>:
  conv.plug(bk, c, x, x2, h1(bk, x, x2, h))

EOF
two2() { # name former: from the list of two pairs
  local n="$1" f="$2" xp="${3:-}" xa="${4:-}"
  local a="${f//@1/x}"; a="${a//@2/y}"
  local b="${f//@1/x2}"; b="${b//@2/y2}"
  cat <<EOF
def $n.ps(+bk: S.Book, ${xp}+x: S.Tm, +x2: S.Tm, +y: S.Tm, +y2: S.Tm, h: AllC(bk, [Kn.TP{x, x2}, Kn.TP{y, y2}])) -> S.Conv<bk, $a, $b>:
  (c1, (c2, u)) = h
  $n.conv(bk, ${xa}x, x2, y, y2, c1, c2)

EOF
}
two2 min 'S.Min{@1, @2}'
two2 all 'S.All{q, @1, @2}' '+q: S.Q, ' 'q, '
two2 ap 'S.Ap{q, @1, @2}' '+q: S.Q, ' 'q, '
two2 sig 'S.Sig{q, @1, @2}' '+q: S.Q, ' 'q, '
two2 tup 'S.Tup{q, @1, @2}' '+q: S.Q, ' 'q, '
two2 mat 'S.Mat{k, @1, @2}' '+k: Nat, ' 'k, '
cat <<'EOF'
def eql.ps(+bk: S.Book, +x: S.Tm, +x2: S.Tm, +y: S.Tm, +y2: S.Tm, +z: S.Tm, +z2: S.Tm, h: AllC(bk, [Kn.TP{x, x2}, Kn.TP{y, y2}, Kn.TP{z, z2}])) -> S.Conv<bk, S.Eql{x, y, z}, S.Eql{x2, y2, z2}>:
  (c1, (c2, (c3, u))) = h
  eql.conv(bk, x, x2, y, y2, z, z2, c1, c2, c3)

def rwt.ps(+bk: S.Book, +x: S.Tm, +x2: S.Tm, +y: S.Tm, +y2: S.Tm, +z: S.Tm, +z2: S.Tm, h: AllC(bk, [Kn.TP{x, x2}, Kn.TP{y, y2}, Kn.TP{z, z2}])) -> S.Conv<bk, S.Rwt{x, y, z}, S.Rwt{x2, y2, z2}>:
  (c1, (c2, (c3, u))) = h
  rwt.conv(bk, x, x2, y, y2, z, z2, c1, c2, c3)

# the form at a's quantity, where a's quantity is b's
def qmv(-bk: S.Book, -F: S.Q -> S.Tm, -a: S.Tm, -q: S.Q, -p: S.Q, eq: {q == p : S.Q}, c: S.Conv<bk, a, F(q)>) -> S.Conv<bk, a, F(p)>:
  %eq : S.Conv<bk, a, F(_)>
  c

def nmv(-bk: S.Book, -F: Nat -> S.Tm, -a: S.Tm, -q: Nat, -p: Nat, eq: {q == p : Nat}, c: S.Conv<bk, a, F(q)>) -> S.Conv<bk, a, F(p)>:
  %eq : S.Conv<bk, a, F(_)>
  c

def kmv(-bk: S.Book, -a: S.Tm, -q: List<&2, Nat>, -p: List<&2, Nat>, eq: {q == p : List<&2, Nat>}, c: S.Conv<bk, a, S.Enu{q}>) -> S.Conv<bk, a, S.Enu{p}>:
  %eq : S.Conv<bk, a, S.Enu{_}>
  c

# Two weak heads whose parts convert, convert (upstream's parts_conv).
def parts.ok(+bk: S.Book, +a: S.Tm, +b: S.Tm, -ps: List<&2, Kn.TP>, +e: {Kn.parts(a, b) == Some{ps} : Maybe<&2, List<&2, Kn.TP>>}, h: AllC(bk, ps)) -> S.Conv<bk, a, b>:
  match a:
EOF
tg() { printf 'Nat.is_eq(T.tag(b), %sn)' "$1"; }
# number atoms: Var Ref Lab
natom() { # Name tag
  local c0; c0="$(tg "$2")"; local c1="Nat.is_eq(i, T.cn(b))"; local C="Bool.and($c0, $c1)"
  cat <<EOF
    case S.$1{i}:
      to.b(bk, S.$1{i}, b, S.$1{T.cn(b)}, E.isf(b, $2n, G.and.l($c0, $c1, yi.c($C, [], ps, e))),
        nmv(bk, n => S.$1{n}, S.$1{i}, i, T.cn(b), N.eq.yes(i, T.cn(b), G.and.r($c0, $c1, yi.c($C, [], ps, e))), K.refl(bk, S.$1{i})))
EOF
}
atom0() { # Name tag
  local c0; c0="$(tg "$2")"
  cat <<EOF
    case S.$1{}:
      to.b(bk, S.$1{}, b, S.$1{}, E.isf(b, $2n, yi.c($c0, [], ps, e)), K.refl(bk, S.$1{}))
EOF
}
none() { # pattern
  printf '    case %s:\n      Empty.absurd(S.Conv<bk, %s, b>, (%%e : NoPs(_); Unit{}))\n' "$1" "$1"
}
p1() { # Name tag ctx
  local c0; c0="$(tg "$2")"; local X="[Kn.TP{x, T.c1(b)}]"
  cat <<EOF
    case S.$1{x}:
      to.b(bk, S.$1{x}, b, S.$1{T.c1(b)}, E.isf(b, $2n, yi.c($c0, $X, ps, e)), one.conv(bk, $3, x, T.c1(b), allc.mv(bk, ps, $X, yi.x($c0, $X, ps, e), h)))
EOF
}
p2() { # Name tag lemma     (no quantity)
  local c0; c0="$(tg "$2")"; local X="[Kn.TP{x, T.c1(b)}, Kn.TP{y, T.c2(b)}]"
  cat <<EOF
    case S.$1{x, y}:
      to.b(bk, S.$1{x, y}, b, S.$1{T.c1(b), T.c2(b)}, E.isf(b, $2n, yi.c($c0, $X, ps, e)), $3.ps(bk, x, T.c1(b), y, T.c2(b), allc.mv(bk, ps, $X, yi.x($c0, $X, ps, e), h)))
EOF
}
p3() { # Name tag lemma
  local c0; c0="$(tg "$2")"; local X="[Kn.TP{x, T.c1(b)}, Kn.TP{y, T.c2(b)}, Kn.TP{z, T.c3(b)}]"
  cat <<EOF
    case S.$1{x, y, z}:
      to.b(bk, S.$1{x, y, z}, b, S.$1{T.c1(b), T.c2(b), T.c3(b)}, E.isf(b, $2n, yi.c($c0, $X, ps, e)), $3.ps(bk, x, T.c1(b), y, T.c2(b), z, T.c3(b), allc.mv(bk, ps, $X, yi.x($c0, $X, ps, e), h)))
EOF
}
pq2() { # Name tag lemma     (a quantity and two terms)
  local c0; c0="$(tg "$2")"; local c1="S.q.eq(q, T.cq(b))"; local C="Bool.and($c0, $c1)"; local X="[Kn.TP{x, T.c1(b)}, Kn.TP{y, T.c2(b)}]"
  cat <<EOF
    case S.$1{q, x, y}:
      to.b(bk, S.$1{q, x, y}, b, S.$1{T.cq(b), T.c1(b), T.c2(b)}, E.isf(b, $2n, G.and.l($c0, $c1, yi.c($C, $X, ps, e))),
        qmv(bk, p => S.$1{p, T.c1(b), T.c2(b)}, S.$1{q, x, y}, q, T.cq(b), E.qeq(q, T.cq(b), G.and.r($c0, $c1, yi.c($C, $X, ps, e))),
          $3.ps(bk, q, x, T.c1(b), y, T.c2(b), allc.mv(bk, ps, $X, yi.x($C, $X, ps, e), h))))
EOF
}
natom Var 0
natom Ref 1
none 'S.Ann{x, y}'
none 'S.Let{q, x, y}'
p1 Typ 4 'TypQ{}'
p2 Min 5 min
pq2 All 6 all
# Lam
c0="$(tg 7)"; c1="S.q.eq(S.q.lin(q), S.q.lin(T.cq(b)))"; C="Bool.and($c0, $c1)"; X="[Kn.TP{x, T.c1(b)}]"
cat <<EOF
    case S.Lam{q, x}:
      to.b(bk, S.Lam{q, x}, b, S.Lam{T.cq(b), T.c1(b)}, E.isf(b, 7n, G.and.l($c0, $c1, yi.c($C, $X, ps, e))),
        lam.conv(bk, q, T.cq(b), x, T.c1(b), E.qeq(S.q.lin(q), S.q.lin(T.cq(b)), G.and.r($c0, $c1, yi.c($C, $X, ps, e))), h1(bk, x, T.c1(b), allc.mv(bk, ps, $X, yi.x($C, $X, ps, e), h))))
EOF
pq2 Ap 8 ap
pq2 Sig 9 sig
pq2 Tup 10 tup
p1 Prj 11 'PrjH{}'
# Enu
c0="$(tg 12)"; c1="Kn.nats.eq(ks, Kn.ce(b))"; C="Bool.and($c0, $c1)"
cat <<EOF
    case S.Enu{ks}:
      to.b(bk, S.Enu{ks}, b, S.Enu{Kn.ce(b)}, E.isf(b, 12n, G.and.l($c0, $c1, yi.c($C, [], ps, e))),
        kmv(bk, S.Enu{ks}, ks, Kn.ce(b), E.nats.ok(ks, Kn.ce(b), G.and.r($c0, $c1, yi.c($C, [], ps, e))), K.refl(bk, S.Enu{ks})))
EOF
natom Lab 13
# Mat
c0="$(tg 14)"; c1="Nat.is_eq(k, T.cn(b))"; C="Bool.and($c0, $c1)"; X="[Kn.TP{x, T.c1(b)}, Kn.TP{y, T.c2(b)}]"
cat <<EOF
    case S.Mat{k, x, y}:
      to.b(bk, S.Mat{k, x, y}, b, S.Mat{T.cn(b), T.c1(b), T.c2(b)}, E.isf(b, 14n, G.and.l($c0, $c1, yi.c($C, $X, ps, e))),
        nmv(bk, n => S.Mat{n, T.c1(b), T.c2(b)}, S.Mat{k, x, y}, k, T.cn(b), N.eq.yes(k, T.cn(b), G.and.r($c0, $c1, yi.c($C, $X, ps, e))),
          mat.ps(bk, k, x, T.c1(b), y, T.c2(b), allc.mv(bk, ps, $X, yi.x($C, $X, ps, e), h))))
EOF
atom0 Efq 15
p3 Eql 16 eql
atom0 Rfl 17
p3 Rwt 18 rwt

cat <<'EOF'

# Two calls of one def on arguments that convert, convert.
def calls.ap2(+bk: S.Book, +q: S.Q, +f: S.Tm, +x: S.Tm, +b: S.Tm, -p2: List<&2, Kn.TP>, +ec: {Bool.and(Nat.is_eq(T.tag(b), 8n), S.q.eq(q, T.cq(b))) == True{} : Bool}, h: AllC(bk, Kn.TP{x, T.c2(b)} <> p2), ih: AllC(bk, p2) -> S.Conv<bk, f, T.c1(b)>) -> S.Conv<bk, S.Ap{q, f, x}, b>:
  (cx, h2) = h
  to.b(bk, S.Ap{q, f, x}, b, S.Ap{T.cq(b), T.c1(b), T.c2(b)}, E.isf(b, 8n, G.and.l(Nat.is_eq(T.tag(b), 8n), S.q.eq(q, T.cq(b)), ec)),
    qmv(bk, p => S.Ap{p, T.c1(b), T.c2(b)}, S.Ap{q, f, x}, q, T.cq(b), E.qeq(q, T.cq(b), G.and.r(Nat.is_eq(T.tag(b), 8n), S.q.eq(q, T.cq(b)), ec)),
      ap.conv(bk, q, f, T.c1(b), x, T.c2(b), ih(h2), cx)))

def calls.ap(+bk: S.Book, +q: S.Q, +f: S.Tm, +x: S.Tm, +b: S.Tm, c: Bool, r: Maybe<&2, List<&2, Kn.TP>>, +ec: {Bool.and(Nat.is_eq(T.tag(b), 8n), S.q.eq(q, T.cq(b))) == c : Bool}, -ps: List<&2, Kn.TP>, e: {Kn.calls.go(c, r, x, T.c2(b)) == Some{ps} : Maybe<&2, List<&2, Kn.TP>>}, h: AllC(bk, ps), ih: @ps2: List<&2, Kn.TP> -> {r == Some{ps2} : Maybe<&2, List<&2, Kn.TP>>} -> AllC(bk, ps2) -> S.Conv<bk, f, T.c1(b)>) -> S.Conv<bk, S.Ap{q, f, x}, b>:
  match c r:
    case True{} Some{p2}:
      calls.ap2(bk, q, f, x, b, p2, ec,
        allc.mv(bk, ps, Kn.TP{x, T.c2(b)} <> p2, Equal.sym(List<&2, Kn.TP>, Kn.TP{x, T.c2(b)} <> p2, ps, Equal.cong(Maybe<&2, List<&2, Kn.TP>>, List<&2, Kn.TP>, m => ups(m), Some{Kn.TP{x, T.c2(b)} <> p2}, Some{ps}, e)), h),
        h2 => ih(p2, {==}, h2))
    case True{} None{}:
      Empty.absurd(S.Conv<bk, S.Ap{q, f, x}, b>, (%e : NoPs(_); Unit{}))
    case False{} o:
      Empty.absurd(S.Conv<bk, S.Ap{q, f, x}, b>, (%e : NoPs(_); Unit{}))

def calls.ok(+bk: S.Book, +a: S.Tm, +b: S.Tm, -ps: List<&2, Kn.TP>, +e: {Kn.calls(bk, a, b) == Some{ps} : Maybe<&2, List<&2, Kn.TP>>}, h: AllC(bk, ps)) -> S.Conv<bk, a, b>:
  match a:
    case S.Ap{q, f, x}:
      calls.ap(bk, q, f, x, b, Bool.and(Nat.is_eq(T.tag(b), 8n), S.q.eq(q, T.cq(b))), Kn.calls(bk, f, T.c1(b)), {==}, ps, e, h, ps2 => e2 => h2 => calls.ok(bk, f, T.c1(b), ps2, e2, h2))
EOF
c0="Kn.tyd(List.get(&2, S.Def, bk, k))"; c1="Nat.is_eq(T.tag(b), 1n)"; c2="Nat.is_eq(k, T.cn(b))"; C="Bool.and($c0, Bool.and($c1, $c2))"
cat <<EOF
    case S.Ref{k}:
      to.b(bk, S.Ref{k}, b, S.Ref{T.cn(b)}, E.isf(b, 1n, G.and.l($c1, $c2, G.and.r($c0, Bool.and($c1, $c2), yi.c($C, [], ps, e)))),
        nmv(bk, n => S.Ref{n}, S.Ref{k}, k, T.cn(b), N.eq.yes(k, T.cn(b), G.and.r($c1, $c2, G.and.r($c0, Bool.and($c1, $c2), yi.c($C, [], ps, e)))), K.refl(bk, S.Ref{k})))
EOF
o "Ap Ref" '@' 'Empty.absurd(S.Conv<bk, @, b>, (%e : NoPs(_); Unit{}))'

cat <<'EOF'

# The quantity order
# ------------------

# a term the test takes for the label k is it
def lab.ok(+t: S.Tm, +k: Nat, e: {Kn.lab.is(t, k) == True{} : Bool}) -> {t == S.Lab{k} : S.Tm}:
  match t:
    case S.Lab{j}:
      Equal.cong(Nat, S.Tm, n => S.Lab{n}, j, k, N.eq.yes(j, k, e))
EOF
o "Lab" '@' 'E.no({@ == S.Lab{k} : S.Tm}, e)'
cat <<'EOF'

# A quantity that converts with one at least h is at least h,
def qge.cl(+bk: S.Book, -q: S.Tm, -q2: S.Tm, -h: S.Tm, +c: S.Conv<bk, q, q2>, x: S.Qge<bk, q2, h>) -> S.Qge<bk, q, h>:
  match x:
    case S.Qge.top{c0}:
      S.Qge.top{K.trans(bk, q, q2, S.Lab{2n}, c, c0)}
    case S.Qge.zero{c0}:
      S.Qge.zero{c0}
    case S.Qge.one{c0}:
      S.Qge.one{c0}
    case S.Qge.same{c0}:
      S.Qge.same{K.trans(bk, q, q2, h, c, c0)}
    case S.Qge.both{+a, +b, c0, l, r}:
      S.Qge.both{a, b, K.trans(bk, q, q2, S.Min{a, b}, c, c0), l, r}
    case S.Qge.left{+a, +b, c0, l}:
      S.Qge.left{a, b, c0, qge.cl(bk, q, q2, a, c, l)}
    case S.Qge.right{+a, +b, c0, r}:
      S.Qge.right{a, b, c0, qge.cl(bk, q, q2, b, c, r)}

# and one at least a quantity h2 is at least what converts with h2.
def qge.cr(+bk: S.Book, -q: S.Tm, -h: S.Tm, -h2: S.Tm, +c: S.Conv<bk, h, h2>, x: S.Qge<bk, q, h2>) -> S.Qge<bk, q, h>:
  match x:
    case S.Qge.top{c0}:
      S.Qge.top{c0}
    case S.Qge.zero{c0}:
      S.Qge.zero{K.trans(bk, h, h2, S.Lab{0n}, c, c0)}
    case S.Qge.one{c0}:
      S.Qge.one{K.trans(bk, h, h2, S.Lab{1n}, c, c0)}
    case S.Qge.same{c0}:
      S.Qge.same{K.trans(bk, q, h2, h, c0, K.sym(bk, h, h2, c))}
    case S.Qge.both{+a, +b, c0, l, r}:
      S.Qge.both{a, b, c0, qge.cr(bk, a, h, h2, c, l), qge.cr(bk, b, h, h2, c, r)}
    case S.Qge.left{+a, +b, c0, l}:
      S.Qge.left{a, b, K.trans(bk, h, h2, S.Min{a, b}, c, c0), l}
    case S.Qge.right{+a, +b, c0, r}:
      S.Qge.right{a, b, K.trans(bk, h, h2, S.Min{a, b}, c, c0), r}

# What the machine says
# ---------------------

# X, where the answer is True
def Sy(X: Type, r: Bool) -> Type:
  match r:
    case True{}:
      X
    case False{}:
      Unit

def lift(-X: Type, -Y: Type, r: Bool, f: X -> Y, x: Sy(X, r)) -> Sy(Y, r):
  match r:
    case True{}:
      f(x)
    case False{}:
      Unit{}

# after the test of one text: nothing more to say where it held
def C1(-bk: S.Book, c: Bool, -a: S.Tm, -b: S.Tm) -> Type:
  match c:
    case True{}:
      Unit
    case False{}:
      S.Conv<bk, a, b>

def CLc(-bk: S.Book, m: Maybe<&2, List<&2, Kn.TP>>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{ps}:
      AllC(bk, ps)

def CLkc(-bk: S.Book, c: Bool, r: List<&2, Kn.TP>) -> Type:
  match c:
    case True{}:
      AllC(bk, r)
    case False{}:
      Empty

# What an operation claims where it answers True.
def Claim(-bk: S.Book, op: Kn.CO) -> Type:
  match op:
    case Kn.CV{a, b}:
      S.Conv<bk, a, b>
    case Kn.CV1{c, a, b}:
      C1(bk, c, a, b)
    case Kn.CV2{c, a, b}:
      C1(bk, c, a, b)
    case Kn.CL{m}:
      CLc(bk, m)
    case Kn.CLk{c, r}:
      CLkc(bk, c, r)
    case Kn.QG{q, h}:
      S.Qge<bk, q, h>
    case Kn.QA{q, h}:
      S.Qge<bk, q, h>
    case Kn.QB{q, h}:
      S.Qge<bk, q, h>
    case Kn.FT{U, A}:
      S.Fits<bk, U, A>
    case Kn.FA{U, A}:
      S.Fits<bk, U, A>
    case Kn.FTy{q, A}:
      S.Fits<bk, S.Typ{q}, A>
    case Kn.FEn{ks, A}:
      S.Fits<bk, S.Enu{ks}, A>
    case Kn.FAl{q, D, B, A}:
      S.Fits<bk, S.All{q, D, B}, A>

def cv1.ok(+bk: S.Book, +a: S.Tm, +b: S.Tm, c: Bool, +ec: {Kn.teq(a, b) == c : Bool}, r: Bool, x: Sy(C1(bk, c, a, b), r)) -> Sy(S.Conv<bk, a, b>, r):
  match c r:
    case True{} True{}:
      ceq(bk, a, b, E.teq.ok(a, b, ec))
    case True{} False{}:
      Unit{}
    case False{} True{}:
      x
    case False{} False{}:
      Unit{}

def cv2.ok(+bk: S.Book, +a: S.Tm, +b: S.Tm, m: Maybe<&2, List<&2, Kn.TP>>, +em: {Kn.calls(bk, a, b) == m : Maybe<&2, List<&2, Kn.TP>>}, c2: Bool, r: Bool, x2: Sy(CLc(bk, m), c2), xr: Sy(C1(bk, c2, a, b), r)) -> Sy(S.Conv<bk, a, b>, r):
  match m c2 r:
    case None{} True{} True{}:
      Empty.absurd(S.Conv<bk, a, b>, x2)
    case None{} True{} False{}:
      Unit{}
    case None{} False{} True{}:
      xr
    case None{} False{} False{}:
      Unit{}
    case Some{ps} True{} True{}:
      calls.ok(bk, a, b, ps, em, x2)
    case Some{ps} True{} False{}:
      Unit{}
    case Some{ps} False{} True{}:
      xr
    case Some{ps} False{} False{}:
      Unit{}

def cl.ok(+bk: S.Book, +a: S.Tm, +b: S.Tm, +wa: S.Tm, +wb: S.Tm, ca: S.Conv<bk, a, wa>, cb: S.Conv<bk, b, wb>, m: Maybe<&2, List<&2, Kn.TP>>, +em: {Kn.parts(wa, wb) == m : Maybe<&2, List<&2, Kn.TP>>}, r: Bool, x: Sy(CLc(bk, m), r)) -> Sy(S.Conv<bk, a, b>, r):
  match m r:
    case None{} True{}:
      Empty.absurd(S.Conv<bk, a, b>, x)
    case None{} False{}:
      Unit{}
    case Some{ps} True{}:
      K.trans(bk, a, wa, b, ca, K.trans(bk, wa, wb, b, parts.ok(bk, wa, wb, ps, em, x), K.sym(bk, b, wb, cb)))
    case Some{ps} False{}:
      Unit{}

def clk.ok(-bk: S.Book, -x: S.Tm, -y: S.Tm, -r: List<&2, Kn.TP>, c: Bool, res: Bool, x1: Sy(S.Conv<bk, x, y>, c), x2: Sy(CLkc(bk, c, r), res)) -> Sy(S.Conv<bk, x, y> & AllC(bk, r), res):
  match c res:
    case True{} True{}:
      (x1, x2)
    case True{} False{}:
      Unit{}
    case False{} True{}:
      Empty.absurd(S.Conv<bk, x, y> & AllC(bk, r), x2)
    case False{} False{}:
      Unit{}

def qa.min(-bk: S.Book, +a: S.Tm, +b: S.Tm, -h: S.Tm, c1: Bool, c2: Bool, x1: Sy(S.Qge<bk, a, h>, c1), x2: Sy(S.Qge<bk, b, h>, c2)) -> Sy(S.Qge<bk, S.Min{a, b}, h>, Bool.and(c1, c2)):
  match c1 c2:
    case True{} True{}:
      S.Qge.both{a, b, K.refl(bk, S.Min{a, b}), x1, x2}
    case True{} False{}:
      Unit{}
    case False{} d:
      Unit{}

def qb.min(-bk: S.Book, -q: S.Tm, +a: S.Tm, +b: S.Tm, c1: Bool, c2: Bool, x1: Sy(S.Qge<bk, q, a>, c1), x2: Sy(S.Qge<bk, q, b>, c2)) -> Sy(S.Qge<bk, q, S.Min{a, b}>, Bool.or(c1, c2)):
  match c1 c2:
    case True{} d:
      S.Qge.left{a, b, K.refl(bk, S.Min{a, b}), x1}
    case False{} True{}:
      S.Qge.right{a, b, K.refl(bk, S.Min{a, b}), x2}
    case False{} False{}:
      Unit{}

def qb.ok(-bk: S.Book, +q: S.Tm, +h: S.Tm, l2: Bool, +e2: {Kn.lab.is(q, 2n) == l2 : Bool}, l0: Bool, +e0: {Kn.lab.is(h, 0n) == l0 : Bool}, l1: Bool, +e1: {Kn.lab.is(h, 1n) == l1 : Bool}, c: Bool, x: Sy(S.Conv<bk, q, h>, c)) -> Sy(S.Qge<bk, q, h>, Bool.or(l2, Bool.or(l0, Bool.or(l1, c)))):
  match l2 l0 l1 c:
    case True{} a b d:
      S.Qge.top{ceq(bk, q, S.Lab{2n}, lab.ok(q, 2n, e2))}
    case False{} True{} b d:
      S.Qge.zero{ceq(bk, h, S.Lab{0n}, lab.ok(h, 0n, e0))}
    case False{} False{} True{} d:
      S.Qge.one{ceq(bk, h, S.Lab{1n}, lab.ok(h, 1n, e1))}
    case False{} False{} False{} True{}:
      S.Qge.same{x}
    case False{} False{} False{} False{}:
      Unit{}

def fen.ok(-bk: S.Book, +ks: List<&2, Nat>, +js: List<&2, Nat>, c: Bool, +ec: {S.within(ks, js) == c : Bool}) -> Sy(S.Fits<bk, S.Enu{ks}, S.Enu{js}>, c):
  match c:
    case True{}:
      S.Fits.enu{ks, js, ec, {==}, {==}}
    case False{}:
      Unit{}

def fal.ok(-bk: S.Book, +q: S.Q, +D: S.Tm, +B: S.Tm, +p: S.Q, +C0: S.Tm, +E0: S.Tm, c0: Bool, +e0: {S.q.eq(q, p) == c0 : Bool}, c1: Bool, c2: Bool, x1: Sy(S.Fits<bk, C0, D>, c1), x2: Sy(S.Fits<bk, B, E0>, c2)) -> Sy(S.Fits<bk, S.All{q, D, B}, S.All{p, C0, E0}>, Bool.and(c0, Bool.and(c1, c2))):
  match c0 c1 c2:
    case True{} True{} True{}:
      %E.qeq(q, p, e0) : S.Fits<bk, S.All{q, D, B}, S.All{_, C0, E0}>
      S.Fits.all{q, D, B, C0, E0, x1, x2, {==}, {==}}
    case True{} True{} False{}:
      Unit{}
    case True{} False{} d:
      Unit{}
    case False{} d f:
      Unit{}

# Where an operation answers True, what it claims holds: by induction on
# the steps it may take.
def cv.ok(+f: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +op: Kn.CO) -> Sy(Claim(bk, op), Kn.cv(f, bk, op)):
  match f op:
    case 0n o:
      Unit{}
    case 1n+g Kn.CV{a, b}:
      cv1.ok(bk, a, b, Kn.teq(a, b), {==}, Kn.cv(g, bk, Kn.CV1{Kn.teq(a, b), a, b}), cv.ok(g, bk, hc, Kn.CV1{Kn.teq(a, b), a, b}))
    case 1n+g Kn.CV1{True{}, a, b}:
      Unit{}
    case 1n+g Kn.CV1{False{}, a, b}:
      cv2.ok(bk, a, b, Kn.calls(bk, a, b), {==}, Kn.cv(g, bk, Kn.CL{Kn.calls(bk, a, b)}), Kn.cv(g, bk, Kn.CV2{Kn.cv(g, bk, Kn.CL{Kn.calls(bk, a, b)}), a, b}),
        cv.ok(g, bk, hc, Kn.CL{Kn.calls(bk, a, b)}), cv.ok(g, bk, hc, Kn.CV2{Kn.cv(g, bk, Kn.CL{Kn.calls(bk, a, b)}), a, b}))
    case 1n+g Kn.CV2{True{}, a, b}:
      Unit{}
    case 1n+g Kn.CV2{False{}, a, b}:
      cl.ok(bk, a, b, Kn.wnf(g, bk, a), Kn.wnf(g, bk, b), Wn.wnf.ok(g, bk, hc, a), Wn.wnf.ok(g, bk, hc, b), Kn.parts(Kn.wnf(g, bk, a), Kn.wnf(g, bk, b)), {==},
        Kn.cv(g, bk, Kn.CL{Kn.parts(Kn.wnf(g, bk, a), Kn.wnf(g, bk, b))}), cv.ok(g, bk, hc, Kn.CL{Kn.parts(Kn.wnf(g, bk, a), Kn.wnf(g, bk, b))}))
    case 1n+g Kn.CL{None{}}:
      Unit{}
    case 1n+g Kn.CL{Some{Nil{}}}:
      Unit{}
    case 1n+g Kn.CL{Some{Con{Kn.TP{x, y}, r}}}:
      clk.ok(bk, x, y, r, Kn.cv(g, bk, Kn.CV{x, y}), Kn.cv(g, bk, Kn.CLk{Kn.cv(g, bk, Kn.CV{x, y}), r}), cv.ok(g, bk, hc, Kn.CV{x, y}), cv.ok(g, bk, hc, Kn.CLk{Kn.cv(g, bk, Kn.CV{x, y}), r}))
    case 1n+g Kn.CLk{True{}, r}:
      cv.ok(g, bk, hc, Kn.CL{Some{r}})
    case 1n+g Kn.CLk{False{}, r}:
      Unit{}
    case 1n+g Kn.QG{q, h}:
      lift(S.Qge<bk, Kn.wnf(g, bk, q), h>, S.Qge<bk, q, h>, Kn.cv(g, bk, Kn.QA{Kn.wnf(g, bk, q), h}), x => qge.cl(bk, q, Kn.wnf(g, bk, q), h, Wn.wnf.ok(g, bk, hc, q), x), cv.ok(g, bk, hc, Kn.QA{Kn.wnf(g, bk, q), h}))
    case 1n+g Kn.QA{S.Min{a, b}, h}:
      qa.min(bk, a, b, h, Kn.cv(g, bk, Kn.QG{a, h}), Kn.cv(g, bk, Kn.QG{b, h}), cv.ok(g, bk, hc, Kn.QG{a, h}), cv.ok(g, bk, hc, Kn.QG{b, h}))
EOF
o "Min" '1n+g Kn.QA{@, h}' 'lift(S.Qge<bk, @, Kn.wnf(g, bk, h)>, S.Qge<bk, @, h>, Kn.cv(g, bk, Kn.QB{@, Kn.wnf(g, bk, h)}), x => qge.cr(bk, @, h, Kn.wnf(g, bk, h), Wn.wnf.ok(g, bk, hc, h), x), cv.ok(g, bk, hc, Kn.QB{@, Kn.wnf(g, bk, h)}))'
cat <<'EOF'
    case 1n+g Kn.QB{q, S.Min{a, b}}:
      qb.min(bk, q, a, b, Kn.cv(g, bk, Kn.QG{q, a}), Kn.cv(g, bk, Kn.QG{q, b}), cv.ok(g, bk, hc, Kn.QG{q, a}), cv.ok(g, bk, hc, Kn.QG{q, b}))
EOF
o "Min" '1n+g Kn.QB{q, @}' 'qb.ok(bk, q, @, Kn.lab.is(q, 2n), {==}, Kn.lab.is(@, 0n), {==}, Kn.lab.is(@, 1n), {==}, Kn.cv(g, bk, Kn.CV{q, @}), cv.ok(g, bk, hc, Kn.CV{q, @}))'
cat <<'EOF'
    case 1n+g Kn.FT{U, A}:
      lift(S.Fits<bk, Kn.wnf(g, bk, U), A>, S.Fits<bk, U, A>, Kn.cv(g, bk, Kn.FA{Kn.wnf(g, bk, U), A}), x => S.Fits.trans{Kn.wnf(g, bk, U), S.Fits.conv{Wn.wnf.ok(g, bk, hc, U)}, x}, cv.ok(g, bk, hc, Kn.FA{Kn.wnf(g, bk, U), A}))
    case 1n+g Kn.FA{S.Typ{q}, A}:
      lift(S.Fits<bk, S.Typ{q}, Kn.wnf(g, bk, A)>, S.Fits<bk, S.Typ{q}, A>, Kn.cv(g, bk, Kn.FTy{q, Kn.wnf(g, bk, A)}), x => S.Fits.trans{Kn.wnf(g, bk, A), x, S.Fits.conv{K.sym(bk, A, Kn.wnf(g, bk, A), Wn.wnf.ok(g, bk, hc, A))}}, cv.ok(g, bk, hc, Kn.FTy{q, Kn.wnf(g, bk, A)}))
    case 1n+g Kn.FA{S.Enu{ks}, A}:
      lift(S.Fits<bk, S.Enu{ks}, Kn.wnf(g, bk, A)>, S.Fits<bk, S.Enu{ks}, A>, Kn.cv(g, bk, Kn.FEn{ks, Kn.wnf(g, bk, A)}), x => S.Fits.trans{Kn.wnf(g, bk, A), x, S.Fits.conv{K.sym(bk, A, Kn.wnf(g, bk, A), Wn.wnf.ok(g, bk, hc, A))}}, cv.ok(g, bk, hc, Kn.FEn{ks, Kn.wnf(g, bk, A)}))
    case 1n+g Kn.FA{S.All{q, D, B}, A}:
      lift(S.Fits<bk, S.All{q, D, B}, Kn.wnf(g, bk, A)>, S.Fits<bk, S.All{q, D, B}, A>, Kn.cv(g, bk, Kn.FAl{q, D, B, Kn.wnf(g, bk, A)}), x => S.Fits.trans{Kn.wnf(g, bk, A), x, S.Fits.conv{K.sym(bk, A, Kn.wnf(g, bk, A), Wn.wnf.ok(g, bk, hc, A))}}, cv.ok(g, bk, hc, Kn.FAl{q, D, B, Kn.wnf(g, bk, A)}))
EOF
o "Typ Enu All" '1n+g Kn.FA{@, A}' 'lift(S.Conv<bk, @, A>, S.Fits<bk, @, A>, Kn.cv(g, bk, Kn.CV{@, A}), x => S.Fits.conv{x}, cv.ok(g, bk, hc, Kn.CV{@, A}))'
cat <<'EOF'
    case 1n+g Kn.FTy{q, S.Typ{h}}:
      lift(S.Qge<bk, q, h>, S.Fits<bk, S.Typ{q}, S.Typ{h}>, Kn.cv(g, bk, Kn.QG{q, h}), x => S.Fits.typ{q, h, x, {==}, {==}}, cv.ok(g, bk, hc, Kn.QG{q, h}))
EOF
o "Typ" '1n+g Kn.FTy{q, @}' 'lift(S.Conv<bk, S.Typ{q}, @>, S.Fits<bk, S.Typ{q}, @>, Kn.cv(g, bk, Kn.CV{S.Typ{q}, @}), x => S.Fits.conv{x}, cv.ok(g, bk, hc, Kn.CV{S.Typ{q}, @}))'
cat <<'EOF'
    case 1n+g Kn.FEn{ks, S.Enu{js}}:
      fen.ok(bk, ks, js, S.within(ks, js), {==})
EOF
o "Enu" '1n+g Kn.FEn{ks, @}' 'lift(S.Conv<bk, S.Enu{ks}, @>, S.Fits<bk, S.Enu{ks}, @>, Kn.cv(g, bk, Kn.CV{S.Enu{ks}, @}), x => S.Fits.conv{x}, cv.ok(g, bk, hc, Kn.CV{S.Enu{ks}, @}))'
cat <<'EOF'
    case 1n+g Kn.FAl{q, D, B, S.All{p, C0, E0}}:
      fal.ok(bk, q, D, B, p, C0, E0, S.q.eq(q, p), {==}, Kn.cv(g, bk, Kn.FT{C0, D}), Kn.cv(g, bk, Kn.FT{B, E0}), cv.ok(g, bk, hc, Kn.FT{C0, D}), cv.ok(g, bk, hc, Kn.FT{B, E0}))
EOF
o "All" '1n+g Kn.FAl{q, D, B, @}' 'lift(S.Conv<bk, S.All{q, D, B}, @>, S.Fits<bk, S.All{q, D, B}, @>, Kn.cv(g, bk, Kn.CV{S.All{q, D, B}, @}), x => S.Fits.conv{x}, cv.ok(g, bk, hc, Kn.CV{S.All{q, D, B}, @}))'
cat <<'EOF'

# The three, as the rules ask them.
def conv.ok(+n: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +a: S.Tm, +b: S.Tm, e: {Kn.cv(n, bk, Kn.CV{a, b}) == True{} : Bool}) -> S.Conv<bk, a, b>:
  %e : Sy(S.Conv<bk, a, b>, _)
  cv.ok(n, bk, hc, Kn.CV{a, b})

def fits.ok(+n: Nat, +bk: S.Book, +hc: {Kn.closed(bk) == True{} : Bool}, +U: S.Tm, +A: S.Tm, e: {Kn.cv(n, bk, Kn.FT{U, A}) == True{} : Bool}) -> S.Fits<bk, U, A>:
  %e : Sy(S.Fits<bk, U, A>, _)
  cv.ok(n, bk, hc, Kn.FT{U, A})
EOF

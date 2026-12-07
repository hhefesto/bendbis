#!/usr/bin/env bash
# erased.sh: an authoring aid, not a proof. It prints impl/proof/Erased.bend:
# a def answers the same with its dead parts forgotten (S.erase: all but
# a dead argument that is a variable). The walk of a
# case tree, a value and the evaluator's step match on terms, and most
# forms of a term fall to one last case; a proof must name each: those are
# written once here. What it prints is checked like any proof:
# bend impl/proof/Erased.bend --verdict.
set -euo pipefail
forms='Var|S.Var{+i}|S.Var{i}
Ref|S.Ref{+r}|S.Ref{r}
Ann|S.Ann{+y, +z}|S.Ann{y, z}
Let|S.Let{+l, +y, +z}|S.Let{l, y, z}
Typ|S.Typ{+y}|S.Typ{y}
Min|S.Min{+y, +z}|S.Min{y, z}
All|S.All{+l, +y, +z}|S.All{l, y, z}
Lam|S.Lam{+l, +y}|S.Lam{l, y}
Ap|S.Ap{+l, +y, +z}|S.Ap{l, y, z}
Sig|S.Sig{+l, +y, +z}|S.Sig{l, y, z}
Tup|S.Tup{+l, +y, +z}|S.Tup{l, y, z}
Prj|S.Prj{+y}|S.Prj{y}
Enu|S.Enu{+ks}|S.Enu{ks}
Lab|S.Lab{+l}|S.Lab{l}
Mat|S.Mat{+l, +y, +z}|S.Mat{l, y, z}
Efq|S.Efq{}|S.Efq{}
Eql|S.Eql{+y, +z, +o}|S.Eql{y, z, o}
Rfl|S.Rfl{}|S.Rfl{}
Rwt|S.Rwt{+y, +z, +o}|S.Rwt{y, z, o}'
o() {
  local skip=" $1 " pat="$2" body="$3" n p f
  while IFS='|' read -r n p f; do
    case "$skip" in *" $n "*) continue ;; esac
    printf '    case %s:\n      %s\n' "${pat//@P/$p}" "${body//@F/$f}"
  done <<< "$forms"
}
MT='Maybe<&2, S.Tm>'
EB='S.erase.book(bk)'
PK() { printf 'Bool.pick(Bool, %s, pt(%s), E.nv(%s))' "$1" "$2" "$2"; }
HD() { printf 'Bool.and(Bool.or(%s, Bool.not(S.q.live(%s))), %s)' "$1" "$2" "$(PK "$1" "$3")"; }
EA() { printf 'S.erase.arg(S.q.live(%s), S.erase(%s), S.erase.dead(%s))' "$1" "$2" "$2"; }
cat <<EOF
import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Sub.bend as U
import ./Closed.bend as Cl
import ./Uses.bend as Us
import ./Keep.bend as K
import ./Ers.bend as E

# The law erased: a def answers the same, in the same steps, with the
# dead parts of its book forgotten (S.erase: all but a dead argument that
# is a variable). Of any book whose bodies are closed
# and affine (K.gbk), which a book the checker accepts is.
#
# A term and its erasure go on together: where one is a value the other is
# (vl), and their steps agree once their dead parts are forgotten (st). In
# the walk of a case tree (wsim) the erasure's values and arguments are
# the term's, each with a flag: with it, the value's erasure; without it,
# nothing, where the variable does not run or the argument is dead. A
# step is from a term's erasure, and its next term is the erasure of no
# term: so the run in the erased book is taken up from the erasure of
# that term (run), which is the law again, of the erased book.

# Arguments with flags
# --------------------

# every dead field a match on this pair could hand on is no variable
def pt(x: S.Tm) -> Bool:
  match x:
    case S.Tup{r, +a, b}:
      Bool.and(Bool.pick(Bool, S.q.live(r), pt(a), E.nv(a)), pt(b))
    case u:
      True{}

def pick.i(c: Bool, -a: Bool, -b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.pick(Bool, c, a, b) == True{} : Bool}:
  match c:
    case True{}:
      ea
    case False{}:
      eb

def cl.pt(+x: S.Tm, +e: {Cl.cl(x, 0n) == True{} : Bool}) -> {pt(x) == True{} : Bool}:
  match x:
    case S.Tup{+r, +a, +b}:
      Us.and.i(Bool.pick(Bool, S.q.live(r), pt(a), E.nv(a)), pt(b),
        pick.i(S.q.live(r), pt(a), E.nv(a), cl.pt(a, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), e)), E.cl.nv(a, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), e))),
        cl.pt(b, G.and.r(Cl.cl(a, 0n), Cl.cl(b, 0n), e)))
EOF
o "Tup" '@P' '{==}'
cat <<EOF

def pk.cl(l: Bool, +x: S.Tm, +cx: {Cl.cl(x, 0n) == True{} : Bool}) -> {$(PK l x) == True{} : Bool}:
  match l:
    case True{}:
      cl.pt(x, cx)
    case False{}:
      E.cl.nv(x, cx)

def lnl(l: Bool) -> {Bool.or(l, Bool.not(l)) == True{} : Bool}:
  match l:
    case True{}:
      {==}
    case False{}:
      {==}

# An argument and its flag.
type FA is Data:
  FA{+fl: Bool, +q: S.Q, +x: S.Tm}

# the arguments; what stands for them in the erasure
def a1(fx: List<&2, FA>) -> List<&2, S.Arg>:
  match fx:
    case Nil{}:
      []
    case Con{FA{fl, q, x}, r}:
      S.Arg{q, x} <> a1(r)

def a2(fx: List<&2, FA>) -> List<&2, S.Arg>:
  match fx:
    case Nil{}:
      []
    case Con{FA{fl, q, x}, r}:
      S.Arg{q, S.erase.if(fl, S.erase(x))} <> a2(r)

# an argument with no flag is dead and no variable; one with a flag may
# be split
def okf(fx: List<&2, FA>) -> Bool:
  match fx:
    case Nil{}:
      True{}
    case Con{FA{+fl, q, +x}, r}:
      Bool.and($(HD fl q x), okf(r))

# the same of values
def oke(fe: List<&2, E.FE>) -> Bool:
  match fe:
    case Nil{}:
      True{}
    case Con{E.FE{+fl, +x}, r}:
      Bool.and($(PK fl x), oke(r))

def pk.nv(fl: Bool, -x: S.Tm, e: {$(PK fl x) == True{} : Bool}) -> {Bool.or(fl, E.nv(x)) == True{} : Bool}:
  match fl:
    case True{}:
      {==}
    case False{}:
      e

def oke.nvs(fe: List<&2, E.FE>, +e: {oke(fe) == True{} : Bool}) -> {E.nvs(fe) == True{} : Bool}:
  match fe:
    case Nil{}:
      {==}
    case Con{E.FE{+fl, +x}, +r}:
      Us.and.i(Bool.or(fl, E.nv(x)), E.nvs(r), pk.nv(fl, x, G.and.l($(PK fl x), oke(r), e)), oke.nvs(r, G.and.r($(PK fl x), oke(r), e)))

# A walk's result, its leaf's dead parts forgotten.
def ew(w: S.W) -> S.W:
  match w:
    case S.Need{}:
      S.Need{}
    case S.Leaf{t}:
      S.Leaf{S.erase(t)}
    case S.Stuck{}:
      S.Stuck{}

def ew.if(c: Bool, -w2: S.W, -w1: S.W, k: {c == True{} : Bool} -> {ew(w2) == ew(w1) : S.W}) -> {ew(S.w.if(c, w2)) == ew(S.w.if(c, w1)) : S.W}:
  match c:
    case True{}:
      k({==})
    case False{}:
      {==}

def ew.pick(c: Bool, -a2: S.W, -b2: S.W, -a1: S.W, -b1: S.W, ea: {ew(a2) == ew(a1) : S.W}, eb: {ew(b2) == ew(b1) : S.W}) -> {ew(S.w.pick(c, a2, b2)) == ew(S.w.pick(c, a1, b1)) : S.W}:
  match c:
    case True{}:
      ea
    case False{}:
      eb

def lf(-a: S.Tm, -b: S.Tm, e: {a == b : S.Tm}) -> {S.Leaf{a} == S.Leaf{b} : S.W}:
  %e : {S.Leaf{a} == S.Leaf{_} : S.W}
  {==}

def c.arg(-l: Bool, -a: S.Tm, -b: S.Tm, -c: S.Tm, -d: S.Tm, e: {a == b : S.Tm}, f: {c == d : S.Tm}) -> {S.erase.arg(l, a, c) == S.erase.arg(l, b, d) : S.Tm}:
  %e : {S.erase.arg(l, a, c) == S.erase.arg(l, _, d) : S.Tm}
  %f : {S.erase.arg(l, a, c) == S.erase.arg(l, a, _) : S.Tm}
  {==}

# An argument and what stands for it are one argument, erased.
def arg.e(fl: Bool, q: S.Q, +x: S.Tm, ho: {Bool.or(fl, Bool.not(S.q.live(q))) == True{} : Bool}, hp: {$(PK fl x) == True{} : Bool}) -> {S.erase.arg(S.q.live(q), S.erase(S.erase.if(fl, S.erase(x))), S.erase.dead(S.erase.if(fl, S.erase(x)))) == $(EA q x) : S.Tm}:
  match fl q:
EOF
for Q in 'S.Q0{}' 'S.Q1{}' 'S.Q2{}'; do
cat <<EOF
    case True{} $Q:
      c.arg(S.q.live($Q), S.erase(S.erase(x)), S.erase(x), S.erase.dead(S.erase(x)), S.erase.dead(x), E.idem(x), E.d.e(x))
EOF
done
cat <<EOF
    case False{} S.Q0{}:
      Equal.sym(S.Tm, S.erase.dead(x), S.Rfl{}, E.d.rfl(x, hp))
    case False{} S.Q1{}:
      Us.no({S.erase(S.Rfl{}) == S.erase(x) : S.Tm}, ho)
    case False{} S.Q2{}:
      Us.no({S.erase(S.Rfl{}) == S.erase(x) : S.Tm}, ho)

# A term on its arguments, and what stands for both.
def sp.e(fx: List<&2, FA>, +t2: S.Tm, +t1: S.Tm, +et: {S.erase(t2) == S.erase(t1) : S.Tm}, +hf: {okf(fx) == True{} : Bool}) -> {S.erase(S.spine(a2(fx), t2)) == S.erase(S.spine(a1(fx), t1)) : S.Tm}:
  match fx:
    case Nil{}:
      et
    case Con{FA{+fl, +q, +x}, +r}:
      sp.e(r, S.Ap{q, t2, S.erase.if(fl, S.erase(x))}, S.Ap{q, t1, x},
        T.e2(u => w => S.Ap{q, u, w}, S.erase(t2), S.erase(t1), S.erase.arg(S.q.live(q), S.erase(S.erase.if(fl, S.erase(x))), S.erase.dead(S.erase.if(fl, S.erase(x)))), $(EA q x), et,
          arg.e(fl, q, x, G.and.l(Bool.or(fl, Bool.not(S.q.live(q))), $(PK fl x), G.and.l($(HD fl q x), okf(r), hf)), G.and.r(Bool.or(fl, Bool.not(S.q.live(q))), $(PK fl x), G.and.l($(HD fl q x), okf(r), hf)))),
        G.and.r($(HD fl q x), okf(r), hf))

# A leaf: the tree's term under the values, on the arguments left.
def leaf.e(+u: S.Tm, +fe: List<&2, E.FE>, +fx: List<&2, FA>, +hq: {Us.quiet(E.fls(fe), True{}, u, 0n) == True{} : Bool}, +he: {oke(fe) == True{} : Bool}, +hf: {okf(fx) == True{} : Bool}) -> {S.erase(S.spine(a2(fx), S.sub(S.erase(u), S.Sb{E.e2(fe), 0n}))) == S.erase(S.spine(a1(fx), S.sub(u, S.Sb{E.e1(fe), 0n}))) : S.Tm}:
  sp.e(fx, S.sub(S.erase(u), S.Sb{E.e2(fe), 0n}), S.sub(u, S.Sb{E.e1(fe), 0n}), E.subl(u, fe, 0n, hq, oke.nvs(fe, he)), hf)
EOF
C1='Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x)))'
C2='Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(S.erase.if(fl, S.erase(x)))))'
E1='E.e1(fe)'; E2='E.e2(fe)'; WS='E.fls(fe)'
cat <<EOF

# The walk of a case tree
# -----------------------

# a value handed on as an argument: what stands for it, by its flag
def at2(fe: List<&2, E.FE>, v: Nat) -> {S.erase.if(Us.wat(E.fls(fe), v), S.erase(S.sb.at(E.e1(fe), v, 0n))) == S.sb.at(E.e2(fe), v, 0n) : S.Tm}:
  match fe v:
    case Nil{} a:
      {==}
    case Con{E.FE{fl, x}, r} 0n:
      {==}
    case Con{E.FE{fl, x}, +r} 1n+a:
      at2(r, a)

def pk.at(fe: List<&2, E.FE>, v: Nat, +he: {oke(fe) == True{} : Bool}) -> {$(PK 'Us.wat(E.fls(fe), v)' 'S.sb.at(E.e1(fe), v, 0n)') == True{} : Bool}:
  match fe v:
    case Nil{} a:
      {==}
    case Con{E.FE{+fl, +x}, +r} 0n:
      G.and.l($(PK fl x), oke(r), he)
    case Con{E.FE{+fl, +x}, +r} 1n+a:
      pk.at(r, a, G.and.r($(PK fl x), oke(r), he))

# with a flag if the argument is live
def arg.fl(q: S.Q, +v: Nat, +ws: List<&2, Bool>, +e: {Us.quiet(ws, S.q.live(q), S.Var{v}, 0n) == True{} : Bool}) -> {Bool.or(Us.wat(ws, v), Bool.not(S.q.live(q))) == True{} : Bool}:
  match q:
    case S.Q0{}:
      Us.or.r(Us.wat(ws, v), True{}, {==})
    case S.Q1{}:
      Us.or.l(Us.wat(ws, v), False{}, Us.q.var(v, ws, e))
    case S.Q2{}:
      Us.or.l(Us.wat(ws, v), False{}, Us.q.var(v, ws, e))

def c.cnd(-s: Bool, -n: Bool, -a: Bool, -b: Bool, e: {a == b : Bool}) -> {Bool.and(s, Bool.or(n, a)) == Bool.and(s, Bool.or(n, b)) : Bool}:
  %e : {Bool.and(s, Bool.or(n, a)) == Bool.and(s, Bool.or(n, _)) : Bool}
  {==}

# A lambda takes an argument and what stands for it alike.
def lam.c(fl: Bool, p: S.Q, q: S.Q, +x: S.Tm, ho: {Bool.or(fl, Bool.not(S.q.live(q))) == True{} : Bool}) -> {$C1 == $C2 : Bool}:
  match fl p q:
EOF
for P in 'S.Q0{}' 'S.Q1{}' 'S.Q2{}'; do for Q in 'S.Q0{}' 'S.Q1{}' 'S.Q2{}'; do
cat <<EOF
    case True{} $P $Q:
      c.cnd(S.same(S.q.live($P), S.q.live($Q)), Bool.not(S.q.eq($P, S.Q2{})), S.data(x), S.data(S.erase(x)), E.de(x))
EOF
done; done
for P in 'S.Q0{}' 'S.Q1{}'; do for Q in 'S.Q0{}' 'S.Q1{}' 'S.Q2{}'; do printf '    case False{} %s %s:\n      {==}\n' "$P" "$Q"; done; done
cat <<EOF
    case False{} S.Q2{} S.Q0{}:
      {==}
    case False{} S.Q2{} S.Q1{}:
      Us.no({S.data(x) == True{} : Bool}, ho)
    case False{} S.Q2{} S.Q2{}:
      Us.no({S.data(x) == True{} : Bool}, ho)
EOF
cat <<EOF

# and its variable has its flag, or does not run
def lam.q(fl: Bool, p: S.Q, q: S.Q, -n: Nat, es: {S.same(S.q.live(p), S.q.live(q)) == True{} : Bool}, al: {S.q.allows(p, n) == True{} : Bool}, ho: {Bool.or(fl, Bool.not(S.q.live(q))) == True{} : Bool}) -> {Bool.or(fl, Nat.is_eq(n, 0n)) == True{} : Bool}:
  match fl p q:
EOF
for P in 'S.Q0{}' 'S.Q1{}' 'S.Q2{}'; do for Q in 'S.Q0{}' 'S.Q1{}' 'S.Q2{}'; do printf '    case True{} %s %s:\n      {==}\n' "$P" "$Q"; done; done
cat <<EOF
    case False{} S.Q0{} S.Q0{}:
      al
    case False{} S.Q0{} S.Q1{}:
      Us.no({Nat.is_eq(n, 0n) == True{} : Bool}, ho)
    case False{} S.Q0{} S.Q2{}:
      Us.no({Nat.is_eq(n, 0n) == True{} : Bool}, ho)
EOF
for P in 'S.Q1{}' 'S.Q2{}'; do
cat <<EOF
    case False{} $P S.Q0{}:
      Us.no({Nat.is_eq(n, 0n) == True{} : Bool}, es)
    case False{} $P S.Q1{}:
      Us.no({Nat.is_eq(n, 0n) == True{} : Bool}, ho)
    case False{} $P S.Q2{}:
      Us.no({Nat.is_eq(n, 0n) == True{} : Bool}, ho)
EOF
done
cat <<EOF

# a match on a dead argument is stuck, whatever the argument
def prj.dead.t(q: S.Q, -h: S.Tm, -e: List<&2, S.Tm>, -r: S.Q, -a: S.Tm, -b: S.Tm, -s: List<&2, S.Arg>, dq: {Bool.not(S.q.live(q)) == True{} : Bool}) -> {S.Stuck{} == S.walk(S.Prj{h}, e, S.Arg{q, S.Tup{r, a, b}} <> s) : S.W}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      Us.no({S.Stuck{} == S.walk(h, e, S.Arg{S.q.fld(r, S.Q1{}), a} <> S.Arg{S.Q1{}, b} <> s) : S.W}, dq)
    case S.Q2{}:
      Us.no({S.Stuck{} == S.walk(h, e, S.Arg{S.q.fld(r, S.Q2{}), a} <> S.Arg{S.Q2{}, b} <> s) : S.W}, dq)

def prj.dead(-h: S.Tm, -e: List<&2, S.Tm>, +q: S.Q, x: S.Tm, -s: List<&2, S.Arg>, dq: {Bool.not(S.q.live(q)) == True{} : Bool}) -> {S.Stuck{} == S.walk(S.Prj{h}, e, S.Arg{q, x} <> s) : S.W}:
  match x:
    case S.Tup{+l, +y, +z}:
      prj.dead.t(q, h, e, l, y, z, s, dq)
EOF
o "Tup" '@P' '{==}'
cat <<EOF

def mat.dead.l(q: S.Q, -k: Nat, -h: S.Tm, -mm: S.Tm, -e: List<&2, S.Tm>, -j: Nat, -s: List<&2, S.Arg>, dq: {Bool.not(S.q.live(q)) == True{} : Bool}) -> {S.Stuck{} == S.walk(S.Mat{k, h, mm}, e, S.Arg{q, S.Lab{j}} <> s) : S.W}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      Us.no({S.Stuck{} == S.w.pick(Nat.is_eq(j, k), S.walk(h, e, s), S.walk(mm, e, S.Arg{S.Q1{}, S.Lab{j}} <> s)) : S.W}, dq)
    case S.Q2{}:
      Us.no({S.Stuck{} == S.w.pick(Nat.is_eq(j, k), S.walk(h, e, s), S.walk(mm, e, S.Arg{S.Q2{}, S.Lab{j}} <> s)) : S.W}, dq)

def mat.dead(-k: Nat, -h: S.Tm, -mm: S.Tm, -e: List<&2, S.Tm>, +q: S.Q, x: S.Tm, -s: List<&2, S.Arg>, dq: {Bool.not(S.q.live(q)) == True{} : Bool}) -> {S.Stuck{} == S.walk(S.Mat{k, h, mm}, e, S.Arg{q, x} <> s) : S.W}:
  match x:
    case S.Lab{+l}:
      mat.dead.l(q, k, h, mm, e, l, s, dq)
EOF
o "Lab" '@P' '{==}'
cat <<EOF

# a call on an argument that is no variable is a leaf
def walk.nv(-q: S.Q, -g: S.Tm, -e: List<&2, S.Tm>, -s: List<&2, S.Arg>, x: S.Tm, nx: {E.nv(x) == True{} : Bool}) -> {S.Leaf{S.spine(s, S.sub(S.Ap{q, g, x}, S.Sb{e, 0n}))} == S.walk(S.Ap{q, g, x}, e, s) : S.W}:
  match x:
    case S.Var{+i}:
      Us.no({S.Leaf{S.spine(s, S.sub(S.Ap{q, g, S.Var{i}}, S.Sb{e, 0n}))} == S.walk(S.Ap{q, g, S.Var{i}}, e, s) : S.W}, nx)
EOF
o "Var" '@P' '{==}'
cat <<EOF

def nv.arg(l: Bool, -a: S.Tm, -d: S.Tm, na: {E.nv(a) == True{} : Bool}, nd: {E.nv(d) == True{} : Bool}) -> {E.nv(S.erase.arg(l, a, d)) == True{} : Bool}:
  match l:
    case True{}:
      na
    case False{}:
      nd

# an argument that is a variable stays, live or dead
def ea.var(q: S.Q, -v: Nat) -> {S.Var{v} == S.erase.arg(S.q.live(q), S.Var{v}, S.Var{v}) : S.Tm}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      {==}
    case S.Q2{}:
      {==}

def ea.varr(q: S.Q, -v: Nat) -> {S.erase.arg(S.q.live(q), S.Var{v}, S.Var{v}) == S.Var{v} : S.Tm}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      {==}
    case S.Q2{}:
      {==}

def fld.o(r: S.Q, -q: S.Q) -> {Bool.or(S.q.live(r), Bool.not(S.q.live(S.q.fld(r, q)))) == True{} : Bool}:
  match r:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      {==}
    case S.Q2{}:
      {==}

# The walk of an affine tree's erasure, on what stands for the values and
# the arguments, goes as the tree's walk does, and leaves it at the same
# term, once the dead parts are forgotten.
def wsim(+t: S.Tm, +fe: List<&2, E.FE>, +fx: List<&2, FA>, +ha: {S.affine(t) == True{} : Bool}, +hq: {Us.quiet(E.fls(fe), True{}, t, 0n) == True{} : Bool}, +he: {oke(fe) == True{} : Bool}, +hf: {okf(fx) == True{} : Bool}) -> {ew(S.walk(S.erase(t), E.e2(fe), a2(fx))) == ew(S.walk(t, E.e1(fe), a1(fx))) : S.W}:
  match t fx:
    case S.Lam{+p, +f} Nil{}:
      {==}
    case S.Lam{+p, +f} Con{FA{+fl, +q, +x}, +r}:
      %lam.c(fl, p, q, x, G.and.l(Bool.or(fl, Bool.not(S.q.live(q))), $(PK fl x), G.and.l($(HD fl q x), okf(r), hf))) : {ew(S.w.if(_, S.walk(S.erase(f), S.erase.if(fl, S.erase(x)) <> $E2, a2(r)))) == ew(S.w.if($C1, S.walk(f, x <> $E1, a1(r)))) : S.W}
      ew.if($C1, S.walk(S.erase(f), S.erase.if(fl, S.erase(x)) <> $E2, a2(r)), S.walk(f, x <> $E1, a1(r)),
        ec => wsim(f, E.FE{fl, x} <> fe, r, G.and.r(S.q.allows(p, S.uses(f, 0n)), S.affine(f), ha),
          Us.and.i(Bool.or(fl, Nat.is_eq(Us.cu(True{}, f, 0n), 0n)), Us.quiet($WS, True{}, f, 1n),
            lam.q(fl, p, q, S.uses(f, 0n), G.and.l(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x)), ec), G.and.l(S.q.allows(p, S.uses(f, 0n)), S.affine(f), ha), G.and.l(Bool.or(fl, Bool.not(S.q.live(q))), $(PK fl x), G.and.l($(HD fl q x), okf(r), hf))),
            Us.q.lam($WS, p, f, 0n, hq)),
          Us.and.i($(PK fl x), oke(fe), G.and.r(Bool.or(fl, Bool.not(S.q.live(q))), $(PK fl x), G.and.l($(HD fl q x), okf(r), hf)), he),
          G.and.r($(HD fl q x), okf(r), hf)))
    case S.Prj{+h} Nil{}:
      {==}
    case S.Prj{+h} Con{FA{True{}, +q, S.Tup{+r, +a, +b}}, +s}:
      ew.if(S.q.live(q), S.walk(S.erase(h), $E2, S.Arg{S.q.fld(r, q), S.erase.if(S.q.live(r), S.erase(a))} <> S.Arg{q, S.erase(b)} <> a2(s)), S.walk(h, $E1, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> a1(s)),
        lq => wsim(h, fe, FA{S.q.live(r), S.q.fld(r, q), a} <> FA{True{}, q, b} <> s, ha, Us.q.prj($WS, h, 0n, hq), he,
          Us.and.i($(HD 'S.q.live(r)' 'S.q.fld(r, q)' a), Bool.and(pt(b), okf(s)),
            Us.and.i(Bool.or(S.q.live(r), Bool.not(S.q.live(S.q.fld(r, q)))), $(PK 'S.q.live(r)' a), fld.o(r, q), G.and.l($(PK 'S.q.live(r)' a), pt(b), G.and.l(Bool.and($(PK 'S.q.live(r)' a), pt(b)), okf(s), hf))),
            Us.and.i(pt(b), okf(s), G.and.r($(PK 'S.q.live(r)' a), pt(b), G.and.l(Bool.and($(PK 'S.q.live(r)' a), pt(b)), okf(s), hf)), G.and.r(Bool.and($(PK 'S.q.live(r)' a), pt(b)), okf(s), hf)))))
EOF
o "Tup" 'S.Prj{+h} Con{FA{True{}, +q, @P}, +s}' '{==}'
cat <<EOF
    case S.Prj{+h} Con{FA{False{}, +q, +x}, +s}:
      %prj.dead(h, $E1, q, x, a1(s), G.and.l(Bool.not(S.q.live(q)), E.nv(x), G.and.l(Bool.and(Bool.not(S.q.live(q)), E.nv(x)), okf(s), hf))) : {ew(S.Stuck{}) == ew(_) : S.W}
      {==}
    case S.Mat{+k, +h, +mm} Nil{}:
      {==}
    case S.Mat{+k, +h, +mm} Con{FA{True{}, +q, S.Lab{+j}}, +s}:
      ew.if(S.q.live(q), S.w.pick(Nat.is_eq(j, k), S.walk(S.erase(h), $E2, a2(s)), S.walk(S.erase(mm), $E2, S.Arg{q, S.Lab{j}} <> a2(s))), S.w.pick(Nat.is_eq(j, k), S.walk(h, $E1, a1(s)), S.walk(mm, $E1, S.Arg{q, S.Lab{j}} <> a1(s))),
        lq => ew.pick(Nat.is_eq(j, k), S.walk(S.erase(h), $E2, a2(s)), S.walk(S.erase(mm), $E2, S.Arg{q, S.Lab{j}} <> a2(s)), S.walk(h, $E1, a1(s)), S.walk(mm, $E1, S.Arg{q, S.Lab{j}} <> a1(s)),
          wsim(h, fe, s, G.and.l(S.affine(h), S.affine(mm), ha), Us.q.mat.l($WS, k, h, mm, 0n, hq), he, G.and.r($(HD 'True{}' q 'S.Lab{j}'), okf(s), hf)),
          wsim(mm, fe, FA{True{}, q, S.Lab{j}} <> s, G.and.r(S.affine(h), S.affine(mm), ha), Us.q.mat.r($WS, k, h, mm, 0n, hq), he, hf)))
EOF
o "Lab" 'S.Mat{+k, +h, +mm} Con{FA{True{}, +q, @P}, +s}' '{==}'
ATV='S.sb.at(E.e1(fe), v, 0n)'; FLV='Us.wat(E.fls(fe), v)'
WA2="S.walk(S.erase(f), $E2, S.Arg{q, S.erase.if($FLV, S.erase($ATV))} <> a2(s))"
WA1="S.walk(f, $E1, S.Arg{q, $ATV} <> a1(s))"
LF2="S.Leaf{S.spine(a2(s), S.sub(S.Ap{q, S.erase(f), S.Var{v}}, S.Sb{$E2, 0n}))}"
LF1="S.Leaf{S.spine(a1(s), S.sub(S.Ap{q, f, S.Var{v}}, S.Sb{$E1, 0n}))}"
RHS="ew(S.walk(S.Ap{q, f, S.Var{v}}, $E1, a1(s)))"
cat <<EOF
    case S.Mat{+k, +h, +mm} Con{FA{False{}, +q, +x}, +s}:
      %mat.dead(k, h, mm, $E1, q, x, a1(s), G.and.l(Bool.not(S.q.live(q)), E.nv(x), G.and.l(Bool.and(Bool.not(S.q.live(q)), E.nv(x)), okf(s), hf))) : {ew(S.Stuck{}) == ew(_) : S.W}
      {==}
    case S.Efq{} Nil{}:
      {==}
    case S.Efq{} Con{FA{fl, q, x}, s}:
      {==}
    case S.Ap{+q, +f, S.Var{+v}} +s:
      %ea.var(q, v) : {ew(S.walk(S.Ap{q, S.erase(f), _}, $E2, a2(s))) == $RHS : S.W}
      %E.th(f) : {ew(S.w.pick(_, S.walk(S.erase(f), $E2, S.Arg{q, S.sb.at($E2, v, 0n)} <> a2(s)), $LF2)) == $RHS : S.W}
      %at2(fe, v) : {ew(S.w.pick(S.takes(S.head(f)), S.walk(S.erase(f), $E2, S.Arg{q, _} <> a2(s)), $LF2)) == $RHS : S.W}
      ew.pick(S.takes(S.head(f)), $WA2, $LF2, $WA1, $LF1,
        wsim(f, fe, FA{$FLV, q, $ATV} <> s, G.and.l(S.affine(f), Bool.or(Bool.not(S.q.live(q)), S.affine(S.Var{v})), ha), Us.q.ap.l($WS, q, f, S.Var{v}, 0n, hq), he,
          Us.and.i($(HD "$FLV" q "$ATV"), okf(s), Us.and.i(Bool.or($FLV, Bool.not(S.q.live(q))), $(PK "$FLV" "$ATV"), arg.fl(q, v, $WS, Us.q.ap.r($WS, q, f, S.Var{v}, 0n, hq)), pk.at(fe, v, he)), hf)),
        lf(S.erase(S.spine(a2(s), S.sub(S.Ap{q, S.erase(f), S.Var{v}}, S.Sb{$E2, 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Var{v}}, S.Sb{$E1, 0n}))),
          (%ea.varr(q, v) : {S.erase(S.spine(a2(s), S.sub(S.Ap{q, S.erase(f), _}, S.Sb{$E2, 0n}))) == S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, S.Var{v}}, S.Sb{$E1, 0n}))) : S.Tm}; leaf.e(S.Ap{q, f, S.Var{v}}, fe, s, hq, he, hf))))
EOF
while IFS='|' read -r n p f; do
  [ "$n" = Var ] && continue
  EAF="S.erase.arg(S.q.live(q), S.erase($f), S.erase.dead($f))"
  cat <<EOF
    case S.Ap{+q, +f, $p} +s:
      %walk.nv(q, S.erase(f), $E2, a2(s), $EAF, nv.arg(S.q.live(q), S.erase($f), S.erase.dead($f), {==}, {==})) : {ew(_) == ew(S.walk(S.Ap{q, f, $f}, $E1, a1(s))) : S.W}
      lf(S.erase(S.spine(a2(s), S.sub(S.erase(S.Ap{q, f, $f}), S.Sb{$E2, 0n}))), S.erase(S.spine(a1(s), S.sub(S.Ap{q, f, $f}, S.Sb{$E1, 0n}))), leaf.e(S.Ap{q, f, $f}, fe, s, hq, he, hf))
EOF
done <<< "$forms"
o "Lam Prj Mat Efq Ap" '@P +s' "lf(S.erase(S.spine(a2(s), S.sub(S.erase(@F), S.Sb{$E2, 0n}))), S.erase(S.spine(a1(s), S.sub(@F, S.Sb{$E1, 0n}))), leaf.e(@F, fe, s, hq, he, hf))"
EOUT() { printf 'S.erase.out(%s)' "$1"; }
cat <<EOF

# A call
# ------

# the arguments of a call, each with the flag of a live one
def fargs(t: S.Tm, fx: List<&2, FA>) -> List<&2, FA>:
  match t:
    case S.Ap{+q, f, x}:
      fargs(f, FA{S.q.live(q), q, x} <> fx)
    case u:
      fx

def ar1(t: S.Tm, +fx: List<&2, FA>) -> {a1(fargs(t, fx)) == S.args(t, a1(fx)) : List<&2, S.Arg>}:
  match t:
    case S.Ap{+l, +y, +z}:
      ar1(y, FA{S.q.live(l), l, z} <> fx)
EOF
o "Ap" '@P' '{==}'
cat <<EOF

# a dead argument of a closed call is forgotten whole
def ea.ei(l: Bool, +x: S.Tm, nx: {E.nv(x) == True{} : Bool}) -> {S.erase.arg(l, S.erase(x), S.erase.dead(x)) == S.erase.if(l, S.erase(x)) : S.Tm}:
  match l:
    case True{}:
      {==}
    case False{}:
      E.d.rfl(x, nx)

def ei.ea(+l: Bool, +x: S.Tm, nx: {E.nv(x) == True{} : Bool}) -> {S.erase.if(l, S.erase(x)) == S.erase.arg(l, S.erase(x), S.erase.dead(x)) : S.Tm}:
  Equal.sym(S.Tm, S.erase.arg(l, S.erase(x), S.erase.dead(x)), S.erase.if(l, S.erase(x)), ea.ei(l, x, nx))

def ar2(+t: S.Tm, +fx: List<&2, FA>, +hc: {Cl.cl(t, 0n) == True{} : Bool}) -> {a2(fargs(t, fx)) == S.args(S.erase(t), a2(fx)) : List<&2, S.Arg>}:
  match t:
    case S.Ap{+l, +y, +z}:
      %ei.ea(S.q.live(l), z, E.cl.nv(z, G.and.r(Cl.cl(y, 0n), Cl.cl(z, 0n), hc))) : {a2(fargs(y, FA{S.q.live(l), l, z} <> fx)) == S.args(S.erase(y), S.Arg{l, _} <> a2(fx)) : List<&2, S.Arg>}
      ar2(y, FA{S.q.live(l), l, z} <> fx, G.and.l(Cl.cl(y, 0n), Cl.cl(z, 0n), hc))
EOF
o "Ap" '@P' '{==}'
cat <<EOF

def fa.ok(+t: S.Tm, +fx: List<&2, FA>, +hc: {Cl.cl(t, 0n) == True{} : Bool}, +hf: {okf(fx) == True{} : Bool}) -> {okf(fargs(t, fx)) == True{} : Bool}:
  match t:
    case S.Ap{+l, +y, +z}:
      fa.ok(y, FA{S.q.live(l), l, z} <> fx, G.and.l(Cl.cl(y, 0n), Cl.cl(z, 0n), hc),
        Us.and.i($(HD 'S.q.live(l)' l z), okf(fx),
          Us.and.i(Bool.or(S.q.live(l), Bool.not(S.q.live(l))), $(PK 'S.q.live(l)' z), lnl(S.q.live(l)), pk.cl(S.q.live(l), z, G.and.r(Cl.cl(y, 0n), Cl.cl(z, 0n), hc))),
          hf))
EOF
o "Ap" '@P' 'hf'
cat <<EOF

# a def of the erased book
def em(d: Maybe<&2, S.Def>) -> Maybe<&2, S.Def>:
  match d:
    case None{}:
      None{}
    case Some{S.Def{T, v}}:
      Some{S.Def{S.Rfl{}, S.erase(v)}}

def get.e(bk: S.Book, k: Nat) -> {em(List.get(&2, S.Def, bk, k)) == List.get(&2, S.Def, S.erase.book(bk), k) : Maybe<&2, S.Def>}:
  match bk k:
    case Nil{} j:
      {==}
    case Con{S.Def{T, v}, r} 0n:
      {==}
    case Con{S.Def{T, v}, +r} 1n+j:
      get.e(r, j)

def cg2(d: Maybe<&2, S.Def>, +fx: List<&2, FA>, +hd: {K.okd(d) == True{} : Bool}, +hf: {okf(fx) == True{} : Bool}) -> {ew(S.call.go(em(d), a2(fx))) == ew(S.call.go(d, a1(fx))) : S.W}:
  match d:
    case None{}:
      {==}
    case Some{S.Def{T, +v}}:
      wsim(v, [], fx, K.g.a(v, hd), {==}, {==}, hf)

def ca.e(h: S.Tm, +bk: S.Book, +fx: List<&2, FA>, +gb: {K.gbk(bk) == True{} : Bool}, +hf: {okf(fx) == True{} : Bool}) -> {ew(S.call.at(S.erase(h), $EB, a2(fx))) == ew(S.call.at(h, bk, a1(fx))) : S.W}:
  match h:
    case S.Ref{+k}:
      %get.e(bk, k) : {ew(S.call.go(_, a2(fx))) == ew(S.call.go(List.get(&2, S.Def, bk, k), a1(fx))) : S.W}
      cg2(List.get(&2, S.Def, bk, k), fx, K.gb.get(bk, k, gb), hf)
EOF
o "Ref" '@P' '{==}'
cat <<EOF

# The walk of a closed call in the erased book goes as it does in the book.
def call.e(+bk: S.Book, +t: S.Tm, +gb: {K.gbk(bk) == True{} : Bool}, +hc: {Cl.cl(t, 0n) == True{} : Bool}) -> {ew(S.call($EB, S.erase(t))) == ew(S.call(bk, t)) : S.W}:
  %Equal.sym(S.Tm, S.head(S.erase(t)), S.erase(S.head(t)), E.hd.e(t)) : {ew(S.call.at(_, $EB, S.args(S.erase(t), []))) == ew(S.call.at(S.head(t), bk, S.args(t, []))) : S.W}
  %ar2(t, [], hc) : {ew(S.call.at(S.erase(S.head(t)), $EB, _)) == ew(S.call.at(S.head(t), bk, S.args(t, []))) : S.W}
  %ar1(t, []) : {ew(S.call.at(S.erase(S.head(t)), $EB, a2(fargs(t, [])))) == ew(S.call.at(S.head(t), bk, _)) : S.W}
  ca.e(S.head(t), bk, fargs(t, []), gb, fa.ok(t, [], hc, {==}))

# A value
# -------

def nd(w: S.W) -> {S.w.need(w) == S.w.need(ew(w)) : Bool}:
  match w:
    case S.Need{}:
      {==}
    case S.Leaf{t}:
      {==}
    case S.Stuck{}:
      {==}

def need.e(+w1: S.W, +w2: S.W, e: {ew(w2) == ew(w1) : S.W}) -> {S.w.need(w1) == S.w.need(w2) : Bool}:
  Equal.trans(Bool, S.w.need(w1), S.w.need(ew(w1)), S.w.need(w2), nd(w1),
    Equal.trans(Bool, S.w.need(ew(w1)), S.w.need(ew(w2)), S.w.need(w2),
      Equal.cong(S.W, Bool, z => S.w.need(z), ew(w1), ew(w2), Equal.sym(S.W, ew(w2), ew(w1), e)),
      Equal.sym(Bool, S.w.need(w2), S.w.need(ew(w2)), nd(w2))))

def arg.val(l: Bool, -x: S.Tm, -bk: S.Book, ih: {S.val(x, False{}, bk) == S.val(S.erase(x), False{}, $EB) : Bool}) -> {Bool.or(Bool.not(l), S.val(x, False{}, bk)) == Bool.or(Bool.not(l), S.val(S.erase.arg(l, S.erase(x), S.erase.dead(x)), False{}, $EB)) : Bool}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

def if.val(l: Bool, -x: S.Tm, -bk: S.Book, ih: {S.val(x, False{}, bk) == S.val(S.erase(x), False{}, $EB) : Bool}) -> {Bool.or(Bool.not(l), S.val(x, False{}, bk)) == Bool.or(Bool.not(l), S.val(S.erase.if(l, S.erase(x)), False{}, $EB)) : Bool}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

# A closed term is a value where its erasure is, in the erased book.
def vl(+t: S.Tm, +m: Bool, +bk: S.Book, +gb: {K.gbk(bk) == True{} : Bool}, +hc: {Cl.cl(t, 0n) == True{} : Bool}) -> {S.val(t, m, bk) == S.val(S.erase(t), m, $EB) : Bool}:
  match t m:
    case S.Ap{+q, +f, +x} True{}:
      K.c.and(S.val(f, True{}, bk), S.val(S.erase(f), True{}, $EB), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), Bool.or(Bool.not(S.q.live(q)), S.val($(EA q x), False{}, $EB)),
        vl(f, True{}, bk, gb, G.and.l(Cl.cl(f, 0n), Cl.cl(x, 0n), hc)),
        arg.val(S.q.live(q), x, bk, vl(x, False{}, bk, gb, G.and.r(Cl.cl(f, 0n), Cl.cl(x, 0n), hc))))
EOF
o "Ap" '@P True{}' '{==}'
cat <<EOF
    case S.Ap{+q, +f, +x} False{}:
      K.c.and(Bool.and(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk))), Bool.and(S.val(S.erase(f), True{}, $EB), Bool.or(Bool.not(S.q.live(q)), S.val($(EA q x), False{}, $EB))), S.w.need(S.call(bk, S.Ap{q, f, x})), S.w.need(S.call($EB, S.erase(S.Ap{q, f, x}))),
        K.c.and(S.val(f, True{}, bk), S.val(S.erase(f), True{}, $EB), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), Bool.or(Bool.not(S.q.live(q)), S.val($(EA q x), False{}, $EB)),
          vl(f, True{}, bk, gb, G.and.l(Cl.cl(f, 0n), Cl.cl(x, 0n), hc)),
          arg.val(S.q.live(q), x, bk, vl(x, False{}, bk, gb, G.and.r(Cl.cl(f, 0n), Cl.cl(x, 0n), hc)))),
        need.e(S.call(bk, S.Ap{q, f, x}), S.call($EB, S.erase(S.Ap{q, f, x})), call.e(bk, S.Ap{q, f, x}, gb, hc)))
    case S.Ref{+k} False{}:
      need.e(S.call(bk, S.Ref{k}), S.call($EB, S.Ref{k}), call.e(bk, S.Ref{k}, gb, {==}))
    case S.Tup{+q, +a, +b} False{}:
      K.c.and(Bool.or(Bool.not(S.q.live(q)), S.val(a, False{}, bk)), Bool.or(Bool.not(S.q.live(q)), S.val(S.erase.if(S.q.live(q), S.erase(a)), False{}, $EB)), S.val(b, False{}, bk), S.val(S.erase(b), False{}, $EB),
        if.val(S.q.live(q), a, bk, vl(a, False{}, bk, gb, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), hc))),
        vl(b, False{}, bk, gb, G.and.r(Cl.cl(a, 0n), Cl.cl(b, 0n), hc)))
EOF
o "Ap Ref Tup" '@P False{}' '{==}'
C1y='Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(y)))'
XI() { printf 'S.erase.if(S.q.live(q), S.erase(%s))' "$1"; }
ST() { printf 'S.step(%s, False{}, %s)' "$1" "$2"; }
VL() { printf 'S.val(%s, False{}, %s)' "$1" "$2"; }
WX() { printf 'Bool.and(S.q.live(q), Bool.not(S.val(%s, False{}, bk)))' "$1"; }
cat <<EOF

# A function on its argument
# --------------------------

def sm(-a: S.Tm, -b: S.Tm, e: {a == b : S.Tm}) -> {Some{a} == Some{b} : $MT}:
  %e : {Some{a} == Some{_} : $MT}
  {==}

def un(o: $MT, d: S.Tm) -> S.Tm:
  match o:
    case None{}:
      d
    case Some{x}:
      x

def inj(-a: S.Tm, -b: S.Tm, e: {Some{a} == Some{b} : $MT}) -> {a == b : S.Tm}:
  Equal.cong($MT, S.Tm, c => un(c, a), Some{a}, Some{b}, e)

def IsSome(o: $MT) -> Type:
  match o:
    case None{}:
      Empty
    case Some{d}:
      Unit

def IsNone(o: $MT) -> Type:
  match o:
    case None{}:
      Unit
    case Some{d}:
      Empty

def sn.no(-X: Type, -d: S.Tm, e: {Some{d} == None{} : $MT}) -> X:
  Empty.absurd(X, (%e : IsSome(_); Unit{}))

def ns.no(-X: Type, -d: S.Tm, e: {None{} == Some{d} : $MT}) -> X:
  Empty.absurd(X, (%e : IsNone(_); Unit{}))

def eo.if(c: Bool, -u2: S.Tm, -u1: S.Tm, k: {c == True{} : Bool} -> {S.erase(u2) == S.erase(u1) : S.Tm}) -> {$(EOUT 'S.step.if(c, u2)') == $(EOUT 'S.step.if(c, u1)') : $MT}:
  match c:
    case True{}:
      sm(S.erase(u2), S.erase(u1), k({==}))
    case False{}:
      {==}

def sl(w: S.W) -> {S.erase.out(S.step.leaf(w)) == S.step.leaf(ew(w)) : $MT}:
  match w:
    case S.Need{}:
      {==}
    case S.Leaf{t}:
      {==}
    case S.Stuck{}:
      {==}

def lo(+w2: S.W, +w1: S.W, e: {ew(w2) == ew(w1) : S.W}) -> {$(EOUT 'S.step.leaf(w2)') == $(EOUT 'S.step.leaf(w1)') : $MT}:
  Equal.trans($MT, $(EOUT 'S.step.leaf(w2)'), S.step.leaf(ew(w2)), $(EOUT 'S.step.leaf(w1)'), sl(w2),
    Equal.trans($MT, S.step.leaf(ew(w2)), S.step.leaf(ew(w1)), $(EOUT 'S.step.leaf(w1)'),
      Equal.cong(S.W, $MT, z => S.step.leaf(z), ew(w2), ew(w1), e),
      Equal.sym($MT, $(EOUT 'S.step.leaf(w1)'), S.step.leaf(ew(w1)), sl(w1))))

# a function that fires on neither an argument nor nothing
def fnone(l: Bool, -g: S.Tm, -q: S.Q, -bk: S.Book, -y: S.Tm, ny: {S.fire(g, q, y, bk) == None{} : $MT}, nr: {S.fire(g, q, S.Rfl{}, bk) == None{} : $MT}) -> {S.erase.out(S.fire(g, q, S.erase.if(l, y), bk)) == None{} : $MT}:
  match l:
    case True{}:
      %Equal.sym($MT, S.fire(g, q, y, bk), None{}, ny) : {S.erase.out(_) == None{} : $MT}
      {==}
    case False{}:
      %Equal.sym($MT, S.fire(g, q, S.Rfl{}, bk), None{}, nr) : {S.erase.out(_) == None{} : $MT}
      {==}

# a match on a pair
def prj.e(q: S.Q, +r: S.Q, +h: S.Tm, +a: S.Tm, +b: S.Tm, -bk: S.Book, +ca: {Cl.cl(a, 0n) == True{} : Bool}) -> {$(EOUT "S.fire(S.Prj{S.erase(h)}, q, S.erase.if(S.q.live(q), S.erase(S.Tup{r, a, b})), $EB)") == $(EOUT 'S.fire(S.Prj{h}, q, S.Tup{r, a, b}, bk)') : $MT}:
  match q:
    case S.Q0{}:
      {==}
EOF
for Q in 'S.Q1{}' 'S.Q2{}'; do
FL="S.q.fld(r, $Q)"
cat <<EOF
    case $Q:
      sm(S.erase(S.Ap{$Q, S.Ap{$FL, S.erase(h), S.erase.if(S.q.live(r), S.erase(a))}, S.erase(b)}), S.erase(S.Ap{$Q, S.Ap{$FL, h, a}, b}),
        T.e2(u => w => S.Ap{$Q, u, w}, S.erase(S.Ap{$FL, S.erase(h), S.erase.if(S.q.live(r), S.erase(a))}), S.erase(S.Ap{$FL, h, a}), S.erase(S.erase(b)), S.erase(b),
          T.e2(u => w => S.Ap{$FL, u, w}, S.erase(S.erase(h)), S.erase(h), S.erase.arg(S.q.live($FL), S.erase(S.erase.if(S.q.live(r), S.erase(a))), S.erase.dead(S.erase.if(S.q.live(r), S.erase(a)))), S.erase.arg(S.q.live($FL), S.erase(a), S.erase.dead(a)),
            E.idem(h), arg.e(S.q.live(r), $FL, a, fld.o(r, $Q), pk.cl(S.q.live(r), a, ca))),
          E.idem(b)))
EOF
done
cat <<EOF

def pk.e(c: Bool, -a2: S.Tm, -b2: S.Tm, -a1: S.Tm, -b1: S.Tm, ea: {S.erase(a2) == S.erase(a1) : S.Tm}, eb: {S.erase(b2) == S.erase(b1) : S.Tm}) -> {$(EOUT 'S.step.if(True{}, Bool.pick(S.Tm, c, a2, b2))') == $(EOUT 'S.step.if(True{}, Bool.pick(S.Tm, c, a1, b1))') : $MT}:
  match c:
    case True{}:
      sm(S.erase(a2), S.erase(a1), ea)
    case False{}:
      sm(S.erase(b2), S.erase(b1), eb)

# a match on a label
def mat.e(q: S.Q, +k: Nat, +h: S.Tm, +mm: S.Tm, +j: Nat, -bk: S.Book) -> {$(EOUT "S.fire(S.Mat{k, S.erase(h), S.erase(mm)}, q, S.erase.if(S.q.live(q), S.Lab{j}), $EB)") == $(EOUT 'S.fire(S.Mat{k, h, mm}, q, S.Lab{j}, bk)') : $MT}:
  match q:
    case S.Q0{}:
      {==}
EOF
for Q in 'S.Q1{}' 'S.Q2{}'; do
cat <<EOF
    case $Q:
      pk.e(Nat.is_eq(j, k), S.erase(h), S.Ap{$Q, S.erase(mm), S.Lab{j}}, h, S.Ap{$Q, mm, S.Lab{j}}, E.idem(h), T.e1(u => S.Ap{$Q, u, S.Lab{j}}, S.erase(S.erase(mm)), S.erase(mm), E.idem(mm)))
EOF
done
cat <<EOF

# A good function on a closed argument fires in the erased book as in the
# book.
def fire.e(+f: S.Tm, +q: S.Q, +x: S.Tm, +bk: S.Book, +gb: {K.gbk(bk) == True{} : Bool}, +gf: {K.good(f) == True{} : Bool}, +cx: {Cl.cl(x, 0n) == True{} : Bool}) -> {$(EOUT "S.fire(S.erase(f), q, $(XI x), $EB)") == $(EOUT 'S.fire(f, q, x, bk)') : $MT}:
  match f x:
    case S.Lam{+p, +g} +y:
      %lam.c(S.q.live(q), p, q, y, lnl(S.q.live(q))) : {$(EOUT "S.step.if(_, S.inst(S.erase(g), $(XI y)))") == $(EOUT "S.step.if($C1y, S.inst(g, y))") : $MT}
      eo.if($C1y, S.inst(S.erase(g), $(XI y)), S.inst(g, y),
        ec => E.subl(g, [E.FE{S.q.live(q), y}], 0n,
          Us.and.i(Bool.or(S.q.live(q), Nat.is_eq(Us.cu(True{}, g, 0n), 0n)), True{},
            lam.q(S.q.live(q), p, q, S.uses(g, 0n), G.and.l(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(y)), ec), G.and.l(S.q.allows(p, S.uses(g, 0n)), S.affine(g), K.g.a(S.Lam{p, g}, gf)), lnl(S.q.live(q))),
            {==}),
          Us.and.i(Bool.or(S.q.live(q), E.nv(y)), True{}, Us.or.r(S.q.live(q), E.nv(y), E.cl.nv(y, cx)), {==})))
    case S.Prj{+h} S.Tup{+r, +a, +b}:
      prj.e(q, r, h, a, b, bk, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), cx))
EOF
o "Tup" 'S.Prj{+h} @P' "fnone(S.q.live(q), S.Prj{S.erase(h)}, q, $EB, S.erase(@F), {==}, {==})"
cat <<EOF
    case S.Mat{+k, +h, +mm} S.Lab{+j}:
      mat.e(q, k, h, mm, j, bk)
EOF
o "Lab" 'S.Mat{+k, +h, +mm} @P' "fnone(S.q.live(q), S.Mat{k, S.erase(h), S.erase(mm)}, q, $EB, S.erase(@F), {==}, {==})"
cat <<EOF
    case S.Ref{+k} +y:
      %ea.ei(S.q.live(q), y, E.cl.nv(y, cx)) : {$(EOUT "S.step.leaf(S.call($EB, S.Ap{q, S.Ref{k}, _}))") == $(EOUT 'S.step.leaf(S.call(bk, S.Ap{q, S.Ref{k}, y}))') : $MT}
      lo(S.call($EB, S.erase(S.Ap{q, S.Ref{k}, y})), S.call(bk, S.Ap{q, S.Ref{k}, y}), call.e(bk, S.Ap{q, S.Ref{k}, y}, gb, cx))
    case S.Ap{+p, +g, +z} +y:
      %ea.ei(S.q.live(q), y, E.cl.nv(y, cx)) : {$(EOUT "S.step.leaf(S.call($EB, S.Ap{q, S.erase(S.Ap{p, g, z}), _}))") == $(EOUT 'S.step.leaf(S.call(bk, S.Ap{q, S.Ap{p, g, z}, y}))') : $MT}
      lo(S.call($EB, S.erase(S.Ap{q, S.Ap{p, g, z}, y})), S.call(bk, S.Ap{q, S.Ap{p, g, z}, y}), call.e(bk, S.Ap{q, S.Ap{p, g, z}, y}, gb, Us.and.i(Cl.cl(S.Ap{p, g, z}, 0n), Cl.cl(y, 0n), K.g.c(S.Ap{p, g, z}, gf), cx)))
EOF
o "Lam Prj Mat Ref Ap" '@P x2' '{==}'
EAq() { printf 'S.erase.arg(S.q.live(q), S.erase(%s), S.erase.dead(%s))' "$1" "$1"; }
EIq() { printf 'S.erase.if(S.q.live(q), S.erase(%s))' "$1"; }
TAP='q, f2, f1, x2, x1, bk2, bk1'
TLET='c, q, v2, v1, f2, f1'
TTUP='q, a2, a1, b2, b1'
RHSst() { EOUT "S.step($1, False{}, bk)"; }
cat <<EOF

# A step
# ------

def c.ei(-l: Bool, -a: S.Tm, -b: S.Tm, e: {a == b : S.Tm}) -> {S.erase.if(l, a) == S.erase.if(l, b) : S.Tm}:
  %e : {S.erase.if(l, a) == S.erase.if(l, _) : S.Tm}
  {==}

# terms that agree, erased, are one dead argument
def dE(+y2: S.Tm, +y1: S.Tm, ey: {S.erase(y2) == S.erase(y1) : S.Tm}) -> {S.erase.dead(y2) == S.erase.dead(y1) : S.Tm}:
  Equal.trans(S.Tm, S.erase.dead(y2), S.erase.dead(S.erase(y2)), S.erase.dead(y1), Equal.sym(S.Tm, S.erase.dead(S.erase(y2)), S.erase.dead(y2), E.d.e(y2)),
    Equal.trans(S.Tm, S.erase.dead(S.erase(y2)), S.erase.dead(S.erase(y1)), S.erase.dead(y1), Equal.cong(S.Tm, S.Tm, z => S.erase.dead(z), S.erase(y2), S.erase(y1), ey), E.d.e(y1)))

def ea.c(-l: Bool, +y2: S.Tm, +y1: S.Tm, +ey: {S.erase(y2) == S.erase(y1) : S.Tm}) -> {S.erase.arg(l, S.erase(y2), S.erase.dead(y2)) == S.erase.arg(l, S.erase(y1), S.erase.dead(y1)) : S.Tm}:
  c.arg(l, S.erase(y2), S.erase(y1), S.erase.dead(y2), S.erase.dead(y1), ey, dE(y2, y1, ey))

# a live part, not yet a value, in the term and in its erasure
def wx.e(l: Bool, -x: S.Tm, -bk: S.Book, ih: {$(VL x bk) == $(VL 'S.erase(x)' "$EB") : Bool}) -> {Bool.and(l, Bool.not($(VL x bk))) == Bool.and(l, Bool.not($(VL 'S.erase.if(l, S.erase(x))' "$EB"))) : Bool}:
  match l:
    case True{}:
      %ih : {Bool.not($(VL x bk)) == Bool.not(_) : Bool}
      {==}
    case False{}:
      {==}

# the step of a live part: its erasure's
def st.arg(+q: S.Q, +x: S.Tm, -bk: S.Book, +cx: {Cl.cl(x, 0n) == True{} : Bool}, ax: {Bool.or(Bool.not(S.q.live(q)), S.affine(x)) == True{} : Bool}, +lq: {S.q.live(q) == True{} : Bool}, ih: {K.good(x) == True{} : Bool} -> {$(EOUT "$(ST 'S.erase(x)' "$EB")") == $(EOUT "$(ST x bk)") : $MT}) -> {$(EOUT "$(ST "$(EIq x)" "$EB")") == $(EOUT "$(ST x bk)") : $MT}:
  %Equal.sym(Bool, S.q.live(q), True{}, lq) : {$(EOUT "$(ST 'S.erase.if(_, S.erase(x))' "$EB")") == $(EOUT "$(ST x bk)") : $MT}
  ih(K.g.i(x, cx, K.or.strip(S.q.live(q), S.affine(x), lq, ax)))

def Tap(sf2: $MT, sf1: $MT, +vf: Bool, +wx: Bool, sx2: $MT, sx1: $MT, +q: S.Q, f2: S.Tm, f1: S.Tm, x2: S.Tm, x1: S.Tm, bk2: S.Book, bk1: S.Book) -> Type:
  {$(EOUT 'S.step.ap(sf2, vf, wx, sx2, q, f2, x2, bk2)') == $(EOUT 'S.step.ap(sf1, vf, wx, sx1, q, f1, x1, bk1)') : $MT}

def ap.e(sf2: $MT, sf1: $MT, vf: Bool, wx: Bool, sx2: $MT, sx1: $MT, +q: S.Q, -f2: S.Tm, -f1: S.Tm, -x2: S.Tm, -x1: S.Tm, -bk2: S.Book, -bk1: S.Book, esf: {$(EOUT sf2) == $(EOUT sf1) : $MT}, hx: {wx == True{} : Bool} -> {$(EOUT sx2) == $(EOUT sx1) : $MT}, efire: {$(EOUT 'S.fire(f2, q, x2, bk2)') == $(EOUT 'S.fire(f1, q, x1, bk1)') : $MT}, ef: {S.erase(f2) == S.erase(f1) : S.Tm}, xa: {$(EAq x2) == $(EAq x1) : S.Tm}) -> Tap(sf2, sf1, vf, wx, sx2, sx1, $TAP):
  match sf2 sf1 vf wx sx2 sx1:
    case Some{+g2} Some{+g1} v w y2 y1:
      sm(S.erase(S.Ap{q, g2, x2}), S.erase(S.Ap{q, g1, x1}), T.e2(u => w0 => S.Ap{q, u, w0}, S.erase(g2), S.erase(g1), $(EAq x2), $(EAq x1), inj(S.erase(g2), S.erase(g1), esf), xa))
    case Some{+g2} None{} v w y2 y1:
      sn.no(Tap(Some{g2}, None{}, v, w, y2, y1, $TAP), S.erase(g2), esf)
    case None{} Some{+g1} v w y2 y1:
      ns.no(Tap(None{}, Some{g1}, v, w, y2, y1, $TAP), S.erase(g1), esf)
    case None{} None{} False{} w y2 y1:
      {==}
    case None{} None{} True{} True{} Some{+y2} Some{+y1}:
      sm(S.erase(S.Ap{q, f2, y2}), S.erase(S.Ap{q, f1, y1}), T.e2(u => w0 => S.Ap{q, u, w0}, S.erase(f2), S.erase(f1), $(EAq y2), $(EAq y1), ef, ea.c(S.q.live(q), y2, y1, inj(S.erase(y2), S.erase(y1), hx({==})))))
    case None{} None{} True{} True{} Some{+y2} None{}:
      sn.no(Tap(None{}, None{}, True{}, True{}, Some{y2}, None{}, $TAP), S.erase(y2), hx({==}))
    case None{} None{} True{} True{} None{} Some{+y1}:
      ns.no(Tap(None{}, None{}, True{}, True{}, None{}, Some{y1}, $TAP), S.erase(y1), hx({==}))
    case None{} None{} True{} True{} None{} None{}:
      {==}
    case None{} None{} True{} False{} y2 y1:
      efire

def Tlet(+wv: Bool, sv2: $MT, sv1: $MT, +c: Bool, +q: S.Q, v2: S.Tm, v1: S.Tm, f2: S.Tm, f1: S.Tm) -> Type:
  {$(EOUT 'S.step.let(wv, sv2, c, q, v2, f2)') == $(EOUT 'S.step.let(wv, sv1, c, q, v1, f1)') : $MT}

def let.e(wv: Bool, sv2: $MT, sv1: $MT, c: Bool, +q: S.Q, -v2: S.Tm, -v1: S.Tm, -f2: S.Tm, -f1: S.Tm, hv: {wv == True{} : Bool} -> {$(EOUT sv2) == $(EOUT sv1) : $MT}, hi: {S.erase(S.inst(f2, v2)) == S.erase(S.inst(f1, v1)) : S.Tm}, ef: {S.erase(f2) == S.erase(f1) : S.Tm}) -> Tlet(wv, sv2, sv1, $TLET):
  match wv sv2 sv1:
    case True{} Some{+w2} Some{+w1}:
      sm(S.erase(S.Let{q, w2, f2}), S.erase(S.Let{q, w1, f1}), T.e2(u => w0 => S.Let{q, u, w0}, $(EIq w2), $(EIq w1), S.erase(f2), S.erase(f1), c.ei(S.q.live(q), S.erase(w2), S.erase(w1), inj(S.erase(w2), S.erase(w1), hv({==}))), ef))
    case True{} Some{+w2} None{}:
      sn.no(Tlet(True{}, Some{w2}, None{}, $TLET), S.erase(w2), hv({==}))
    case True{} None{} Some{+w1}:
      ns.no(Tlet(True{}, None{}, Some{w1}, $TLET), S.erase(w1), hv({==}))
    case True{} None{} None{}:
      {==}
    case False{} y2 y1:
      eo.if(c, S.inst(f2, v2), S.inst(f1, v1), ec => hi)

# what a let copies or moves, in the term and in its erasure
def let.c(q: S.Q, +v: S.Tm) -> {Bool.or(Bool.not(S.q.eq(q, S.Q2{})), S.data(v)) == Bool.or(Bool.not(S.q.eq(q, S.Q2{})), S.data($(EIq v))) : Bool}:
  match q:
    case S.Q0{}:
      {==}
    case S.Q1{}:
      {==}
    case S.Q2{}:
      E.de(v)

def let.q(q: S.Q, -n: Nat, al: {S.q.allows(q, n) == True{} : Bool}) -> {Bool.or(S.q.live(q), Nat.is_eq(n, 0n)) == True{} : Bool}:
  match q:
    case S.Q0{}:
      al
    case S.Q1{}:
      {==}
    case S.Q2{}:
      {==}

def Ttup(+wa: Bool, sa2: $MT, sa1: $MT, sb2: $MT, sb1: $MT, +q: S.Q, a2: S.Tm, a1: S.Tm, b2: S.Tm, b1: S.Tm) -> Type:
  {$(EOUT 'S.step.tup(wa, False{}, sa2, sb2, q, a2, b2)') == $(EOUT 'S.step.tup(wa, False{}, sa1, sb1, q, a1, b1)') : $MT}

def tup.e(wa: Bool, sa2: $MT, sa1: $MT, sb2: $MT, sb1: $MT, +q: S.Q, -a2: S.Tm, -a1: S.Tm, -b2: S.Tm, -b1: S.Tm, ha: {wa == True{} : Bool} -> {$(EOUT sa2) == $(EOUT sa1) : $MT}, esb: {$(EOUT sb2) == $(EOUT sb1) : $MT}, ea: {$(EIq a2) == $(EIq a1) : S.Tm}, eb: {S.erase(b2) == S.erase(b1) : S.Tm}) -> Ttup(wa, sa2, sa1, sb2, sb1, $TTUP):
  match wa sa2 sa1 sb2 sb1:
    case False{} y2 y1 Some{+d2} Some{+d1}:
      sm(S.erase(S.Tup{q, a2, d2}), S.erase(S.Tup{q, a1, d1}), T.e2(u => w0 => S.Tup{q, u, w0}, $(EIq a2), $(EIq a1), S.erase(d2), S.erase(d1), ea, inj(S.erase(d2), S.erase(d1), esb)))
    case False{} y2 y1 Some{+d2} None{}:
      sn.no(Ttup(False{}, y2, y1, Some{d2}, None{}, $TTUP), S.erase(d2), esb)
    case False{} y2 y1 None{} Some{+d1}:
      ns.no(Ttup(False{}, y2, y1, None{}, Some{d1}, $TTUP), S.erase(d1), esb)
    case False{} y2 y1 None{} None{}:
      {==}
    case True{} Some{+c2} Some{+c1} y2 y1:
      sm(S.erase(S.Tup{q, c2, b2}), S.erase(S.Tup{q, c1, b1}), T.e2(u => w0 => S.Tup{q, u, w0}, $(EIq c2), $(EIq c1), S.erase(b2), S.erase(b1), c.ei(S.q.live(q), S.erase(c2), S.erase(c1), inj(S.erase(c2), S.erase(c1), ha({==}))), eb))
    case True{} Some{+c2} None{} y2 y1:
      sn.no(Ttup(True{}, Some{c2}, None{}, y2, y1, $TTUP), S.erase(c2), ha({==}))
    case True{} None{} Some{+c1} y2 y1:
      ns.no(Ttup(True{}, None{}, Some{c1}, y2, y1, $TTUP), S.erase(c1), ha({==}))
    case True{} None{} None{} y2 y1:
      {==}

def rwt.e(se2: $MT, se1: $MT, -P: S.Tm, +f: S.Tm, he: {$(EOUT se2) == $(EOUT se1) : $MT}) -> {$(EOUT 'S.step.rwt(se2, S.Rfl{}, S.erase(f))') == $(EOUT 'S.step.rwt(se1, P, f)') : $MT}:
  match se2 se1:
    case Some{+d2} Some{+d1}:
      sm(S.erase(S.Rwt{d2, S.Rfl{}, S.erase(f)}), S.erase(S.Rwt{d1, P, f}), T.e2(u => w0 => S.Rwt{u, S.Rfl{}, w0}, S.erase(d2), S.erase(d1), S.erase(S.erase(f)), S.erase(f), inj(S.erase(d2), S.erase(d1), he), E.idem(f)))
    case Some{+d2} None{}:
      sn.no({$(EOUT 'S.step.rwt(Some{d2}, S.Rfl{}, S.erase(f))') == $(EOUT 'S.step.rwt(None{}, P, f)') : $MT}, S.erase(d2), he)
    case None{} Some{+d1}:
      ns.no({$(EOUT 'S.step.rwt(None{}, S.Rfl{}, S.erase(f))') == $(EOUT 'S.step.rwt(Some{d1}, P, f)') : $MT}, S.erase(d1), he)
    case None{} None{}:
      {==}

def rwt.e2(e0: S.Tm, -P: S.Tm, +f: S.Tm, +bk: S.Book, he: {$(EOUT "$(ST 'S.erase(e0)' "$EB")") == $(EOUT "$(ST e0 bk)") : $MT}) -> {$(EOUT "$(ST 'S.erase(S.Rwt{e0, P, f})' "$EB")") == $(EOUT "$(ST 'S.Rwt{e0, P, f}' bk)") : $MT}:
  match e0:
    case S.Rfl{}:
      sm(S.erase(S.erase(f)), S.erase(f), E.idem(f))
EOF
o "Rfl" '@P' "rwt.e($(ST 'S.erase(@F)' "$EB"), $(ST '@F' bk), P, f, he)"
cat <<EOF

def meet.lab.e(-i: Nat, b: S.Tm) -> {$(EOUT 'S.meet(S.Lab{i}, S.erase(b))') == $(EOUT 'S.meet(S.Lab{i}, b)') : $MT}:
  match b:
EOF
o "" '@P' '{==}'
cat <<EOF

def meet.e(a: S.Tm, +b: S.Tm) -> {$(EOUT 'S.meet(S.erase(a), S.erase(b))') == $(EOUT 'S.meet(a, b)') : $MT}:
  match a:
    case S.Lab{+l}:
      meet.lab.e(l, b)
EOF
o "Lab" '@P' '{==}'
cat <<EOF

def Tmin(sa2: $MT, sa1: $MT, +va: Bool, sb2: $MT, sb1: $MT, +a: S.Tm, +b: S.Tm) -> Type:
  {$(EOUT 'S.step.min(sa2, va, sb2, S.erase(a), S.erase(b))') == $(EOUT 'S.step.min(sa1, va, sb1, a, b)') : $MT}

def min.e(sa2: $MT, sa1: $MT, va: Bool, sb2: $MT, sb1: $MT, +a: S.Tm, +b: S.Tm, esa: {$(EOUT sa2) == $(EOUT sa1) : $MT}, esb: {$(EOUT sb2) == $(EOUT sb1) : $MT}) -> Tmin(sa2, sa1, va, sb2, sb1, a, b):
  match sa2 sa1 va sb2 sb1:
    case Some{+c2} Some{+c1} v y2 y1:
      sm(S.erase(S.Min{c2, S.erase(b)}), S.erase(S.Min{c1, b}), T.e2(u => w0 => S.Min{u, w0}, S.erase(c2), S.erase(c1), S.erase(S.erase(b)), S.erase(b), inj(S.erase(c2), S.erase(c1), esa), E.idem(b)))
    case Some{+c2} None{} v y2 y1:
      sn.no(Tmin(Some{c2}, None{}, v, y2, y1, a, b), S.erase(c2), esa)
    case None{} Some{+c1} v y2 y1:
      ns.no(Tmin(None{}, Some{c1}, v, y2, y1, a, b), S.erase(c1), esa)
    case None{} None{} False{} y2 y1:
      {==}
    case None{} None{} True{} Some{+d2} Some{+d1}:
      sm(S.erase(S.Min{S.erase(a), d2}), S.erase(S.Min{a, d1}), T.e2(u => w0 => S.Min{u, w0}, S.erase(S.erase(a)), S.erase(a), S.erase(d2), S.erase(d1), E.idem(a), inj(S.erase(d2), S.erase(d1), esb)))
    case None{} None{} True{} Some{+d2} None{}:
      sn.no(Tmin(None{}, None{}, True{}, Some{d2}, None{}, a, b), S.erase(d2), esb)
    case None{} None{} True{} None{} Some{+d1}:
      ns.no(Tmin(None{}, None{}, True{}, None{}, Some{d1}, a, b), S.erase(d1), esb)
    case None{} None{} True{} None{} None{}:
      meet.e(a, b)

# A good term and its erasure step alike: to terms that agree, their dead
# parts forgotten, or neither steps.
def st(+t: S.Tm, +bk: S.Book, +gb: {K.gbk(bk) == True{} : Bool}, +gt: {K.good(t) == True{} : Bool}) -> {$(EOUT "$(ST 'S.erase(t)' "$EB")") == $(EOUT "$(ST t bk)") : $MT}:
  match t:
    case S.Ann{+x, +T}:
      sm(S.erase(S.erase(x)), S.erase(x), E.idem(x))
    case S.Ref{+k}:
      lo(S.call($EB, S.Ref{k}), S.call(bk, S.Ref{k}), call.e(bk, S.Ref{k}, gb, {==}))
    case S.Ap{+q, +f, +x}:
      %ei.ea(S.q.live(q), x, E.cl.nv(x, K.ap.c(q, f, x, gt))) : {$(EOUT "$(ST 'S.Ap{q, S.erase(f), _}' "$EB")") == $(RHSst 'S.Ap{q, f, x}') : $MT}
      %vl(f, False{}, bk, gb, K.g.c(f, K.ap.f(q, f, x, gt))) : {$(EOUT "S.step.ap($(ST 'S.erase(f)' "$EB"), _, Bool.and(S.q.live(q), Bool.not($(VL "$(EIq x)" "$EB"))), $(ST "$(EIq x)" "$EB"), q, S.erase(f), $(EIq x), $EB)") == $(RHSst 'S.Ap{q, f, x}') : $MT}
      %wx.e(S.q.live(q), x, bk, vl(x, False{}, bk, gb, K.ap.c(q, f, x, gt))) : {$(EOUT "S.step.ap($(ST 'S.erase(f)' "$EB"), $(VL f bk), _, $(ST "$(EIq x)" "$EB"), q, S.erase(f), $(EIq x), $EB)") == $(RHSst 'S.Ap{q, f, x}') : $MT}
      ap.e($(ST 'S.erase(f)' "$EB"), $(ST f bk), $(VL f bk), $(WX x), $(ST "$(EIq x)" "$EB"), $(ST x bk), q, S.erase(f), f, $(EIq x), x, $EB, bk,
        st(f, bk, gb, K.ap.f(q, f, x, gt)),
        ew => st.arg(q, x, bk, K.ap.c(q, f, x, gt), K.ap.a(q, f, x, gt), G.and.l(S.q.live(q), Bool.not($(VL x bk)), ew), gx => st(x, bk, gb, gx)),
        fire.e(f, q, x, bk, gb, K.ap.f(q, f, x, gt), K.ap.c(q, f, x, gt)),
        E.idem(f),
        arg.e(S.q.live(q), q, x, lnl(S.q.live(q)), pk.cl(S.q.live(q), x, K.ap.c(q, f, x, gt))))
    case S.Let{+q, +v, +f}:
      %wx.e(S.q.live(q), v, bk, vl(v, False{}, bk, gb, K.let.cv(q, v, f, gt))) : {$(EOUT "S.step.let(_, $(ST "$(EIq v)" "$EB"), Bool.or(Bool.not(S.q.eq(q, S.Q2{})), S.data($(EIq v))), q, $(EIq v), S.erase(f))") == $(RHSst 'S.Let{q, v, f}') : $MT}
      %let.c(q, v) : {$(EOUT "S.step.let($(WX v), $(ST "$(EIq v)" "$EB"), _, q, $(EIq v), S.erase(f))") == $(RHSst 'S.Let{q, v, f}') : $MT}
      let.e($(WX v), $(ST "$(EIq v)" "$EB"), $(ST v bk), Bool.or(Bool.not(S.q.eq(q, S.Q2{})), S.data(v)), q, $(EIq v), v, S.erase(f), f,
        ew => st.arg(q, v, bk, K.let.cv(q, v, f, gt), K.let.ov(q, v, f, gt), G.and.l(S.q.live(q), Bool.not($(VL v bk)), ew), gv => st(v, bk, gb, gv)),
        E.subl(f, [E.FE{S.q.live(q), v}], 0n,
          Us.and.i(Bool.or(S.q.live(q), Nat.is_eq(Us.cu(True{}, f, 0n), 0n)), True{}, let.q(q, S.uses(f, 0n), K.let.al(q, v, f, gt)), {==}),
          Us.and.i(Bool.or(S.q.live(q), E.nv(v)), True{}, Us.or.r(S.q.live(q), E.nv(v), E.cl.nv(v, K.let.cv(q, v, f, gt))), {==})),
        E.idem(f))
    case S.Tup{+q, +a, +b}:
      %wx.e(S.q.live(q), a, bk, vl(a, False{}, bk, gb, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), K.g.c(S.Tup{q, a, b}, gt)))) : {$(EOUT "S.step.tup(_, False{}, $(ST "$(EIq a)" "$EB"), $(ST 'S.erase(b)' "$EB"), q, $(EIq a), S.erase(b))") == $(RHSst 'S.Tup{q, a, b}') : $MT}
      tup.e($(WX a), $(ST "$(EIq a)" "$EB"), $(ST a bk), $(ST 'S.erase(b)' "$EB"), $(ST b bk), q, $(EIq a), a, S.erase(b), b,
        ew => st.arg(q, a, bk, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), K.g.c(S.Tup{q, a, b}, gt)), G.and.l(Bool.or(Bool.not(S.q.live(q)), S.affine(a)), S.affine(b), K.g.a(S.Tup{q, a, b}, gt)), G.and.l(S.q.live(q), Bool.not($(VL a bk)), ew), ga => st(a, bk, gb, ga)),
        st(b, bk, gb, K.g.i(b, G.and.r(Cl.cl(a, 0n), Cl.cl(b, 0n), K.g.c(S.Tup{q, a, b}, gt)), G.and.r(Bool.or(Bool.not(S.q.live(q)), S.affine(a)), S.affine(b), K.g.a(S.Tup{q, a, b}, gt)))),
        E.if.idem(S.q.live(q), a, E.idem(a)),
        E.idem(b))
    case S.Rwt{+e0, +P, +f}:
      rwt.e2(e0, P, f, bk, st(e0, bk, gb, K.g.i(e0, G.and.l(Cl.cl(e0, 0n), Bool.and(Cl.cl(P, 2n), Cl.cl(f, 0n)), K.g.c(S.Rwt{e0, P, f}, gt)), G.and.l(S.affine(e0), S.affine(f), K.g.a(S.Rwt{e0, P, f}, gt)))))
    case S.Min{+a, +b}:
      %vl(a, False{}, bk, gb, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), K.g.c(S.Min{a, b}, gt))) : {$(EOUT "S.step.min($(ST 'S.erase(a)' "$EB"), _, $(ST 'S.erase(b)' "$EB"), S.erase(a), S.erase(b))") == $(RHSst 'S.Min{a, b}') : $MT}
      min.e($(ST 'S.erase(a)' "$EB"), $(ST a bk), $(VL a bk), $(ST 'S.erase(b)' "$EB"), $(ST b bk), a, b,
        st(a, bk, gb, K.g.i(a, G.and.l(Cl.cl(a, 0n), Cl.cl(b, 0n), K.g.c(S.Min{a, b}, gt)), G.and.l(S.affine(a), S.affine(b), K.g.a(S.Min{a, b}, gt)))),
        st(b, bk, gb, K.g.i(b, G.and.r(Cl.cl(a, 0n), Cl.cl(b, 0n), K.g.c(S.Min{a, b}, gt)), G.and.r(S.affine(a), S.affine(b), K.g.a(S.Min{a, b}, gt)))))
EOF
o "Ann Ref Ap Let Tup Rwt Min" '@P' '{==}'
U='S.next(False{}, S.erase.book(bk), S.erase(t))'
TN='S.next(False{}, bk, t)'
EV() { printf 'S.erase.out(S.eval(False{}, %s, %s, %s))' "$1" "$2" "$3"; }
cat <<EOF

# A run
# -----

def ng.e(v: Bool, s2: $MT, s1: $MT, +t: S.Tm, es: {$(EOUT s2) == $(EOUT s1) : $MT}) -> {S.erase(S.next.go(v, s2, S.erase(t))) == S.erase(S.next.go(v, s1, t)) : S.Tm}:
  match v s2 s1:
    case False{} Some{+u2} Some{+u1}:
      inj(S.erase(u2), S.erase(u1), es)
    case False{} Some{+u2} None{}:
      sn.no({S.erase(u2) == S.erase(t) : S.Tm}, S.erase(u2), es)
    case False{} None{} Some{+u1}:
      ns.no({S.erase(S.erase(t)) == S.erase(u1) : S.Tm}, S.erase(u1), es)
    case False{} None{} None{}:
      E.idem(t)
    case True{} y2 y1:
      E.idem(t)

# A good term's next term, and its erasure's in the erased book, agree
# once their dead parts are forgotten.
def nx(+bk: S.Book, +t: S.Tm, +gb: {K.gbk(bk) == True{} : Bool}, +gt: {K.good(t) == True{} : Bool}) -> {S.erase($U) == S.erase($TN) : S.Tm}:
  %vl(t, False{}, bk, gb, K.g.c(t, gt)) : {S.erase(S.next.go(_, $(ST 'S.erase(t)' "$EB"), S.erase(t))) == S.erase($TN) : S.Tm}
  ng.e($(VL t bk), $(ST 'S.erase(t)' "$EB"), $(ST t bk), t, st(t, bk, gb, gt))

def dn(v: Bool, +t: S.Tm) -> {$(EOUT 'S.done(v, S.erase(t))') == $(EOUT 'S.done(v, t)') : $MT}:
  match v:
    case True{}:
      sm(S.erase(S.erase(t)), S.erase(t), E.idem(t))
    case False{}:
      {==}

# The erased book is good, and its own erasure.
def good.e(+v: S.Tm, +g: {K.good(v) == True{} : Bool}) -> {K.good(S.erase(v)) == True{} : Bool}:
  K.g.i(S.erase(v), E.cl.e(v, 0n, K.g.c(v, g)), (%E.ae(v) : {_ == True{} : Bool}; K.g.a(v, g)))

def gb.e(bk: S.Book, +gb: {K.gbk(bk) == True{} : Bool}) -> {K.gbk(S.erase.book(bk)) == True{} : Bool}:
  match bk:
    case Nil{}:
      {==}
    case Con{S.Def{T, +v}, +r}:
      Us.and.i(K.good(S.erase(v)), K.gbk(S.erase.book(r)), good.e(v, G.and.l(K.good(v), K.gbk(r), gb)), gb.e(r, G.and.r(K.good(v), K.gbk(r), gb)))

def c.def(-a: S.Tm, -b: S.Tm, -x: List<&2, S.Def>, -y: List<&2, S.Def>, e: {a == b : S.Tm}, f: {x == y : List<&2, S.Def>}) -> {S.Def{S.Rfl{}, a} <> x == S.Def{S.Rfl{}, b} <> y : List<&2, S.Def>}:
  %e : {S.Def{S.Rfl{}, a} <> x == S.Def{S.Rfl{}, _} <> y : List<&2, S.Def>}
  %f : {S.Def{S.Rfl{}, a} <> x == S.Def{S.Rfl{}, a} <> _ : List<&2, S.Def>}
  {==}

def eb.idem(bk: S.Book) -> {S.erase.book(S.erase.book(bk)) == S.erase.book(bk) : List<&2, S.Def>}:
  match bk:
    case Nil{}:
      {==}
    case Con{S.Def{T, +v}, +r}:
      c.def(S.erase(S.erase(v)), S.erase(v), S.erase.book(S.erase.book(r)), S.erase.book(r), E.idem(v), eb.idem(r))

# A good term of a good book answers within n steps what its erasure
# answers in the erased book, their dead parts forgotten. After a step the
# erased book's term is the erasure of none: its run is taken up from its
# own erasure, which is this of the erased book, a step shorter.
def run(+n: Nat, +bk: S.Book, +t: S.Tm, +gb: {K.gbk(bk) == True{} : Bool}, +gt: {K.good(t) == True{} : Bool}) -> {$(EV n "$EB" 'S.erase(t)') == $(EV n bk t) : $MT}:
  match n:
    case 0n:
      %vl(t, False{}, bk, gb, K.g.c(t, gt)) : {$(EOUT 'S.done(_, S.erase(t))') == $(EOUT "S.done($(VL t bk), t)") : $MT}
      dn($(VL t bk), t)
    case 1n+m:
      Equal.trans($MT, $(EV m "$EB" "$U"), $(EV m "$EB" "S.erase($U)"), $(EV m bk "$TN"),
        Equal.sym($MT, $(EV m "$EB" "S.erase($U)"), $(EV m "$EB" "$U"),
          (%eb.idem(bk) : {$(EV m _ "S.erase($U)") == $(EV m "$EB" "$U") : $MT}; run(m, $EB, $U, gb.e(bk, gb), K.next.k($EB, S.erase(t), gb.e(bk, gb), good.e(t, gt))))),
        Equal.trans($MT, $(EV m "$EB" "S.erase($U)"), $(EV m "$EB" "S.erase($TN)"), $(EV m bk "$TN"),
          Equal.cong(S.Tm, $MT, z => $(EV m "$EB" z), S.erase($U), S.erase($TN), nx(bk, t, gb, gt)),
          run(m, bk, $TN, gb, K.next.k(bk, t, gb, gt))))

# The law erased, of a book whose bodies are closed and affine.
def erased(+n: Nat, +bk: S.Book, +k: Nat, +gb: {K.gbk(bk) == True{} : Bool}) -> {$(EV n bk 'S.Ref{k}') == $(EV n "$EB" 'S.Ref{k}') : $MT}:
  Equal.sym($MT, $(EV n "$EB" 'S.Ref{k}'), $(EV n bk 'S.Ref{k}'), run(n, bk, S.Ref{k}, gb, {==}))
EOF

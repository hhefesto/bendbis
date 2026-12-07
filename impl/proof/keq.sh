#!/usr/bin/env bash
# keq.sh: an authoring aid, not a proof. It prints impl/proof/KEq.bend:
# what the kernel's test of two terms being one text says. The nineteen
# cases of teq.ok take a chain of Bool.and apart the same way: that is
# written once here. What it prints is checked like any proof:
# bend impl/proof/KEq.bend --verdict.
set -euo pipefail

# pr I C0 C1 .. Ck: the proof that conjunct I of and(C0, and(C1, .. Ck)) is
# True, from e
pr() {
  local i="$1"; shift
  local -a c=("$@"); local k=$(( ${#c[@]} - 1 ))
  # chain j = and(c_j, chain j+1), chain k = c_k
  local -a ch; ch[$k]="${c[$k]}"
  local j
  for (( j = k - 1; j >= 0; j-- )); do ch[$j]="Bool.and(${c[$j]}, ${ch[$((j+1))]})"; done
  local p="e"
  for (( j = 0; j < i; j++ )); do p="G.and.r(${c[$j]}, ${ch[$((j+1))]}, $p)"; done
  if [ "$i" -lt "$k" ]; then p="G.and.l(${c[$i]}, ${ch[$((i+1))]}, $p)"; fi
  printf '%s' "$p"
}
tg() { printf 'Nat.is_eq(T.tag(b), %sn)' "$1"; }

cat <<'EOF'
import Base
import ../../Spec.bend as S
import ../Kernel.bend as Kn
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Walk.bend as W

# What the kernel's small tests say: two quantities, two lists of labels
# and two terms that test equal are equal (teq.ok), and the bodies of a
# book that tests closed are closed (cl.at).

# no False is True
def no(-X: Type, e: {False{} == True{} : Bool}) -> X:
  Empty.absurd(X, (%e : G.So(Bool.not(_)); Unit{}))

def qeq(a: S.Q, b: S.Q, e: {S.q.eq(a, b) == True{} : Bool}) -> {a == b : S.Q}:
  match a b:
    case S.Q0{} S.Q0{}:
      {==}
    case S.Q0{} S.Q1{}:
      no({S.Q0{} == S.Q1{} : S.Q}, e)
    case S.Q0{} S.Q2{}:
      no({S.Q0{} == S.Q2{} : S.Q}, e)
    case S.Q1{} S.Q0{}:
      no({S.Q1{} == S.Q0{} : S.Q}, e)
    case S.Q1{} S.Q1{}:
      {==}
    case S.Q1{} S.Q2{}:
      no({S.Q1{} == S.Q2{} : S.Q}, e)
    case S.Q2{} S.Q0{}:
      no({S.Q2{} == S.Q0{} : S.Q}, e)
    case S.Q2{} S.Q1{}:
      no({S.Q2{} == S.Q1{} : S.Q}, e)
    case S.Q2{} S.Q2{}:
      {==}

def e.cons(-x: Nat, -y: Nat, -r: List<&2, Nat>, -s: List<&2, Nat>, e: {x == y : Nat}, f: {r == s : List<&2, Nat>}) -> {x <> r == y <> s : List<&2, Nat>}:
  %e : {x <> r == _ <> s : List<&2, Nat>}
  %f : {x <> r == x <> _ : List<&2, Nat>}
  {==}

def nats.ok(+a: List<&2, Nat>, +b: List<&2, Nat>, +e: {Kn.nats.eq(a, b) == True{} : Bool}) -> {a == b : List<&2, Nat>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, s}:
      no({[] == y <> s : List<&2, Nat>}, e)
    case Con{x, r} Nil{}:
      no({x <> r == [] : List<&2, Nat>}, e)
    case Con{x, r} Con{y, s}:
      e.cons(x, y, r, s, N.eq.yes(x, y, G.and.l(Nat.is_eq(x, y), Kn.nats.eq(r, s), e)), nats.ok(r, s, G.and.r(Nat.is_eq(x, y), Kn.nats.eq(r, s), e)))

# A term from its parts, by the number of its form.
def mk(n: Nat, +X: S.Tm) -> S.Tm:
  match n:
    case 0n:
      S.Var{T.cn(X)}
    case 1n:
      S.Ref{T.cn(X)}
    case 2n:
      S.Ann{T.c1(X), T.c2(X)}
    case 3n:
      S.Let{T.cq(X), T.c1(X), T.c2(X)}
    case 4n:
      S.Typ{T.c1(X)}
    case 5n:
      S.Min{T.c1(X), T.c2(X)}
    case 6n:
      S.All{T.cq(X), T.c1(X), T.c2(X)}
    case 7n:
      S.Lam{T.cq(X), T.c1(X)}
    case 8n:
      S.Ap{T.cq(X), T.c1(X), T.c2(X)}
    case 9n:
      S.Sig{T.cq(X), T.c1(X), T.c2(X)}
    case 10n:
      S.Tup{T.cq(X), T.c1(X), T.c2(X)}
    case 11n:
      S.Prj{T.c1(X)}
    case 12n:
      S.Enu{Kn.ce(X)}
    case 13n:
      S.Lab{T.cn(X)}
    case 14n:
      S.Mat{T.cn(X), T.c1(X), T.c2(X)}
    case 15n:
      S.Efq{}
    case 16n:
      S.Eql{T.c1(X), T.c2(X), T.c3(X)}
    case 17n:
      S.Rfl{}
    case 18n:
      S.Rwt{T.c1(X), T.c2(X), T.c3(X)}
    case o:
      X

# A term is its parts, put together by its form:
def re(+X: S.Tm) -> {X == mk(T.tag(X), X) : S.Tm}:
  match X:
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

# so a term of form n is the form n of its parts.
def at(+X: S.Tm, -n: Nat, e: {T.tag(X) == n : Nat}) -> {X == mk(n, X) : S.Tm}:
  %e : {X == mk(_, X) : S.Tm}
  re(X)

def isf(+X: S.Tm, +n: Nat, e: {Nat.is_eq(T.tag(X), n) == True{} : Bool}) -> {X == mk(n, X) : S.Tm}:
  at(X, n, N.eq.yes(T.tag(X), n, e))

# a is m, and b is: so a is b
def fin(-a: S.Tm, -m: S.Tm, -b: S.Tm, e1: {a == m : S.Tm}, e2: {b == m : S.Tm}) -> {a == b : S.Tm}:
  Equal.trans(S.Tm, a, m, b, e1, Equal.sym(S.Tm, b, m, e2))

# equal parts, equal wholes: with a quantity, with a number
def e.q1(-F: S.Q -> S.Tm -> S.Tm, -q: S.Q, -p: S.Q, -a: S.Tm, -b: S.Tm, eq: {q == p : S.Q}, e: {a == b : S.Tm}) -> {F(q, a) == F(p, b) : S.Tm}:
  %eq : {F(q, a) == F(_, b) : S.Tm}
  %e : {F(q, a) == F(q, _) : S.Tm}
  {==}

def e.q2(-F: S.Q -> S.Tm -> S.Tm -> S.Tm, -q: S.Q, -p: S.Q, -a: S.Tm, -b: S.Tm, -c: S.Tm, -d: S.Tm, eq: {q == p : S.Q}, e: {a == b : S.Tm}, f: {c == d : S.Tm}) -> {F(q, a, c) == F(p, b, d) : S.Tm}:
  %eq : {F(q, a, c) == F(_, b, d) : S.Tm}
  %e : {F(q, a, c) == F(q, _, d) : S.Tm}
  %f : {F(q, a, c) == F(q, a, _) : S.Tm}
  {==}

def e.n2(-F: Nat -> S.Tm -> S.Tm -> S.Tm, -q: Nat, -p: Nat, -a: S.Tm, -b: S.Tm, -c: S.Tm, -d: S.Tm, eq: {q == p : Nat}, e: {a == b : S.Tm}, f: {c == d : S.Tm}) -> {F(q, a, c) == F(p, b, d) : S.Tm}:
  %eq : {F(q, a, c) == F(_, b, d) : S.Tm}
  %e : {F(q, a, c) == F(q, _, d) : S.Tm}
  %f : {F(q, a, c) == F(q, a, _) : S.Tm}
  {==}

# Two terms the kernel's test takes for one are one.
def teq.ok(+a: S.Tm, +b: S.Tm, +e: {Kn.teq(a, b) == True{} : Bool}) -> {a == b : S.Tm}:
  match a:
EOF

# number forms: Var, Ref, Lab
nf() { # name tag
  local c0; c0="$(tg "$2")"; local c1="Nat.is_eq(i, T.cn(b))"
  printf '    case S.%s{i}:\n' "$1"
  printf '      fin(S.%s{i}, S.%s{T.cn(b)}, b, Equal.cong(Nat, S.Tm, n => S.%s{n}, i, T.cn(b), N.eq.yes(i, T.cn(b), %s)), isf(b, %sn, %s))\n' "$1" "$1" "$1" "$(pr 1 "$c0" "$c1")" "$2" "$(pr 0 "$c0" "$c1")"
}
# one term: Typ, Prj
t1() {
  local c0; c0="$(tg "$2")"; local c1="Kn.teq(x, T.c1(b))"
  printf '    case S.%s{x}:\n' "$1"
  printf '      fin(S.%s{x}, S.%s{T.c1(b)}, b, T.e1(u => S.%s{u}, x, T.c1(b), teq.ok(x, T.c1(b), %s)), isf(b, %sn, %s))\n' "$1" "$1" "$1" "$(pr 1 "$c0" "$c1")" "$2" "$(pr 0 "$c0" "$c1")"
}
# two terms: Ann, Min
t2() {
  local c0; c0="$(tg "$2")"; local c1="Kn.teq(x, T.c1(b))" c2="Kn.teq(y, T.c2(b))"
  printf '    case S.%s{x, y}:\n' "$1"
  printf '      fin(S.%s{x, y}, S.%s{T.c1(b), T.c2(b)}, b, T.e2(u => w => S.%s{u, w}, x, T.c1(b), y, T.c2(b), teq.ok(x, T.c1(b), %s), teq.ok(y, T.c2(b), %s)), isf(b, %sn, %s))\n' "$1" "$1" "$1" "$(pr 1 "$c0" "$c1" "$c2")" "$(pr 2 "$c0" "$c1" "$c2")" "$2" "$(pr 0 "$c0" "$c1" "$c2")"
}
# three terms: Eql, Rwt
t3() {
  local c0; c0="$(tg "$2")"; local c1="Kn.teq(x, T.c1(b))" c2="Kn.teq(y, T.c2(b))" c3="Kn.teq(z, T.c3(b))"
  printf '    case S.%s{x, y, z}:\n' "$1"
  printf '      fin(S.%s{x, y, z}, S.%s{T.c1(b), T.c2(b), T.c3(b)}, b, T.e3(u => w => o => S.%s{u, w, o}, x, T.c1(b), y, T.c2(b), z, T.c3(b), teq.ok(x, T.c1(b), %s), teq.ok(y, T.c2(b), %s), teq.ok(z, T.c3(b), %s)), isf(b, %sn, %s))\n' "$1" "$1" "$1" "$(pr 1 "$c0" "$c1" "$c2" "$c3")" "$(pr 2 "$c0" "$c1" "$c2" "$c3")" "$(pr 3 "$c0" "$c1" "$c2" "$c3")" "$2" "$(pr 0 "$c0" "$c1" "$c2" "$c3")"
}
# a quantity and two terms: Let, All, Ap, Sig, Tup
q2() {
  local c0; c0="$(tg "$2")"; local c1="S.q.eq(q, T.cq(b))" c2="Kn.teq(x, T.c1(b))" c3="Kn.teq(y, T.c2(b))"
  printf '    case S.%s{q, x, y}:\n' "$1"
  printf '      fin(S.%s{q, x, y}, S.%s{T.cq(b), T.c1(b), T.c2(b)}, b, e.q2(p => u => w => S.%s{p, u, w}, q, T.cq(b), x, T.c1(b), y, T.c2(b), qeq(q, T.cq(b), %s), teq.ok(x, T.c1(b), %s), teq.ok(y, T.c2(b), %s)), isf(b, %sn, %s))\n' "$1" "$1" "$1" "$(pr 1 "$c0" "$c1" "$c2" "$c3")" "$(pr 2 "$c0" "$c1" "$c2" "$c3")" "$(pr 3 "$c0" "$c1" "$c2" "$c3")" "$2" "$(pr 0 "$c0" "$c1" "$c2" "$c3")"
}
# no part: Efq, Rfl
t0() {
  printf '    case S.%s{}:\n      fin(S.%s{}, S.%s{}, b, {==}, isf(b, %sn, e))\n' "$1" "$1" "$1" "$2"
}

nf Var 0
nf Ref 1
t2 Ann 2
q2 Let 3
t1 Typ 4
t2 Min 5
q2 All 6
# Lam: a quantity and one term
c0="$(tg 7)"; c1="S.q.eq(q, T.cq(b))"; c2="Kn.teq(x, T.c1(b))"
printf '    case S.Lam{q, x}:\n      fin(S.Lam{q, x}, S.Lam{T.cq(b), T.c1(b)}, b, e.q1(p => u => S.Lam{p, u}, q, T.cq(b), x, T.c1(b), qeq(q, T.cq(b), %s), teq.ok(x, T.c1(b), %s)), isf(b, 7n, %s))\n' "$(pr 1 "$c0" "$c1" "$c2")" "$(pr 2 "$c0" "$c1" "$c2")" "$(pr 0 "$c0" "$c1" "$c2")"
q2 Ap 8
q2 Sig 9
q2 Tup 10
t1 Prj 11
# Enu: a list of labels
c0="$(tg 12)"; c1="Kn.nats.eq(ks, Kn.ce(b))"
printf '    case S.Enu{ks}:\n      fin(S.Enu{ks}, S.Enu{Kn.ce(b)}, b, Equal.cong(List<&2, Nat>, S.Tm, z => S.Enu{z}, ks, Kn.ce(b), nats.ok(ks, Kn.ce(b), %s)), isf(b, 12n, %s))\n' "$(pr 1 "$c0" "$c1")" "$(pr 0 "$c0" "$c1")"
nf Lab 13
# Mat: a number and two terms
c0="$(tg 14)"; c1="Nat.is_eq(k, T.cn(b))"; c2="Kn.teq(x, T.c1(b))"; c3="Kn.teq(y, T.c2(b))"
printf '    case S.Mat{k, x, y}:\n      fin(S.Mat{k, x, y}, S.Mat{T.cn(b), T.c1(b), T.c2(b)}, b, e.n2(n => u => w => S.Mat{n, u, w}, k, T.cn(b), x, T.c1(b), y, T.c2(b), N.eq.yes(k, T.cn(b), %s), teq.ok(x, T.c1(b), %s), teq.ok(y, T.c2(b), %s)), isf(b, 14n, %s))\n' "$(pr 1 "$c0" "$c1" "$c2" "$c3")" "$(pr 2 "$c0" "$c1" "$c2" "$c3")" "$(pr 3 "$c0" "$c1" "$c2" "$c3")" "$(pr 0 "$c0" "$c1" "$c2" "$c3")"
t0 Efq 15
t3 Eql 16
t0 Rfl 17
t3 Rwt 18

cat <<'EOF'

# A book the kernel's test takes for closed: each body is closed.
def Cl(v: S.Tm) -> Type:
  {S.shift(v, 0n, 1n) == v : S.Tm}

def cl.at(bk: S.Book, k: Nat, -A: S.Tm, -v: S.Tm, +e: {Kn.closed(bk) == True{} : Bool}, at: {List.get(&2, S.Def, bk, k) == Some{S.Def{A, v}} : Maybe<&2, S.Def>}) -> {S.shift(v, 0n, 1n) == v : S.Tm}:
  match bk k:
    case Nil{} j:
      Empty.absurd({S.shift(v, 0n, 1n) == v : S.Tm}, (%at : W.NoDef(_); Unit{}))
    case Con{S.Def{A2, +v2}, r} 0n:
      %Equal.cong(Maybe<&2, S.Def>, S.Tm, m => W.dbo(W.und(m)), Some{S.Def{A2, v2}}, Some{S.Def{A, v}}, at) : Cl(_)
      teq.ok(S.shift(v2, 0n, 1n), v2, G.and.l(Kn.teq(S.shift(v2, 0n, 1n), v2), Kn.closed(r), e))
    case Con{S.Def{A2, +v2}, r} 1n+p:
      cl.at(r, p, A, v, G.and.r(Kn.teq(S.shift(v2, 0n, 1n), v2), Kn.closed(r), e), at)
EOF

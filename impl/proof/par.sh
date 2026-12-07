#!/usr/bin/env bash
# par.sh: an authoring aid, not a proof. It prints impl/proof/ParSub.bend:
# that a step stays a step under a shift (ps) and under a substitution
# (psub). The two proofs go through Par's twenty-eight rules the same way,
# so each rule is written once here, over three texts: what the map does
# to the step's first term (FS), to its second (FT), and the proof's call
# of itself (RC), each at a depth of 0, 1 or 2 binders. What it prints is
# checked like any proof: bend impl/proof/ParSub.bend --verdict.
set -euo pipefail

# the meet lemma, for one map F: F(X) is "$FA X $FB"
qm() { # name extra-params
  local n="$1" xp="$2"
  F() { printf '%s%s%s' "$FA" "$1" "$FB"; }
  cat <<EOF
def qm.$n(-bk: S.Book, +x: S.Tm, +y: S.Tm, +c: S.Tm, +d: S.Tm, $xp, vc: Q.QV<c>, vd: Q.QV<d>, px: S.Par<bk, x, $(F c)>, py: S.Par<bk, y, $(F d)>) -> S.Par<bk, S.Min{x, y}, $(F 'S.qmin(c, d)')>:
  match vc vd:
    case Q.QV.q2{+kc} v:
      %kc : S.Par<bk, S.Min{x, y}, $(F 'S.qmin(_, d)')>
      %Q.q2l(d) : S.Par<bk, S.Min{x, y}, $(F _)>
      S.Par.meet{x, $(F c), y, $(F d), px, py, {==}, (%kc : {$(F d) == S.qmin($(F _), $(F d)) : S.Tm}; Q.q2l($(F d)))}
    case Q.QV.q0{+kc} v:
      %kc : S.Par<bk, S.Min{x, y}, $(F 'S.qmin(_, d)')>
      %Q.q0l(d) : S.Par<bk, S.Min{x, y}, $(F _)>
      S.Par.meet{x, $(F c), y, $(F d), px, py, {==}, (%kc : {S.Lab{0n} == S.qmin($(F _), $(F d)) : S.Tm}; Q.q0l($(F d)))}
    case Q.QV.q1{+kc} Q.QV.q2{+kd}:
      %kc : S.Par<bk, S.Min{x, y}, $(F 'S.qmin(_, d)')>
      %kd : S.Par<bk, S.Min{x, y}, $(F 'S.qmin(S.Lab{1n}, _)')>
      S.Par.meet{x, $(F c), y, $(F d), px, py, {==}, (%kc : {S.Lab{1n} == S.qmin($(F _), $(F d)) : S.Tm}; %kd : {S.Lab{1n} == S.qmin(S.Lab{1n}, $(F _)) : S.Tm}; {==})}
    case Q.QV.q1{+kc} Q.QV.q0{+kd}:
      %kc : S.Par<bk, S.Min{x, y}, $(F 'S.qmin(_, d)')>
      %kd : S.Par<bk, S.Min{x, y}, $(F 'S.qmin(S.Lab{1n}, _)')>
      S.Par.meet{x, $(F c), y, $(F d), px, py, {==}, (%kc : {S.Lab{0n} == S.qmin($(F _), $(F d)) : S.Tm}; %kd : {S.Lab{0n} == S.qmin(S.Lab{1n}, $(F _)) : S.Tm}; {==})}
    case Q.QV.q1{+kc} Q.QV.q1{+kd}:
      %kc : S.Par<bk, S.Min{x, y}, $(F 'S.qmin(_, d)')>
      %kd : S.Par<bk, S.Min{x, y}, $(F 'S.qmin(S.Lab{1n}, _)')>
      S.Par.meet{x, $(F c), y, $(F d), px, py, {==}, (%kc : {S.Lab{1n} == S.qmin($(F _), $(F d)) : S.Tm}; %kd : {S.Lab{1n} == S.qmin(S.Lab{1n}, $(F _)) : S.Tm}; {==})}
    case Q.QV.q1{+kc} Q.QV.no{nd}:
      %kc : S.Par<bk, S.Min{x, y}, $(F 'S.qmin(_, d)')>
      %nd : S.Par<bk, S.Min{x, y}, $(F 'S.qmin.go(Some{S.Q1{}}, _, S.Lab{1n}, d)')>
      S.Par.min{x, $(F c), y, $(F d), px, py, {==}, (%kc : {S.Min{S.Lab{1n}, $(F d)} == S.Min{$(F _), $(F d)} : S.Tm}; {==})}
    case Q.QV.no{nc} Q.QV.q2{+kd}:
      %kd : S.Par<bk, S.Min{x, y}, $(F 'S.qmin(c, _)')>
      %nc : S.Par<bk, S.Min{x, y}, $(F 'S.qmin.go(_, Some{S.Q2{}}, c, S.Lab{2n})')>
      S.Par.meet{x, $(F c), y, $(F d), px, py, {==}, (%kd : {$(F c) == S.qmin($(F c), $(F _)) : S.Tm}; Q.q2r($(F c)))}
    case Q.QV.no{nc} Q.QV.q0{+kd}:
      %kd : S.Par<bk, S.Min{x, y}, $(F 'S.qmin(c, _)')>
      %nc : S.Par<bk, S.Min{x, y}, $(F 'S.qmin.go(_, Some{S.Q0{}}, c, S.Lab{0n})')>
      S.Par.meet{x, $(F c), y, $(F d), px, py, {==}, (%kd : {S.Lab{0n} == S.qmin($(F c), $(F _)) : S.Tm}; Q.q0r($(F c)))}
    case Q.QV.no{nc} Q.QV.q1{+kd}:
      %kd : S.Par<bk, S.Min{x, y}, $(F 'S.qmin(c, _)')>
      %nc : S.Par<bk, S.Min{x, y}, $(F 'S.qmin.go(_, Some{S.Q1{}}, c, S.Lab{1n})')>
      S.Par.min{x, $(F c), y, $(F d), px, py, {==}, (%kd : {S.Min{$(F c), S.Lab{1n}} == S.Min{$(F c), $(F _)} : S.Tm}; {==})}
    case Q.QV.no{nc} Q.QV.no{nd}:
      %nc : S.Par<bk, S.Min{x, y}, $(F 'S.qmin.go(_, S.q.of(d), c, d)')>
      %nd : S.Par<bk, S.Min{x, y}, $(F 'S.qmin.go(None{}, _, c, d)')>
      S.Par.min{x, $(F c), y, $(F d), px, py, {==}, {==}}

EOF
}

# the twenty-eight rules. FS, FT, RC, VAR, CLOSED, INST, QM are the caller's.
rules() {
  local M="mv(bk, w => $(FS w 0), w => $(FT w 0), t,"
  cat <<EOF
  match st:
    case S.Par.var{i, et, eu}:
      $M S.Var{i}, u, S.Var{i}, et, eu, $(VAR i))
    case S.Par.ref{k, et, eu}:
      $M S.Ref{k}, u, S.Ref{k}, et, eu, S.Par.ref{k, {==}, {==}})
    case S.Par.ann{x, y, A, U, px, pT, et, eu}:
      $M S.Ann{x, A}, u, S.Ann{y, U}, et, eu,
        S.Par.ann{$(FS x 0), $(FT y 0), $(FS A 0), $(FT U 0), $(RC x y px 0), $(RC A U pT 0), {==}, {==}})
    case S.Par.let{q, v, w, f, g, pv, pf, et, eu}:
      $M S.Let{q, v, f}, u, S.Let{q, w, g}, et, eu,
        S.Par.let{q, $(FS v 0), $(FT w 0), $(FS f 1), $(FT g 1), $(RC v w pv 0), $(RC f g pf 1), {==}, {==}})
    case S.Par.typ{q, r, pq, et, eu}:
      $M S.Typ{q}, u, S.Typ{r}, et, eu,
        S.Par.typ{$(FS q 0), $(FT r 0), $(RC q r pq 0), {==}, {==}})
    case S.Par.min{a, c, b, d, pa, pb, et, eu}:
      $M S.Min{a, b}, u, S.Min{c, d}, et, eu,
        S.Par.min{$(FS a 0), $(FT c 0), $(FS b 0), $(FT d 0), $(RC a c pa 0), $(RC b d pb 0), {==}, {==}})
    case S.Par.all{q, A, C, B, D, pA, pB, et, eu}:
      $M S.All{q, A, B}, u, S.All{q, C, D}, et, eu,
        S.Par.all{q, $(FS A 0), $(FT C 0), $(FS B 1), $(FT D 1), $(RC A C pA 0), $(RC B D pB 1), {==}, {==}})
    case S.Par.lam{q, r, f, g, pf, ok, et, eu}:
      $M S.Lam{q, f}, u, S.Lam{r, g}, et, eu,
        S.Par.lam{q, r, $(FS f 1), $(FT g 1), $(RC f g pf 1), ok, {==}, {==}})
    case S.Par.ap{q, f, g, x, y, pf, px, et, eu}:
      $M S.Ap{q, f, x}, u, S.Ap{q, g, y}, et, eu,
        S.Par.ap{q, $(FS f 0), $(FT g 0), $(FS x 0), $(FT y 0), $(RC f g pf 0), $(RC x y px 0), {==}, {==}})
    case S.Par.sig{q, A, C, B, D, pA, pB, et, eu}:
      $M S.Sig{q, A, B}, u, S.Sig{q, C, D}, et, eu,
        S.Par.sig{q, $(FS A 0), $(FT C 0), $(FS B 1), $(FT D 1), $(RC A C pA 0), $(RC B D pB 1), {==}, {==}})
    case S.Par.tup{q, a, c, b, d, pa, pb, et, eu}:
      $M S.Tup{q, a, b}, u, S.Tup{q, c, d}, et, eu,
        S.Par.tup{q, $(FS a 0), $(FT c 0), $(FS b 0), $(FT d 0), $(RC a c pa 0), $(RC b d pb 0), {==}, {==}})
    case S.Par.prj{h, g, ph, et, eu}:
      $M S.Prj{h}, u, S.Prj{g}, et, eu,
        S.Par.prj{$(FS h 0), $(FT g 0), $(RC h g ph 0), {==}, {==}})
    case S.Par.enu{ks, et, eu}:
      $M S.Enu{ks}, u, S.Enu{ks}, et, eu, S.Par.enu{ks, {==}, {==}})
    case S.Par.lab{k, et, eu}:
      $M S.Lab{k}, u, S.Lab{k}, et, eu, S.Par.lab{k, {==}, {==}})
    case S.Par.mat{k, h, g, m, o, ph, pm, et, eu}:
      $M S.Mat{k, h, m}, u, S.Mat{k, g, o}, et, eu,
        S.Par.mat{k, $(FS h 0), $(FT g 0), $(FS m 0), $(FT o 0), $(RC h g ph 0), $(RC m o pm 0), {==}, {==}})
    case S.Par.efq{et, eu}:
      $M S.Efq{}, u, S.Efq{}, et, eu, S.Par.efq{{==}, {==}})
    case S.Par.eql{a, c, b, d, A, U, pa, pb, pT, et, eu}:
      $M S.Eql{a, b, A}, u, S.Eql{c, d, U}, et, eu,
        S.Par.eql{$(FS a 0), $(FT c 0), $(FS b 0), $(FT d 0), $(FS A 0), $(FT U 0), $(RC a c pa 0), $(RC b d pb 0), $(RC A U pT 0), {==}, {==}})
    case S.Par.rfl{et, eu}:
      $M S.Rfl{}, u, S.Rfl{}, et, eu, S.Par.rfl{{==}, {==}})
    case S.Par.rwt{e, d, P, R, f, g, pe, pP, pf, et, eu}:
      $M S.Rwt{e, P, f}, u, S.Rwt{d, R, g}, et, eu,
        S.Par.rwt{$(FS e 0), $(FT d 0), $(FS P 2), $(FT R 2), $(FS f 0), $(FT g 0), $(RC e d pe 0), $(RC P R pP 2), $(RC f g pf 0), {==}, {==}})
    case S.Par.delta{k, A, +v, at, +closed, et, eu}:
      $M S.Ref{k}, u, v, et, eu,
        S.Par.delta{k, A, v, at, closed, {==}, $(CLOSED v closed)})
    case S.Par.unann{x, y, A, px, et, eu}:
      $M S.Ann{x, A}, u, y, et, eu,
        S.Par.unann{$(FS x 0), $(FT y 0), $(FS A 0), $(RC x y px 0), {==}, {==}})
    case S.Par.unlet{q, v, +w, f, +g, pv, pf, et, eu}:
      $M S.Let{q, v, f}, u, S.inst(g, w), et, eu,
        S.Par.unlet{q, $(FS v 0), $(FT w 0), $(FS f 1), $(FT g 1), $(RC v w pv 0), $(RC f g pf 1), {==}, $(INST g w)})
    case S.Par.beta{q, r, f, +g, x, +y, pf, px, et, eu}:
      $M S.Ap{q, S.Lam{r, f}, x}, u, S.inst(g, y), et, eu,
        S.Par.beta{q, r, $(FS f 1), $(FT g 1), $(FS x 0), $(FT y 0), $(RC f g pf 1), $(RC x y px 0), {==}, $(INST g y)})
    case S.Par.split{q, r, h, g, a, c, b, d, ph, pa, pb, et, eu}:
      $M S.Ap{q, S.Prj{h}, S.Tup{r, a, b}}, u, S.Ap{q, S.Ap{S.q.fld(r, q), g, c}, d}, et, eu,
        S.Par.split{q, r, $(FS h 0), $(FT g 0), $(FS a 0), $(FT c 0), $(FS b 0), $(FT d 0), $(RC h g ph 0), $(RC a c pa 0), $(RC b d pb 0), {==}, {==}})
    case S.Par.hit{q, k, h, g, m, ph, et, eu}:
      $M S.Ap{q, S.Mat{k, h, m}, S.Lab{k}}, u, g, et, eu,
        S.Par.hit{q, k, $(FS h 0), $(FT g 0), $(FS m 0), $(RC h g ph 0), {==}, {==}})
    case S.Par.miss{q, j, k, h, m, o, ne, pm, et, eu}:
      $M S.Ap{q, S.Mat{k, h, m}, S.Lab{j}}, u, S.Ap{q, o, S.Lab{j}}, et, eu,
        S.Par.miss{q, j, k, $(FS h 0), $(FS m 0), $(FT o 0), ne, $(RC m o pm 0), {==}, {==}})
    case S.Par.cast{P, f, g, pf, et, eu}:
      $M S.Rwt{S.Rfl{}, P, f}, u, g, et, eu,
        S.Par.cast{$(FS P 2), $(FS f 0), $(FT g 0), $(RC f g pf 0), {==}, {==}})
    case S.Par.meet{a, +c, b, +d, pa, pb, et, eu}:
      $M S.Min{a, b}, u, S.qmin(c, d), et, eu,
        $(QM a b c d pa pb))
EOF
}

cat <<'EOF'
import Base
import ../../Spec.bend as S
import ./Tm.bend as T
import ./Par.bend as P
import ./Inv.bend as V
import ./Qmin.bend as Q
import ./Inst.bend as I

# A step stays a step under a shift and under a substitution, and so
# under an instantiation. (Printed by impl/proof/par.sh, which says how.)

def mv(-bk: S.Book, -F: S.Tm -> S.Tm, -G: S.Tm -> S.Tm, -t: S.Tm, -t2: S.Tm, -u: S.Tm, -u2: S.Tm, et: {t == t2 : S.Tm}, eu: {u == u2 : S.Tm}, p: S.Par<bk, F(t2), G(u2)>) -> S.Par<bk, F(t), G(u)>:
  V.mv(bk, F, G, t, t2, u, u2, et, eu, p)

# Under a shift
# -------------

EOF
dpx() { case "$1" in 0) printf 'dp';; 1) printf '1n+dp';; 2) printf '1n+1n+dp';; esac; }
FA='S.shift('; FB=', dp, 1n)'; qm shift '+dp: Nat'
FS() { printf 'S.shift(%s, %s, 1n)' "$1" "$(dpx "$2")"; }
FT() { FS "$@"; }
RC() { printf 'ps(bk, %s, %s, %s, %s)' "$1" "$2" "$3" "$(dpx "$4")"; }
VAR() { printf 'P.refl(bk, S.shift(S.Var{%s}, dp, 1n))' "$1"; }
CLOSED() { printf 'I.closed.shift(%s, dp, %s)' "$1" "$2"; }
INST() { printf 'I.shift.inst(%s, %s, dp)' "$1" "$2"; }
QM() { printf 'qm.shift(bk, %s, %s, %s, %s, dp, Q.qv(%s), Q.qv(%s), %s, %s)' "$(FS "$1" 0)" "$(FS "$2" 0)" "$3" "$4" "$3" "$4" "$(RC "$1" "$3" "$5" 0)" "$(RC "$2" "$4" "$6" 0)"; }
echo 'def ps(-bk: S.Book, -t: S.Tm, -u: S.Tm, st: S.Par<bk, t, u>, +dp: Nat) -> S.Par<bk, S.shift(t, dp, 1n), S.shift(u, dp, 1n)>:'
rules

cat <<'EOF'

# Under a substitution
# --------------------

# Two lists of terms, each term of the first a step from its like in the
# second.
type ParL<-bk: S.Book, -ts: List<&2, S.Tm>, -us: List<&2, S.Tm>> is Data:
  ParL.nil{et: {ts == [] : List<&2, S.Tm>}, eu: {us == [] : List<&2, S.Tm>}}
  ParL.con{t: S.Tm, u: S.Tm, r: List<&2, S.Tm>, v: List<&2, S.Tm>, p: S.Par<bk, t, u>, ps: ParL<bk, r, v>, et: {ts == t <> r : List<&2, S.Tm>}, eu: {us == u <> v : List<&2, S.Tm>}}

def mvl(-bk: S.Book, -F: List<&2, S.Tm> -> S.Tm, -ts: List<&2, S.Tm>, -ts2: List<&2, S.Tm>, -us: List<&2, S.Tm>, -us2: List<&2, S.Tm>, et: {ts == ts2 : List<&2, S.Tm>}, eu: {us == us2 : List<&2, S.Tm>}, p: S.Par<bk, F(ts2), F(us2)>) -> S.Par<bk, F(ts), F(us)>:
  %Equal.sym(List<&2, S.Tm>, ts, ts2, et) : S.Par<bk, F(_), F(us)>
  %Equal.sym(List<&2, S.Tm>, us, us2, eu) : S.Par<bk, F(ts2), F(_)>
  p

# so are their terms at i,
def at(-bk: S.Book, -ts: List<&2, S.Tm>, -us: List<&2, S.Tm>, pl: ParL<bk, ts, us>, +i: Nat, +n: Nat) -> S.Par<bk, S.sb.at(ts, i, n), S.sb.at(us, i, n)>:
  match pl i:
    case ParL.nil{et, eu} j:
      mvl(bk, w => S.sb.at(w, j, n), ts, [], us, [], et, eu, S.Par.var{Nat.add(j, n), {==}, {==}})
    case ParL.con{x, y, r, v, p, rest, et, eu} 0n:
      mvl(bk, w => S.sb.at(w, 0n, n), ts, x <> r, us, y <> v, et, eu, p)
    case ParL.con{x, y, r, v, p, rest, et, eu} 1n+j:
      mvl(bk, w => S.sb.at(w, 1n+j, n), ts, x <> r, us, y <> v, et, eu, at(bk, r, v, rest, j, n))

# and the lists under a binder.
def lift(-bk: S.Book, -ts: List<&2, S.Tm>, -us: List<&2, S.Tm>, pl: ParL<bk, ts, us>) -> ParL<bk, S.sb.lift(ts), S.sb.lift(us)>:
  match pl:
    case ParL.nil{et, eu}:
      ParL.nil{Equal.cong(List<&2, S.Tm>, List<&2, S.Tm>, w => S.sb.lift(w), ts, [], et), Equal.cong(List<&2, S.Tm>, List<&2, S.Tm>, w => S.sb.lift(w), us, [], eu)}
    case ParL.con{x, y, r, v, p, rest, et, eu}:
      ParL.con{S.shift(x, 0n, 1n), S.shift(y, 0n, 1n), S.sb.lift(r), S.sb.lift(v), ps(bk, x, y, p, 0n), lift(bk, r, v, rest),
        Equal.cong(List<&2, S.Tm>, List<&2, S.Tm>, w => S.sb.lift(w), ts, x <> r, et), Equal.cong(List<&2, S.Tm>, List<&2, S.Tm>, w => S.sb.lift(w), us, y <> v, eu)}

def up(-bk: S.Book, ts: List<&2, S.Tm>, us: List<&2, S.Tm>, pl: ParL<bk, ts, us>) -> ParL<bk, S.Var{0n} <> S.sb.lift(ts), S.Var{0n} <> S.sb.lift(us)>:
  ParL.con{S.Var{0n}, S.Var{0n}, S.sb.lift(ts), S.sb.lift(us), S.Par.var{0n, {==}, {==}}, lift(bk, ts, us, pl), {==}, {==}}

EOF
tsx() { case "$2" in 0) printf '%s' "$1";; 1) printf 'S.Var{0n} <> S.sb.lift(%s)' "$1";; 2) printf 'S.Var{0n} <> S.sb.lift(S.Var{0n} <> S.sb.lift(%s))' "$1";; esac; }
nx() { case "$1" in 0) printf 'n';; 1) printf '1n+n';; 2) printf '1n+1n+n';; esac; }
plx() { case "$1" in 0) printf 'pl';; 1) printf 'up(bk, ts, us, pl)';; 2) printf 'up(bk, %s, %s, up(bk, ts, us, pl))' "$(tsx ts 1)" "$(tsx us 1)";; esac; }
FA='S.sub('; FB=', S.Sb{us, n})'; qm sub '+us: List<&2, S.Tm>, +n: Nat'
FS() { printf 'S.sub(%s, S.Sb{%s, %s})' "$1" "$(tsx ts "$2")" "$(nx "$2")"; }
FT() { printf 'S.sub(%s, S.Sb{%s, %s})' "$1" "$(tsx us "$2")" "$(nx "$2")"; }
RC() { printf 'psub(bk, %s, %s, %s, %s, %s, %s, %s)' "$1" "$2" "$3" "$(tsx ts "$4")" "$(tsx us "$4")" "$(nx "$4")" "$(plx "$4")"; }
VAR() { printf 'at(bk, ts, us, pl, %s, n)' "$1"; }
CLOSED() { printf 'I.closed.sub(%s, S.Sb{us, n}, %s)' "$1" "$2"; }
INST() { printf 'I.inst.sub(%s, %s, S.Sb{us, n})' "$1" "$2"; }
QM() { printf 'qm.sub(bk, %s, %s, %s, %s, us, n, Q.qv(%s), Q.qv(%s), %s, %s)' "$(FS "$1" 0)" "$(FS "$2" 0)" "$3" "$4" "$3" "$4" "$(RC "$1" "$3" "$5" 0)" "$(RC "$2" "$4" "$6" 0)"; }
echo 'def psub(-bk: S.Book, -t: S.Tm, -u: S.Tm, st: S.Par<bk, t, u>, +ts: List<&2, S.Tm>, +us: List<&2, S.Tm>, +n: Nat, +pl: ParL<bk, ts, us>) -> S.Par<bk, S.sub(t, S.Sb{ts, n}), S.sub(u, S.Sb{us, n})>:'
rules

cat <<'EOF'

# So a step in a body and a step in what is put for its variable are a
# step of the instantiation.
def inst(-bk: S.Book, -f: S.Tm, -g: S.Tm, +v: S.Tm, +w: S.Tm, pf: S.Par<bk, f, g>, pv: S.Par<bk, v, w>) -> S.Par<bk, S.inst(f, v), S.inst(g, w)>:
  psub(bk, f, g, pf, [v], [w], 0n, ParL.con{v, w, [], [], pv, ParL.nil{{==}, {==}}, {==}, {==}})
EOF

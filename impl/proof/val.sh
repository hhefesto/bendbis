#!/usr/bin/env bash
# val.sh: an authoring aid, not a proof. It prints impl/proof/Val.bend: a
# value does not step. The walk of a case tree, a value and the
# evaluator's step match on terms, and most forms of a term fall to one
# last case; a proof must name each: those are written once here. What it
# prints is checked like any proof: bend impl/proof/Val.bend --verdict.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
o() {
  local skip=" $1 " pat="$2" body="$3" n f
  while read -r n f; do
    case "$skip" in *" $n "*) continue ;; esac
    printf '    case %s:\n      %s\n' "${pat//@/$f}" "${body//@/$f}"
  done < "$here/forms.txt"
}
NEED='S.w.need'
cat <<'EOF'
import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Closed.bend as Cl
import ./KEq.bend as E

# A value does not step (val.stop), and a function on an argument is a
# value only where the function is (val.fn). Of any term of any book: no
# typing is asked. Both rest on the walk of a case tree: one that needs
# more arguments needed more before its last (need.cut).

def no2(-X: Type, e: {True{} == False{} : Bool}) -> X:
  E.no(X, Equal.sym(Bool, True{}, False{}, e))

# Arguments, and one more after them.
def snoc(xs: List<&2, S.Arg>, ex: S.Arg) -> List<&2, S.Arg>:
  match xs:
    case Nil{}:
      [ex]
    case Con{x, r}:
      x <> snoc(r, ex)

def need.if(c: Bool, -w1: S.W, -w2: S.W, hn: {S.w.need(S.w.if(c, w1)) == True{} : Bool}, k: {S.w.need(w1) == True{} : Bool} -> {S.w.need(w2) == True{} : Bool}) -> {S.w.need(S.w.if(c, w2)) == True{} : Bool}:
  match c:
    case True{}:
      k(hn)
    case False{}:
      hn

def need.pick(c: Bool, -a1: S.W, -b1: S.W, -a2: S.W, -b2: S.W, hn: {S.w.need(S.w.pick(c, a1, b1)) == True{} : Bool}, ka: {S.w.need(a1) == True{} : Bool} -> {S.w.need(a2) == True{} : Bool}, kb: {S.w.need(b1) == True{} : Bool} -> {S.w.need(b2) == True{} : Bool}) -> {S.w.need(S.w.pick(c, a2, b2)) == True{} : Bool}:
  match c:
    case True{}:
      ka(hn)
    case False{}:
      kb(hn)

# A walk that needs more arguments after one more needed more before it.
def need.cut(+t: S.Tm, +e: List<&2, S.Tm>, +xs: List<&2, S.Arg>, -ex: S.Arg, hn: {S.w.need(S.walk(t, e, snoc(xs, ex))) == True{} : Bool}) -> {S.w.need(S.walk(t, e, xs)) == True{} : Bool}:
  match t xs:
    case S.Lam{p, f} Nil{}:
      {==}
    case S.Lam{p, f} Con{S.Arg{q, x}, r}:
      need.if(Bool.and(S.same(S.q.live(p), S.q.live(q)), Bool.or(Bool.not(S.q.eq(p, S.Q2{})), S.data(x))), S.walk(f, x <> e, snoc(r, ex)), S.walk(f, x <> e, r), hn,
        h2 => need.cut(f, x <> e, r, ex, h2))
    case S.Prj{h} Nil{}:
      {==}
    case S.Prj{h} Con{S.Arg{q, S.Tup{r, a, b}}, s}:
      need.if(S.q.live(q), S.walk(h, e, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> snoc(s, ex)), S.walk(h, e, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> s), hn,
        h2 => need.cut(h, e, S.Arg{S.q.fld(r, q), a} <> S.Arg{q, b} <> s, ex, h2))
EOF
o "Tup" 'S.Prj{h} Con{S.Arg{q, @}, s}' 'hn'
cat <<'EOF'
    case S.Mat{k, h, m} Nil{}:
      {==}
    case S.Mat{k, h, m} Con{S.Arg{q, S.Lab{j}}, s}:
      need.if(S.q.live(q), S.w.pick(Nat.is_eq(j, k), S.walk(h, e, snoc(s, ex)), S.walk(m, e, S.Arg{q, S.Lab{j}} <> snoc(s, ex))), S.w.pick(Nat.is_eq(j, k), S.walk(h, e, s), S.walk(m, e, S.Arg{q, S.Lab{j}} <> s)), hn,
        h2 => need.pick(Nat.is_eq(j, k), S.walk(h, e, snoc(s, ex)), S.walk(m, e, S.Arg{q, S.Lab{j}} <> snoc(s, ex)), S.walk(h, e, s), S.walk(m, e, S.Arg{q, S.Lab{j}} <> s), h2,
          h3 => need.cut(h, e, s, ex, h3),
          h3 => need.cut(m, e, S.Arg{q, S.Lab{j}} <> s, ex, h3)))
EOF
o "Lab" 'S.Mat{k, h, m} Con{S.Arg{q, @}, s}' 'hn'
cat <<'EOF'
    case S.Efq{} Nil{}:
      {==}
    case S.Efq{} Con{S.Arg{q, x}, s}:
      hn
    case S.Ap{q, f, S.Var{v}} s:
      need.pick(S.takes(S.head(f)), S.walk(f, e, S.Arg{q, S.sb.at(e, v, 0n)} <> snoc(s, ex)), S.Leaf{S.spine(snoc(s, ex), S.sub(S.Ap{q, f, S.Var{v}}, S.Sb{e, 0n}))}, S.walk(f, e, S.Arg{q, S.sb.at(e, v, 0n)} <> s), S.Leaf{S.spine(s, S.sub(S.Ap{q, f, S.Var{v}}, S.Sb{e, 0n}))}, hn,
        h2 => need.cut(f, e, S.Arg{q, S.sb.at(e, v, 0n)} <> s, ex, h2),
        h2 => h2)
EOF
o "Var" 'S.Ap{q, f, @} s' 'hn'
o "Lam Ap Prj Mat Efq" '@ s' 'hn'
cat <<'EOF'

# The arguments of a call, with one more after them.
def args.snoc(t: S.Tm, ys: List<&2, S.Arg>, -ex: S.Arg) -> {S.args(t, snoc(ys, ex)) == snoc(S.args(t, ys), ex) : List<&2, S.Arg>}:
  match t:
    case S.Ap{q, f, x}:
      args.snoc(f, S.Arg{q, x} <> ys, ex)
EOF
o "Ap" '@' '{==}'
cat <<'EOF'

def call.go.cut(d: Maybe<&2, S.Def>, +xs: List<&2, S.Arg>, -ex: S.Arg, hn: {S.w.need(S.call.go(d, snoc(xs, ex))) == True{} : Bool}) -> {S.w.need(S.call.go(d, xs)) == True{} : Bool}:
  match d:
    case None{}:
      hn
    case Some{S.Def{a, v}}:
      need.cut(v, [], xs, ex, hn)

def call.at.cut(+bk: S.Book, t: S.Tm, +xs: List<&2, S.Arg>, -ex: S.Arg, hn: {S.w.need(S.call.at(t, bk, snoc(xs, ex))) == True{} : Bool}) -> {S.w.need(S.call.at(t, bk, xs)) == True{} : Bool}:
  match t:
    case S.Ref{r}:
      call.go.cut(List.get(&2, S.Def, bk, r), xs, ex, hn)
EOF
o "Ref" '@' 'hn'
cat <<'EOF'

# A call that needs more arguments: so does the call before its last.
def call.cut(+bk: S.Book, +q: S.Q, +f: S.Tm, +x: S.Tm, hn: {S.w.need(S.call(bk, S.Ap{q, f, x})) == True{} : Bool}) -> {S.w.need(S.call(bk, f)) == True{} : Bool}:
  call.at.cut(bk, S.head(f), S.args(f, []), S.Arg{q, x},
    (%args.snoc(f, [], S.Arg{q, x}) : {S.w.need(S.call.at(S.head(f), bk, _)) == True{} : Bool}; hn))

def val.fn.go(+bk: S.Book, +t: S.Tm, e3: {S.val(t, True{}, bk) == True{} : Bool}, nc: {S.w.need(S.call(bk, t)) == True{} : Bool}) -> {S.val(t, False{}, bk) == True{} : Bool}:
  match t:
    case S.Ref{r}:
      nc
    case S.Ap{l, y, z}:
      Cl.and.i(Bool.and(S.val(y, True{}, bk), Bool.or(Bool.not(S.q.live(l)), S.val(z, False{}, bk))), S.w.need(S.call(bk, S.Ap{l, y, z})), e3, nc)
EOF
o "Ref Ap" '@' 'E.no({S.val(@, False{}, bk) == True{} : Bool}, e3)'
cat <<'EOF'

# A function on an argument is a value only where the function is one.
def val.fn(+bk: S.Book, +q: S.Q, +f: S.Tm, +x: S.Tm, +e: {S.val(S.Ap{q, f, x}, False{}, bk) == True{} : Bool}) -> {S.val(f, False{}, bk) == True{} : Bool}:
  val.fn.go(bk, f,
    G.and.l(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk)), G.and.l(Bool.and(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk))), S.w.need(S.call(bk, S.Ap{q, f, x})), e)),
    call.cut(bk, q, f, x, G.and.r(Bool.and(S.val(f, True{}, bk), Bool.or(Bool.not(S.q.live(q)), S.val(x, False{}, bk))), S.w.need(S.call(bk, S.Ap{q, f, x})), e)))

def leaf.none(w: S.W, e: {S.w.need(w) == True{} : Bool}) -> {S.step.leaf(w) == None{} : Maybe<&2, S.Tm>}:
  match w:
    case S.Need{}:
      {==}
    case S.Leaf{t}:
      E.no({S.step.leaf(S.Leaf{t}) == None{} : Maybe<&2, S.Tm>}, e)
    case S.Stuck{}:
      {==}

# Live and not yet a value: no, where it is dead or a value.
def nw(lq: Bool, vx: Bool, e: {Bool.or(Bool.not(lq), vx) == True{} : Bool}) -> {Bool.and(lq, Bool.not(vx)) == False{} : Bool}:
  match lq vx:
    case True{} True{}:
      {==}
    case True{} False{}:
      E.no({True{} == False{} : Bool}, e)
    case False{} v:
      {==}

def fire.none(+bk: S.Book, +q: S.Q, +t: S.Tm, +x: S.Tm, e3: {S.val(t, True{}, bk) == True{} : Bool}, e2: {S.w.need(S.call(bk, S.Ap{q, t, x})) == True{} : Bool}) -> {S.fire(t, q, x, bk) == None{} : Maybe<&2, S.Tm>}:
  match t:
    case S.Ref{r}:
      leaf.none(S.call(bk, S.Ap{q, S.Ref{r}, x}), e2)
    case S.Ap{l, y, z}:
      leaf.none(S.call(bk, S.Ap{q, S.Ap{l, y, z}, x}), e2)
EOF
o "Ref Ap" '@' 'E.no({S.fire(@, q, x, bk) == None{} : Maybe<&2, S.Tm>}, e3)'
cat <<'EOF'

def ap.stop.go(sf: Maybe<&2, S.Tm>, vf: Bool, wx: Bool, -sx: Maybe<&2, S.Tm>, -q: S.Q, -f: S.Tm, -x: S.Tm, -bk: S.Book, esf: {sf == None{} : Maybe<&2, S.Tm>}, evf: {vf == True{} : Bool}, ewx: {wx == False{} : Bool}, efr: {S.fire(f, q, x, bk) == None{} : Maybe<&2, S.Tm>}) -> {S.step.ap(sf, vf, wx, sx, q, f, x, bk) == None{} : Maybe<&2, S.Tm>}:
  %Equal.sym(Maybe<&2, S.Tm>, sf, None{}, esf) : {S.step.ap(_, vf, wx, sx, q, f, x, bk) == None{} : Maybe<&2, S.Tm>}
  %Equal.sym(Bool, vf, True{}, evf) : {S.step.ap(None{}, _, wx, sx, q, f, x, bk) == None{} : Maybe<&2, S.Tm>}
  %Equal.sym(Bool, wx, False{}, ewx) : {S.step.ap(None{}, True{}, _, sx, q, f, x, bk) == None{} : Maybe<&2, S.Tm>}
  efr

def tup.stop.go(wa: Bool, -p: Bool, -sa: Maybe<&2, S.Tm>, sb: Maybe<&2, S.Tm>, -q: S.Q, -a: S.Tm, -b: S.Tm, ewa: {wa == False{} : Bool}, esb: {sb == None{} : Maybe<&2, S.Tm>}) -> {S.step.tup(wa, p, sa, sb, q, a, b) == None{} : Maybe<&2, S.Tm>}:
  %Equal.sym(Bool, wa, False{}, ewa) : {S.step.tup(_, p, sa, sb, q, a, b) == None{} : Maybe<&2, S.Tm>}
  %Equal.sym(Maybe<&2, S.Tm>, sb, None{}, esb) : {S.step.tup(False{}, p, sa, _, q, a, b) == None{} : Maybe<&2, S.Tm>}
  {==}

# A value does not step, on one lane or on every lane.
def val.stop(+bk: S.Book, +p: Bool, +t: S.Tm, +e: {S.val(t, False{}, bk) == True{} : Bool}) -> {S.step(t, p, bk) == None{} : Maybe<&2, S.Tm>}:
  match t:
    case S.Ref{r}:
      leaf.none(S.call(bk, S.Ref{r}), e)
    case S.Ap{l, y, z}:
      ap.stop.go(S.step(y, p, bk), S.val(y, False{}, bk), Bool.and(S.q.live(l), Bool.not(S.val(z, False{}, bk))), S.step(z, p, bk), l, y, z, bk,
        val.stop(bk, p, y, val.fn(bk, l, y, z, e)),
        val.fn(bk, l, y, z, e),
        nw(S.q.live(l), S.val(z, False{}, bk), G.and.r(S.val(y, True{}, bk), Bool.or(Bool.not(S.q.live(l)), S.val(z, False{}, bk)), G.and.l(Bool.and(S.val(y, True{}, bk), Bool.or(Bool.not(S.q.live(l)), S.val(z, False{}, bk))), S.w.need(S.call(bk, S.Ap{l, y, z})), e))),
        fire.none(bk, l, y, z,
          G.and.l(S.val(y, True{}, bk), Bool.or(Bool.not(S.q.live(l)), S.val(z, False{}, bk)), G.and.l(Bool.and(S.val(y, True{}, bk), Bool.or(Bool.not(S.q.live(l)), S.val(z, False{}, bk))), S.w.need(S.call(bk, S.Ap{l, y, z})), e)),
          G.and.r(Bool.and(S.val(y, True{}, bk), Bool.or(Bool.not(S.q.live(l)), S.val(z, False{}, bk))), S.w.need(S.call(bk, S.Ap{l, y, z})), e)))
    case S.Tup{l, y, z}:
      tup.stop.go(Bool.and(S.q.live(l), Bool.not(S.val(y, False{}, bk))), p, S.step(y, p, bk), S.step(z, p, bk), l, y, z,
        nw(S.q.live(l), S.val(y, False{}, bk), G.and.l(Bool.or(Bool.not(S.q.live(l)), S.val(y, False{}, bk)), S.val(z, False{}, bk), e)),
        val.stop(bk, p, z, G.and.r(Bool.or(Bool.not(S.q.live(l)), S.val(y, False{}, bk)), S.val(z, False{}, bk), e)))
EOF
o "Ref Ap Tup Typ All Lam Sig Prj Enu Lab Mat Efq Eql Rfl" '@' 'E.no({S.step(@, p, bk) == None{} : Maybe<&2, S.Tm>}, e)'
o "Var Ref Ann Let Min Ap Tup Rwt" '@' '{==}'

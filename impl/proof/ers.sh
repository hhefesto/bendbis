#!/usr/bin/env bash
# ers.sh: an authoring aid, not a proof. It prints impl/proof/Ers.bend:
# what forgetting a term's dead parts (S.erase) does with a shift, with a
# substitution, and with what a term is counted and checked by. A proof by
# induction on a term names each of its nineteen forms, and the erasure
# goes through most of them part by part: those cases are written once
# here. What it prints is checked like any proof:
# bend impl/proof/Ers.bend --verdict.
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
# a case by the equality of one part (h1) or two (h2): the form as a
# function of its parts, then each part and how many binders it is under;
# L, R and N give the two sides and the proof for a part
h1() { printf '    case %s:\n      T.e1(u => %s, %s, %s, %s)\n' "$1" "$2" "$(L "$3" "$4")" "$(R "$3" "$4")" "$(N "$3" "$4")"; }
h2() { printf '    case %s:\n      T.e2(u => w => %s, %s, %s, %s, %s, %s, %s)\n' "$1" "$2" "$(L "$3" "$4")" "$(R "$3" "$4")" "$(L "$5" "$6")" "$(R "$5" "$6")" "$(N "$3" "$4")" "$(N "$5" "$6")"; }
# the same with the proof of a part given
g2() { printf '    case %s:\n      T.e2(u => w => %s, %s, %s, %s, %s, %s, %s)\n' "$1" "$2" "$3" "$4" "$5" "$6" "$7" "$8"; }
z() { printf '    case %s:\n      {==}\n' "$1"; }
p() { printf '    case %s:\n      %s\n' "$1" "$2"; }
d_() { case "$1" in 0) printf '%s' "$2" ;; 1) printf '1n+%s' "$2" ;; esac; }
E() { printf 'S.erase(%s)' "$1"; }
D() { printf 'S.erase.dead(%s)' "$1"; }
lq='S.q.live(tq)'
cat <<'EOF'
import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Shift.bend as H
import ./Sub.bend as U
import ./Closed.bend as Cl
import ./Uses.bend as Us
import ./Keep.bend as K

# Forgetting a term's dead parts (S.erase): twice is once (idem); it goes
# through a shift (es); it leaves a term as closed (cl.e), its variables
# as used (ue), the term as affine (ae) and as much data (de) as it was.
# And through a substitution (subl): a term and its erasure, their
# variables given values that agree once their dead parts are forgotten,
# agree so too. A value may be anything where its variable does not run
# (quiet), if it is no variable: a dead argument that is a variable stays
# (S.erase.dead).

# Small facts
# -----------

# a dead argument, forgotten twice
def dd(x: S.Tm) -> {S.erase.dead(S.erase.dead(x)) == S.erase.dead(x) : S.Tm}:
  match x:
EOF
o "" '@P' '{==}'
cat <<'EOF'

# of a term with its dead parts forgotten
def d.e(x: S.Tm) -> {S.erase.dead(S.erase(x)) == S.erase.dead(x) : S.Tm}:
  match x:
EOF
o "" '@P' '{==}'
cat <<'EOF'

# t is no variable
def nv(t: S.Tm) -> Bool:
  match t:
    case S.Var{i}:
      False{}
    case u:
      True{}

# what is no variable is forgotten whole
def d.rfl(x: S.Tm, e: {nv(x) == True{} : Bool}) -> {S.erase.dead(x) == S.Rfl{} : S.Tm}:
  match x:
    case S.Var{+i}:
      Us.no({S.Var{i} == S.Rfl{} : S.Tm}, e)
EOF
o "Var" '@P' '{==}'
cat <<'EOF'

# a closed term is no variable
def cl.nv(x: S.Tm, e: {Cl.cl(x, 0n) == True{} : Bool}) -> {nv(x) == True{} : Bool}:
  match x:
    case S.Var{+i}:
      Us.clash({False{} == True{} : Bool}, Nat.is_lt(i, 0n), e, N.lt0(i))
EOF
o "Var" '@P' '{==}'
cat <<EOF

# Twice is once
# -------------

def if.idem(l: Bool, -v: S.Tm, ih: {$(E "$(E v)") == $(E v) : S.Tm}) -> {S.erase.if(l, S.erase(S.erase.if(l, S.erase(v)))) == S.erase.if(l, S.erase(v)) : S.Tm}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

def arg.idem(l: Bool, +x: S.Tm, ih: {$(E "$(E x)") == $(E x) : S.Tm}) -> {S.erase.arg(l, S.erase(S.erase.arg(l, S.erase(x), S.erase.dead(x))), S.erase.dead(S.erase.arg(l, S.erase(x), S.erase.dead(x)))) == S.erase.arg(l, S.erase(x), S.erase.dead(x)) : S.Tm}:
  match l:
    case True{}:
      ih
    case False{}:
      dd(x)

def idem(+t: S.Tm) -> {S.erase(S.erase(t)) == S.erase(t) : S.Tm}:
  match t:
EOF
L() { E "$(E "$1")"; }; R() { E "$1"; }; N() { printf 'idem(%s)' "$1"; }
EIa='S.erase.if(S.q.live(tq), S.erase(ta))'
EAb='S.erase.arg(S.q.live(tq), S.erase(tb), S.erase.dead(tb))'
z 'S.Var{i}'
z 'S.Ref{tk}'
h1 'S.Ann{+ta, tb}' 'S.Ann{u, S.Rfl{}}' ta 0
g2 'S.Let{+tq, +ta, +tb}' 'S.Let{tq, u, w}' "S.erase.if($lq, S.erase($EIa))" "$EIa" "$(L tb)" "$(R tb)" "if.idem($lq, ta, idem(ta))" 'idem(tb)'
z 'S.Typ{ta}'
h2 'S.Min{+ta, +tb}' 'S.Min{u, w}' ta 0 tb 0
z 'S.All{tq, ta, tb}'
h1 'S.Lam{tq, +ta}' 'S.Lam{tq, u}' ta 0
g2 'S.Ap{+tq, +ta, +tb}' 'S.Ap{tq, u, w}' "$(L ta)" "$(R ta)" "S.erase.arg($lq, S.erase($EAb), S.erase.dead($EAb))" "$EAb" 'idem(ta)' "arg.idem($lq, tb, idem(tb))"
z 'S.Sig{tq, ta, tb}'
g2 'S.Tup{+tq, +ta, +tb}' 'S.Tup{tq, u, w}' "S.erase.if($lq, S.erase($EIa))" "$EIa" "$(L tb)" "$(R tb)" "if.idem($lq, ta, idem(ta))" 'idem(tb)'
h1 'S.Prj{+ta}' 'S.Prj{u}' ta 0
z 'S.Enu{tks}'
z 'S.Lab{tk}'
h2 'S.Mat{tk, +ta, +tb}' 'S.Mat{tk, u, w}' ta 0 tb 0
z 'S.Efq{}'
z 'S.Eql{ta, tb, tc}'
z 'S.Rfl{}'
h2 'S.Rwt{+ta, tb, +tc}' 'S.Rwt{u, S.Rfl{}, w}' ta 0 tc 0
cat <<'EOF'

# Through a shift
# ---------------

def ev(b: Bool, -i: Nat) -> {S.shift.var(b, i, 1n) == S.erase(S.shift.var(b, i, 1n)) : S.Tm}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def dv(b: Bool, -i: Nat) -> {S.shift.var(b, i, 1n) == S.erase.dead(S.shift.var(b, i, 1n)) : S.Tm}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a dead argument, shifted
def ds(x: S.Tm, +c: Nat) -> {S.shift(S.erase.dead(x), c, 1n) == S.erase.dead(S.shift(x, c, 1n)) : S.Tm}:
  match x:
    case S.Var{+i}:
      dv(Nat.is_lt(i, c), i)
EOF
o "Var" '@P' '{==}'
cat <<'EOF'

def if.shift(l: Bool, -v: S.Tm, -c: Nat, ih: {S.shift(S.erase(v), c, 1n) == S.erase(S.shift(v, c, 1n)) : S.Tm}) -> {S.shift(S.erase.if(l, S.erase(v)), c, 1n) == S.erase.if(l, S.erase(S.shift(v, c, 1n))) : S.Tm}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

def arg.shift(l: Bool, +x: S.Tm, +c: Nat, ih: {S.shift(S.erase(x), c, 1n) == S.erase(S.shift(x, c, 1n)) : S.Tm}) -> {S.shift(S.erase.arg(l, S.erase(x), S.erase.dead(x)), c, 1n) == S.erase.arg(l, S.erase(S.shift(x, c, 1n)), S.erase.dead(S.shift(x, c, 1n))) : S.Tm}:
  match l:
    case True{}:
      ih
    case False{}:
      ds(x, c)

# A shift of the erasure is the erasure of the shift.
def es(+t: S.Tm, +c: Nat) -> {S.shift(S.erase(t), c, 1n) == S.erase(S.shift(t, c, 1n)) : S.Tm}:
  match t:
    case S.Var{+i}:
      ev(Nat.is_lt(i, c), i)
EOF
L() { printf 'S.shift(S.erase(%s), %s, 1n)' "$1" "$(d_ "$2" c)"; }; R() { printf 'S.erase(S.shift(%s, %s, 1n))' "$1" "$(d_ "$2" c)"; }; N() { printf 'es(%s, %s)' "$1" "$(d_ "$2" c)"; }
SHa='S.shift(ta, c, 1n)'; SHb='S.shift(tb, c, 1n)'
z 'S.Ref{tk}'
h1 'S.Ann{+ta, tb}' 'S.Ann{u, S.Rfl{}}' ta 0
g2 'S.Let{+tq, +ta, +tb}' 'S.Let{tq, u, w}' "S.shift($EIa, c, 1n)" "S.erase.if($lq, S.erase($SHa))" "$(L tb 1)" "$(R tb 1)" "if.shift($lq, ta, c, es(ta, c))" 'es(tb, 1n+c)'
z 'S.Typ{ta}'
h2 'S.Min{+ta, +tb}' 'S.Min{u, w}' ta 0 tb 0
z 'S.All{tq, ta, tb}'
h1 'S.Lam{tq, +ta}' 'S.Lam{tq, u}' ta 1
g2 'S.Ap{+tq, +ta, +tb}' 'S.Ap{tq, u, w}' "$(L ta 0)" "$(R ta 0)" "S.shift($EAb, c, 1n)" "S.erase.arg($lq, S.erase($SHb), S.erase.dead($SHb))" 'es(ta, c)' "arg.shift($lq, tb, c, es(tb, c))"
z 'S.Sig{tq, ta, tb}'
g2 'S.Tup{+tq, +ta, +tb}' 'S.Tup{tq, u, w}' "S.shift($EIa, c, 1n)" "S.erase.if($lq, S.erase($SHa))" "$(L tb 0)" "$(R tb 0)" "if.shift($lq, ta, c, es(ta, c))" 'es(tb, c)'
h1 'S.Prj{+ta}' 'S.Prj{u}' ta 0
z 'S.Enu{tks}'
z 'S.Lab{tk}'
h2 'S.Mat{tk, +ta, +tb}' 'S.Mat{tk, u, w}' ta 0 tb 0
z 'S.Efq{}'
z 'S.Eql{ta, tb, tc}'
z 'S.Rfl{}'
h2 'S.Rwt{+ta, tb, +tc}' 'S.Rwt{u, S.Rfl{}, w}' ta 0 tc 0
A() { printf 'S.affine(%s)' "$1"; }
C() { printf 'Cl.cl(%s, %s)' "$1" "$2"; }
NL="Bool.not($lq)"
U() { printf 'S.uses(%s, %s)' "$1" "$2"; }
cat <<EOF

# Closed, used, affine, data: as before
# -------------------------------------

def if.cl(l: Bool, -v: S.Tm, -d: Nat, h: {Cl.cl(S.erase(v), d) == True{} : Bool}) -> {Cl.cl(S.erase.if(l, S.erase(v)), d) == True{} : Bool}:
  match l:
    case True{}:
      h
    case False{}:
      {==}

def cl.d(x: S.Tm, -d: Nat, e: {Cl.cl(x, d) == True{} : Bool}) -> {Cl.cl(S.erase.dead(x), d) == True{} : Bool}:
  match x:
    case S.Var{+i}:
      e
EOF
o "Var" '@P' '{==}'
cat <<EOF

def arg.cl(l: Bool, -x: S.Tm, -d: Nat, hx: {Cl.cl(S.erase(x), d) == True{} : Bool}, hd: {Cl.cl(S.erase.dead(x), d) == True{} : Bool}) -> {Cl.cl(S.erase.arg(l, S.erase(x), S.erase.dead(x)), d) == True{} : Bool}:
  match l:
    case True{}:
      hx
    case False{}:
      hd

# A closed term's erasure is closed.
def cl.e(+t: S.Tm, +d: Nat, +e: {Cl.cl(t, d) == True{} : Bool}) -> {Cl.cl(S.erase(t), d) == True{} : Bool}:
  match t:
    case S.Var{+i}:
      e
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, +tb}:
      Us.and.i($(C "$(E ta)" d), True{}, cl.e(ta, d, G.and.l($(C ta d), $(C tb d), e)), {==})
    case S.Let{+tq, +ta, +tb}:
      Us.and.i($(C "$EIa" d), $(C "$(E tb)" 1n+d), if.cl($lq, ta, d, cl.e(ta, d, G.and.l($(C ta d), $(C tb 1n+d), e))), cl.e(tb, 1n+d, G.and.r($(C ta d), $(C tb 1n+d), e)))
    case S.Typ{ta}:
      {==}
    case S.Min{+ta, +tb}:
      Us.and.i($(C "$(E ta)" d), $(C "$(E tb)" d), cl.e(ta, d, G.and.l($(C ta d), $(C tb d), e)), cl.e(tb, d, G.and.r($(C ta d), $(C tb d), e)))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{tq, +ta}:
      cl.e(ta, 1n+d, e)
    case S.Ap{+tq, +ta, +tb}:
      Us.and.i($(C "$(E ta)" d), $(C "$EAb" d), cl.e(ta, d, G.and.l($(C ta d), $(C tb d), e)), arg.cl($lq, tb, d, cl.e(tb, d, G.and.r($(C ta d), $(C tb d), e)), cl.d(tb, d, G.and.r($(C ta d), $(C tb d), e))))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{+tq, +ta, +tb}:
      Us.and.i($(C "$EIa" d), $(C "$(E tb)" d), if.cl($lq, ta, d, cl.e(ta, d, G.and.l($(C ta d), $(C tb d), e))), cl.e(tb, d, G.and.r($(C ta d), $(C tb d), e)))
    case S.Prj{+ta}:
      cl.e(ta, d, e)
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, +ta, +tb}:
      Us.and.i($(C "$(E ta)" d), $(C "$(E tb)" d), cl.e(ta, d, G.and.l($(C ta d), $(C tb d), e)), cl.e(tb, d, G.and.r($(C ta d), $(C tb d), e)))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, +tb, +tc}:
      Us.and.i($(C "$(E ta)" d), $(C "$(E tc)" d), cl.e(ta, d, G.and.l($(C ta d), Bool.and($(C tb 1n+1n+d), $(C tc d)), e)), cl.e(tc, d, G.and.r($(C tb 1n+1n+d), $(C tc d), G.and.r($(C ta d), Bool.and($(C tb 1n+1n+d), $(C tc d)), e))))

def if.uses(l: Bool, -v: S.Tm, -j: Nat, ih: {S.uses(v, j) == S.uses(S.erase(v), j) : Nat}) -> {S.uses.if(l, S.uses(v, j)) == S.uses.if(l, S.uses(S.erase.if(l, S.erase(v)), j)) : Nat}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

def arg.uses(l: Bool, -x: S.Tm, -j: Nat, ih: {S.uses(x, j) == S.uses(S.erase(x), j) : Nat}) -> {S.uses.if(l, S.uses(x, j)) == S.uses.if(l, S.uses(S.erase.arg(l, S.erase(x), S.erase.dead(x)), j)) : Nat}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

# A variable is used in the erasure as in the term.
def ue(+t: S.Tm, +j: Nat) -> {S.uses(t, j) == S.uses(S.erase(t), j) : Nat}:
  match t:
    case S.Var{i}:
      {==}
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, tb}:
      ue(ta, j)
    case S.Let{+tq, +ta, +tb}:
      Us.c.add(S.uses.if($lq, $(U ta j)), S.uses.if($lq, $(U "$EIa" j)), $(U tb 1n+j), $(U "$(E tb)" 1n+j), if.uses($lq, ta, j, ue(ta, j)), ue(tb, 1n+j))
    case S.Typ{ta}:
      {==}
    case S.Min{+ta, +tb}:
      Us.c.add($(U ta j), $(U "$(E ta)" j), $(U tb j), $(U "$(E tb)" j), ue(ta, j), ue(tb, j))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{tq, +ta}:
      ue(ta, 1n+j)
    case S.Ap{+tq, +ta, +tb}:
      Us.c.add($(U ta j), $(U "$(E ta)" j), S.uses.if($lq, $(U tb j)), S.uses.if($lq, $(U "$EAb" j)), ue(ta, j), arg.uses($lq, tb, j, ue(tb, j)))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{+tq, +ta, +tb}:
      Us.c.add(S.uses.if($lq, $(U ta j)), S.uses.if($lq, $(U "$EIa" j)), $(U tb j), $(U "$(E tb)" j), if.uses($lq, ta, j, ue(ta, j)), ue(tb, j))
    case S.Prj{+ta}:
      ue(ta, j)
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, +ta, +tb}:
      Us.c.add($(U ta j), $(U "$(E ta)" j), $(U tb j), $(U "$(E tb)" j), ue(ta, j), ue(tb, j))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, tb, +tc}:
      Us.c.add($(U ta j), $(U "$(E ta)" j), $(U tc j), $(U "$(E tc)" j), ue(ta, j), ue(tc, j))

def if.aff(l: Bool, -v: S.Tm, ih: {S.affine(v) == S.affine(S.erase(v)) : Bool}) -> {Bool.or(Bool.not(l), S.affine(v)) == Bool.or(Bool.not(l), S.affine(S.erase.if(l, S.erase(v)))) : Bool}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

def arg.aff(l: Bool, -x: S.Tm, ih: {S.affine(x) == S.affine(S.erase(x)) : Bool}) -> {Bool.or(Bool.not(l), S.affine(x)) == Bool.or(Bool.not(l), S.affine(S.erase.arg(l, S.erase(x), S.erase.dead(x)))) : Bool}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

# The erasure is as affine as the term.
def ae(+t: S.Tm) -> {S.affine(t) == S.affine(S.erase(t)) : Bool}:
  match t:
    case S.Var{i}:
      {==}
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, tb}:
      ae(ta)
    case S.Let{+tq, +ta, +tb}:
      K.c.and(S.q.allows(tq, $(U tb 0n)), S.q.allows(tq, $(U "$(E tb)" 0n)), Bool.and(Bool.or($NL, $(A ta)), $(A tb)), Bool.and(Bool.or($NL, $(A "$EIa")), $(A "$(E tb)")),
        K.c.allows(tq, $(U tb 0n), $(U "$(E tb)" 0n), ue(tb, 0n)),
        K.c.and(Bool.or($NL, $(A ta)), Bool.or($NL, $(A "$EIa")), $(A tb), $(A "$(E tb)"), if.aff($lq, ta, ae(ta)), ae(tb)))
    case S.Typ{ta}:
      {==}
    case S.Min{+ta, +tb}:
      K.c.and($(A ta), $(A "$(E ta)"), $(A tb), $(A "$(E tb)"), ae(ta), ae(tb))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{+tq, +ta}:
      K.c.and(S.q.allows(tq, $(U ta 0n)), S.q.allows(tq, $(U "$(E ta)" 0n)), $(A ta), $(A "$(E ta)"), K.c.allows(tq, $(U ta 0n), $(U "$(E ta)" 0n), ue(ta, 0n)), ae(ta))
    case S.Ap{+tq, +ta, +tb}:
      K.c.and($(A ta), $(A "$(E ta)"), Bool.or($NL, $(A tb)), Bool.or($NL, $(A "$EAb")), ae(ta), arg.aff($lq, tb, ae(tb)))
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{+tq, +ta, +tb}:
      K.c.and(Bool.or($NL, $(A ta)), Bool.or($NL, $(A "$EIa")), $(A tb), $(A "$(E tb)"), if.aff($lq, ta, ae(ta)), ae(tb))
    case S.Prj{+ta}:
      ae(ta)
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{tk, +ta, +tb}:
      K.c.and($(A ta), $(A "$(E ta)"), $(A tb), $(A "$(E tb)"), ae(ta), ae(tb))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, tb, +tc}:
      K.c.and($(A ta), $(A "$(E ta)"), $(A tc), $(A "$(E tc)"), ae(ta), ae(tc))

def if.data(l: Bool, -a: S.Tm, ih: {S.data(a) == S.data(S.erase(a)) : Bool}) -> {Bool.or(Bool.not(l), S.data(a)) == Bool.or(Bool.not(l), S.data(S.erase.if(l, S.erase(a)))) : Bool}:
  match l:
    case True{}:
      ih
    case False{}:
      {==}

# The erasure is data where the term is.
def de(+t: S.Tm) -> {S.data(t) == S.data(S.erase(t)) : Bool}:
  match t:
    case S.Tup{+tq, +ta, +tb}:
      K.c.and(Bool.or($NL, S.data(ta)), Bool.or($NL, S.data($EIa)), S.data(tb), S.data($(E tb)), if.data($lq, ta, de(ta)), de(tb))
EOF
o "Tup" '@P' '{==}'
cat <<EOF

# The head of a call: a node of a case tree in the erasure where it is in
# the term.
def th(+f: S.Tm) -> {S.takes(S.head(f)) == S.takes(S.head(S.erase(f))) : Bool}:
  match f:
    case S.Ap{tq, +ta, tb}:
      th(ta)
EOF
o "Ap" '@P' '{==}'
cat <<EOF

def hd.e(+t: S.Tm) -> {S.head(S.erase(t)) == S.erase(S.head(t)) : S.Tm}:
  match t:
    case S.Ap{tq, +ta, tb}:
      hd.e(ta)
EOF
o "Ap" '@P' '{==}'
S2='S.Sb{e2(fe), n}'; S1='S.Sb{e1(fe), n}'
S2u='S.Sb{S.Var{0n} <> S.sb.lift(e2(fe)), 1n+n}'; S1u='S.Sb{S.Var{0n} <> S.sb.lift(e1(fe)), 1n+n}'
S2v='S.Sb{S.Var{0n} <> e2(lft(fe)), 1n+n}'; S1v='S.Sb{S.Var{0n} <> e1(lft(fe)), 1n+n}'
L() { if [ "$2" = 1 ]; then printf 'S.erase(S.sub(S.erase(%s), %s))' "$1" "$S2u"; else printf 'S.erase(S.sub(S.erase(%s), %s))' "$1" "$S2"; fi; }
R() { if [ "$2" = 1 ]; then printf 'S.erase(S.sub(%s, %s))' "$1" "$S1u"; else printf 'S.erase(S.sub(%s, %s))' "$1" "$S1"; fi; }
n0() { printf 'subl(%s, fe, n, Us.q.%s, hn)' "$1" "$2"; }
n1() { printf 'subl.up(%s, fe, n, subl(%s, FE{True{}, S.Var{0n}} <> lft(fe), 1n+n, hq.up(%s, fe, Us.q.%s), l4(fe, hn)))' "$1" "$1" "$1" "$2"; }
W='fls(fe)'
cat <<EOF

# Through a substitution
# ----------------------

# A value and its flag: whether it stands, its dead parts forgotten, where
# the erasure runs (else what stands there is nothing: {==}).
type FE is Data:
  FE{+fl: Bool, +x: S.Tm}

# the values; what stands for them in the erasure; the flags
def e1(fe: List<&2, FE>) -> List<&2, S.Tm>:
  match fe:
    case Nil{}:
      []
    case Con{FE{fl, x}, r}:
      x <> e1(r)

def e2(fe: List<&2, FE>) -> List<&2, S.Tm>:
  match fe:
    case Nil{}:
      []
    case Con{FE{fl, x}, r}:
      S.erase.if(fl, S.erase(x)) <> e2(r)

def fls(fe: List<&2, FE>) -> List<&2, Bool>:
  match fe:
    case Nil{}:
      []
    case Con{FE{fl, x}, r}:
      fl <> fls(r)

# a value with no flag is no variable
def nvs(fe: List<&2, FE>) -> Bool:
  match fe:
    case Nil{}:
      True{}
    case Con{FE{fl, x}, r}:
      Bool.and(Bool.or(fl, nv(x)), nvs(r))

# the values under a binder
def lft(fe: List<&2, FE>) -> List<&2, FE>:
  match fe:
    case Nil{}:
      []
    case Con{FE{fl, x}, r}:
      FE{fl, S.shift(x, 0n, 1n)} <> lft(r)

def l1(fe: List<&2, FE>) -> {e1(lft(fe)) == S.sb.lift(e1(fe)) : List<&2, S.Tm>}:
  match fe:
    case Nil{}:
      {==}
    case Con{FE{fl, +x}, +r}:
      U.e.con(S.shift(x, 0n, 1n), S.shift(x, 0n, 1n), e1(lft(r)), S.sb.lift(e1(r)), {==}, l1(r))

def l2(fe: List<&2, FE>) -> {e2(lft(fe)) == S.sb.lift(e2(fe)) : List<&2, S.Tm>}:
  match fe:
    case Nil{}:
      {==}
    case Con{FE{+fl, +x}, +r}:
      U.e.con(S.erase.if(fl, S.erase(S.shift(x, 0n, 1n))), S.shift(S.erase.if(fl, S.erase(x)), 0n, 1n), e2(lft(r)), S.sb.lift(e2(r)),
        Equal.sym(S.Tm, S.shift(S.erase.if(fl, S.erase(x)), 0n, 1n), S.erase.if(fl, S.erase(S.shift(x, 0n, 1n))), if.shift(fl, x, 0n, es(x, 0n))),
        l2(r))

def l3(fe: List<&2, FE>) -> {fls(fe) == fls(lft(fe)) : List<&2, Bool>}:
  match fe:
    case Nil{}:
      {==}
    case Con{FE{+fl, x}, +r}:
      K.c.con(fl, fl, fls(r), fls(lft(r)), {==}, l3(r))

def nvv(b: Bool, -i: Nat) -> {False{} == nv(S.shift.var(b, i, 1n)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def nv.s(x: S.Tm) -> {nv(x) == nv(S.shift(x, 0n, 1n)) : Bool}:
  match x:
    case S.Var{+i}:
      nvv(Nat.is_lt(i, 0n), i)
EOF
o "Var" '@P' '{==}'
cat <<EOF

def l4(fe: List<&2, FE>, +e: {nvs(fe) == True{} : Bool}) -> {nvs(lft(fe)) == True{} : Bool}:
  match fe:
    case Nil{}:
      {==}
    case Con{FE{+fl, +x}, +r}:
      Us.and.i(Bool.or(fl, nv(S.shift(x, 0n, 1n))), nvs(lft(r)),
        (%nv.s(x) : {Bool.or(fl, _) == True{} : Bool}; G.and.l(Bool.or(fl, nv(x)), nvs(r), e)),
        l4(r, G.and.r(Bool.or(fl, nv(x)), nvs(r), e)))

# Where a variable runs, its two values agree, their dead parts forgotten.
def a.live(fe: List<&2, FE>, i: Nat, -n: Nat, +e: {Us.wat(fls(fe), i) == True{} : Bool}) -> {S.erase(S.sb.at(e2(fe), i, n)) == S.erase(S.sb.at(e1(fe), i, n)) : S.Tm}:
  match fe i:
    case Nil{} a:
      {==}
    case Con{FE{+fl, +x}, +r} 0n:
      %Equal.sym(Bool, fl, True{}, e) : {S.erase(S.erase.if(_, S.erase(x))) == S.erase(x) : S.Tm}
      idem(x)
    case Con{FE{+fl, +x}, +r} 1n+a:
      a.live(r, a, n, e)

def dd1(fl: Bool, +x: S.Tm, h: {Bool.or(fl, nv(x)) == True{} : Bool}) -> {S.erase.dead(S.erase.if(fl, S.erase(x))) == S.erase.dead(x) : S.Tm}:
  match fl:
    case True{}:
      d.e(x)
    case False{}:
      Equal.sym(S.Tm, S.erase.dead(x), S.Rfl{}, d.rfl(x, h))

# As a dead argument, anywhere: both forgotten, or both the same variable.
def a.dead(fe: List<&2, FE>, i: Nat, -n: Nat, +e: {nvs(fe) == True{} : Bool}) -> {S.erase.dead(S.sb.at(e2(fe), i, n)) == S.erase.dead(S.sb.at(e1(fe), i, n)) : S.Tm}:
  match fe i:
    case Nil{} a:
      {==}
    case Con{FE{+fl, +x}, +r} 0n:
      dd1(fl, x, G.and.l(Bool.or(fl, nv(x)), nvs(r), e))
    case Con{FE{+fl, +x}, +r} 1n+a:
      a.dead(r, a, n, G.and.r(Bool.or(fl, nv(x)), nvs(r), e))

def dsub(x: S.Tm, +fe: List<&2, FE>, -n: Nat, +hn: {nvs(fe) == True{} : Bool}) -> {S.erase.dead(S.sub(S.erase.dead(x), $S2)) == S.erase.dead(S.sub(x, $S1)) : S.Tm}:
  match x:
    case S.Var{+i}:
      a.dead(fe, i, n, hn)
EOF
o "Var" '@P' '{==}'
cat <<EOF

# quiet under a binder: the binder's own variable has its flag, and the
# values shifted have the flags they had
def hq.up(+f: S.Tm, +fe: List<&2, FE>, +e: {Us.quiet(fls(fe), True{}, f, 1n) == True{} : Bool}) -> {Us.quiet(fls(FE{True{}, S.Var{0n}} <> lft(fe)), True{}, f, 0n) == True{} : Bool}:
  %l3(fe) : {Us.quiet(_, True{}, f, 1n) == True{} : Bool}
  e

def subl.up(-f: S.Tm, +fe: List<&2, FE>, -n: Nat, ih: {S.erase(S.sub(S.erase(f), $S2v)) == S.erase(S.sub(f, $S1v)) : S.Tm}) -> {S.erase(S.sub(S.erase(f), $S2u)) == S.erase(S.sub(f, $S1u)) : S.Tm}:
  %l2(fe) : {S.erase(S.sub(S.erase(f), S.Sb{S.Var{0n} <> _, 1n+n})) == S.erase(S.sub(f, $S1u)) : S.Tm}
  %l1(fe) : {S.erase(S.sub(S.erase(f), $S2v)) == S.erase(S.sub(f, S.Sb{S.Var{0n} <> _, 1n+n})) : S.Tm}
  ih

# A term and its erasure, under values that agree where their variables
# run, agree once their dead parts are forgotten.
def subl(+u: S.Tm, +fe: List<&2, FE>, -n: Nat, +hq: {Us.quiet(fls(fe), True{}, u, 0n) == True{} : Bool}, +hn: {nvs(fe) == True{} : Bool}) -> {S.erase(S.sub(S.erase(u), $S2)) == S.erase(S.sub(u, $S1)) : S.Tm}:
  match u:
    case S.Var{+i}:
      a.live(fe, i, n, Us.q.var(i, fls(fe), hq))
    case S.Ref{tk}:
      {==}
    case S.Ann{+ta, +tb}:
      T.e1(u => S.Ann{u, S.Rfl{}}, $(L ta 0), $(R ta 0), $(n0 ta "ann($W, ta, tb, 0n, hq)"))
    case S.Let{S.Q0{}, +ta, +tb}:
      T.e1(u => S.Let{S.Q0{}, S.Rfl{}, u}, $(L tb 1), $(R tb 1), $(n1 tb "let.r($W, S.Q0{}, ta, tb, 0n, hq)"))
EOF
for Q in 'S.Q1{}' 'S.Q2{}'; do
cat <<EOF
    case S.Let{$Q, +ta, +tb}:
      T.e2(u => w => S.Let{$Q, u, w}, $(L ta 0), $(R ta 0), $(L tb 1), $(R tb 1), $(n0 ta "let.l($W, $Q, ta, tb, 0n, hq)"), $(n1 tb "let.r($W, $Q, ta, tb, 0n, hq)"))
EOF
done
cat <<EOF
    case S.Typ{ta}:
      {==}
    case S.Min{+ta, +tb}:
      T.e2(u => w => S.Min{u, w}, $(L ta 0), $(R ta 0), $(L tb 0), $(R tb 0), $(n0 ta "min.l($W, ta, tb, 0n, hq)"), $(n0 tb "min.r($W, ta, tb, 0n, hq)"))
    case S.All{tq, ta, tb}:
      {==}
    case S.Lam{+tq, +ta}:
      T.e1(u => S.Lam{tq, u}, $(L ta 1), $(R ta 1), $(n1 ta "lam($W, tq, ta, 0n, hq)"))
    case S.Ap{S.Q0{}, +ta, +tb}:
      T.e2(u => w => S.Ap{S.Q0{}, u, w}, $(L ta 0), $(R ta 0), S.erase.dead(S.sub(S.erase.dead(tb), $S2)), S.erase.dead(S.sub(tb, $S1)), $(n0 ta "ap.l($W, S.Q0{}, ta, tb, 0n, hq)"), dsub(tb, fe, n, hn))
EOF
for Q in 'S.Q1{}' 'S.Q2{}'; do
cat <<EOF
    case S.Ap{$Q, +ta, +tb}:
      T.e2(u => w => S.Ap{$Q, u, w}, $(L ta 0), $(R ta 0), $(L tb 0), $(R tb 0), $(n0 ta "ap.l($W, $Q, ta, tb, 0n, hq)"), $(n0 tb "ap.r($W, $Q, ta, tb, 0n, hq)"))
EOF
done
cat <<EOF
    case S.Sig{tq, ta, tb}:
      {==}
    case S.Tup{S.Q0{}, +ta, +tb}:
      T.e1(u => S.Tup{S.Q0{}, S.Rfl{}, u}, $(L tb 0), $(R tb 0), $(n0 tb "tup.r($W, S.Q0{}, ta, tb, 0n, hq)"))
EOF
for Q in 'S.Q1{}' 'S.Q2{}'; do
cat <<EOF
    case S.Tup{$Q, +ta, +tb}:
      T.e2(u => w => S.Tup{$Q, u, w}, $(L ta 0), $(R ta 0), $(L tb 0), $(R tb 0), $(n0 ta "tup.l($W, $Q, ta, tb, 0n, hq)"), $(n0 tb "tup.r($W, $Q, ta, tb, 0n, hq)"))
EOF
done
cat <<EOF
    case S.Prj{+ta}:
      T.e1(u => S.Prj{u}, $(L ta 0), $(R ta 0), $(n0 ta "prj($W, ta, 0n, hq)"))
    case S.Enu{tks}:
      {==}
    case S.Lab{tk}:
      {==}
    case S.Mat{+tk, +ta, +tb}:
      T.e2(u => w => S.Mat{tk, u, w}, $(L ta 0), $(R ta 0), $(L tb 0), $(R tb 0), $(n0 ta "mat.l($W, tk, ta, tb, 0n, hq)"), $(n0 tb "mat.r($W, tk, ta, tb, 0n, hq)"))
    case S.Efq{}:
      {==}
    case S.Eql{ta, tb, tc}:
      {==}
    case S.Rfl{}:
      {==}
    case S.Rwt{+ta, +tb, +tc}:
      T.e2(u => w => S.Rwt{u, S.Rfl{}, w}, $(L ta 0), $(R ta 0), $(L tc 0), $(R tc 0), $(n0 ta "rwt.l($W, ta, tb, tc, 0n, hq)"), $(n0 tc "rwt.r($W, ta, tb, tc, 0n, hq)"))
EOF

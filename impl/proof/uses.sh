#!/usr/bin/env bash
# uses.sh: an authoring aid, not a proof. It prints impl/proof/Uses.bend:
# the live uses of a variable under a shift and under a substitution. A
# proof by induction on a term names each of its nineteen forms, and the
# count goes through them in seven ways (no use; one part; one part under a
# binder; two parts; and Let, Ap and Tup, where a part counts only if it
# is live): those are written once here. What it prints is checked like
# any proof: bend impl/proof/Uses.bend --verdict.
set -euo pipefail
t() { local s="$1"; s="${s//@T/$2}"; s="${s//@C/$3}"; s="${s//@J/$4}"; printf '%s' "$s"; }
# cases L R N C J [zero]: the eighteen cases other than Var of a proof of
# {L == R : Nat} by induction on a term. In the texts @T is the term, @C
# its depth and @J the variable counted: C and J at the top, one more
# under a binder. N is the proof's call of itself. With zero, L is 0n.
cases() {
  local L="$1" R="$2" N="$3" C="$4" J="$5" Z="${6:-}" l='S.q.live(tq)'
  local La Ra Na Lb Rb Nb Lc Rc Nc Lu Ru Nu
  La="$(t "$L" ta "$C" "$J")"; Ra="$(t "$R" ta "$C" "$J")"; Na="$(t "$N" ta "$C" "$J")"
  Lb="$(t "$L" tb "$C" "$J")"; Rb="$(t "$R" tb "$C" "$J")"; Nb="$(t "$N" tb "$C" "$J")"
  Lc="$(t "$L" tc "$C" "$J")"; Rc="$(t "$R" tc "$C" "$J")"; Nc="$(t "$N" tc "$C" "$J")"
  # the part under a binder: ta of Lam, tb of Let
  Lu="$(t "$L" ta "1n+$C" "1n+$J")"; Ru="$(t "$R" ta "1n+$C" "1n+$J")"; Nu="$(t "$N" ta "1n+$C" "1n+$J")"
  local Lv Rv Nv
  Lv="$(t "$L" tb "1n+$C" "1n+$J")"; Rv="$(t "$R" tb "1n+$C" "1n+$J")"; Nv="$(t "$N" tb "1n+$C" "1n+$J")"
  z() { printf '    case %s:\n      {==}\n' "$1"; }
  p() { printf '    case %s:\n      %s\n' "$1" "$2"; }
  # w TEXT-OF-RIGHT ZERO-LEMMA PROOF: with zero, the proof is of
  # {add of zeros == right}, and the zero lemma takes 0n to that add
  w() { if [ -n "$Z" ]; then printf 'Equal.trans(Nat, 0n, %s, %s, %s, %s)' "$2" "$1" "$3" "$4"; else printf '%s' "$4"; fi; }
  z 'S.Ref{tk}'
  p 'S.Ann{ta, tb}' "$Na"
  p 'S.Let{tq, ta, tb}' "$(w "Nat.add(S.uses.if($l, $Ra), $Rv)" "Nat.add(S.uses.if($l, 0n), 0n)" "uz1($l)" "c.add(S.uses.if($l, $La), S.uses.if($l, $Ra), $Lv, $Rv, c.uif($l, $La, $Ra, $Na), $Nv)")"
  z 'S.Typ{ta}'
  p 'S.Min{ta, tb}' "c.add($La, $Ra, $Lb, $Rb, $Na, $Nb)"
  z 'S.All{tq, ta, tb}'
  p 'S.Lam{tq, ta}' "$Nu"
  p 'S.Ap{tq, ta, tb}' "$(w "Nat.add($Ra, S.uses.if($l, $Rb))" "Nat.add(0n, S.uses.if($l, 0n))" "uz2($l)" "c.add($La, $Ra, S.uses.if($l, $Lb), S.uses.if($l, $Rb), $Na, c.uif($l, $Lb, $Rb, $Nb))")"
  z 'S.Sig{tq, ta, tb}'
  p 'S.Tup{tq, ta, tb}' "$(w "Nat.add(S.uses.if($l, $Ra), $Rb)" "Nat.add(S.uses.if($l, 0n), 0n)" "uz1($l)" "c.add(S.uses.if($l, $La), S.uses.if($l, $Ra), $Lb, $Rb, c.uif($l, $La, $Ra, $Na), $Nb)")"
  p 'S.Prj{ta}' "$Na"
  z 'S.Enu{tks}'
  z 'S.Lab{tk}'
  p 'S.Mat{tk, ta, tb}' "c.add($La, $Ra, $Lb, $Rb, $Na, $Nb)"
  z 'S.Efq{}'
  z 'S.Eql{ta, tb, tc}'
  z 'S.Rfl{}'
  p 'S.Rwt{ta, tb, tc}' "c.add($La, $Ra, $Lc, $Rc, $Na, $Nc)"
}
cat <<'EOF'
import Base
import ../../Spec.bend as S
import ./Logic.bend as G
import ./Nat.bend as N
import ./Tm.bend as T
import ./Shift.bend as H
import ./Sub.bend as U

# The live uses of a variable (S.uses), under a shift and under a
# substitution. A shift at c leaves no use of c (gone) and takes the uses
# of j to those of where j goes (same); a substitution under d binders
# leaves the uses of the d variables they bind as they were (us), for what
# it puts in was shifted past them. A lemma is read {plain == composed}.

# Small facts
# -----------

def no(-X: Type, e: {False{} == True{} : Bool}) -> X:
  Empty.absurd(X, (%e : G.So(Bool.not(_)); Unit{}))

def clash(-X: Type, -b: Bool, e1: {b == True{} : Bool}, e2: {b == False{} : Bool}) -> X:
  no(X, Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, e2), e1))

def IsSuc(n: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+p:
      Unit

def suc.no(-X: Type, -n: Nat, e: {1n+n == 0n : Nat}) -> X:
  Empty.absurd(X, (%e : IsSuc(_); Unit{}))

# a sum that is zero: both parts are
def add.zl(a: Nat, -b: Nat, e: {Nat.add(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+k:
      suc.no({1n+k == 0n : Nat}, Nat.add(k, b), e)

def add.zr(a: Nat, -b: Nat, e: {Nat.add(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  match a:
    case 0n:
      e
    case 1n+k:
      suc.no({b == 0n : Nat}, Nat.add(k, b), e)

def c.add(-a: Nat, -b: Nat, -c: Nat, -d: Nat, e: {a == b : Nat}, f: {c == d : Nat}) -> {Nat.add(a, c) == Nat.add(b, d) : Nat}:
  %e : {Nat.add(a, c) == Nat.add(_, d) : Nat}
  %f : {Nat.add(a, c) == Nat.add(a, _) : Nat}
  {==}

def c.uif(-l: Bool, -a: Nat, -b: Nat, e: {a == b : Nat}) -> {S.uses.if(l, a) == S.uses.if(l, b) : Nat}:
  %e : {S.uses.if(l, a) == S.uses.if(l, _) : Nat}
  {==}

def uz1(l: Bool) -> {0n == Nat.add(S.uses.if(l, 0n), 0n) : Nat}:
  match l:
    case True{}:
      {==}
    case False{}:
      {==}

def uz2(l: Bool) -> {0n == Nat.add(0n, S.uses.if(l, 0n)) : Nat}:
  match l:
    case True{}:
      {==}
    case False{}:
      {==}

# Under a shift
# -------------

# no variable goes to c
def gone.v(+c: Nat, +i: Nat) -> {False{} == Nat.is_eq(c, H.sh(c, i, 1n)) : Bool}:
  match c i:
    case 0n j:
      %N.add1r(j) : {False{} == Nat.is_eq(0n, _) : Bool}
      {==}
    case 1n+d 0n:
      {==}
    case 1n+d 1n+j:
      gone.v(d, j)

# and two go to one only if they are one
def sh.eq(+c: Nat, +j: Nat, +i: Nat) -> {Nat.is_eq(j, i) == Nat.is_eq(H.sh(c, j, 1n), H.sh(c, i, 1n)) : Bool}:
  match c j i:
    case 0n a b:
      %N.add1r(a) : {Nat.is_eq(a, b) == Nat.is_eq(_, Nat.add(b, 1n)) : Bool}
      %N.add1r(b) : {Nat.is_eq(a, b) == Nat.is_eq(1n+a, _) : Bool}
      {==}
    case 1n+d 0n 0n:
      {==}
    case 1n+d 0n 1n+b:
      {==}
    case 1n+d 1n+a 0n:
      {==}
    case 1n+d 1n+a 1n+b:
      sh.eq(d, a, b)

# A shift at c leaves no use of c.
def gone(+y: S.Tm, +c: Nat) -> {0n == S.uses(S.shift(y, c, 1n), c) : Nat}:
  match y:
    case S.Var{i}:
      %H.vsh(c, i, 1n) : {0n == S.uses(_, c) : Nat}
      %gone.v(c, i) : {0n == S.uses.var(_) : Nat}
      {==}
EOF
cases '0n' 'S.uses(S.shift(@T, @C, 1n), @C)' 'gone(@T, @C)' c c zero
cat <<'EOF'

# The uses of j are those of where it goes.
def same(+y: S.Tm, +c: Nat, +j: Nat) -> {S.uses(y, j) == S.uses(S.shift(y, c, 1n), H.sh(c, j, 1n)) : Nat}:
  match y:
    case S.Var{i}:
      %H.vsh(c, i, 1n) : {S.uses.var(Nat.is_eq(j, i)) == S.uses(_, H.sh(c, j, 1n)) : Nat}
      %sh.eq(c, j, i) : {S.uses.var(Nat.is_eq(j, i)) == S.uses.var(_) : Nat}
      {==}
EOF
cases 'S.uses(@T, @J)' 'S.uses(S.shift(@T, @C, 1n), H.sh(@C, @J, 1n))' 'same(@T, @C, @J)' c j
cat <<'EOF'

# From 0: j goes to the next.
def same0(+y: S.Tm, +j: Nat) -> {S.uses(y, j) == S.uses(S.shift(y, 0n, 1n), 1n+j) : Nat}:
  %N.add1(j) : {S.uses(y, j) == S.uses(S.shift(y, 0n, 1n), _) : Nat}
  same(y, 0n, j)

# Under a substitution
# --------------------

# What a substitution under d binders gives for variable i uses j, one of
# the d, only where i is j.
def us.v(+d: Nat, +i: Nat, +s: S.Sb, +j: Nat, hj: {Nat.is_lt(j, d) == True{} : Bool}) -> {S.uses.var(Nat.is_eq(j, i)) == S.uses(S.sb.look(U.ups(d, s), i), j) : Nat}:
  match d i j:
    case 0n a b:
      clash({S.uses.var(Nat.is_eq(b, a)) == S.uses(S.sb.look(s, a), b) : Nat}, Nat.is_lt(b, 0n), hj, N.lt0(b))
    case 1n+e 0n b:
      %U.up.zr(U.ups(e, s)) : {S.uses.var(Nat.is_eq(b, 0n)) == S.uses(_, b) : Nat}
      {==}
    case 1n+e 1n+a 0n:
      %Equal.sym(S.Tm, S.sb.look(S.sb.up(U.ups(e, s)), 1n+a), S.shift(S.sb.look(U.ups(e, s), a), 0n, 1n), U.up.s(U.ups(e, s), a)) : {0n == S.uses(_, 0n) : Nat}
      gone(S.sb.look(U.ups(e, s), a), 0n)
    case 1n+e 1n+a 1n+b:
      %Equal.sym(S.Tm, S.sb.look(S.sb.up(U.ups(e, s)), 1n+a), S.shift(S.sb.look(U.ups(e, s), a), 0n, 1n), U.up.s(U.ups(e, s), a)) : {S.uses.var(Nat.is_eq(b, a)) == S.uses(_, 1n+b) : Nat}
      Equal.trans(Nat, S.uses.var(Nat.is_eq(b, a)), S.uses(S.sb.look(U.ups(e, s), a), b), S.uses(S.shift(S.sb.look(U.ups(e, s), a), 0n, 1n), 1n+b),
        us.v(e, a, s, b, hj),
        same0(S.sb.look(U.ups(e, s), a), b))

# A substitution under d binders leaves the uses of the d as they were.
def us(+u: S.Tm, +d: Nat, +s: S.Sb, +j: Nat, +hj: {Nat.is_lt(j, d) == True{} : Bool}) -> {S.uses(u, j) == S.uses(S.sub(u, U.ups(d, s)), j) : Nat}:
  match u:
    case S.Var{i}:
      us.v(d, i, s, j, hj)
EOF
cases 'S.uses(@T, @J)' 'S.uses(S.sub(@T, U.ups(@C, s)), @J)' 'us(@T, @C, s, @J, hj)' d j
cat <<'EOF'

# Quiet
# -----

# The uses of j in t, where they count.
def cu(l: Bool, t: S.Tm, j: Nat) -> Nat:
  S.uses.if(l, S.uses(t, j))

# The variables from j on, one for each of ws, are quiet in t: each has
# its w, or no live use. (In a substitution's values, w says the value may
# stand where the variable runs.)
def quiet(ws: List<&2, Bool>, +l: Bool, +t: S.Tm, +j: Nat) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{w, r}:
      Bool.and(Bool.or(w, Nat.is_eq(cu(l, t, j), 0n)), quiet(r, l, t, 1n+j))

# the w of variable i: true past the list
def wat(ws: List<&2, Bool>, i: Nat) -> Bool:
  match ws i:
    case Nil{} j:
      True{}
    case Con{w, r} 0n:
      w
    case Con{w, r} 1n+j:
      wat(r, j)

def and.i(a: Bool, -b: Bool, ea: {a == True{} : Bool}, eb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      eb
    case False{}:
      ea

def or.f(w: Bool, e: {Bool.or(w, False{}) == True{} : Bool}) -> {w == True{} : Bool}:
  match w:
    case True{}:
      {==}
    case False{}:
      e

def or.l(a: Bool, -b: Bool, e: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      no({Bool.or(False{}, b) == True{} : Bool}, e)

def or.r(a: Bool, -b: Bool, e: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      e

# w, or a sum is zero: then w, or its part is
def orz.l(w: Bool, a: Nat, -b: Nat, e: {Bool.or(w, Nat.is_eq(Nat.add(a, b), 0n)) == True{} : Bool}) -> {Bool.or(w, Nat.is_eq(a, 0n)) == True{} : Bool}:
  match w a:
    case True{} k:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n+k:
      e

def orz.r(w: Bool, a: Nat, -b: Nat, e: {Bool.or(w, Nat.is_eq(Nat.add(a, b), 0n)) == True{} : Bool}) -> {Bool.or(w, Nat.is_eq(b, 0n)) == True{} : Bool}:
  match w a:
    case True{} k:
      {==}
    case False{} 0n:
      e
    case False{} 1n+k:
      no({Bool.or(False{}, Nat.is_eq(b, 0n)) == True{} : Bool}, e)

def eq.add0(i: Nat) -> {Nat.is_eq(Nat.add(i, 0n), i) == True{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      eq.add0(p)

# what quiet says of variable i
def q.at(ws: List<&2, Bool>, +i: Nat, +l: Bool, +t: S.Tm, +j: Nat, +e: {quiet(ws, l, t, j) == True{} : Bool}) -> {Bool.or(wat(ws, i), Nat.is_eq(cu(l, t, Nat.add(i, j)), 0n)) == True{} : Bool}:
  match ws i:
    case Nil{} a:
      {==}
    case Con{+w, +r} 0n:
      G.and.l(Bool.or(w, Nat.is_eq(cu(l, t, j), 0n)), quiet(r, l, t, 1n+j), e)
    case Con{+w, +r} 1n+a:
      %N.add.suc(a, j) : {Bool.or(wat(r, a), Nat.is_eq(cu(l, t, _), 0n)) == True{} : Bool}
      q.at(r, a, l, t, 1n+j, G.and.r(Bool.or(w, Nat.is_eq(cu(l, t, j), 0n)), quiet(r, l, t, 1n+j), e))

# A variable is used where it stands: so it has its w.
def q.var(+i: Nat, +ws: List<&2, Bool>, +e: {quiet(ws, True{}, S.Var{i}, 0n) == True{} : Bool}) -> {wat(ws, i) == True{} : Bool}:
  or.f(wat(ws, i), (%eq.add0(i) : {Bool.or(wat(ws, i), Nat.is_eq(S.uses.var(_), 0n)) == True{} : Bool}; q.at(ws, i, True{}, S.Var{i}, 0n, e)))

# Quiet in a term is quiet in its parts: one lemma a part.
EOF
# part NAME PARAMS ARGS FORM  LP TP JP  A B SIDE: quiet in FORM gives quiet
# in its part TP (counted if LP, from JP); the form's uses are A + B and
# the part's are SIDE (l or r) of them; with no B the form's uses are the
# part's.
part() {
  local name="$1" params="$2" args="$3" form="$4" lp="$5" tp="$6" jp="$7" a="${8:-}" b="${9:-}" side="${10:-}"
  local h="Bool.or(w, Nat.is_eq(cu(True{}, $form, j), 0n)), quiet(r, True{}, $form, 1n+j), e"
  local head
  if [ -n "$side" ]; then head="orz.$side(w, $a, $b, G.and.l($h))"; else head="G.and.l($h)"; fi
  cat <<EOF

def q.$name(ws: List<&2, Bool>, $params, +j: Nat, +e: {quiet(ws, True{}, $form, j) == True{} : Bool}) -> {quiet(ws, $lp, $tp, $jp) == True{} : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      and.i(Bool.or(w, Nat.is_eq(cu($lp, $tp, $jp), 0n)), quiet(r, $lp, $tp, 1n+$jp),
        $head,
        q.$name(r, $args, 1n+j, G.and.r($h)))
EOF
}
P2='+a: S.Tm, +b: S.Tm'; Q2='+q: S.Q, +a: S.Tm, +b: S.Tm'; P3='+a: S.Tm, +b: S.Tm, +c: S.Tm'
ua='S.uses(a, j)'; ub='S.uses(b, j)'; uc='S.uses(c, j)'; lq='S.q.live(q)'
part ann "$P2" 'a, b' 'S.Ann{a, b}' 'True{}' a j
part lam '+q: S.Q, +a: S.Tm' 'q, a' 'S.Lam{q, a}' 'True{}' a '1n+j'
part prj '+a: S.Tm' 'a' 'S.Prj{a}' 'True{}' a j
part let.l "$Q2" 'q, a, b' 'S.Let{q, a, b}' "$lq" a j "S.uses.if($lq, $ua)" 'S.uses(b, 1n+j)' l
part let.r "$Q2" 'q, a, b' 'S.Let{q, a, b}' 'True{}' b '1n+j' "S.uses.if($lq, $ua)" 'S.uses(b, 1n+j)' r
part min.l "$P2" 'a, b' 'S.Min{a, b}' 'True{}' a j "$ua" "$ub" l
part min.r "$P2" 'a, b' 'S.Min{a, b}' 'True{}' b j "$ua" "$ub" r
part ap.l "$Q2" 'q, a, b' 'S.Ap{q, a, b}' 'True{}' a j "$ua" "S.uses.if($lq, $ub)" l
part ap.r "$Q2" 'q, a, b' 'S.Ap{q, a, b}' "$lq" b j "$ua" "S.uses.if($lq, $ub)" r
part tup.l "$Q2" 'q, a, b' 'S.Tup{q, a, b}' "$lq" a j "S.uses.if($lq, $ua)" "$ub" l
part tup.r "$Q2" 'q, a, b' 'S.Tup{q, a, b}' 'True{}' b j "S.uses.if($lq, $ua)" "$ub" r
part mat.l '+k: Nat, +a: S.Tm, +b: S.Tm' 'k, a, b' 'S.Mat{k, a, b}' 'True{}' a j "$ua" "$ub" l
part mat.r '+k: Nat, +a: S.Tm, +b: S.Tm' 'k, a, b' 'S.Mat{k, a, b}' 'True{}' b j "$ua" "$ub" r
part rwt.l "$P3" 'a, b, c' 'S.Rwt{a, b, c}' 'True{}' a j "$ua" "$uc" l
part rwt.r "$P3" 'a, b, c' 'S.Rwt{a, b, c}' 'True{}' c j "$ua" "$uc" r

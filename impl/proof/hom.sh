#!/usr/bin/env bash
# hom.sh L R N D [W]: an authoring aid, not a proof. It prints the eighteen
# cases other than Var of a proof by induction on a term t that two
# functions of t agree, {L == R : S.Tm}, where both go through every form
# of term part by part, a binder adding one to the depth D. In the texts
# @T stands for the term and @C for the depth: L and R are the two sides,
# N the proof's call of itself. With W, a text over @W (the whole term),
# the proof has a claim e : {W == @W : S.Tm} of the whole term, and @E in
# N is that claim of the part: e through the part's selector of
# impl/proof/Tm.bend (T.c1, T.c2, T.c3). What it prints is pasted into a
# .bend file and checked there like any proof.
set -euo pipefail
L="$1"; R="$2"; N="$3"; D="$4"; W="${5:-}"
f() { # text term depth [selector whole]
  local s="$1"; s="${s//@T/$2}"; s="${s//@C/$3}"
  if [ -n "${4:-}" ] && [ -n "$W" ]; then
    local w="${W//@W/$5}"
    s="${s//@E/Equal.cong(S.Tm, S.Tm, x => T.$4(x), $w, $5, e)}"
  fi
  printf '%s' "$s"
}
one() { # form-with-holes pattern term depth
  printf '    case %s:\n      T.e1(u => %s, %s, %s, %s)\n' "$2" "$1" "$(f "$L" "$3" "$4")" "$(f "$R" "$3" "$4")" "$(f "$N" "$3" "$4" c1 "$2")"
}
two() { # form pattern term1 depth1 term2 depth2
  printf '    case %s:\n      T.e2(u => w => %s, %s, %s, %s, %s, %s, %s)\n' "$2" "$1" "$(f "$L" "$3" "$4")" "$(f "$R" "$3" "$4")" "$(f "$L" "$5" "$6")" "$(f "$R" "$5" "$6")" "$(f "$N" "$3" "$4" c1 "$2")" "$(f "$N" "$5" "$6" c2 "$2")"
}
three() {
  printf '    case %s:\n      T.e3(u => w => z => %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)\n' "$2" "$1" "$(f "$L" "$3" "$4")" "$(f "$R" "$3" "$4")" "$(f "$L" "$5" "$6")" "$(f "$R" "$5" "$6")" "$(f "$L" "$7" "$8")" "$(f "$R" "$7" "$8")" "$(f "$N" "$3" "$4" c1 "$2")" "$(f "$N" "$5" "$6" c2 "$2")" "$(f "$N" "$7" "$8" c3 "$2")"
}
leaf() { printf '    case %s:\n      {==}\n' "$1"; }
leaf 'S.Ref{tk}'
two 'S.Ann{u, w}' 'S.Ann{ta, tb}' ta "$D" tb "$D"
two 'S.Let{tq, u, w}' 'S.Let{tq, ta, tb}' ta "$D" tb "1n+$D"
one 'S.Typ{u}' 'S.Typ{ta}' ta "$D"
two 'S.Min{u, w}' 'S.Min{ta, tb}' ta "$D" tb "$D"
two 'S.All{tq, u, w}' 'S.All{tq, ta, tb}' ta "$D" tb "1n+$D"
one 'S.Lam{tq, u}' 'S.Lam{tq, ta}' ta "1n+$D"
two 'S.Ap{tq, u, w}' 'S.Ap{tq, ta, tb}' ta "$D" tb "$D"
two 'S.Sig{tq, u, w}' 'S.Sig{tq, ta, tb}' ta "$D" tb "1n+$D"
two 'S.Tup{tq, u, w}' 'S.Tup{tq, ta, tb}' ta "$D" tb "$D"
one 'S.Prj{u}' 'S.Prj{ta}' ta "$D"
leaf 'S.Enu{tks}'
leaf 'S.Lab{tk}'
two 'S.Mat{tk, u, w}' 'S.Mat{tk, ta, tb}' ta "$D" tb "$D"
leaf 'S.Efq{}'
three 'S.Eql{u, w, z}' 'S.Eql{ta, tb, tc}' ta "$D" tb "$D" tc "$D"
leaf 'S.Rfl{}'
three 'S.Rwt{u, w, z}' 'S.Rwt{ta, tb, tc}' ta "$D" tb "1n+1n+$D" tc "$D"

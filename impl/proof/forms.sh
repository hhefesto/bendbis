#!/usr/bin/env bash
# forms.sh D: an authoring aid, not a proof. It prints the eighteen cases
# other than Var of a proof by induction on a term, one for each form,
# from four texts in the environment: LEAF for a form with no term in it,
# ONE, TWO and THREE for a form with that many. In a text @P is the form
# as matched (S.Let{tq, ta, tb}), @F the form over the variables u, w, z
# (S.Let{tq, u, w}), @a @b @c its terms and @da @db @dc their depths: D,
# and one more for each binder they are under. What it prints is pasted
# into a .bend file and checked there like any proof. (hom.sh is this
# with the texts for "two functions of a term agree".)
set -euo pipefail
D="$1"
sub() { # text pattern form a da [b db [c dc]]
  local s="$1"
  s="${s//@da/$5}"; s="${s//@db/${7:-}}"; s="${s//@dc/${9:-}}"
  s="${s//@a/$4}"; s="${s//@b/${6:-}}"; s="${s//@c/${8:-}}"
  s="${s//@P/$2}"; s="${s//@F/$3}"
  printf '    case %s:\n      %s\n' "$2" "$s"
}
leaf() { sub "$LEAF" "$1" "$1" '' ''; }
one() { sub "$ONE" "$2" "$1" "$3" "$4"; }
two() { sub "$TWO" "$2" "$1" "$3" "$4" "$5" "$6"; }
three() { sub "$THREE" "$2" "$1" "$3" "$4" "$5" "$6" "$7" "$8"; }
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

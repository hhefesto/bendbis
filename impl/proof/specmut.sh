#!/usr/bin/env bash
# The calculus made wrong: each mutant is this tree with one rule of
# Spec.bend changed, so that it is another calculus, and the proofs of
# `joins`, `equal` and `preserved` (impl/proof/Preserved.bend stands on all
# of them) must then say SOME PROOFS FAIL: they are proofs of this
# Spec.bend and of no other. All at once on every core, each in its own
# copy of impl/proof/ and Spec.bend. Exits 0 only when every mutant is
# refused; each line says which def refused it first.
#   lin     conversion sees a + lambda as a - one (a step may change liveness)
#   labels  a set of labels fits a smaller one
#   split   a pair match hands over the two fields in the other order
#   hit     a label match on its own label takes the other case
#   beta    a function on an argument is its body, the argument dropped
#   var     a variable's type is moved up one too few
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
bend="${BEND:-$(cd "$root" && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
out="$(mktemp -d)"
mut() {
  case "$1" in
    lin)    sed -i '/^def q.lin(/,/^$/ { /^    case Q2{}:$/ { n; s|Q1{}|Q0{}| } }' Spec.bend ;;
    labels) sed -i '/^  Fits.enu{/ s|in: {within(ks, js) == True{} : Bool}|in: {within(js, ks) == True{} : Bool}|' Spec.bend ;;
    split)  sed -i '/^  Par.split{/ s|eu: {u == Ap{q, Ap{q.fld(r, q), g, c}, d} : Tm}|eu: {u == Ap{q, Ap{q.fld(r, q), g, d}, c} : Tm}|' Spec.bend ;;
    hit)    sed -i '/^  Par.hit{/ s|eu: {u == g : Tm}|eu: {u == m : Tm}|' Spec.bend ;;
    beta)   sed -i '/^  Par.beta{/ s|eu: {u == inst(g, y) : Tm}|eu: {u == g : Tm}|' Spec.bend ;;
    var)    sed -i '/^  Typed.var{/ s|eT: {T == shift(A, 0n, 1n+i) : Tm}|eT: {T == shift(A, 0n, i) : Tm}|' Spec.bend ;;
  esac
}
one() {
  m="$1"; d="$out/$m"; mkdir -p "$d/impl"
  cp "$root/Spec.bend" "$d/" && cp -r "$root/impl/proof" "$d/impl/"
  cd "$d"; before="$(cksum < Spec.bend)"
  mut "$m"
  [ "$before" = "$(cksum < Spec.bend)" ] && { echo "$m: NOT APPLIED"; return; }
  "$root/impl/lim.sh" 900 "$bend" impl/proof/Preserved.bend > "$out/$m.log" 2>&1
  v="$(head -1 "$out/$m.log")"
  [ "$v" = "SOME PROOFS FAIL" ] && echo "$m: refused ($(grep -m1 '^Location' "$out/$m.log"))" || echo "$m: NOT REFUSED ($v)"
}
export -f one mut; export root bend out
printf '%s\n' lin labels split hit beta var | xargs -P "$(nproc)" -I{} bash -c 'one {}' | sort | tee "$out/all"
n=$(grep -c ': refused' "$out/all")
echo "$n of 6 mutants of Spec.bend refused"
rm -rf "$out"
[ "$n" = 6 ]

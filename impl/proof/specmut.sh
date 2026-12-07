#!/usr/bin/env bash
# The calculus made wrong: each mutant is this tree with one rule of
# Spec.bend changed, so that it is another calculus, and the proofs of
# `joins`, `equal` and `preserved` (impl/proof/Preserved.bend stands on all
# of them), the proof of `run` for the next eight, of `empty` for the next
# two, of `data` for the next two, of `sound` for the next four, of
# `progress` for the next three, of `par_answers`, `fork`, `lanes.one`
# and `lanes.more` for the next five, or of `erased` for the last four, must
# then say SOME PROOFS FAIL: they
# are proofs of this Spec.bend and of no other. All at once on every core,
# each in its own copy of impl/proof/, impl/Kernel.bend and Spec.bend. Exits
# 0 only when every mutant is refused; each line says which def refused it
# first.
#   lin     conversion sees a + lambda as a - one (a step may change liveness)
#   labels  a set of labels fits a smaller one
#   split   a pair match hands over the two fields in the other order
#   hit     a label match on its own label takes the other case
#   beta    a function on an argument is its body, the argument dropped
#   var     a variable's type is moved up one too few
# and the evaluator made wrong, which the proof of `run`
# (impl/proof/Run.bend) must refuse:
#   ann     an annotation steps to its type
#   env     a call's walk forgets the value a lambda took
#   order   a pair match, run, hands over the two fields in the other order
#   pick    a call's walk takes the other case on a label
#   leaf    a call's walk leaves its tree without the arguments left
#   both    a pair on many lanes swaps its two fields
#   unlet   a let steps to its body, the value dropped
#   meet    the meet of two quantities is the first
# and what a value is, made wrong, which the proof of `empty`
# (impl/proof/Canon.bend) must refuse:
#   value   a term of any other form is a value
#   need    a call that left its def's tree is said to need more arguments
# and what data is, made wrong, which the proof of `data`
# (impl/proof/Data.bend) must refuse:
#   label   a label is said not to be data
#   plus    a + field's type needs the kind Type only
# and the typing rules made wrong, which the proof of `sound`
# (impl/proof/Sound.bend) must refuse: the kernel's rules are these
# rules and no others:
#   arms    a label match's other cases are typed at the whole set
#   fld     a pair match's function takes the first field at the pair's quantity
#   kind    a pair type's second part is of a kind not moved under the first
#   lets    a let that runs needs a value of a type of kind Data
# and the walk, a value and the evaluator made wrong, which the proof of
# `progress` (impl/proof/Progress.bend) must refuse:
#   lamdata a call's walk lets a lambda take data only
#   efqv    the match on no label is no value
#   prjq    a pair match fires where the pair's quantity runs, not its own
# and the lanes and the cost made wrong, which the proofs of `par_answers`
# and `par_sound` (impl/proof/Lanes.bend), of `fork` and `lanes.one`
# (impl/proof/Cost.bend) and of `lanes.more` (impl/proof/Div.bend) must
# refuse:
#   wait    on every lane a pair steps its first field only when its second steps too
#   unstick on every lane a pair whose fields are both stuck forgets its first
#   held    on every lane a pair whose first field is stuck holds its second
#   lanes0  the time on 1 + k lanes shares the rest of the work among k
#   slower  the rest of the work is multiplied by the lanes, not shared
# and erasure, what a - binder allows and a lambda's argument made wrong,
# which the proof of `erased` (impl/proof/Erased.bend) must refuse:
#   deadvar erasure forgets a dead argument that is a variable too (the law as it was)
#   field   erasure forgets a pair's first field, live or dead
#   unused  a - binder allows its variable to run
#   anylam  a lambda takes an argument whatever runs of the two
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
    ann)    sed -i '/^def step(/,/^$/ { /^    case Ann{x, T}:$/ { n; s|Some{x}|Some{T}| } }' Spec.bend ;;
    env)    sed -i 's|walk(f, x <> e, r))$|walk(f, e, r))|' Spec.bend ;;
    order)  sed -i 's|^      step.if(q.live(q), Ap{q, Ap{q.fld(r, q), h, a}, b})$|      step.if(q.live(q), Ap{q, Ap{q.fld(r, q), h, b}, a})|' Spec.bend ;;
    pick)   sed -i 's|w.pick(Nat.is_eq(j, k), walk(h, e, s), walk(m, e, Arg{q, Lab{j}} <> s))|w.pick(Nat.is_eq(j, k), walk(m, e, Arg{q, Lab{j}} <> s), walk(h, e, s))|' Spec.bend ;;
    leaf)   sed -i 's|^      Leaf{spine(s, sub(u, Sb{e, 0n}))}$|      Leaf{sub(u, Sb{e, 0n})}|' Spec.bend ;;
    both)   sed -i 's|^      Some{Tup{q, c, d}}$|      Some{Tup{q, d, c}}|' Spec.bend ;;
    unlet)  sed -i 's|^      step.if(ok, inst(f, v))$|      step.if(ok, f)|' Spec.bend ;;
    value)  sed -i '/^def val(/,/^$/ { /^    case u False{}:$/ { n; s|False{}|True{}| } }' Spec.bend ;;
    need)   sed -i '/^def w.need(/,/^$/ { /^    case u:$/ { n; s|False{}|True{}| } }' Spec.bend ;;
    label)  sed -i '/^def data(/,/^$/ { /^    case Lab{k}:$/ { n; s|True{}|False{}| } }' Spec.bend ;;
    plus)   sed -i '/^def kindof(/,/^$/ { /^    case Q2{}:$/ { n; s|T2()|T1()| } }' Spec.bend ;;
    arms)   sed -i '/^  Typed.mat{/ s|dm: Typed<bk, g, m, All{q, Enu{del(ks, k)}, P}>|dm: Typed<bk, g, m, All{q, Enu{ks}, P}>|' Spec.bend ;;
    fld)    sed -i '/^  Typed.prj{/ s|dh: Typed<bk, g, h, All{q.fld(r, q), A, All{q, B, sub(P, sb.tup(r))}}>|dh: Typed<bk, g, h, All{q, A, All{q, B, sub(P, sb.tup(r))}}>|' Spec.bend ;;
    kind)   sed -i '/^  Typed.sig{/ s|dB: Typed<bk, A <> g, B, Typ{shift(k, 0n, 1n)}>|dB: Typed<bk, A <> g, B, Typ{k}>|' Spec.bend ;;
    lets)   sed -i '/^  Typed.let{/ s|dV: When<q.eq(q, Q2{}), Typed<bk, g, V, T2()>>|dV: When<q.live(q), Typed<bk, g, V, T2()>>|' Spec.bend ;;
    lamdata) sed -i '/^def walk(/,/^$/ s|Bool.or(Bool.not(q.eq(p, Q2{})), data(x))|data(x)|' Spec.bend ;;
    efqv)   sed -i '/^def val(/,/^$/ { /^    case Efq{} False{}:$/ { n; s|True{}|False{}| } }' Spec.bend ;;
    prjq)   sed -i '/^def fire(/,/^$/ s|step.if(q.live(q), Ap{q, Ap{q.fld(r, q), h, a}, b})|step.if(q.live(r), Ap{q, Ap{q.fld(r, q), h, a}, b})|' Spec.bend ;;
    wait)   sed -i '/^def step.tup(/,/^$/ { /^    case True{} True{} Some{c} None{}:$/ { n; s|Some{Tup{q, c, b}}|None{}| } }' Spec.bend ;;
    unstick) sed -i '/^def step.tup(/,/^$/ { /^    case True{} True{} None{} None{}:$/ { n; s|None{}|Some{Tup{q, Rfl{}, b}}| } }' Spec.bend ;;
    held)   sed -i '/^def step.tup(/,/^$/ { /^    case True{} True{} None{} Some{d}:$/ { n; s|Some{Tup{q, a, d}}|None{}| } }' Spec.bend ;;
    lanes0) sed -i 's|^      Nat.add(s, Nat.div(Nat.sub(w, s), 1n+k))$|      Nat.add(s, Nat.div(Nat.sub(w, s), k))|' Spec.bend ;;
    slower) sed -i 's|^      Nat.add(s, Nat.div(Nat.sub(w, s), 1n+k))$|      Nat.add(s, Nat.mul(Nat.sub(w, s), 1n+k))|' Spec.bend ;;
    meet)   sed -i 's|step.if(Bool.and(mem(QS(), i), mem(QS(), j)), qmin(Lab{i}, Lab{j}))|step.if(Bool.and(mem(QS(), i), mem(QS(), j)), Lab{i})|' Spec.bend ;;
    deadvar) sed -i 's|^      Ap{q, erase(f), erase.arg(q.live(q), erase(x), erase.dead(x))}$|      Ap{q, erase(f), erase.if(q.live(q), erase(x))}|' Spec.bend ;;
    field)  sed -i '/^def erase(/,/^$/ s|Tup{q, erase.if(q.live(q), erase(a)), erase(b)}|Tup{q, Rfl{}, erase(b)}|' Spec.bend ;;
    unused) sed -i '/^def q.allows(/,/^$/ { /^    case Q0{}:$/ { n; s|Nat.is_eq(n, 0n)|True{}| } }' Spec.bend ;;
    anylam) sed -i '/^def fire(/,/^$/ s|step.if(Bool.and(same(q.live(p), q.live(q)), Bool.or(Bool.not(q.eq(p, Q2{})), data(y))), inst(g, y))|step.if(Bool.or(Bool.not(q.eq(p, Q2{})), data(y)), inst(g, y))|' Spec.bend ;;
  esac
}
one() {
  m="$1"; d="$out/$m"; mkdir -p "$d/impl"
  cp "$root/Spec.bend" "$d/" && cp -r "$root/impl/proof" "$d/impl/" && cp "$root/impl/Kernel.bend" "$d/impl/"
  cd "$d"; before="$(cksum < Spec.bend)"
  mut "$m"
  [ "$before" = "$(cksum < Spec.bend)" ] && { echo "$m: NOT APPLIED"; return; }
  case "$m" in ann|env|order|pick|leaf|both|unlet|meet) top=Run ;; value|need) top=Canon ;; label|plus) top=Data ;; arms|fld|kind|lets) top=Sound ;; lamdata|efqv|prjq) top=Progress ;; wait|unstick) top=Lanes ;; held|lanes0) top=Cost ;; slower) top=Div ;; deadvar|field|unused|anylam) top=Erased ;; *) top=Preserved ;; esac
  "$root/impl/lim.sh" 900 "$bend" "impl/proof/$top.bend" > "$out/$m.log" 2>&1
  v="$(head -1 "$out/$m.log")"
  [ "$v" = "SOME PROOFS FAIL" ] && echo "$m: refused ($(grep -m1 '^Location' "$out/$m.log"))" || echo "$m: NOT REFUSED ($v)"
}
export -f one mut; export root bend out
printf '%s\n' lin labels split hit beta var ann env order pick leaf both unlet meet value need label plus arms fld kind lets lamdata efqv prjq wait unstick held lanes0 slower deadvar field unused anylam | xargs -P "$(nproc)" -I{} bash -c 'one {}' | sort | tee "$out/all"
n=$(grep -c ': refused' "$out/all")
echo "$n of 34 mutants of Spec.bend refused"
rm -rf "$out"
[ "$n" = 34 ]

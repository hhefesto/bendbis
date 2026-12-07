#!/usr/bin/env bash
# Mutants of the proofs of `joins`, `equal`, `preserved`, `run`, `empty`,
# `data`, `sound`, `progress`, `par_answers`, `lanes.more` and `erased`: each is this
# tree with one definition
# wrong, and the module that stands on it (impl/proof/Equal.bend for the
# first seven,
# impl/proof/Preserved.bend for the next seven, impl/proof/Run.bend for the
# next three, impl/proof/Canon.bend for the next two, impl/proof/Data.bend
# for the next two, impl/proof/Sound.bend for the next ten,
# impl/proof/Progress.bend for the next three, impl/proof/Lanes.bend for the
# next two, impl/proof/Div.bend for the next, impl/proof/Erased.bend for the
# last four) must then say
# SOME PROOFS FAIL. All at once on every core, each in its own copy of
# impl/proof/, impl/Kernel.bend and Spec.bend. Exits 0 only when every
# mutant is refused.
#   lam     the development keeps a lambda's quantity (it must be the plain one)
#   unfold  the development unfolds a def whose body is not closed
#   closed  the closed check passes every variable
#   comp    the composition of two substitutions counts one too many past both
#   depth   a shift goes inside an instantiation at the wrong depth
#   up      a substitution under a binder forgets to shift (the list is not lifted)
#   stable  an application counts as a form that only steps inside itself
#   weak    weakening does not move the variables up
#   inst    an instantiation moves the variables past its own up
#   under   under a binder, the binder's type is not substituted
#   labels  a set of labels fits a smaller one
#   domain  function types fit with their domains the same way round as their codomains
#   body    a lambda's body is typed without its variable
#   fit     beta uses the argument at the lambda's domain without the fit
#   hole    a step into an argument is taken for one into its function
#   back    a walk's leaf is said to compute to the call, not the call to it
#   values  the values a tree's lambdas took are one substitution, outermost first
#   form    a label's type is said to have the form of a function type
#   node    a walk that needs more arguments is said to stop at any term
#   pairs   a pair type is counted with the kinds and the function types
#   left    the meet of 2n and d is said to be 2n
# and the kernel made wrong (impl/Kernel.bend), which the proof of `sound`
# must refuse:
#   kbeta   a lambda that fires drops its argument
#   kteq    two lambdas of two quantities are taken for one text
#   kcalls  two calls are compared with no look at their arguments' quantities
#   kqge    a meet on the left is at least h where one side is
#   kenu    a set of labels fits a smaller one
#   klam    a lambda checks at a function type of any liveness
#   kmat    a label match's other cases are checked at the whole set
#   krfl    {==} checks at any equation
#   kclosed every body is taken for closed
#   klet    a + let's value may be of any type
# and the proof of `progress` made wrong:
#   pstuck  a walk that is stuck counts as one that is not
#   punused a term a lambda took may be no value though its variable runs
#   pbodies every body is taken for affine
# and the proofs of `par_answers` and of `lanes.more` made wrong:
#   xframe  a live pair's first field is taken for a frame on every lane too
#   xapx    a call's argument is taken for a frame whatever its function is
#   xbehind two counts with the same quotient need not have the second as far to go
# and of the proof of `erased`:
#   eflag   an argument that stands as nothing in the erasure may be live
#   equiet  a variable is quiet in a term whether it runs or not
#   egood   a good term need not be affine
#   elift   under a binder the values are not shifted
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
bend="${BEND:-$(cd "$root" && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
out="$(mktemp -d)"
mut() {
  case "$1" in
    lam)    sed -i 's|^      S.Lam{S.q.lin(q), dev(bk, f)}$|      S.Lam{q, dev(bk, f)}|' impl/proof/Dev.bend ;;
    unfold) sed -i 's|^      Bool.pick(S.Tm, C.cl(v, 0n), v, S.Ref{k})$|      Bool.pick(S.Tm, True{}, v, S.Ref{k})|' impl/proof/Dev.bend ;;
    closed) sed -i '/^def cl(/,/^$/ s|^      Nat.is_lt(i, d)$|      True{}|' impl/proof/Closed.bend ;;
    comp)   sed -i '/^def cn(/,/^$/ s|^      1n+cn(p, \[\], m)$|      1n+1n+cn(p, [], m)|' impl/proof/Sub.bend ;;
    depth)  sed -i 's|I.shift.inst(g, y, dp)|I.shift.inst(g, y, 1n+dp)|' impl/proof/ParSub.bend ;;
    up)     sed -i 's|^def up(-bk: S.Book, ts: List<&2, S.Tm>, us: List<&2, S.Tm>, pl: ParL<bk, ts, us>) -> ParL<bk, S.Var{0n} <> S.sb.lift(ts), S.Var{0n} <> S.sb.lift(us)>:$|def up(-bk: S.Book, ts: List<\&2, S.Tm>, us: List<\&2, S.Tm>, pl: ParL<bk, ts, us>) -> ParL<bk, S.Var{0n} <> ts, S.Var{0n} <> us>:|' impl/proof/ParSub.bend ;;
    stable) sed -i 's|Bool.or(Nat.is_eq(n, 8n), Nat.is_eq(n, 18n))|Nat.is_eq(n, 18n)|' impl/proof/Conv.bend ;;
    weak)   sed -i 's|^  RenOk.wk{-X: S.Tm, es: {s == S.Sb{\[\], 1n} : S.Sb}|  RenOk.wk{-X: S.Tm, es: {s == S.Sb{[], 0n} : S.Sb}|' impl/proof/TSub.bend ;;
    inst)   sed -i 's|^  SubOk.inst{v: S.Tm, A: S.Tm, dv: S.Typed<bk, D, v, A>, es: {s == S.Sb{\[v\], 0n} : S.Sb}|  SubOk.inst{v: S.Tm, A: S.Tm, dv: S.Typed<bk, D, v, A>, es: {s == S.Sb{[v], 1n} : S.Sb}|' impl/proof/TSub.bend ;;
    under)  sed -i '/^  SubOk.up{/ s|eD: {D == S.sub(A, s0) <> D0 : List<&2, S.Tm>}|eD: {D == A <> D0 : List<\&2, S.Tm>}|' impl/proof/TSub.bend ;;
    labels) sed -i 's|^  At.enu{ks: List<&2, Nat>, js: List<&2, Nat>, mm: {S.within(ks, js) == True{} : Bool}|  At.enu{ks: List<\&2, Nat>, js: List<\&2, Nat>, mm: {S.within(js, ks) == True{} : Bool}|' impl/proof/Fit.bend ;;
    domain) sed -i 's|^  At.all{q: S.Q, A: S.Tm, B: S.Tm, C: S.Tm, D: S.Tm, dom: S.Fits<bk, C, A>|  At.all{q: S.Q, A: S.Tm, B: S.Tm, C: S.Tm, D: S.Tm, dom: S.Fits<bk, A, C>|' impl/proof/Fit.bend ;;
    body)   sed -i '/^  GLam{/ s|df: S.Typed<bk, A <> g, f, B>|df: S.Typed<bk, g, f, B>|' impl/proof/Gen.bend ;;
    fit)    sed -i 's|X.inst(bk, g, g2, B2, y, A2, dg, S.Typed.conv{A, ihx, fA})|X.inst(bk, g, g2, B2, y, A2, dg, ihx)|' impl/proof/Preserved.bend ;;
    hole)   sed -i '/^def plug(/,/^$/ s|^      S.Ap{q, f, t}$|      S.Ap{q, t, f}|' impl/proof/Walk.bend ;;
    back)   sed -i '/^def WP(/,/^$/ s|^      S.Pars<bk, a, t>$|      S.Pars<bk, t, a>|' impl/proof/Walk.bend ;;
    form)   sed -i '/^def vt(/,/^$/ { /^    case S.Lab{l}:$/ { n; s|12n|6n| } }' impl/proof/Canon.bend ;;
    node)   sed -i '/^  Took{/ s|tk: {S.takes(u) == True{} : Bool}|tk: {S.takes(u) == S.takes(u) : Bool}|' impl/proof/Walk.bend ;;
    pairs)  sed -i '/^def k46(/,/^$/ s|Nat.is_eq(n, 6n)|Nat.is_eq(n, 9n)|' impl/proof/Data.bend ;;
    left)   sed -i '/^  QM.r{/ s|e: {S.qmin(c, d) == d : S.Tm}|e: {S.qmin(c, d) == c : S.Tm}|' impl/proof/Kinds.bend ;;
    values) sed -i '/^def env.inst(/ s|== S.sub(f, S.Sb{x <> vs, 0n}) : S.Tm}:$|== S.sub(f, S.Sb{List.append(\&2, S.Tm, vs, [x]), 0n}) : S.Tm}:|' impl/proof/Walk.bend ;;
    kbeta)  sed -i 's|^      ES{b, x <> e, xs}$|      ES{b, e, xs}|' impl/Kernel.bend ;;
    kteq)   sed -i 's|^      Bool.and(Nat.is_eq(T.tag(b), 7n), Bool.and(S.q.eq(q, T.cq(b)), teq(f, T.c1(b))))$|      Bool.and(Nat.is_eq(T.tag(b), 7n), teq(f, T.c1(b)))|' impl/Kernel.bend ;;
    kcalls) sed -i 's|^      calls.go(Bool.and(Nat.is_eq(T.tag(b), 8n), S.q.eq(q, T.cq(b))), calls(bk, f, T.c1(b)), x, T.c2(b))$|      calls.go(Nat.is_eq(T.tag(b), 8n), calls(bk, f, T.c1(b)), x, T.c2(b))|' impl/Kernel.bend ;;
    kqge)   sed -i 's|^      Bool.and(cv(g, bk, QG{a, h}), cv(g, bk, QG{b, h}))$|      Bool.or(cv(g, bk, QG{a, h}), cv(g, bk, QG{b, h}))|' impl/Kernel.bend ;;
    kenu)   sed -i 's|^      S.within(ks, js)$|      S.within(js, ks)|' impl/Kernel.bend ;;
    klam)   sed -i 's|^      and3(S.same(S.q.live(p), S.q.live(q)), tc(g, bk, TC{c, on2(q, D), S.T2()}), tc(g, bk, TC{D <> c, b, B}))$|      and3(True{}, tc(g, bk, TC{c, on2(q, D), S.T2()}), tc(g, bk, TC{D <> c, b, B}))|' impl/Kernel.bend ;;
    kmat)   sed -i 's|tc(g, bk, TC{c, m, S.All{q, S.Enu{S.del(ks, k)}, P}})|tc(g, bk, TC{c, m, S.All{q, S.Enu{ks}, P}})|' impl/Kernel.bend ;;
    krfl)   sed -i 's|^      yes(cv(g, bk, CV{a, b}))$|      yes(True{})|' impl/Kernel.bend ;;
    kclosed) sed -i 's|^      Bool.and(teq(S.shift(v, 0n, 1n), v), closed(r))$|      closed(r)|' impl/Kernel.bend ;;
    klet)   sed -i '/^def on2(/,/^$/ s|^      D$|      S.Enu{[]}|' impl/Kernel.bend ;;
    pstuck) sed -i '/^def NS(/,/^$/ { /^    case S.Stuck{}:$/ { n; s|Empty|Unit| } }' impl/proof/Progress.bend ;;
    punused) sed -i '/^def eok(/,/^$/ s|Nat.is_eq(S.uses(t, i), 0n)|True{}|' impl/proof/Progress.bend ;;
    pbodies) sed -i '/^def affs(/,/^$/ s|^      Bool.and(S.affine(v), affs(r))$|      affs(r)|' impl/proof/Progress.bend ;;
    xframe) sed -i '/^def fr.ok(/,/^$/ s|^      Bool.and(S.q.live(q), Bool.not(p))$|      S.q.live(q)|' impl/proof/Frame.bend ;;
    xapx)   sed -i '/^def fr.ok(/,/^$/ s|^      Bool.and(S.q.live(q), S.val(f, False{}, bk))$|      S.q.live(q)|' impl/proof/Frame.bend ;;
    xbehind) sed -i '/^  Same{/ s|+h1: {Nat.is_le(m, m2) == True{} : Bool}|+h1: {Nat.is_le(m, m) == True{} : Bool}|' impl/proof/Div.bend ;;
    eflag)  sed -i '/^def okf(/,/^$/ s|Bool.or(fl, Bool.not(S.q.live(q)))|True{}|' impl/proof/Erased.bend ;;
    equiet) sed -i '/^def quiet(/,/^$/ s|Bool.or(w, Nat.is_eq(cu(l, t, j), 0n))|True{}|' impl/proof/Uses.bend ;;
    egood)  sed -i '/^def good(/,/^$/ s|^  Bool.and(Cl.cl(t, 0n), S.affine(t))$|  Cl.cl(t, 0n)|' impl/proof/Keep.bend ;;
    elift)  sed -i '/^def lft(/,/^$/ s|FE{fl, S.shift(x, 0n, 1n)} <> lft(r)|FE{fl, x} <> lft(r)|' impl/proof/Ers.bend ;;
  esac
}
one() {
  m="$1"; d="$out/$m"; mkdir -p "$d/impl"
  cp "$root/Spec.bend" "$d/" && cp -r "$root/impl/proof" "$d/impl/" && cp "$root/impl/Kernel.bend" "$d/impl/"
  cd "$d"; before="$(cat impl/proof/*.bend impl/Kernel.bend | cksum)"
  mut "$m"
  [ "$before" = "$(cat impl/proof/*.bend impl/Kernel.bend | cksum)" ] && { echo "$m: NOT APPLIED"; return; }
  case "$m" in lam|unfold|closed|comp|depth|up|stable) top=Equal ;; hole|back|values) top=Run ;; form|node) top=Canon ;; pairs|left) top=Data ;; k*) top=Sound ;; pstuck|punused|pbodies) top=Progress ;; xframe|xapx) top=Lanes ;; xbehind) top=Div ;; e*) top=Erased ;; *) top=Preserved ;; esac
  "$root/impl/lim.sh" 900 "$bend" "impl/proof/$top.bend" > "$out/$m.log" 2>&1
  v="$(head -1 "$out/$m.log")"
  [ "$v" = "SOME PROOFS FAIL" ] && echo "$m: refused ($(grep -m1 '^Location' "$out/$m.log"))" || echo "$m: NOT REFUSED ($v)"
}
export -f one mut; export root bend out
printf '%s\n' lam unfold closed comp depth up stable weak inst under labels domain body fit hole back values form node pairs left kbeta kteq kcalls kqge kenu klam kmat krfl kclosed klet pstuck punused pbodies xframe xapx xbehind eflag equiet egood elift | xargs -P "$(nproc)" -I{} bash -c 'one {}' | sort | tee "$out/all"
n=$(grep -c ': refused' "$out/all")
echo "$n of 41 mutants refused"
rm -rf "$out"
[ "$n" = 41 ]

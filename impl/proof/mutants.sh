#!/usr/bin/env bash
# Mutants of the proofs of `joins` and `equal`: each is this tree with one
# definition wrong, and impl/proof/Equal.bend, which stands on all of them,
# must then say SOME PROOFS FAIL. All at once on every core, each in its own
# copy of impl/proof/ and Spec.bend. Exits 0 only when every mutant is
# refused.
#   lam     the development keeps a lambda's quantity (it must be the plain one)
#   unfold  the development unfolds a def whose body is not closed
#   closed  the closed check passes every variable
#   comp    the composition of two substitutions counts one too many past both
#   depth   a shift goes inside an instantiation at the wrong depth
#   up      a substitution under a binder forgets to shift (the list is not lifted)
#   stable  an application counts as a form that only steps inside itself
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
  esac
}
one() {
  m="$1"; d="$out/$m"; mkdir -p "$d/impl"
  cp "$root/Spec.bend" "$d/" && cp -r "$root/impl/proof" "$d/impl/"
  cd "$d"; before="$(cat impl/proof/*.bend | cksum)"
  mut "$m"
  [ "$before" = "$(cat impl/proof/*.bend | cksum)" ] && { echo "$m: NOT APPLIED"; return; }
  "$root/impl/lim.sh" 900 "$bend" impl/proof/Equal.bend > "$out/$m.log" 2>&1
  v="$(head -1 "$out/$m.log")"
  [ "$v" = "SOME PROOFS FAIL" ] && echo "$m: refused ($(grep -m1 '^Location' "$out/$m.log"))" || echo "$m: NOT REFUSED ($v)"
}
export -f one mut; export root bend out
printf '%s\n' lam unfold closed comp depth up stable | xargs -P "$(nproc)" -I{} bash -c 'one {}' | sort | tee "$out/all"
n=$(grep -c ': refused' "$out/all")
echo "$n of 7 mutants refused"
rm -rf "$out"
[ "$n" = 7 ]

#!/usr/bin/env bash
# Mutants of the adjunction: each is this branch's tree with one thing
# wrong, and impl/adj/PROOF.bend must then say SOME PROOFS FAIL. All at
# once on every core, each in its own copy of the tree. Exits 0 only when
# every mutant is refused.
#   open    a law left with no proof (tri.F)
#   lines   the text's lowering rewrites every line, not only `import F64`
#   alias   the command's linker names F64's file by the file's own `as`
#   greedy  the fold lowers every import that is not Base's
#   false   a law claims F(G(q)) is q for every q
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/../.." && pwd)"
bend="${BEND:-$(cd "$root" && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
out="$(mktemp -d)"
mut() {
  case "$1" in
    open)   sed -i '/^def A\.tri\.F(u):$/,/^$/d' impl/adj/PROOF.bend ;;
    lines)  sed -i 's|  Bool.pick(String, is.f64(l), "import " ++ lib ++ " as F64", l)|  "import " ++ lib ++ " as F64"|' impl/Lower.bend ;;
    alias)  sed -i 's|      \[Imp{home ++ "/lib/F64.bend", "F64"}\]|      [Imp{home ++ "/lib/F64.bend", as}]|' impl/Main.bend ;;
    greedy) sed -i '/^def imp.low(/,/^$/ s|^      A.DImp{p, as}$|      A.DImp{lib, "F64"}|' impl/adj/Fold.bend ;;
    false)  printf '\nlaw FG.id:\n  for b: C.Bb\n  {C.F(C.G(b)) == b : C.Bb}\n' >> impl/adj/LAWS.bend
            printf '\ndef A.FG.id(b):\n  {==}\n' >> impl/adj/PROOF.bend ;;
  esac
}
one() {
  m="$1"; d="$out/$m"; mkdir -p "$d"
  (cd "$root" && tar cf - --exclude=./.git --exclude=./impl/bin --exclude=./impl/test .) | (cd "$d" && tar xf -)
  cd "$d"; before="$(cat impl/adj/*.bend impl/Lower.bend impl/Main.bend | cksum)"
  mut "$m"
  [ "$before" = "$(cat impl/adj/*.bend impl/Lower.bend impl/Main.bend | cksum)" ] && { echo "$m: NOT APPLIED"; return; }
  "$root/impl/lim.sh" 900 "$bend" impl/adj/PROOF.bend --check-only > "$out/$m.log" 2>&1
  v="$(head -1 "$out/$m.log")"
  [ "$v" = "SOME PROOFS FAIL" ] && echo "$m: refused ($(grep -m1 '^Location' "$out/$m.log"))" || echo "$m: NOT REFUSED ($v)"
}
export -f one mut; export root bend out
printf '%s\n' open lines alias greedy false | BENDBIS_MEM="${BENDBIS_MEM:-8G}" xargs -P "$(nproc)" -I{} bash -c 'one {}' | tee "$out/all"
n=$(grep -c ': refused' "$out/all")
echo "$n of 5 mutants refused"
rm -rf "$out"
[ "$n" = 5 ]

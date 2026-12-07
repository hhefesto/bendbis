#!/usr/bin/env bash
# The adjunction's proofs, checked: every module of impl/adj/ on its own
# with `bend --verdict`, all at once on every core, then PROOF.bend, which
# holds each law of LAWS.bend to its proof. Prints a line a module and
# exits 0 only when every one says ALL PROOFS CHECK.
# (Ex.bend, Witness.bend and PROOF.bend compute a parse in the kernel:
# about a minute each; the rest take seconds.)
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
bend="${BEND:-$(cd "$here/../.." && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
out="$(mktemp -d)"
one() {
  m="$1"; s=$(date +%s)
  "$here/../lim.sh" 900 "$bend" "$here/$m.bend" --verdict > "$out/$m" 2>&1
  echo "$m: $(head -1 "$out/$m") ($(( $(date +%s) - s )) s)"
}
export -f one; export here bend out
printf '%s\n' Cat Functor Fold Square Back Adj Ex Witness PROOF | BENDBIS_MEM="${BENDBIS_MEM:-8G}" xargs -P "$(nproc)" -I{} bash -c 'one {}' | tee "$out/all"
n=$(grep -c ': ALL PROOFS CHECK' "$out/all")
echo "$n of 9 check; laws: $(grep -c '^law ' "$here/LAWS.bend"), proofs: $(grep -c '^def A\.' "$here/PROOF.bend")"
rm -rf "$out"
[ "$n" = 9 ]

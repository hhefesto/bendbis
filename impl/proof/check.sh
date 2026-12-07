#!/usr/bin/env bash
# The proofs of Bend's laws, checked: every module of impl/proof/ on its
# own with `bend --verdict`, all at once on every core; then the gate
# (test/gate.sh: PROOF.bend against the laws it fills); and that the five
# modules a script prints (ParSub.bend by par.sh, Dev.bend by dev.sh,
# TSub.bend by tsub.sh, Gen.bend by gen.sh, Preserved.bend by sr.sh) are
# what the script prints. Prints a line a module and exits 0 only when
# every one says ALL PROOFS CHECK, the gate does, and the five are the same.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
bend="${BEND:-$(cd "$here/../.." && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
out="$(mktemp -d)"
one() {
  m="$1"; s=$(date +%s%N)
  "$here/../lim.sh" 900 "$bend" "$here/$m.bend" --verdict > "$out/$m" 2>&1
  echo "$m: $(head -1 "$out/$m") ($(( ($(date +%s%N) - s) / 1000000 )) ms)"
}
export -f one; export here bend out
mods="$(cd "$here" && ls *.bend | sed 's/\.bend$//')"
total=$(echo "$mods" | wc -l)
echo "$mods" | xargs -P "$(nproc)" -I{} bash -c 'one {}' | sort | tee "$out/all"
n=$(grep -c ': ALL PROOFS CHECK' "$out/all")
same=0
"$here/par.sh" | cmp -s - "$here/ParSub.bend" && "$here/dev.sh" | cmp -s - "$here/Dev.bend" && "$here/tsub.sh" | cmp -s - "$here/TSub.bend" && "$here/gen.sh" | cmp -s - "$here/Gen.bend" && "$here/sr.sh" | cmp -s - "$here/Preserved.bend" && same=1
gate="$(BEND="$bend" bash "$here/../test/gate.sh" 2>&1 | tee "$out/gate" | tail -1)"
echo "$n of $total modules check; the five scripts print their modules: $([ $same = 1 ] && echo same || echo DIFFER)"
grep '^laws' "$out/gate"
echo "gate: $gate"
rm -rf "$out"
[ "$n" = "$total" ] && [ "$same" = 1 ] && [ "$gate" = "ALL PROOFS CHECK" ]

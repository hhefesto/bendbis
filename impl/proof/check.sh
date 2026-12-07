#!/usr/bin/env bash
# The proofs of Bend's laws, checked: every module of impl/proof/ on its
# own with `bend --verdict`, all at once on every core; then the gate
# (test/gate.sh: PROOF.bend against the laws it fills); and that the eighteen
# modules a script prints (ParSub.bend by par.sh, Dev.bend by dev.sh,
# TSub.bend by tsub.sh, Gen.bend by gen.sh, Preserved.bend by sr.sh,
# KEq.bend by keq.sh, Wnf.bend by wnf.sh, KConv.bend by kconv.sh, Sound.bend
# by sound.sh, Gen2.bend by gen2.sh, Progress.bend by prog.sh, Val.bend by
# val.sh, Frame.bend by frame.sh, Lanes.bend by lanes.sh, Uses.bend by
# uses.sh, Keep.bend by keep.sh, Ers.bend by ers.sh, Erased.bend by erased.sh) are
# what the script prints. Prints a line a module and exits 0 only when
# every one says ALL PROOFS CHECK, the gate does, and the eighteen are the same.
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
"$here/par.sh" | cmp -s - "$here/ParSub.bend" && "$here/dev.sh" | cmp -s - "$here/Dev.bend" && "$here/tsub.sh" | cmp -s - "$here/TSub.bend" && "$here/gen.sh" | cmp -s - "$here/Gen.bend" && "$here/sr.sh" | cmp -s - "$here/Preserved.bend" \
  && "$here/keq.sh" | cmp -s - "$here/KEq.bend" && "$here/wnf.sh" | cmp -s - "$here/Wnf.bend" && "$here/kconv.sh" | cmp -s - "$here/KConv.bend" && "$here/sound.sh" | cmp -s - "$here/Sound.bend" \
  && "$here/gen2.sh" | cmp -s - "$here/Gen2.bend" && "$here/prog.sh" | cmp -s - "$here/Progress.bend" \
  && "$here/val.sh" | cmp -s - "$here/Val.bend" && "$here/frame.sh" | cmp -s - "$here/Frame.bend" && "$here/lanes.sh" | cmp -s - "$here/Lanes.bend" \
  && "$here/uses.sh" | cmp -s - "$here/Uses.bend" && "$here/keep.sh" | cmp -s - "$here/Keep.bend" && "$here/ers.sh" | cmp -s - "$here/Ers.bend" && "$here/erased.sh" | cmp -s - "$here/Erased.bend" && same=1
gate="$(BEND="$bend" bash "$here/../test/gate.sh" 2>&1 | tee "$out/gate" | tail -1)"
echo "$n of $total modules check; the eighteen scripts print their modules: $([ $same = 1 ] && echo same || echo DIFFER)"
grep '^laws' "$out/gate"
echo "gate: $gate"
rm -rf "$out"
[ "$n" = "$total" ] && [ "$same" = 1 ] && [ "$gate" = "ALL PROOFS CHECK" ]

#!/usr/bin/env bash
# The measured laws, on this branch's own programs: checking times, run
# times on one core and on every core, cells taken and freed, against
# upstream bend. Best wall time of five runs each. Needs clang on PATH.
# Every process runs under impl/lim.sh (120 seconds, 4G); the wrapper
# costs about 15 ms a run, on both sides.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$here/../.."
bend="${BEND:-$(cd "$root" && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
bb="$here/../bin/bendbis"
lim="$here/../lim.sh"
export BENDBIS_TIME=120
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
best() { local b=999999 s; for i in 1 2 3 4 5; do s=$( { TIMEFORMAT=%R; time "$@" >/dev/null 2>&1; } 2>&1 ); b=$(awk -v a="$s" -v b="$b" 'BEGIN { print (a < b) ? a : b }'); done; echo "$b"; }
n="$(nproc)"
echo "machine: $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ //'), $n cores"
echo "== checking (--check-only), seconds"
for f in impl/test/cases/ok_d.bend Spec.bend impl/Bend.bend PROOF.bend; do
  echo "$f: bendbis $(best "$bb" "$root/$f" --check-only), upstream $(best "$lim" 120 "$bend" "$root/$f" --check-only)"
done
echo "== running, seconds (bendbis: OUT --threads N; upstream: OUT +RTS --threads N)"
for p in loop pow2 tree; do
  "$bb" "$here/bench/$p.bend" -o "$tmp/$p.bb" >/dev/null 2>&1
  "$lim" 120 "$bend" "$here/bench/$p.bend" -o "$tmp/$p.up" >/dev/null 2>&1
  echo "$p: bendbis 1 core $(best "$lim" 120 "$tmp/$p.bb" --threads 1), $n cores $(best "$lim" 120 "$tmp/$p.bb" --threads "$n"); upstream 1 core $(best "$lim" 120 "$tmp/$p.up" +RTS --threads 1), $n cores $(best "$lim" 120 "$tmp/$p.up" +RTS --threads "$n"); $("$lim" 120 "$tmp/$p.bb" --threads "$n" --cells 2>&1 >/dev/null)"
done
echo "== building pow2 (-o), seconds: bendbis $(best "$bb" "$here/bench/pow2.bend" -o "$tmp/x.bb"), upstream $(best "$lim" 120 "$bend" "$here/bench/pow2.bend" -o "$tmp/x.up")"

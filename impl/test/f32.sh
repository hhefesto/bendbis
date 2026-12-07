#!/usr/bin/env bash
# F32 and arrays, built: each program of test/f32/ and ana's matrix
# product on its small shapes (test/ana/gemm_f32_cases.bend) is built by
# upstream bend and by bendbis, and run on one thread and on every
# thread; bendbis's is also run with the GPU lane's code on one core
# (--gpu sim: the expansion, the tasks, the device's defs, here), at the
# default lanes and at 4 (then the forks themselves are tasks). A program
# agrees when the six outputs are the same bytes. (Where it is only
# checked, an F32 operation has no step: `bendbis FILE` without -o does
# not compute one, as upstream's does not.) The programs are built and
# run at once, one a core. Needs clang on PATH (nix develop).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
bend="${BEND:-$(cd "$here/../.." && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
bb="$here/../bin/bendbis"
out="$(mktemp -d)"; trap 'rm -rf "$out"' EXIT
export BENDBIS_MEM=2G BENDBIS_TIME=120 NIX_HARDENING_ENABLE=
one() {
  f="$1"; n="$(basename "$f" .bend)"; d="$out/$n"; mkdir -p "$d"; cp "$(dirname "$f")"/*.bend "$d/"
  ( cd "$d" && timeout 120 "$bend" "$n.bend" -o "$n.up" > up.log 2>&1 ) || { echo "DIFFER  $n (upstream did not build it)"; return; }
  ( cd "$d" && "$bb" "$n.bend" -o "$n.bb" > bb.log 2>&1 ) || { echo "DIFFER  $n (bendbis did not build it: $(grep -v '^bendbis: these' "$d/bb.log" | head -c 200))"; return; }
  timeout 60 "$d/$n.up" +RTS --gpu off --threads 1 > "$d/u1" 2>&1; timeout 60 "$d/$n.up" +RTS --gpu off > "$d/un" 2>&1
  timeout 60 "$d/$n.bb" --gpu off --threads 1 > "$d/b1" 2>&1; timeout 60 "$d/$n.bb" --gpu off > "$d/bn" 2>&1
  timeout 60 "$d/$n.bb" --gpu sim --gpu-stats > "$d/bs" 2> "$d/bs.err"; timeout 60 "$d/$n.bb" --gpu sim --gpu-lanes 4 > "$d/b4" 2>&1
  # how many of its `!` calls the lane took, and how many it left to the CPU
  lane="$(sed -n 's/.*! calls on it \([0-9]*\), on the CPU \([0-9]*\);.*/\1 on the lane, \2 on the CPU/p' "$d/bs.err")"
  if [ -s "$d/u1" ] && cmp -s "$d/u1" "$d/un" && cmp -s "$d/u1" "$d/b1" && cmp -s "$d/u1" "$d/bn" && cmp -s "$d/u1" "$d/bs" && cmp -s "$d/u1" "$d/b4"; then echo "agree   $n ($(wc -l < "$d/u1") lines; one thread, every thread, the GPU lane's code here at two widths; its ! calls: ${lane:-none})"
  else echo "DIFFER  $n (upstream: $(head -c 60 "$d/u1") | bendbis: $(head -c 60 "$d/b1") | every thread: $(head -c 60 "$d/bn") | sim: $(head -c 60 "$d/bs") | sim, 4 lanes: $(head -c 60 "$d/b4"))"; fi
}
export -f one; export bend bb out
{ ls "$here"/f32/*.bend; echo "$here/ana/gemm_f32_cases.bend"; echo "$here/ana/gemm_f32.bend"; } | xargs -P "$(nproc)" -I{} bash -c 'one {}' | sort

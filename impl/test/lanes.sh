#!/usr/bin/env bash
# lanes.sh [OUT.tsv]: bendbis against vanilla upstream bend, lane by lane.
# Each program below is built by both (bendbis FILE -o; bend FILE -o) and
# run on one thread and on every thread; the two answers must be the same
# bytes; a time is the best wall time of 5 runs (of 20 where a run takes
# under 50 ms, of 3 where it takes
# over 3 s, of 1 over 10 s). A row is won when bendbis's time is under
# upstream's. The `!` of a program runs on the CPU here (--gpu off on both
# sides): the GPU lane is timed where there is an NVIDIA card (test/gpu/).
# gemmf_* is ana's own matrix product (ana/Gemm.bend, on F32 and one
# Array<F32>, as ana has it); a program's `import ./X.bend` goes with it.
#   LANES_ONLY: a regex of program names to run (default: all)
#   LANES_BIG=1: the largest sizes too
# Both are built with no nixpkgs hardening (NIX_HARDENING_ENABLE empty: this
# flake's clang is nixpkgs' wrapper, which would add a stack protector and
# register zeroing to upstream's binary alone; bendbis turns them off for its
# own); LANES_AS_PACKAGED=1 leaves upstream's build as the wrapper makes it.
# The whole run is one scope under impl/lim.sh's memory cap (4G, no swap).
# Needs clang on PATH (nix develop).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$here/../.."
if [ -z "${LANES_IN:-}" ]; then LANES_IN=1 exec "$here/../lim.sh" "${LANES_TIME:-7200}" bash "${BASH_SOURCE[0]}" "$@"; fi
bend="${BEND:-$(cd "$root" && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
bb="$here/../bin/bendbis.bin"
export BENDBIS_HOME="$here/.."
out="${1:-/dev/null}"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
n="$(nproc)"
T="${LANES_T:-300}"
# name, source (under impl/test), what main calls there, what it calls at this size
progs="
loop bench/loop - -
pow2_22 gpu/pow2 pow2!(22n pow2!(22n
pow2_26 gpu/pow2 pow2!(22n pow2!(26n
tree_16 gpu/tree tree!(16n tree!(16n
tree_20 gpu/tree tree!(16n tree!(20n
collatz_18 gpu/collatz range!(18n range!(18n
collatz_22 gpu/collatz range!(18n range!(22n
mix_7 gpu/mix tri!(7n tri!(7n
mix_10 gpu/mix tri!(7n tri!(10n
gemm_7 ana/gemm gemm!(8n,_5n) gemm!(10n,_7n)
gemm_8 ana/gemm gemm!(8n,_5n) gemm!(12n,_8n)
gemm8_7 ana/gemm8 gemm!(8n,_5n) gemm!(10n,_7n)
gemm8_8 ana/gemm8 gemm!(8n,_5n) gemm!(12n,_8n)
scan_14 ana/scan scan!(8n,_10n) scan!(10n,_14n)
scan_18 ana/scan scan!(8n,_10n) scan!(12n,_18n)
gemmf_512 ana/gemm_f32 run(18n,_256,_6n,_4n) run(20n,_512,_8n,_4n)
gemmf_1024 ana/gemm_f32 run(18n,_256,_6n,_4n) run(22n,_1024,_8n,_4n)
"
big="
pow2_30 gpu/pow2 pow2!(22n pow2!(30n
tree_24 gpu/tree tree!(16n tree!(24n
collatz_26 gpu/collatz range!(18n range!(26n
"
[ "${LANES_BIG:-}" = 1 ] && progs="$progs$big"
# best wall seconds of "$@", to the tenth of a millisecond (the shell's clock around the run):
# 20 runs where the first takes under 50 ms, 5 under 3 s, 3 under 10 s, else that one; the first run's answer goes to $ans
now() { echo "${EPOCHREALTIME/[.,]/}"; }
best() {
  local b s t0 t1 i=2 k=5
  t0=$(now); timeout "$T" "$@" > "$ans" 2>/dev/null; t1=$(now); b=$((t1 - t0))
  [ "$b" -lt 50000 ] && k=20
  [ "$b" -gt 3000000 ] && k=3
  [ "$b" -gt 10000000 ] && k=1
  while [ $i -le $k ]; do
    t0=$(now); timeout "$T" "$@" >/dev/null 2>&1; t1=$(now); s=$((t1 - t0))
    [ "$s" -lt "$b" ] && b=$s
    i=$((i + 1))
  done
  awk -v b="$b" 'BEGIN { printf "%.4f", b / 1000000 }'
}
echo "machine: $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ //'), $n threads; upstream: $("$bend" version 2>/dev/null | head -1); $(clang --version | head -1)"
printf 'program\tlane\tbendbis s\tupstream s\tupstream/bendbis\tanswers\t\n' | tee "$out"
won=0; lost=0; bad=0
while read -r p src from to; do
  [ -z "$p" ] && continue
  [ -n "${LANES_ONLY:-}" ] && ! [[ "$p" =~ ${LANES_ONLY} ]] && continue
  [ -f "$here/$src.bend" ] || continue
  from="${from//_/ }"; to="${to//_/ }"
  if [ "$from" = "-" ]; then cp "$here/$src.bend" "$tmp/$p.bend"; else
    awk -v from="$from" -v to="$to" '{ i = index($0, from); if (i) $0 = substr($0, 1, i - 1) to substr($0, i + length(from)); print }' "$here/$src.bend" > "$tmp/$p.bend"
    grep -qF "$to" "$tmp/$p.bend" || { echo "$p: no $to in the source"; bad=$((bad + 1)); continue; }
  fi
  for imp in $(sed -n 's|^import \./\([A-Za-z0-9_]*\.bend\).*|\1|p' "$tmp/$p.bend"); do cp "$here/$(dirname "$src")/$imp" "$tmp/" 2>/dev/null; done
  ( cd "$tmp" && timeout 600 "$bb" "$p.bend" -o "$p.bb" >/dev/null 2>"$p.bb.err" ) || { printf '%s\t-\tBENDBIS DID NOT BUILD IT\t\t\t\t\n' "$p" | tee -a "$out"; bad=$((bad + 1)); continue; }
  ( cd "$tmp" && { [ "${LANES_AS_PACKAGED:-}" = 1 ] || export NIX_HARDENING_ENABLE=; } && timeout 600 "$bend" "$p.bend" -o "$p.up" >/dev/null 2>"$p.up.err" ) || { printf '%s\t-\tUPSTREAM DID NOT BUILD IT\t\t\t\t\n' "$p" | tee -a "$out"; bad=$((bad + 1)); continue; }
  for th in 1 "$n"; do
    ans="$tmp/$p.bb.$th"; tb="$(best "$tmp/$p.bb" --gpu off --threads "$th")"
    ans="$tmp/$p.up.$th"; tu="$(best "$tmp/$p.up" +RTS --gpu off --threads "$th")"
    if cmp -s "$tmp/$p.bb.$th" "$tmp/$p.up.$th" && [ -s "$tmp/$p.up.$th" ]; then same=same; else same=DIFFER; bad=$((bad + 1)); fi
    r="$(awk -v a="$tb" -v b="$tu" 'BEGIN { if (a > 0) printf "%.2f", b / a; else print "-" }')"
    if awk -v a="$tb" -v b="$tu" 'BEGIN { exit !(a < b) }'; then w=won; won=$((won + 1)); else w=LOST; lost=$((lost + 1)); fi
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$p" "$([ "$th" = 1 ] && echo "one thread" || echo "$th threads")" "$tb" "$tu" "$r" "$same" "$w" | tee -a "$out"
  done
done <<< "$progs"
echo "rows won $won, lost $lost; programs or answers wrong $bad"

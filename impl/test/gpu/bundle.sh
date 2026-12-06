#!/usr/bin/env bash
# bundle.sh DIR: what goes to a machine with a card, made here. For each
# program of this directory, at each size below, DIR gets: its source
# (P.bend), what bendbis emits for it (P.c, the host's C; P.gpu.cu, the
# device's file), its answer on one core here (P.one: bendbis's binary,
# --gpu off --threads 1) and upstream bend's own binary's answer here
# (P.up); for the four programs of test/calc, also what the calculus's
# own machine answers (P.calc, by test/calc.sh) and, for two of them, the
# lanes their small trees are run with (P.flags); and box.sh, which builds
# and runs them there. Nothing else goes.
# Every process is under impl/lim.sh. Needs clang on PATH.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$here/../../.."
out="$(mkdir -p "$1" && cd "$1" && pwd)"
bend="${BEND:-$(cd "$root" && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
bb="$here/../../bin/bendbis"
lim="$here/../../lim.sh"
export BENDBIS_TIME=300
# BUNDLE_REUSE=1: keep what DIR already has of the programs, and only take box.sh again
if [ "${BUNDLE_REUSE:-}" = 1 ] && [ -f "$out/tree_8.one" ]; then
  cp "$here/box.sh" "$out/box.sh"
  ( cd "$out" && tar czf bundle.tgz box.sh *.bend *.c *.gpu.cu *.one *.up *.calc *.flags )
  echo "bundle: $out/bundle.tgz, $(du -k "$out/bundle.tgz" | cut -f1) KB, $(tar tzf "$out/bundle.tgz" | wc -l) files (programs kept, box.sh taken again)"
  exit 0
fi
# name, source, what main calls, what it calls at that size
sizes="
tree_8 tree tree!(16n tree!(8n
tree_12 tree tree!(16n tree!(12n
tree_16 tree tree!(16n tree!(16n
tree_20 tree tree!(16n tree!(20n
tree_22 tree tree!(16n tree!(22n
tree_24 tree tree!(16n tree!(24n
pow2_22 pow2 pow2!(22n pow2!(22n
pow2_26 pow2 pow2!(22n pow2!(26n
pow2_30 pow2 pow2!(22n pow2!(30n
collatz_14 collatz range!(18n range!(14n
collatz_18 collatz range!(18n range!(18n
collatz_22 collatz range!(18n range!(22n
collatz_26 collatz range!(18n range!(26n
mix_7 mix tri!(7n tri!(7n
mix_10 mix tri!(7n tri!(10n
two two both(10n both(10n
"
one() {
  local p="$1" src="$2" from="$3" to="$4"
  # the size is the one number in main's call: nothing else of the source changes
  awk -v from="$from" -v to="$to" '{ i = index($0, from); if (i) $0 = substr($0, 1, i - 1) to substr($0, i + length(from)); print }' "$here/$src.bend" > "$out/$p.bend"
  grep -qF "$to" "$out/$p.bend" || { echo "$p: no $to in the source"; return 1; }
  ( cd "$out" && "$bb" "$p.bend" -o "$p" 2>"$p.note" ) || { echo "$p: bendbis failed"; cat "$out/$p.note"; return 1; }
  "$lim" 300 "$out/$p" --gpu off --threads 1 > "$out/$p.one"
  ( cd "$out" && "$lim" 300 "$bend" "$p.bend" -o "$p.upbin" >/dev/null 2>&1 && "$lim" 300 "./$p.upbin" > "$p.up" ) || echo "upstream failed" > "$out/$p.up"
  rm -f "$out/$p" "$out/$p.upbin" "$out/$p.upbin.c" "$out/$p.upbin.gpu"
  echo "$p: one core here $(tr '\n' ' ' < "$out/$p.one")| upstream here $(tr '\n' ' ' < "$out/$p.up")| $(cmp -s "$out/$p.one" "$out/$p.up" && echo same || echo DIFFER) $(cat "$out/$p.note")"
}
export -f one; export here out bend bb lim
# the programs are built and run at once, as many as half the cores: the largest takes one core for a while
echo "$sizes" | grep . | xargs -P "$(( ($(nproc) + 1) / 2 ))" -L 1 bash -c 'one "$0" "$1" "$2" "$3"' | sort
# the programs small enough for the calculus's own machine: the same files, and its answer (P.calc), by test/calc.sh
for n in add sum walk pow2; do one "calc_$n" "../calc/$n" "" ""; done
"$here/../calc.sh" "$out"
# these two are small trees of sums: with the default lanes all of them is expanded on the host, so they go with four
echo "--gpu-lanes 4" > "$out/calc_pow2.flags"; echo "--gpu-lanes 4" > "$out/calc_sum.flags"
cp "$here/box.sh" "$out/box.sh"
( cd "$out" && tar czf bundle.tgz box.sh *.bend *.c *.gpu.cu *.one *.up *.calc *.flags )
echo "bundle: $out/bundle.tgz, $(du -k "$out/bundle.tgz" | cut -f1) KB, $(tar tzf "$out/bundle.tgz" | wc -l) files"

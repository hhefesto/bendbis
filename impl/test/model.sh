#!/usr/bin/env bash
# model.sh: the model is real, on one program. test/calc/forks.bend is
# a tree of 2^n forks; the calculus's own count of its steps (S.took, by
# test/Calc.bend) is taken for n = 1..6, where it is 6*2^n - 4 steps on
# one lane and 5n + 2 rounds on every lane; so its work and span at n =
# 26 are known, and S.time(k, run) = span + (work - span) / (1 + k). The
# compiled program is then timed at n = 26 on one core and on every
# core (best wall time of 5), and each time divided by its S.time.
# Every process is under impl/lim.sh. Needs clang on PATH.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$here/../.."
bend="${BEND:-$(cd "$root" && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
bb="$here/../bin/bendbis"
lim="$here/../lim.sh"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
"$lim" 300 "$bend" "$here/Calc.bend" -o "$tmp/calc" >/dev/null 2>&1 || { echo "Calc.bend did not build"; exit 1; }
ok=1
for n in 1 2 3 4 5 6; do
  sed "s/all(4n)/all(${n}n)/" "$here/calc/forks.bend" > "$tmp/f$n.bend"
  r="$(BENDBIS_MEM=6G "$lim" 300 "$tmp/calc" "$here/../lib/Base.bend" "$tmp/f$n.bend" val $((30 * (1 << n) + 20)) steps 2>&1)"
  w="$(echo "$r" | sed -n 's/^one lane: .* in \([0-9]*\) steps$/\1/p')"; s="$(echo "$r" | sed -n 's/^every lane: .* in \([0-9]*\) rounds$/\1/p')"
  echo "n = $n: the calculus takes $w steps on one lane, $s rounds on every lane (6*2^n - 4 = $((6 * (1 << n) - 4)), 5n + 2 = $((5 * n + 2)))"
  [ "$w" = "$((6 * (1 << n) - 4))" ] && [ "$s" = "$((5 * n + 2))" ] || ok=0
done
[ $ok = 1 ] || { echo "the counts are not 6*2^n - 4 and 5n + 2: nothing is said of n = 26"; exit 1; }
n=26; cores="$(nproc)"
work=$((6 * (1 << n) - 4)); span=$((5 * n + 2))
sed "s/all(4n)/all(${n}n)/" "$here/calc/forks.bend" > "$tmp/big.bend"
( cd "$tmp" && "$bb" big.bend -o big >/dev/null 2>&1 ) || { echo "bendbis did not build it"; exit 1; }
best() { local b=999999 s; for i in 1 2 3 4 5; do s=$( { TIMEFORMAT=%R; time "$lim" 120 "$@" >/dev/null 2>&1; } 2>&1 ); b=$(awk -v a="$s" -v b="$b" 'BEGIN { print (a < b) ? a : b }'); done; echo "$b"; }
t1="$(best "$tmp/big" --threads 1)"; ta="$(best "$tmp/big" --threads "$cores")"
echo "n = $n: work $work steps, span $span rounds; the program answers $("$lim" 120 "$tmp/big" --threads 1)"
awk -v t1="$t1" -v ta="$ta" -v w="$work" -v s="$span" -v c="$cores" 'BEGIN {
  printf "one core: %s s for S.time(0) = %d steps: %.2f ns a step\n", t1, w, t1 * 1e9 / w
  tk = s + (w - s) / c
  printf "%d cores: %s s for S.time(%d) = %d steps: %.2f ns a step\n", c, ta, c - 1, tk, ta * 1e9 / tk }'

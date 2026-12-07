#!/usr/bin/env bash
# calc.sh [DIR]: the compiled lanes against the calculus's own machine,
# on the programs of test/calc (small enough for it). For each: what
# Spec.bend's eval answers for the def `val` on one lane and on every
# lane (test/Calc.bend, built by upstream bend, within the steps given
# below), and what bendbis's binary prints on one core, on every core
# and with the device's code (--gpu sim; a real device only on a machine
# with a card: test/gpu/box.sh). With DIR, the calculus's answer is also
# written to DIR/calc_NAME.calc. Every process is under impl/lim.sh.
# Needs clang on PATH. The calculus's machine is slow: pow2 takes over a
# minute. forks has no `!`: its third run is the CPU's again.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$here/../.."
bend="${BEND:-$(cd "$root" && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
bb="$here/../bin/bendbis"
lim="$here/../lim.sh"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
"$lim" 300 "$bend" "$here/Calc.bend" -o "$tmp/calc" >/dev/null 2>&1 || { echo "Calc.bend did not build"; exit 1; }
one() {
  local n="${1%%:*}" fuel="${1##*:}" c1 ca b1 ba bs
  BENDBIS_MEM=6G "$lim" 900 "$tmp/calc" "$here/../lib/Base.bend" "$here/calc/$n.bend" val "$fuel" > "$tmp/$n.calc" 2>&1
  c1="$(sed -n 's/^one lane: //p' "$tmp/$n.calc" | sed 's/n$//; s/{}$//')"; ca="$(sed -n 's/^every lane: //p' "$tmp/$n.calc" | sed 's/n$//; s/{}$//')"
  ( cd "$tmp" && "$bb" "$here/calc/$n.bend" -o "$n" >/dev/null 2>&1 )
  b1="$("$lim" 60 "$tmp/$n" --gpu off --threads 1 2>&1)"; ba="$("$lim" 60 "$tmp/$n" --gpu off 2>&1)"; bs="$("$lim" 60 "$tmp/$n" --gpu sim 2>&1)"
  echo "$n: the calculus within $fuel steps: one lane $c1, every lane $ca | bendbis: one core $b1, every core $ba, the device's code $bs | $([ -n "$c1" ] && [ "$c1" != None ] && [ "$c1" = "$ca" ] && [ "$c1" = "$b1" ] && [ "$c1" = "$ba" ] && [ "$c1" = "$bs" ] && echo "all the same" || echo DIFFER)"
  [ -n "${out:-}" ] && { [ "$c1" = "$ca" ] && echo "$c1" || echo "the two lanes differ: $c1, $ca"; } > "$out/calc_$n.calc"
  return 0
}
out="${1:-}"
export -f one; export here bb lim tmp out
# at once: the programs do not wait for the slowest
printf '%s\n' add:10 sum:200 walk:700 pow2:1300 forks:120 | xargs -P 5 -I{} bash -c 'one {}' | sort

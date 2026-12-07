#!/usr/bin/env bash
# verdict.sh OUT DIR...: the kernel against the rules, on programs. Each
# file DIR/*.bend is given to bendbis with --check-only (the rules:
# Check.bend) and with --verdict (the rules, then the kernel on every def
# not taken on trust: Kernel.bend), each under BENDBIS_TIME seconds (60)
# and impl/lim.sh's memory cap, JOBS at once (default: every core). One
# line a file in OUT/classes.tsv: DIR/NAME, class, the milliseconds
# --verdict took. A class is
#   same:ALL PROOFS CHECK  both accept
#   same:SOME PROOFS FAIL  the rules refuse (the kernel is then not asked
#                          more than the rules were)
#   KERNEL-REFUSES         the rules accept and the kernel does not
#   kernel-timeout         --verdict ran out of time
#   other:...              anything else, with both first lines
# Then the count of each class. Exits 0 only when no file is in one of the
# last three. Deletes nothing.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BB="${BB:-$here/../bin/bendbis}"
O="$1"; shift; mkdir -p "$O"; export O BB
one() {
  f="$1"; d="$(basename "$(dirname "$f")")"; n="$d/$(basename "$f" .bend)"; k="$O/$d.$(basename "$f" .bend)"
  BENDBIS_TIME="${BENDBIS_TIME:-60}" "$BB" "$f" --check-only > "$k.pl" 2>&1 < /dev/null; pc=$?
  s=$(date +%s%N)
  BENDBIS_TIME="${BENDBIS_TIME:-60}" "$BB" "$f" --verdict > "$k.vd" 2>&1 < /dev/null; vc=$?
  ms=$(( ($(date +%s%N) - s) / 1000000 ))
  p="$(head -n 1 "$k.pl")"; v="$(head -n 1 "$k.vd")"
  if [ "$vc" = 124 ]; then c="kernel-timeout"
  elif [ "$p" = "$v" ]; then c="same:$p"
  elif [ "$p" = "ALL PROOFS CHECK" ]; then c="KERNEL-REFUSES"
  else c="other:$p|$v"
  fi
  printf '%s\t%s\t%s\n' "$n" "$c" "$ms"
}
export -f one
for d in "$@"; do ls "$d"/*.bend; done | xargs -P "${JOBS:-$(nproc)}" -I{} bash -c 'one {}' | sort > "$O/classes.tsv"
cut -f2 "$O/classes.tsv" | sort | uniq -c | sort -rn
echo "files: $(wc -l < "$O/classes.tsv")"
! cut -f2 "$O/classes.tsv" | grep -q '^KERNEL-REFUSES\|^kernel-timeout\|^other:'

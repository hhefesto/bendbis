#!/usr/bin/env bash
# leaf.sh: BENDBIS_LEAF's names (src/Leaf.bend, Em5.bend's c.header). W: a
# new scratch directory; BN: a bend-native (bendbis with the natives).
# leaf/T.bend has lens (live, a segment) and unused (a def no path from
# main reaches). Passes when no name, lens and unused each build (a def
# the program does not use is still a def: DESIGN.md, "leaves"), the C of
# unused the same bytes as with no name (a leaf the program never reaches
# changes nothing), and nosuch (no def's) fails the build with leaf's
# error. Nothing is deleted.
set -u
W=${W:?a new scratch directory}; BN=${BN:?a bend-native}
[ -e "$W" ] && { echo "leaf.sh: $W exists: name a new W" >&2; exit 2; }
G=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$W"; cp "$G/leaf/T.bend" "$W/"
cd "$W" || exit 2
export BEND_NO_TELEMETRY=1 HOME=$W BENDBIS_NATIVE=off
bad=0
for n in none lens unused nosuch; do
  l=$n; [ "$n" = none ] && l=
  BENDBIS_LEAF=$l "$BN" T.bend -o "$n.c" > "$n.log" 2>&1; echo $? > "$n.rc"
done
for n in none lens unused; do
  [ "$(cat $n.rc)" = 0 ] && [ -s $n.c ] || { echo "FAIL $n: rc $(cat $n.rc): $(tail -1 $n.log)"; bad=$((bad + 1)); }
done
cmp -s none.c unused.c || { echo "FAIL unused: its C differs from no name's"; bad=$((bad + 1)); }
[ "$(cat nosuch.rc)" != 0 ] && grep -q 'BENDBIS_LEAF names no def: nosuch' nosuch.log \
  || { echo "FAIL nosuch: rc $(cat nosuch.rc): $(tail -1 nosuch.log)"; bad=$((bad + 1)); }
[ $bad = 0 ] && { echo "leaf.sh: PASS"; exit 0; }
echo "leaf.sh: FAIL ($bad)"; exit 1

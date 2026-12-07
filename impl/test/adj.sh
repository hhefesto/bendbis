#!/usr/bin/env bash
# The adjunction (impl/adj/), measured at the two commands: upstream bend
# and bendbis, every file at once on every core.
#
# For each program Q with the addition (adj/ok_*.bend, adj/no_*.bend),
# G(Q) the text `bendbis lower Q` prints:
#   not-up  upstream refuses Q itself: the addition is one
#   G       upstream on G(Q) says what bendbis says on Q: both refuse, or
#           the same answer (G's square)
#   F       bendbis on G(Q) says what upstream says on G(Q) (F's square,
#           at an upstream program)
#   idem    G(G(Q)) is G(Q), byte for byte
#   G-lib, idem-lib  the same two with the library named by who calls:
#           `bendbis lower Q --lib ./F64.bend`, and what `bendbis lib`
#           prints beside it as F64.bend, in a directory whose names
#           are not plain (d.x/2e), where the absolute path G writes
#           without --lib is one upstream refuses
#   native  the binary `bendbis Q -o` builds prints upstream's answer on
#           G(Q), on one core and on every core (ok_* only; needs clang)
# For each upstream program P (cases/, bench/, calc/, ana/, f32/):
#   eta     G(P) is P, byte for byte
# And adj/core.bend (the model's meaning at impl/adj/Ex.bend's programs)
# prints adj/core.want; `bendbis lib` prints impl/lib/F64.bend (lib same);
# and --lib with a path upstream would not read as an import writes
# nothing and fails (lib refused).
#
# ADJ_MUT=neg or ADJ_MUT=lt: G(Q) imports a copy of impl/lib/F64.bend with
# that operation wrong (neg flips no bit; is_lt compares the other way
# round). A gate
# worth its name then prints DIFFER and exits 1.
#
# Exits 0 only when every row agrees. Each run is under impl/lim.sh.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
bend="${BEND:-$(cd "$here/../.." && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
bb="$here/../bin/bendbis"
lim="$here/../lim.sh"
lib="$(cd "$here/../lib" && pwd)/F64.bend"
# its files are in a directory of plain names: upstream refuses an import
# path with a dot in a directory's name (TMPDIR under nix develop has one)
out="$(mktemp -d "${ADJ_TMP:-/tmp}/adjXXXXXX")"
trap 'rm -rf "$out"' EXIT
mut="${ADJ_MUT:-}"
export BENDBIS_MEM="${BENDBIS_MEM:-1G}" BENDBIS_TIME=60
case "$mut" in
  "")  ;;
  neg) sed 's|F64{(hi .^. 2147483648 : U32), lo}|F64{(hi .^. 0 : U32), lo}|' "$lib" > "$out/F64.bend" ;;
  lt)  sed 's/ && lt.num(x, y)$/ \&\& lt.num(y, x)/' "$lib" > "$out/F64.bend" ;;
  *)   echo "ADJ_MUT: neg or lt"; exit 2 ;;
esac
if [ -n "$mut" ]; then
  cmp -s "$lib" "$out/F64.bend" && { echo "mutant $mut: NOT APPLIED"; exit 2; }
  [ "$("$lim" 60 "$bend" "$out/F64.bend" --check-only 2>&1 | head -1)" = "ALL PROOFS CHECK" ] || { echo "mutant $mut: upstream refuses the mutant itself"; exit 2; }
fi
# what a command says of a file: REFUSED, or its answer
says() { "$lim" 60 "$@" > "$out/s.$$" 2>&1; if [ "$(head -1 "$out/s.$$")" = "SOME PROOFS FAIL" ]; then echo REFUSED; else cat "$out/s.$$"; fi; rm -f "$out/s.$$"; }
row() { [ "$3" = "$4" ] && echo "agree   $1 $2" || echo "DIFFER  $1 $2 ($(echo "$3" | head -c 60 | tr '\n' ' ') | $(echo "$4" | head -c 60 | tr '\n' ' '))"; }
add() {
  f="$1"; n="$(basename "$f" .bend)"; g="$out/$n.low.bend"; u="$g"
  "$bb" lower "$f" > "$g" 2>"$out/$n.low.err"
  "$bb" lower "$g" > "$out/$n.low2.bend" 2>/dev/null
  if [ -n "$mut" ]; then u="$out/$n.mut.bend"; sed "s|^import $lib as F64\$|import $out/F64.bend as F64|" "$g" > "$u"; fi
  q="$(says "$bb" "$f")"; uq="$(says "$bend" "$f")"; ug="$(says "$bend" "$u")"; bg="$(says "$bb" "$u")"
  row "$n" not-up "$uq" REFUSED
  row "$n" G "$ug" "$q"
  row "$n" F "$bg" "$ug"
  cmp -s "$g" "$out/$n.low2.bend" && echo "agree   $n idem" || echo "DIFFER  $n idem"
  cmp -s "$g" "$f" && echo "DIFFER  $n lowered (G left it as it was)"
  gl="$out/d.x/2e/$n.bend"
  "$bb" lower "$f" --lib ./F64.bend > "$gl" 2>/dev/null
  row "$n" G-lib "$(says "$bend" "$gl")" "$q"
  "$bb" lower "$gl" --lib ./F64.bend 2>/dev/null | cmp -s - "$gl" && echo "agree   $n idem-lib" || echo "DIFFER  $n idem-lib"
  case "$n" in ok_*)
    if command -v clang > /dev/null 2>&1; then
      "$bb" "$f" -o "$out/$n.bin" > "$out/$n.build" 2>&1
      row "$n" native-1 "$(says "$out/$n.bin" --threads 1)" "$ug"
      row "$n" native-all "$(says "$out/$n.bin")" "$ug"
    else echo "skipped $n native (no clang on PATH: run under nix develop)"; fi ;;
  esac
}
eta() {
  f="$1"; n="$(basename "$(dirname "$f")")/$(basename "$f" .bend)"
  "$bb" lower "$f" 2>/dev/null | cmp -s - "$f" && echo "agree   $n eta" || echo "DIFFER  $n eta"
}
export -f says row add eta; export bend bb lim lib out mut
# the library beside the lowered files: what `bendbis lib` prints, or the mutant
mkdir -p "$out/d.x/2e"
if [ -n "$mut" ]; then cp "$out/F64.bend" "$out/d.x/2e/F64.bend"; else "$bb" lib > "$out/d.x/2e/F64.bend"; fi
{
  "$bb" lib | cmp -s - "$lib" && echo "agree   lib same" || echo "DIFFER  lib same"
  if "$bb" lower "$here/adj/ok_cmp.bend" --lib ./a.b/F64.bend > "$out/bad.lib" 2>/dev/null || [ -s "$out/bad.lib" ]; then echo "DIFFER  lib refused"; else echo "agree   lib refused"; fi
  ls "$here"/adj/ok_*.bend "$here"/adj/no_*.bend | xargs -P "$(nproc)" -I{} bash -c 'add {}'
  ls "$here"/cases/*.bend "$here"/bench/*.bend "$here"/calc/*.bend "$here"/ana/*.bend "$here"/f32/*.bend | xargs -P "$(nproc)" -I{} bash -c 'eta {}'
  row core model "$("$lim" 120 "$bend" "$here/adj/core.bend" 2>&1)" "$(cat "$here/adj/core.want")"
} | sort > "$out/all"
cat "$out/all"
a=$(grep -c '^agree' "$out/all"); d=$(grep -c '^DIFFER' "$out/all"); s=$(grep -c '^skipped' "$out/all")
echo "== $a agree, $d differ, $s skipped${mut:+ (mutant: $mut)}"
[ "$d" = 0 ] && [ "$s" = 0 ]

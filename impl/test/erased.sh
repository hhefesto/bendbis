#!/usr/bin/env bash
# erased.sh: the law `erased`, run. First the two books of Erased.bend,
# where the law failed while erasure forgot a dead argument that is a
# variable: upstream's checker computes that the rules accept them, then
# they run, compiled: what the checker's three parts say, and a def's
# answer beside its erasure's, step by step. Then books made from numbers
# (ErasedRun.bend), closed and with affine live parts, every def run
# beside its erasure up to 12 steps, or until a term grows past 4,000 nodes:
# ERASED_SEEDS numbers (default 2000000) shared among the cores, each run
# under lim.sh's cap of memory. Exits 0 when the checker says ALL
# PROOFS CHECK, accepts both books, every answer is its erasure's, and no
# book made from a number differs. A test: the law is proved in
# impl/proof/Erased.bend.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
bend="${BEND:-$(cd "$here/../.." && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
lim="$here/../lim.sh"
chk="$("$lim" 300 "$bend" "$here/Erased.bend" --check-only 2>&1 | head -1)"
echo "the rules accept both books, by upstream's checker: $chk"
out="$("$lim" 300 "$bend" "$here/Erased.bend" 2>&1)"
echo "$out"
# a line `within N steps: A | erased: B` with A other than B
unlike="$(echo "$out" | sed -n 's/^  within [0-9]* steps: \(.*\) | erased: \(.*\)$/\1\t\2/p' | awk -F'\t' '$1 != $2' | wc -l)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"$lim" 600 "$bend" "$here/ErasedRun.bend" -o "$tmp/run" > "$tmp/build" 2>&1 || { cat "$tmp/build"; exit 1; }
n="$(nproc)"; seeds="${ERASED_SEEDS:-2000000}"; each=$(( seeds / n ))
seq 0 $(( n - 1 )) | xargs -P "$n" -I{} sh -c "'$lim' 900 '$tmp/run' \$(( {} * $each )) $each 12" | sort > "$tmp/books"
books="$(awk '{ sub(/;.*/, "", $4); b += $4 } END { print b + 0 }' "$tmp/books")"
large="$(sed -n 's/.*nodes: \([0-9]*\);.*/\1/p' "$tmp/books" | awk '{ l += $1 } END { print l + 0 }')"
differ="$(grep -c 'differ: [0-9]' "$tmp/books")"
grep 'differ: [0-9]' "$tmp/books"
echo "books made from $seeds numbers, closed and affine: $books; of them left when a def grew past 4000 nodes: $large; lines of $(wc -l < "$tmp/books") with a book that differs: $differ"
[ "$chk" = "ALL PROOFS CHECK" ] \
  && [ "$(echo "$out" | grep -c 'the checker accepts it: yes (affine yes, the rules yes, the kernel yes)')" = 2 ] \
  && [ "$(echo "$out" | grep -c '^  within ')" = 12 ] && [ "$unlike" = 0 ] \
  && echo "$out" | grep -qx '  within 2 steps: \.5 | erased: \.5' \
  && echo "$out" | grep -qx '  within 40 steps: def 0 on \.5, waiting | erased: def 0 on \.5, waiting' \
  && [ "$(wc -l < "$tmp/books")" = "$n" ] && [ "$books" -gt 0 ] && [ "$differ" = 0 ]

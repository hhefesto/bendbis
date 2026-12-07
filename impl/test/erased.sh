#!/usr/bin/env bash
# erased.sh: the two books of impl/proof/Erased.bend, where the law
# `erased` fails. Upstream's checker computes that the rules accept them
# (the one hypothesis Erased.bend leaves: upstream's kernel runs out of
# fuel on the rules); then the books run, compiled: what the checker's
# three parts say, and a def's answer beside its erasure's, step by step.
# Exits 0 when the checker says ALL PROOFS CHECK, accepts both books, and
# the answers differ where Erased.bend says they do.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
bend="${BEND:-$(cd "$here/../.." && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
lim="$here/../lim.sh"
chk="$("$lim" 300 "$bend" "$here/Erased.bend" --check-only 2>&1 | head -1)"
echo "the rules accept both books, by upstream's checker: $chk"
out="$("$lim" 300 "$bend" "$here/Erased.bend" 2>&1)"
echo "$out"
[ "$chk" = "ALL PROOFS CHECK" ] \
  && [ "$(echo "$out" | grep -c 'the checker accepts it: yes (affine yes, the rules yes, the kernel yes)')" = 2 ] \
  && echo "$out" | grep -qx '  within 2 steps: \.5 | erased: no answer yet' \
  && echo "$out" | grep -qx '  within 40 steps: def 0 on \.5, waiting | erased: the function z => z'

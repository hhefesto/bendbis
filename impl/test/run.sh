#!/usr/bin/env bash
# Same as Bend, on this directory's cases: each file is run by upstream
# bend and by bendbis, at once on every core; a case agrees when both
# accept (and print the same answer) or both refuse (SOME PROOFS FAIL).
# ok_*: upstream accepts; no_*: upstream refuses.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
bend="${BEND:-$(cd "$here/../.." && nix build .#bend --no-link --print-out-paths 2>/dev/null)/bin/bend}"
bb="$here/../bin/bendbis"
out="$(mktemp -d)"
one() {
  f="$1"; n="$(basename "$f" .bend)"
  timeout 60 "$bend" "$f" > "$out/$n.up" 2>&1; echo "$?" >> "$out/$n.up.code"
  timeout 60 "$bb" "$f" > "$out/$n.bb" 2>&1; echo "$?" >> "$out/$n.bb.code"
  u="$(head -1 "$out/$n.up")"; b="$(head -1 "$out/$n.bb")"
  if [ "$u" = "SOME PROOFS FAIL" ] || [ "$b" = "SOME PROOFS FAIL" ]; then
    [ "$u" = "$b" ] && echo "agree   $n (both refuse)" || echo "DIFFER  $n (upstream: $u | bendbis: $b)"
  else
    cmp -s "$out/$n.up" "$out/$n.bb" && echo "agree   $n (same answer)" || echo "DIFFER  $n (upstream: $(head -c 80 "$out/$n.up") | bendbis: $(head -c 80 "$out/$n.bb"))"
  fi
}
export -f one; export bend bb out
ls "$here"/cases/*.bend | xargs -P "$(nproc)" -I{} bash -c 'one {}' | sort
rm -rf "$out"

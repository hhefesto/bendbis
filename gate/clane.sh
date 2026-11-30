#!/usr/bin/env bash
# clane.sh LIST: the tests of LIST (paths from the current directory) that
# upstream's gates/test.ts runs in its C lane: `import Base`, a `main`, no
# effect import but .c ones (a .js twin allowed), and not a test that fails
# (its first #| line SOME PROOFS FAIL or Error:). One path a line.
set -u
while read -r f; do
  grep -q '^import Base$' "$f" || continue
  grep -Eq '^(def|law) main(\(|:)' "$f" || continue
  e=$(grep -Eo '^\s*import "\./[a-z0-9_]+\.(c|js)"$' "$f" | grep -Eo '\.(c|js)"$' | tr -d '".' | sort -u | tr '\n' ' ')
  case "$e" in ""|"c "|"c js ") ;; *) continue;; esac
  grep '^#|' "$f" | head -1 | grep -Eq '^#\|(SOME PROOFS FAIL|Error:)' && continue
  echo "$f"
done < "${1:?a list of test files}"

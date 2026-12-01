#!/usr/bin/env bash
# runtime_bend.sh [--check]: src/RuntimeC.bend is lib/runtime_c.txt (comp.ts's
# C runtime, its four holes a NUL each) as Bend string literals, a line
# each, 128 lines a def. Writes src/RuntimeC.bend, or with --check exits 1
# if it differs. Deletes nothing.
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
src=$here/lib/runtime_c.txt
gen() {
  echo "import Base"; echo
  echo "# bendbis: Bend implemented in Bend. Copyright 2026 HigherOrderCO (upstream"
  echo "# bendlang/bend) and hhefesto; Apache-2.0, see LICENSE and NOTICE."
  echo "#"
  echo "# RuntimeC: comp.ts's C runtime (lib/runtime_c.txt, its four holes a"
  echo "# NUL each), made by gate/runtime_bend.sh: do not edit."
  echo
  LC_ALL=C sed -e 's/\\/\\\\/g' -e 's/"/\\"/g' -e 's/\x00/\\0/g' "$src" \
    | awk 'BEGIN { g = 0; n = 0 } function flush() { if (n) { print ""; print "def RT" g "() -> List<&2, String>:"; print "  ["; for (j = 1; j <= n; j++) print "    \"" b[j] "\\n\"" (j < n ? "," : ""); print "  ]"; g++; n = 0 } }
           { b[++n] = $0; if (n == 128) flush() }
           END { flush(); print ""; print "def RUNTIME_C() -> String:"; s = "  String.concat(List.concat(&2, String, ["
                 for (j = 0; j < g; j++) s = s (j ? ", " : "") "RT" j "()"
                 print s "]))" }'
}
if [ "${1:-}" = --check ]; then
  if gen | cmp -s - "$here/src/RuntimeC.bend"; then echo "runtime_bend: same"; else echo "runtime_bend: DIFF"; exit 1; fi
else
  gen > "$here/src/RuntimeC.bend"
fi

#!/usr/bin/env bash
# runtime_c.sh: lib/runtime_c.txt is comp.ts's C runtime at the pinned
# commit (the flake's runtime-c package rebuilds it from upstream's
# sources): same bytes, or exit 1. Deletes nothing.
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
out=$(nix build --no-link --print-out-paths "$here#runtime-c") || exit 2
if cmp -s "$out" "$here/lib/runtime_c.txt"; then echo "runtime_c: same"; else echo "runtime_c: DIFF"; exit 1; fi

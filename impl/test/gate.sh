#!/usr/bin/env bash
# The gate, for the laws proved so far: a copy of LAWS.bend holding only
# the laws PROOF.bend fills (their text unchanged), beside PROOF.bend,
# Spec.bend and impl/, in a scratch directory; then
# `bend PROOF.bend --verdict` there. With every law proved this is
# `bend PROOF.bend --verdict` itself.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
bend="${BEND:-$(cd "$root" && nix build .#bend --no-link --print-out-paths)/bin/bend}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
proved="$(grep -o '^def L\.[A-Za-z_.]*' "$root/PROOF.bend" | sed 's/^def L\.//' | tr '\n' ' ')"
awk -v proved=" $proved" 'BEGIN { RS = ""; ORS = "\n\n" }
  { n = ""; if (match($0, /(^|\n)law [A-Za-z_.]+:/)) { n = substr($0, RSTART, RLENGTH); sub(/^\n?law /, "", n); sub(/:$/, "", n) }
    if (n == "" || index(proved, " " n " ")) print }' "$root/LAWS.bend" > "$tmp/LAWS.bend"
cp "$root/PROOF.bend" "$root/Spec.bend" "$tmp/"
mkdir -p "$tmp/impl" && cp "$root"/impl/*.bend "$tmp/impl/" && cp -r "$root/impl/proof" "$root/impl/lib" "$tmp/impl/"
echo "laws proved: $proved"
echo "laws in LAWS.bend: $(grep -c '^law ' "$root/LAWS.bend"), in the copy: $(grep -c '^law ' "$tmp/LAWS.bend")"
cd "$tmp" && "$root/impl/lim.sh" 600 "$bend" PROOF.bend --verdict

#!/usr/bin/env bash
# m5book.sh BIN SECS LIST ODIR OUTDIR: milestone 5's file_book gate over
# LIST, P at a time (default 8), each by bbook.sh: one line a file in
# OUTDIR/gate.txt (same, DIFF, TIMEOUT, or NONE where upstream emits no C),
# then the tally (KIND: book or lays, as bbook.sh). OUTDIR must be new;
# ODIR keeps upstream's tables.
set -u
bin=$1; secs=$2; list=$3; od=$4; out=$5
[ -e "$out" ] && { echo "m5book.sh: $out exists: name a new OUTDIR" >&2; exit 2; }
mkdir -p "$out" "$od"
here=$(cd "$(dirname "$0")" && pwd)
BENDBIS=$bin xargs -P "${P:-8}" -I{} "$here/bbook.sh" "$secs" "$od" "$out" {} < "$list" > "$out/gate.txt"
cut -f1 "$out/gate.txt" | sort | uniq -c

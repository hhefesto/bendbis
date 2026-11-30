#!/usr/bin/env bash
# bbook.sh SECS ODIR OUTDIR FILE: milestone 5's layer gate on one file
# (BENDBIS: the binary; OBUN: bun; OBEND: obook.sh's bend2/main.ts):
# upstream's FL tables after file_book (ODIR, made once and kept) against
# `bendbis FILE -o OUTDIR/<FILE>.book`, byte for byte. Deletes nothing.
set -u
secs=$1; od=$2; out=$3; f=$4
n=$(printf '%s' "$f" | tr / _)
if [ ! -e "$od/$n.d" ]; then
  BEND_DUMP=$od/$n.d BEND_DUMP_STOP=1 BEND_NO_TELEMETRY=1 BUN_JSC_maxPerThreadStackUsage=33554432 \
    timeout 300 "${OBUN:?bun}" "${OBEND:?obook.sh bend2/main.ts}" "$f" -o /dev/null > /dev/null 2>&1
fi
[ -e "$od/$n.d" ] || { echo "NONE	$f"; exit 0; }
s=$(date +%s%N)
timeout "$secs" ${BENDBIS:?the bendbis binary} "$f" -o "$out/$n.book" < /dev/null > "$out/$n.o" 2> "$out/$n.e"
rc=$?
ms=$(( ($(date +%s%N) - s) / 1000000 ))
if [ "$rc" = 124 ]; then echo "TIMEOUT	$f	$ms"
elif cmp -s "$out/$n.book" "$od/$n.d"; then echo "same	$f	$ms"
else echo "DIFF	$f	$ms	rc $rc"; fi

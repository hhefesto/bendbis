#!/usr/bin/env bash
# bbook.sh SECS ODIR OUTDIR FILE: milestone 5's layer gate on one file
# (BENDBIS: the binary; OBUN: bun; OBEND: obook.sh's bend2/main.ts; KIND:
# book, file_book's tables, the default, or lays, the nodes' and fun_of's
# lays, or src, main_pure's source for a main not IO): upstream's tables
# (ODIR/<FILE>.d, .d2 or .d3, made once and kept)
# against `bendbis FILE -o OUTDIR/<FILE>.KIND`, byte for byte (missing
# tables are made only with OBUN and OBEND set, else NONE). Deletes
# nothing.
set -u
secs=$1; od=$2; out=$3; f=$4
kind=${KIND:-book}
n=$(printf '%s' "$f" | tr / _)
if [ "$kind" = lays ]; then o=$od/$n.d2; d1=/dev/null; d2=$o; d3=
elif [ "$kind" = src ]; then o=$od/$n.d3; d1=/dev/null; d2=; d3=$o
else o=$od/$n.d; d1=$o; d2=; d3=; fi
if [ ! -e "$o" ] && [ -n "${OBUN:-}" ]; then
  BEND_DUMP=$d1 BEND_DUMP2=$d2 BEND_DUMP3=$d3 BEND_DUMP_STOP=1 BEND_NO_TELEMETRY=1 BUN_JSC_maxPerThreadStackUsage=33554432 \
    timeout 300 "${OBUN:?bun}" "${OBEND:?obook.sh bend2/main.ts}" "$f" -o /dev/null > /dev/null 2>&1
fi
[ -e "$o" ] || { echo "NONE	$f"; exit 0; }
s=$(date +%s%N)
timeout "$secs" ${BENDBIS:?the bendbis binary} "$f" -o "$out/$n.$kind" < /dev/null > "$out/$n.o" 2> "$out/$n.e"
rc=$?
ms=$(( ($(date +%s%N) - s) / 1000000 ))
if [ "$rc" = 124 ]; then echo "TIMEOUT	$f	$ms"
elif cmp -s "$out/$n.$kind" "$o"; then echo "same	$f	$ms"
else echo "DIFF	$f	$ms	rc $rc"; fi

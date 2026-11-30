#!/usr/bin/env bash
# cfile.sh SECS UPDIR OUTDIR FILE: milestone 5's gate on one file
# (BENDBIS: the binary): `bendbis FILE -o X.c` against upstream's emit saved
# in UPDIR by cup1.sh: the C text, stdout, stderr and the exit code, byte
# for byte. Deletes nothing.
set -u
secs=$1; up=$2; out=$3; f=$4
n=$(printf '%s' "$f" | tr / _)
s=$(date +%s%N)
timeout "$secs" ${BENDBIS:?the bendbis binary} "$f" -o "$out/$n.c" < /dev/null > "$out/$n.o" 2> "$out/$n.e"
rc=$?
ms=$(( ($(date +%s%N) - s) / 1000000 ))
urc=$(cut -f1 "$up/$n.t" 2>/dev/null)
same() { if [ -e "$up/$1" ]; then cmp -s "$out/$1" "$up/$1"; else [ ! -e "$out/$1" ]; fi; }
if [ "$rc" = 124 ]; then echo "TIMEOUT	$f	$ms"
elif same "$n.c" && same "$n.o" && same "$n.e" && [ "$rc" = "$urc" ]; then echo "same	$f	$ms"
else echo "DIFF	$f	$ms	rc $rc/$urc"; fi

#!/usr/bin/env bash
# runfile.sh SECS UPDIR OUTDIR FILE: milestone 4's gate on one file
# (BENDBIS: the binary): `bendbis FILE` under a timeout, stdout into
# OUTDIR/<FILE, / as _>.o and stderr into .e (kept), against upstream's run
# saved in UPDIR by runup1.sh: both streams and the exit code, byte for
# byte. Deletes nothing.
set -u
secs=$1; up=$2; out=$3; f=$4
n=$(printf '%s' "$f" | tr / _)
s=$(date +%s%N)
timeout "$secs" ${BENDBIS:?the bendbis binary} +RTS --threads 1 -RTS "$f" < /dev/null > "$out/$n.o" 2> "$out/$n.e"
rc=$?
ms=$(( ($(date +%s%N) - s) / 1000000 ))
urc=$(cut -f2 "$up/$n.t" 2>/dev/null)
if [ "$rc" = 124 ]; then echo "TIMEOUT	$f	$ms"
elif cmp -s "$out/$n.o" "$up/$n.o" && cmp -s "$out/$n.e" "$up/$n.e" && [ "$rc" = "$urc" ]; then echo "same	$f	$ms"
else echo "DIFF	$f	$ms	rc $rc/$urc"; fi

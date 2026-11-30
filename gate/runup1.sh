#!/usr/bin/env bash
# runup1.sh BEND SECS FILE OUTDIR: upstream's run, `BEND FILE`, under a SECS
# timeout, from FILE's own directory (as the tests run): stdout into
# OUTDIR/<FILE, / as _>.o, stderr into .e; FILE, the exit code and the
# milliseconds into .t. Deletes nothing.
set -u
b=$1; secs=$2; f=$3; o=$4
n=$(printf '%s' "$f" | tr / _)
s=$(date +%s%N)
timeout "$secs" "$b" "$f" < /dev/null > "$o/$n.o" 2> "$o/$n.e"
rc=$?
e=$(date +%s%N)
printf '%s\t%d\t%d\n' "$f" "$rc" "$(( (e - s) / 1000000 ))" > "$o/$n.t"

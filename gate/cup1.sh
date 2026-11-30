#!/usr/bin/env bash
# cup1.sh BIN SECS OUTDIR FILE: milestone 5's emit of one file: `BIN FILE -o
# OUTDIR/<FILE, / as _>.c` under a timeout, stderr into .e and the exit code
# into .t (rc, ms). BIN is upstream's bend (to save the gate's wants) or
# bendbis. Deletes nothing; OUTDIR's files are new names.
set -u
bin=$1; secs=$2; out=$3; f=$4
n=$(printf '%s' "$f" | tr / _)
s=$(date +%s%N)
timeout "$secs" "$bin" "$f" -o "$out/$n.c" < /dev/null > "$out/$n.o" 2> "$out/$n.e"
rc=$?
printf '%s\t%s\n' "$rc" $(( ($(date +%s%N) - s) / 1000000 )) > "$out/$n.t"

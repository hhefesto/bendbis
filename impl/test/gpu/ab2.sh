#!/usr/bin/env bash
# ab2.sh N: on the box, in the bundle's directory: every program's GPU lane, bendbis's binary and upstream's, N times each, one after
# the other in turn (so the box's drift falls on both alike). Prints the least and the median wall milliseconds of each and
# upstream's over bendbis's. A time here is of the whole process under the bundle's loader, by the clock before and after.
cd "${AB_DIR:-/root/b}"
n="$1"
libs="./nixlib:/usr/local/cuda/lib64:/usr/lib/x86_64-linux-gnu:/usr/lib64"
ms() { local a b; a=$(date +%s%N); "$@" > /dev/null 2>&1; b=$(date +%s%N); echo $(( (b - a) / 100000 )); }
for p in $(ls *.gpu.cu | sed 's/\.gpu\.cu$//'); do
  pf=""; [ -f "$p.flags" ] && pf="$(cat "$p.flags")"
  rm -f /tmp/ab.b /tmp/ab.u
  for i in $(seq 1 "$n"); do
    ms ./nixlib/ld-linux-x86-64.so.2 --library-path "$libs" "./$p" $pf --threads 14 >> /tmp/ab.b
    ms ./nixlib/ld-linux-x86-64.so.2 --library-path "$libs" "./$p.upbin" +RTS --gpu on --threads 14 >> /tmp/ab.u
  done
  paste <(sort -n /tmp/ab.b) <(sort -n /tmp/ab.u) | awk -v p="$p" '{ a[NR] = $1; b[NR] = $2 } END { m = int((NR + 1) / 2); printf "%s: bendbis least %.1f median %.1f | upstream least %.1f median %.1f | upstream over bendbis: least %.2f, median %.2f (%d runs each)\n", p, a[1] / 10, a[m] / 10, b[1] / 10, b[m] / 10, b[1] / a[1], b[m] / a[m], NR }'
done

#!/usr/bin/env bash
# ab.sh N PROG...: on the box, in the bundle's directory (AB_DIR, default /root/b): each program's GPU lane N times under each setting, the settings taken in turn
# (so the box's drift falls on all alike), and upstream's GPU binary; prints the least and the median wall milliseconds of each.
cd "${AB_DIR:-/root/b}"
n="$1"; shift
libs="./nixlib:/usr/local/cuda/lib64:/usr/lib/x86_64-linux-gnu:/usr/lib64"
ms() { local a b; a=$(date +%s%N); "$@" > /dev/null 2>&1; b=$(date +%s%N); echo $(( (b - a) / 100000 )); }
for p in "$@"; do
  rm -f /tmp/ab.*
  for i in $(seq 1 "$n"); do
    for v in asitis BENDBIS_GPU_EARLY=0 BENDBIS_GPU_KEEP=fresh BENDBIS_GPU_KEEP=0; do
      e="$v"; [ "$v" = asitis ] && e="A=1"
      ms env "$e" ./nixlib/ld-linux-x86-64.so.2 --library-path "$libs" "./$p" --threads 14 >> "/tmp/ab.$v"
    done
    ms ./nixlib/ld-linux-x86-64.so.2 --library-path "$libs" "./$p.upbin" +RTS --gpu on --threads 14 >> /tmp/ab.upstream
  done
  for v in asitis BENDBIS_GPU_EARLY=0 BENDBIS_GPU_KEEP=fresh BENDBIS_GPU_KEEP=0 upstream; do
    sort -n "/tmp/ab.$v" | awk -v p="$p" -v v="$v" '{ a[NR] = $1 } END { printf "%s, %s: least %.1f ms, median %.1f ms, most %.1f ms (%d runs)\n", p, v, a[1] / 10, a[int((NR + 1) / 2)] / 10, a[NR] / 10, NR }'
  done
done

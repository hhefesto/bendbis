#!/usr/bin/env bash
# box.sh: run where there is an NVIDIA card (or, as a dry run, where there
# is none), in the directory bundle.sh made. It compiles nothing: each
# program's binary (P) and device file (P.gpu.fatbin) were built where
# the bundle was made, as upstream's binaries were, and all are run
# under the bundle's libc (nixlib/). For each program it runs P on the
# GPU lane, on every core, on one core and with the device's code on one
# core (--gpu sim), compares each answer with the one in the bundle
# (P.one: one core, on the machine that made the bundle; P.up: upstream
# bend's own binary there), and times the lanes: best wall time of 5
# runs, of 3 where the first takes over 3 seconds, of that one where it
# takes over 10.
# It writes its report to stdout. A GPU time is given only where the
# run's own count (--gpu-stats) says the `!` was on the device and no
# round failed there; else the line says NO GPU.
#   BOX_T: seconds a run may take (300)
#   BOX_GPUFLAGS: for a dry run with no card, "--gpu sim": the GPU lane's runs are given it, and the report says so
#   BOX_ONLY: a pattern (grep -E) of the programs to run; BOX_CUDA_LIB: where libnvrtc is, for upstream's binary (/usr/local/cuda/lib64)
#   BOX_LIB: where the driver's library is (libcuda.so.1), besides /usr/lib/x86_64-linux-gnu and /usr/lib64
set -u
cd "$(dirname "${BASH_SOURCE[0]}")"
T="${BOX_T:-300}"
t0=$(date +%s)
culib="${BOX_CUDA_LIB:-/usr/local/cuda/lib64}"
libs="./nixlib:$culib:${BOX_LIB:+$BOX_LIB:}/usr/lib/x86_64-linux-gnu:/usr/lib64"
# a binary of the bundle, bendbis's (B P args) or upstream's (up P args), under the bundle's loader and libc
B() { local b="$1"; shift; timeout "$T" ./nixlib/ld-linux-x86-64.so.2 --library-path "$libs" "./$b" "$@"; }
up() { local b="$1"; shift; timeout "$T" ./nixlib/ld-linux-x86-64.so.2 --library-path "$libs" "./$b" +RTS "$@"; }
run() { "$@"; }
# B, with the variable $v says (NAME=value), where it says one
Bv() { ( [ -n "${v:-}" ] && export "$v"; B "$@" ); }
# B, with the variables $v says (NAME=value NAME=value)
Bk() { ( for x in ${v:-}; do export "$x"; done; B "$@" ); }
threads="$(nproc)"
gflags="${BOX_GPUFLAGS:-}"    # a dry run gives "--gpu sim" here: then the GPU lane's runs are that, and say so
# the cores this box may use: fewer than nproc where a container has a quota (then every run is given --threads)
cores="$threads"
if [ -r /sys/fs/cgroup/cpu.max ]; then
  read -r q per < /sys/fs/cgroup/cpu.max
  [ "$q" != max ] && [ "${per:-0}" -gt 0 ] && cores=$(( (q + per - 1) / per ))
elif [ -r /sys/fs/cgroup/cpu/cpu.cfs_quota_us ]; then
  q="$(cat /sys/fs/cgroup/cpu/cpu.cfs_quota_us)"; per="$(cat /sys/fs/cgroup/cpu/cpu.cfs_period_us)"
  [ "$q" -gt 0 ] && [ "$per" -gt 0 ] && cores=$(( (q + per - 1) / per ))
fi
[ "$cores" -lt 1 ] && cores=1
[ "$cores" -gt "$threads" ] && cores="$threads"
tf=""; [ "$cores" -lt "$threads" ] && tf="--threads $cores"

echo "== the box"
[ -n "$gflags" ] && echo "DRY RUN: the GPU lane's runs below are given $gflags; no number here is a GPU's"
echo "date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
echo "cpu: $(grep -m1 "model name" /proc/cpuinfo | cut -d: -f2 | sed "s/^ //"), $threads threads$([ -n "$tf" ] && echo ", of which this box may use $cores: every run below but the one-core ones is given $tf")"
echo "memory: $(free -g | awk 'NR==2 {print $2}') GB"
echo "card: $(nvidia-smi --query-gpu=name,driver_version,memory.total --format=csv,noheader 2>/dev/null || echo none)"
echo "the driver's library: $(ls /usr/lib/x86_64-linux-gnu/libcuda.so.1 /usr/lib64/libcuda.so.1 ${BOX_LIB:+$BOX_LIB/libcuda.so.1} 2>/dev/null | head -1 || true)"
echo "the binaries: built where the bundle was made, bendbis's and upstream's by the same clang for any x86-64; bendbis's device files by nvcc there (the machine's code for cards of families 61, 75, 86, 89; CUDA's portable code for others, which the driver compiles)"

progs="$(ls *.gpu.cu | sed 's/\.gpu\.cu$//' | grep -E "${BOX_ONLY:-.}")"   # BOX_ONLY: a pattern, to run some of the programs only
for p in $progs; do [ -x "./$p" ] || echo "$p: NO BINARY in the bundle"; [ -s "./$p.gpu.fatbin" ] || echo "$p: no device file in the bundle"; done

# what --gpu-stats said of a run: "<card>|<! calls on the device>|<rounds that failed there>|<tasks>|<rounds>|<device ms>|<start ms>"
stat() {
  local l; l="$(grep '^gpu:' "$1" | tail -1)"
  echo "$(echo "$l" | sed -n 's/^gpu: \([^;]*\);.*/\1/p')|$(echo "$l" | sed -n 's/.*! calls on it \([0-9]*\),.*/\1/p')|$(echo "$l" | sed -n 's/.*rounds the device failed \([0-9]*\);.*/\1/p')|$(echo "$l" | sed -n 's/.*tasks \([0-9]*\),.*/\1/p')|$(echo "$l" | sed -n 's/.*; rounds \([0-9]*\),.*/\1/p')|$(echo "$l" | sed -n 's/.*; device \([0-9.]*\) ms.*/\1/p')|$(echo "$l" | sed -n 's/.*its start \([0-9.]*\) ms.*/\1/p')"
}
# the `!` of that run gave tasks to a device, and it ran every round of them
ongpu() {
  local s card on fail tasks; s="$(stat "$1")"; card="${s%%|*}"; on="$(echo "$s" | cut -d'|' -f2)"; fail="$(echo "$s" | cut -d'|' -f3)"; tasks="$(echo "$s" | cut -d'|' -f4)"
  [ -n "$card" ] && [ "$card" != none ] && [ "$card" != off ] && { [ "${card#sim}" = "$card" ] || [ -n "$gflags" ]; } && [ "${on:-0}" -ge 1 ] && [ "${fail:-1}" = 0 ] && [ "${tasks:-0}" -ge 1 ]
}
same() { [ "$1" = "$2" ] && echo same || echo "DIFFERS ($(echo "$1" | head -c 40 | tr '\n' ' '))"; }

echo
# one run of "$@": its answer to $p.out, its stderr to $p.err; prints its wall seconds
first() { { TIMEFORMAT=%R; time run "$@" > "$p.out" 2> "$p.err"; } 2>&1 | tail -1; }
# after a first run of $1 seconds, more runs of the rest: 5 in all, 3 where the first took over 3 s, that one alone over 10 s; prints "best seconds (runs)"
more() {
  local b="$1" n=5 i=2 s; shift
  awk -v s="$b" 'BEGIN { exit !(s > 3) }' && n=3
  awk -v s="$b" 'BEGIN { exit !(s > 10) }' && n=1
  while [ $i -le $n ]; do
    s="$( { TIMEFORMAT=%R; time run "$@" >/dev/null 2>&1; } 2>&1 | tail -1 )"
    b="$(awk -v a="$s" -v b="$b" 'BEGIN { print (a < b) ? a : b }')"
    i=$((i + 1))
  done
  echo "$b ($n)"
}

echo
echo "== each program: its answers against one core on the machine that made the bundle (P.one), then wall seconds, best of (runs):"
echo "==   GPU lane (P) | every core, $cores threads (P --gpu off) | one core (P --gpu off --threads 1) | the device's code on one core (P --gpu sim)"
allgpu=1
for p in $progs; do
  want="$(cat "$p.one")"
  pf="$(cat "$p.flags" 2>/dev/null)"    # P.flags: what this program's GPU lane is run with (fewer lanes, for a small tree)
  s1="$(first B "$p" --gpu off --threads 1)"; a1="$(same "$(cat "$p.out")" "$want")"; t1="$(more "$s1" B "$p" --gpu off --threads 1)"
  sa="$(first B "$p" --gpu off $tf)"; aa="$(same "$(cat "$p.out")" "$want")"; ta="$(more "$sa" B "$p" --gpu off $tf)"; echo "${t1%% *}" > "$p.t1"; echo "${ta%% *}" > "$p.ta"; rm -f "$p.tg"
  # the device's code on one core is not run where one core already took over 30 s
  if awk -v s="$s1" 'BEGIN { exit !(s > 30) }'; then as="not run"; ts="-"; else
    ss="$(first B "$p" --gpu sim)"; as="$(same "$(cat "$p.out")" "$want")"; ts="$(more "$ss" B "$p" --gpu sim)"
  fi
  sg="$(first B "$p" $gflags $pf $tf --gpu-stats)"; ag="$(same "$(cat "$p.out")" "$want")"; cp "$p.err" "$p.gerr"
  # a GPU lane's answer that differs is asked again with a lane's stack four times as deep (BENDBIS_GPU_STACK): an overrun there does not fault
  if [ "$ag" != same ]; then ag="$ag; with a 64 KB stack: $(same "$(BENDBIS_GPU_STACK=65536 run B "$p" $gflags $pf $tf 2>/dev/null)" "$want")"; fi
  if ongpu "$p.gerr"; then
    s="$(stat "$p.gerr")"
    tg="$(more "$sg" B "$p" $gflags $pf $tf)"; echo "${tg%% *}" > "$p.tg"
    order="$(awk -v g="${tg%% *}" -v a="${ta%% *}" -v o="${t1%% *}" 'BEGIN { print (g < a && a < o) ? "GPU < every core < one core" : (g < a) ? "GPU < every core, but every core is not under one core" : (a < o) ? "the GPU does not win: every core < GPU" : "the GPU does not win" }')"
    echo "$p: one core $a1; every core $aa; device's code on one core $as; GPU lane $ag, on $(echo "$s" | cut -d'|' -f1): $(echo "$s" | cut -d'|' -f4) tasks in $(echo "$s" | cut -d'|' -f5) rounds, $(echo "$s" | cut -d'|' -f2) ! calls$([ -n "$pf" ] && echo " (run with $pf)"); upstream's binary $(same "$(cat "$p.up")" "$want")$([ -f "$p.calc" ] && echo "; the calculus (Spec.bend's eval, P.calc) $(same "$(cat "$p.calc")" "$want")")"
    echo "$p: $tg | $ta | $t1 | $ts   [$order; of the GPU run, the device took $(echo "$s" | cut -d'|' -f6) ms and its start $(echo "$s" | cut -d'|' -f7) ms]"
    # what the start was made of: at this program's first run on this box (the one above), and at a later one
    B "$p" $gflags $pf $tf --gpu-stats > /dev/null 2> "$p.gerr2"; s2="$(stat "$p.gerr2")"
    echo "$p: first run: $(grep '^gpu start:' "$p.gerr" | cut -d: -f2- | sed 's/^ //')"
    echo "$p: a later run: device $(echo "$s2" | cut -d'|' -f6) ms, start $(echo "$s2" | cut -d'|' -f7) ms: $(grep '^gpu start:' "$p.gerr2" | cut -d: -f2- | sed 's/^ //')"
  else
    allgpu=0
    echo "$p: one core $a1; every core $aa; device's code on one core $as; default run $ag, NO GPU: no task of its ! was run by a device ($(grep '^gpu:' "$p.gerr" | cut -c1-110)); upstream's binary $(same "$(cat "$p.up")" "$want")$([ -f "$p.calc" ] && echo "; the calculus (Spec.bend's eval, P.calc) $(same "$(cat "$p.calc")" "$want")")"
    echo "$p: NO GPU | $ta | $t1 | $ts"
  fi
done

echo
echo "== the card's start: wall seconds of the GPU lane, best of (runs), and what the run says of its start, with what the runtime asks of the driver changed"
echo "==   (as it is: one queue to the card, CUDA_DEVICE_MAX_CONNECTIONS=1, as upstream's runtime asks; 16 KB of stack a lane)"
for p in ${BOX_START:-pow2_22 tree_16 gemmf_256}; do
  [ -x "./$p" ] || continue
  first B "$p" $gflags $tf --gpu-stats >/dev/null
  if ongpu "$p.err"; then
    # v: a variable the runs are given
    for v in "" "CUDA_DEVICE_MAX_CONNECTIONS=8" "CUDA_DEVICE_MAX_CONNECTIONS=32" "BENDBIS_GPU_STACK=1024" "BENDBIS_GPU_STACK=65536" "CUDA_MODULE_LOADING=EAGER"; do
      sg="$(first Bv "$p" $gflags $tf --gpu-stats)"; s="$(stat "$p.err")"
      tgv="$(more "$sg" Bv "$p" $gflags $tf)"
      echo "$p, ${v:-as it is}: $tgv   [$(same "$(cat "$p.out")" "$(cat "$p.one")"); device $(echo "$s" | cut -d'|' -f6) ms, start $(echo "$s" | cut -d'|' -f7) ms: $(grep '^gpu start:' "$p.err" | cut -d: -f2- | sed 's/^ //')]"
    done
  else
    echo "$p: NO GPU"
  fi
done

echo
echo "== the arrays and when the card is started: wall seconds of the GPU lane, best of (runs), and what the run says of itself"
echo "==   (as it is: the device keeps an array of 2 MB or more from one ! to the next and the host reads a chunk back when it touches it; the card is started when the program starts)"
echo "==   (BENDBIS_GPU_KEEP=0: each array copied to the device and back at each !; =fresh: what is read back goes into fresh pages; BENDBIS_GPU_EARLY=0: the card started at the first !)"
for p in ${BOX_KEEP:-gemmf_512 gemmf_1024 gemmf_2048 keep}; do
  [ -x "./$p" ] || continue
  first B "$p" $gflags $tf --gpu-stats >/dev/null
  if ongpu "$p.err"; then
    for v in "" "BENDBIS_GPU_KEEP=0" "BENDBIS_GPU_KEEP=fresh" "BENDBIS_GPU_EARLY=0" "BENDBIS_GPU_KEEP=0 BENDBIS_GPU_EARLY=0"; do
      sg="$(first Bk "$p" $gflags $tf --gpu-stats)"; cp "$p.err" "$p.kerr"
      tgv="$(more "$sg" Bk "$p" $gflags $tf)"
      echo "$p, ${v:-as it is}: $tgv   [$(same "$(cat "$p.out")" "$(cat "$p.one")")]"
      grep -E '^gpu( arrays| host| start)?:' "$p.kerr" | sed -e 's/^gpu: [^;]*; /gpu: /' -e 's/^gpu start: .*; first round/gpu start: first round/' -e "s/^/$p, ${v:-as it is}:   /"
    done
  else
    echo "$p: NO GPU"
  fi
done

echo
echo "== lanes: wall seconds of the GPU lane, best of (runs), by how many tasks a ! is expanded to (P --gpu-lanes N)"
for p in ${BOX_SWEEP:-tree_22 collatz_22}; do
  [ -x "./$p" ] || continue
  first B "$p" $gflags $tf --gpu-stats >/dev/null
  if ongpu "$p.err"; then
    for n in 256 1024 4096 16384 65536 262144 1048576; do
      sg="$(first B "$p" $gflags $tf --gpu-lanes $n --gpu-stats)"; s="$(stat "$p.err")"
      echo "$p, $n lanes: $(more "$sg" B "$p" $gflags $tf --gpu-lanes $n)   [$(same "$(cat "$p.out")" "$(cat "$p.one")"); device $(echo "$s" | cut -d'|' -f6) ms, $(echo "$s" | cut -d'|' -f4) tasks]"
    done
  else
    echo "$p: NO GPU"
  fi
done


# Upstream bend's own binaries of each program (P.upcpu, built with no
# CUDA, for the CPU lanes; P.upbin: built where the
# bundle was made, with CUDA's headers, so its `!` can run on a device;
# it is linked against that machine's libc, which the bundle brings in
# nixlib/), run here in the same three lanes; then bendbis's time over
# it. Upstream's runtime does not say where a `!` ran: its GPU lane is
# `+RTS --gpu on`, as it is by default where it finds a device.
if ls ./*.upbin >/dev/null 2>&1 && [ -x nixlib/ld-linux-x86-64.so.2 ]; then
  echo
  echo "== against upstream's binary on this box: wall seconds, best of (runs); bendbis's time / upstream's, under 1 where bendbis is the faster"
  echo "==   program: lane: bendbis | upstream | ratio | upstream's answer"
  won=0; lost=0; none=0
  cmp1() {   # lane name, bendbis's seconds, upstream's "seconds (runs)", upstream's answer
    if [ "$2" = - ] || [ -z "$2" ]; then none=$((none + 1)); echo "$p: $1: bendbis NO GPU | $3 | - | $4"; return; fi
    local r; r="$(awk -v b="$2" -v u="${3%% *}" 'BEGIN { if (u > 0) printf "%.2f", b / u; else print "-" }')"
    if awk -v b="$2" -v u="${3%% *}" 'BEGIN { exit !(b < u) }'; then won=$((won + 1)); r="$r won"; else lost=$((lost + 1)); r="$r LOST"; fi
    echo "$p: $1: $2 | $3 | $r | $4"
  }
  for p in $progs; do
    [ -x "./$p.upbin" ] || continue
    uc="$p.upbin"; [ -x "./$p.upcpu" ] && uc="$p.upcpu"   # the CPU lanes: upstream's binary built with no CUDA, where the bundle has it (it does not load CUDA's libraries at its start)
    want="$(cat "$p.one")"
    if [ -z "$gflags" ]; then up "$p.upbin" --gpu-build > "$p.ub" 2>&1; echo "$p: upstream --gpu-build: exit $? $(head -c 160 "$p.ub" | tr '\n' ' ')"; fi
    s="$(first up "$uc" --gpu off --threads 1)"; a="$(same "$(cat "$p.out")" "$want")"; cmp1 "one core" "$(cat "$p.t1" 2>/dev/null)" "$(more "$s" up "$uc" --gpu off --threads 1)" "$a"
    s="$(first up "$uc" --gpu off --threads "$cores")"; a="$(same "$(cat "$p.out")" "$want")"; cmp1 "every core" "$(cat "$p.ta" 2>/dev/null)" "$(more "$s" up "$uc" --gpu off --threads "$cores")" "$a"
    if [ -z "$gflags" ]; then
      s="$(first up "$p.upbin" --gpu on --threads "$cores")"; a="$(same "$(cat "$p.out")" "$want")"; cmp1 "GPU" "$(cat "$p.tg" 2>/dev/null)" "$(more "$s" up "$p.upbin" --gpu on --threads "$cores")" "$a$( [ -s "$p.err" ] && echo "; it said: $(head -c 120 "$p.err" | tr '\n' ' ')")"
    fi
  done
  echo "== rows where bendbis is under upstream: $won; over: $lost; with no GPU time of bendbis's: $none"
fi

echo "== done in $(( $(date +%s) - t0 )) seconds; $([ -n "$gflags" ] && echo "DRY RUN, no GPU: its lane was given $gflags" || { [ $allgpu = 1 ] && echo "every program's ! ran on the GPU" || echo "NO GPU for some program: see above"; })"

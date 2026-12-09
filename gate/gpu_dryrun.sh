#!/usr/bin/env bash
# gpu_dryrun.sh BENDBIS UP40 UP39 ANA OUT: ana-fit's GPU lane, everything
# but the rented box (DESIGN.md, "ana-fit", item 5). Rents nothing, contacts
# nothing. From ANA/bend it emits the trainer's C three ways: bendbis
# (0e2f38f7's base.bend), upstream 0e2f38f7, bend 2.0.39; checks bendbis's
# is 0e2f38f7's byte for byte; writes OUT/box.sh, the commands a box with
# CUDA runs (upstream's cli_build GPU flags, then +RTS --gpu-build), and
# OUT/sha256. OUT must be new. Thin shim: every step is a bend or a cmp.
set -u
bb=$1; up40=$2; up39=$3; ana=$4; out=$5
[ -e "$out" ] && { echo "gpu_dryrun.sh: $out exists" >&2; exit 2; }
mkdir -p "$out"; out=$(cd "$out" && pwd)
cd "$ana/bend" || exit 2
BENDBIS_BASE=${BASE40:?the base.bend of upstream 0e2f38f7} "$bb" +RTS --threads "${THREADS:-4}" -RTS TrainDense.bend -o "$out/td_bb.c" || exit 1
"$up40" TrainDense.bend -o "$out/td_40.c" || exit 1
"$up39" TrainDense.bend -o "$out/td_39.c" || exit 1
if cmp -s "$out/td_bb.c" "$out/td_40.c"; then echo "bendbis C = 0e2f38f7 C"; else echo "bendbis C differs from 0e2f38f7's" >&2; exit 1; fi
grep -q '^#define BANGS 0$' "$out/td_bb.c" && echo "note: no ! in the trainer (BANGS 0)"
(cd "$out" && sha256sum td_bb.c td_40.c td_39.c > sha256)
cat > "$out/box.sh" <<'EOF'
#!/usr/bin/env bash
# box.sh CUDA: on the rented box, from the directory holding td_bb.c and
# td_39.c: both trainers built as upstream's cli_build builds a GPU program
# (main.ts: -DBEND_CUDA=1, CUDA's include and lib, -lcuda -lnvrtc), then
# each binary's +RTS --gpu-build. Run 9's step (ana docs/r9/PLAN.md §5,
# fp100m, batch 16, micro 4, ctx 2048, Muon, tf32) is then timed with ana's
# own harness (run/v9/speed, as §7 did): steps 12-18, both builds in one
# session, interleaved, and the first 18 losses compared.
set -eu
cuda=${1:-/usr/local/cuda}
for v in bb 39; do
  clang -DBEND_CUDA=1 -I"$cuda/include" -L"$cuda/lib64" -L"$cuda/lib" -std=c11 -O3 td_$v.c -lpthread -lm -lcuda -lnvrtc -o td_$v
  BENDRTS= ./td_$v +RTS --gpu-build
done
sha256sum td_bb td_39 td_bb.gpu td_39.gpu
EOF
chmod +x "$out/box.sh"
echo "wrote $out/box.sh and $out/sha256; nothing rented"

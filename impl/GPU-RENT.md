# Rented GPU time (vast.ai), by the human's order of 12-05: one NVIDIA box, two hours at most in all

| # | instance | offer | card | driver | $/h | where | created (UTC) | destroyed (UTC) | minutes | cost by the rate |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 64364111 | 64073398 | GTX 1080, 8 GB | 580.196.07 | 0.0413 | South Korea | 2026-12-06 07:29:45 | 2026-12-06 07:43:48 | 14.1 | $0.0097 |
| 2 | 64413884 | 64073393 | GTX 1080, 8 GB | 580.196.07 | 0.0414 | South Korea | 2026-12-06 14:27:44 | 2026-12-06 14:45:07 | 17.4 | $0.0120 |

Total: **31.5 minutes** of the 120 allowed, **about two cents** by the rates (the account's credit went from $14.8839 to $14.8668 over the second). Two rentals, each of one box, each by its own yes of the human (the second: "once the GPU lane takes records").

- Why this box: the cheapest offer that met the search (one GPU, verified,
  reliability over 0.97, 20 GB of disk, 200 Mbit/s down). A GTX 1080
  (Pascal) runs CUDA 12 code; 8 GB is far more than the lane's tables
  need. An RTX 3060 box with a faster CPU ($0.0578/h) would have made a
  shorter rental for about the same cost, but it was taken before the
  bundle was ready.
- Image: `nvidia/cuda:12.4.1-devel-ubuntu22.04` (nvcc 12.4, gcc 11); the
  script installed clang 14 with apt. Sent to the box: `bundle.tgz`
  (164 KB: 20 programs' sources, the C and device files bendbis emitted
  for them, their answers here, `box.sh`), made by `test/gpu/bundle.sh`
  from this branch. Nothing else went, nothing about Bend was fetched
  there, and the API key did not leave this machine.
- Course: created 07:29:45; running 07:31:18 (the image was already on
  the host); bundle copied 07:32; `BOX_APT=1 BOX_T=900 ./box.sh` started
  07:32:18 and ended 07:43 (482 s by its own count); report copied back,
  destroy asked 07:43:48; `vastai show instances` then listed nothing,
  and again at 07:44:01. A watchdog here (destroy after 40 minutes
  whatever happens) was started with the instance and stopped after.
- Nothing was debugged on rented time: the script had been run through
  here first, with nvcc 12.9 from nixpkgs and no device (it said NO GPU),
  and with `--gpu sim` standing in for the device.
- The account's credit read $14.8839 after the rental.
- What came back: `test/gpu/REPORT-gtx1080.txt`, as the box wrote it.

## The second rental (row 2), 12-06

- Why: the GPU lane now takes records, F32, pairs and arrays (`cf07d8b`),
  and the box now runs upstream's own binaries beside bendbis's
  (`079ec0e`, `ee08ad7`); neither had been on a card.
- Which box: the cheapest offer of the same search with `cuda_vers>=12.4`
  added; a box like row 1's, by another offer
  (same card, CPU, driver and country; whether the same machine is not
  known; GTX 1080, Xeon E5-2620 v3, 6
  threads' worth for the container). Same image.
- Sent: `bundle.tgz` (4.4 MB, 198 files: 26 programs' sources, the C and
  device files bendbis emitted, their answers here, upstream bend's
  binaries of them built here with and without CUDA's headers, the libc
  those are linked against, `box.sh`). The API key did not leave this
  machine.
- Course: created 14:27:44; running 14:28:15; bundle copied 14:28:34;
  `BOX_APT=1 BOX_T=900 ./box.sh` started 14:28:51 and ended by 14:44
  (778 s by its own count; stderr empty); report copied back; destroyed
  14:45:07; `vastai show instances` listed nothing at 14:45:13 and
  14:45:22.
- A fault of mine in the destroying: `vastai destroy instance ID` asks
  "are you sure" and, with no terminal, answers itself "Aborted". My
  first destroy (14:44:43) did that, and so would both watchdogs (a
  systemd user timer and a background sleep, 60 minutes) have: they
  were no protection. The destroy that worked was given the yes
  (`-y` does it). Any later watchdog must be `vastai destroy instance
  -y ID`, and be tried on nothing first. Cost of the fault: 24 seconds.
- Nothing was debugged on rented time: the bundle and `box.sh` had been
  run through here with nvcc 12.9 and `--gpu sim`.
- What came back: `test/gpu/REPORT-gtx1080-2.txt`, as the box wrote it.

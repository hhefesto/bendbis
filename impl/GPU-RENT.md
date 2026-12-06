# Rented GPU time (vast.ai), by the human's order of 12-05: one NVIDIA box, two hours at most in all

| # | instance | offer | card | driver | $/h | where | created (UTC) | destroyed (UTC) | minutes | cost by the rate |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 64364111 | 64073398 | GTX 1080, 8 GB | 580.196.07 | 0.0413 | South Korea | 2026-12-06 07:29:45 | 2026-12-06 07:43:48 | 14.1 | $0.0097 |

Total: **14.1 minutes** of the 120 allowed, **about one cent**. One rental; no second one.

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

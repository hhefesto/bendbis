# Rented GPU time (vast.ai), by the human's order of 12-05: one NVIDIA box, two hours at most in all

| # | instance | offer | card | driver | $/h | where | created (UTC) | destroyed (UTC) | minutes | cost by the rate |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 64364111 | 64073398 | GTX 1080, 8 GB | 580.196.07 | 0.0413 | South Korea | 2026-12-06 07:29:45 | 2026-12-06 07:43:48 | 14.1 | $0.0097 |
| 2 | 64413884 | 64073393 | GTX 1080, 8 GB | 580.196.07 | 0.0414 | South Korea | 2026-12-06 14:27:44 | 2026-12-06 14:45:07 | 17.4 | $0.0120 |
| 3 | 64426534 | 64398267 | GTX 1080, 8 GB | 580.196.07 | 0.0414 (0.0456 by the instance's own line) | South Korea | 2026-12-06 16:21:27 | 2026-12-06 16:36:58 | 15.5 | $0.0118 |
| 4 | 64448475 | 64398269 | GTX 1080, 8 GB | 580.196.07 | 0.0414 | South Korea | 2026-12-06 19:24:57 | 2026-12-06 19:34:33 | 9.6 | $0.0066 |
| 5 | 64474261 | 64415502 | GTX 1080, 8 GB | 580.196.07 | 0.0414 | South Korea | 2026-12-06 23:06:51 | 2026-12-06 23:57:27 | 50.6 | $0.0349 |

Total: **107.2 minutes**, **about eight cents** by the rates (the account's credit went from $14.8839 to $14.8668 over the second, from $14.8650 to $14.8545 over the third, from $14.8545 to $14.8473 over the fourth, and from $14.8443 to $14.8076 over the fifth). Five rentals, each of one box, each by its own yes of the human (the second: "once the GPU lane takes records"; the third: once a fix of the card's start had passed a dry run, with two hours allowed again, of which it took 15.5 minutes; the fourth: "Yes" to "rent the cheapest NVIDIA box once more (2 h cap, destroyed after) to measure the first two changes on a card", of which it took 9.6; the fifth: "Yes" to "rent the cheapest NVIDIA box once more (2 h cap, destroyed after) when the array fix passes its dry run", of which it took 50.6).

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

## The third rental (row 3), 12-06

- Why: the lane's start was rewritten (`4c8aefe`: the driver's own
  calls, the device's code compiled when the binary is built); on the
  second rental it was 0.21 to 0.27 s, twice upstream's whole run.
- Which box: the cheapest offer of the same search as row 2. This time
  that was the same model of card under the same driver with a Core
  i3-4130 (2 cores, 4 threads, 2 for the container): a slower and
  smaller CPU than rows 1 and 2 had. Same image, though nothing of it
  was used but the driver's library and, for upstream's binaries,
  libnvrtc: the box compiled nothing.
- Sent: `bundle.tgz` (8.0 MB, 259 files: 27 programs' sources,
  bendbis's binaries and device files of them built here with what it
  emitted for them, their answers here, upstream bend's binaries of
  them built here with and without CUDA's headers, the libc all of
  them are linked against, `box.sh`). The API key did not leave this
  machine.
- Course: created 16:21:27; running 16:24:02 (the image was pulled
  this time); the box's own ssh port did not answer, vast's relay did
  (16:27:08; three minutes lost finding that out); bundle copied
  16:27:42; six runs by hand to see the lane on the card before the
  script (all on the device, answers right); `BOX_T=900 ./box.sh`
  started 16:27:59 and ended by 16:36:10 (482 s by its own count;
  stderr empty); report copied back, and each run's `--gpu-stats`;
  three more runs by hand of `gemmf` 1024, bendbis's and upstream's;
  destroyed 16:36:58; `vastai show instances` listed nothing at
  16:37:05, 16:37:16 and 16:37:25.
- Watchdogs: a systemd user timer and a background sleep, both
  `vastai destroy instance -y ID`, the form tried on nothing first (it
  answered 404 and did not ask); both were stopped after the destroy.
  A fault of mine there: the `pkill -f` that stopped the second
  matched the shell running it and killed that too (nothing was lost:
  the destroy had already been confirmed).
- Nothing was debugged on rented time. The bundle's `box.sh` had been
  run through here, whole, with `test/gpu/mockcuda.c` in the driver's
  place: the first time the host's side of the lane was run before a
  rental and not only the device's code.
- What came back: `test/gpu/REPORT-gtx1080-3.txt`, as the box wrote it.

## The fourth rental (row 4), 12-06

- Why: two changes made here since the third rental had not been on a
  card or on the box: a task's room (`52597e7`: its own def's words,
  not the widest def's, which was 105 ms of the host's time on ana's
  matrix product at 1024) and a short program's start (`3658306`: no
  huge page under the first 2 MB of a stack or a heap, as many threads
  as the cores the process may use).
- Which box: two offers stood at the cheapest price of the same search
  as rows 2 and 3 ($0.0414/h), row 2's kind (Xeon, 6 threads) and row
  3's (Core i3-4130, 2 for the container). Row 3's was taken, so that
  the times stand beside the third rental's on the same kind of box
  (whether the same machine is not known: same card, CPU, driver,
  memory and address).
- Sent: `bundle.tgz` (8.1 MB, 259 files, made by `test/gpu/bundle.sh`
  at `3db3f6f`, the same 27 programs). The API key did not leave this
  machine.
- Course: created 19:24:57; running 19:25:27; vast's relay answered at
  once (the script used it from the start); bundle copied 19:25:49;
  `BOX_T=900 ./box.sh` started 19:25:54 and ended by 19:33:52 (465 s by
  its own count; stderr empty); report copied back 19:34; six runs by
  hand of `gemmf` 512, 1024 and 2048 with `--gpu-stats` (the host's
  parts); destroyed 19:34:33; `vastai show instances` listed nothing at
  19:34:40 and 19:34:46.
- Watchdogs: a systemd user timer and a background sleep, both `vastai
  destroy instance -y ID`, as the third time; both stopped after the
  destroy, the sleep by its own process id.
- Nothing was debugged on rented time. The bundle's `box.sh` had been
  run through here, whole, with `test/gpu/mockcuda.c` in the driver's
  place (395 s; 26 programs the same on all four lanes, `calc_add`
  given no task).
- What came back: `test/gpu/REPORT-gtx1080-4.txt`, as the box wrote it.

## The fifth rental (row 5), 12-06

- Why: three changes to the GPU lane's host side (`b555cf0`: the device
  keeps a big array from one `!` to the next, an answer is found by its
  place, the card is started when the program starts) had passed the
  mock driver and the bundle's dry run and had not been on a card.
- Which box: the one offer at the cheapest price of the same search
  ($0.0414/h): a GTX 1080 again, but with 14 cores of a Xeon E5-2680 v4
  (56 threads on the host, kernel 5.15). The kind of the third and
  fourth rentals (two cores of a Core i3-4130) was not offered, so this
  rental's times do not stand beside theirs: only beside upstream's on
  the same box.
- Sent: `bundle.tgz` four times (8.5 MB, 268 files, `test/gpu/bundle.sh`:
  the 27 programs and `keep`), at `b555cf0`, at `47a9577`, and twice
  with changes not yet committed then (below); `ab.sh` and `ab2.sh`.
  The API key did not leave this machine.
- Course: created 23:06:51; running 23:08:14; bundle copied and
  `BOX_T=900 ./box.sh` started 23:08:43, ended 23:16 (446 s; stderr
  empty); `ab.sh` and `ab2.sh` by hand to 23:26; the second bundle's
  `box.sh` 23:31:42 to 23:39 (438 s), then `ab2.sh` and `ab.sh` to
  23:45; the third bundle's `box.sh` on `gemmf_*` and `keep` alone and
  `ab.sh`, 23:45 to 23:48; the fourth's `ab.sh` and `ab2.sh`, 23:51 to
  23:56; destroyed 23:57:27; `vastai show instances` listed nothing at
  23:57:34 and 23:57:42.
- **Three changes were made during this rental**, which the four before
  it had not done: what the first report showed was acted on while the
  box was up. Reading more chunks back at a touch (`47a9577`); then the
  pages made writable in one call, four chunks at most a touch, and the
  card's start begun once the threads are made (the commit after it).
  Each passed `mock.sh` here before it went; the first and the last
  also passed the mutants. The last bundle differs from the commit by
  one line (where `CUDA_DEVICE_MAX_CONNECTIONS` is set).
- Watchdogs: a systemd user timer and a background sleep at 60 and 65
  minutes, as before; both stopped after the destroy.
- What came back: `test/gpu/REPORT-gtx1080-5-first.txt` (`b555cf0`),
  `REPORT-gtx1080-5.txt` (`47a9577`), both as the box wrote them, and
  `REPORT-gtx1080-5-ab.txt` (the runs by hand).

## Checked again, 2026-12-07 (the human: "make sure rentals were destroyed correctly")

- `GET https://console.vast.ai/api/v1/instances/` with the account's key,
  at 05:53:47 and at 06:26:20 UTC: `total_instances: 0`, `instances: []`
  both times. (`/api/v0/instances/` answers 410, deprecated.)
- The account's credit, `GET /api/v0/users/current/`: $14.807150638887407
  at both times, the same to the last digit 33 minutes apart, so nothing
  is being billed. (After the fifth rental the table above has $14.8076.)
- No watchdog is left on olimpo: no systemd user timer or unit and no
  process names vast.
- The five instances are the first column of the table. 64398269, 64073398,
  64073393, 64398267 and 64415502 are offers (the second column), not
  instances: there was never an instance by those numbers to destroy.

#!/usr/bin/env bash
# lim.sh SECONDS CMD...: run CMD under a time limit and a memory cap
# (BENDBIS_MEM, default 4G, and no swap). The cap is a scope of the user's
# systemd manager; where there is none (a container) only the time limit
# holds. bin/bendbis runs through this, so every bendbis process is capped.
t="$1"; shift
if [ -S "${XDG_RUNTIME_DIR:-/run/user/$UID}/systemd/private" ] && command -v systemd-run >/dev/null 2>&1; then
  exec timeout "$t" systemd-run --user --scope -q -p MemoryMax="${BENDBIS_MEM:-4G}" -p MemorySwapMax=0 -- "$@"
fi
exec timeout "$t" "$@"

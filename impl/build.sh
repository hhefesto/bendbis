#!/usr/bin/env bash
# Builds impl/bin/bendbis: the pinned Bend compiles impl/Main.bend to
# bin/bendbis.bin, and bin/bendbis is a shim that tells it where impl/ is
# and runs it under a memory cap and a time limit (impl/lim.sh:
# BENDBIS_MEM, default 4G; BENDBIS_TIME, default 600 seconds).
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
bend="${BEND:-$(cd "$here/.." && nix build .#bend --no-link --print-out-paths)/bin/bend}"
mkdir -p "$here/bin"
"$here/lim.sh" 600 "$bend" "$here/Main.bend" -o "$here/bin/bendbis.bin"
cat > "$here/bin/bendbis" <<SHIM
#!/usr/bin/env bash
BENDBIS_HOME="\${BENDBIS_HOME:-$here}" exec "$here/lim.sh" "\${BENDBIS_TIME:-600}" "$here/bin/bendbis.bin" "\$@"
SHIM
chmod +x "$here/bin/bendbis"

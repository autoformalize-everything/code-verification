#!/bin/sh
# In the afe-bzip2-prooflib image, start this checkout's builds from the image's prebuilt copy of
# the engine at the fork's base commit (/opt/code-verification, read-only):
# - each Lake package's .lake (Arm64, AsmCore, ProofLib/Core, ProofLib/Arm64 with VDec), copied
#   where this checkout has none, so Lake rebuilds only the modules this checkout changed and
#   what imports them (Lake compares the sources' hashes);
# - the Cargo registry, copied to $HOME/.cargo-afe when $CARGO_HOME is read-only, for offline
#   builds (check.sh points CARGO_HOME there).
# Elsewhere it does nothing. Safe to run again.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
IMG=/opt/code-verification
[ -d "$IMG" ] || exit 0
for d in arm64-semantics/Arm64 arm64-semantics/AsmCore arm64-semantics/ProofLib/Core \
         arm64-semantics/ProofLib/Arm64; do
  if [ -d "$IMG/$d/.lake" ] && [ ! -e "$ROOT/$d/.lake" ]; then
    echo "seed: $d/.lake"
    cp -a "$IMG/$d/.lake" "$ROOT/$d/.lake"
    chmod -R u+w "$ROOT/$d/.lake"
  fi
done
if [ -n "${CARGO_HOME:-}" ] && [ ! -w "$CARGO_HOME" ] && [ ! -e "$HOME/.cargo-afe" ]; then
  echo "seed: \$HOME/.cargo-afe from $CARGO_HOME"
  cp -a "$CARGO_HOME" "$HOME/.cargo-afe"
  chmod -R u+w "$HOME/.cargo-afe"
fi

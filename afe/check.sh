#!/bin/sh
# The fork's check on the bzip2 fixture (afe/bzip2): build arm64-decompile from this checkout,
# regenerate every function's blocks and compare them with the committed ones, then build the
# fixture's Lean package, which kernel-checks every certificate against this checkout's ProofLib.
#
#   afe/check.sh            all of it
#   afe/check.sh F...       regenerate and compare only these functions (the build is the same)
#
# In the afe-bzip2-prooflib image it starts from the image's prebuilt engine (afe/seed.sh), so
# only what this checkout changed is rebuilt. Set JOBS to limit Lake's parallelism.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
AS=$ROOT/arm64-semantics
"$ROOT/afe/seed.sh"
if [ -n "${CARGO_HOME:-}" ] && [ ! -w "$CARGO_HOME" ]; then
  export CARGO_HOME="$HOME/.cargo-afe"
fi
echo "== cargo build arm64-decompile"
(cd "$AS/tools" && cargo build --release --offline --locked --bin arm64-decompile)
echo "== regenerate and compare the blocks"
python3 "$ROOT/afe/bzip2/regen.py" --tool "$AS/tools/target/release/arm64-decompile" "$@"
echo "== lake build (the fixture's certificates)"
(cd "$ROOT/afe/bzip2" && lake build ${JOBS:+-j "$JOBS"})
echo "afe/check: ok"

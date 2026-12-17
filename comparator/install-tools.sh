#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Verifies Lean 4.35's built-in `lake comparator`, `leanexport`, and `leanchecker` + `bwrap`
# sandbox, builds the pinned external kernel(s) and parallel exporter into OUT_DIR (default:
# `$RUNNER_TEMP/comparator-tools`, else `./.lake/comparator-tools`), runs
# `comparator/ShardConfigs.lean --unit-test`, and writes `OUT_DIR/env` with:
#   - `COMPARATOR_BWRAP`: `bubblewrap` (`bwrap`) sandbox used by `lake comparator` and exports;
#   - `COMPARATOR_SANDBOX_MODE`: `strict` (full `--unshare-all --proc /proc`) or
#     `container-shim` (degraded: bind-mounts host `/proc` read-only without PID namespace;
#     requires explicit `COMPARATOR_ALLOW_DEGRADED_SANDBOX=1` opt-in);
#   - `COMPARATOR_LEANEXPORT`: official Lean 4.35 `leanexport` (always used for
#     `ComparatorChallenge.*` exports);
#   - `COMPARATOR_CON_RON`: Lean FRO's Aeneas-verified Rust kernel `leanprover/con-ron` built from
#     source with `comparator/patches/con-ron-stack-32gib.patch` (`32 GiB` virtual worker stack in
#     outer `crates/con-ron/src/driver.rs`, `0` diff and `0` untracked files in
#     `crates/con-ron-core`). The toolchain's bundled `con-ron` hardcodes a `1 GiB` worker stack
#     that overflows on deep ARM64 separation-logic term DAGs;
#   - `COMPARATOR_OLEAN_EXPORT`: parallel Rust `sdiehl/olean-export` (`v0.9.1`, `unsafe_code =
#     "deny"`, plus 1-line `comparator/patches/olean-export-mdata.patch` emitting `"data":{}` on
#     `mdata` records as required by `LeanExport.Parse`);
#   - `COMPARATOR_NANO_LEAN`: `sdiehl/nano-lean` (`nl-fast` `v0.4.1`, `unsafe_code = "deny"`, used
#     by `comparator/bench/run_slices.sh`; skipped when `--no-nl-fast` or
#     `COMPARATOR_INSTALL_NL_FAST=0` is set, e.g. in release jobs that do not run slices).
#
# Opt-in environment flags (all default to 0 / fail-closed):
#   COMPARATOR_INSTALL_SYSTEM_DEPS=1    Allow `sudo apt-get install bubblewrap` / `sudo sysctl`
#   COMPARATOR_ALLOW_DEGRADED_SANDBOX=1 Allow container `bwrap` shim when strict `procfs` mount fails
#   COMPARATOR_INSTALL_NL_FAST=0        Skip fetching and building `nl-fast` (same as `--no-nl-fast`)
#
# Usage: comparator/install-tools.sh [--no-nl-fast] [OUT_DIR]
set -euo pipefail

COMPARATOR_TOOLCHAIN='leanprover/lean4:v4.36.0'
# leanprover/con-ron (unmodified Aeneas-verified `crates/con-ron-core`, 2^62 loop fuel).
CON_RON_REV='de06320fcdce1ee999bb7a751725e5840d54c3fe'
# sdiehl/olean-export, tag v0.9.1 (supports Lean 4.26..=4.36).
OLEAN_EXPORT_REV='053e3d6adba388f9601b9f07a939307a528b0a17'
# sdiehl/nano-lean, tag v0.4.1.
NANO_LEAN_REV='f77c168c02c57becb204242bf6e977d4d33425db'

install_nl_fast="${COMPARATOR_INSTALL_NL_FAST:-1}"
out_arg=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --no-nl-fast)
      install_nl_fast=0
      shift
      ;;
    --help|-h)
      sed -n '9,37p' "$0"
      exit 0
      ;;
    -*)
      echo "::error::unknown option: $1" >&2
      exit 2
      ;;
    *)
      if [[ -n "$out_arg" ]]; then
        echo "::error::unexpected extra argument: $1" >&2
        exit 2
      fi
      out_arg="$1"
      shift
      ;;
  esac
done

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
out="${out_arg:-${RUNNER_TEMP:+$RUNNER_TEMP/comparator-tools}}"
out="${out:-$repo_root/.lake/comparator-tools}"
mkdir -p "$out" "$out/bin"
out="$(cd "$out" && pwd -P)"

repo_toolchain="$(tr -d '[:space:]' < "$repo_root/lean-toolchain")"
if [[ "$repo_toolchain" != "$COMPARATOR_TOOLCHAIN" ]]; then
  echo "::error::lean-toolchain is $repo_toolchain but comparator/install-tools.sh pins" \
    "$COMPARATOR_TOOLCHAIN; verify tool pins against the new Lean release" >&2
  exit 1
fi

lean_prefix="$(cd "$repo_root" && lean --print-prefix)"
lean_prefix="$(cd "$lean_prefix" && pwd -P)"
leanexport_bin="$lean_prefix/bin/leanexport"
leanchecker_bin="$lean_prefix/bin/leanchecker"
lake_bin="$lean_prefix/bin/lake"
for req_bin in "$leanexport_bin" "$leanchecker_bin" "$lake_bin"; do
  if [[ ! -x "$req_bin" ]]; then
    echo "::error::required toolchain binary not found at $req_bin (toolchain $repo_toolchain)" >&2
    exit 1
  fi
done
"$lake_bin" comparator --help > /dev/null

# Locate `bubblewrap` (`bwrap`), required by Lean 4.35's built-in `lake comparator`.
# System package installation and sysctl changes are strictly opt-in (`COMPARATOR_INSTALL_SYSTEM_DEPS=1`).
bwrap_candidate="${COMPARATOR_BWRAP:-bwrap}"
if ! command -v "$bwrap_candidate" > /dev/null 2>&1; then
  if [[ "${COMPARATOR_INSTALL_SYSTEM_DEPS:-0}" == "1" ]]; then
    if command -v sudo > /dev/null 2>&1 && sudo -n true > /dev/null 2>&1; then
      sudo -n apt-get update -qq
      sudo -n apt-get install -y -qq bubblewrap
    elif command -v apt-get > /dev/null 2>&1 && command -v dpkg-deb > /dev/null 2>&1; then
      (
        cd "$out"
        rm -f bubblewrap_*.deb
        apt-get download -q bubblewrap
        dpkg-deb -x bubblewrap_*.deb "$out/bwrap-pkg"
        cp -f "$out/bwrap-pkg/usr/bin/bwrap" "$out/bin/bwrap"
        chmod +x "$out/bin/bwrap"
        rm -rf "$out/bwrap-pkg" bubblewrap_*.deb
      )
      bwrap_candidate="$out/bin/bwrap"
    fi
  fi
fi
bwrap_bin="$(command -v "$bwrap_candidate" || true)"
if [[ -z "$bwrap_bin" || ! -x "$bwrap_bin" ]]; then
  echo "::error::bubblewrap (bwrap) not found; install bubblewrap, set COMPARATOR_BWRAP, or pass COMPARATOR_INSTALL_SYSTEM_DEPS=1" >&2
  exit 1
fi
bwrap_bin="$(realpath "$bwrap_bin")"

sandbox_mode="strict"
if ! env -i "$bwrap_bin" --ro-bind / / --tmpfs /tmp --dev /dev --proc /proc --unshare-all -- /usr/bin/true 2> /dev/null; then
  if [[ "${COMPARATOR_INSTALL_SYSTEM_DEPS:-0}" == "1" ]] \
      && command -v sudo > /dev/null 2>&1 && sudo -n true > /dev/null 2>&1; then
    sudo -n sysctl -w kernel.apparmor_restrict_unprivileged_userns=0 > /dev/null 2>&1 || true
  fi
fi
if ! env -i "$bwrap_bin" --ro-bind / / --tmpfs /tmp --dev /dev --proc /proc --unshare-all -- /usr/bin/true 2> /dev/null; then
  if [[ "${COMPARATOR_ALLOW_DEGRADED_SANDBOX:-0}" != "1" ]]; then
    echo "::error::strict bwrap sandbox (--unshare-all --proc /proc) failed." >&2
    echo "On Ubuntu hosts with AppArmor userns restriction, allow unprivileged userns or pass COMPARATOR_INSTALL_SYSTEM_DEPS=1." >&2
    echo "On containerized runners that forbid nested procfs mounts, explicitly opt into the degraded read-only-/proc shim with COMPARATOR_ALLOW_DEGRADED_SANDBOX=1." >&2
    exit 1
  fi
  # Containerized CI runners (e.g. Kubernetes/Docker with masked `/proc/kcore`) forbid mounting a
  # fresh `procfs` inside an unprivileged user namespace (`Can't mount proc on /newroot/proc:
  # Operation not permitted`). Keep read-only root/tmpfs/IPC/UTS/network isolation while binding
  # host `/proc` read-only instead of `--unshare-pid` + `--proc /proc`.
  sandbox_mode="container-shim"
  shim="$out/bin/bwrap-container-shim"
  {
    echo '#!/bin/bash'
    echo 'set -euo pipefail'
    printf 'real_bwrap=%q\n' "$bwrap_bin"
    cat <<'EOF'
bwrap_opts=()
cmd_opts=()
seen_sep=0
has_share_net=0
for arg in "$@"; do
  if [[ "$seen_sep" -eq 1 ]]; then
    cmd_opts+=("$arg")
  elif [[ "$arg" == "--" ]]; then
    seen_sep=1
    cmd_opts+=("--")
  elif [[ "$arg" == "--share-net" ]]; then
    has_share_net=1
  else
    bwrap_opts+=("$arg")
  fi
done
out_opts=()
i=0
while [[ $i -lt ${#bwrap_opts[@]} ]]; do
  a="${bwrap_opts[$i]}"
  if [[ "$a" == "--proc" && $((i + 1)) -lt ${#bwrap_opts[@]} ]]; then
    p="${bwrap_opts[$((i + 1))]}"
    out_opts+=(--ro-bind "$p" "$p")
    i=$((i + 2))
  elif [[ "$a" == "--unshare-all" ]]; then
    out_opts+=(--unshare-user-try --unshare-ipc --unshare-uts --unshare-cgroup-try)
    if [[ "$has_share_net" -eq 0 ]]; then
      out_opts+=(--unshare-net)
    fi
    i=$((i + 1))
  else
    out_opts+=("$a")
    i=$((i + 1))
  fi
done
exec "$real_bwrap" "${out_opts[@]}" "${cmd_opts[@]}"
EOF
  } > "$shim"
  chmod +x "$shim"
  bwrap_bin="$shim"
  echo "comparator/install-tools.sh: WARNING: installed degraded container bwrap shim at $shim (host /proc bind-mounted read-only, no PID namespace; opted in via COMPARATOR_ALLOW_DEGRADED_SANDBOX=1)" >&2
fi
env -i "$bwrap_bin" --ro-bind / / --tmpfs /tmp --dev /dev --proc /proc --unshare-all -- /usr/bin/true

fetch_rev() { # url rev dir
  if [[ ! -d "$3/.git/refs" ]]; then
    rm -rf "$3/.git"
    git init -q "$3"
    git -C "$3" remote add origin "$1"
  fi
  git -C "$3" fetch -q --depth 1 origin "$2"
  git -C "$3" checkout -q -f --detach FETCH_HEAD
  git -C "$3" clean -fdq
  local got
  got="$(git -C "$3" rev-parse HEAD)"
  [[ "$got" == "$2" ]] || { echo "::error::$1: expected $2, got $got" >&2; exit 1; }
}

# 1. Lean FRO `con-ron` (`--verified`, `0` diff and `0` untracked files in Aeneas-verified
#    `crates/con-ron-core`, `32 GiB` virtual worker stack in outer CLI `crates/con-ron/src/driver.rs`).
fetch_rev https://github.com/leanprover/con-ron.git "$CON_RON_REV" "$out/con-ron-src"
git -C "$out/con-ron-src" apply --check "$repo_root/comparator/patches/con-ron-stack-32gib.patch"
git -C "$out/con-ron-src" apply "$repo_root/comparator/patches/con-ron-stack-32gib.patch"
git -C "$out/con-ron-src" diff --exit-code crates/con-ron-core
if [[ -n "$(git -C "$out/con-ron-src" status --porcelain -- crates/con-ron-core)" ]]; then
  echo "::error::con-ron patch modified or added files under crates/con-ron-core" >&2
  exit 1
fi

# 2. `olean-export` v0.9.1 (`unsafe_code = "deny"`) + 1-line `mdata` `"data":{}` JSON format fix.
fetch_rev https://github.com/sdiehl/olean-export.git "$OLEAN_EXPORT_REV" "$out/olean-export-src"
git -C "$out/olean-export-src" apply --check "$repo_root/comparator/patches/olean-export-mdata.patch"
git -C "$out/olean-export-src" apply "$repo_root/comparator/patches/olean-export-mdata.patch"

# 3. `nano-lean` (`nl-fast` v0.4.1, `unsafe_code = "deny"`), optional for release jobs.
if [[ "$install_nl_fast" == "1" ]]; then
  fetch_rev https://github.com/sdiehl/nano-lean.git "$NANO_LEAN_REV" "$out/nano-lean-src"
fi

# 4. Run Lean sharder pure unit tests and build Rust tools.
(cd "$repo_root" && lake env lean --run comparator/ShardConfigs.lean --unit-test)

cargo build --release --locked \
  --manifest-path "$out/con-ron-src/Cargo.toml" \
  --bin con-ron
cp -f "$out/con-ron-src/target/release/con-ron" "$out/bin/con-ron"

cargo build --release --locked --features mimalloc \
  --manifest-path "$out/olean-export-src/Cargo.toml" \
  --bin olean-export
cp -f "$out/olean-export-src/target/release/olean-export" "$out/bin/olean-export"

if [[ "$install_nl_fast" == "1" ]]; then
  cargo build --release --locked \
    --manifest-path "$out/nano-lean-src/Cargo.toml" \
    --bin nl-fast
  cp -f "$out/nano-lean-src/target/release/nl-fast" "$out/bin/nl-fast"
fi

{
  echo "COMPARATOR_BWRAP=$bwrap_bin"
  echo "COMPARATOR_SANDBOX_MODE=$sandbox_mode"
  echo "COMPARATOR_LEANEXPORT=$leanexport_bin"
  echo "COMPARATOR_OLEAN_EXPORT=$out/bin/olean-export"
  echo "COMPARATOR_CON_RON=$out/bin/con-ron"
  if [[ "$install_nl_fast" == "1" ]]; then
    echo "COMPARATOR_NANO_LEAN=$out/bin/nl-fast"
  fi
  if [[ -x "$lean_prefix/bin/nanoda_bin" ]]; then
    echo "COMPARATOR_NANODA=$lean_prefix/bin/nanoda_bin"
  fi
} > "$out/env"
cat "$out/env"

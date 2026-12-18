#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Runs Lean 4.35's built-in `lake comparator` (`Compare.compareAt`, `Axioms.checkAxioms`, and
# sandboxed kernel replay) across all headline theorems in `comparator/computational.json` and
# `comparator/symbolic.json` (or explicit `CONFIG.json ...` arguments), computing independent
# zero-cut shards directly from compiled Lean `.olean` environments via `comparator/ShardConfigs.lean`.
#
# What stock `lake comparator` owns vs what this script owns:
#   - Stock `lake comparator` (`--challenge-from-export` / `--solution-from-export`):
#     `LeanExport.parseStream`, syntactic statement + transitive constant equality (`Compare.compareAt`),
#     axiom cone verification (`Axioms.checkAxioms`), and sandboxed official C++ `leanchecker --from-export`
#     (plus any `external_kernels` passed in the shard config).
#   - Owned by `comparator/run.sh`:
#     1. Unsandboxed `lake build` of challenge modules FIRST, followed immediately by official Lean 4.35
#        `leanexport` of `ComparatorChallenge.*` inside a read-only `bwrap` sandbox BEFORE building any
#        solution modules.
#     2. Unsandboxed `lake build` of solution modules, Lean `.olean`-based sharding (`ShardConfigs.lean`),
#        and solution NDJSON export inside a read-only `bwrap` sandbox (`olean-export` by default;
#        official `leanexport` via `COMPARATOR_SOLUTION_EXPORTER=leanexport`).
#     3. Optional fast-fail `con-ron --verified` pre-screen across all shards inside read-only `bwrap`
#        BEFORE running single-threaded official `leanchecker` (when `--kernel=con-ron` is selected),
#        aborting all remaining shards immediately on the first failure in either phase.
#     4. A `bwrap-timed` wrapper around `COMPARATOR_BWRAP` that prepends `/usr/bin/time -v` inside `bwrap`
#        to capture per-kernel peak RSS, and an independent post-run check of the actual `<sid>.lake_config.json`
#        files passed to `lake comparator`.
#
# Environment knobs & CLI flags:
#   --kernel=<mode> / COMPARATOR_EXTERNAL_KERNEL=official|con-ron|none|nl-fast|nanoda|lean-paranoid|config
#                                                             (default: official)
#   COMPARATOR_SOLUTION_EXPORTER=olean-export|leanexport      (default: olean-export)
#   COMPARATOR_SHARD_MODE=closure|theorem|none                (default: closure)
#   COMPARATOR_PARALLEL_SHARDS=<N>                            (optional concurrency cap)
#   COMPARATOR_RAM_BUDGET_GIB=<GiB>                           (optional RAM scheduler cap)
#   COMPARATOR_JOBS=<N>                                       (optional threads per external kernel)
#   COMPARATOR_KEEP_EXPORTS=1                                 (retain NDJSON files after run)
#
# Usage:
#   comparator/run.sh                                  # shard in Lean, olean-export, then official lake comparator
#   comparator/run.sh --kernel=con-ron comparator/symbolic.json  # add fast con-ron --verified pre-screen
#   comparator/run.sh [--kernel=<mode>] CONFIG.json... # check explicit comparator config(s)

set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
cd "$repo_root"

cli_kernel=""
cfg_args=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --kernel=*)
      cli_kernel="${1#--kernel=}"
      shift
      ;;
    --kernel)
      [[ $# -ge 2 ]] || { echo "::error::--kernel requires an argument" >&2; exit 1; }
      cli_kernel="$2"
      shift 2
      ;;
    *)
      cfg_args+=("$1")
      shift
      ;;
  esac
done

: "${COMPARATOR_BWRAP:?run comparator/install-tools.sh and source its env file}"
: "${COMPARATOR_LEANEXPORT:?run comparator/install-tools.sh and source its env file}"
COMPARATOR_BWRAP="$(realpath "$COMPARATOR_BWRAP")"
COMPARATOR_LEANEXPORT="$(realpath "$COMPARATOR_LEANEXPORT")"
sandbox_mode="${COMPARATOR_SANDBOX_MODE:-unknown}"
export COMPARATOR_BWRAP

ext_kernel_mode="${cli_kernel:-${COMPARATOR_EXTERNAL_KERNEL:-official}}"
case "$ext_kernel_mode" in
  official|default|leanchecker)
    ext_kernel_mode="none"
    ;;
  paranoid)
    ext_kernel_mode="lean-paranoid"
    ;;
esac
sol_exporter="${COMPARATOR_SOLUTION_EXPORTER:-olean-export}"

if [[ "$sol_exporter" == "olean-export" ]]; then
  : "${COMPARATOR_OLEAN_EXPORT:?run comparator/install-tools.sh and source its env file (or set COMPARATOR_SOLUTION_EXPORTER=leanexport)}"
  COMPARATOR_OLEAN_EXPORT="$(realpath "$COMPARATOR_OLEAN_EXPORT")"
elif [[ "$sol_exporter" != "leanexport" ]]; then
  echo "::error::unsupported COMPARATOR_SOLUTION_EXPORTER=$sol_exporter (expected olean-export or leanexport)" >&2
  exit 1
fi

lean_prefix="$(lean --print-prefix)"
lean_prefix="$(cd "$lean_prefix" && pwd -P)"
export PATH="$lean_prefix/bin:$PATH"

con_ron_bin="${COMPARATOR_CON_RON:-}"
if [[ "$ext_kernel_mode" == "con-ron" ]]; then
  : "${COMPARATOR_CON_RON:?run comparator/install-tools.sh and source its env file (or pass --kernel=official)}"
  con_ron_bin="$(realpath "$COMPARATOR_CON_RON")"
fi

nl_fast_bin="${COMPARATOR_NANO_LEAN:-}"
if [[ "$ext_kernel_mode" == "nl-fast" ]]; then
  : "${COMPARATOR_NANO_LEAN:?run comparator/install-tools.sh and source its env file}"
  nl_fast_bin="$(realpath "$COMPARATOR_NANO_LEAN")"
fi

nanoda_bin="${COMPARATOR_NANODA:-$lean_prefix/bin/nanoda_bin}"
if [[ "$ext_kernel_mode" == "nanoda" ]]; then
  [[ -x "$nanoda_bin" ]] || { echo "::error::nanoda_bin not found at $nanoda_bin" >&2; exit 1; }
  nanoda_bin="$(realpath "$nanoda_bin")"
fi

lean_paranoid_bin="$lean_prefix/bin/leanchecker-paranoid"
if [[ "$ext_kernel_mode" == "lean-paranoid" ]]; then
  [[ -x "$lean_paranoid_bin" ]] || { echo "::error::leanchecker-paranoid not found at $lean_paranoid_bin" >&2; exit 1; }
  lean_paranoid_bin="$(realpath "$lean_paranoid_bin")"
fi

log_dir="${COMPARATOR_LOG_DIR:-$(mktemp -d "${TMPDIR:-/var/tmp}/comparator-logs.XXXXXX")}"
mkdir -p "$log_dir"
log_dir="$(cd "$log_dir" && pwd -P)"
export_dir="$log_dir/exports"
work_dir="$log_dir/work"

# Clean stale per-shard state/verdict/log files in case `$COMPARATOR_LOG_DIR` is reused across runs.
rm -rf "$export_dir" "$work_dir"
rm -f \
  "$log_dir"/*.rc \
  "$log_dir"/*.export_rc \
  "$log_dir"/*.export_s \
  "$log_dir"/*.lake_comparator_s \
  "$log_dir"/*.prescreen_rc \
  "$log_dir"/*.prescreen_s \
  "$log_dir"/*.prescreen_rss_kb \
  "$log_dir"/*.decls \
  "$log_dir"/*.proc_rss_kb \
  "$log_dir"/*.log \
  "$log_dir"/timing_summary.json
mkdir -p "$export_dir" "$work_dir"

nproc_count="$(nproc 2> /dev/null || echo 16)"
default_exp_jobs="$nproc_count"
[[ "$default_exp_jobs" -le 32 ]] || default_exp_jobs=32
export_jobs="${COMPARATOR_EXPORT_JOBS:-$default_exp_jobs}"

# Try 1 GiB soft stack limit first (matching legacy comparator), falling back to 512 MiB (`leantar`).
ulimit -S -s 1048576 2> /dev/null || ulimit -S -s 524288 2> /dev/null || true

comparator_home="$repo_root/.lake/comparator-home"
mkdir -p "$comparator_home"

# Resolve Lake build concurrency via the bundled engine policy (present in both internal and
# public exports), preserving caller-configured `LAKE_JOBS`/`LEAN_JOBS`/`LEAN_NUM_THREADS` if
# the policy script is unavailable.
lean_num_threads=""
if [[ -r "$repo_root/arm64-semantics/scripts/lean-mem-policy" ]]; then
  lean_num_threads="$(sh "$repo_root/arm64-semantics/scripts/lean-mem-policy" --jobs 2>/dev/null || true)"
fi
if [[ ! "$lean_num_threads" =~ ^[1-9][0-9]*$ ]]; then
  lean_num_threads=""
  caller_threads=""
  if [[ -n "${LEAN_NUM_THREADS:-}" && "${LEAN_NUM_THREADS:-}" != "${LEAN_SLOT_SET_NUM_THREADS:-}" ]]; then
    caller_threads="$LEAN_NUM_THREADS"
  fi
  for ov in "${LAKE_JOBS:-}" "${LEAN_JOBS:-}" "$caller_threads"; do
    if [[ "$ov" =~ ^[1-9][0-9]*$ ]]; then
      lean_num_threads="$ov"
      break
    fi
  done
  lean_num_threads="${lean_num_threads:-8}"
fi

build_env=(
  "PATH=$PATH"
  "HOME=$comparator_home"
  "LEAN_ABORT_ON_PANIC=1"
  "LEAN_NUM_THREADS=$lean_num_threads"
  "LAKE_RESTORE_ARTIFACTS=true"
  "LAKE_ARTIFACT_CACHE=false"
  "LAKE_ROOT_ARTIFACT_CACHE=true"
)
for var in LEAN_MAX_MEM_MB LAKE_CACHE_DIR CI GITHUB_ACTIONS ZIG LIBSIGNAL_SRC LIBSIGNAL_NO_CLONE ARM64_UPSTREAM_CACHE RUSTUP_HOME CARGO_HOME TMPDIR; do
  if [[ -n "${!var:-}" ]]; then
    build_env+=("$var=${!var}")
  fi
done
if [[ -f "$repo_root/.GeneratedLean/.rustExports.stamp" ]]; then
  build_env+=("LAKE_TRUST_CACHED_RUST_EXPORTS=true")
fi

# Read-only namespace-isolated `bwrap` wrapper matching `Lake.Check.buildSandboxArgs` (`Check.lean`)
# when `COMPARATOR_SANDBOX_MODE=strict` (or the opted-in container shim when `container-shim`).
run_bwrap_ro() {
  local exe="$1"
  shift
  env -i "$COMPARATOR_BWRAP" \
    --ro-bind / / \
    --tmpfs /home \
    --tmpfs /root \
    --tmpfs /run/user \
    --tmpfs /tmp \
    --dir /tmp/home \
    --dev /dev \
    --proc /proc \
    --clearenv \
    --tmpfs /run \
    --tmpfs /var \
    --ro-bind "$repo_root" "$repo_root" \
    --ro-bind "$lean_prefix" "$lean_prefix" \
    --ro-bind "$exe" "$exe" \
    --ro-bind "$work_dir" "$work_dir" \
    --ro-bind "$export_dir" "$export_dir" \
    --setenv PATH "$lean_prefix/bin:/usr/bin:/bin" \
    --setenv LEAN_PATH "$lean_path" \
    --setenv LEAN_ABORT_ON_PANIC 1 \
    --setenv HOME /tmp/home \
    --unshare-all \
    --die-with-parent \
    --new-session \
    --chdir "$repo_root" \
    -- "$exe" "$@"
}

timer=()
if [[ -x /usr/bin/time ]]; then
  timer=(/usr/bin/time -v)
fi

t_suite0=$SECONDS
is_default_headlines=0
if [[ ${#cfg_args[@]} -eq 0 ]]; then
  is_default_headlines=1
fi

echo "comparator: starting (stack $(ulimit -s) KiB, kernel $(uname -r), sandbox_mode=$sandbox_mode, external_kernel=$ext_kernel_mode, exporter=$sol_exporter, logs in $log_dir)"

# 0. Strictly validate input configs via `comparator/ShardConfigs.lean` (no `.olean`s loaded yet).
targets_json="$(env HOME="$comparator_home" lake env lean --run "$repo_root/comparator/ShardConfigs.lean" --validate-targets "${cfg_args[@]}")"
mapfile -t challenge_build_targets < <(python3 -c 'import json,sys; print("\n".join(json.loads(sys.argv[1])["challenge_modules"]))' "$targets_json")
mapfile -t solution_build_targets < <(python3 -c 'import json,sys; print("\n".join(json.loads(sys.argv[1])["solution_modules"]))' "$targets_json")
[[ ${#challenge_build_targets[@]} -gt 0 ]] || { echo "::error::no challenge_modules resolved" >&2; exit 1; }
[[ ${#solution_build_targets[@]} -gt 0 ]] || { echo "::error::no solution_modules resolved" >&2; exit 1; }

# Merge split `Arm64` (`Arm64/` + `Arm64/Testing/`) and `ProofLib` (`ProofLib/Core/` +
# `ProofLib/Arm64/`) `.olean` trees into `$work_dir/merged_lean_path` (already `--ro-bind`
# mounted inside `run_bwrap_ro`) so `ShardConfigs.lean`, `leanexport`, and `olean-export`
# resolve modules across both halves of each split package root.
merge_split_root() {
  local merged="$1" root="$2"
  shift 2
  python3 - "$merged" "$root" "$@" <<'PY'
import os, sys

merged, root, *dirs = sys.argv[1:]
dirs = [os.path.abspath(d) for d in dirs]

def link_checked(src: str, dst: str, label: str) -> None:
    if os.path.lexists(dst):
        if os.path.realpath(dst) == os.path.realpath(src):
            return
        sys.exit(f"comparator/run.sh: multiple halves of `{root}` contain {label}")
    os.symlink(src, dst)

has_any = False
for d in dirs:
    if os.path.isdir(os.path.join(d, root)):
        has_any = True
        break
    if os.path.isdir(d) and any(e.startswith(f"{root}.") for e in os.listdir(d)):
        has_any = True
        break

if not has_any:
    sys.exit(0)

os.makedirs(os.path.join(merged, root), exist_ok=True)
for d in dirs:
    if os.path.isdir(d):
        for name in os.listdir(d):
            if name.startswith(f"{root}."):
                link_checked(os.path.join(d, name), os.path.join(merged, name), name)
    sub_root = os.path.join(d, root)
    if os.path.isdir(sub_root):
        for dirpath, _dirnames, filenames in os.walk(sub_root):
            rel_dir = os.path.relpath(dirpath, sub_root)
            dst_dir = os.path.join(merged, root) if rel_dir == "." else os.path.join(merged, root, rel_dir)
            os.makedirs(dst_dir, exist_ok=True)
            for fn in filenames:
                rel_file = fn if rel_dir == "." else os.path.join(rel_dir, fn)
                link_checked(os.path.join(dirpath, fn), os.path.join(dst_dir, fn), rel_file)
PY
}

build_merged_lean_path() {
  local raw_lp merged="$work_dir/merged_lean_path"
  raw_lp="$(env HOME="$comparator_home" lake env printenv LEAN_PATH)"
  rm -rf "$merged"
  mkdir -p "$merged"
  merge_split_root "$merged" Arm64 \
    "$repo_root/arm64-semantics/Arm64/.lake/build/lib/lean" \
    "$repo_root/arm64-semantics/Arm64/Testing/.lake/build/lib/lean"
  merge_split_root "$merged" ProofLib \
    "$repo_root/arm64-semantics/ProofLib/Core/.lake/build/lib/lean" \
    "$repo_root/arm64-semantics/ProofLib/Arm64/.lake/build/lib/lean"
  lean_path="$merged:$raw_lp"
}

run_shard_configs() {
  env HOME="$comparator_home" COMPARATOR_MERGED_LEAN_PATH="$lean_path" \
    lake env bash -c 'LEAN_PATH="$COMPARATOR_MERGED_LEAN_PATH" exec lean --run "$@"' \
    comparator-shard-configs "$repo_root/comparator/ShardConfigs.lean" "$@"
}

# 1. Build ONLY `challenge_module`s FIRST, then immediately export every referenced challenge module
#    via official Lean 4.35 `leanexport` inside read-only `bwrap` BEFORE building any solution modules.
echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") challenge-build] pre-warming ${challenge_build_targets[*]}..."
env -i "${build_env[@]}" lake build --no-ansi "${challenge_build_targets[@]}"
build_merged_lean_path

challenge_plan="$work_dir/challenge_plan.json"
run_shard_configs --challenge-plan --out "$challenge_plan" "${cfg_args[@]}"

mapfile -t chal_rows < <(python3 - "$challenge_plan" <<'PY'
import json, pathlib, sys
p = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
for c in p["challenges"]:
    print(f"{c['id']}\t{c['challenge_module']}")
PY
)
declare -A chal_mod_to_id=()
for row in "${chal_rows[@]}"; do
  cid="${row%%$'\t'*}"
  cmod="${row#*$'\t'}"
  chal_mod_to_id["$cmod"]="$cid"
  mapfile -t ctargets < <(python3 -c 'import json,sys; p=json.load(open(sys.argv[1])); print("\n".join(next(c["export_targets"] for c in p["challenges"] if c["id"]==sys.argv[2])))' "$challenge_plan" "$cid")
  cndjson="$export_dir/challenge.$cid.ndjson"
  t0=$SECONDS
  echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") challenge:$cid] official leanexport $cmod (${#ctargets[@]} root consts) in bwrap..."
  run_bwrap_ro "$COMPARATOR_LEANEXPORT" "$cmod" -- "${ctargets[@]}" > "$cndjson" 2> "$log_dir/challenge.$cid.log"
  echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") challenge:$cid] exported in $((SECONDS - t0))s"
done

# 2. Build `solution_module`s and compute exact Lean-environment zero-cut shards via `ShardConfigs.lean`.
echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") solution-build] pre-warming ${solution_build_targets[*]}..."
env -i "${build_env[@]}" lake build --no-ansi "${solution_build_targets[@]}"
build_merged_lean_path

resolved_plan="$work_dir/resolved_plan.json"
run_shard_configs \
  --work-dir "$work_dir" \
  --out-plan "$resolved_plan" \
  --external-kernel "$ext_kernel_mode" \
  --con-ron-bin "$con_ron_bin" \
  --nl-fast-bin "$nl_fast_bin" \
  --nanoda-bin "$nanoda_bin" \
  --lean-paranoid-bin "$lean_paranoid_bin" \
  --nproc "$nproc_count" \
  "${cfg_args[@]}"

mapfile -t shard_ids < <(python3 -c 'import json,sys; print("\n".join(s["id"] for s in json.load(open(sys.argv[1]))["shards"]))' "$resolved_plan")
parallel_shards="$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["parallel_shards"])' "$resolved_plan")"
ram_budget_gib="$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["ram_budget_gib"])' "$resolved_plan")"
ext_jobs="$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["external_kernel_jobs"])' "$resolved_plan")"

# Link every shard to its pre-exported challenge stream (exported BEFORE solution build!).
for sid in "${shard_ids[@]}"; do
  cmod="$(python3 -c 'import json,sys; p=json.load(open(sys.argv[1])); print(next(s["challenge_module"] for s in p["shards"] if s["id"]==sys.argv[2]))' "$resolved_plan" "$sid")"
  cid="${chal_mod_to_id[$cmod]:-}"
  if [[ -z "$cid" || ! -f "$export_dir/challenge.$cid.ndjson" ]]; then
    echo "::error::$sid: missing pre-exported challenge stream for challenge_module '$cmod'" >&2
    exit 1
  fi
  ln -sf "challenge.$cid.ndjson" "$export_dir/$sid.challenge.ndjson"
done

# Helper: kill all active background workers in an associative map immediately on first failure.
abort_active_workers() {
  local -n _pids_ref="$1"
  local p
  for p in "${!_pids_ref[@]}"; do
    kill -TERM "$p" 2> /dev/null || true
    pkill -TERM -P "$p" 2> /dev/null || true
  done
  for p in "${!_pids_ref[@]}"; do
    wait "$p" 2> /dev/null || true
  done
  _pids_ref=()
}

# 3. Export each zero-cut Solution shard inside read-only `bwrap` (early abort on first failure).
export_par="$parallel_shards"
[[ "$export_par" -le 4 ]] || export_par=4
[[ "$export_par" -le "${#shard_ids[@]}" ]] || export_par="${#shard_ids[@]}"
[[ "$export_par" -ge 1 ]] || export_par=1
per_exp_jobs="$(( export_jobs / export_par ))"
[[ "$per_exp_jobs" -ge 4 ]] || per_exp_jobs=4

declare -A exp_pid_sid=()
failed=0
aborted_reason=""

reap_one_export() {
  local finished_pid="" rc=0
  set +e
  wait -p finished_pid -n "${!exp_pid_sid[@]}"
  rc=$?
  set -e
  if [[ -n "$finished_pid" ]]; then
    local fsid="${exp_pid_sid[$finished_pid]:-unknown}"
    unset 'exp_pid_sid[$finished_pid]'
    if [[ "$rc" -ne 0 ]]; then
      failed=1
      aborted_reason="export failed on shard $fsid (exit $rc)"
    fi
  fi
}

for sid in "${shard_ids[@]}"; do
  while [[ "${#exp_pid_sid[@]}" -ge "$export_par" ]]; do
    reap_one_export
    if [[ "$failed" -ne 0 ]]; then
      echo "::error::early abort during export: $aborted_reason" >&2
      abort_active_workers exp_pid_sid
      break 2
    fi
  done
  (
    smod="$(python3 -c 'import json,sys; p=json.load(open(sys.argv[1])); print(next(s["solution_module"] for s in p["shards"] if s["id"]==sys.argv[2]))' "$resolved_plan" "$sid")"
    mapfile -t stargets < <(python3 -c 'import json,sys; p=json.load(open(sys.argv[1])); print("\n".join(next(s["export_targets"] for s in p["shards"] if s["id"]==sys.argv[2])))' "$resolved_plan" "$sid")
    sndjson="$export_dir/$sid.solution.ndjson"
    elog="$log_dir/$sid.export.log"

    t_exp0=$SECONDS
    echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") $sid] exporting solution $smod (${#stargets[@]} root consts, exporter=$sol_exporter) in bwrap..."
    if [[ "$sol_exporter" == "olean-export" ]]; then
      oe_args=(-q -j "$per_exp_jobs")
      for c in "${stargets[@]}"; do
        oe_args+=(-c "$c")
      done
      if ! run_bwrap_ro "$COMPARATOR_OLEAN_EXPORT" "${oe_args[@]}" -- "$smod" > "$sndjson" 2> "$elog"; then
        cat "$elog" >&2
        echo "::error::$sid: olean-export failed" >&2
        echo 1 > "$log_dir/$sid.export_rc"
        exit 1
      fi
    else
      if ! run_bwrap_ro "$COMPARATOR_LEANEXPORT" "$smod" -- "${stargets[@]}" > "$sndjson" 2> "$elog"; then
        cat "$elog" >&2
        echo "::error::$sid: leanexport failed" >&2
        echo 1 > "$log_dir/$sid.export_rc"
        exit 1
      fi
    fi

    exp_s="$((SECONDS - t_exp0))"
    echo "$exp_s" > "$log_dir/$sid.export_s"
    ndjson_mb="$(du -m "$sndjson" | awk '{print $1}')"
    echo 0 > "$log_dir/$sid.export_rc"
    echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") $sid] exported ${ndjson_mb} MiB in ${exp_s}s"
  ) &
  exp_pid_sid[$!]="$sid"
done

while [[ "${#exp_pid_sid[@]}" -gt 0 ]]; do
  reap_one_export
  if [[ "$failed" -ne 0 ]]; then
    echo "::error::early abort during export: $aborted_reason" >&2
    abort_active_workers exp_pid_sid
    break
  fi
done

for sid in "${shard_ids[@]}"; do
  if [[ "$failed" -eq 0 && "$(cat "$log_dir/$sid.export_rc" 2> /dev/null || echo 1)" != "0" ]]; then
    failed=1
  fi
done

# Wrap `COMPARATOR_BWRAP` so each sandboxed kernel runs under `/usr/bin/time -v` inside `bwrap`.
bwrap_timed="$work_dir/bwrap-timed"
{
  echo '#!/usr/bin/env bash'
  echo 'set -euo pipefail'
  printf 'real_bwrap=%q\n' "$COMPARATOR_BWRAP"
  cat <<'EOF'
bwrap_opts=()
cmd_opts=()
seen_sep=0
for arg in "$@"; do
  if [[ "$seen_sep" -eq 1 ]]; then
    cmd_opts+=("$arg")
  elif [[ "$arg" == "--" ]]; then
    seen_sep=1
  else
    bwrap_opts+=("$arg")
  fi
done
if [[ -x /usr/bin/time && "${#cmd_opts[@]}" -gt 0 && "${cmd_opts[0]}" != "/usr/bin/true" ]]; then
  exec "$real_bwrap" "${bwrap_opts[@]}" -- /usr/bin/time -v "${cmd_opts[@]}"
else
  exec "$real_bwrap" "${bwrap_opts[@]}" -- "${cmd_opts[@]}"
fi
EOF
} > "$bwrap_timed"
chmod +x "$bwrap_timed"

# 4a. Fast-fail `con-ron --verified` pre-screen across ALL shards FIRST (when `--kernel=con-ron`),
#     before starting single-threaded official `leanchecker`, aborting immediately on first failure.
prescreen_wall_s=0
if [[ "$failed" -eq 0 ]]; then
  mapfile -t prescreen_rows < <(
    python3 - "$resolved_plan" "$export_dir" "$ram_budget_gib" <<'PY'
import json, math, pathlib, sys
plan = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
exp = pathlib.Path(sys.argv[2])
budget = max(8, int(sys.argv[3]))
rows = []
for s in plan["shards"]:
    ps = s.get("prescreen_kernel")
    if not ps:
        continue
    sid = s["id"]
    sz_bytes = (exp / f"{sid}.solution.ndjson").stat().st_size
    sz_gib = sz_bytes / float(1024 ** 3)
    # `con-ron --verified --jobs=8` peaks around ~1.2x-2.0x NDJSON size (much lower than
    # single-threaded `leanchecker`'s ~4.5x), allowing concurrent pre-screen on >=128 GiB hosts.
    est_gib = min(budget, max(2, int(math.ceil(sz_gib * 2.0))))
    rows.append((sz_bytes, sid, est_gib))
rows.sort(reverse=True)
for _, sid, est_gib in rows:
    print(f"{sid} {est_gib}")
PY
  )

  if [[ "${#prescreen_rows[@]}" -gt 0 ]]; then
    t_ps0=$SECONDS
    echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") pre-screen] running fast con-ron --verified across ${#prescreen_rows[@]} shard(s) BEFORE official leanchecker (parallel_shards=$parallel_shards, ram_budget=${ram_budget_gib}GiB)..."
    declare -A ps_pid_cost=()
    declare -A ps_pid_sid=()
    ps_running_cost=0

    reap_one_prescreen() {
      local finished_pid="" rc=0
      set +e
      wait -p finished_pid -n "${!ps_pid_cost[@]}"
      rc=$?
      set -e
      if [[ -n "$finished_pid" ]]; then
        local fsid="${ps_pid_sid[$finished_pid]:-unknown}"
        ps_running_cost="$(( ps_running_cost - ps_pid_cost[$finished_pid] ))"
        unset 'ps_pid_cost[$finished_pid]'
        unset 'ps_pid_sid[$finished_pid]'
        if [[ "$rc" -ne 0 ]]; then
          failed=1
          aborted_reason="con-ron pre-screen failed on shard $fsid (exit $rc)"
        fi
      fi
    }

    for row in "${prescreen_rows[@]}"; do
      sid="${row%% *}"
      cost="${row#* }"
      while [[ "${#ps_pid_cost[@]}" -ge "$parallel_shards" ]] \
          || { [[ "${#ps_pid_cost[@]}" -gt 0 ]] && [[ "$(( ps_running_cost + cost ))" -gt "$ram_budget_gib" ]]; }; do
        reap_one_prescreen
        if [[ "$failed" -ne 0 ]]; then
          echo "::error::early abort during con-ron pre-screen: $aborted_reason" >&2
          abort_active_workers ps_pid_cost
          break 2
        fi
      done
      (
        t_k0=$SECONDS
        pslog="$log_dir/$sid.prescreen.log"
        sndjson="$export_dir/$sid.solution.ndjson"
        mapfile -t ps_cmd < <(python3 -c 'import json,sys; p=json.load(open(sys.argv[1])); print("\n".join(next(s["prescreen_kernel"]["cmd"] for s in p["shards"] if s["id"]==sys.argv[2])))' "$resolved_plan" "$sid")
        ps_exe="${ps_cmd[0]}"
        ps_args=("${ps_cmd[@]:1}")
        echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") $sid] pre-screen: ${ps_exe##*/} ${ps_args[*]}..."
        set +e
        COMPARATOR_BWRAP="$bwrap_timed" run_bwrap_ro "$ps_exe" "${ps_args[@]}" "$sndjson" > "$pslog" 2>&1
        rc=$?
        set -e
        elapsed="$((SECONDS - t_k0))"
        echo "$rc" > "$log_dir/$sid.prescreen_rc"
        echo "$elapsed" > "$log_dir/$sid.prescreen_s"
        if [[ "$rc" -eq 0 ]]; then
          echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") $sid] con-ron --verified PASS in ${elapsed}s"
        else
          cat "$pslog" >&2
          echo "::error::$sid: con-ron --verified FAILED (exit $rc) in ${elapsed}s" >&2
        fi
        exit "$rc"
      ) &
      new_pid=$!
      ps_pid_cost[$new_pid]="$cost"
      ps_pid_sid[$new_pid]="$sid"
      ps_running_cost="$(( ps_running_cost + cost ))"
    done

    while [[ "${#ps_pid_cost[@]}" -gt 0 ]]; do
      reap_one_prescreen
      if [[ "$failed" -ne 0 ]]; then
        echo "::error::early abort during con-ron pre-screen: $aborted_reason" >&2
        abort_active_workers ps_pid_cost
        break
      fi
    done
    prescreen_wall_s="$((SECONDS - t_ps0))"
  fi
fi

# 4b. Run Lean 4.35's built-in `lake comparator` (`Compare.compareAt`, `Axioms.checkAxioms`, and
#     sandboxed official `leanchecker --from-export`) on every shard, largest NDJSON first,
#     aborting immediately on first failure.
official_wall_s=0
if [[ "$failed" -eq 0 ]]; then
  t_off0=$SECONDS
  mapfile -t sched_rows < <(
    python3 - "$resolved_plan" "$export_dir" "$ram_budget_gib" <<'PY'
import json, math, pathlib, sys
plan = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
exp = pathlib.Path(sys.argv[2])
budget = max(8, int(sys.argv[3]))
rows = []
for s in plan["shards"]:
    sid = s["id"]
    sz_bytes = (exp / f"{sid}.solution.ndjson").stat().st_size
    sz_gib = sz_bytes / float(1024 ** 3)
    # Measured full-tree peak RSS is ~1.35x NDJSON during `LeanExport.parseStream` and ~1.4x-2.05x
    # during official `leanchecker --from-export`; 2.2x allows concurrent computational + symbolic
    # on >=192 GiB hosts while serializing safely on 128 GiB CI runners.
    est_gib = min(budget, max(2, int(math.ceil(sz_gib * 2.2))))
    rows.append((sz_bytes, sid, est_gib))
rows.sort(reverse=True)
for _, sid, est_gib in rows:
    print(f"{sid} {est_gib}")
PY
  )
  echo "[$(printf '%4ds' "$((SECONDS - t_suite0))") lake-comparator] running ${#sched_rows[@]} zero-cut shard(s) (parallel_shards=$parallel_shards, ram_budget=${ram_budget_gib}GiB, ext_kernel=$ext_kernel_mode, ext_jobs=$ext_jobs)..."

  declare -A pid_cost=()
  declare -A pid_sid=()
  running_cost=0

  reap_one_scheduled() {
    local finished_pid="" rc=0
    set +e
    wait -p finished_pid -n "${!pid_cost[@]}"
    rc=$?
    set -e
    if [[ -n "$finished_pid" ]]; then
      local fsid="${pid_sid[$finished_pid]:-unknown}"
      running_cost="$(( running_cost - pid_cost[$finished_pid] ))"
      unset 'pid_cost[$finished_pid]'
      unset 'pid_sid[$finished_pid]'
      if [[ "$rc" -ne 0 ]]; then
        failed=1
        aborted_reason="lake comparator failed on shard $fsid (exit $rc)"
      fi
    fi
  }

  for row in "${sched_rows[@]}"; do
    sid="${row%% *}"
    cost="${row#* }"
    while [[ "${#pid_cost[@]}" -ge "$parallel_shards" ]] \
        || { [[ "${#pid_cost[@]}" -gt 0 ]] && [[ "$(( running_cost + cost ))" -gt "$ram_budget_gib" ]]; }; do
      reap_one_scheduled
      if [[ "$failed" -ne 0 ]]; then
        echo "::error::early abort during lake comparator: $aborted_reason" >&2
        abort_active_workers pid_cost
        break 2
      fi
    done
    (
      t_lc0=$SECONDS
      slog="$log_dir/$sid.log"
      rss_file="$log_dir/$sid.proc_rss_kb"
      shard_subpid="$BASHPID"
      python3 - "$shard_subpid" "$rss_file" <<'PY' &
import os, pathlib, sys, time
root_pid = int(sys.argv[1])
out_file = pathlib.Path(sys.argv[2])
peak_tree_kb = 0
peak_single_kb = 0
def sample():
    children = {}
    rss = {}
    for entry in os.scandir("/proc"):
        if not entry.name.isdigit():
            continue
        pid = int(entry.name)
        try:
            txt = pathlib.Path(f"/proc/{pid}/status").read_text(encoding="utf-8", errors="ignore")
        except OSError:
            continue
        ppid = 0
        vmrss = 0
        for line in txt.splitlines():
            if line.startswith("PPid:"):
                ppid = int(line.split()[1])
            elif line.startswith("VmRSS:"):
                vmrss = int(line.split()[1])
        children.setdefault(ppid, []).append(pid)
        rss[pid] = vmrss
    stack = [root_pid]
    seen = set()
    total = 0
    best = 0
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        r = rss.get(cur, 0)
        total += r
        if r > best:
            best = r
        stack.extend(children.get(cur, ()))
    return total, best
try:
    while True:
        t_kb, s_kb = sample()
        if t_kb > peak_tree_kb:
            peak_tree_kb = t_kb
        if s_kb > peak_single_kb:
            peak_single_kb = s_kb
        out_file.write_text(f"{peak_tree_kb} {peak_single_kb}\n", encoding="utf-8")
        time.sleep(1.0)
except BaseException:
    pass
PY
      mon_pid=$!

      set +e
      env HOME="$comparator_home" COMPARATOR_BWRAP="$bwrap_timed" \
        "${timer[@]}" python3 - "$sid" "$work_dir/$sid.lake_config.json" "$export_dir/$sid.challenge.ndjson" "$export_dir/$sid.solution.ndjson" <<'PY' 2>&1 | tee "$slog"
import os, pty, select, subprocess, sys, time
sid, cfg, chal, sol = sys.argv[1:5]
t0 = time.monotonic()
mfd, sfd = pty.openpty()
p = subprocess.Popen(
    [
        "lake", "comparator",
        f"--config={cfg}",
        f"--challenge-from-export={chal}",
        f"--solution-from-export={sol}",
    ],
    stdin=subprocess.DEVNULL,
    stdout=sfd,
    stderr=sfd,
    close_fds=True,
)
os.close(sfd)
buf = b""
while True:
    try:
        r, _, _ = select.select([mfd], [], [], 0.25)
    except OSError:
        break
    if r:
        try:
            chunk = os.read(mfd, 4096)
        except OSError:
            chunk = b""
        if not chunk:
            break
        buf += chunk
        while b"\n" in buf:
            line, buf = buf.split(b"\n", 1)
            dt = time.monotonic() - t0
            sys.stdout.write(f"[{dt:7.2f}s {sid}] " + line.decode("utf-8", "replace").rstrip("\r") + "\n")
            sys.stdout.flush()
    elif p.poll() is not None:
        while select.select([mfd], [], [], 0)[0]:
            try:
                chunk = os.read(mfd, 4096)
            except OSError:
                break
            if not chunk:
                break
            buf += chunk
            while b"\n" in buf:
                line, buf = buf.split(b"\n", 1)
                dt = time.monotonic() - t0
                sys.stdout.write(f"[{dt:7.2f}s {sid}] " + line.decode("utf-8", "replace").rstrip("\r") + "\n")
                sys.stdout.flush()
        break
if buf:
    dt = time.monotonic() - t0
    sys.stdout.write(f"[{dt:7.2f}s {sid}] " + buf.decode("utf-8", "replace").rstrip("\r") + "\n")
    sys.stdout.flush()
os.close(mfd)
sys.exit(p.wait())
PY
      pipe_status=("${PIPESTATUS[@]}")
      rc="${pipe_status[0]}"
      pipe_rc="${pipe_status[1]:-0}"
      kill "$mon_pid" 2> /dev/null || true
      wait "$mon_pid" 2> /dev/null || true
      set -e
      if [[ "$rc" -eq 0 && "$pipe_rc" -ne 0 ]]; then
        rc="$pipe_rc"
      fi
      echo "$rc" > "$log_dir/$sid.rc"
      echo "$((SECONDS - t_lc0))" > "$log_dir/$sid.lake_comparator_s"
      exit "$rc"
    ) &
    new_pid=$!
    pid_cost[$new_pid]="$cost"
    pid_sid[$new_pid]="$sid"
    running_cost="$(( running_cost + cost ))"
  done

  while [[ "${#pid_cost[@]}" -gt 0 ]]; do
    reap_one_scheduled
    if [[ "$failed" -ne 0 ]]; then
      echo "::error::early abort during lake comparator: $aborted_reason" >&2
      abort_active_workers pid_cost
      break
    fi
  done
  official_wall_s="$((SECONDS - t_off0))"
fi

# 5. Collect per-shard telemetry, measure exact exported declaration overlap across shards (when >1),
#    and verify verdicts fail-closed.
summary=""
if [[ "$failed" -eq 0 ]]; then
  summary="$(python3 - "$resolved_plan" "$log_dir" "$export_dir" "$work_dir" "$sandbox_mode" "$prescreen_wall_s" "$official_wall_s" "$((SECONDS - t_suite0))" <<'PY'
import concurrent.futures, json, os, pathlib, re, sys

plan = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
log_dir = pathlib.Path(sys.argv[2])
export_dir = pathlib.Path(sys.argv[3])
work_dir = pathlib.Path(sys.argv[4])
sandbox_mode = sys.argv[5]
prescreen_wall_s = int(sys.argv[6])
official_wall_s = int(sys.argv[7])
total_wall_s = int(sys.argv[8])

RE_STR = re.compile(rb'^\{"in":(\d+),"str":\{"pre":(\d+),"str":"([^"\\]*)"\}\}\r?$')
RE_NUM = re.compile(rb'^\{"in":(\d+),"num":\{"pre":(\d+),"(?:i|num)":(\d+)\}\}\r?$')
RE_DECL = re.compile(rb'^\{"(axiom|def|thm|opaque)":\{"name":(\d+),')
NEEDLES = (
    b'\n{"in":', b'\n{"thm":', b'\n{"def":', b'\n{"axiom":',
    b'\n{"opaque":', b'\n{"quot":', b'\n{"inductive":',
)

def _scan_ndjson_chunk(args):
    path_str, start, end = args
    name_defs = []
    raw_decls = []
    decl_lines = 0
    with open(path_str, "rb") as fh:
        if start > 0:
            fh.seek(start - 1)
            fh.readline()
            actual_start = fh.tell()
        else:
            actual_start = 0
        if actual_start >= end:
            return name_defs, raw_decls, decl_lines
        buf = b"\n" + fh.read(end - actual_start)
        if not buf.endswith(b"\n"):
            buf += fh.readline()
    hits = []
    for needle in NEEDLES:
        pos = 0
        while True:
            i = buf.find(needle, pos)
            if i == -1:
                break
            hits.append(i + 1)
            pos = i + len(needle)
    hits.sort()
    for s in hits:
        e = buf.find(b"\n", s)
        raw = buf[s:e] if e != -1 else buf[s:]
        if raw.startswith(b'{"in":'):
            ms = RE_STR.match(raw)
            if ms:
                name_defs.append((int(ms.group(1)), int(ms.group(2)), ms.group(3).decode("utf-8")))
                continue
            mn = RE_NUM.match(raw)
            if mn:
                name_defs.append((int(mn.group(1)), int(mn.group(2)), mn.group(3).decode("ascii")))
                continue
            obj = json.loads(raw)
            idx = obj["in"]
            if "str" in obj:
                name_defs.append((idx, obj["str"]["pre"], obj["str"]["str"]))
            elif "num" in obj:
                v = obj["num"]
                name_defs.append((idx, v["pre"], str(v.get("i", v.get("num", "")))))
        else:
            decl_lines += 1
            md = RE_DECL.match(raw)
            if md:
                raw_decls.append((md.group(1).decode("ascii"), int(md.group(2))))
                continue
            obj = json.loads(raw)
            for k in ("axiom", "def", "thm", "opaque", "quot", "inductive"):
                if k in obj:
                    v = obj[k]
                    if isinstance(v, dict) and isinstance(v.get("name"), int):
                        raw_decls.append((k, v["name"]))
                    elif k == "inductive" and isinstance(v, dict) and "types" in v:
                        for t in v["types"]:
                            raw_decls.append((k, t["name"]))
                    elif k == "quot":
                        raw_decls.append(("quot", None))
                    break
    return name_defs, raw_decls, decl_lines

def scan_ndjson_decls_parallel(p: pathlib.Path, ex, chunk_mb: int = 32):
    sz = p.stat().st_size
    if sz == 0:
        return set(), 0
    step = chunk_mb * 1024 * 1024
    tasks = [(str(p), off, min(sz, off + step)) for off in range(0, sz, step)]
    names = {}
    all_raw_decls = []
    total_decl_lines = 0
    for name_defs, raw_decls, decl_lines in ex.map(_scan_ndjson_chunk, tasks):
        total_decl_lines += decl_lines
        for idx, pre, seg in name_defs:
            pstr = names.get(pre, "")
            names[idx] = f"{pstr}.{seg}" if pstr else seg
        all_raw_decls.extend(raw_decls)
    decls = set()
    for k, ni in all_raw_decls:
        if ni is None:
            decls.add((k, k))
        else:
            decls.add((k, names.get(ni, str(ni))))
    return decls, total_decl_lines

# Pre-scan exported NDJSONs in parallel once if needed for decl counts or cross-shard overlap.
scanned_ndjson = {}
need_scan_sids = []
if len(plan["shards"]) >= 2:
    need_scan_sids = [sh["id"] for sh in plan["shards"] if (export_dir / f"{sh['id']}.solution.ndjson").is_file()]
else:
    for sh in plan["shards"]:
        sid = sh["id"]
        pslog_path = log_dir / f"{sid}.prescreen.log"
        slog_path = log_dir / f"{sid}.log"
        comb = (pslog_path.read_text(encoding="utf-8", errors="replace") if pslog_path.is_file() else "") + "\n" + (
            slog_path.read_text(encoding="utf-8", errors="replace") if slog_path.is_file() else ""
        )
        if not re.search(r"con-ron: accepted (\d+) declarations \(--verified\)", comb):
            if (export_dir / f"{sid}.solution.ndjson").is_file():
                need_scan_sids.append(sid)

if need_scan_sids:
    scan_workers = min(16, max(2, os.cpu_count() or 2))
    with concurrent.futures.ProcessPoolExecutor(max_workers=scan_workers) as ex:
        for sid in need_scan_sids:
            scanned_ndjson[sid] = scan_ndjson_decls_parallel(export_dir / f"{sid}.solution.ndjson", ex)

lines = [
    "| Shard | NDJSON (MiB) | Theorems | Decls | Export (s) | Parse+Cmp (s) | Ext Kernel (s / GiB) | Official `leanchecker` (s / GiB) | Shard Tree RSS (GiB) | Verdict |",
    "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |",
]
shard_metrics = []
any_failed = False

for sh in plan["shards"]:
    sid = sh["id"]
    slog_path = log_dir / f"{sid}.log"
    slog = slog_path.read_text(encoding="utf-8", errors="replace") if slog_path.is_file() else ""
    pslog_path = log_dir / f"{sid}.prescreen.log"
    pslog = pslog_path.read_text(encoding="utf-8", errors="replace") if pslog_path.is_file() else ""
    sol_path = export_dir / f"{sid}.solution.ndjson"
    ndjson_mb = round(sol_path.stat().st_size / (1024 * 1024), 1) if sol_path.is_file() else None
    n_thms = len(sh["theorem_names"])
    req_ext = list(sh.get("expects_external_kernel") or [])
    has_prescreen = sh.get("prescreen_kernel") is not None

    exp_s_txt = (log_dir / f"{sid}.export_s").read_text().strip() if (log_dir / f"{sid}.export_s").is_file() else "?"
    lc_s_txt = (log_dir / f"{sid}.lake_comparator_s").read_text().strip() if (log_dir / f"{sid}.lake_comparator_s").is_file() else "?"
    rc_txt = (log_dir / f"{sid}.rc").read_text().strip() if (log_dir / f"{sid}.rc").is_file() else "1"
    ps_rc_txt = (log_dir / f"{sid}.prescreen_rc").read_text().strip() if (log_dir / f"{sid}.prescreen_rc").is_file() else ("0" if not has_prescreen else "1")
    ps_s_txt = (log_dir / f"{sid}.prescreen_s").read_text().strip() if (log_dir / f"{sid}.prescreen_s").is_file() else None

    m_acc = re.search(r"con-ron: accepted (\d+) declarations \(--verified\)", pslog + "\n" + slog)
    decls = int(m_acc.group(1)) if m_acc else None
    if decls is None and sid in scanned_ndjson:
        decls = scanned_ndjson[sid][1]
    if decls is not None:
        (log_dir / f"{sid}.decls").write_text(f"{decls}\n", encoding="utf-8")

    # Parse per-kernel start/accept timestamps and inner-`bwrap` `/usr/bin/time -v` Max RSS.
    kernel_start = {}
    kernel_wall = {}
    kernel_rss_kb = {}
    first_kernel_ts = None
    pending_rss_kb = None
    outer_rss_kb = 0

    for line in slog.splitlines():
        m_ts = re.match(r"^\[\s*([0-9.]+)s\s+\S+\]\s*(.*)$", line)
        if m_ts:
            ts = float(m_ts.group(1))
            body = m_ts.group(2)
            m_run = re.match(r"^Running (.+) kernel on solution$", body)
            if m_run:
                kname = m_run.group(1)
                kernel_start[kname] = ts
                pending_rss_kb = None
                if first_kernel_ts is None:
                    first_kernel_ts = ts
                continue
            m_rss_in = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", body)
            if m_rss_in:
                pending_rss_kb = int(m_rss_in.group(1))
                continue
            m_ok = re.match(r"^(.+) kernel (accepts|rejected) the solution$", body)
            if m_ok:
                kname = m_ok.group(1)
                if kname in kernel_start:
                    kernel_wall[kname] = round(ts - kernel_start[kname], 2)
                if pending_rss_kb is not None:
                    kernel_rss_kb[kname] = pending_rss_kb
                pending_rss_kb = None
        else:
            m_rss_out = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", line)
            if m_rss_out:
                outer_rss_kb = max(outer_rss_kb, int(m_rss_out.group(1)))

    # Parse pre-screen kernel timing & RSS from `<sid>.prescreen.log`.
    ps_rss_kb = None
    ps_wall_s = None
    if has_prescreen:
        m_ps_rss = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", pslog)
        if m_ps_rss:
            ps_rss_kb = int(m_ps_rss.group(1))
        m_ps_el = re.search(r"Elapsed \(wall clock\) time.*?:\s*(?:(\d+):)?(\d+):([0-9.]+)", pslog)
        if m_ps_el:
            hrs = int(m_ps_el.group(1) or 0)
            mins = int(m_ps_el.group(2))
            secs = float(m_ps_el.group(3))
            ps_wall_s = round(hrs * 3600 + mins * 60 + secs, 2)
        elif ps_s_txt is not None and ps_s_txt.isdigit():
            ps_wall_s = float(ps_s_txt)

    proc_tree_kb = 0
    if (log_dir / f"{sid}.proc_rss_kb").is_file():
        parts = (log_dir / f"{sid}.proc_rss_kb").read_text().split()
        if parts:
            proc_tree_kb = int(parts[0])
    all_rss_kbs = [proc_tree_kb, outer_rss_kb] + list(kernel_rss_kb.values())
    if ps_rss_kb is not None:
        all_rss_kbs.append(ps_rss_kb)
    tree_rss_kb = max(all_rss_kbs)
    tree_rss_gib = round(tree_rss_kb / 1048576.0, 2) if tree_rss_kb > 0 else None

    ext_s = None
    ext_rss_gib = None
    if has_prescreen:
        ext_s = ps_wall_s
        if ps_rss_kb is not None:
            ext_rss_gib = round(ps_rss_kb / 1048576.0, 2)
    elif req_ext:
        k0 = req_ext[0]
        ext_s = kernel_wall.get(k0)
        if k0 in kernel_rss_kb:
            ext_rss_gib = round(kernel_rss_kb[k0] / 1048576.0, 2)

    off_s = kernel_wall.get("Lean default")
    off_rss_gib = round(kernel_rss_kb["Lean default"] / 1048576.0, 2) if "Lean default" in kernel_rss_kb else None
    parse_cmp_s = round(first_kernel_ts, 2) if first_kernel_ts is not None else None

    prescreen_ok = (not has_prescreen) or (
        ps_rc_txt == "0" and "con-ron: accepted " in pslog and "(--verified)" in pslog
    )
    lake_ext_req = [] if has_prescreen else req_ext
    shard_ok = (
        prescreen_ok
        and rc_txt == "0"
        and "] Lean default kernel accepts the solution" in slog
        and "] Your solution is okay!" in slog
        and all(f"] {k} kernel accepts the solution" in slog for k in lake_ext_req)
    )

    ext_cell = "-"
    if req_ext:
        ext_cell = f"{ext_s if ext_s is not None else '?'}s / {ext_rss_gib if ext_rss_gib is not None else '?'} GiB"
    off_cell = f"{off_s if off_s is not None else '?'}s / {off_rss_gib if off_rss_gib is not None else '?'} GiB"

    verdict_labels = [f"`{k}`" for k in req_ext] + ["`leanchecker`"]
    if shard_ok:
        (work_dir / f"{sid}.passed").write_text("1\n", encoding="utf-8")
        mode_tag = " [self-comparison benchmark]" if sh.get("is_self_comparison") else ""
        verdict_str = f"PASS ({' + '.join(verdict_labels)}){mode_tag}"
    else:
        any_failed = True
        sys.stderr.write(f"::error::{sid}: verification failed (prescreen_rc={ps_rc_txt}, lake_rc={rc_txt}); see {slog_path}\n")
        verdict_str = f"**FAIL (ps={ps_rc_txt}, lc={rc_txt})**"

    lines.append(
        f"| `{sid}` | {ndjson_mb if ndjson_mb is not None else '?'} | {n_thms} | {decls if decls is not None else '?'} "
        f"| {exp_s_txt} | {parse_cmp_s if parse_cmp_s is not None else '?'} | {ext_cell} | {off_cell} "
        f"| {tree_rss_gib if tree_rss_gib is not None else '?'} | {verdict_str} |"
    )
    shard_metrics.append({
        "id": sid,
        "challenge_module": sh["challenge_module"],
        "solution_module": sh["solution_module"],
        "theorems": n_thms,
        "decls": decls,
        "ndjson_mib": ndjson_mb,
        "is_self_comparison": bool(sh.get("is_self_comparison")),
        "export_s": float(exp_s_txt) if exp_s_txt.replace(".", "", 1).isdigit() else None,
        "lake_comparator_s": float(lc_s_txt) if lc_s_txt.replace(".", "", 1).isdigit() else None,
        "parse_and_compare_s": parse_cmp_s,
        "external_kernels": req_ext,
        "ext_kernel_s": ext_s,
        "ext_kernel_rss_gib": ext_rss_gib,
        "official_leanchecker_s": off_s,
        "official_leanchecker_rss_gib": off_rss_gib,
        "shard_tree_rss_gib": tree_rss_gib,
        "ok": shard_ok,
    })

# Measure exact exported declaration overlap across shards from the pre-scanned NDJSON decl sets.
decl_overlap = []
if not any_failed and len(plan["shards"]) >= 2:
    shard_decl_sets = {
        sh["id"]: scanned_ndjson[sh["id"]][0]
        for sh in plan["shards"]
        if sh["id"] in scanned_ndjson
    }
    sids = [sh["id"] for sh in plan["shards"] if sh["id"] in shard_decl_sets]
    for i in range(len(sids)):
        for j in range(i + 1, len(sids)):
            a, b = sids[i], sids[j]
            da, db = shard_decl_sets[a], shard_decl_sets[b]
            inter = len(da & db)
            if inter > 0:
                decl_overlap.append({
                    "shard_a": a,
                    "shard_b": b,
                    "shared_decls": inter,
                    "decls_a": len(da),
                    "decls_b": len(db),
                    "pct_a": round(100.0 * inter / max(len(da), 1), 1),
                    "pct_b": round(100.0 * inter / max(len(db), 1), 1),
                })

(log_dir / "timing_summary.json").write_text(
    json.dumps(
        {
            "sandbox_mode": sandbox_mode,
            "external_kernel_mode": plan["external_kernel_mode"],
            "prescreen_wall_s": prescreen_wall_s,
            "official_wall_s": official_wall_s,
            "total_wall_s": total_wall_s,
            "shards": shard_metrics,
            "module_overlaps": plan.get("overlaps", []),
            "exported_decl_overlaps": decl_overlap,
        },
        indent=2,
    ) + "\n",
    encoding="utf-8",
)
if decl_overlap:
    lines.append("")
    lines.append("| Shard A | Shard B | Shared Exported Decls |")
    lines.append("| --- | --- | ---: |")
    for o in decl_overlap:
        lines.append(f"| `{o['shard_a']}` | `{o['shard_b']}` | {o['shared_decls']} ({o['pct_a']}% of A={o['decls_a']}, {o['pct_b']}% of B={o['decls_b']}) |")

print("\n".join(lines))
sys.exit(1 if any_failed else 0)
PY
  )" || failed=1
fi

# 6. Independent fail-closed completeness check: reads the ACTUAL `<sid>.lake_config.json` files
#    passed to `lake comparator` (not just `resolved_plan.json`) and asserts challenge-module &
#    permitted_axioms rules on default headline runs.
if [[ "$failed" -eq 0 ]]; then
  python3 - "$resolved_plan" "$work_dir" "$is_default_headlines" "${cfg_args[@]}" <<'PY'
import json, pathlib, sys
plan = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
work_dir = pathlib.Path(sys.argv[2])
is_default_headlines = (sys.argv[3] == "1")
cfg_paths = sys.argv[4:] or ["comparator/computational.json", "comparator/symbolic.json"]
std3 = {"propext", "Quot.sound", "Classical.choice"}

passed_by_src = {}
defs_by_src = {}
for sh in plan["shards"]:
    sid = sh["id"]
    if not (work_dir / f"{sid}.passed").is_file():
        raise SystemExit(f"missing pass marker for shard {sid}")
    lake_cfg_path = work_dir / f"{sid}.lake_config.json"
    if not lake_cfg_path.is_file():
        raise SystemExit(f"missing lake_config.json for shard {sid}")
    lake_cfg = json.loads(lake_cfg_path.read_text(encoding="utf-8"))
    if is_default_headlines:
        cmod = lake_cfg.get("challenge_module", "")
        if not cmod.startswith("ComparatorChallenge."):
            raise SystemExit(f"shard {sid}: challenge_module '{cmod}' does not start with 'ComparatorChallenge.'")
        bad_ax = set(lake_cfg.get("permitted_axioms", [])) - std3
        if bad_ax:
            raise SystemExit(f"shard {sid}: disallowed permitted_axioms {sorted(bad_ax)}")
    src = sh["source_config"]
    passed_by_src.setdefault(src, []).extend(lake_cfg.get("theorem_names", []))
    if lake_cfg.get("definition_names"):
        defs_by_src.setdefault(src, set()).update(lake_cfg["definition_names"])

total = 0
for p in cfg_paths:
    in_cfg = json.loads(pathlib.Path(p).read_text(encoding="utf-8"))
    expected = list(dict.fromkeys(in_cfg["theorem_names"]))
    got_list = passed_by_src.get(p, [])
    if len(got_list) != len(set(got_list)):
        raise SystemExit(f"duplicate theorem coverage across shards for {p}")
    got = set(got_list)
    missing = sorted(set(expected) - got)
    extra = sorted(got - set(expected))
    if missing or extra:
        raise SystemExit(f"theorem coverage mismatch for {p}: missing={missing} extra={extra}")
    exp_defs = set(in_cfg.get("definition_names") or [])
    if exp_defs and not exp_defs.issubset(defs_by_src.get(p, set())):
        raise SystemExit(f"missing definition_names coverage for {p}: {sorted(exp_defs - defs_by_src.get(p, set()))}")
    total += len(expected)

print(f"Verified 100% theorem coverage across {len(plan['shards'])} zero-cut lake comparator shard(s) ({total} theorem(s), external_kernel={plan.get('external_kernel_mode')}).")
print("Your solution is okay!")
PY
fi

if [[ "${COMPARATOR_KEEP_EXPORTS:-0}" != "1" ]]; then
  rm -rf "$export_dir"
fi

total_wall="$((SECONDS - t_suite0))"
echo
echo "$summary"
echo
echo "Sandbox mode: $sandbox_mode"
echo "Total comparator wall time: ${total_wall}s (con-ron pre-screen: ${prescreen_wall_s}s, lake comparator + official leanchecker: ${official_wall_s}s)"

if [[ -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
  {
    echo
    echo "### Comparator (\`lake comparator\`, external_kernel=\`$ext_kernel_mode\`, sandbox_mode=\`$sandbox_mode\`, \`comparator/README.md\`)"
    echo
    echo "$summary"
    echo
    echo "Total wall time: **${total_wall}s** (\`con-ron\` pre-screen: ${prescreen_wall_s}s, \`lake comparator\` + official \`leanchecker\`: ${official_wall_s}s)"
  } >> "$GITHUB_STEP_SUMMARY"
fi

exit "$failed"

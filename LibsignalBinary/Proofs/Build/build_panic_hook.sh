#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministic archive builder for `LibsignalBinary/Proofs/Build/panic_hook.toml`.
# Packs `build/libwave_panic_hook.a` (`getenv`, `strchrnul`, `strncmp` from musl `libc.a` plus
# `__aarch64_{ldadd4_rel,swp1_relax,cas1_relax}` from `libcompiler_builtins`) without modifying
# `build_atoms.sh` or invalidating existing subsystem archives.

set -eu
export LC_ALL=C

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPT_DIR"
REPO_ROOT="$(cd ../../.. && pwd)"

EXPECTED_ELF_SHA256="43c103ec7e4502ab09b419a385c8bdd779fad72b78e5c07eea50ab55bc60523e"

exec python3 - "$REPO_ROOT" "$SCRIPT_DIR" "$EXPECTED_ELF_SHA256" <<'PY'
import hashlib
import os
import pathlib
import shutil
import subprocess
import sys

repo_root = pathlib.Path(sys.argv[1]).resolve()
script_dir = pathlib.Path(sys.argv[2]).resolve()
build_root = script_dir / "build"
expected_elf_sha = sys.argv[3]

def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

stamp_inputs = [
    script_dir / "build_panic_hook.sh",
    repo_root / "scripts/cli-elf-stock",
    repo_root / "rust-toolchain.toml",
    repo_root / "third_party/libsignal/libsignal-session/cli-elf/stock/inputs_stock_stdbin.lock",
]
h_stamp = hashlib.sha256()
h_stamp.update(expected_elf_sha.encode("utf-8") + b"\n")
for sp in stamp_inputs:
    h_stamp.update(sp.name.encode("utf-8") + b":" + sha256_file(sp).encode("utf-8") + b"\n")
stamp_val = h_stamp.hexdigest()

arch_out = build_root / "libwave_panic_hook.a"
stamp_file = build_root / ".panic_hook.stamp"
if stamp_file.is_file() and stamp_file.read_text(encoding="utf-8").strip() == stamp_val and arch_out.is_file():
    sys.exit(0)

# Ensure `build_atoms.sh` has staged `build/elf/libsignal-cli.elf` (and `keep-work` if needed).
subprocess.run(["sh", str(script_dir / "build_atoms.sh")], cwd=script_dir, check=True)

env = os.environ.copy()
for k in ("RUSTUP_TOOLCHAIN", "CARGO_ENCODED_RUSTFLAGS", "RUST_OBJ2LEAN_PERTURB_BYTES"):
    env.pop(k, None)

sysroot = pathlib.Path(
    subprocess.check_output(["rustc", "--print", "sysroot"], cwd=repo_root, env=env, text=True).strip()
).resolve()
verbose = subprocess.check_output(["rustc", "--version", "--verbose"], cwd=repo_root, env=env, text=True)
host = next((l.split(":", 1)[1].strip() for l in verbose.splitlines() if l.startswith("host:")), "")
bin_dir = sysroot / "lib/rustlib" / host / "bin"
llvm_ar = str(bin_dir / "llvm-ar") if (bin_dir / "llvm-ar").is_file() else (shutil.which("llvm-ar") or "llvm-ar")

libc_a = sysroot / "lib/rustlib/aarch64-unknown-linux-musl/lib/self-contained/libc.a"
if not libc_a.is_file():
    raise RuntimeError(f"missing musl self-contained libc.a at {libc_a}")
stage_sub = build_root / "stage_panic_hook"
if stage_sub.exists():
    shutil.rmtree(stage_sub)
stage_sub.mkdir(parents=True, exist_ok=True)

members: list[str] = []
musl_extras = ["getenv.lo", "strchrnul.lo", "strncmp.lo"]
subprocess.run([llvm_ar, "x", str(libc_a)] + musl_extras, cwd=stage_sub, check=True)
for m in musl_extras:
    dst = stage_sub / f"musl_{m[:-3]}.o"
    (stage_sub / m).rename(dst)
    members.append(str(dst))

musl_lib = sysroot / "lib/rustlib/aarch64-unknown-linux-musl/lib"
cb_rlib = next(musl_lib.glob("libcompiler_builtins-*.rlib"))
cb_all = subprocess.check_output([llvm_ar, "t", str(cb_rlib)], text=True).splitlines()
for suf in ("lse_ldadd4_rel.o", "lse_swp1_relax.o", "lse_cas1_relax.o"):
    member = next(x for x in cb_all if x.endswith("-" + suf))
    subprocess.run([llvm_ar, "x", str(cb_rlib), member], cwd=stage_sub, check=True)
    dst = stage_sub / f"ph_cb_{suf}"
    (stage_sub / member).rename(dst)
    members.append(str(dst))

if arch_out.exists():
    arch_out.unlink()
subprocess.run([llvm_ar, "rcsD", str(arch_out)] + members, check=True)
shutil.rmtree(stage_sub)
stamp_file.write_text(stamp_val + "\n", encoding="utf-8")
PY

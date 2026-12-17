#!/bin/sh
# Copyright 2026 Google LLC
#
# All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
# limitations under the License.

# Deterministic out-of-source archive builder for `LibsignalBinary/Proofs/Build/*.toml`.
# Stages or reuses the pinned zero-stub `aarch64-unknown-linux-musl` `libsignal-cli.elf`
# (`43c103ec7e4502ab09b419a385c8bdd779fad72b78e5c07eea50ab55bc60523e`) via `scripts/cli-elf-stock`
# and packs the six subsystem `.a` archives (`libwave_{runtime,cli,wire,crypto,protocol,spqr}.a`)
# consumed by `rust-obj2lean` and `rust-obj2lean place-elf`.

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
build_root = pathlib.Path(sys.argv[2]).resolve() / "build"
expected_elf_sha = sys.argv[3]

def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

stamp_inputs = [
    pathlib.Path(sys.argv[2]).resolve() / "build_atoms.sh",
    repo_root / "scripts/cli-elf-stock",
    repo_root / "rust-toolchain.toml",
    repo_root / "third_party/libsignal/libsignal-session/cli-elf/stock/inputs_stock_stdbin.lock",
]
h_stamp = hashlib.sha256()
h_stamp.update(expected_elf_sha.encode("utf-8") + b"\n")
for sp in stamp_inputs:
    h_stamp.update(sp.name.encode("utf-8") + b":" + sha256_file(sp).encode("utf-8") + b"\n")
stamp_val = h_stamp.hexdigest()

archives = [
    build_root / "libwave_runtime.a",
    build_root / "libwave_cli.a",
    build_root / "libwave_wire.a",
    build_root / "libwave_crypto.a",
    build_root / "libwave_protocol.a",
    build_root / "libwave_spqr.a",
]
elf_out = build_root / "elf/libsignal-cli.elf"
stamp_file = build_root / ".atoms.stamp"

if (
    stamp_file.is_file()
    and stamp_file.read_text(encoding="utf-8").strip() == stamp_val
    and elf_out.is_file()
    and sha256_file(elf_out) == expected_elf_sha
    and all(a.is_file() for a in archives)
):
    sys.exit(0)

build_root.mkdir(parents=True, exist_ok=True)
(build_root / "elf").mkdir(parents=True, exist_ok=True)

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
llvm_nm = str(bin_dir / "llvm-nm") if (bin_dir / "llvm-nm").is_file() else (shutil.which("llvm-nm") or "llvm-nm")

xdg_cache = pathlib.Path(os.environ.get("XDG_CACHE_HOME") or (pathlib.Path.home() / ".cache")).resolve()
cached_keep = xdg_cache / "cli-elf-tmp/keep-work"
repo_elf = repo_root / ".GeneratedLean/cli-elf/libsignal-cli.elf"
local_keep = build_root / "keep-work"

use_cached_keep = False
if (
    repo_elf.is_file()
    and sha256_file(repo_elf) == expected_elf_sha
    and (cached_keep / "objs").is_dir()
):
    rc = subprocess.call(
        [sys.executable, str(repo_root / "scripts/cli-elf-stock"), "--stdbin", "--verify-pin"],
        cwd=repo_root,
        env=env,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    if rc == 0:
        use_cached_keep = True

if use_cached_keep:
    shutil.copy2(repo_elf, elf_out)
    keep_work = cached_keep
else:
    subprocess.run(
        [
            sys.executable,
            str(repo_root / "scripts/cli-elf-stock"),
            "--stdbin",
            "--build",
            "--out-dir",
            str(build_root / "elf"),
            "--keep-work",
            str(local_keep),
        ],
        cwd=repo_root,
        env=env,
        check=True,
    )
    keep_work = local_keep

actual_sha = sha256_file(elf_out)
if actual_sha != expected_elf_sha:
    raise RuntimeError(f"built ELF sha256 {actual_sha} != expected {expected_elf_sha}")

objs_dir = keep_work / "objs"
libc_a = sysroot / "lib/rustlib/aarch64-unknown-linux-musl/lib/self-contained/libc.a"

def defined_globals(obj_path: pathlib.Path) -> set[str]:
    out = subprocess.check_output([llvm_nm, "--defined-only", str(obj_path)], text=True)
    syms: set[str] = set()
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[1] in ("T", "D", "R", "B", "W", "V", "u"):
            syms.add(parts[2])
    return syms

def find_crate_obj(prefix: str) -> pathlib.Path:
    matches = sorted(objs_dir.glob(f"{prefix}-*.o"))
    if len(matches) != 1:
        raise RuntimeError(f"expected exactly 1 `{prefix}-*.o` in {objs_dir}, got {matches}")
    return matches[0]

cli_main_obj = None
cli_alloc_shim_obj = None
for cand in sorted(objs_dir.glob("libsignal_cli-*.o")):
    defs = defined_globals(cand)
    if "main" in defs:
        cli_main_obj = cand
    if "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" in defs:
        cli_alloc_shim_obj = cand
if cli_main_obj is None or cli_alloc_shim_obj is None:
    raise RuntimeError(f"failed to locate libsignal_cli main/alloc_shim objects in {objs_dir}")

stage_root = build_root / "stage"
if stage_root.exists():
    shutil.rmtree(stage_root)
stage_root.mkdir(parents=True)

def pack_archive(arch_path: pathlib.Path, pairs: list[tuple[pathlib.Path, str]]) -> None:
    sub = stage_root / arch_path.stem
    sub.mkdir(parents=True, exist_ok=True)
    members: list[str] = []
    for src, dst_name in pairs:
        dst = sub / dst_name
        shutil.copy2(src, dst)
        members.append(str(dst))
    if arch_path.exists():
        arch_path.unlink()
    subprocess.run([llvm_ar, "rcsD", str(arch_path)] + members, check=True)

pack_archive(build_root / "libwave_cli.a", [
    (find_crate_obj("libsignal_cli_io"), "libsignal_cli_io.o"),
    (cli_main_obj, "libsignal_cli.o"),
    (find_crate_obj("libsignal_cli_handshake"), "libsignal_cli_handshake.o"),
    (find_crate_obj("libsignal_cli_ratchet"), "libsignal_cli_ratchet.o"),
    (find_crate_obj("log"), "log.o"),
    (find_crate_obj("hex"), "hex.o"),
])

pack_archive(build_root / "libwave_wire.a", [
    (find_crate_obj("prost"), "prost.o"),
    (find_crate_obj("bytes"), "bytes.o"),
    (find_crate_obj("uuid"), "uuid.o"),
    (find_crate_obj("hpke_rs"), "hpke_rs.o"),
])

pack_archive(build_root / "libwave_crypto.a", [
    (find_crate_obj("aes"), "aes.o"),
    (find_crate_obj("cpufeatures"), "cpufeatures.o"),
    (find_crate_obj("curve25519_dalek"), "curve25519_dalek.o"),
    (find_crate_obj("x25519_dalek"), "x25519_dalek.o"),
    (find_crate_obj("sha2"), "sha2.o"),
    (find_crate_obj("libcrux_sha2"), "libcrux_sha2.o"),
    (find_crate_obj("libcrux_hmac"), "libcrux_hmac.o"),
    (find_crate_obj("libcrux_ml_kem"), "libcrux_ml_kem.o"),
])

pack_archive(build_root / "libwave_protocol.a", [
    (find_crate_obj("libsignal_protocol"), "libsignal_protocol.o"),
    (find_crate_obj("libsignal_core"), "libsignal_core.o"),
    (find_crate_obj("signal_crypto"), "signal_crypto.o"),
])

pack_archive(build_root / "libwave_spqr.a", [
    (find_crate_obj("spqr"), "spqr.o"),
])

rt_sub = stage_root / "libwave_runtime"
rt_sub.mkdir(parents=True, exist_ok=True)
rt_members: list[str] = []

shutil.copy2(cli_alloc_shim_obj, rt_sub / "cli_alloc_shim.o")
rt_members.append(str(rt_sub / "cli_alloc_shim.o"))

musl_extras = [
    "open.lo", "close.lo", "bcmp.lo", "memcmp.lo", "strlen.lo",
]
subprocess.run([llvm_ar, "x", str(libc_a)] + musl_extras, cwd=rt_sub, check=True)
for m in musl_extras:
    dst = rt_sub / f"musl_{m[:-3]}.o"
    (rt_sub / m).rename(dst)
    rt_members.append(str(dst))

musl_lib = sysroot / "lib/rustlib/aarch64-unknown-linux-musl/lib"
cb_rlib = next(musl_lib.glob("libcompiler_builtins-*.rlib"))
cb_all = subprocess.check_output([llvm_ar, "t", str(cb_rlib)], text=True).splitlines()
for suf in ("lse_cas8_acq_rel.o", "lse_ldadd8_rel.o", "lse_ldadd8_relax.o"):
    member = next(x for x in cb_all if x.endswith("-" + suf))
    subprocess.run([llvm_ar, "x", str(cb_rlib), member], cwd=rt_sub, check=True)
    dst = rt_sub / f"rt_cb_{suf}"
    (rt_sub / member).rename(dst)
    rt_members.append(str(dst))

rt_arch = build_root / "libwave_runtime.a"
if rt_arch.exists():
    rt_arch.unlink()
subprocess.run([llvm_ar, "rcsD", str(rt_arch)] + rt_members, check=True)

shutil.rmtree(stage_root)
stamp_file.write_text(stamp_val + "\n", encoding="utf-8")
PY

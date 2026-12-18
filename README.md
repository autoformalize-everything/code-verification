**Reviewers' site: [google-deepmind.github.io/code-verification](https://google-deepmind.github.io/code-verification/)**: browse the specifications, proofs and checks.

## License

Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.

# Formal Verification of Signal's Security in Lean

This repository contains two independent, machine-checked Lean 4 security proofs for compiled AArch64 machine code of `libsignal` (v0.105.4 + `spqr` v1.6.0) wrapped in a CLI harness (`libsignal-cli`): one in the **symbolic (Dolev–Yao)** model and one in the **computational (game-based)** model. Both verify the linked binary end to end—including cryptographic primitives, protobuf codecs, formatting, I/O, `mallocng` memory allocation, and Rust panic paths—with no external hooks and no instruction overrides.

## Headline Theorems

All **23 headline theorems** (9 computational and 14 symbolic) are proved with zero `sorry`s and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Computational (`Computational/Theorems/`, 9 theorems):**
  - [`Lemmas.lean`](Computational/Theorems/Lemmas.lean) (default build): Lemma 1 (PQXDH, `headlineδ`), Lemma 2 (single Triple Ratchet session, `session_secure`), Lemma 3 (multi-session composition, `model_secure_abstract`), and concrete Round-3 Kyber-1024 decapsulation correctness (`kyber1024_kem_delta_correct`).
  - [`Main.lean`](Computational/Theorems/Main.lean) (`CliElfLib`): Lemma 4 (binary refinement, `libsignal_cli_pq_binary_correct`), Theorem 2a (standard-model binary security, `libsignal_cli_pq_secure_standard_model`), Theorem 2b (random-oracle HKDF binary security, `libsignal_cli_pq_secure_random_oracle_hkdf`), and two concrete $T_A = 2^{64}$ benchmark corollaries (`libsignal_cli_pq_benchmark_clause1`, `libsignal_cli_pq_benchmark_clause2`).
- **Symbolic (`Symbolic/Theorems/`, 14 theorems):**
  - [`ModelSecurity.lean`](Symbolic/Theorems/ModelSecurity.lean) (default build): 10 security properties of the composed PQXDH + SPQR + Triple Ratchet model (forward secrecy, post-compromise security, handshake secrecy, authentication, KCI resistance, session independence, and HNDL resistance).
  - [`RefinementPreservation.lean`](Symbolic/Theorems/RefinementPreservation.lean) (default build): `comp_refinement_preservation_cli`, lifting all 10 model properties across CLI trace refinement.
  - [`Refinement.lean`](Symbolic/Theorems/Refinement.lean) and [`Security.lean`](Symbolic/Theorems/Security.lean) (`CliElfLib`): primitive admissibility (`real_prims_admissible`), binary trace refinement (`comp_refines_cli`), and Theorem 1 (`signal_session_secure`).

## Scope and Key Caveats

- **Plain ELF execution and memory:** Every instruction executes directly from plain loaded ELF memory under a 1 GiB memory budget and 8 MiB stack, with fixed hardware capabilities (`AT_HWCAP = 0x2319fb`, `AT_HWCAP2 = 0`), no initial memory patches, no instruction overrides, and no out-of-memory excuse; Rust panics run through musl `abort` to `SIGABRT`.
- **`SampleNTT` rejection loop:** Because `libcrux_ml_kem`'s compiled `SampleNTT` loop executes directly rather than behind a hook, runs that hit a non-terminating SHAKE-128 matrix seed are excused from termination in binary refinement and symbolic progress, and contribute an explicit seed-divergence term to the computational security bounds. The only `.symtab` trust point is resolving the 6 `SampleNTT` entry points.
- **Cryptographic idealizations:** Theorem 2 instantiates concrete Curve25519/XEdDSA and Round-3 Kyber-1024, retaining Kyber-1024's CBD-noise idealization and per-target public-key collision bound; Theorem 2b additionally assumes random-oracle soundness for the handshake HKDF. Theorem 1 excuses concrete cryptographic byte collisions symbolically.

For the full trusted computing base, specification deviations, and comparisons with prior papers, see:

- [`docs/PAPER_MAP.md`](docs/PAPER_MAP.md) — section-by-section map from the paper to Lean declarations
- [`Computational/docs/TRUSTED_BASE.md`](Computational/docs/TRUSTED_BASE.md) — tiered trusted base, line counts, and audit instructions
- [`Computational/docs/DEVIATIONS.md`](Computational/docs/DEVIATIONS.md) — catalogued computational deviations and caveats
- [`Computational/docs/README.md`](Computational/docs/README.md) — computational proof overview and reading guides
- [`Symbolic/README.md`](Symbolic/README.md) and [`docs/Symbolic/PAPER_DIFFERENCES.md`](docs/Symbolic/PAPER_DIFFERENCES.md) — symbolic model overview and literature comparison
- [`comparator/README.md`](comparator/README.md) — independent kernel replay and statement verification

## Repository Layout

```text
├── Computational/     # Computational (game-based) security specs, proofs, and headline theorems
├── Symbolic/          # Symbolic (Dolev–Yao) model, binary refinement, proofs, and theorems
├── BugInjection/      # Bug-injection disproofs (33 symbolic + 42 computational proved across historical, synthetic, and natural suites)
├── LibsignalBinary/   # Shared AArch64 binary specs, pure protocol models, and machine-code proofs
├── comparator/        # Challenge statements, configs, and replay scripts for `lake comparator`
├── arm64-semantics/   # Formal AArch64 ISA/process semantics, separation logic, and elf2lean
├── third_party/       # Official libsignal crates (v0.105.4 + spqr v1.6.0) and libsignal-cli CLI
├── scripts/           # Stock rust-lld CLI ELF builder (cli-elf-stock) and trusted-closure audit scripts
└── docs/              # Paper-to-code map, symbolic paper differences, and bug-injection catalogs
```

## Building and Verifying

### Prerequisites

- **Lean 4** via [`elan`](https://github.com/leanprover/elan) (`lean-toolchain` pins `leanprover/lean4:v4.36.0`).
- **Rust `1.98.1`** (pinned in [`rust-toolchain.toml`](rust-toolchain.toml); `.GeneratedLean/` depends on the exact `rustc` output, so do not override the pin) with cross-compilation targets, `rust-src`, and LLVM tools:
  ```bash
  rustup toolchain install 1.98.1 \
    --target aarch64-unknown-linux-gnu,aarch64-unknown-linux-musl \
    --component rust-src,llvm-tools-preview
  ```
- **`protoc`** (Protocol Buffers compiler, used by `libsignal`'s `prost-build` scripts), **LLVM `ld.lld` `22.1.8`**, and **[Zig `0.16.0`](https://ziglang.org/)** on `PATH`.
- **`libsignal` `v0.105.4` checkout** (commit `b2a5c30f3245c1bcad04b27b1e752a38321c793d`, required by `scripts/cli-elf-stock` and by `lake build` when extracting `.GeneratedLean/`). Set `LIBSIGNAL_SRC` to the absolute path of a Git checkout at tag `v0.105.4` (alternatively, place or symlink it at `third_party/libsignal/libsignal-session/vendor/libsignal` or `~/sw/libsignal`). For a fresh checkout, run from the repository root before `lake build`:
  ```bash
  git clone --depth 1 --branch v0.105.4 https://github.com/signalapp/libsignal.git ../libsignal
  export LIBSIGNAL_SRC="$PWD/../libsignal"
  ```

### Build and Kernel-Check All Proofs

```bash
# 1. Fetch prebuilt Mathlib:
lake exe cache get

# 2. Raise the soft stack limit (needed by `leantar` on large modules), materialize cached
#    `.olean` files into `.lake/`, and bound parallel Lean workers (about 1 thread per
#    4 GiB of free RAM, plus some headroom), then compile libsignal, extract it to Lean, and
#    check all default Lean proofs (several hours, ~15–34 GiB peak RAM):
ulimit -S -s 524288
export LAKE_RESTORE_ARTIFACTS=true
export LEAN_NUM_THREADS=8   # ~1 per 4 GiB of free RAM; Lake has no -j flag
lake build

# 3. Build the SHA-256-pinned `libsignal-cli` AArch64 ELF from source with stock `rust-lld`, verify
#    its pin, and check the binary-level headline theorems in `CliElfLib`
#    (`Computational/Theorems/Main.lean` and `Symbolic/Theorems/{Security,Refinement}.lean`):
./scripts/cli-elf-stock --stdbin --build
./scripts/cli-elf-stock --stdbin --verify-pin --lean-mod LibsignalBinary/Specifications/SignalSession/CliElf.lean
lake build CliElfLib
lake script run checkCliElfOwner
```

### Verify Headline Theorems with Comparator

Lean 4.35's `lake comparator` (`comparator/run.sh`) checks that all 23 headline theorems match their trusted challenge statements (including all transitive definitions), depend only on standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`), and replay from exported declaration streams in Lean 4.35's C++ kernel (`leanchecker --from-export`), with an optional fast-fail pre-screen in Lean FRO's Aeneas-verified Rust kernel (`con-ron --verified`). See [`comparator/README.md`](comparator/README.md) for details.

Running `comparator/install-tools.sh` and `comparator/run.sh` requires Linux with `bubblewrap` (`bwrap`) namespace sandboxing.

```bash
# 1. Verify lake comparator + bwrap and build pinned con-ron and olean-export:
comparator/install-tools.sh .lake/comparator-tools
set -a; source .lake/comparator-tools/env; set +a

# 2. Build CliElfLib, ComparatorChallenge, and ComparatorSolution, then check all headline theorems:
ulimit -S -s 524288
lake build --no-ansi CliElfLib ComparatorChallenge ComparatorSolution
comparator/run.sh
```

### Audit Axioms and the Trusted Base

After building (`lake build` and `CliElfLib`), [`scripts/trusted-closure.sh`](scripts/trusted-closure.sh) computes the per-theorem transitive declaration closure, enforces that no headline statement unfolds a proof-tree definition, and reports each theorem's axioms. See [`Computational/docs/TRUSTED_BASE.md`](Computational/docs/TRUSTED_BASE.md) for the tiered breakdown and reading guide.

```bash
# Default computational headlines (`Lemmas.lean`):
./scripts/trusted-closure.sh --out-dir /tmp/closure-default

# All 12 banner headlines (`scripts/trust_banner_headlines.txt`: 9 computational + 3 binary symbolic):
./scripts/trusted-closure.sh --headlines-file scripts/trust_banner_headlines.txt --out-dir /tmp/closure-banners

# All 15 symbolic audit headlines (`Symbolic/Theorems/` + `Symbolic/Tests/ExternWitness.lean`):
./scripts/trusted-closure.sh --symbolic --out-dir /tmp/closure-symbolic
```

## License and disclaimer

Copyright 2026 Google LLC

Unless a file states otherwise, the software in this repository is licensed under the license
described in [`LICENSE`](LICENSE). Third-party material, including code copied from
Signal's `libsignal` (AGPL-3.0-only), keeps its own license. The libsignal crates live in
[`third_party/libsignal/`](third_party/libsignal/), with the upstream
[`LICENSE`](third_party/libsignal/LICENSE) and a [`README.md`](third_party/libsignal/README.md)
that lists what is copied from libsignal; each file states its license in its header comment. To
contribute, see [`CONTRIBUTING.md`](CONTRIBUTING.md).

Unless required by applicable law or agreed to in writing, all software distributed here is
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the licenses for the specific language governing permissions and limitations under
those licenses.

This is not an official Google product.

Eligibility for the [Google Open Source Software Vulnerability Rewards
Program](https://bughunters.google.com/open-source-security) is determined by the [Google Open Source Software Vulnerability Reward Program Rules](https://bughunters.google.com/about/rules/open-source/google-open-source-software-vulnerability-reward-program-rules).

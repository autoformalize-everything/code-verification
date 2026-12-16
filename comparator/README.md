# Comparator check of the headline theorems

This directory uses Lean 4.35's built-in `lake comparator` together with Lean FRO's Aeneas-verified Rust kernel [`leanprover/con-ron`](https://github.com/leanprover/con-ron) to verify all 23 headline theorems in `Computational/Theorems/` and `Symbolic/Theorems/` against immutable reference statements in `ComparatorChallenge/`. For each theorem, `lake comparator` checks that:

1. the theorem in the solution has the exact statement of the challenge, and every constant the statement transitively references (plus Lean's kernel primitives and `Quot` builtins) is identical in both;
2. its proof depends only on the standard Lean axioms `propext`, `Quot.sound`, and `Classical.choice`, with no `unsafe` or `partial` declarations;
3. the exported proof closure replays from scratch in Lean 4.35's official C++ kernel (`leanchecker --silent --from-export`), and optionally in a fast-fail pre-screen with `con-ron --verified`, each isolated inside a `bubblewrap` (`bwrap`) Linux namespace sandbox.

## Challenge and solution layout

`lakefile.lean` defines two non-default Lake libraries rooted in `comparator/`:

- **`ComparatorChallenge`** (`ComparatorChallenge/{Computational,Symbolic}.lean` and per-file modules beneath them): **trusted** reference statements matching `Computational/Theorems/` and `Symbolic/Theorems/`. Each file imports only specification modules (never `Proofs/`, enforced by `check_computational_deps.py` and `check_symbolic_deps.py`) and restates each headline theorem with the same fully qualified name and statement, using `sorry`.
- **`ComparatorSolution`** (`ComparatorSolution/{Computational,Symbolic}.lean`): two thin modules that `public import` the proved theorem files and declare nothing themselves.

Any change to a headline theorem statement in `Computational/Theorems/` or `Symbolic/Theorems/` requires the matching update in `ComparatorChallenge/`.

## Trust boundary: `lake comparator` vs `comparator/run.sh`

`comparator/run.sh` passes `--challenge-from-export` and `--solution-from-export` to `lake comparator`. Stock `lake comparator` performs stream parsing, syntactic statement and transitive `ConstantInfo` equality checks, axiom-cone enforcement, and sandboxed official C++ `leanchecker` replay. `comparator/run.sh` and `comparator/ShardConfigs.lean` handle outer orchestration:

1. **Challenge-first build and export:** builds `ComparatorChallenge.*` first and exports every referenced challenge module via official `leanexport` inside a read-only `bwrap` sandbox before building `ComparatorSolution.*`.
2. **Dynamic zero-cut sharding (`ShardConfigs.lean`):** inspects compiled `.olean` headers to resolve theorem locations, validates config schemas strictly, and partitions each config into zero-cut shards by largest-first module containment (`--overlap 0.80` default) without introducing cut axioms or synthetic stubs.
3. **Solution export (`olean-export` default, `leanexport` opt-in):** exports each solution shard inside read-only `bwrap` via [`sdiehl/olean-export`](https://github.com/sdiehl/olean-export) (`v0.9.1`, `unsafe_code = "deny"`, with `comparator/patches/olean-export-mdata.patch`), or official `leanexport` when `COMPARATOR_SOLUTION_EXPORTER=leanexport` is set. Because every solution stream is compared against official `leanexport` challenge output and replayed by `leanchecker`, a corrupted export causes rejection rather than a false pass.
4. **Kernel selection:** `run.sh` defaults to `--kernel=official` (official `leanchecker` only). Passing `--kernel=con-ron` runs `con-ron --verified` on the exported NDJSON stream inside read-only `bwrap` first as a fast-fail pre-screen (verified end-to-end via `run.sh` on both `symbolic.json` and the full 9-headline `computational.json`, see table below). `con-ron` is built at pinned commit `de06320fcd` with a 1-line outer CLI worker-stack increase (`STACK_BYTES = 32 GiB`, zero diff in `crates/con-ron-core`) to handle deep ARM64 separation-logic term DAGs.
5. **Sandbox and telemetry:** requires strict `bwrap --unshare-all --proc /proc` by default (`COMPARATOR_SANDBOX_MODE=strict`), wrapping kernel invocations with `/usr/bin/time -v`. Containerized CI runners that forbid nested `procfs` mounts must opt in explicitly via `COMPARATOR_ALLOW_DEGRADED_SANDBOX=1` (recorded in logs and `timing_summary.json`). Host system package/sysctl changes require `COMPARATOR_INSTALL_SYSTEM_DEPS=1`.
6. **Post-run coverage audit:** verifies 100% disjoint theorem coverage, `definition_names` coverage, `ComparatorChallenge.` prefixes, and standard axioms across the actual shard configs passed to `lake comparator`.

## Theorems checked

### Computational (`computational.json`, 9 theorems)

Statements live in `Computational/Specifications/` (`Pqxdh/Security/ReadableHeadline.lean`, `Session/ReadableHeadline.lean`, `Composition/ReadableHeadline.lean`, `LibsignalCli/ReadableHeadlines.lean`, `LibsignalCli/ConcreteBenchmark.lean`, `LibsignalCli/Kyber1024Delta.lean`) and `LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean`.

| Paper / Role | Theorem |
| --- | --- |
| Lemma 1 (PQXDH) | `SignalPqxdh.Security.headlineδ` |
| Lemma 2 (single session) | `CryptoVerification.E2E.session_secure` |
| Lemma 3 (composition) | `CryptoVerification.E2E.model_secure_abstract` |
| Kyber-1024 $\delta_{\mathrm{kem}}$ | `CryptoVerification.E2E.kyber1024_kem_delta_correct` |
| Lemma 4 (binary refinement) | `CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct` |
| Theorem 2a (standard model) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_standard_model` |
| Theorem 2b (random-oracle HKDF) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_random_oracle_hkdf` |
| Concrete $T_A = 2^{64}$ benchmark (Clause 1) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_benchmark_clause1` |
| Concrete $T_A = 2^{64}$ benchmark (Clause 2) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_benchmark_clause2` |

### Symbolic (`symbolic.json`, 14 theorems)

| File (`Symbolic/Theorems/`) | Theorems |
| --- | --- |
| `Security.lean` (Theorem 1) | `Proven.Security.signal_session_secure` |
| `Refinement.lean` | `Proven.Refinement.real_prims_admissible`, `Proven.Refinement.comp_refines_cli` |
| `RefinementPreservation.lean` | `Proven.RefinementPreservation.comp_refinement_preservation_cli` |
| `ModelSecurity.lean` | `Proven.ForwardSecrecy.forward_secrecy`, `Proven.PostCompromiseSecurity.post_compromise_security`, and 8 `Proven.Handshake.*` properties (`alice_initiator_secrecy`, `bob_responder_secrecy`, `authentication`, `peer_authentication`, `handshake_forward_secrecy`, `kci_resistance`, `session_independence`, `hndl_resistance`) |

## Measured timings and overlap

### Full-suite baseline (128 vCPU / 236 GiB Linux workstation)

*(Measured on all 23 headlines—9 computational + 14 symbolic; both configs currently shard into 1 shard each.)*

| Config | Headlines | Exported Decls / NDJSON | `olean-export` (`bwrap`) | Parse + Compare + Axioms | `con-ron --verified` (`--jobs=8`) | Official `leanchecker` (`bwrap`) | Verdict |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `comparator/symbolic.json` | 14 | `274,457` (`12,770 MiB`) | `121s` (`2.0m`) | `9m 38s` PASS | `18m 07s` / `24.73 GiB` PASS | `6h 15m 49s` / `19.01 GiB` PASS | PASS |
| `comparator/computational.json` | 9 | `579,235` (`27,036 MiB`) | `232s` (`3.9m`) | `22m 27s` PASS | `53m 38s` / `52.47 GiB` PASS | Exceeded 24h watchdog (single-threaded) | Statement + axiom + `con-ron` PASS; official `leanchecker` >24h single-threaded |

### Exporter comparison (`leanexport` vs `olean-export`)

Measured on the three slice configs in `comparator/bench/` with exact declaration-set agreement (`0` diff on all three):

| Slice | Mode | Decls | Official `leanexport` | `olean-export` (`-j 16`) | Speedup |
| --- | --- | ---: | ---: | ---: | ---: |
| `s1_sym_model` (`76.1 MiB`) | challenge-checked (10 headlines) | 10,336 | `8.17s` | `2.88s` | `2.8x` |
| `s4_arm64_sha256` (`191.4 MiB`) | self-comparison benchmark | 14,818 | `42.08s` | `7.22s` | `5.8x` |
| `s3_arm64_mlkem` (`375.2 MiB`) | self-comparison benchmark | 17,873 | `38.07s` | `8.34s` | `4.6x` |

### Cross-config overlap

Greedy largest-first containment (`--overlap 0.80`) eliminates intra-config duplicate replay (`1` computational shard + `1` symbolic shard). Across the two full exports, ~218k exported declarations are shared (~88% of symbolic and ~37% of computational, mostly `LibsignalBinary.Proofs` and `arm64-semantics`). Avoiding cross-config replay would require either a single merged config or compositional cut-point verification in upstream `lake comparator`.

## Files in `comparator/`

| File | Role |
| --- | --- |
| `ComparatorChallenge/`, `ComparatorSolution/` | Trusted reference statements (`sorry` bodies importing only `Specifications/`) and thin solution root barrels importing `{Computational,Symbolic}/Theorems/`. |
| `computational.json`, `symbolic.json` | Canonical headline theorem configs restricting `permitted_axioms` to `propext`, `Quot.sound`, and `Classical.choice`. |
| `ShardConfigs.lean` | `.olean`-based dynamic zero-cut sharder and strict config validator. |
| `patches/` | Minimal outer patches applied by `install-tools.sh`: `con-ron-stack-32gib.patch` (`32 GiB` outer worker stack, zero diff in `con-ron-core`) and `olean-export-mdata.patch` (`mdata` JSON formatting). |
| `bench/` | Slice configs (`s1_sym_model.json`, `s4_arm64_sha256.json`, `s3_arm64_mlkem.json`) and `run_slices.sh`. |
| `install-tools.sh` | Verifies `lean-toolchain` (`v4.35.0`), `lake comparator`, `leanexport`, `leanchecker`, and strict `bwrap`; builds pinned `con-ron`, `olean-export`, and optional `nl-fast`; writes `<out>/env`. |
| `run.sh` | Builds and exports challenges first, builds solutions, shards via `ShardConfigs.lean`, exports solution NDJSONs, runs optional `con-ron` pre-screen and mandatory `lake comparator` (`leanchecker`), writes `timing_summary.json`, and audits 100% theorem coverage. |

## Running comparator and slice checks

Running `install-tools.sh`, `run.sh`, and `bench/run_slices.sh` requires Linux with `bubblewrap` (`bwrap`). First build the default libraries, the pinned `libsignal-cli` ELF, and `CliElfLib` as in [`../README.md`](../README.md#building-and-verifying), then run:

```bash
# 1. Verify lake comparator + strict bwrap and build pinned con-ron, olean-export, and nl-fast
#    (pass `--no-nl-fast` if only running `comparator/run.sh`):
comparator/install-tools.sh .lake/comparator-tools
set -a; source .lake/comparator-tools/env; set +a

# 2. Fast slice check (`S1` challenge-checked + `S4` self-comparison benchmark + `nl-fast`):
comparator/bench/run_slices.sh --ci

# 3. Full check of all 23 Computational & Symbolic headline theorems (official leanchecker):
ulimit -S -s 524288
lake build --no-ansi CliElfLib ComparatorChallenge ComparatorSolution
COMPARATOR_LOG_DIR=.lake/comparator-logs comparator/run.sh

# 4. Optional: add fast-fail con-ron --verified pre-screen (verified via run.sh on symbolic.json and 9-headline computational.json):
COMPARATOR_LOG_DIR=.lake/comparator-logs-sym comparator/run.sh --kernel=con-ron comparator/symbolic.json

# 5. Optional: export solution closures with official leanexport instead of olean-export:
COMPARATOR_SOLUTION_EXPORTER=leanexport COMPARATOR_LOG_DIR=.lake/comparator-logs comparator/run.sh
```

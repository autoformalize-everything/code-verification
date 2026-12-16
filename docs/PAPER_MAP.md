# Paper → code map

This document maps each section, figure, table, theorem, and lemma of the paper
*AlphaProof Code: Verifying Signal's Security at the Machine-Code Level* to the Lean declarations
and repository files that formalize it. Sections follow the paper's order (§1–§9 and Appendices
A–C). Each row gives a **status**:

* **proved**: a theorem on `main` whose transitive axioms are only Lean's three standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), fail-closed enforced end-to-end by
  [`comparator/run.sh`](../comparator/run.sh) and reported per theorem by
  [`scripts/trusted-closure.sh`](../scripts/trusted-closure.sh).
* **conditional**: proved under an explicit named hypothesis that is not discharged (specifically,
  Clause 2 of Theorem 2 under the HKDF random-oracle soundness hypothesis).
* **open**: stated on `main` with `sorry` (no headline, main-body, or bug-injection disproof
  theorem uses `sorryAx`; only the 6 leaf `comparator/ComparatorChallenge/` theorem stubs carry
  `sorry` by construction).
* **trusted**: a definition or specification in the trusted computing base (audited by
  [`scripts/trusted-closure.sh`](../scripts/trusted-closure.sh) and catalogued in
  [`Computational/docs/TRUSTED_BASE.md`](../Computational/docs/TRUSTED_BASE.md)).
* **disproof**: a proved theorem refuting a specification on a deliberately broken binary
  ($\neg\mathrm{Sec}(\mathit{Asm}_{\mathrm{bug}})$, i.e., `¬ SignalSessionSecure mutantCliElfBytes`
  on the symbolic side—33 proved bugs—and `DisproofComputational.lean` on the computational
  side—42 proved real-ELF bugs: 41/42 Tier 1a `BinaryRefinementRefuted`, plus
  `Mutants/Synthetic/Bug05` proving Tier 2 `GameAdvantageRefuted` / `BenchmarkGuaranteeRefuted`
  under `BenchmarkSampleNttRare` alongside unconditional Tier 1a—across 67 registered historical,
  synthetic, and natural mutants, §6).

Names are stable; line numbers are omitted. Related guides:
* [`Computational/docs/TRUSTED_BASE.md`](../Computational/docs/TRUSTED_BASE.md) — exact trusted
  closure, tiered line counts, external hook inventory, and reproduction commands.
* [`Computational/docs/README.md`](../Computational/docs/README.md) and
  [`Computational/docs/READING_THE_THEOREMS.md`](../Computational/docs/READING_THE_THEOREMS.md) —
  computational proof guide and ACD19 (Alwen, Coretti, Dodis 2019) game mapping.
* [`Computational/docs/DEVIATIONS.md`](../Computational/docs/DEVIATIONS.md) and
  [`docs/Symbolic/PAPER_DIFFERENCES.md`](Symbolic/PAPER_DIFFERENCES.md) — catalogued differences
  from prior computational and symbolic Signal papers.
* [`BugInjection/README.md`](../BugInjection/README.md) — historical, synthetic, and natural
  bug-injection suite, witnesses, and disproofs.

---

## Quick index of numbered theorems and lemmas

| Paper item | Location | Lean theorem | Trusted statement | Status |
|---|---|---|---|---|
| **Theorem 1** (*Binary symbolic security*) | §5.1.5 | `Proven.Security.signal_session_secure` ([`Symbolic/Theorems/Security.lean`](../Symbolic/Theorems/Security.lean); with `comp_refines_cli` and `real_prims_admissible` in [`Symbolic/Theorems/Refinement.lean`](../Symbolic/Theorems/Refinement.lean)) | `SignalSessionSecureReadable cliElfBytes` ([`Symbolic/Specifications/Security/Readable.lean`](../Symbolic/Specifications/Security/Readable.lean); equivalent to `SignalSessionSecure cliElfBytes` in [`Binary.lean`](../Symbolic/Specifications/Security/Binary.lean)) | proved (`CliElfLib`) |
| **Theorem 2** (*Binary security*, Clause 1 = $H_{\mathrm{lib}}$, Clause 2 = $H_{\mathrm{ro}}$) | §5.2.3 & App. C.4 | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_standard_model` and `libsignal_cli_pq_secure_random_oracle_hkdf` ([`Computational/Theorems/Main.lean`](../Computational/Theorems/Main.lean); concrete $T_A = 2^{64}$ benchmark corollaries `libsignal_cli_pq_benchmark_clause{1,2}`) | `CliSecureStandardModel cliElfBytes` and `CliSecureRandomOracleHkdf cliElfBytes` ([`Computational/Specifications/LibsignalCli/ReadableHeadlines.lean`](../Computational/Specifications/LibsignalCli/ReadableHeadlines.lean); benchmarks in [`ConcreteBenchmark.lean`](../Computational/Specifications/LibsignalCli/ConcreteBenchmark.lean)) | proved (`CliElfLib`; Clause 2 conditional on HKDF random-oracle soundness, DEV-CLI16) |
| **Lemma 1** (*PQXDH*) | App. C.3 | `SignalPqxdh.Security.headlineδ` ([`Computational/Theorems/Lemmas.lean`](../Computational/Theorems/Lemmas.lean)) | `PqxdhCorrectReadable ∧ PqxdhKeyIndReadable ∧ PqxdhAuthReadable` ([`Computational/Specifications/Pqxdh/Security/ReadableHeadline.lean`](../Computational/Specifications/Pqxdh/Security/ReadableHeadline.lean)) | proved |
| **Lemma 2** (*Single session*) | App. C.3 | `CryptoVerification.E2E.session_secure` ([`Computational/Theorems/Lemmas.lean`](../Computational/Theorems/Lemmas.lean)) | `SessionSecureReadable` ([`Computational/Specifications/Session/ReadableHeadline.lean`](../Computational/Specifications/Session/ReadableHeadline.lean)) | proved |
| **Lemma 3** (*Composition*) | App. C.3 | `CryptoVerification.E2E.model_secure_abstract` ([`Computational/Theorems/Lemmas.lean`](../Computational/Theorems/Lemmas.lean)) | `ModelSecureStandardModelReadable ∧ ModelSecureRandomOracleReadable` ([`Computational/Specifications/Composition/ReadableHeadline.lean`](../Computational/Specifications/Composition/ReadableHeadline.lean)) | proved |
| **Kyber-1024 $\delta_{\mathrm{kem}}$** (*KEM correctness*) | App. C.3–C.4 | `CryptoVerification.E2E.kyber1024_kem_delta_correct` ([`Computational/Theorems/Lemmas.lean`](../Computational/Theorems/Lemmas.lean)) | `Kyber1024KemDeltaCorrect` ([`Computational/Specifications/LibsignalCli/Kyber1024Delta.lean`](../Computational/Specifications/LibsignalCli/Kyber1024Delta.lean)) | proved ($\delta_{\mathrm{kem}} = \varepsilon + 2^{-112}$ under `KyberNoiseGap ε`, DEV-PQ21) |
| **Lemma 4** (*Machine code refines the model*) | App. C.3 | `CryptoVerification.SignalSession.libsignal_cli_pq_binary_correct` ([`Computational/Theorems/Main.lean`](../Computational/Theorems/Main.lean)) | `CliPqxdhBinaryCorrect cliElfBytes` ([`LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean`](../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean)) | proved (`CliElfLib`) |

---

## §1 Introduction

| Paper | Code | Notes |
|---|---|---|
| **Fig. 1**: AlphaProof Code workflow (specification assurance, AArch64 semantics, multi-agent proof synthesis, deterministic gatekeeping) | Headline theorems in [`Symbolic/Theorems/`](../Symbolic/Theorems/) and [`Computational/Theorems/`](../Computational/Theorems/); AArch64 semantics in [`arm64-semantics/Arm64/Trusted/`](../arm64-semantics/Arm64/Trusted/); gatekeeper in [`comparator/`](../comparator/) | Detailed in §2.1–§2.4 |

---

## §2 AlphaProof Code

### §2.1 Specification Writing

| Paper | Code | Status / notes |
|---|---|---|
| Thin theorem entrypoints & transitive specification closure | [`Symbolic/Theorems/`](../Symbolic/Theorems/), [`Computational/Theorems/`](../Computational/Theorems/), [`scripts/TrustedClosure.lean`](../scripts/TrustedClosure.lean), [`scripts/trusted-closure.sh`](../scripts/trusted-closure.sh), [`scripts/trust_banner_headlines.txt`](../scripts/trust_banner_headlines.txt) | Trusted-base audit tooling (§5.3) |
| Non-vacuity and premise-satisfiability sanity theorems | Symbolic model: [`Symbolic/Tests/ModelNonVacuity.lean`](../Symbolic/Tests/ModelNonVacuity.lean), [`Symbolic/Proofs/Tests/Model/ComposedNonVacuity.lean`](../Symbolic/Proofs/Tests/Model/ComposedNonVacuity.lean); Symbolic CLI & externs: [`Symbolic/Tests/CliNonvacuity.lean`](../Symbolic/Tests/CliNonvacuity.lean), [`Symbolic/Tests/ExternWitness.lean`](../Symbolic/Tests/ExternWitness.lean); Computational: [`Computational/Tests/NonVacuity/PrimeOrderX25519Satisfiable.lean`](../Computational/Tests/NonVacuity/PrimeOrderX25519Satisfiable.lean), [`PqHeadlineSatisfiable.lean`](../Computational/Tests/NonVacuity/PqHeadlineSatisfiable.lean), [`FirstMessageRoundtrip.lean`](../Computational/Tests/NonVacuity/FirstMessageRoundtrip.lean), [`Computational/Tests/Sanity/InOrder.lean`](../Computational/Tests/Sanity/InOrder.lean), [`Window.lean`](../Computational/Tests/Sanity/Window.lean) | proved |
| Synthetic Mutants (e.g., skipping MAC verification) | [`BugInjection/Mutants/Synthetic/bugs.toml`](../BugInjection/Mutants/Synthetic/bugs.toml), [`BugInjection/Mutants/Synthetic/`](../BugInjection/Mutants/Synthetic/), [`BugInjection/Proofs/Spec/`](../BugInjection/Proofs/Spec/) (e.g., [`SyntheticImplicitRejectMac/Top.lean`](../BugInjection/Proofs/Spec/SyntheticImplicitRejectMac/Top.lean)), [`BugInjection/Mutants/Synthetic/Bug05/DisproofSymbolic.lean`](../BugInjection/Mutants/Synthetic/Bug05/DisproofSymbolic.lean), [`DisproofComputational.lean`](../BugInjection/Mutants/Synthetic/Bug05/DisproofComputational.lean) | 17 Synthetic Mutants (`Bug01`–`Bug17`, each with `NonVacuity.lean`, `DisproofSymbolic.lean` proving `¬ SignalSessionSecure mutantCliElfBytes`, and `DisproofComputational.lean`: 16 Tier 1a `BinaryRefinementRefuted`, plus `Bug05` Tier 2 under `BenchmarkSampleNttRare` alongside unconditional Tier 1a, `0` `sorry`) |
| Historical bug injection | [`BugInjection/README.md`](../BugInjection/README.md), [`BugInjection/Historical/`](../BugInjection/Historical/) | 4 historical vulnerabilities (2 Cheval et al. 2026: `SmallSubgroup`, `WeakState`; 2 CV2F★ CCS '26 UKS: `WrongReceiverUks`, `WrongSenderUks`) proved against both `¬ SignalSessionSecure mutantCliElfBytes` (`DisproofSymbolic.lean`) and Tier 1a `BinaryRefinementRefuted` (`DisproofComputational.lean`, `0` `sorry`; §6) |

### §2.2 Machine-Code Semantics

These live in the [`arm64-semantics`](../arm64-semantics/) submodule (`7f094ceac896` on `main`, `v0.78.0`). Everything under
[`arm64-semantics/Arm64/Trusted/`](../arm64-semantics/Arm64/Trusted/) is trusted.

| Paper | Code | Status / notes |
|---|---|---|
| `ElfRunsTo bin pre post` | `Arm64.Process.ElfRunsTo` ([`arm64-semantics/Arm64/Trusted/Process/Semantics.lean`](../arm64-semantics/Arm64/Trusted/Process/Semantics.lean)); re-exported in [`Arm64/Trusted/Process.lean`](../arm64-semantics/Arm64/Trusted/Process.lean) and [`LibsignalBinary/Specifications/SignalSession/Process.lean`](../LibsignalBinary/Specifications/SignalSession/Process.lean) | trusted (see `review-site/paper/scripts/apcode_stats.py` and [`arm64-semantics/scripts/tcb-map`](../arm64-semantics/scripts/tcb-map)) |
| Machine state, memory permissions, and step relation (`State`, `Program`, `Steps`) | `State` ([`ISA/State.lean`](../arm64-semantics/Arm64/Trusted/ISA/State.lean)), `Memory` ([`ISA/Memory.lean`](../arm64-semantics/Arm64/Trusted/ISA/Memory.lean)), `Program`, `Step`, `Steps` ([`ISA/Semantics.lean`](../arm64-semantics/Arm64/Trusted/ISA/Semantics.lean)) | trusted |
| A64 instruction syntax, decoder, and ASL-derived instruction semantics (476 non-alias A64 instructions = 216 base + 260 FPSIMD; 99 `Instr` constructors) | `Instr` ([`ISA/Syntax.lean`](../arm64-semantics/Arm64/Trusted/ISA/Syntax.lean)), `decode` ([`ISA/Decode.lean`](../arm64-semantics/Arm64/Trusted/ISA/Decode.lean)), `execInst` / `execInstPure` ([`ISA/Semantics.lean`](../arm64-semantics/Arm64/Trusted/ISA/Semantics.lean), [`ISA/Eval.lean`](../arm64-semantics/Arm64/Trusted/ISA/Eval.lean)) | trusted |
| Static ELF64 loader and System V stack/AUXV setup | `ElfImage.parse`, `buildInitialStack`, `ElfImage.loadState`, `loadElf` ([`Process/Loader.lean`](../arm64-semantics/Arm64/Trusted/Process/Loader.lean), [`Process/Types.lean`](../arm64-semantics/Arm64/Trusted/Process/Types.lean)) | trusted |
| Linux AArch64 syscall model (32 syscalls: memory management, file/stream I/O, `futex`, `getrandom`, `exit`/`exit_group`, signal/abort paths) | `Syscall.standardTable` ([`Arm64/Trusted/Syscalls.lean`](../arm64-semantics/Arm64/Trusted/Syscalls.lean) and [`Arm64/Trusted/Syscalls/`](../arm64-semantics/Arm64/Trusted/Syscalls/)) | trusted |
| Relocatable object & symbol-table lookup (`Obj.lookupUnique`) | [`ProofLib/Object/Reloc.lean`](../arm64-semantics/ProofLib/Object/Reloc.lean) | **not trusted** — proof-side object/relocation helper |
| Separation-logic assertion language & `subroutine_ok` | [`Specs/Dsl/SepLogic.lean`](../arm64-semantics/Specs/Dsl/SepLogic.lean), `subroutine_ok` ([`ProofLib/Logic/Hoare.lean`](../arm64-semantics/ProofLib/Logic/Hoare.lean)) | **not trusted** — proof-side DSL & Hoare logic proved sound against `Arm64/Trusted/` in Lean |
| Separation-logic rules, weakest-precondition calculus, and proof automation | [`arm64-semantics/ProofLib/`](../arm64-semantics/ProofLib/) | **not trusted** — proved sound against `Arm64/Trusted/` in Lean |
| Differential validation against Unicorn, Sail Armv9.4-A, and `qemu-aarch64` (25,000 single-instruction + 229 multi-instruction lockstep cases; 200 static ELFs + 6 negative parser fixtures) | [`arm64-semantics/tools/run-trusted-tests/src/main.rs`](../arm64-semantics/tools/run-trusted-tests/src/main.rs), [`arm64-semantics/Arm64/Testing/Generators/TrustedSuite.lean`](../arm64-semantics/Arm64/Testing/Generators/TrustedSuite.lean), [`arm64-semantics/Arm64/Testing/SyscallDiff/README.md`](../arm64-semantics/Arm64/Testing/SyscallDiff/README.md), [`arm64-semantics/Arm64/Testing/ProcessE2E/expected_vectors.json`](../arm64-semantics/Arm64/Testing/ProcessE2E/expected_vectors.json) | empirical validation suite (`apcode_stats.py`) |

### §2.3 Proof Synthesis & §2.4 Gatekeeping

| Paper | Code | Notes |
|---|---|---|
| Spec-amendment protocol example (`memcpy` reading read-only `.rodata`) | [`arm64-semantics/VerifiedLibraries/Musl/README.md`](../arm64-semantics/VerifiedLibraries/Musl/README.md) | Proved in `arm64-semantics` |
| Deterministic gatekeeper (Lean 4.35 `lake comparator` + `con-ron --verified` + `leanchecker --from-export`) | [`comparator/README.md`](../comparator/README.md), [`comparator/run.sh`](../comparator/run.sh), [`comparator/ShardConfigs.lean`](../comparator/ShardConfigs.lean), [`comparator/computational.json`](../comparator/computational.json), [`comparator/symbolic.json`](../comparator/symbolic.json); engine axiom audit [`arm64-semantics/scripts/axiom-audit`](../arm64-semantics/scripts/axiom-audit) | Verifies syntactic identity of theorem statements and transitive definitions, permits only `[propext, Classical.choice, Quot.sound]`, and replays kernel proofs from scratch inside `bwrap` |

---

## §3 Background on Signal

| Paper | Code | Notes |
|---|---|---|
| **Fig. 2**: Signal session (PQXDH handshake followed by Triple Ratchet = Double Ratchet + SPQR) | Upstream Rust implementation in [`third_party/libsignal/README.md`](../third_party/libsignal/README.md) (`libsignal` v0.105.4 + `spqr` v1.6.0) | Protocol details in Appendix A |
| **Table 1**: Summary of verification results (Symbolic vs. Computational attacker, guarantee, assumptions, trusted model, and out-of-scope items) | Symbolic headline: [`Symbolic/Theorems/Security.lean`](../Symbolic/Theorems/Security.lean) (§5.1); Computational headline: [`Computational/Theorems/Main.lean`](../Computational/Theorems/Main.lean) (§5.2); TCB comparison: [`Computational/docs/TRUSTED_BASE.md`](../Computational/docs/TRUSTED_BASE.md) (§5.3) | |

---

## §4 Setup for Verification (`libsignal-cli`)

Both the paper and the repository name the verified binary `libsignal-cli` (an audit harness
wrapping `libsignal` v0.105.4, distinct from the community Java `signal-cli` client).

| Paper | Code | Status / notes |
|---|---|---|
| `libsignal-cli` Rust wrapper (`init`, `send`, `recv`; unverified `keygen` helper) | [`third_party/libsignal/libsignal-session/cli/src/main.rs`](../third_party/libsignal/libsignal-session/cli/src/main.rs), [`lib.rs`](../third_party/libsignal/libsignal-session/cli/src/lib.rs), [`stores.rs`](../third_party/libsignal/libsignal-session/cli/src/stores.rs), [`coins.rs`](../third_party/libsignal/libsignal-session/cli/src/coins.rs), [`public.rs`](../third_party/libsignal/libsignal-session/cli/src/public.rs); crate [`third_party/libsignal/libsignal-session/src/lib.rs`](../third_party/libsignal/libsignal-session/src/lib.rs); roundtrip tests [`tests/cli_pqxdh_roundtrip.rs`](../third_party/libsignal/libsignal-session/tests/cli_pqxdh_roundtrip.rs) | Subject under verification (untrusted source compiled to AArch64 ELF) |
| Verified AArch64 ELF executable ($\mathit{Asm}$) | `cliElfBytes` in [`LibsignalBinary/Specifications/SignalSession/CliElf.lean`](../LibsignalBinary/Specifications/SignalSession/CliElf.lean) | Loaded via `file_bytes%` and pinned by SHA-256; built reproducibly with `rustc 1.98.1`, musl, and stock `rust-lld` via [`scripts/cli-elf-stock`](../scripts/cli-elf-stock) (`--stdbin --build`) |
| **Fig. 3**: Verification boundary (state directory, stdin/stdout, attacker-controlled environment) | `CliRun`, `CliHooks` ([`CliRun.lean`](../LibsignalBinary/Specifications/SignalSession/CliRun.lean)); `cliRun elf` ([`CliBinaryPq.lean`](../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean)); [`CliProcess.lean`](../LibsignalBinary/Specifications/SignalSession/CliProcess.lean), [`Process.lean`](../LibsignalBinary/Specifications/SignalSession/Process.lean) | trusted |
| **Fig. 4**: Bob's state directory before and after `m1` (`ik`, `spk/1`, `opk/2`, `kyber/3`, `sessions/alice`) | `Dir`, `encodeDir`, `PqParty` in [`Run.lean`](../LibsignalBinary/Specifications/SignalSession/Run.lean), [`PqDir.lean`](../LibsignalBinary/Specifications/SignalSession/PqDir.lean), [`PqDirNoMatch.lean`](../LibsignalBinary/Specifications/SignalSession/PqDirNoMatch.lean), [`SmDir.lean`](../LibsignalBinary/Specifications/SignalSession/SmDir.lean) | trusted |
| **Fig. 5**: Bash script scenario (`keygen`, `init`, `send`, `recv`; 15.6M AArch64 instructions across 10 invocations) | `pqInitInputs`, `pqSendInputs`, `pqRecvInputs` ([`PqDir.lean`](../LibsignalBinary/Specifications/SignalSession/PqDir.lean)); concrete CLI traces in [`Symbolic/Tests/CliNonvacuity.lean`](../Symbolic/Tests/CliNonvacuity.lean) | trusted / proved |
| Verified runtime libraries (`mallocng` allocator, musl string/memory routines, Rust `std` helpers, CLI I/O & Rust formatting, Ed25519/Curve25519, X25519, SHA-256 & HMAC-SHA256, SHA-512, AES-256-CBC, Kyber-1024 & ML-KEM-768) | [`arm64-semantics/VerifiedLibraries/Mallocng/`](../arm64-semantics/VerifiedLibraries/Mallocng/), [`arm64-semantics/VerifiedLibraries/MuslRust/`](../arm64-semantics/VerifiedLibraries/MuslRust/), [`arm64-semantics/VerifiedLibraries/RustStd/`](../arm64-semantics/VerifiedLibraries/RustStd/) | **not trusted** — machine code verified in Lean |
| Verified `libsignal` machine-code components with **0 hooked routines** and **0 panic overrides** (`Program.pureMem`, `cliRun`) | [`LibsignalBinary/README.md`](../LibsignalBinary/README.md), `cliRun`, `MlKemSampleNttStuckAt` ([`CliBinaryPq.lean`](../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean)), [`RecordCodecs/Proto.lean`](../LibsignalBinary/Specifications/RecordCodecs/Proto.lean) | Shared binary specs (`0` external hooks; DEV-E8, DEV-PQ1, DEV-CLI19 in [`Computational/docs/DEVIATIONS.md`](../Computational/docs/DEVIATIONS.md)) |

### §4.1 Binary-Level Guarantees

| Paper | Code | Status / notes |
|---|---|---|
| Hook-free, unpatched `Program.pureMem` execution on `cliElfBytes` (6 `SampleNTT` `.symtab` addresses resolved fail-closed via `Obj.lookupUnique`: 5 for `init`/`send`/`recv` plus Kyber-1024 `generate_key_pair` in `keygen`) | `cliRun`, `CliRunsTo`, `CliReachesSampleNttStuck`, `CliReachesSampleNttStuckKeygen` ([`CliElfRun.lean`](../LibsignalBinary/Specifications/SignalSession/CliElfRun.lean), [`CliBinaryPq.lean`](../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean), [`ElfBinding.lean`](../Symbolic/Specifications/Refinement/ElfBinding.lean)) | trusted statement (`CliElfLib`) |
| Termination (up to `SampleNTT` seed divergence, DEV-CLI22), exit codes (`0` ok, `1` clean reject, `2` bad usage/oversized, `SIGABRT` assertion abort), input caps ($2^{20}$ B stdin, $10^6$ B plaintext), and **unconditional no-OOM proof** (1 GiB RAM + 8 MiB stack; reachable session record $\le 1{,}209{,}331\text{ B}$) | Symbolic progress: `CliElfProgress`, `CliReachesSampleNttStuck` ([`ElfBinding.lean`](../Symbolic/Specifications/Refinement/ElfBinding.lean), DEV-CLI22); Computational caps & no-OOM: `stdinCapBytes = 2^20`, `maxPlaintextBytes = 10^6` ([`Run.lean`](../LibsignalBinary/Specifications/SignalSession/Run.lean)), `CliPqxdhElfCorrect` ([`CliBinaryPq.lean`](../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean)) | proved (`CliElfLib`) |

---

## §5 Verifying Signal

### §5.1 Symbolic Proofs

**Fig. 6** illustrates the five-part symbolic architecture: composed protocol model (§5.1.1), ten
model security theorems (§5.1.2), hardware events (§5.1.3), trace refinement $\mathit{Asm}
\sqsubseteq \mathit{Model}$ (§5.1.4), and refinement preservation yielding **Theorem 1** (§5.1.5).

#### §5.1.1 Symbolic Model

| Paper | Code | Status / notes |
|---|---|---|
| DyLean framework (`Traceful`, `ExecTrace`, `AttackerKnows`, `genRand`, `sendMessage`, `storeLocalState`, `LocalStateCompromised`, `logEvent`, `dh`/`dhPk`) | External `DY` (`DyLean`), instantiated in [`Symbolic/Specifications/Model/Composed.lean`](../Symbolic/Specifications/Model/Composed.lean) and [`Instance.lean`](../Symbolic/Specifications/Model/Instance.lean) (`BytesFunctor`, `attackerKnowledge`, `ExecEntryT`) | trusted |
| Equational theories: `symEnc`/`symDec` (AES-256-CBC), 8-byte MAC truncation (`trunc8`), and wire formats | [`EquationalTheory/SymEnc.lean`](../Symbolic/Specifications/Model/EquationalTheory/SymEnc.lean), [`Trunc.lean`](../Symbolic/Specifications/Model/EquationalTheory/Trunc.lean), [`TrWireMsg.lean`](../Symbolic/Specifications/Model/EquationalTheory/TrWireMsg.lean) | trusted |
| X25519 non-canonical high-bit encodings and small-subgroup / 8-torsion variants | `Variant.SubF` (`Fin 4`, `Fin 8`), `normalizeX25519Key`, `isLowOrderKey`, `x25519TorsionVariant` in [`EquationalTheory/X25519.lean`](../Symbolic/Specifications/Model/EquationalTheory/X25519.lean) | trusted; models the non-canonical and 8-torsion keys exercised in §6 |
| Kyber-1024 FO binding of the public key into the shared secret | `CanPQKem`, `Encap.SubF`, `SharedSecret.SubF`, `invertKemPublicKey` in [`EquationalTheory/Kem.lean`](../Symbolic/Specifications/Model/EquationalTheory/Kem.lean) | trusted |
| PQXDH handshake, dynamic compromises, and `breakDH`/`breakKEM` + `invertDH`/`invertKEM` | `registerIdentity`, `registerCorruptIdentity`, `genSignedPrekey`, `genPQPrekey`, `genOneTimePrekey`, `aliceHandshake`, `bobHandshake`, `compromiseIK`/`compromiseSPK`/`compromisePQSPK`/`compromiseOPK`, `breakDH`/`breakKEM`, `invertDH`/`invertKEM`, `PQXDHEvent` in [`Model/PQXDH.lean`](../Symbolic/Specifications/Model/PQXDH.lean) | trusted |
| Triple Ratchet (Double Ratchet coupled with SPQR V1, Cheval et al. 2026) | `trMsgKeys` ([`Model/MsgKeys.lean`](../Symbolic/Specifications/Model/MsgKeys.lean)); `TRState`, `messageEncrypt`, `messageDecrypt`, `messageDecryptSkipped`, `exposeKey`, `exposeSkipped`, `exposeSpqr`, `TREvent` ([`Model/TripleRatchet.lean`](../Symbolic/Specifications/Model/TripleRatchet.lean)); SPQR algebra ([`EquationalTheory/Spqr.lean`](../Symbolic/Specifications/Model/EquationalTheory/Spqr.lean)) | trusted |
| Composed state machine $\mathit{Model}$ (`PQXDH ∘ SPQR ∘ Triple Ratchet`) | `aliceStart`, `bobStart`, `HandshakeSession`, `reachability` in [`Model/Composed.lean`](../Symbolic/Specifications/Model/Composed.lean) and [`Model/Instance.lean`](../Symbolic/Specifications/Model/Instance.lean) | trusted (all 23 transitions in Table 3, App. B.1) |

#### §5.1.2 Security Theorems (**Table 2**)

Role names follow `libsignal`: Alice (`AliceDone`) processes Bob's prekey bundle and sends first
(initiator), while Bob (`BobDone`) publishes prekeys and receives first (responder).

| Table 2 row | Lean theorem ([`Symbolic/Theorems/ModelSecurity.lean`](../Symbolic/Theorems/ModelSecurity.lean)) | Statement & query ([`Symbolic/Specifications/Security/Model.lean`](../Symbolic/Specifications/Security/Model.lean)) | Proof | Status |
|---|---|---|---|---|
| Message secrecy (FS, PCS; Cheval et al. 2026) | `Proven.ForwardSecrecy.forward_secrecy`, `Proven.PostCompromiseSecurity.post_compromise_security` | `ForwardSecrecy` (`FSQuery`), `PostCompromiseSecurity` (`PCSQuery`) | [`TopLevelHelpers/Composed/FS.lean`](../Symbolic/Proofs/TopLevelHelpers/Composed/FS.lean), [`PCS.lean`](../Symbolic/Proofs/TopLevelHelpers/Composed/PCS.lean) | proved |
| Handshake secrecy (Alice = initiator, Bob = responder; Bhargavan et al. 2024 Thms. 7 & 9) | `Proven.Handshake.alice_initiator_secrecy`, `Proven.Handshake.bob_responder_secrecy` | `AliceInitiatorSecrecy` (`AliceInitiatorSecrecyQuery`), `BobResponderSecrecy` (`BobResponderSecrecyQuery`) | [`TopLevelHelpers/Composed/Handshake.lean`](../Symbolic/Proofs/TopLevelHelpers/Composed/Handshake.lean) | proved |
| Authentication & Peer authentication (Bhargavan et al. Thm. 8 & Thm. 1) | `Proven.Handshake.authentication`, `Proven.Handshake.peer_authentication` | `Authentication` (`AuthenticationQuery`), `PeerAuthentication` (`PeerAuthenticationQuery`) | [`TopLevelHelpers/Composed/Handshake.lean`](../Symbolic/Proofs/TopLevelHelpers/Composed/Handshake.lean) | proved |
| Handshake forward secrecy & KCI resistance (Bhargavan et al. Thm. 1) | `Proven.Handshake.handshake_forward_secrecy`, `Proven.Handshake.kci_resistance` | `HandshakeForwardSecrecy` (`ForwardSecrecyQuery`), `KCIResistance` (`KCIQuery`) | [`TopLevelHelpers/Composed/Handshake.lean`](../Symbolic/Proofs/TopLevelHelpers/Composed/Handshake.lean) | proved |
| Session independence (Bhargavan et al. Thm. 1) | `Proven.Handshake.session_independence` | `SessionIndependence` (`SessionIndependenceQuery`) | [`TopLevelHelpers/Composed/Handshake.lean`](../Symbolic/Proofs/TopLevelHelpers/Composed/Handshake.lean) | proved |
| HNDL resistance (Bhargavan et al. Thm. 1) | `Proven.Handshake.hndl_resistance` | `HNDLResistance` (`HNDLQuery`) | [`TopLevelHelpers/Composed/Handshake.lean`](../Symbolic/Proofs/TopLevelHelpers/Composed/Handshake.lean) | proved |
| Model & CLI non-vacuity sanity witnesses | `Proven.ExternWitness.comp_externsSatisfiable_cli` ([`Symbolic/Tests/ExternWitness.lean`](../Symbolic/Tests/ExternWitness.lean)), [`Symbolic/Tests/CliNonvacuity.lean`](../Symbolic/Tests/CliNonvacuity.lean), [`Symbolic/Tests/Nonvacuity.lean`](../Symbolic/Tests/Nonvacuity.lean) | `SanityHonestSession`, `SanityHonestWithOPK`, `SanityHonestWithoutOPK`, `FSPremiseSatisfiable`, `HandshakeSecrecyPremiseSatisfiable` ([`Symbolic/Tests/ModelNonVacuity.lean`](../Symbolic/Tests/ModelNonVacuity.lean)) | [`Proofs/Tests/Model/ComposedNonVacuity.lean`](../Symbolic/Proofs/Tests/Model/ComposedNonVacuity.lean) | proved |

#### §5.1.3 Assembly-Layer Events

| Paper | Code | Status / notes |
|---|---|---|
| Hardware byte strings vs. symbolic terms | `HwBytes` vs. `DY.Bytes` ([`Concrete/MachineEvents.lean`](../Symbolic/Specifications/Concrete/MachineEvents.lean)) | trusted |
| Hardware trace events `CliEvent` (`.run` `RunEvent` \| `.env` `EnvEvent`) | `CliEvent`, `RunEvent`, `EnvEvent` ([`Concrete/MachineEvents.lean`](../Symbolic/Specifications/Concrete/MachineEvents.lean)); `CliCall`, `InputsFor`, `runEventOf` ([`Refinement/Statement.lean`](../Symbolic/Specifications/Refinement/Statement.lean)) | trusted (all 8 event kinds in Table 4, App. B.2) |
| Directory-opaque `keygen` boot, initial empty directories, and session-file clearing | `ProtocolSetup` ([`Refinement/ModelTraces.lean`](../Symbolic/Specifications/Refinement/ModelTraces.lean)); `emptyDirs`, `DirectorySnapshot` ([`Refinement/CliAddresses.lean`](../Symbolic/Specifications/Refinement/CliAddresses.lean)); `KeygenBoot`, `CliTracesKeygen.clear` ([`Refinement/Statement.lean`](../Symbolic/Specifications/Refinement/Statement.lean)) | trusted |
| Secrets revealed by `leak` and guarded hardware traces $\mathrm{Traces}_{\mathcal{I},W}(r)$ | `RecordRec`, `KeyInRecord` ([`Concrete/SessionRecord.lean`](../Symbolic/Specifications/Concrete/SessionRecord.lean)); `KeyInDirKeygen`, `LeaksFromKeygen`, `CliTracesKeygen`, `ValidCallKeygen`, `InvertsGuardedKeygen`, `CoinsFreshKeygen` ([`Refinement/Statement.lean`](../Symbolic/Specifications/Refinement/Statement.lean)) | trusted |

#### §5.1.4 Refinement & §5.1.5 Main Theorem (**Theorem 1**)

| Paper | Lean theorem / declaration | Statement (trusted) | Proof | Status |
|---|---|---|---|---|
| Concretization $\gamma_{\mathcal{I},S,g}$, extern contracts $\mathcal{I}$, opaque $S$, ghost $g$, explanations $\mathrm{Expl}(\tau)$, and collision excuse $\mathrm{Collision}(\tau)$ | `gamma`, `OpaqueSymbolSemantics`, `Ghost` ([`Refinement/Concretization.lean`](../Symbolic/Specifications/Refinement/Concretization.lean)); `ExternInterpretation`, `ExternCryptoLawsHold` ([`Concrete/ExternInterpretation.lean`](../Symbolic/Specifications/Concrete/ExternInterpretation.lean)); `HooksMatchInterpretationKg`, `realCliHooksKg`, `RealPrimsMatchKg`, `realOpaqueSem`, `elfRel` ([`Refinement/ElfBinding.lean`](../Symbolic/Specifications/Refinement/ElfBinding.lean)); `MatchesEventsKeygen`, `ExplainsKeygen`, `CollisionAfterExplainedPrefixKeygen`, `NextEventCollidesKeygen` ([`Refinement/Statement.lean`](../Symbolic/Specifications/Refinement/Statement.lean)) | — | — | trusted |
| **$\mathit{Asm} \sqsubseteq \mathit{Model}$** (binary trace refinement & progress up to collisions) | `Proven.Refinement.comp_refines_cli` and admissibility `Proven.Refinement.real_prims_admissible` ([`Symbolic/Theorems/Refinement.lean`](../Symbolic/Theorems/Refinement.lean), `CliElfLib`) | `CompRefinesCliBinaryReadable cliElfBytes` ([`Security/Readable.lean`](../Symbolic/Specifications/Security/Readable.lean), equivalent to `CompRefinesCliBinary cliElfBytes` in [`ElfBinding.lean`](../Symbolic/Specifications/Refinement/ElfBinding.lean)) | [`TopLevelHelpers/Composed/Cli/RefinementElf.lean`](../Symbolic/Proofs/TopLevelHelpers/Composed/Cli/RefinementElf.lean), [`RealPrims.lean`](../Symbolic/Proofs/TopLevelHelpers/Composed/Cli/RealPrims.lean) | proved (`SymRefines`, `CliElfLib`) |
| **Refinement preservation** ($\mathrm{Sec}(\mathit{Model}) \wedge \mathit{Asm} \sqsubseteq \mathit{Model} \Rightarrow \mathrm{Sec}(\mathit{Asm})$) | `Proven.RefinementPreservation.comp_refinement_preservation_cli` ([`Symbolic/Theorems/RefinementPreservation.lean`](../Symbolic/Theorems/RefinementPreservation.lean)) | `AllModelSecurityQueriesHold → CompRefinesCliFor R → SignalSessionSecureFor R` ([`RefinementPreservation.lean`](../Symbolic/Specifications/Refinement/RefinementPreservation.lean)) | [`Keygen/Preservation.lean`](../Symbolic/Proofs/Keygen/Preservation.lean) | proved |
| **Theorem 1 (*Binary symbolic security*)** ($\mathrm{Sec}(\mathit{Asm})$) | `Proven.Security.signal_session_secure` ([`Symbolic/Theorems/Security.lean`](../Symbolic/Theorems/Security.lean), `CliElfLib`) | `SignalSessionSecureReadable cliElfBytes` ([`Security/Readable.lean`](../Symbolic/Specifications/Security/Readable.lean), equivalent to `SignalSessionSecure cliElfBytes` in [`Security/Binary.lean`](../Symbolic/Specifications/Security/Binary.lean)) | [`TopLevelHelpers/Composed/Cli/RealPrims.lean`](../Symbolic/Proofs/TopLevelHelpers/Composed/Cli/RealPrims.lean) | proved (`SymSecure`, `CliElfLib`) |

#### §5.1.6 Limitations

| Paper | Code |
|---|---|
| Cryptographic byte collisions excused symbolically rather than bounded probabilistically | `CollisionAfterExplainedPrefixKeygen` ([`Symbolic/Specifications/Refinement/Statement.lean`](../Symbolic/Specifications/Refinement/Statement.lean)) |
| Closed primitive specifications and algebraic extern laws trusted (`0` external hooks on `cliElfBytes`) | `HooksMatchInterpretationKg`, `RealPrimsMatchKg` ([`ElfBinding.lean`](../Symbolic/Specifications/Refinement/ElfBinding.lean)), `ExternContractsHoldCli` ([`Statement.lean`](../Symbolic/Specifications/Refinement/Statement.lean)) |
| XEdDSA and SPQR opaque in $\gamma$; authentic prekey bundles and honest SPQR headers | `OpaqueSymbolSemantics` ([`Concretization.lean`](../Symbolic/Specifications/Refinement/Concretization.lean)), `realOpaqueSem` ([`ElfBinding.lean`](../Symbolic/Specifications/Refinement/ElfBinding.lean)), `bundleFromPublic`, `PqFromHonestKeygen` ([`Statement.lean`](../Symbolic/Specifications/Refinement/Statement.lean)) |
| Two honest parties (`alice ≠ bob`) bootstrapped via `keygen` from `emptyDirs`, fixed roles, one active session per file; aborted runs stop the trace | `emptyDirs` ([`CliAddresses.lean`](../Symbolic/Specifications/Refinement/CliAddresses.lean)), `KeygenBoot`, `ValidCallKeygen`, `CliTracesKeygen.stop` ([`Statement.lean`](../Symbolic/Specifications/Refinement/Statement.lean)) |
| Detailed comparison with Cheval et al. (2026), Bhargavan et al. (2024), and Kobeissi et al. (~35 catalogued differences) | [`docs/Symbolic/PAPER_DIFFERENCES.md`](Symbolic/PAPER_DIFFERENCES.md) |

---

### §5.2 Computational Proofs

**Fig. 7** shows the four-lemma computational architecture: Lemma 1 (PQXDH) and Lemma 2 (single
Triple Ratchet session) combine into Lemma 3 (multi-session composed model $G(\Sigma_{\mathrm{model}})$),
which combines with Lemma 4 (binary refinement $\Sigma_{\mathrm{bin}} \equiv \Sigma_{\mathrm{model}}$)
and unconditional `.OutOfMemory` freedom to yield **Theorem 2** on $G(\Sigma_{\mathrm{bin}})$.

#### §5.2.1 The Security Game

| Paper | Code | Status / notes |
|---|---|---|
| Generic multi-session game $G(\Sigma)$ | `composedExp` over `ComposedIface`, `ComposedAdvantage` ([`GenericGame.lean`](../Computational/Specifications/Game/GenericGame.lean)); driver `bhDrvKeyInd`, `bhDrvGuard`, `bhInjOK`, `allTestedSessionsFresh`, `driverSomeInstanceWon` ([`StatementBinaryHarnessCore.lean`](../Computational/Proofs/LegacySpec/Game/StatementBinaryHarnessCore.lean)) | trusted |
| Binary game $G(\Sigma_{\mathrm{bin}})$ (every ratchet operation is a `libsignal-cli` ELF run) | `cliPqExp`, `CliPqxdhAdvantage` ([`StatementPq.lean`](../Computational/Specifications/Game/StatementPq.lean)); `CliKemFailProb`, `CliPqxdhFlagProb` ([`StatementPqOomGame.lean`](../Computational/Specifications/Game/StatementPqOomGame.lean)); `rfl` equivalence check in [`Computational/Tests/Guards/GenericGameGuard.lean`](../Computational/Tests/Guards/GenericGameGuard.lean) | trusted |
| Handshake oracles ($H_{\mathrm{lib}}$ standard-model real HKDF vs. $H_{\mathrm{ro}}$ random-oracle HKDF) | `pqxdhKeyIndImpl` ([`Pqxdh/Game.lean`](../Computational/Specifications/Pqxdh/Game.lean)); `pqxdhKeyIndImpl1KeyReal` ([`Assumptions/KeyInd1KeyReal.lean`](../Computational/Specifications/Assumptions/KeyInd1KeyReal.lean)); `pqxdhKeyIndImpl1KeyRo` ([`Assumptions/KeyInd1KeyRo.lean`](../Computational/Specifications/Assumptions/KeyInd1KeyRo.lean)) | trusted (DEV-CLI16) |
| Budgets ($N_{\mathrm{id}}, N_{\mathrm{spk}}, N_{\mathrm{opk}}, N_{\mathrm{send}}, q_{\mathrm{start}}, q_k, q_{\mathrm{ep}}$; online vs. offline RO queries) | `SignalPqxdh.Setup`, `QueryBudget`, `CliGameAdversaryPerInstanceBounded` ([`StatementBinaryHarnessCore.lean`](../Computational/Proofs/LegacySpec/Game/StatementBinaryHarnessCore.lean)) | trusted (DEV-C13) |

#### §5.2.2 Word-RAM Adversaries & Security Bounds (and proof-side `ReductionDsl`)

| Paper | Code | Notes |
|---|---|---|
| Trusted `OracleWordRAM` machine & reduction-free adversary classes (`GameAdvRAMWithinAt`, `TargetRAMWithin(2)`) | [`Computational/Specifications/MainSecurity/OracleWordRAM.lean`](../Computational/Specifications/MainSecurity/OracleWordRAM.lean), [`RAMAdversaryNative.lean`](../Computational/Specifications/MainSecurity/RAMAdversaryNative.lean), [`Complexity/README.md`](../Computational/Specifications/Complexity/README.md) | Trusted definitions (no `ReductionDsl` symbols in headline closures) |
| Proof-side deeply embedded `ReductionDsl` (`CostedReduction`, `TwoStageCostedReduction`, compiled to native word-RAM in untrusted proofs) | [`Computational/Proofs/IntermediateSpecs/ReductionDsl/Core.lean`](../Computational/Proofs/IntermediateSpecs/ReductionDsl/Core.lean), [`AtomicOps.lean`](../Computational/Proofs/IntermediateSpecs/ReductionDsl/AtomicOps.lean), [`Samplers.lean`](../Computational/Proofs/IntermediateSpecs/ReductionDsl/Samplers.lean), [`TargetCodecs.lean`](../Computational/Proofs/IntermediateSpecs/ReductionDsl/TargetCodecs.lean), [`StatementPqReds.lean`](../Computational/Proofs/LegacySpec/Reductions/Pqxdh/StatementPqReds.lean) | **Not trusted** (proof-side IR); tutorial in [`Computational/docs/REDUCTION_DSL_TUTORIAL.md`](../Computational/docs/REDUCTION_DSL_TUTORIAL.md) |

#### §5.2.3 Main Theorem (**Theorem 2**)

| Paper | Lean theorem | Statement (trusted) | Proof | Status |
|---|---|---|---|---|
| **Theorem 2 (*Binary security*)** — Clause 1 ($H_{\mathrm{lib}}$, standard model) and Clause 2 ($H_{\mathrm{ro}}$, under shared-RO `HkdfSharedRoSoundness_MPrim`) | `CryptoVerification.LibsignalCli.libsignal_cli_pq_secure_standard_model` and `libsignal_cli_pq_secure_random_oracle_hkdf` ([`Computational/Theorems/Main.lean`](../Computational/Theorems/Main.lean), `CliElfLib`), with 2 concrete $T_A = 2^{64}$ benchmark corollaries (`libsignal_cli_pq_benchmark_clause{1,2}`) | `CliSecureStandardModel cliElfBytes` and `CliSecureRandomOracleHkdf cliElfBytes` ([`Computational/Specifications/LibsignalCli/ReadableHeadlines.lean`](../Computational/Specifications/LibsignalCli/ReadableHeadlines.lean)); benchmarks in [`ConcreteBenchmark.lean`](../Computational/Specifications/LibsignalCli/ConcreteBenchmark.lean) | [`ElfHeadlinePq.lean`](../Computational/Proofs/LibsignalCli/ElfHeadlinePq.lean), [`ReadableHeadlineProofs.lean`](../Computational/Proofs/WordRAM/Abstract/ReadableHeadlineProofs.lean), [`ConcreteBenchmarkProofs.lean`](../Computational/Proofs/WordRAM/Abstract/ConcreteBenchmarkProofs.lean), [`Hop1FlatBound.lean`](../Computational/Proofs/LibsignalCli/Keygen/Hop1FlatBound.lean) | proved (`CliElfLib`; Clause 2 conditional on `HkdfSharedRoSoundness_MPrim`, DEV-CLI16; `SampleNTT` divergence term not bounded in Lean, DEV-CLI22; no `.OutOfMemory` premise) |
| Assembly from Lemmas 1–4 (`main_of_lemmas`) | `main_of_lemmas` ([`MainOfLemmas.lean`](../Computational/Proofs/LibsignalCli/MainOfLemmas.lean)) | Combines Lemmas 1–4 into the binary security theorem | [`MainOfLemmas.lean`](../Computational/Proofs/LibsignalCli/MainOfLemmas.lean) | proved (proof-side) |
| Generic CLI runner specialization | `libsignalCliPqSecure_holds` ([`HeadlinePqCliClosed.lean`](../Computational/Proofs/LibsignalCli/HeadlinePqCliClosed.lean)) | `LibsignalCliPqSecure` ([`StatementPqSecure.lean`](../Computational/Proofs/LibsignalCli/StatementPqSecure.lean)) | [`HeadlinePqCliClosed.lean`](../Computational/Proofs/LibsignalCli/HeadlinePqCliClosed.lean) | proved (proof-side) |
| Lemmas 1–4 & Kyber-1024 $\delta_{\mathrm{kem}}$ (**Fig. 7** proof sketch) | `headlineδ`, `session_secure`, `model_secure_abstract`, `kyber1024_kem_delta_correct` ([`Computational/Theorems/Lemmas.lean`](../Computational/Theorems/Lemmas.lean)); `libsignal_cli_pq_binary_correct` ([`Computational/Theorems/Main.lean`](../Computational/Theorems/Main.lean)) | Detailed in Appendix C.3 below; walkthroughs in [`Computational/docs/READING_THE_THEOREMS.md`](../Computational/docs/READING_THE_THEOREMS.md), [`GLOSSARY.md`](../Computational/docs/GLOSSARY.md), and [`PQXDH.md`](../Computational/docs/PQXDH.md) | | proved |

#### §5.2.4 Assumptions and Idealizations & §5.2.5 Limitations

| Paper | Code | Notes |
|---|---|---|
| Cryptographic assumptions (`GapDhWithSign`, `GapSigEufCma`, `GapDH`, `KemShCr`, ML-KEM-768 IND-CCA, HMAC-SHA256 PRF/PRG, AES-256-CBC IND-CPA) | [`Computational/Specifications/Assumptions/Assumptions.lean`](../Computational/Specifications/Assumptions/Assumptions.lean), [`LibsignalSpqrV1/MlKem.lean`](../LibsignalBinary/Specifications/LibsignalSpqrV1/MlKem.lean), [`CryptoGames/Primitives.lean`](../LibsignalBinary/Specifications/CryptoGames/Primitives.lean), [`AEAD/HMACDefs.lean`](../LibsignalBinary/Specifications/CryptoGames/AEAD/HMACDefs.lean), [`AEAD/HKDFDefs.lean`](../LibsignalBinary/Specifications/CryptoGames/AEAD/HKDFDefs.lean), [`AEAD/CBCDefs.lean`](../LibsignalBinary/Specifications/CryptoGames/AEAD/CBCDefs.lean) | Trusted game definitions |
| SHA-512 random-oracle reductions from `GapDhWithSignRo` and `GapSigEufCmaRo` to plain `GapDH` | [`Computational/Proofs/SignalPqxdh/XeddsaRom/Statements.lean`](../Computational/Proofs/SignalPqxdh/XeddsaRom/Statements.lean) | Proved standalone (outside headline TCB; Appendix C.10) |
| HKDF random-oracle idealization (`KeyIndRoGap`, **G1**) | `KeyIndRoGap` in [`Computational/Specifications/Assumptions/KeyInd1KeyRo.lean`](../Computational/Specifications/Assumptions/KeyInd1KeyRo.lean) | Premise of Theorem 2 Clause 2 ($\varepsilon_{\mathrm{ro}} = 0$ in the ROM, DEV-CLI16) |
| Computational limitations and specification deviations | [`Computational/docs/DEVIATIONS.md`](../Computational/docs/DEVIATIONS.md), [`Computational/docs/TRUSTED_BASE.md`](../Computational/docs/TRUSTED_BASE.md) | Detailed in Appendix C.6 |

---

### §5.3 Trusted Computing Base

| Paper | Code |
|---|---|
| Tiered TCB inventory, file/line counts, external hook breakdown, and reproduction commands | [`Computational/docs/TRUSTED_BASE.md`](../Computational/docs/TRUSTED_BASE.md) |
| Transitive declaration-closure tool & headline list | [`scripts/TrustedClosure.lean`](../scripts/TrustedClosure.lean), [`scripts/trusted-closure.sh`](../scripts/trusted-closure.sh), [`scripts/trust_banner_headlines.txt`](../scripts/trust_banner_headlines.txt) |
| Symbolic TCB, Computational TCB, and Shared binary TCB | [`Symbolic/Specifications/`](../Symbolic/Specifications/), [`Computational/Specifications/`](../Computational/Specifications/), [`LibsignalBinary/Specifications/`](../LibsignalBinary/Specifications/) |
| AArch64 ISA, loader, and Linux syscall TCB | [`arm64-semantics/Arm64/Trusted/`](../arm64-semantics/Arm64/Trusted/), [`arm64-semantics/scripts/tcb-map`](../arm64-semantics/scripts/tcb-map), [`arm64-semantics/scripts/trusted-closure`](../arm64-semantics/scripts/trusted-closure) |
| Reproducible stock `rust-lld` ELF build & pre-link `.o` symbol verification (`A-LINK`) | [`scripts/cli-elf-stock`](../scripts/cli-elf-stock), [`scripts/stock-pin/alink_check.py`](../scripts/stock-pin/alink_check.py), [`arm64-semantics/tools/elf2lean/`](../arm64-semantics/tools/elf2lean/) |
| Independent kernel replay & axiom gatekeeper | [`comparator/README.md`](../comparator/README.md), [`comparator/run.sh`](../comparator/run.sh), [`arm64-semantics/scripts/axiom-audit`](../arm64-semantics/scripts/axiom-audit) |

---

## §6 Finding Historical Bugs

Four historical vulnerabilities—two reported by Cheval et al. (2026) and two Unknown Key-Share
(UKS) bugs reported in *CV2F★* (Blanchet et al., ACM CCS '26)—are reintroduced by reverse-applying
their upstream fix commits onto `libsignal` v0.105.4 and compiling static AArch64 ELF binaries
$\mathit{Asm}_{\mathrm{bug}}$ (`mutantCliElfBytes`). Across **67 registered bugs** (4 historical,
17 synthetic specification-audit probes, and 46 spec-blind natural mutants), **33 symbolic
disproofs** (4 historical + 17 synthetic + 12 in-scope natural) prove
`¬ DY.Libsignal.Composed.Security.SignalSessionSecure mutantCliElfBytes` (`0` `sorry`), the
negation of Theorem 1's `SignalSessionSecure` statement
([`Security/Binary.lean`](../Symbolic/Specifications/Security/Binary.lean)), and **42 computational
disproofs** (`DisproofComputational.lean`: 4 historical + 17 synthetic + 21 natural, including
`Bug05` and `Bug08` under tightened `DEV-CLI3` Clause 6 `PksmRejectedAt` plus 9 Computational-only
natural mutants) refute the computational specifications on compiled mutant ELFs—41/42 proving
Tier 1a `BinaryRefinementRefuted` (`¬ CliPqxdhBinaryCorrect mutantCliElfBytes`), 1/42
(`Mutants/Synthetic/Bug05`) proving Tier 2 `GameAdvantageRefuted` / `BenchmarkGuaranteeRefuted`
under `BenchmarkSampleNttRare` alongside unconditional Tier 1a, and 0/42 currently instantiating
Tier 1b `ProcessWellBehavedRefuted` on a compiled ELF. The remaining 25 non-caught natural mutants
carry explicit triage justifications (including 1 spec-revision gap on `#26`) in
[`BugInjection/Mutants/Natural/TRIAGE.md`](../BugInjection/Mutants/Natural/TRIAGE.md).

The default `BugInjection` target builds the witnesses' machine-free `(S)` spec halves and
non-vacuity checks, whereas the per-mutant disproof modules and binary/computational proofs live in
the non-default Lake library `BugInjectionDisproofs` ([`lakefile.lean`](../lakefile.lean)),
elaborated per mutant via `CV_BUG_INJECTION=<bug>` (see [`BugInjection/PIPELINE.md`](../BugInjection/PIPELINE.md)).
See [`BugInjection/README.md`](../BugInjection/README.md),
[`BugInjection/`](../BugInjection/)
([`Framework/`](../BugInjection/Framework/), [`Historical/`](../BugInjection/Historical/),
[`Mutants/Synthetic/`](../BugInjection/Mutants/Synthetic/),
[`Mutants/Natural/`](../BugInjection/Mutants/Natural/),
[`Proofs/Spec/`](../BugInjection/Proofs/Spec/),
[`Proofs/Binary/`](../BugInjection/Proofs/Binary/), and
[`Proofs/Computational/`](../BugInjection/Proofs/Computational/)),
and [`third_party/libsignal/bug-injection/README.md`](../third_party/libsignal/bug-injection/README.md)
(AGPL-3.0-only diffs under [`patches/`](../third_party/libsignal/bug-injection/patches/) and the
replayer crate [`harness/`](../third_party/libsignal/bug-injection/harness/)).

| Paper bug & upstream fix | Patch & witness JSON | Statement (`¬ SignalSessionSecure mutantCliElfBytes`) | Status & proof structure |
|---|---|---|---|
| **Weak state** (Cheval et al. §3.2.1, fix `cd36118`: failed prekey trial-decryption on older session stores unconfirmed state) | [`patches/historical/cheval26-weak-state/v0.105.4.diff`](../third_party/libsignal/bug-injection/patches/historical/cheval26-weak-state/v0.105.4.diff), [`WeakState/witness.json`](../BugInjection/Historical/WeakState/witness.json) | `BugInjection.Historical.WeakState.DisproofSymbolic.disproof` ([`WeakState/DisproofSymbolic.lean`](../BugInjection/Historical/WeakState/DisproofSymbolic.lean)); carrier [`Binary/Cheval26WeakStateIdx1Cli.lean`](../BugInjection/Proofs/Binary/Cheval26WeakStateIdx1Cli.lean) | proved (`0` `sorry`): `(S)` in [`Spec/Cheval26WeakStateIdx1/RealBsc.lean`](../BugInjection/Proofs/Spec/Cheval26WeakStateIdx1/RealBsc.lean) and `(I)` across 7 CLI runs via [`Framework/CliShapePlaced.lean`](../BugInjection/Framework/CliShapePlaced.lean) + [`Framework/Split.lean`](../BugInjection/Framework/Split.lean) where $\mathit{Asm}_{\mathrm{bug}}$ accepts a spliced prekey message with no model explanation or collision excuse |
| **Small subgroup** (Cheval et al. §3.2.2, fix `5293caa`: responder omits canonical/torsion-free check on initiator X25519 base key) | [`patches/historical/cheval26-small-subgroup/v0.105.4.diff`](../third_party/libsignal/bug-injection/patches/historical/cheval26-small-subgroup/v0.105.4.diff), [`SmallSubgroup/witness.json`](../BugInjection/Historical/SmallSubgroup/witness.json) | `BugInjection.Historical.SmallSubgroup.DisproofSymbolic.disproof` ([`SmallSubgroup/DisproofSymbolic.lean`](../BugInjection/Historical/SmallSubgroup/DisproofSymbolic.lean)); carrier [`Binary/Cheval26SmallSubgroupHighBitCli.lean`](../BugInjection/Proofs/Binary/Cheval26SmallSubgroupHighBitCli.lean) | proved (`0` `sorry`): `(S)` in [`Spec/Cheval26SmallSubgroupHighBitComp443/RealDisproof.lean`](../BugInjection/Proofs/Spec/Cheval26SmallSubgroupHighBitComp443/RealDisproof.lean) and `(I)` across 3 CLI runs where $\mathit{Asm}_{\mathrm{bug}}$ accepts a bit-255-modified base key rejected by the model's `isCanonicalKey` check |

---

## §7 AlphaProof Code in Practice, §8 Related Work & §9 Discussion

| Paper | Code | Status / notes |
|---|---|---|
| §7: Computational specification deviations (`>200` catalogued items, including 15 ACD19 fixes) | [`Computational/docs/DEVIATIONS.md`](../Computational/docs/DEVIATIONS.md) | Documentation |
| §7: Proved reductions from original ACD19 paper rules (`DEV-SM6` corruption rule, `DEV-CKA3` plain-send in $t^*$) | [`Computational/Tests/Deviations/PaperCorrRuleProof.lean`](../Computational/Tests/Deviations/PaperCorrRuleProof.lean), [`PaperFaithfulSendProof.lean`](../Computational/Tests/Deviations/PaperFaithfulSendProof.lean) | proved |
| §7: Symbolic literature differences (~35 items across Cheval et al., Bhargavan et al., Kobeissi et al.) | [`docs/Symbolic/PAPER_DIFFERENCES.md`](Symbolic/PAPER_DIFFERENCES.md) | Documentation |
| §8: Standalone two-key PQXDH `KeyInd` and first-message `Auth` reductions matching Fiedler–Günther / BJKS24 | `Pqxdh2KeyKeyIndSecureδ`, `PqxdhAuthSecureδ`, `Pqxdh2KeyCorrectAndSecureδ` in [`Computational/Proofs/SignalPqxdh/TwoKeyAndAuthStatements.lean`](../Computational/Proofs/SignalPqxdh/TwoKeyAndAuthStatements.lean) and [`Computational/Proofs/SpecLemmas/Pqxdh/Security/HeadlineDelta.lean`](../Computational/Proofs/SpecLemmas/Pqxdh/Security/HeadlineDelta.lean); guide [`Computational/docs/PQXDH.md`](../Computational/docs/PQXDH.md) | proved (standalone, outside headline TCB; DEV-PQ13) |

---

## Appendix A: The Signal Protocol in Detail

| Paper | Code |
|---|---|
| **Fig. 8**: PQXDH (`DH1`–`DH4`, Kyber-1024 KEM, HKDF `"WhisperText…"` key derivation, SPQR initial handshake) | [`LibsignalBinary/Specifications/SignalPqxdh/Model.lean`](../LibsignalBinary/Specifications/SignalPqxdh/Model.lean), [`Symbolic/Specifications/Model/PQXDH.lean`](../Symbolic/Specifications/Model/PQXDH.lean) |
| **Fig. 8**: Triple Ratchet (Double Ratchet root/sending/receiving chains + SPQR ML-KEM-768 epochs + AES-256-CBC / HMAC-SHA256-64 Encrypt-then-MAC) | [`LibsignalBinary/Specifications/LibsignalTripleRatchet.lean`](../LibsignalBinary/Specifications/LibsignalTripleRatchet.lean), [`LibsignalSpqrV1/Model.lean`](../LibsignalBinary/Specifications/LibsignalSpqrV1/Model.lean), [`CryptoGames/AEAD/LibsignalAead.lean`](../LibsignalBinary/Specifications/CryptoGames/AEAD/LibsignalAead.lean), [`Symbolic/Specifications/Model/TripleRatchet.lean`](../Symbolic/Specifications/Model/TripleRatchet.lean); KAT checks in [`Computational/Tests/Binary/Kat.lean`](../Computational/Tests/Binary/Kat.lean), [`ProtoCodecKatTest.lean`](../Computational/Tests/Binary/ProtoCodecKatTest.lean), [`third_party/libsignal/test-vectors/`](../third_party/libsignal/test-vectors/) |

---

## Appendix B: Symbolic Proofs

| Subsection | Paper | Code |
|---|---|---|
| **B.1 The Composed Model** | **Table 3**: all 23 transitions of `ReachabilityConfig` (4 registration, 2 handshake/promotion `aliceStart`/`bobStart`, 4 messaging, 7 corruption, 4 cryptographic break/inversion, 2 DyLean network/derivation) | [`Symbolic/Specifications/Model/Composed.lean`](../Symbolic/Specifications/Model/Composed.lean), [`PQXDH.lean`](../Symbolic/Specifications/Model/PQXDH.lean), [`TripleRatchet.lean`](../Symbolic/Specifications/Model/TripleRatchet.lean) |
| **B.2 Hardware Events** | **Table 4**: all 8 `CliEvent` kinds (`RunEvent` + `EnvEvent`), `CliTracesKeygen`, `InvertsGuardedKeygen`, `CoinsFreshKeygen` | [`Symbolic/Specifications/Concrete/MachineEvents.lean`](../Symbolic/Specifications/Concrete/MachineEvents.lean), [`Symbolic/Specifications/Refinement/Statement.lean`](../Symbolic/Specifications/Refinement/Statement.lean), [`CliAddresses.lean`](../Symbolic/Specifications/Refinement/CliAddresses.lean) |
| **B.3 Concretization** | $\gamma_{\mathcal{I},S,g}$ (`gamma`), `ExternContractsHoldCli`, joint satisfiability witness `comp_externsSatisfiable_cli` | [`Symbolic/Specifications/Refinement/Concretization.lean`](../Symbolic/Specifications/Refinement/Concretization.lean), [`Concrete/ExternInterpretation.lean`](../Symbolic/Specifications/Concrete/ExternInterpretation.lean), [`Concrete/ByteSpecs.lean`](../Symbolic/Specifications/Concrete/ByteSpecs.lean), [`Symbolic/Tests/ExternWitness.lean`](../Symbolic/Tests/ExternWitness.lean) |
| **B.4 Explanations** | `MatchesEventsKeygen`, `ExplainsKeygen`, linear state discipline `StepsStateFaithful` | [`Symbolic/Specifications/Refinement/Statement.lean`](../Symbolic/Specifications/Refinement/Statement.lean), [`ModelTraces.lean`](../Symbolic/Specifications/Refinement/ModelTraces.lean) |
| **B.5 The Collision Clause** | `CollisionAfterExplainedPrefixKeygen`, `NextEventCollidesKeygen` (`assumedInjective`, `MemoCollisionOn`, `MacTagForgeryOrCollision`, `RecvCollisionOn`, Kyber implicit rejection) | [`Symbolic/Specifications/Refinement/Statement.lean`](../Symbolic/Specifications/Refinement/Statement.lean), [`Symbolic/Tests/RejKeyNonDerivability.lean`](../Symbolic/Tests/RejKeyNonDerivability.lean) |
| **B.6 The Security Statement** | **Table 5**: all 10 whole-trace queries in `AllSecurityQueriesHold`, lifted to `AllSecurityQueriesHoldOnHwTrace` (`HwAttackerKnows`) and `SignalSessionSecure` | [`Symbolic/Specifications/Security/Model.lean`](../Symbolic/Specifications/Security/Model.lean), [`AsmSecure.lean`](../Symbolic/Specifications/Security/AsmSecure.lean), [`Binary.lean`](../Symbolic/Specifications/Security/Binary.lean); walkthrough [`Symbolic/Tests/ForwardSecrecyTour.lean`](../Symbolic/Tests/ForwardSecrecyTour.lean) |
| **B.7 Scope of the Binary Theorem** | Per-invocation process isolation, closed-primitive agreement `HooksMatchInterpretationKg` / `RealPrimsMatchKg` / `realOpaqueSem`, directory persistence, session-record decoding | [`Symbolic/Specifications/Refinement/ElfBinding.lean`](../Symbolic/Specifications/Refinement/ElfBinding.lean), [`Concrete/SessionRecord.lean`](../Symbolic/Specifications/Concrete/SessionRecord.lean), [`Concrete/ImageSymbols.lean`](../Symbolic/Specifications/Concrete/ImageSymbols.lean) |
| **B.8 Refinement Preservation** | Proof of `comp_refinement_preservation_cli` (`CompRefinementPreservationCli`) | Statement: [`Symbolic/Specifications/Refinement/RefinementPreservation.lean`](../Symbolic/Specifications/Refinement/RefinementPreservation.lean); theorem: [`Symbolic/Theorems/RefinementPreservation.lean`](../Symbolic/Theorems/RefinementPreservation.lean) |

---

## Appendix C: Computational Proofs

| Subsection | Paper | Code |
|---|---|---|
| **C.1 The Composed Game** | Full definition of $G(\Sigma)$, $G(\Sigma_{\mathrm{model}}^H)$, $G(\Sigma_{\mathrm{bin}})$, handshake/promotion/ratchet oracles, SPQR integration, and query budgets | [`Computational/Specifications/Game/GenericGame.lean`](../Computational/Specifications/Game/GenericGame.lean), [`ModelIface.lean`](../Computational/Specifications/Game/ModelIface.lean), [`StatementPq.lean`](../Computational/Specifications/Game/StatementPq.lean), [`StatementPqOomGame.lean`](../Computational/Specifications/Game/StatementPqOomGame.lean), [`StatementBinaryHarnessCore.lean`](../Computational/Proofs/LegacySpec/Game/StatementBinaryHarnessCore.lean), [`Pqxdh/Game.lean`](../Computational/Specifications/Pqxdh/Game.lean), [`CryptoGames/SM/Game.lean`](../LibsignalBinary/Specifications/CryptoGames/SM/Game.lean) |
| **C.2 Word-RAM Adversaries & Resource Budgets** | Trusted `OracleWordRAM` machine, step-inductive halting, canonical game queries, flat multi-bank linking (`ramLinkFactor = 2^10`, advice constants `2^27`–`2^33`), and proof-side `ReductionDsl` IR | Trusted: [`Computational/Specifications/MainSecurity/OracleWordRAM.lean`](../Computational/Specifications/MainSecurity/OracleWordRAM.lean), [`RAMAdversaryNative.lean`](../Computational/Specifications/MainSecurity/RAMAdversaryNative.lean); proof-side IR: [`Computational/Proofs/IntermediateSpecs/ReductionDsl/Core.lean`](../Computational/Proofs/IntermediateSpecs/ReductionDsl/Core.lean), [`Pqxdh/Security/CostedBudgets.lean`](../Computational/Proofs/LegacySpec/Pqxdh/Security/CostedBudgets.lean), [`Reductions/Pqxdh/StatementPqReds.lean`](../Computational/Proofs/LegacySpec/Reductions/Pqxdh/StatementPqReds.lean) |
| **C.3 Lemmas** | **Lemma 1** (*PQXDH*, `headlineδ`), **Lemma 2** (*Single session*, `session_secure`), **Lemma 3** (*Composition*, `model_secure_abstract`), **Kyber-1024 $\delta_{\mathrm{kem}}$** (`kyber1024_kem_delta_correct`), **Lemma 4** (*Machine code refines the model*, `libsignal_cli_pq_binary_correct`) | Lemmas 1–3 & Kyber-1024 $\delta_{\mathrm{kem}}$: [`Computational/Theorems/Lemmas.lean`](../Computational/Theorems/Lemmas.lean) (statements: [`Pqxdh/Security/ReadableHeadline.lean`](../Computational/Specifications/Pqxdh/Security/ReadableHeadline.lean), [`Session/ReadableHeadline.lean`](../Computational/Specifications/Session/ReadableHeadline.lean), [`Composition/ReadableHeadline.lean`](../Computational/Specifications/Composition/ReadableHeadline.lean), [`LibsignalCli/Kyber1024Delta.lean`](../Computational/Specifications/LibsignalCli/Kyber1024Delta.lean); proofs: [`CleanHeadlineProofs.lean`](../Computational/Proofs/WordRAM/Abstract/CleanHeadlineProofs.lean), [`HeadlineProof.lean`](../Computational/Proofs/Kyber1024Delta/HeadlineProof.lean)); Lemma 4: [`Computational/Theorems/Main.lean`](../Computational/Theorems/Main.lean) (statement [`CliBinaryPq.lean`](../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean), [`PqDir.lean`](../LibsignalBinary/Specifications/SignalSession/PqDir.lean), [`PqDirNoMatch.lean`](../LibsignalBinary/Specifications/SignalSession/PqDirNoMatch.lean); proof [`ElfHeadlinePq.lean`](../Computational/Proofs/LibsignalCli/ElfHeadlinePq.lean)) |
| **C.4 The Main Theorem in Full** | **Theorem 2** (`libsignal_cli_pq_secure_standard_model` and `libsignal_cli_pq_secure_random_oracle_hkdf`) and the two concrete $T_A = 2^{64}$ benchmark corollaries (`libsignal_cli_pq_benchmark_clause{1,2}`), instantiated at concrete Round-3 Kyber-1024 ($\delta_{\mathrm{kem}} = \varepsilon + 2^{-112}$ under `KyberNoiseGap ε`), with the Kyber-1024 public-key collision premise, 6-target `SampleNTT` seed-divergence term (DEV-CLI22), and SPQR ML-KEM-768 decapsulation-failure term | Statements: [`ReadableHeadlines.lean`](../Computational/Specifications/LibsignalCli/ReadableHeadlines.lean), [`ReadableCommon.lean`](../Computational/Specifications/LibsignalCli/ReadableCommon.lean), [`ConcreteBenchmark.lean`](../Computational/Specifications/LibsignalCli/ConcreteBenchmark.lean); proofs: [`ReadableHeadlineProofs.lean`](../Computational/Proofs/WordRAM/Abstract/ReadableHeadlineProofs.lean), [`ConcreteBenchmarkProofs.lean`](../Computational/Proofs/WordRAM/Abstract/ConcreteBenchmarkProofs.lean), [`Hop1FlatBound.lean`](../Computational/Proofs/LibsignalCli/Keygen/Hop1FlatBound.lean), [`ElfHeadlinePq.lean`](../Computational/Proofs/LibsignalCli/ElfHeadlinePq.lean), [`HeadlineProof.lean`](../Computational/Proofs/Kyber1024Delta/HeadlineProof.lean), [`CliKemFailCoupling.lean`](../Computational/Proofs/LibsignalCli/CliKemFailCoupling.lean) |
| **C.5 Assumptions in Detail** | Joint X25519/XEdDSA security (`GapDhWithSign`, `GapSigEufCma`, domain separation via `0xFF^32` prefix) and execution environment | [`Computational/Specifications/Assumptions/Assumptions.lean`](../Computational/Specifications/Assumptions/Assumptions.lean), [`KeyInd1KeyReal.lean`](../Computational/Specifications/Assumptions/KeyInd1KeyReal.lean), [`KeyInd1KeyRo.lean`](../Computational/Specifications/Assumptions/KeyInd1KeyRo.lean), [`Kyber1024Correct.lean`](../Computational/Specifications/Assumptions/Kyber1024Correct.lean) |
| **C.6 Restrictions in Detail** | Adversary/game restrictions ($2(q_k + 1) + 25002 < 2^{32}$, $\ell < 10^6$, $2^{20}$ B stdin cap), bucket-partitioned bilinear MAC bound (`DEV-C14`), binary build checks (`cli-elf-stock --verify`, plain `ElfImage.loadState`, pinned `AT_HWCAP = 0x2319fb`, `AT_HWCAP2 = 0`), and word-RAM cost model | [`scripts/cli-elf-stock`](../scripts/cli-elf-stock), [`CliBinaryPq.lean`](../LibsignalBinary/Specifications/SignalSession/CliBinaryPq.lean), [`CliElf.lean`](../LibsignalBinary/Specifications/SignalSession/CliElf.lean), [`Computational/docs/DEVIATIONS.md`](../Computational/docs/DEVIATIONS.md) |
| **C.7 Well-Formedness of the Handshake Primitives** | Conditions **W1–W6** (`WellFormedPrimitivesδ`, `CryptoWellFormedDh`, `CryptoWellFormedKemδ`, `CryptoWellFormedPrimitivesδ`) and $\delta_{\mathrm{kem}}$-correctness (`KemDeltaCorrect`) | [`LibsignalBinary/Specifications/SignalPqxdh/Model.lean`](../LibsignalBinary/Specifications/SignalPqxdh/Model.lean), [`Computational/Specifications/Assumptions/KemCorrect.lean`](../Computational/Specifications/Assumptions/KemCorrect.lean) |
| **C.8 Primitive and X25519 Premises** | Lemma 2 premises **P1–P10** (`SessionGroupAndKemOK`) on the abstract DH group; Theorem 2 discharges **P1, P2, P4–P10**, `KemDeltaCorrect`, and **W1–W5** plus the X25519 half of **W6** at concrete Curve25519/XEdDSA and Round-3 Kyber-1024, retaining **P3** ($\ell < 10^6$), the Kyber-1024 public-key collision bound, `KyberNoiseGap ε`, and Clause 2's **G1** (HKDF random-oracle soundness) | Premises: [`Session/AbstractInSec.lean`](../Computational/Specifications/Session/AbstractInSec.lean), [`LibsignalCli/ReadableHeadlines.lean`](../Computational/Specifications/LibsignalCli/ReadableHeadlines.lean), [`Kyber1024Correct.lean`](../Computational/Specifications/Assumptions/Kyber1024Correct.lean), [`X25519Group.lean`](../LibsignalBinary/Specifications/CryptoGames/DH/X25519Group.lean), [`Encaps1Total.lean`](../LibsignalBinary/Proofs/SpqrV1Sync/SendTotal/Encaps1Total.lean), [`Ratchet/LibsignalSMInstance.lean`](../LibsignalBinary/Specifications/CryptoGames/Ratchet/LibsignalSMInstance.lean); satisfiability: [`PrimeOrderX25519Satisfiable.lean`](../Computational/Tests/NonVacuity/PrimeOrderX25519Satisfiable.lean), [`PqHeadlineSatisfiable.lean`](../Computational/Tests/NonVacuity/PqHeadlineSatisfiable.lean); **G1**: [`Composition/AbstractInSec.lean`](../Computational/Specifications/Composition/AbstractInSec.lean) |
| **C.9 The Terms of $\mathsf{Sess}$** | Exact single-session bound `sessionAbstractBound`, ACD19 Theorems 8 & 12, and statistical collision/forgery terms | [`Session/AbstractInSec.lean`](../Computational/Specifications/Session/AbstractInSec.lean), [`Composition/AbstractInSec.lean`](../Computational/Specifications/Composition/AbstractInSec.lean), [`StatementIdsModel.lean`](../Computational/Specifications/Session/StatementIdsModel.lean), [`SpkHop2Red.lean`](../Computational/Specifications/Session/SpkHop2Red.lean), [`ACD19/SM/Theorem8And12Statements.lean`](../Computational/Specifications/Session/ACD19/SM/Theorem8And12Statements.lean) |
| **C.10 SHA-512 Random-Oracle Reductions for XEdDSA** | Reference signer `xeddsaSignRef`, curve axioms `XeddsaCurveLaws`, roundtrip `XeddsaSignRoundtrip`, HVZK simulator loss `xeddsaSimLoss` & modular bias `xeddsaModLoss`, Gap-DH reductions `GapDhWithSignRoBound1A` / `GapDhWithSignRoBound1B`, Bellare–Neven forking reductions `GapSigEufCmaRoBoundQuad` / `GapSigEufCmaRoBound`, and $\mathbb{Z}/\ell\mathbb{Z}$ joint non-vacuity | Statements: [`Computational/Proofs/SignalPqxdh/XeddsaRom/Statements.lean`](../Computational/Proofs/SignalPqxdh/XeddsaRom/Statements.lean); proofs (`0` `sorry`): [`Roundtrip.lean`](../Computational/Proofs/SignalPqxdh/XeddsaRom/Roundtrip.lean), [`HvzkSim.lean`](../Computational/Proofs/SignalPqxdh/XeddsaRom/HvzkSim.lean), [`GapDhWithSignReduction.lean`](../Computational/Proofs/SignalPqxdh/XeddsaRom/GapDhWithSignReduction.lean), [`ForkingReduction.lean`](../Computational/Proofs/SignalPqxdh/XeddsaRom/ForkingReduction.lean), [`PrimeL25519.lean`](../Computational/Proofs/SignalPqxdh/XeddsaRom/PrimeL25519.lean); $\mathbb{Z}/\ell\mathbb{Z}$ witness (`xeddsaRom_hypotheses_satisfiable`): [`Computational/Tests/XeddsaRomNonVac.lean`](../Computational/Tests/XeddsaRomNonVac.lean) |

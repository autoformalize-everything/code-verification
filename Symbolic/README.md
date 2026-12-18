# Symbolic: DyLean Model, Binary Refinement, and Security of `libsignal-cli`

This folder holds the Dolev–Yao (DyLean) symbolic security development for `libsignal` v0.105.4: the composed protocol model of PQXDH and the Triple Ratchet (Double Ratchet + SPQR V1), ten protocol security properties (secrecy, authentication, forward secrecy, post-compromise security, KCI resistance, session independence, and HNDL resistance), trace refinement from the SHA-256-pinned AArch64 `libsignal-cli` binary (`cliElfBytes`), and security preservation across refinement.

For the full trusted computing base, specification deviations, and literature comparison, see [`Computational/docs/TRUSTED_BASE.md`](../Computational/docs/TRUSTED_BASE.md), [`Computational/docs/DEVIATIONS.md`](../Computational/docs/DEVIATIONS.md), and [`docs/Symbolic/PAPER_DIFFERENCES.md`](../docs/Symbolic/PAPER_DIFFERENCES.md). Shared binary specifications and proofs reused by both the symbolic and computational developments live in [`LibsignalBinary/README.md`](../LibsignalBinary/README.md).

## Directory Map

| Directory | Role |
|---|---|
| [`Specifications/Model/`](Specifications/Model/) | DyLean equational theories (`EquationalTheory/`: X25519 with encoding/torsion variants, KEM, SPQR, symmetric encryption, 8-byte MAC truncation, wire terms) and the symbolic models of PQXDH (`PQXDH.lean`), Triple Ratchet (`TripleRatchet.lean`), hybrid message keys (`MsgKeys.lean`), and their composition (`Composed.lean`, `Instance.lean`). |
| [`Specifications/Concrete/`](Specifications/Concrete/) | Concrete byte-level mirrors (`ByteSpecs.lean`, `MachineEvents.lean`, `SessionRecord.lean`), wire/symbol constants (`ImageSymbols.lean`), and cryptographic extern laws (`ExternInterpretation.lean`). |
| [`Specifications/Refinement/`](Specifications/Refinement/) | Trace refinement linking `libsignal-cli` executions to model traces (`CliAddresses.lean`, `Concretization.lean`, `WireFormat.lean`, `ModelTraces.lean`, `Statement.lean` / `Statement/`, `RefinementPreservation.lean`, `ElfBinding.lean`). |
| [`Specifications/Security/`](Specifications/Security/) | Protocol security queries in the symbolic model (`Model.lean`, `Queries.lean`), hardware-attacker trace security (`AsmSecure.lean`), and top-level binary security statements (`Binary.lean`, `Readable.lean`). |
| [`Theorems/`](Theorems/) | Top-level audited theorem statements (`ModelSecurity.lean`, `RefinementPreservation.lean`, `Refinement.lean`, `Security.lean`). |
| [`Tests/`](Tests/) | Non-vacuity witnesses and specification guards (`ExternWitness.lean`, `ModelNonVacuity.lean`, `CliNonvacuity.lean`, `ForwardSecrecyTour.lean`, etc.). |
| [`Proofs/`](Proofs/) | Untrusted Lean proofs supporting model security, trace refinement, refinement preservation, and ELF binary assembly. |
| [`../DyLeanLemmas/`](../DyLeanLemmas/) | Theorem-only library of lemmas for `DY.*` and `Comparse.*` definitions; isolates `import all` so specifications and proofs use plain `import`. |
| [`../BugInjection/`](../BugInjection/) | Bug-injection suite with 33 proved disproofs across historical upstream bugs, synthetic mutants, and spec-blind natural mutants ([`BugInjection/README.md`](../BugInjection/README.md)). |
| [`scripts/`](scripts/) | Dependency and machine-freeness checks (`check_symbolic_deps.py`, `machine_free_check.py`). |

## Reading Order

1. **Symbolic protocol and model security** (`lake build`, machine-free):
   - [`Specifications/Model/Composed.lean`](Specifications/Model/Composed.lean) (`PQXDH.lean`, `TripleRatchet.lean`)
   - [`Specifications/Security/Model.lean`](Specifications/Security/Model.lean)
   - [`Theorems/ModelSecurity.lean`](Theorems/ModelSecurity.lean) (the 10 protocol security properties)
2. **Trace refinement and hardware-trace security** (`lake build`, machine-free):
   - [`Specifications/Refinement/ModelTraces.lean`](Specifications/Refinement/ModelTraces.lean) and [`Statement.lean`](Specifications/Refinement/Statement.lean)
   - [`Specifications/Security/AsmSecure.lean`](Specifications/Security/AsmSecure.lean)
3. **Binary binding, refinement preservation, and Theorem 1**:
   - [`Specifications/Refinement/ElfBinding.lean`](Specifications/Refinement/ElfBinding.lean), [`Specifications/Security/Binary.lean`](Specifications/Security/Binary.lean), and [`Specifications/Security/Readable.lean`](Specifications/Security/Readable.lean)
   - [`Theorems/RefinementPreservation.lean`](Theorems/RefinementPreservation.lean) (`comp_refinement_preservation_cli`, default `lake build`)
   - [`Theorems/Refinement.lean`](Theorems/Refinement.lean) and [`Theorems/Security.lean`](Theorems/Security.lean) (`lake build CliElfLib`)
   - [`Tests/ExternWitness.lean`](Tests/ExternWitness.lean) (extern-contract satisfiability witnesses)

## Headline Theorems

| Module | Theorems | Target |
|---|---|---|
| [`Theorems/ModelSecurity.lean`](Theorems/ModelSecurity.lean) | `Proven.ForwardSecrecy.forward_secrecy`, `Proven.PostCompromiseSecurity.post_compromise_security`, and 8 `Proven.Handshake.*` properties (`alice_initiator_secrecy`, `bob_responder_secrecy`, `authentication`, `peer_authentication`, `handshake_forward_secrecy`, `kci_resistance`, `session_independence`, `hndl_resistance`) | default `lake build` |
| [`Theorems/RefinementPreservation.lean`](Theorems/RefinementPreservation.lean) | `Proven.RefinementPreservation.comp_refinement_preservation_cli` | default `lake build` |
| [`Theorems/Refinement.lean`](Theorems/Refinement.lean) | `Proven.Refinement.real_prims_admissible`, `Proven.Refinement.comp_refines_cli` | `lake build CliElfLib` |
| [`Theorems/Security.lean`](Theorems/Security.lean) | `Proven.Security.signal_session_secure` | `lake build CliElfLib` |

`RefinementPreservation.lean` is kept in `Specifications/` and `Theorems/` as a standalone reusable result (outside `signal_session_secure`'s statement closure): any CLI implementation whose traces refine the model inherits all ten protocol security properties.

In the binary theorems (`comp_refines_cli` and `signal_session_secure`), two parties bootstrap from empty directories via `libsignal-cli keygen`, pin each other's identity keys out of band, and execute directly from plain loaded ELF memory under a 1 GiB memory budget (zero initial memory patches, zero instruction overrides, pinned `AT_HWCAP = 0x2319fb`; Rust panics run through musl `abort` to `SIGABRT`). All cryptographic primitives are tied to their closed Lean specifications (`realCliHooksKg`, `realOpaqueSem`). Progress excuses `libcrux_ml_kem`'s `SampleNTT` rejection loop on non-terminating SHAKE-128 seeds (DEV-CLI22), and trace explanation excuses concrete cryptographic byte collisions.

## Building and Checking

See [`README.md`](../README.md#prerequisites) for toolchain and `libsignal` `v0.105.4` checkout prerequisites.

```bash
# 1. Build default symbolic model, preservation, tests, and BugInjection spec-half proofs:
lake build

# 2. Build the SHA-256-pinned stock rust-lld CLI ELF and the binary-level headlines:
./scripts/cli-elf-stock --stdbin --build
./scripts/cli-elf-stock --stdbin --verify-pin --lean-mod LibsignalBinary/Specifications/SignalSession/CliElf.lean
lake build CliElfLib

# 3. Audit import isolation, machine-freeness, trusted closures, and comparator replay:
python3 Symbolic/scripts/check_symbolic_deps.py
./scripts/trusted-closure.sh --symbolic --out-dir /tmp/closure-symbolic
./comparator/run.sh symbolic
```

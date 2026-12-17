# `BugInjection/Proofs/` Architecture & Shared Compression Modules

Untrusted (`0` TCB) proofs supporting the 33 symbolic and 42 computational kernel-verified mutant disproofs in [`BugInjection/`](../README.md).

## Directory Layout
- **`Spec/`** (default `BugInjection` Lake library):
  - `CliExec/`: Kernel-verified concrete ARM64 radix-memory VM (`RadixMemVm`, `ElfFullSpecDirect`, `ElfRunDirectSound`) and fast crypto evaluators (`CompHooks0*`).
  - `Common/`: Shared symbolic infrastructure — notably `Common/KeygenSpecBridge/` (directory-opaque `keygen` shift/lift/no-collision bridge) and `Common/PtSymKemShared.lean` (parametric `TSymKem`/`StateSymKem`/`TermSymKemOK` and `prefixTerms_symKemOK` / `not_nextEventCollides_send_real_of`, shared across `SyntheticKeepOpk`, `SyntheticDhRatchetNoSendStep`, `SyntheticRecvChainPrivRetained`, and `SyntheticSignalMsgCanonicalMac`).
  - `RealPrims/`, `Common443/`, `SyntheticRecvCommon/`, `NaturalRealCommon/`: Shared real-primitive evaluation and multi-mutant trace/collision lemmas.
  - Per-mutant `Spec/<Mutant>/` directories: Machine-free symbolic spec-half `(S)` proofs. Each `Top.lean` is kept intact for `scripts/bug_injection.py` discovery.
- **`Binary/`** (`BugInjectionDisproofs` Lake library, per-mutant `CV_BUG_INJECTION=<bug>`):
  - `CkptMacro.lean`: Shared hex/tree elaboration macros (including `scoped elab "fast_hex_chunks"`).
  - `SharedFastBlobs.lean`: Deduplicated witness byte blobs (`sblob0..sblob88`), shared file-list prefixes (`sPfx0..sPfx7`), shared `Files` (`sFiles0..sFiles20`), and shared `Inputs` (`sInp0..sInp21`) imported by all 33 `Binary/<Bug>/FastInputs.lean` modules (preserving every exported `FastInputs` definition verbatim by `rfl` for `scripts/bug_injection_ckpt.py`).
  - `NodesCommon.lean`, `NodesShiftReadyCommon.lean`, `NodesMemoCommon.lean`, `Nodes7003Common.lean`, `NodesClean38Common.lean`: Shared cross-mutant `KeygenSpecBridge` glue imported by mutant-image-free `Binary/<Bug>/Nodes*.lean` files.
  - Per-mutant `Binary/<Bug>/`: `FastInputs.lean`, `Files.lean`, `Nodes*.lean` (`spec_half_keygen`), `NodesPlaced.lean` (`impl_half_elf`), `ImplPlaced.lean`, `Base*.lean`, `bug_config.json`, `calls_spec.json`, and top-level `*Cli.lean` carriers.
- **`Computational/`** (`BugInjectionDisproofs` Lake library, per-mutant `CV_BUG_INJECTION=<bug>`, 272 files):
  - `Tier1a/` (76 files): Shared Tier 1a (`BinaryRefinementRefuted`, `¬ CliPqxdhBinaryCorrect`) ELF carving, placement, and contract adapters supporting the 41 Tier 1a real-ELF computational disproofs.
  - `Tier1b/` (17 files): Tier 1b (`ProcessWellBehavedRefuted`, `¬ CliProcessWellBehaved`) proof infrastructure and harnesses (currently `0 / 42` real-ELF `DisproofComputational.lean` files instantiate Tier 1b; abstract sanity checks live in `Computational/Tests/Sanity/BenchmarkWellBehaved.lean`).
  - `Tier2/` (10 files): Tier 2 (`GameAdvantageRefuted` and `BenchmarkGuaranteeRefuted` under `BenchmarkSampleNttRare`) plus unconditional Tier 1a proofs for `Mutants/Synthetic/Bug05` (`synthetic-verify-mac-skip`).
  - `PrekeyReject/` (19 files): Whole-process Clause 6 (`PksmRejectedAt`, tightened `DEV-CLI3`) refutations catching `Natural/Bug05`, `Natural/Bug08`, and `Synthetic/Bug14`.
  - Suite- and cluster-specific subtrees: `NatTail/` (39 files), `SynOpk/` (22 files), `SynPqxdh/` (31 files), `SynRatchet/` (14 files), `SynSkipKey/` (22 files), and per-mutant synthetic subtrees `Bug01/`, `Bug02/`, `Bug09/`, `Bug13/`, `Bug16/`, `Bug17/` (22 files total).

## Proof & Hygiene Conventions
- Every `.lean` module starts with the Apache 2.0 license header and `module`, uses zero `import all`, zero compiler-trust tactics (`bv_decide`/`native_decide`), and stays under the `16 GiB` per-module RSS budget.
- Compact large concrete byte/DAG/certificate tables with local hex/base64 elaboration macros (see `CkptMacro.lean` and `Spec/SyntheticEvictedChainSkippedKey/{RecvDagMacro,RecvDagCertMacro}.lean`) instead of multi-line `[0x..#8, ...]` lists or duplicated `0xd7` fake-hash trees.
- Keep `Binary/<Bug>/FastInputs.lean` exported names and definitional values (`rfl`) stable so on-demand `scripts/bug_injection.py gen-ckpt` `Call*` checkpoints remain compatible.

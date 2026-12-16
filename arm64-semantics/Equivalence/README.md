# `Equivalence/`: Trusted Behavioral Refinement, Observational Equivalence, & Hybrid Simulation

Standalone Lake package (`Arm64 < ProofLib < Equivalence < CaseStudies/<Campaign>`) providing:
- Whole-binary asymmetric interactive behavioral refinement (`Equivalence.ElfInteractiveRefines`,
  `Equivalence.ElfEnvRefines`, `Equivalence.ElfChunkedRefines`) between two static AArch64 `ET_EXEC`
  ELF64 binaries under `Arm64.Program.linux` (zero hooks, zero separation logic in the
  trusted specification), including byte-granular `stdin`/`stdout`/`stderr` channel observation
  (`ChannelEvent`, `StepObserver.channels`), chunked `stdin` arrival (`loadStateInteractive`,
  `EnvStrategy.ofChunks`), and closed-loop adaptive environment strategies (`EnvStrategy`).
- Per-function observational equivalence (`Equivalence.FnEquiv` and dual-symbol
  `Equivalence.FnEquivSyms`) between exported AAPCS64 functions in two static binaries, covering
  pointer buffers (`inBuf`, `outBuf`, `inOutBuf`, `inLenBuf`, `outLenBuf`), scalar GPR arguments
  (`inScalar`), and FP/SIMD input and return registers (`fArgs`, `fRet`).
- Untrusted proof theory (`Equivalence/Proofs/`) implementing the `Prop`-level Semantic Sandwich,
  stuttering simulation (`IsHybridSim`, `IsEnvHybridSim`), zero-TCB prophecy elimination
  (`prophecy_elim`), relative peak-memory tracking (`MemCoupling`), and ProofLib V4 SSA IR
  relational coupling (`RelV4Sim`).

## Trust Split

- **[`Spec/Refinement.lean`](Spec/Refinement.lean)** (`Role::Spec`, `case-studies-tcb`):
  Definition-only trusted refinement vocabulary importing **only** `Arm64.Trusted.Process`.
  Defines `Observer` (`Observer.stdio`), 5-case `ProcessBehavior` (`.terminates`, `.diverges`,
  `.reacts`, `.oom`, `.wrong`), `MemLimit` (`Nat + ∞`: `MemLimit.noLimit` default and
  `MemLimit.scaled`), `ElfInteractiveRefines`, byte-granular `ChannelEvent` / `StepObserver`
  (`StepObserver.channels`), interactive `EnvStrategy` (`EnvStrategy.none`, `EnvStrategy.ofChunks`),
  `loadStateInteractive`, `EnvStep` / `HasEnvBehavior`, `ElfEnvRefines`, and `ElfChunkedRefines`.
- **[`Spec/Basic.lean`](Spec/Basic.lean)** (`Role::Spec`, `case-studies-tcb`): Definition-only
  trusted function-level equivalence vocabulary (`ArgKind` with `inBuf` / `outBuf` / `inOutBuf` /
  `inLenBuf` / `outLenBuf` / `inScalar`, `FnIO` with `args` / `fArgs` / `ret` / `fRet`, `FnEntry`,
  `AgreeIn`, `Unchanged`, `FnEquivSyms`, and same-symbol `FnEquiv`).
- **`Proofs/`** (`Role::Proof`, untrusted):
  - [`Proofs/HybridSim.lean`](Proofs/HybridSim.lean): `ObsLag`, ghost `peakA` `MemCoupling`,
    `IsHybridSimOn` / `IsHybridSim`, 5-case adequacy (`hasBehavior_refines_of_hybridSim`,
    `elfInteractiveRefines_of_hybridSim`, `elfInteractiveRefines_to_noLimit`), deterministic
    collapse (`det_collapse_of_hasBehavior_refines`), transitivity (`hybridSim_trans`,
    `elfInteractiveRefines_trans`), and zero-TCB prophecy elimination (`prophecy_elim`).
  - [`Proofs/EnvHybridSim.lean`](Proofs/EnvHybridSim.lean): Closed-loop `EnvStrategy` simulation
    theory (`IsEnvHybridSim`, 5-case adequacy `hasEnvBehavior_refines_of_envHybridSim`,
    `elfEnvRefines_of_envHybridSim`, `elfChunkedRefines_of_envHybridSim`, reflexivity/transitivity,
    `stepEvents_channels_*` helpers, and the exact conservation law
    `elfEnvRefines_none_iff_elfInteractiveRefines`).
  - [`Proofs/UnaryInRel.lean`](Proofs/UnaryInRel.lean): `SandwichInv`, `traceMonotone_pureMem`,
    and Mode 1 / Mode 2a / Mode 2b unary-to-relational bridges (`bigStep_stepA_reaches`,
    `bigStep_stepB_reaches`, `bigStep_memSync`).
  - [`Proofs/V4RelBridge.lean`](Proofs/V4RelBridge.lean) &
    [`Proofs/HybridV4Sync.lean`](Proofs/HybridV4Sync.lean): Mode 3 ProofLib V4 SSA IR coupling
    (`V4BigStep → wpFnTerm`, `RelV4Sim`, `relV4BlockSim_loop`, `bigStep_syncKernel_v4_noTpidr`,
    `fnEquiv_of_relV4Sim`, `fnEquivSyms_of_relV4Sim`).
  - [`Proofs/InteractiveEquiv.lean`](Proofs/InteractiveEquiv.lean) &
    [`Proofs/AtomSepInteractive.lean`](Proofs/AtomSepInteractive.lean): Model-mediated interactive
    adequacy (`InteractiveModel`, `InteractiveBehavior`, `ElfRefinesInteractiveBehavior`,
    `elfInteractiveRefines_of_refinesBehavior`) lifting independent AtomSep per-binary proofs into
    `Equivalence.ElfInteractiveRefines`.
  - [`Proofs/Basic.lean`](Proofs/Basic.lean), [`Proofs/NoSvcTrace.lean`](Proofs/NoSvcTrace.lean),
    & [`Proofs/FnEquivAdequacy.lean`](Proofs/FnEquivAdequacy.lean): AtomSep adequacy bridges
    lifting `AtomSep.AbiCallOk` contracts and static ELF carving into `FnEquiv` / `FnEquivSyms`
    (`FnSide`, `FnSideFull`, `FnInputs`).
- **`Testing/`** (`Role::Test`, untrusted):
  - [`Testing/PilotElfKit.lean`](Testing/PilotElfKit.lean): Minimal static AArch64 `ET_EXEC` ELF64
    builder and concrete `Program.pureMem` stepping lemmas.
  - [`Testing/HybridNondetPilot.lean`](Testing/HybridNondetPilot.lean): 4-in-1 validation pilot
    entry point (Pilot 1 `SYS_GETRANDOM` non-determinism + `MemLimit.noLimit` + negative symmetry
    witness, re-exporting Pilots 2, 3, and 4a/4b).
  - [`Testing/HybridStreamPilot.lean`](Testing/HybridStreamPilot.lean): Pilot 2 infinite `.reacts`
    streaming chunking (`1`B vs `2`B) via `ObsLag` + `IsHybridSim` Sync Reset.
  - [`Testing/HybridV4KernelPilot.lean`](Testing/HybridV4KernelPilot.lean): Pilot 3 `2:1` unrolled
    ProofLib V4 SSA IR coupling from real AArch64 `CodeAtom`s with zero intermediate math spec.
  - [`Testing/HybridProphecyMemPilot.lean`](Testing/HybridProphecyMemPilot.lean): Pilot 4a
    zero-TCB `prophecy_elim` and Pilot 4b `MemLimit.scaled 2 0` + ghost `peakA` `MemCoupling`.
  - [`Testing/EnvInteractivePilot.lean`](Testing/EnvInteractivePilot.lean): Closed-loop interactive
    pilots validating `ElfChunkedRefines` (`[[b0], [b1]]` under `StepObserver.channels`), adaptive
    `EnvStrategy` (`ElfEnvRefines` with `xorReplyStrategy`), negative ordering witness, and the
    `EnvStrategy.none` conservation law.
  - [`Testing/FnEquivExtendedTest.lean`](Testing/FnEquivExtendedTest.lean): End-to-end static ELF
    regression witnesses for `FnEquivSyms` with dual symbol names, `inScalar`, `fArgs` / `fRet`,
    and `inOutBuf`.
  - [`Testing/InteractiveCatEquiv.lean`](Testing/InteractiveCatEquiv.lean): Model-mediated
    interactive `cat` refinement smoke test.

## Building

```bash
timeout 600 lake -d Equivalence build --no-ansi --wfail
```

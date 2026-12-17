/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress256 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress512 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecStartup1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecStartup2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpecLemmas.SignalSession.Run

/-!
# `libsignal-cli` Whole-Process `.gib2` ELF `_start → main → exit` Adequacy (`Cli.MainExecStartup`)

Instantiates `Cli.MainExecStartup2` with `mkMallocngIfaceGib2` (`.gib2`, `130,800` 2-MiB VA slots,
`maxHeapPhysInit .gib2 = 1.5 GiB ≥ 2 ^ 30`) and zero `ExecveInfoUnfold` premises to establish
`cli_elf_execAt_of_main_gib2`, `cli_elf_run_adequacy_of_main_gib2`, `cli_elf_runsTo_of_main_gib2`,
`cli_elf_rejects_malformed_of_carve`, and `cli_elf_rejects_malformed` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecStartup

open Arm64 ProofLib
open Arm64.Process (ElfImage ProcessInit ProcessInputs ProcessOutcome STACK_BASE_MIN bytesOfString
  initFsState ProcessRunsTo)
open AtomSep (SepProp SepPersistent GName VaGranularity Entails AbiCallOk ExecAt fullStateWorldAt memPool
  emp stdinStream fdCredit fsEntries stdoutStream stderrStream
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro sepExists_elim sepConj_emp
  elf_loadState_adequacy_at)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveArgvPtr execveAuxvPtr)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout builtin_tlsAtom)
open VerifiedLibraries.Mallocng (MallocngIface
  mkMallocngIfaceGib2 mkMallocngIfaceGib2_ctx_of_loaded mkMallocngIfaceGib2_init_heapCore)
open VerifiedLibraries.RustStd (divergeSpec stdProcessAbortSpec rustPanicSpec abortSpec_eq_divergeSpec)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess OutcomeOrExcusedAbort
  CliReachesSampleNttStuck CliRejectsMalformedCommandLine cliProcessInputs CliRunsTo cliRun
  filesOf fsView fsView_initFsState PrintableAsciiArg ArgvFitsInitialStack ArgvShapeOk LoadablePath)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoSampleNttSymtab)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (Sha256HwStorageInv)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Runtime.Defs (stdProcessAbortSym rustPanicSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentRandomAddr transparentAuxvEntries transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_argvPtr_tail_bound)
open LibsignalBinary.Proofs.LinkBase (
  LibsignalCliCoreLoaded LibsignalCliStaticLoaded LibsignalCliStaticWritable)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (SampleNttExcuseCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllLoadedCtx)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn)
open LibsignalBinary.Proofs.Cli.MainExecDefs (mainStackNeed MAIN_MALFORMED_PHYS MAIN_MALFORMED_SLOTS)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  SampleNttStuckAdequacyDet
  cliRun_eq_some_of_runsTo cliInputs0 cliInputs0_valid cli_loadState_ok cli_loadState_sp_and_cap
  brk_bounds_of_wellFormed transparentArgvPairs_cliInputs0_length
  transparentArgvPairs_cliInputs0_snd
  cliMuslAllocDepsGib2 cliMuslAllocDepsGib2_ctx
  cliMainSym CliStartupPlacement)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortTidEnv CliAbortPre
  CliMainStartupCtx CliMainSpatialPre CliMainStepPlainAt
  cli_start_execAt_of_mallocng)

/-! ## 1. `.gib2` Whole-Process Adequacy & Malformed Command-Line Rejection -/

private theorem processRunsTo_mono {prog : Program} {s0 : State} {p1 p2 : ProcessOutcome → Prop}
    (hp : ∀ out, p1 out → p2 out) (h : ProcessRunsTo prog s0 p1) : ProcessRunsTo prog s0 p2 := by
  unfold ProcessRunsTo AsmCore.Process.ProcessRunsTo at h ⊢
  dsimp only [Arm64.Process.arm64Machine] at h ⊢
  generalize ([] : List Effect) = tr at h ⊢
  induction h with
  | here hd =>
    exact .here (hd.imp (fun ⟨out, hterm, hp1, htr⟩ => ⟨out, hterm, hp out hp1, htr⟩) id)
  | step hrun hprog _ ih =>
    exact .step hrun hprog ih

/-- Combined hardware SHA-256 and SHA-512 lazy `cpufeatures` storage invariant. -/
@[expose] def cliShaHwStorageInv (pl : LinkPlacement) : SepProp :=
  Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl

/-- Raw `.gib2` `mkMallocngIfaceGib2` constructor parameterized by an arbitrary `onExit` predicate
(without `cliShaHwStorageInv` framed into `Heap`). -/
@[expose] def cliMkMallocngGib2RawOnExit (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName) :
    MallocngIface onExit pl :=
  let muslDeps := cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno
  mkMallocngIfaceGib2 hpl.full.mallocng muslDeps (execveAuxvPtr sp0 (cliInputs0 i))
    (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
    (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ

/-- Canonical `.gib2` `MallocngIface` constructor parameterized by an arbitrary `onExit` predicate,
bundling `cliShaHwStorageInv pl` into `Heap` / `HeapCore`. -/
@[expose] def cliMkMallocngGib2OnExit (onExit : ProcessOutcome → Prop)
    {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName) :
    MallocngIface onExit pl :=
  mallocngWithFrame (cliMkMallocngGib2RawOnExit onExit hpl sp0 i phdrAddr phnum γ)
    (cliShaHwStorageInv pl)

/-- Raw `.gib2` `mkMallocngIfaceGib2` constructor over initial `execve(2)` stack/auxv state
(without `cliShaHwStorageInv` framed into `Heap`). -/
@[expose] def cliMkMallocngGib2Raw {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (P : Outcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName) :
    MallocngIface (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) pl :=
  let muslDeps := cliMuslAllocDepsGib2 (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) hpl.cliAll hpl.sym_errno
  mkMallocngIfaceGib2 hpl.full.mallocng muslDeps (execveAuxvPtr sp0 (cliInputs0 i))
    (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
    (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ

/-- Canonical `.gib2` `MallocngIface` constructor bundling `cliShaHwStorageInv pl` into `Heap` / `HeapCore`. -/
@[expose] def cliMkMallocngGib2 {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : CliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (P : Outcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName) :
    MallocngIface (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) pl :=
  mallocngWithFrame (cliMkMallocngGib2Raw hpl sp0 i P phdrAddr phnum γ) (cliShaHwStorageInv pl)

/-- `.gib2` whole-process `ExecAt` specialization using `mkMallocngIfaceGib2` (`130,800` 2-MiB VA slots). -/
theorem cli_elf_execAt_of_main_gib2 {elf : ElfImage} {i : Inputs} {s0 : State}
    {P : Outcome → Prop} {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes finalOut : List (BitVec 8)}
    {finalEntries : FsPath → Option FsEntry} {LoadedCtx ExtraCtx WritableInit : SepProp}
    [SepPersistent LoadedCtx] [SepPersistent ExtraCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hentry : elf.entry = entryAddr) (hphdr : elf.phdrVaddr = phdrAddr)
    (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum) (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hcarve : memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hmain : CliMainStepPlainAt .gib2 pl (LoadedCtx ∗ ExtraCtx) s0.sp i P
      (cliMkMallocngGib2 hpl s0.sp i P phdrAddr phnum)
      phdrAddr entryAddr phnum tdataBytes finalOut finalEntries) :
    (fullStateWorldAt .gib2 s0 ∗ ExtraCtx) ⊢
      ExecAt (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) elf.entry := by
  have hwf := (cli_loadState_sp_and_cap hbrk hascii hfit hload).1
  obtain ⟨hb_min, hb_lim⟩ := brk_bounds_of_wellFormed hwf hentry hpl.full.entry_ge_mmap_min hbrk
  let muslDeps := cliMuslAllocDepsGib2 (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) hpl.cliAll hpl.sym_errno
  exact cli_start_execAt_of_mallocng .gib2 hpl htls hentry hphdr hphent hphnum hbrk hascii
    hfit hload hcarve hloaded_static hloaded_cli hwritable
    (cliMkMallocngGib2 hpl s0.sp i P phdrAddr phnum)
    (fun γ => by
      have hc := mkMallocngIfaceGib2_ctx_of_loaded hpl.full.mallocng muslDeps
        (execveAuxvPtr s0.sp (cliInputs0 i))
        (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
        (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ
      rw [cliMuslAllocDepsGib2_ctx] at hc; exact hc)
    (by
      have hinit := mkMallocngIfaceGib2_init_heapCore hpl.full.mallocng muslDeps
        (execveAuxvPtr s0.sp (cliInputs0 i))
        (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
        (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8
        elf.brkStart (2 ^ 30) 130800 hb_min hb_lim (by decide : 2 ^ 30 ≤ AtomSep.VaGranularity.gib2.slotBytes)
      refine Entails.trans (AtomSep.sepConj_mono_left (cliShaHwStorageInv pl) hinit) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ (cliShaHwStorageInv pl)) (AtomSep.bupd_mono ?_)
      rw [AtomSep.sepExists_sepConj_left]
      exact Entails.rfl)
    hmain

/-- Whole-process ELF adequacy at `.gib2` (`mkMallocngIfaceGib2` + `SampleNttStuckAdequacy`) over
`CliMainStepPlainAt` (location-aware panic contracts supplied directly inside `hmain`). -/
theorem cli_elf_run_plain_adequacy_of_main_gib2 {elf : ElfImage} {i : Inputs} {P : Outcome → Prop}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes finalOut : List (BitVec 8)}
    {finalEntries : FsPath → Option FsEntry} {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hsymtab : CryptoSampleNttSymtab elf pl)
    (hadeq : SampleNttStuckAdequacyDet elf pl)
    (hdet : ∀ o1 o2, P o1 → P o2 → o1 = o2)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hdirs : ∀ d ∈ i.dirs, LoadablePath d) (hfiles : ∀ f ∈ i.files, LoadableFile f)
    (hcarve : ∀ s0 : State, elf.loadState (cliProcessInputs i) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hmain : ∀ s0, elf.loadState (cliProcessInputs i) = .ok s0 →
      CliMainStepPlainAt .gib2 pl
        (LoadedCtx ∗ SampleNttExcuseCtx (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) pl)
        s0.sp i P (cliMkMallocngGib2 hpl s0.sp i P phdrAddr phnum)
        phdrAddr entryAddr phnum tdataBytes finalOut finalEntries) :
    OutcomeOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) i P := by
  obtain ⟨s0, hload⟩ := cli_loadState_ok hwf hbrk hascii hfit hdirs hfiles
  exact hadeq i s0 P hdet hload hsymtab
    (cli_elf_execAt_of_main_gib2 hpl htls hentry hphdr hphent hphnum hbrk hascii hfit hload
      (hcarve s0 hload) hloaded_static hloaded_cli hwritable (hmain s0 hload))

/-- Unconditional (`0`-excuse) `.gib2` `cliRun elf i = some o` adequacy via `elf_loadState_adequacy_at`. -/
theorem cli_elf_runsTo_of_main_gib2 {elf : ElfImage} {i : Inputs} {o : Outcome}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes finalOut : List (BitVec 8)}
    {finalEntries : FsPath → Option FsEntry} {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hdirs : ∀ d ∈ i.dirs, LoadablePath d) (hfiles : ∀ f ∈ i.files, LoadableFile f)
    (hcarve : ∀ s0 : State, elf.loadState (cliProcessInputs i) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hmain : ∀ s0, elf.loadState (cliProcessInputs i) = .ok s0 →
      CliMainStepPlainAt .gib2 pl (LoadedCtx ∗ emp) s0.sp i (· = o)
        (cliMkMallocngGib2 hpl s0.sp i (· = o) phdrAddr phnum)
        phdrAddr entryAddr phnum tdataBytes finalOut finalEntries) :
    CliRunsTo elf i o ∧ cliRun elf i = some o := by
  obtain ⟨s0, hload⟩ := cli_loadState_ok hwf hbrk hascii hfit hdirs hfiles
  have hexec : fullStateWorldAt .gib2 s0 ⊢
      ExecAt (fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out) elf.entry := by
    rw [← sepConj_emp (fullStateWorldAt .gib2 s0)]
    exact cli_elf_execAt_of_main_gib2 hpl htls hentry hphdr hphent hphnum hbrk hascii hfit hload
      (hcarve s0 hload) hloaded_static hloaded_cli hwritable (hmain s0 hload)
  have htop : (cliProcessInputs i).init.stackTop.toNat ≤ USER_VA_LIMIT := by
    change ({ stackSize := 8388608, auxv := { hwcap := 0x2319fb#64 } } : ProcessInit).stackTop.toNat ≤ USER_VA_LIMIT
    decide
  have hruns : CliRunsTo elf i o :=
    ⟨s0, hload, processRunsTo_mono (fun _ ⟨_, rfl, hm⟩ => hm)
      (elf_loadState_adequacy_at .gib2 htop rfl hload hexec)⟩
  exact ⟨hruns, cliRun_eq_some_of_runsTo hruns⟩

/-- Complete (`0`-excuse, `0`-`hpanic_hook`) `.gib2` `cliRun elf i = some (.exited 2 [] ...)` rejection of
any malformed command line (`ArgvShapeOk i.argv = false`). -/
theorem cli_elf_rejects_malformed_of_carve {elf : ElfImage} {i : Inputs}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx rstk : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hmal : ArgvShapeOk i.argv = false)
    (hdirs : ∀ d ∈ i.dirs, LoadablePath d) (hfiles : ∀ f ∈ i.files, LoadableFile f)
    (hrstk : rstk ≤ 5242880)
    (hcarve : ∀ s0 : State, elf.loadState (cliProcessInputs i) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hmal_main : ∀ {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
        (m : MallocngIface onExit pl) (argv0Ptr : BitVec 64) (pairs : List (BitVec 64 × List (BitVec 8))),
        (ctx ⊢ LoadedCtx) → (ctx ⊢ CliAllLoadedCtx pl) → (ctx ⊢ RuntimeLoadedCtx pl) → (ctx ⊢ m.Ctx) →
        AbiCallOk onExit (pl.symAddr cliMainSym) ctx
          { stackNeed := mainStackNeed m rstk
            pre := fun rb =>
              ⌜rb.x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ rb.x1 = argv0Ptr ∧
                pairs.length = i.argv.length ∧
                (∀ k (hk : k < pairs.length) (hk' : k < i.argv.length),
                  pairs[k].2 = bytesOfString i.argv[k]) ∧
                (∀ a ∈ i.argv, PrintableAsciiArg a) ∧ ArgvFitsInitialStack i.argv ∧
                ArgvShapeOk i.argv = false ∧ (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧
                MAIN_MALFORMED_PHYS ≤ 2 ^ 30 ∧ MAIN_MALFORMED_SLOTS ≤ 130800⌝ ∗
              CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ m.Heap (2 ^ 30) 130800
            post := fun _ rbOut =>
              ∃ₛ (pa' sa' : Nat),
                ⌜2 ^ 30 - MAIN_MALFORMED_PHYS ≤ pa' ∧ 130800 - MAIN_MALFORMED_SLOTS ≤ sa' ∧
                  rbOut.x0 = 2#64⌝ ∗ m.Heap pa' sa' }) :
    cliRun elf i = some (.exited 2 [] (filesOf i.files)) := by
  let target : Outcome := .exited 2 [] (fsView (initFsState (cliProcessInputs i)))
  have hrun_eq : cliRun elf i = some target := by
    refine (cli_elf_runsTo_of_main_gib2 (o := target)
      (finalOut := []) (finalEntries := (initFsState (cliProcessInputs i)).entries)
      hpl htls hwf hentry hphdr hphent hphnum hbrk hascii hfit hdirs hfiles hcarve
      hloaded_static hloaded_cli hwritable fun s0 hload γ lseFlag featWord _ => ?_).2
    let m := cliMkMallocngGib2 hpl s0.sp i (· = target) phdrAddr phnum γ
    obtain ⟨_, hsp_eq, _, _⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
    have hv0 := cliInputs0_valid hascii hfit
    let pairs := transparentArgvPairs (cliInputs0 i)
    have hplen := transparentArgvPairs_cliInputs0_length i
    let entries0 := (initFsState (cliProcessInputs i)).entries
    let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let mainCtx := CliMainStartupCtx m (LoadedCtx ∗ emp) s0.sp i phdrAddr entryAddr tp phnum lseFlag featWord
    have hload_proj : mainCtx ⊢ LoadedCtx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    have hcli_ctx : mainCtx ⊢ CliAllLoadedCtx pl := Entails.trans hload_proj hloaded_cli
    have hrt_ctx : mainCtx ⊢ RuntimeLoadedCtx pl :=
      Entails.trans hload_proj
        (Entails.trans hloaded_static (by unfold LibsignalCliStaticLoaded LibsignalCliCoreLoaded; sep_cancel))
    have hm_ctx : mainCtx ⊢ m.Ctx := by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel
    refine ⟨_, false, CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream i.stdin ∗ AesHwStorageInv pl ∗
      fdCredit 1 ∗ fsEntries .full entries0 ∗ stdoutStream [] ∗ SpqrWritableInit pl ∗
      fdCredit (FsState.maxOpenFds - 4), ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, ?_,
      hmal_main m (execveArgvPtr s0.sp) pairs hload_proj hcli_ctx hrt_ctx hm_ctx, ?_, ?_⟩
    · dsimp only; unfold mainStackNeed
      have := m.mallocStackNeed_le; have := m.reallocStackNeed_le; have := m.freeStackNeed_le; omega
    · intro rb_in hx0 hx1
      have htail_bnd : (execveArgvPtr s0.sp + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 := by
        rw [hsp_eq]; exact transparent_argvPtr_tail_bound hv0
      dsimp only [CliMainSpatialPre, pairs, entries0, VaGranularity.initSupply]
      simp only [Bool.false_eq_true, ↓reduceIte, AtomSep.sepConj_emp]
      conv => rhs; rw [AtomSep.sepConj_assoc]
      exact pure_sepConj_intro_left
        ⟨hx0, hx1, hplen, fun k hk _ => transparentArgvPairs_cliInputs0_snd i k hk,
          hascii, hfit, hmal, htail_bnd, by decide, by decide⟩
        (by sep_perm)
    · intro _ rb_out _ _ _
      dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      have hpure_p :
          ((⌜2 ^ 30 - MAIN_MALFORMED_PHYS ≤ pa' ∧ 130800 - MAIN_MALFORMED_SLOTS ≤ sa' ∧ rb_out.x0 = 2#64⌝ ∗
              m.Heap pa' sa') ∗
            (CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream i.stdin ∗ AesHwStorageInv pl ∗ fdCredit 1 ∗
              fsEntries .full entries0 ∗ stdoutStream [] ∗ SpqrWritableInit pl ∗
              fdCredit (FsState.maxOpenFds - 4)) ∗
            CliAbortEnv pl tp tdataBytes) ⊢
          ⌜2 ^ 30 - MAIN_MALFORMED_PHYS ≤ pa' ∧ 130800 - MAIN_MALFORMED_SLOTS ≤ sa' ∧ rb_out.x0 = 2#64⌝ ∗
            (stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full entries0) := by
        dsimp only [CliAbortEnv]; sep_cancel
      refine Entails.trans hpure_p (pure_sepConj_elim_left fun ⟨_, _, hr0⟩ => ?_)
      refine Entails.trans ?_ (sepExists_intro
        (fun code =>
          ⌜code < 256 ∧ rb_out.x0 = BitVec.ofNat 64 code ∧
            Outcome.exited code [] (fsView { initFsState (cliProcessInputs i) with entries := entries0 }) = target⌝ ∗
          stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full entries0) 2)
      exact pure_sepConj_intro_left ⟨by decide, hr0, rfl⟩ Entails.rfl
  rw [hrun_eq]; dsimp only [target]; rw [fsView_initFsState]; rfl

/-- Turnkey `CliRejectsMalformedCommandLine (cliRun elf)` discharge over any carved ELF image. -/
theorem cli_elf_rejects_malformed {elf : ElfImage}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx rstk : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp} [SepPersistent LoadedCtx]
    (hpl : CliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hrstk : rstk ≤ 5242880)
    (hcarve : ∀ {inputs : ProcessInputs} {s0 : State}, elf.loadState inputs = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢ |==> (LoadedCtx ∗ WritableInit))
    (hloaded_static : LoadedCtx ⊢ LibsignalCliStaticLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ CliAllLoadedCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hmal_main : ∀ (args : List String) {onExit : ProcessOutcome → Prop} {ctx : SepProp}
        [SepPersistent ctx] (m : MallocngIface onExit pl) (argv0Ptr : BitVec 64)
        (pairs : List (BitVec 64 × List (BitVec 8))),
        (ctx ⊢ LoadedCtx) → (ctx ⊢ CliAllLoadedCtx pl) → (ctx ⊢ RuntimeLoadedCtx pl) → (ctx ⊢ m.Ctx) →
        AbiCallOk onExit (pl.symAddr cliMainSym) ctx
          { stackNeed := mainStackNeed m rstk
            pre := fun rb =>
              ⌜rb.x0 = BitVec.ofNat 64 (pairs.length + 1) ∧ rb.x1 = argv0Ptr ∧
                pairs.length = args.length ∧
                (∀ k (hk : k < pairs.length) (hk' : k < args.length),
                  pairs[k].2 = bytesOfString args[k]) ∧
                (∀ a ∈ args, PrintableAsciiArg a) ∧ ArgvFitsInitialStack args ∧
                ArgvShapeOk args = false ∧ (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64 ∧
                MAIN_MALFORMED_PHYS ≤ 2 ^ 30 ∧ MAIN_MALFORMED_SLOTS ≤ 130800⌝ ∗
              CliArgvCstrsOwn (argv0Ptr + 8#64) pairs ∗ m.Heap (2 ^ 30) 130800
            post := fun _ rbOut =>
              ∃ₛ (pa' sa' : Nat),
                ⌜2 ^ 30 - MAIN_MALFORMED_PHYS ≤ pa' ∧ 130800 - MAIN_MALFORMED_SLOTS ≤ sa' ∧
                  rbOut.x0 = 2#64⌝ ∗ m.Heap pa' sa' }) :
    CliRejectsMalformedCommandLine (cliRun elf) := by
  intro i hascii hfit hmal hdirs hfiles _
  exact cli_elf_rejects_malformed_of_carve hpl htls hwf hentry hphdr hphent hphnum hbrk
    hascii hfit hmal hdirs hfiles hrstk (fun _ hl => hcarve hl) hloaded_static hloaded_cli
    hwritable fun m argv0Ptr pairs hload_ctx hcli hrt hm => hmal_main i.argv m argv0Ptr pairs hload_ctx hcli hrt hm

end LibsignalBinary.Proofs.Cli.MainExecStartup

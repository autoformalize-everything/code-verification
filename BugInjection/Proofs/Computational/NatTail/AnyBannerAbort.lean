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
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Runtime.StartupCli.Top
public import LibsignalBinary.Proofs.ExecveLink
public import LibsignalBinary.Proofs.Cli.LinkPanicHook
public import LibsignalBinary.Proofs.Cli.MainExecStartup1
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.Tier1b.PanicFmtAny
import ProofLib.ABI.FrameAuto

/-!
# Arbitrary-Banner `SIGABRT` Panic Contract & Whole-Process Abort Adequacy (`NatTail.AnyBannerAbort`)

Thin wrapper delegating exact-banner `panic_with_hook` / `panic_fmt` proofs to
`Tier1b.PanicFmtAny` and whole-process abort startup adequacy to
`Tier1b.MutantStartup.cli_mutant_start_execAt_abort_plain`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.AnyBannerAbort

open Arm64 ProofLib
open Arm64.Process (
  ElfImage ProcessInit ProcessOutcome ProcessRunsTo STACK_BASE_MIN bytesOfString initFsState
)
open AtomSep (
  AbiCallOk AbiSpec BssDataAtomInit CalleeSavedPreserved CodeAtomLoaded Dfrac Entails
  ExecAt GName MachineRegs RODataAtomLoaded RWDataAtomInit Reaches SepPersistent SepProp
  VaGranularity emp false_elim fsEntries fullStateWorldAt memPool ptsTo ptsToU8 ptsToU32
  ptsTo_append pure_sepConj_intro_left sepConj_elim_left sepConj_mono_left sepExists_elim
  sepExists_intro sigActionsOwn sigAltStackOwn sigMaskOwn sigPendingOwn stackBelow_shrink
  stderrStream stdoutStream stdioOutFdEntry fdOwn tpidrOwn elf_loadState_adequacy_at
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveArgvPtr execveAuxvPtr)
open VerifiedLibraries.MuslRust (
  MuslAllocDepsCtx MuslRustTlsPhdrLayout builtin_tlsAtom abort_lockAtom
)
open VerifiedLibraries.MuslRust.Pure (copyTlsTp8 copyTlsTp8_mod8)
open VerifiedLibraries.Mallocng (
  MallocngIface MallocngLoadedAtoms mkMallocngIfaceGib2 mkMallocngIfaceGib2_ctx_of_loaded
  mkMallocngIfaceGib2_init_heapCore
)
open VerifiedLibraries.RustStd (
  lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom
  rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom
  rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom
)
open CryptoVerification.SignalSession (
  ArgvFitsInitialStack Inputs LoadablePath Outcome OutcomeMatchesProcess PrintableAsciiArg
  cliProcessInputs cliRun
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliStaticWritable)
open LibsignalBinary.Proofs.Runtime.Defs (panicConstSubSym panicWithHookSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimePlacement)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PANIC_HOOK_STACK PanicHookLoadedCtx PanicHookPlacement PanicHookWritableInit
  PanicLocationAt panicBannerBytes
)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentArgvPairs transparentAuxvEntries transparentRandomAddr
)
open LibsignalBinary.Generated.Runtime (
  lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom
  rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom
)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  brk_bounds_of_wellFormed cliInputs0 cliMainSym cliMuslAllocDepsGib2
  cliMuslAllocDepsGib2_ctx cli_loadState_ok cli_loadState_sp_and_cap
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (
  CliAbortEnv CliAbortPre CliMainSpatialPre CliMainStartupCtx
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (
  PanicHookExtraCtx PanicHookExtraPlacement isZeroSlowPathSym
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookEnv (EmptyEnviron)
open LibsignalBinary.Proofs.Cli.LinkPanicHookHook (payloadAsStrSpec)
open LibsignalBinary.Proofs.Cli.LinkPanicHookSync (isZeroSlowPathSpec)
open LibsignalBinary.Proofs.Cli.LinkPanicHook1 (reaches_ent_sub)
open LibsignalBinary.Proofs.Cli.LinkPanicHook (payGetSpec)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  MutantCliStartupPlacement MutantStartupCliCtx MutantStartupCoreLoaded
  cli_mutant_start_execAt_core
)
open BugInjection.Proofs.Computational.Tier1b.PanicFmtAny (
  PanicHookAbortPreBanner panic_fmt_static_banner_ok
)

/-! ## 1. Arbitrary-Banner `panic_const_sub_overflow` -/

/-- Arbitrary-banner `SIGABRT` abort precondition matching an exact stderr `banner`. -/
abbrev AnyBannerAbortPre (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp : BitVec 64) (banner : List (BitVec 8)) : SepProp :=
  PanicHookAbortPreBanner onExit pl tp banner

/-- Arbitrary-banner spec for `core::panicking::panic_const::panic_const_sub_overflow`. -/
@[expose] def anyBannerPanicConstSubSpec (stackNeed : Nat) (locPtr : BitVec 64)
    (fileBytes : List (BitVec 8)) (line col : BitVec 32) (abortPre : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = locPtr ∧ PANIC_HOOK_STACK ≤ stackNeed⌝ ∗
    PanicLocationAt locPtr fileBytes line col ∗ abortPre
  post := fun _ _ => ⌜False⌝
#derive_abi_frames anyBannerPanicConstSubSpec

private def locHold (locPtr : BitVec 64) (fileBytes : List (BitVec 8))
    (line col : BitVec 32) : SepProp :=
  PanicLocationAt locPtr fileBytes line col

/-- `core::panicking::panic_const::panic_const_sub_overflow` terminates with `SIGABRT` and
the exact banner `panicBannerBytes fileBytes line col "attempt to subtract with overflow"`. -/
theorem anyBanner_panic_const_sub_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (tp envpPtr : BitVec 64) (lseFlag : BitVec 8) (stackNeed : Nat) (locPtr : BitVec 64)
    (fileBytes banner : List (BitVec 8)) (line col : BitVec 32) (abortPre : SepProp)
    (hban : panicBannerBytes fileBytes line col
      (bytesOfString "attempt to subtract with overflow") = banner)
    (h381_ne0 : pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381Atom.id ≠ 0#64)
    (hplPh : PanicHookPlacement pl) (hplRt : RuntimePlacement pl)
    (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxRt : ctx ⊢ RuntimeLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) (htp : ctx ⊢ tpidrOwn .discarded tp)
    (htid : ctx ⊢ ptsToU32 (tp - 0xa8#64) .discarded 1#32)
    (hlse : ctx ⊢ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") .discarded lseFlag)
    (henv : ctx ⊢ EmptyEnviron pl .discarded .discarded envpPtr)
    (habort : abortPre ⊢ AnyBannerAbortPre onExit pl tp banner)
    (his_zero : AbiCallOk onExit (pl.symAddr isZeroSlowPathSym) ctx
      (isZeroSlowPathSpec tp .full 1#64)) :
    AbiCallOk onExit (pl.symAddr panicConstSubSym) ctx
      (anyBannerPanicConstSubSpec stackNeed locPtr fileBytes line col abortPre) := by
  rw [hplRt.sym_panic_const_sub]
  have hcode : ctx ⊢
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom pl :=
    Entails.trans hctxRt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hro : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom pl :=
    Entails.trans hctxEx (by unfold PanicHookExtraCtx; sep_cancel)
  have hven := hplRt.ven_panic_const_sub
  have hmsg228 : lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.bytes =
      bytesOfString "attempt to subtract with overflow" := by decide
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [anyBannerPanicConstSubSpec]
  apply Reaches.assert_pure (φ := rb.x0 = locPtr ∧ PANIC_HOOK_STACK ≤ stackNeed) (by sep_frame)
  rintro ⟨hx0, hst⟩
  have hpfmt := panic_fmt_static_banner_ok lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom tp envpPtr
    locPtr lseFlag fileBytes banner line col (hmsg228 ▸ hban) hro rfl
    (by change 33 < 2 ^ 63; decide) rfl h381_ne0 hplPh hplRt hplEx hctxPh hctxRt hctxEx
    htp htid hlse henv his_zero
  change AbiCallOk onExit _ ctx (Tier1b.PanicFmtAny.panicFmtArgsSpec 1680
    (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_228Atom.id) 67#64 locPtr
    (locHold locPtr fileBytes line col ∗ AnyBannerAbortPre onExit pl tp banner)) at hpfmt
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl)
    (stackBelow_shrink (need := 16 + (192 + 1680)) (by unfold PANIC_HOOK_STACK at hst; omega)) ?_
  refine reaches_ent_sub (by sep_cancel; exact Entails.rfl) habort ?_
  refine reaches_ent_sub (A := PanicLocationAt locPtr fileBytes line col)
    (B := locHold locPtr fileBytes line col) (by sep_cancel; exact Entails.rfl) Entails.rfl ?_
  let ctx_sub := ctx ∗ PanicLocationAt locPtr fileBytes line col
  have hcode_sub : ctx_sub ⊢
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_sub_overflowAtom pl :=
    Entails.trans (sepConj_elim_left ctx _) hcode
  sym_stack_alloc 16; sym_steps; rw [hx0]
  sym_call (AbiCallOk.mono_ctx (ctx' := ctx_sub) (sepConj_elim_left ctx _) hpfmt)
  apply Reaches.assert_pure (φ := False) (by sep_frame); exact False.elim

/-! ## 2. Entailment from `CliAbortPre (CliAbortEnv pl tp tdataBytes)` -/

theorem anyBannerAbortPre_of_cliAbortPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes banner : List (BitVec 8)}
    (htp_bnd : (copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) + 0x10#64).toNat + 80 ≤ 2 ^ 64)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (honExit : ∀ fs : FsState,
      onExit { exitCode := 134#64, signal := some 6, stdout := [], stderr := banner, fs := fs }) :
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    CliAbortPre (CliAbortEnv pl tp tdataBytes) ⊢ AnyBannerAbortPre onExit pl tp banner := by
  intro tp
  have htp_bnd' : (tp + 0x10#64).toNat + 80 ≤ 2 ^ 64 := htp_bnd
  have htp_mod : tp.toNat % 8 = 0 := copyTlsTp8_mod8 (pl.atomAddr builtin_tlsAtom.id)
  have hp16_mod : (tp + 0x10#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]; change (tp.toNat + 16) % 2 ^ 64 % 8 = 0; omega
  have hp40_eq : tp + 0x40#64 = (tp + 0x10#64) + 48#64 := by rw [BitVec.add_assoc]; rfl
  have hp40_nat : (tp + 0x40#64).toNat = (tp + 0x10#64).toNat + 48 := by
    rw [hp40_eq, BitVec.toNat_add]; change ((tp + 0x10#64).toNat + 48) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have htlen : tdataBytes.length = 48 := htls.tdata_len
  have hsplit_tls : ptsTo (tp + 16#64) .full (tdataBytes ++ List.replicate 32 0#8) ⊢
      ptsTo (tp + 0x40#64) .full (List.replicate 24 0#8) := by
    rw [show List.replicate 32 (0#8 : BitVec 8) = List.replicate 24 0#8 ++ List.replicate 8 0#8 from rfl]
    rw [ptsTo_append (addr := tp + 16#64) (dq := .full) (bs1 := tdataBytes) (by simp [htlen])]
    rw [show (tp + 16#64) + BitVec.ofNat 64 tdataBytes.length = tp + 0x40#64 by rw [htlen]; exact hp40_eq.symm]
    rw [ptsTo_append (addr := tp + 0x40#64) (dq := .full) (bs1 := List.replicate 24 0#8)
      (bs2 := List.replicate 8 0#8) (by simp)]
    sep_frame
  dsimp only [CliAbortPre, CliAbortEnv, AnyBannerAbortPre, PanicHookAbortPreBanner]
  apply sepExists_elim; intro curEntries
  refine Entails.trans ?_ (sepExists_intro _ Dfrac.full)
  refine Entails.trans ?_ (sepExists_intro _ (fun _ => ({} : Arm64.SigAction)))
  refine Entails.trans ?_ (sepExists_intro _ 0#64)
  refine Entails.trans ?_ (sepExists_intro _ ([] : List (BitVec 8)))
  refine Entails.trans ?_ (sepExists_intro _ curEntries)
  refine Entails.trans ?_ (pure_sepConj_intro_left
    ⟨by omega, by omega, rfl, by simp, fun fs _ => honExit fs⟩ Entails.rfl)
  have hkeep : (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 168#64) .discarded 1#32 ∗
      ptsTo (tp + 16#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
      RWDataAtomInit rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom pl ∗
      BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
      PanicHookWritableInit pl ∗ BssDataAtomInit abort_lockAtom pl ∗
      sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗
      sigPendingOwn 0#64 ∗ fdOwn 1#64 .full stdioOutFdEntry ∗
      fdOwn 2#64 .full stdioOutFdEntry ∗ stderrStream []) ∗
      stdoutStream [] ∗ fsEntries .full curEntries ⊢
      ptsTo (tp + 16#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
      BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
      PanicHookWritableInit pl ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗
      sigPendingOwn 0#64 ∗ stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full curEntries := by
    sep_frame
  refine Entails.trans hkeep ?_
  sep_rw [hsplit_tls]; sep_perm

/-! ## 3. Whole-Process Abort Adequacy for Arbitrary `onExit` (`cli_mutant_abort_runsTo_gib2`) -/

/-- Core startup, CRT, `MuslRust`, `Mallocng`, `Runtime`, and `Cli` loaded bundle
(`LibsignalCliCoreLoaded` without `CryptoLoadedCtx`). -/
@[expose] def AnyBannerCoreLoaded (pl : LinkPlacement)
    (phdrAddr tdataVaddr : BitVec 64)
    (phdrBytes tdataBytes : List (BitVec 8)) : SepProp :=
  MutantStartupCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ∗
  LibsignalBinary.Proofs.Cli.Base.CliLoadedCtx pl

instance instSepPersistentAnyBannerCoreLoaded (pl : LinkPlacement)
    (phdrAddr tdataVaddr : BitVec 64)
    (phdrBytes tdataBytes : List (BitVec 8)) :
    SepPersistent (AnyBannerCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) := by
  unfold AnyBannerCoreLoaded; infer_instance

/-- `.gib2` `MallocngIface` factory parametric in an arbitrary `onExit : ProcessOutcome → Prop`. -/
@[expose] noncomputable def mutantMkMallocngGib2OnExit {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : MutantCliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (onExit : ProcessOutcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat) :
    GName → MallocngIface onExit pl :=
  BugInjection.Proofs.Computational.Tier1b.MutantStartup.mutantMkMallocngGib2OnExit
    hpl sp0 i onExit phdrAddr phnum

/-- Main-function obligation for a whole-process aborting run under an arbitrary `onExit`. -/
@[expose] def AnyBannerMainStepAt (vg : VaGranularity) (pl : LinkPlacement)
    (onExit : ProcessOutcome → Prop) (ExtraLoaded : SepProp)
    (sp0 : BitVec 64) (i : Inputs) (mkM : GName → MallocngIface onExit pl)
    (phdrAddr entryAddr : BitVec 64) (phnum : Nat) (tdataBytes : List (BitVec 8)) : Prop :=
  ∀ (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64), featWord ≠ 0#64 →
    let m := mkM γ
    let tp := copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let mainCtx := CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum
      lseFlag featWord
    let entries0 := (initFsState (cliProcessInputs i)).entries
    ∃ (mainSpec : AbiSpec) (R_keep : SepProp),
      mainSpec.stackNeed ≤ 6283264 ∧
      AbiCallOk onExit (pl.symAddr cliMainSym) mainCtx mainSpec ∧
      (∀ rb0 : MachineRegs,
        rb0.x0 = BitVec.ofNat 64 ((transparentArgvPairs (cliInputs0 i)).length + 1) →
        rb0.x1 = execveArgvPtr sp0 →
        CliMainSpatialPre pl m sp0 i entries0 vg.initSupply ∗
          CliAbortEnv pl tp tdataBytes ⊢ mainSpec.pre rb0 ∗ R_keep) ∧
      (∀ rb0 rb' : MachineRegs, CalleeSavedPreserved rb0 rb' →
        rb0.x0 = BitVec.ofNat 64 ((transparentArgvPairs (cliInputs0 i)).length + 1) →
        rb0.x1 = execveArgvPtr sp0 →
        mainSpec.post rb0 rb' ∗ R_keep ⊢ ⌜False⌝)

/-- Whole-process `_start → __init_libc → .init_array → main (aborts via onExit)` adequacy
for arbitrary `onExit : ProcessOutcome → Prop` on a mutant (or RO-masked) `ElfImage`. -/
theorem cli_mutant_abort_runsTo_gib2 {elf : ElfImage} {i : Inputs}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)} {LoadedCtx WritableInit : SepProp}
    [SepPersistent LoadedCtx]
    (hpl : MutantCliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hdirs : ∀ d ∈ i.dirs, LoadablePath d) (hfiles : ∀ f ∈ i.files, LoadableFile f)
    (hcarve : ∀ s0 : State, elf.loadState (cliProcessInputs i) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_core : LoadedCtx ⊢
      AnyBannerCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ MutantStartupCliCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hmain : ∀ s0, elf.loadState (cliProcessInputs i) = .ok s0 →
      AnyBannerMainStepAt .gib2 pl onExit (LoadedCtx ∗ emp) s0.sp i
        (mutantMkMallocngGib2OnExit hpl s0.sp i onExit phdrAddr phnum)
        phdrAddr entryAddr phnum tdataBytes) :
    ∃ s0, elf.loadState (cliProcessInputs i) = .ok s0 ∧
      ProcessRunsTo Program.pureMem s0 onExit := by
  obtain ⟨s0, hload⟩ := cli_loadState_ok hwf hbrk hascii hfit hdirs hfiles
  have hwf' := (cli_loadState_sp_and_cap hbrk hascii hfit hload).1
  obtain ⟨hb_min, hb_lim⟩ := brk_bounds_of_wellFormed hwf' hentry hpl.entry_ge_mmap_min hbrk
  let muslDeps := cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno
  have hexec : fullStateWorldAt .gib2 s0 ⊢ ExecAt onExit elf.entry := by
    rw [← AtomSep.sepConj_emp (fullStateWorldAt .gib2 s0)]
    exact BugInjection.Proofs.Computational.Tier1b.MutantStartup.cli_mutant_start_execAt_core .gib2
      (finalOut := []) (finalEntries := (initFsState (cliProcessInputs i)).entries)
      (outerPost := fun _ => ⌜False⌝)
      hpl htls hentry hphdr hphent hphnum
      hbrk hascii hfit hload (hcarve s0 hload)
      (Entails.trans hloaded_core (by unfold AnyBannerCoreLoaded; sep_cancel))
      hloaded_cli hwritable
      (mutantMkMallocngGib2OnExit hpl s0.sp i onExit phdrAddr phnum)
      (fun γ => by
        have hc := mkMallocngIfaceGib2_ctx_of_loaded hpl.mallocng muslDeps
          (execveAuxvPtr s0.sp (cliInputs0 i))
          (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
          (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ
        rw [cliMuslAllocDepsGib2_ctx] at hc; exact hc)
      (by
        have hinit := mkMallocngIfaceGib2_init_heapCore hpl.mallocng muslDeps
          (execveAuxvPtr s0.sp (cliInputs0 i))
          (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
          (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8
          elf.brkStart (2 ^ 30) 130800 hb_min hb_lim
          (by decide : 2 ^ 30 ≤ VaGranularity.gib2.slotBytes)
        refine Entails.trans (sepConj_mono_left (cliShaHwStorageInv pl) hinit) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ (cliShaHwStorageInv pl)) (AtomSep.bupd_mono ?_)
        rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl)
      (fun γ lse feat hnz =>
        let ⟨s, R, h1, h2, h3, h4⟩ := hmain s0 hload γ lse feat hnz
        ⟨s, true, R, h1, h2, h3, fun rb0 rb' hcs hx0 hx1 =>
          Entails.trans (by sep_perm : (s.post rb0 rb' ∗ R ∗ emp) ⊢ s.post rb0 rb' ∗ R)
            (h4 rb0 rb' hcs hx0 hx1)⟩)
      (fun _ => AtomSep.pure_elim fun hf => False.elim hf)
  have htop : (cliProcessInputs i).init.stackTop.toNat ≤ USER_VA_LIMIT := by
    change ({ stackSize := 8388608, auxv := { hwcap := 0x2319fb#64 } } : ProcessInit).stackTop.toNat ≤
      USER_VA_LIMIT
    decide
  exact ⟨s0, hload, elf_loadState_adequacy_at .gib2 htop rfl hload hexec⟩

/-! ## 4. Disjoint `ProcessRunsTo` Contradiction → `cliRun elf i = none` -/

/-- Two total `ProcessRunsTo` derivations from the same state with disjoint outcome
predicates contradict each other. -/
theorem processRunsTo_disjoint_false {prog : Program} {s0 : State}
    {P1 P2 : ProcessOutcome → Prop}
    (h1 : ProcessRunsTo prog s0 P1) (h2 : ProcessRunsTo prog s0 P2)
    (hdisj : ∀ out, P1 out → P2 out → False) : False := by
  unfold ProcessRunsTo AsmCore.Process.ProcessRunsTo at h1 h2
  generalize ([] : List Effect) = tr at h1 h2
  induction h1 with
  | @here s tr hd1 =>
    rcases hd1 with ⟨out1, ht1, hp1, _⟩ | ⟨_, hfalse⟩
    · have hnr : Process.arm64Machine.statusOf s ≠ .Running := by
        rcases ht1 with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;> (intro h; rw [h] at hs; cases hs)
      cases h2 with
      | here hd2 =>
        rcases hd2 with ⟨out2, ht2, hp2, _⟩ | ⟨_, hfalse⟩
        · have heq : out1 = out2 := by
            rcases ht1 with ⟨c1, hs1, rfl⟩ | ⟨sg1, hs1, rfl⟩ <;>
              rcases ht2 with ⟨c2, hs2, rfl⟩ | ⟨sg2, hs2, rfl⟩ <;> simp_all
          exact hdisj out1 hp1 (heq ▸ hp2)
        · exact hfalse
      | step hrun _ _ => exact hnr hrun
    · exact hfalse
  | @step s tr hrun hprog _ ih =>
    cases h2 with
    | here hd2 =>
      rcases hd2 with ⟨_, ht2, _, _⟩ | ⟨hoom, _⟩
      · rcases ht2 with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;>
          (dsimp only [Process.arm64Machine] at hs; rw [hrun] at hs; cases hs)
      · dsimp only [Process.arm64Machine] at hoom; rw [hrun] at hoom; cases hoom
    | step _ _ hnext2 =>
      obtain ⟨s', hstep⟩ := hprog
      exact ih s' hstep (hnext2 s' hstep)

/-- If `elf` loads to `s0` on `i` and `ProcessRunsTo Program.pureMem s0 onExit` holds for an
`onExit` predicate matching NO `Outcome`, then `cliRun elf i = none`. -/
theorem cliRun_eq_none_of_processRunsTo_unmatched {elf : ElfImage} {i : Inputs} {s0 : State}
    {onExit : ProcessOutcome → Prop}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hruns : ProcessRunsTo Program.pureMem s0 onExit)
    (hunmatched : ∀ o out, onExit out → ¬ OutcomeMatchesProcess o out) :
    cliRun elf i = none := by
  unfold cliRun
  split
  · rename_i hex
    exfalso
    obtain ⟨o, s0', hload', hruns'⟩ := hex
    rw [hload] at hload'; injection hload' with heq; subst heq
    exact processRunsTo_disjoint_false hruns hruns' (fun out h1 h2 => hunmatched o out h1 h2)
  · rfl

end BugInjection.Proofs.Computational.NatTail.AnyBannerAbort

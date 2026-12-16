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
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress256
public import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
public import LibsignalBinary.Proofs.Cli.MainExecStartup1
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainExecStartup

/-!
# Mutant ELF Whole-Process `_start → main → exit` Bridge & Code-Atom Transfer (`MutantStartup`)

Provides two reusable, image-free building blocks for live mutant ELF computational
disproofs (`BugInjection.Proofs.Computational.Tier1b`):

1. **`MutantCliStartupPlacement` & `cli_mutant_runsTo_of_main_gib2`:**
   A lightweight mutant-friendly wrapper of `MainExecStartup2`/`MainExecStartup` that
   only requires `LibsignalCliCoreLoaded`, `CliAllLoadedCtx`, and
   `LibsignalCliStaticWritable` — avoiding `LibsignalCliFullPlacement` and
   `ProtocolFullLoadedCtx` so mutants that modify `Protocol`/`Crypto`/`Spqr`/`Wire`
   functions can still drive whole-process `_start → __init_libc → .init_array → main →
   .fini_array → exit` adequacy verbatim.
2. **`codeAtomLoaded_transfer`:**
   Transfers `CodeAtomLoaded a2 pl2 ⊢ CodeAtomLoaded a1 pl1` whenever two `CodeAtom`s
   have identical machine code bytes and matching resolved relocation addresses (verified
   by a single computable `codeAtomRelocsMatch a1 a2 pl1 pl2 = true` check). This lets
   mutant ELF disproofs reuse unchanged-code functions (such as `compute_mac`,
   `PreKeySignalMessage::new`, and session encode/decode helpers) whose unreachable
   panic-location `.rodata..Lanon` line numbers shifted in the mutant compilation unit.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1b.MutantStartup

open Arm64 ProofLib
open Arm64.Process (ElfImage ProcessInit ProcessOutcome ProcessRunsTo STACK_BASE_MIN
  initFsState)
open AtomSep (SepProp SepPersistent Dfrac GName VaGranularity Entails MachineRegs
  AbiSpec AbiCallOk CalleeSavedPreserved ExecAt Reaches fullStateWorldAt memPool
  StackBelow emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsTo_persist regsOwn tpidrOwn
  brkOwn physMem fdCredit fdCredit_add vaSlotsAt sigActionsOwn sigAltStackOwn
  sigMaskOwn sigPendingOwn stdinStream fdOwn stdioOutFdEntry stdoutStream
  stderrStream fsEntries false_elim pers_dup pure_sepConj_elim_left
  pure_sepConj_intro_left sepExists_intro sepExists_elim sepExists_mono
  sepConj_assoc sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right
  bupd_bind bupd_frame_r bupd_mono elf_loadState_adequacy_at)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement ObjDataAtom RelocSite TargetRef
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit BssDataAtomInit GotSlotFrozen
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord
  relocSiteAt relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt
  dataAtomRealizesSlice dataAtomRealizesBytes)
open AtomSep.Process (initMachineRegs execveStackBaseNat execveArgvPtr execveAuxvPtr)
open VerifiedLibraries.MuslRust (MuslRustStartupPlacement MuslRustTlsPhdrLayout
  MuslRustStage2Hooks MuslRustStartupGlobalsInit MuslRustStdioGlobalsInit
  LibcPostInitCtx ErrnoOwn MuslAllocDepsCtx StdioExitUntouchedGlobals
  UntouchedFileBytes getauxvalSpec muslRustStartCtx initLibcRustCtx
  initLibcRustGlobalsInit doInitCtx doFiniCtx doInitSpec doInitSpec_frameX30
  doFiniSpec doFiniSpec_frameX30 lockNoopSpec exitRustSpec stage2StackNeed
  encodeAuxvPairs lookupAuxvFirst unpack_muslRustStdioGlobalsInit
  libcPostInitCtx_need_locks_zero getauxval_sym_ok do_init_atom_ok do_fini_atom_ok
  lock_sym_ok memset_uninit_sym_ok memcpy_sym_ok startAtom start_cAtom
  libc_start_mainAtom libc_start_main_stage2Atom libc_start_initAtom crtInitCtx
  exit_exitAtom funcs_on_exitAtom exitAtom libc_exit_finiAtom crtFiniCtx
  stdio_exitAtom close_fileAtom ofl_lockAtom readAtom writeAtom memmoveAtom
  syscallAtom builtin_tlsAtom stderr_FILEAtom errno_locationAtom getauxvalAtom
  memsetAtom do_initAtom do_finiAtom initialized_3266Atom finalized_3275Atom
  abort_lockAtom crtbegin_initAtom crtbegin_finiAtom)
open VerifiedLibraries.Mallocng (MallocngIface MallocngPlacement
  MallocngLoadedAtoms MallocngGlobalsInit MallocngLibcAuxvCtx
  mkMallocngIfaceGib2 mkMallocngIfaceGib2_ctx_of_loaded
  mkMallocngIfaceGib2_init_heapCore)
open VerifiedLibraries.RustStd (lseFlagOfHwcap initHaveLseAtomicsSpec
  initHaveLseAtomicsSpec_frameX30 init_have_lse_atomics_atom_ok initCpuFeaturesSpec
  initCpuFeaturesSpec_frameX30 init_cpu_features_sym_ok
  init_have_lse_atomicsAtom aarch64_have_lse_atomicsAtom aarch64_cpu_featuresAtom
  s_00090Atom cb_aarch64_cpu_features_init_array_s8Atom
  rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom
  rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom)
open CryptoVerification.SignalSession (Inputs Outcome OutcomeMatchesProcess
  CliRunsTo cliProcessInputs cliRun fsView PrintableAsciiArg ArgvFitsInitialStack
  LoadablePath)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile)
open LibsignalBinary.Generated.Cli (
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom
  rNvCsgkHwHkA7nyL_3log6LOGGER_0Atom rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom
  rNvCsgkHwHkA7nyL_3log5STATEAtom)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv
  AesHwStorageInv_init)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress256 (Sha256HwStorageInv
  Sha256HwStorageInv_init)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv
  Sha512HwStorageInv_init)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (mallocngWithFrame)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookWritableInit)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (TransparentExecveStackLayout
  initLibcTidSpec transparentRandomAddr transparentAuxvEntries transparentArgvPairs)
open LibsignalBinary.Proofs.Runtime.StartupCli.Top (transparent_random_ptsTo
  transparent_auxv_encode transparent_auxv_props init_libc_with_tid_sym_ok
  muslRust_start_tid_reaches)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliCoreLoaded
  LibsignalCliRustStdWritable MuslRustWritableInit LibsignalCliStaticWritable)
open LibsignalBinary.Proofs.Cli.Base (CliWritableInit)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn coinsGlobals_of_writableInit)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliAllPlacement CliAllLoadedCtx)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (CliArgvCstrsOwn)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  outcomeMatchesProcess_exited_of_u8 cliRun_eq_some_of_runsTo cliInputs0
  cliInputs0_valid cli_loadState_ok cli_loadState_sp_and_cap brk_bounds_of_wellFormed
  cli_world_init_at transparentArgvPairs_cliInputs0_length transparent_cliArgvCstrsOwn
  cliMuslAllocDepsGib2 cliMuslAllocDepsGib2_ctx cliMainSym fsView_eq_of_entries_eq)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliAbortEnv CliMainStartupCtx
  CliMainSpatialPre CliMainStepPlainAt)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)

/-! ## 1. Computable Code-Atom Transfer Across Matching Placements -/

/-- Decidable check that `a1` under `pl1` and `a2` under `pl2` have identical
template machine code, alignment, base address, and relocation realization targets. -/
@[expose] def codeAtomRelocsMatch (a1 a2 : CodeAtom)
    (pl1 pl2 : LinkPlacement) : Bool :=
  let pairs := List.zip a1.relocs a2.relocs
  a1.bytes == a2.bytes &&
  a1.align == a2.align &&
  pl1.atomAddr a1.id == pl2.atomAddr a2.id &&
  a1.relocs.length == a2.relocs.length &&
  pairs.all (fun (r1, r2) =>
    r1.offset == r2.offset &&
    r1.kind == r2.kind &&
    r1.addend == r2.addend &&
    pl1.resolveTarget r1.target r1.addend == pl2.resolveTarget r2.target r2.addend &&
    pl1.targetBase r1.target == pl2.targetBase r2.target &&
    pl1.isUndefWeakTarget r1.target == pl2.isUndefWeakTarget r2.target &&
    pl1.gotSlot r1.target == pl2.gotSlot r2.target &&
    pl1.veneerAt a1.id r1.offset == pl2.veneerAt a2.id r2.offset) &&
  pairs.all (fun p =>
    pairs.all (fun q => (p.1.target == q.1.target) == (p.2.target == q.2.target)))

private def relocPairMatches (id1 id2 : AtomId) (pl1 pl2 : LinkPlacement)
    (r1 r2 : RelocSite) : Prop :=
  r1.offset = r2.offset ∧
  r1.kind = r2.kind ∧
  r1.addend = r2.addend ∧
  pl1.resolveTarget r1.target r1.addend = pl2.resolveTarget r2.target r2.addend ∧
  pl1.targetBase r1.target = pl2.targetBase r2.target ∧
  pl1.isUndefWeakTarget r1.target = pl2.isUndefWeakTarget r2.target ∧
  pl1.gotSlot r1.target = pl2.gotSlot r2.target ∧
  pl1.veneerAt id1 r1.offset = pl2.veneerAt id2 r2.offset

private theorem singleRelocRealizesWord_eq_of_match {id1 id2 : AtomId}
    {pl1 pl2 : LinkPlacement} {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32}
    {r1 r2 : RelocSite} (hoff : r1.offset = off)
    (hm : relocPairMatches id1 id2 pl1 pl2 r1 r2) :
    singleRelocRealizesWord id1 pl1 pc off w0 wElf r1 =
      singleRelocRealizesWord id2 pl2 pc off w0 wElf r2 := by
  rcases hm with ⟨ho, hk, _, hres, _, huw, hgot, hven⟩
  rw [hoff, ← ho, hoff] at hven
  unfold singleRelocRealizesWord
  rw [hk, hres, huw, hgot, hven]

private theorem find_zip_match {rs1 rs2 : List RelocSite} {P : RelocSite → RelocSite → Prop}
    (hlen : rs1.length = rs2.length)
    (hall : ∀ p ∈ List.zip rs1 rs2, p.1.offset = p.2.offset ∧ P p.1 p.2)
    (off : Nat) :
    (relocSiteAt rs1 off = none ∧ relocSiteAt rs2 off = none) ∨
    (∃ r1 r2, relocSiteAt rs1 off = some r1 ∧ relocSiteAt rs2 off = some r2 ∧
      r1.offset = off ∧ (r1, r2) ∈ List.zip rs1 rs2 ∧ P r1 r2) := by
  induction rs1 generalizing rs2 with
  | nil =>
    cases rs2 with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons a1 t1 ih =>
    cases rs2 with
    | nil => simp at hlen
    | cons a2 t2 =>
      have hlen' : t1.length = t2.length := by simpa using hlen
      have hhd := hall (a1, a2) (by simp)
      have htl : ∀ p ∈ List.zip t1 t2, p.1.offset = p.2.offset ∧ P p.1 p.2 :=
        fun p hp => hall p (by simp [hp])
      unfold relocSiteAt
      simp only [List.find?_cons]
      have hbeq : (a1.offset == off) = (a2.offset == off) := by rw [hhd.1]
      rw [hbeq]
      cases hhit : (a2.offset == off) with
      | true =>
        have ha2 : a2.offset = off := beq_iff_eq.mp hhit
        exact Or.inr ⟨a1, a2, rfl, rfl, hhd.1.trans ha2, by simp, hhd.2⟩
      | false =>
        rcases ih hlen' htl with ⟨h1, h2⟩ | ⟨r1, r2, h1, h2, ho, hmem, hp⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨r1, r2, h1, h2, ho, by simp [hmem], hp⟩

private theorem codeAtomRealizesWords_eq_of_match {a1 a2 : CodeAtom}
    {pl1 pl2 : LinkPlacement} {base : BitVec 64}
    (hbytes : a1.bytes = a2.bytes)
    (hlen : a1.relocs.length = a2.relocs.length)
    (hall : ∀ p ∈ List.zip a1.relocs a2.relocs,
      relocPairMatches a1.id a2.id pl1 pl2 p.1 p.2)
    (htgt : ∀ p ∈ List.zip a1.relocs a2.relocs, ∀ q ∈ List.zip a1.relocs a2.relocs,
      (p.1.target == q.1.target) = (p.2.target == q.2.target)) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a1 pl1 base n off atomRest sliceRest =
        codeAtomRealizesWords a2 pl2 base n off atomRest sliceRest := by
  have hall' : ∀ p ∈ List.zip a1.relocs a2.relocs,
      p.1.offset = p.2.offset ∧ relocPairMatches a1.id a2.id pl1 pl2 p.1 p.2 :=
    fun p hp => ⟨(hall p hp).1, hall p hp⟩
  have hrelAt : ∀ off,
      (relocSiteAt a1.relocs off = none ∧ relocSiteAt a2.relocs off = none) ∨
      (∃ r1 r2, relocSiteAt a1.relocs off = some r1 ∧ relocSiteAt a2.relocs off = some r2 ∧
        r1.offset = off ∧ (r1, r2) ∈ List.zip a1.relocs a2.relocs ∧
        relocPairMatches a1.id a2.id pl1 pl2 r1 r2) :=
    fun off => find_zip_match hlen hall' off
  have hrelax_aux :
      ∀ (off : Nat),
        ((relaxableAdrpAddAt a1 off = none ∧ relaxableAdrpAddAt a2 off = none) ∨
          (∃ rd r1 r2, relaxableAdrpAddAt a1 off = some (rd, r1) ∧
            relaxableAdrpAddAt a2 off = some (rd, r2) ∧
            relocPairMatches a1.id a2.id pl1 pl2 r1 r2)) ∧
        ((relaxableGotPairAt a1 off = none ∧ relaxableGotPairAt a2 off = none) ∨
          (∃ rd r1 r2, relaxableGotPairAt a1 off = some (rd, r1) ∧
            relaxableGotPairAt a2 off = some (rd, r2) ∧
            relocPairMatches a1.id a2.id pl1 pl2 r1 r2)) ∧
        ((relaxableTlsIePairAt a1 off = none ∧ relaxableTlsIePairAt a2 off = none) ∨
          (∃ rd r1 r2, relaxableTlsIePairAt a1 off = some (rd, r1) ∧
            relaxableTlsIePairAt a2 off = some (rd, r2) ∧
            relocPairMatches a1.id a2.id pl1 pl2 r1 r2)) := by
    intro off
    refine ⟨?_, ?_, ?_⟩ <;> (
      first | unfold relaxableAdrpAddAt | unfold relaxableGotPairAt | unfold relaxableTlsIePairAt
      rcases hrelAt off with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, _, hm1, hpm1⟩
      · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
      · rw [hs1, hs2]; dsimp only
        rw [hpm1.2.1]; try rw [hpm1.2.2.1]
        split
        · exact Or.inl ⟨rfl, rfl⟩
        · rcases hrelAt (off + 4) with ⟨hn1', hn2'⟩ | ⟨r1', r2', hs1', hs2', _, hm2, hpm2⟩
          · rw [hn1', hn2']; exact Or.inl ⟨rfl, rfl⟩
          · rw [hs1', hs2']; dsimp only
            rw [hbytes, hpm2.2.1, hpm2.2.2.1, htgt (r1, r2) hm1 (r1', r2') hm2]
            try rw [hpm1.2.2.1]
            split
            · exact Or.inr ⟨_, r1, r2, rfl, rfl, hpm1⟩
            · exact Or.inl ⟨rfl, rfl⟩)
  have hadrp := fun off => (hrelax_aux off).1
  have hgot := fun off => (hrelax_aux off).2.1
  have htls := fun off => (hrelax_aux off).2.2
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro off atomRest sliceRest
    match n with
    | 0 => rfl
    | 1 =>
      simp only [codeAtomRealizesWords]
      rcases hrelAt off with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, ho, _, hpm⟩
      · rw [hn1, hn2]
      · rw [hs1, hs2]; exact singleRelocRealizesWord_eq_of_match ho hpm
    | k' + 2 =>
      simp only [codeAtomRealizesWords]
      rcases hadrp off with ⟨hn1, hn2⟩ | ⟨rd, r1, r2, hs1, hs2, hpm⟩
      · rw [hn1, hn2]
        rcases hgot off with ⟨hn1g, hn2g⟩ | ⟨rd, r1, r2, hs1g, hs2g, hpm⟩
        · rw [hn1g, hn2g]
          rcases htls off with ⟨hn1t, hn2t⟩ | ⟨rd, r1, r2, hs1t, hs2t, hpm⟩
          · rw [hn1t, hn2t]
            have hword :
                (match relocSiteAt a1.relocs off with
                  | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                  | some r => singleRelocRealizesWord a1.id pl1 (base + BitVec.ofNat 64 off)
                      off (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) =
                (match relocSiteAt a2.relocs off with
                  | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                  | some r => singleRelocRealizesWord a2.id pl2 (base + BitVec.ofNat 64 off)
                      off (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) := by
              rcases hrelAt off with ⟨hn1r, hn2r⟩ | ⟨r1, r2, hs1r, hs2r, ho, _, hpm⟩
              · rw [hn1r, hn2r]
              · rw [hs1r, hs2r]; exact singleRelocRealizesWord_eq_of_match ho hpm
            dsimp only
            exact congrArg₂ (· && ·) hword
              (ih (k' + 1) (by omega) (off + 4) (atomRest.drop 4) (sliceRest.drop 4))
          · rw [hs1t, hs2t]
            dsimp only
            rw [hpm.2.2.2.2.1, hpm.2.2.2.2.2.2.1,
              ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8)]
        · rw [hs1g, hs2g]
          dsimp only
          rw [hpm.2.2.2.2.1, hpm.2.2.2.2.2.2.1,
            ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8)]
      · rw [hs1, hs2]
        dsimp only
        rw [hpm.2.2.2.1, ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8)]

/-- Transfer `CodeAtomLoaded a2 pl2 ⊢ CodeAtomLoaded a1 pl1` from a single
decidable `codeAtomRelocsMatch a1 a2 pl1 pl2 = true` proof. -/
theorem codeAtomLoaded_transfer {a1 a2 : CodeAtom} {pl1 pl2 : LinkPlacement}
    (hmatch : codeAtomRelocsMatch a1 a2 pl1 pl2 = true) :
    CodeAtomLoaded a2 pl2 ⊢ CodeAtomLoaded a1 pl1 := by
  unfold codeAtomRelocsMatch at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hmatch
  rcases hmatch with ⟨⟨⟨⟨⟨hbytes, halign⟩, haddr⟩, hlen⟩, hall0⟩, htgt0⟩
  have hall : ∀ p ∈ List.zip a1.relocs a2.relocs,
      relocPairMatches a1.id a2.id pl1 pl2 p.1 p.2 := by
    intro ⟨r1, r2⟩ hp
    have h := hall0 (r1, r2) hp
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have htgt : ∀ p ∈ List.zip a1.relocs a2.relocs, ∀ q ∈ List.zip a1.relocs a2.relocs,
      (p.1.target == q.1.target) = (p.2.target == q.2.target) :=
    fun p hp q hq => htgt0 p hp q hq
  have hrelAll :
      a1.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a1.bytes.length)) =
      a2.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) := by
    rw [hbytes]
    have hmap : ∀ (l1 l2 : List RelocSite), l1.length = l2.length →
        (∀ p ∈ List.zip l1 l2, p.1.offset = p.2.offset) →
        l1.map (·.offset) = l2.map (·.offset) := fun l1 => by
      induction l1 with
      | nil => intro l2 hl _; cases l2 with | nil => rfl | cons _ _ => simp at hl
      | cons x1 xs1 ih =>
        intro l2 hl ho; cases l2 with
        | nil => simp at hl
        | cons x2 xs2 =>
          exact congrArg₂ List.cons (ho (x1, x2) (by simp))
            (ih xs2 (by simpa using hl) (fun p hp => ho p (by simp [hp])))
    have hEq := hmap a1.relocs a2.relocs hlen (fun p hp => (hall p hp).1)
    simpa [List.all_map, Function.comp_def] using
      congrArg (List.all · fun o => o % 4 == 0 && decide (o + 4 ≤ a2.bytes.length)) hEq
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  rw [haddr]
  refine pure_sepConj_intro_left ?_ Entails.rfl
  rw [← hreal]
  unfold codeAtomRealizesSlice
  dsimp only
  rw [haddr, halign, hrelAll,
    codeAtomRealizesWords_eq_of_match hbytes hlen hall htgt]
  rw [hbytes]

/-! ## 2. Lightweight Mutant Startup Placement & Whole-Process Adequacy -/

/-- Minimal CLI-side loaded atoms needed by `_start → __init_libc → .init_array →
main → .fini_array → exit` (omits `CliHrmLoadedCtx`, `CliParseLoadedCtx`,
`CliStores*LoadedCtx`, and `CliSpqrSendLoadedCtx` so mutants touching CLI
handlers/handshake/ratchet reuse `MutantStartup` verbatim). -/
@[expose] def MutantStartupCliCtx (pl : LinkPlacement) : SepProp :=
  MuslAllocDepsCtx pl ∗
  VerifiedLibraries.Mallocng.MallocngExtCodeCtx pl ∗
  CodeAtomLoaded init_have_lse_atomicsAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.init_cpu_featuresAtom pl ∗
  CodeAtomLoaded VerifiedLibraries.RustStd.init_cpu_features_constructor_isra_0Atom pl

instance instSepPersistentMutantStartupCliCtx (pl : LinkPlacement) :
    SepPersistent (MutantStartupCliCtx pl) := by
  unfold MutantStartupCliCtx; infer_instance

theorem cliAllLoadedCtx_to_mutantStartupCli {pl : LinkPlacement} :
    CliAllLoadedCtx pl ⊢ MutantStartupCliCtx pl := by
  unfold CliAllLoadedCtx MutantStartupCliCtx; sep_cancel

/-- Minimal startup placement invariants needed to drive `_start → __init_libc →
.init_array → main → .fini_array → exit` on any mutant `libsignal-cli` ELF
without requiring `ProtocolFullPlacement` or other untouched subsystem placements. -/
structure MutantCliStartupPlacement (pl : LinkPlacement) (entryAddr : BitVec 64) : Prop where
  startup : MuslRustStartupPlacement pl := by exact {}
  mallocng : MallocngPlacement pl := by exact {}
  cliAll : CliAllPlacement pl := by exact {}
  entry_eq : entryAddr = pl.atomAddr startAtom.id := by decide
  entry_ge_mmap_min : MMAP_MIN_ADDR ≤ entryAddr.toNat := by decide
  reg_frame_zero : pl.symAddr "__register_frame_info" = 0#64 := by decide
  cxa_fin_zero : pl.symAddr "__cxa_finalize" = 0#64 := by decide
  dereg_frame_zero : pl.symAddr "__deregister_frame_info" = 0#64 := by decide
  init_arr0 :
    pl.atomAddr s_00090Atom.id = pl.symAddr "__init_array_start" := by decide
  init_arr1 :
    pl.atomAddr crtbegin_initAtom.id = pl.symAddr "__init_array_start" + 8#64 := by decide
  init_arr2 :
    pl.atomAddr cb_aarch64_cpu_features_init_array_s8Atom.id =
      pl.symAddr "__init_array_start" + 16#64 := by decide
  fini_arr0 :
    pl.atomAddr crtbegin_finiAtom.id = pl.symAddr "__fini_array_start" := by decide
  sym_errno :
    pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtom.id := by decide
  sym_getauxval :
    pl.symAddr "getauxval" = pl.atomAddr getauxvalAtom.id := by decide
  ven_getauxval_errno :
    pl.veneerAt getauxvalAtom.id 0x48 = none := by decide
  sym_memset :
    pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide

/-- Canonical `.gib2` `MallocngIface` constructor for mutant ELF proofs with arbitrary `onExit`. -/
@[expose] def mutantMkMallocngGib2OnExit {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : MutantCliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (onExit : ProcessOutcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName) :
    MallocngIface onExit pl :=
  let muslDeps := cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno
  mallocngWithFrame
    (mkMallocngIfaceGib2 hpl.mallocng muslDeps (execveAuxvPtr sp0 (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ)
    (cliShaHwStorageInv pl)

/-- Canonical `.gib2` `MallocngIface` constructor for mutant ELF proofs. -/
@[expose] def mutantMkMallocngGib2 {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : MutantCliStartupPlacement pl entryAddr) (sp0 : BitVec 64) (i : Inputs)
    (P : Outcome → Prop) (phdrAddr : BitVec 64) (phnum : Nat) (γ : GName) :
    MallocngIface (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) pl :=
  mutantMkMallocngGib2OnExit hpl sp0 i
    (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) phdrAddr phnum γ

private theorem roDataAtomLoaded_abs64_single {atom : ObjDataAtom} {pl : LinkPlacement}
    (tgt : TargetRef) (hsz : atom.size = 8 := by decide)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .abs64, target := tgt, addend := 0 } := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsToU64 (pl.atomAddr atom.id) .discarded (pl.resolveTarget tgt 0) := by
  unfold RODataAtomLoaded ptsToU64
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  unfold dataAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, beq_iff_eq] at hreal
  rcases hreal with ⟨⟨⟨hslen, _⟩, _⟩, hloop⟩
  rw [hsz] at hslen hloop
  unfold dataAtomRealizesBytes at hloop
  have htake : slice.take 8 = slice := List.take_of_length_le (by omega)
  simp only [hsz, show ¬(0 ≥ 8) by omega, ↓reduceIte, hrel, htake,
    Bool.and_eq_true, beq_iff_eq] at hloop
  rw [hloop.1.2]; exact Entails.rfl

private theorem roDataAtomLoaded_abs64_at {atom : ObjDataAtom} {pl : LinkPlacement}
    {addr : BitVec 64} (hatom : pl.atomAddr atom.id = addr)
    (tgt : TargetRef) (hsz : atom.size = 8 := by decide)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .abs64, target := tgt, addend := 0 } := by decide) :
    RODataAtomLoaded atom pl ⊢ ptsToU64 addr .discarded (pl.resolveTarget tgt 0) :=
  hatom ▸ roDataAtomLoaded_abs64_single tgt hsz hrel

private theorem mutant_init_fini_arrays_of_rodata {pl : LinkPlacement} {entryAddr : BitVec 64}
    (hpl : MutantCliStartupPlacement pl entryAddr) :
    let fn0 := pl.atomAddr init_have_lse_atomicsAtom.id
    let fn1 := pl.atomAddr do_initAtom.id
    let fn2 := pl.symAddr "__init_cpu_features"
    let fnFini0 := pl.atomAddr do_finiAtom.id
    (RODataAtomLoaded s_00090Atom pl ∗ RODataAtomLoaded crtbegin_initAtom pl ∗
      RODataAtomLoaded cb_aarch64_cpu_features_init_array_s8Atom pl ∗
      RODataAtomLoaded crtbegin_finiAtom pl) ⊢
      ptsTo (pl.symAddr "__init_array_start") .discarded
        (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) ∗
      ptsToU64 (pl.symAddr "__fini_array_start") .discarded fnFini0 := by
  intro fn0 fn1 fn2 fnFini0
  have h0 : RODataAtomLoaded s_00090Atom pl ⊢
      ptsToU64 (pl.symAddr "__init_array_start") .discarded fn0 := by
    simpa [LinkPlacement.targetBase] using
      roDataAtomLoaded_abs64_at hpl.init_arr0 (.atom init_have_lse_atomicsAtom.id 0)
  have h1 : RODataAtomLoaded crtbegin_initAtom pl ⊢
      ptsToU64 (pl.symAddr "__init_array_start" + 8#64) .discarded fn1 := by
    simpa [LinkPlacement.targetBase] using
      roDataAtomLoaded_abs64_at hpl.init_arr1 (.atom do_initAtom.id 0)
  have h2 : RODataAtomLoaded cb_aarch64_cpu_features_init_array_s8Atom pl ⊢
      ptsToU64 (pl.symAddr "__init_array_start" + 16#64) .discarded fn2 := by
    simpa [LinkPlacement.targetBase] using
      roDataAtomLoaded_abs64_at hpl.init_arr2 (.sym "__init_cpu_features" false)
  have hf : RODataAtomLoaded crtbegin_finiAtom pl ⊢
      ptsToU64 (pl.symAddr "__fini_array_start") .discarded fnFini0 := by
    simpa [LinkPlacement.targetBase] using
      roDataAtomLoaded_abs64_at hpl.fini_arr0 (.atom do_finiAtom.id 0)
  refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 (sepConj_mono h2 hf))) ?_
  have hmerge : (ptsToU64 (pl.symAddr "__init_array_start") .discarded fn0 ∗
      ptsToU64 (pl.symAddr "__init_array_start" + 8#64) .discarded fn1 ∗
      ptsToU64 (pl.symAddr "__init_array_start" + 16#64) .discarded fn2) ⊢
      ptsTo (pl.symAddr "__init_array_start") .discarded
        (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) := by
    unfold ptsToU64
    rw [AtomSep.ptsTo_append (by change 16 + 8 ≤ 2 ^ 64; decide),
        AtomSep.ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
        show BitVec.ofNat 64 (leBytes64 fn0 ++ leBytes64 fn1).length = 16#64 from rfl,
        show BitVec.ofNat 64 (leBytes64 fn0).length = 8#64 from rfl]
    sep_cancel
  exact Entails.trans (by sep_cancel) (sepConj_mono_left _ hmerge)

/-- `LibsignalCliCoreLoaded` minus `CryptoLoadedCtx` (which contains `SampleNTT` entry points
stripped under `StripExecAvoid`) and `CliLoadedCtx` (which contains `mainAtom`, mutated by
`Bug17`, and is unused by CRT startup/exit). -/
@[expose] def MutantStartupCoreLoaded (pl : LinkPlacement)
    (phdrAddr tdataVaddr : BitVec 64)
    (phdrBytes tdataBytes : List (BitVec 8)) : SepProp :=
  ptsTo phdrAddr .discarded phdrBytes ∗
  ptsTo tdataVaddr .discarded tdataBytes ∗
  CodeAtomLoaded startAtom pl ∗
  CodeAtomLoaded start_cAtom pl ∗
  GotSlotFrozen pl (.sym "_init" true) ∗
  GotSlotFrozen pl (.sym "_fini" true) ∗
  GotSlotFrozen pl (.sym "main" false) ∗
  CodeAtomLoaded libc_start_mainAtom pl ∗
  CodeAtomLoaded libc_start_main_stage2Atom pl ∗
  CodeAtomLoaded libc_start_initAtom pl ∗
  crtInitCtx pl ∗
  GotSlotFrozen pl (.sym "__init_array_start" true) ∗
  GotSlotFrozen pl (.sym "__init_array_end" true) ∗
  RODataAtomLoaded s_00090Atom pl ∗
  RODataAtomLoaded crtbegin_initAtom pl ∗
  RODataAtomLoaded cb_aarch64_cpu_features_init_array_s8Atom pl ∗
  CodeAtomLoaded exit_exitAtom pl ∗
  CodeAtomLoaded funcs_on_exitAtom pl ∗
  CodeAtomLoaded exitAtom pl ∗
  CodeAtomLoaded libc_exit_finiAtom pl ∗
  crtFiniCtx pl ∗
  GotSlotFrozen pl (.sym "__fini_array_end" true) ∗
  GotSlotFrozen pl (.sym "__fini_array_start" true) ∗
  RODataAtomLoaded crtbegin_finiAtom pl ∗
  CodeAtomLoaded stdio_exitAtom pl ∗
  CodeAtomLoaded close_fileAtom pl ∗
  CodeAtomLoaded ofl_lockAtom pl ∗
  initLibcRustCtx pl ∗
  doInitCtx pl ∗
  doFiniCtx pl ∗
  MuslAllocDepsCtx pl ∗
  CodeAtomLoaded readAtom pl ∗
  CodeAtomLoaded writeAtom pl ∗
  CodeAtomLoaded memmoveAtom pl ∗
  CodeAtomLoaded getauxvalAtom pl ∗
  CodeAtomLoaded syscallAtom pl ∗
  MallocngLoadedAtoms pl ∗
  RuntimeLoadedCtx pl

instance instSepPersistentMutantStartupCoreLoaded (pl : LinkPlacement)
    (phdrAddr tdataVaddr : BitVec 64)
    (phdrBytes tdataBytes : List (BitVec 8)) :
    SepPersistent (MutantStartupCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes) := by
  unfold MutantStartupCoreLoaded
  infer_instance

theorem libsignalCliCoreLoaded_to_mutantStartupCoreLoaded {pl : LinkPlacement}
    {phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)} :
    LibsignalCliCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ⊢
      MutantStartupCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes := by
  unfold LibsignalCliCoreLoaded MutantStartupCoreLoaded
  sep_cancel

private theorem coreLoaded_to_muslStartCtx {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phdrBytes tdataBytes : List (BitVec 8)}
    (hpl : MutantCliStartupPlacement pl entryAddr) :
    let fn0 := pl.atomAddr init_have_lse_atomicsAtom.id
    let fn1 := pl.atomAddr do_initAtom.id
    let fn2 := pl.symAddr "__init_cpu_features"
    let fnFini0 := pl.atomAddr do_finiAtom.id
    MutantStartupCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes ⊢
      muslRustStartCtx pl fn0 fn1 fn2 fnFini0 ∗ initLibcRustCtx pl ∗ doInitCtx pl ∗
      doFiniCtx pl ∗ CodeAtomLoaded getauxvalAtom pl ∗ MallocngLoadedAtoms pl ∗
      RuntimeLoadedCtx pl := by
  intro fn0 fn1 fn2 fnFini0
  let L := MutantStartupCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes
  have hdup : L ⊢ L ∗ L := by rw [← pers_dup L]; exact Entails.rfl
  have harr : L ⊢
      ptsTo (pl.symAddr "__init_array_start") .discarded
        (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) ∗
      ptsToU64 (pl.symAddr "__fini_array_start") .discarded fnFini0 :=
    Entails.trans (by dsimp only [L]; unfold MutantStartupCoreLoaded; sep_cancel)
      (mutant_init_fini_arrays_of_rodata hpl)
  refine Entails.trans hdup (Entails.trans (sepConj_mono_right L harr) ?_)
  dsimp only [L]
  unfold MutantStartupCoreLoaded muslRustStartCtx VerifiedLibraries.MuslRust.startCRustCtx
    VerifiedLibraries.MuslRust.libcStartMainRustCtx
    VerifiedLibraries.MuslRust.libcStartInitRustCtx
    VerifiedLibraries.MuslRust.libcExitFiniRustCtx
  sep_cancel

private theorem cliWritableInit_to_coins_and_maxLog {pl : LinkPlacement}
    (hpl : CliAllPlacement pl) :
    CliWritableInit pl ⊢ |==> (CoinsGlobalsOwn pl 1#64 0 ∗ MaxLogOffCtx pl) := by
  unfold CliWritableInit MaxLogOffCtx
  have hlog0 : BssDataAtomInit rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom pl ⊢
      |==> ptsToU64 (pl.symAddr maxLogLevelFilterSym) .discarded 0#64 := by
    rw [hpl.sym_max_log_filter]; unfold BssDataAtomInit ptsToU64
    rw [show List.replicate rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom.size
      (0#8 : BitVec 8) = leBytes64 0#64 by decide]
    exact ptsTo_persist _ _ _
  refine Entails.trans (by sep_cancel : _ ⊢
      BssDataAtomInit rNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTERAtom pl ∗
        (RWDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4NEXT_0Atom pl ∗
          BssDataAtomInit rNvNtCs1I412x8Eqqt_13libsignal_cli5coins4LEFT_0Atom pl)) ?_
  exact Entails.trans (sepConj_mono hlog0 (coinsGlobals_of_writableInit pl))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))

private theorem cryptoWritableInit_to_storageInvs {pl : LinkPlacement}
    (hpl : CliAllPlacement pl) :
    CryptoWritableInit pl ⊢
      AesHwStorageInv pl ∗ Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl := by
  unfold CryptoWritableInit
  exact sepConj_mono (AesHwStorageInv_init hpl.sym_aes_storage)
    (sepConj_mono (Sha256HwStorageInv_init pl) (Sha512HwStorageInv_init pl))

private theorem processRunsTo_mono {prog : Program} {s0 : State}
    {p1 p2 : ProcessOutcome → Prop} (hp : ∀ out, p1 out → p2 out)
    (h : ProcessRunsTo prog s0 p1) : ProcessRunsTo prog s0 p2 := by
  unfold ProcessRunsTo AsmCore.Process.ProcessRunsTo at h ⊢
  dsimp only [Arm64.Process.arm64Machine] at h ⊢
  generalize ([] : List Effect) = tr at h ⊢
  induction h with
  | here hd =>
    exact .here (hd.imp (fun ⟨out, hterm, hp1, htr⟩ => ⟨out, hterm, hp out hp1, htr⟩) id)
  | step hrun hprog _ ih =>
    exact .step hrun hprog ih

/-- Diverging/aborting `main` step obligation for an arbitrary `onExit : ProcessOutcome → Prop`
(used when `main` aborts directly via `panic!`/`abort` rather than returning to `.fini_array`). -/
@[expose] def CliMainStepAbortAt (vg : VaGranularity) (pl : LinkPlacement)
    (ExtraLoaded : SepProp) (sp0 : BitVec 64) (i : Inputs) (onExit : ProcessOutcome → Prop)
    (mkM : GName → MallocngIface onExit pl)
    (phdrAddr entryAddr : BitVec 64) (phnum : Nat) (tdataBytes : List (BitVec 8)) : Prop :=
  let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
  let entries0 := (initFsState (cliProcessInputs i)).entries
  ∀ (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64), featWord ≠ 0#64 →
    let m := mkM γ
    let mainCtx := CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    let abortEnv := CliAbortEnv pl tp tdataBytes
    ∃ (innerSpec : AbiSpec) (needAbort : Bool) (R_keep : SepProp),
      innerSpec.FrameX30 ∧ innerSpec.stackNeed ≤ 6283264 ∧
      AbiCallOk onExit (pl.symAddr cliMainSym) mainCtx innerSpec ∧
      (∀ rb_in : MachineRegs,
        rb_in.x0 = BitVec.ofNat 64 ((transparentArgvPairs (cliInputs0 i)).length + 1) →
        rb_in.x1 = execveArgvPtr sp0 →
        (CliMainSpatialPre pl m sp0 i entries0 vg.initSupply ∗
          (if needAbort then abortEnv else emp)) ⊢ innerSpec.pre rb_in ∗ R_keep) ∧
      (∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
        rb_in.x0 = BitVec.ofNat 64 ((transparentArgvPairs (cliInputs0 i)).length + 1) →
        rb_in.x1 = execveArgvPtr sp0 →
        (innerSpec.post rb_in rb_out ∗ R_keep ∗ (if needAbort then emp else abortEnv)) ⊢ ⌜False⌝)

abbrev CliMainStepGenAt (vg : VaGranularity) (pl : LinkPlacement)
    (ExtraLoaded : SepProp) (sp0 : BitVec 64) (i : Inputs) (onExit : ProcessOutcome → Prop)
    (mkM : GName → MallocngIface onExit pl) (phdrAddr entryAddr : BitVec 64) (phnum : Nat)
    (tdataBytes : List (BitVec 8)) (outerPost : MachineRegs → SepProp) : Prop :=
  let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
  let entries0 := (initFsState (cliProcessInputs i)).entries
  ∀ (γ : GName) (lseFlag : BitVec 8) (featWord : BitVec 64), featWord ≠ 0#64 →
    let m := mkM γ
    let mainCtx := CliMainStartupCtx m ExtraLoaded sp0 i phdrAddr entryAddr tp phnum lseFlag featWord
    let abortEnv := CliAbortEnv pl tp tdataBytes
    ∃ (innerSpec : AbiSpec) (needAbort : Bool) (R_keep : SepProp),
      innerSpec.stackNeed ≤ 6283264 ∧
      AbiCallOk onExit (pl.symAddr cliMainSym) mainCtx innerSpec ∧
      (∀ rb_in : MachineRegs,
        rb_in.x0 = BitVec.ofNat 64 ((transparentArgvPairs (cliInputs0 i)).length + 1) →
        rb_in.x1 = execveArgvPtr sp0 →
        (CliMainSpatialPre pl m sp0 i entries0 vg.initSupply ∗
          (if needAbort then abortEnv else emp)) ⊢ innerSpec.pre rb_in ∗ R_keep) ∧
      (∀ rb_in rb_out : MachineRegs, CalleeSavedPreserved rb_in rb_out →
        rb_in.x0 = BitVec.ofNat 64 ((transparentArgvPairs (cliInputs0 i)).length + 1) →
        rb_in.x1 = execveArgvPtr sp0 →
        (innerSpec.post rb_in rb_out ∗ R_keep ∗ (if needAbort then emp else abortEnv)) ⊢
          outerPost rb_out)

private theorem mutant_outer_main_ok (vg : VaGranularity) {i : Inputs}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp0 entryAddr phdrAddr : BitVec 64} {phnum : Nat}
    {tdataBytes : List (BitVec 8)} {LoadedCtx ExtraCtx stage2Ctx mallocPre mainNonHeap abortCore : SepProp}
    {outerPost : MachineRegs → SepProp}
    [SepPersistent LoadedCtx] [SepPersistent ExtraCtx] [SepPersistent stage2Ctx]
    (mkM : GName → MallocngIface onExit pl) (lseVal : BitVec 8)
    (hmk_ctx : ∀ γ, stage2Ctx ⊢
      (mkM γ).Ctx ∗ LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 (cliInputs0 i)) ∗
      (LoadedCtx ∗ ExtraCtx) ∗ MaxLogOffCtx pl ∗
      CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs (cliInputs0 i)) ∗
      TransparentExecveStackLayout sp0 (cliInputs0 i) phdrAddr 56 phnum entryAddr)
    (hmk_init : mallocPre ⊢ |==> ∃ₛ γ : GName, (mkM γ).HeapCore (2 ^ 30) vg.initSupply)
    (hnonHeap : ∀ m : MallocngIface onExit pl, (m.Heap (2 ^ 30) vg.initSupply ∗ mainNonHeap) ⊢
      CliMainSpatialPre pl m sp0 i (initFsState (cliProcessInputs i)).entries vg.initSupply)
    (habort :
      let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
      (ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
        tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32) ∗ abortCore ⊢
        (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32) ∗
        CliAbortEnv pl tp tdataBytes)
    (hmain_gen : CliMainStepGenAt vg pl (LoadedCtx ∗ ExtraCtx) sp0 i onExit mkM
      phdrAddr entryAddr phnum tdataBytes outerPost) :
    let inputs := cliInputs0 i
    let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    let tlsTail := ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
      tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32
    let envSlot := ptsToU64 (pl.symAddr "__environ") .full (AtomSep.Process.execveEnvpPtr sp0 inputs)
    let P3 := ErrnoOwn ∗ ptsToU8 (pl.atomAddr aarch64_have_lse_atomicsAtom.id) .full lseVal ∗
      (∃ₛ featWord : BitVec 64, ⌜featWord ≠ 0#64⌝ ∗
        ptsToU64 (pl.atomAddr aarch64_cpu_featuresAtom.id) .full featWord) ∗ envSlot ∗ tlsTail
    AbiCallOk onExit (pl.symAddr "main") stage2Ctx
      { stackNeed := 6283264
        pre := fun rb =>
          ⌜rb.x0 = BitVec.ofNat 64 ((transparentArgvPairs inputs).length + 1) ∧
            rb.x1 = execveArgvPtr sp0⌝ ∗
          P3 ∗ mallocPre ∗ mainNonHeap ∗ abortCore
        post := fun _ rbOut => outerPost rbOut } := by
  let inputs := cliInputs0 i
  let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
  let lseP := pl.atomAddr aarch64_have_lse_atomicsAtom.id
  let featP := pl.atomAddr aarch64_cpu_featuresAtom.id
  let tlsTail := ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32
  let envSlot := ptsToU64 (pl.symAddr "__environ") .full (AtomSep.Process.execveEnvpPtr sp0 inputs)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only
  refine Reaches.mono_pre (P' :=
      ⌜rb0.x0 = BitVec.ofNat 64 ((transparentArgvPairs inputs).length + 1) ∧
        rb0.x1 = execveArgvPtr sp0⌝ ∗
      (stage2Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗ ErrnoOwn ∗
        ptsToU8 lseP .full lseVal ∗
        (∃ₛ featWord : BitVec 64, ⌜featWord ≠ 0#64⌝ ∗ ptsToU64 featP .full featWord) ∗
        envSlot ∗ tlsTail ∗ mallocPre ∗ mainNonHeap ∗ abortCore))
    (by dsimp only [lseP, featP, envSlot, tlsTail]; sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  let callKeep := stage2Ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗ ErrnoOwn ∗
    tlsTail ∗ mainNonHeap ∗ abortCore
  refine Reaches.mono_pre (P' := ∃ₛ featWord : BitVec 64, ⌜featWord ≠ 0#64⌝ ∗
      ((mallocPre ∗ ptsToU8 lseP .full lseVal ∗ ptsToU64 featP .full featWord ∗ envSlot) ∗ callKeep))
    (by
      dsimp only [callKeep, lseP, featP, envSlot, tlsTail]
      simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
      exact sepExists_mono fun _ => by sep_perm)
    (Reaches.exists_left fun featWord => Reaches.pure_left fun hfeat_nz => ?_)
  let envPers := ptsToU64 (pl.symAddr "__environ") .discarded (AtomSep.Process.execveEnvpPtr sp0 inputs)
  have hbupd_m :
      (mallocPre ∗ ptsToU8 lseP .full lseVal ∗ ptsToU64 featP .full featWord ∗ envSlot) ⊢
      |==> ∃ₛ γ : GName, (mkM γ).HeapCore (2 ^ 30) vg.initSupply ∗
        ptsToU8 lseP .discarded lseVal ∗ ptsToU64 featP .discarded featWord ∗ envPers := by
    refine Entails.trans (sepConj_mono hmk_init (sepConj_mono (ptsTo_persist _ _ _)
      (sepConj_mono (ptsTo_persist _ _ _) (ptsTo_persist _ _ _)))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (AtomSep.bupd_sepConj _ _)) ?_
    refine Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_)
    rw [AtomSep.sepExists_sepConj_left]; exact Entails.rfl
  refine Reaches.bupd_left
    (Entails.trans (sepConj_mono_left callKeep hbupd_m) (bupd_frame_r _ callKeep)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine Reaches.exists_left fun γ => ?_
  let m := mkM γ
  let abortEnv := CliAbortEnv pl tp tdataBytes
  obtain ⟨innerSpec, needAbort, R_keep, hneed, hinner_ok, hinner_pre, hinner_post⟩ :=
    hmain_gen γ lseVal featWord hfeat_nz
  have hcall := (AbiCallOk.frame (R_keep ∗ (if needAbort then emp else abortEnv)) hinner_ok)
    rb0 6283264 hsp0 hneed
  unfold cliMainSym at hcall
  have habort_split :
      abortEnv ⊢ (if needAbort then abortEnv else emp) ∗ (if needAbort then emp else abortEnv) := by
    cases needAbort <;> simp [sepConj_emp] <;> sep_perm
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [callKeep, AbiSpec.frame]
    refine Entails.trans (by sep_perm : _ ⊢
      (tlsTail ∗ abortCore) ∗ stage2Ctx ∗
      (ptsToU8 lseP .discarded lseVal ∗ ptsToU64 featP .discarded featWord ∗ envPers ∗
        regsOwn rb0 ∗ StackBelow rb0.sp 6283264) ∗
      (ErrnoOwn ∗ m.HeapCore (2 ^ 30) vg.initSupply) ∗ mainNonHeap) ?_
    rw [(m.heap_eq_errno_sep (2 ^ 30) vg.initSupply).symm]
    refine Entails.trans (sepConj_mono habort (sepConj_mono (hmk_ctx γ)
      (sepConj_mono_right _ (hnonHeap m)))) ?_
    refine Entails.trans (by
        dsimp only [CliMainStartupCtx, lseP, featP, envPers, inputs]
        sep_perm : _ ⊢
      CliMainStartupCtx m (LoadedCtx ∗ ExtraCtx) sp0 i phdrAddr entryAddr tp phnum lseVal featWord ∗
      regsOwn rb0 ∗ StackBelow rb0.sp 6283264 ∗
      (CliMainSpatialPre pl m sp0 i (initFsState (cliProcessInputs i)).entries vg.initSupply ∗ abortEnv)) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine Entails.trans (sepConj_mono_right _ habort_split) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (CliMainSpatialPre pl m sp0 i (initFsState (cliProcessInputs i)).entries vg.initSupply ∗
        (if needAbort then abortEnv else emp)) ∗ (if needAbort then emp else abortEnv)) ?_
    exact Entails.trans (sepConj_mono_left _ (hinner_pre rb0 hx0 hx1)) (by sep_perm)
  · intro pc'; dsimp only [AbiSpec.frame]
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs ?_)
    exact sepConj_mono_right _ (sepConj_mono_right _
      (Entails.trans (by sep_perm) (hinner_post rb0 rb' hcs hx0 hx1)))

/-- Core whole-process `_start → .init_array → main → .fini_array → exit` `ExecAt` bridge
polymorphic in `onExit : ProcessOutcome → Prop` and `outerPost`. -/
theorem cli_mutant_start_execAt_core (vg : VaGranularity) {elf : ElfImage}
    {i : Inputs} {s0 : State} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes finalOut : List (BitVec 8)}
    {finalEntries : FsPath → Option FsEntry} {LoadedCtx ExtraCtx WritableInit : SepProp}
    {outerPost : MachineRegs → SepProp}
    [SepPersistent LoadedCtx] [SepPersistent ExtraCtx]
    (hpl : MutantCliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hentry : elf.entry = entryAddr) (hphdr : elf.phdrVaddr = phdrAddr)
    (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hcarve : memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (LoadedCtx ∗ WritableInit))
    (hloaded_core : LoadedCtx ⊢
      MutantStartupCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ MutantStartupCliCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (mkM : GName → MallocngIface onExit pl)
    (hmk_ctx : ∀ γ, (MallocngLoadedAtoms pl ∗ MallocngLibcAuxvCtx (pl.symAddr "__libc")
      (execveAuxvPtr s0.sp (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 ∗
      MuslAllocDepsCtx pl) ⊢ (mkM γ).Ctx)
    (hmk_init : ((MallocngGlobalsInit pl ∗ brkOwn elf.brkStart elf.brkStart ∗
      physMem (2 ^ 30) ∗ vaSlotsAt vg vg.initSupply) ∗
      (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl)) ⊢
      |==> ∃ₛ γ : GName, (mkM γ).HeapCore (2 ^ 30) vg.initSupply)
    (hmain_gen : CliMainStepGenAt vg pl (LoadedCtx ∗ ExtraCtx) s0.sp i onExit mkM
      phdrAddr entryAddr phnum tdataBytes outerPost)
    (hpost_to_exit : ∀ rb_main : MachineRegs,
      outerPost rb_main ⊢
        ⌜∀ fs : FsState, fs.entries = finalEntries →
          onExit { exitCode := (rb_main.x0.truncate 32).signExtend 64 &&& 255#64,
                   signal := none, stdout := finalOut, stderr := [], fs := fs }⌝ ∗
        stdoutStream finalOut ∗ stderrStream [] ∗ fsEntries .full finalEntries) :
    (fullStateWorldAt vg s0 ∗ ExtraCtx) ⊢ ExecAt onExit elf.entry := by
  let inputs := cliInputs0 i; let sp0 := s0.sp
  let auxvPtr := execveAuxvPtr sp0 inputs
  let auxvPairs := transparentAuxvEntries inputs phdrAddr 56 phnum entryAddr
  let randPtr := transparentRandomAddr inputs; let rand16 := inputs.init.auxv.randomBytes
  let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
  let entries0 := (initFsState (cliProcessInputs i)).entries
  let lseVal := lseFlagOfHwcap (lookupAuxvFirst auxvPairs 16#64)
  let lseP := pl.atomAddr aarch64_have_lse_atomicsAtom.id
  let initP := pl.atomAddr initialized_3266Atom.id
  let featP := pl.atomAddr aarch64_cpu_featuresAtom.id
  let finP := pl.atomAddr finalized_3275Atom.id
  obtain ⟨_, hsp_init, _, hcap_raw⟩ := cli_loadState_sp_and_cap hbrk hascii hfit hload
  have hv0 := cliInputs0_valid hascii hfit
  have hauxv_props := transparent_auxv_props (phdrAddr := phdrAddr) (phent := 56)
    (phnum := phnum) (entryAddr := entryAddr) hv0
  dsimp only at hauxv_props; rw [← hsp_init] at hauxv_props
  rcases hauxv_props with ⟨hauxv_nz, hauxv_rand, _, _, _, hauxv_end, hrand_len, hrand_end⟩
  have hcarve' :
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗
          (MuslRustWritableInit pl ∗ MallocngGlobalsInit pl ∗ LibsignalCliRustStdWritable pl ∗
            (AesHwStorageInv pl ∗ Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl) ∗
            SpqrWritableInit pl ∗ (CoinsGlobalsOwn pl 1#64 0 ∗ MaxLogOffCtx pl))) := by
    refine Entails.trans hcarve (bupd_bind (Entails.trans (sepConj_mono_right LoadedCtx hwritable) ?_))
    unfold LibsignalCliStaticWritable
    refine Entails.trans (sepConj_mono_right LoadedCtx
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono (cryptoWritableInit_to_storageInvs hpl.cliAll)
          (sepConj_mono_right _ (cliWritableInit_to_coins_and_maxLog hpl.cliAll))))))) ?_
    let RestW := LoadedCtx ∗ MuslRustWritableInit pl ∗ MallocngGlobalsInit pl ∗
      LibsignalCliRustStdWritable pl ∗
      (AesHwStorageInv pl ∗ Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl) ∗ SpqrWritableInit pl
    refine Entails.trans (by dsimp only [RestW]; sep_perm :
      _ ⊢ (|==> (CoinsGlobalsOwn pl 1#64 0 ∗ MaxLogOffCtx pl)) ∗ RestW) ?_
    exact Entails.trans (bupd_frame_r _ RestW) (bupd_mono (by dsimp only [RestW]; sep_perm))
  have hworld := cli_world_init_at vg hcarve' hentry hphdr hphent hphnum hbrk hascii hfit hload
  refine ExecAt.bupd_left
    (Entails.trans (sepConj_mono_left ExtraCtx hworld) (bupd_frame_r _ ExtraCtx)) ?_
  let E := TransparentExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr
  have hauxv_enc := transparent_auxv_encode (sp := sp0) (phdrAddr := phdrAddr) (phent := 56)
    (phnum := phnum) (entryAddr := entryAddr) hv0
  have hrand_pts := transparent_random_ptsTo (sp := sp0) (inputs := inputs)
    (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr)
  have hargv_own := transparent_cliArgvCstrsOwn (sp := sp0) (phdrAddr := phdrAddr)
    (phnum := phnum) (entryAddr := entryAddr) hv0
  have hphdr_tdata :
      LoadedCtx ⊢ ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes :=
    Entails.trans hloaded_core (by unfold MutantStartupCoreLoaded; sep_cancel)
  have hmusl_loaded := Entails.trans hloaded_core (coreLoaded_to_muslStartCtx hpl)
  have hfdc_split :
      fdCredit (FsState.maxOpenFds - 3) = (fdCredit 1 ∗ fdCredit (FsState.maxOpenFds - 4)) := by
    conv => lhs; rw [show FsState.maxOpenFds - 3 = 1 + (FsState.maxOpenFds - 4) by decide]
    exact fdCredit_add 1 (FsState.maxOpenFds - 4)
  have hfeat_bss : BssDataAtomInit aarch64_cpu_featuresAtom pl = ptsToU64 featP .full 0#64 := by
    unfold BssDataAtomInit ptsToU64
    rw [show List.replicate aarch64_cpu_featuresAtom.size (0#8 : BitVec 8) =
      leBytes64 0#64 by decide]
  let fn0 := pl.atomAddr init_have_lse_atomicsAtom.id; let fn1 := pl.atomAddr do_initAtom.id
  let fn2 := pl.symAddr "__init_cpu_features"; let fnFini0 := pl.atomAddr do_finiAtom.id
  let crtCtx : SepProp :=
    muslRustStartCtx pl fn0 fn1 fn2 fnFini0 ∗ initLibcRustCtx pl ∗ doInitCtx pl ∗ doFiniCtx pl ∗
    CodeAtomLoaded getauxvalAtom pl ∗ MallocngLoadedAtoms pl ∗ RuntimeLoadedCtx pl ∗
    MutantStartupCliCtx pl ∗ LoadedCtx ∗ ExtraCtx ∗ MaxLogOffCtx pl ∗
    CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs inputs) ∗
    ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗ ptsTo randPtr .discarded rand16 ∗ E
  have : SepPersistent crtCtx := by dsimp only [crtCtx, E]; unfold MaxLogOffCtx; infer_instance
  let initArrGlobals : SepProp :=
    ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
    ptsToU8 lseP .full 0#8 ∗ ptsTo initP .full [0#8] ∗ ptsToU64 featP .full 0#64
  let abortCore : SepProp :=
    RWDataAtomInit rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONSAtom pl ∗
    BssDataAtomInit rNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNTAtom pl ∗
    PanicHookWritableInit pl ∗ BssDataAtomInit abort_lockAtom pl ∗
    sigActionsOwn (fun _ => {}) ∗ sigAltStackOwn {} ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗
    fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗ stderrStream []
  let mainNonHeap : SepProp :=
    CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs inputs) ∗
    CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream i.stdin ∗ AesHwStorageInv pl ∗ fdCredit 1 ∗
    fsEntries .full entries0 ∗ stdoutStream [] ∗ SpqrWritableInit pl ∗
    fdCredit (FsState.maxOpenFds - 4)
  let mallocPre : SepProp :=
    (MallocngGlobalsInit pl ∗ brkOwn elf.brkStart elf.brkStart ∗ physMem (2 ^ 30) ∗
      vaSlotsAt vg vg.initSupply) ∗
      (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl)
  let mainRest : SepProp := mallocPre ∗ mainNonHeap ∗ ptsTo finP .full [0#8] ∗ abortCore
  refine Entails.trans (Q :=
      crtCtx ∗ regsOwn (initMachineRegs sp0) ∗ E ∗
        StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        MuslRustStartupGlobalsInit pl ∗ tpidrOwn .full 0#64 ∗ initArrGlobals ∗ mainRest) ?_ ?_
  · have hL4 := Entails.trans
      (by rw [← pers_dup LoadedCtx, ← pers_dup LoadedCtx, ← pers_dup LoadedCtx]; exact Entails.rfl :
        LoadedCtx ⊢ LoadedCtx ∗ LoadedCtx ∗ LoadedCtx ∗ LoadedCtx)
      (sepConj_mono hmusl_loaded (sepConj_mono hphdr_tdata (sepConj_mono hloaded_cli Entails.rfl)))
    have hE7 : E ⊢ E ∗ E ∗ ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
        ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗ ptsTo randPtr .discarded rand16 ∗
        CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs inputs) ∗
        CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs inputs) := by
      have hd : E ⊢ E ∗ E ∗ E ∗ E ∗ E ∗ E ∗ E := by
        rw [← pers_dup E, ← pers_dup E, ← pers_dup E, ← pers_dup E, ← pers_dup E, ← pers_dup E]
        exact Entails.rfl
      exact Entails.trans hd (sepConj_mono_right E (sepConj_mono_right E
        (sepConj_mono hauxv_enc (sepConj_mono hauxv_enc
          (sepConj_mono hrand_pts (sepConj_mono hargv_own hargv_own))))))
    refine Entails.trans (by sep_perm : _ ⊢ LoadedCtx ∗ E ∗ _) ?_
    refine Entails.trans (sepConj_mono hL4 (sepConj_mono_left _ hE7)) ?_
    dsimp only [crtCtx, initArrGlobals, mainRest, mallocPre, mainNonHeap, abortCore, E,
      lseP, initP, featP, finP]
    unfold MuslRustWritableInit LibsignalCliRustStdWritable
    rw [hfdc_split, hfeat_bss,
      show BssDataAtomInit aarch64_have_lse_atomicsAtom pl = ptsToU8 lseP .full 0#8 from rfl,
      show BssDataAtomInit initialized_3266Atom pl = ptsTo initP .full [0#8] from rfl,
      show BssDataAtomInit finalized_3275Atom pl = ptsTo finP .full [0#8] from rfl]
    sep_cancel
  rw [hentry, hpl.entry_eq]
  refine Reaches.to_execAt (post := fun _ => ⌜False⌝) ?_ (fun _ => false_elim _)
  unfold MuslRustStartupGlobalsInit
  refine Reaches.mono_pre (Entails.trans (by sep_perm)
      (sepConj_mono_left _ (unpack_muslRustStdioGlobalsInit hpl.startup))) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine Reaches.exists_left fun fileBs => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun hunt => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    crtCtx ∗ regsOwn (initMachineRegs sp0) ∗ E ∗
      StackBelow sp0 (sp0.toNat - execveStackBaseNat inputs) ∗
      (ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        initLibcRustGlobalsInit pl ∗ tpidrOwn .full 0#64 ∗ initArrGlobals) ∗
      (mainRest ∗ StdioExitUntouchedGlobals pl .full .full .full .full .full
        (pl.atomAddr stderr_FILEAtom.id) fileBs)) ?_
  let postCtx := LibcPostInitCtx (pl.symAddr "__libc") auxvPtr
  let stage2Ctx := crtCtx ∗ postCtx
  let auxCalleeCtx := CodeAtomLoaded getauxvalAtom pl ∗ CodeAtomLoaded errno_locationAtom pl
  have hgetauxval := getauxval_sym_ok (onExit := onExit) auxvPtr .discarded .discarded auxvPairs
    hpl.sym_getauxval hpl.cliAll.sym_errno_alias hpl.ven_getauxval_errno
  have hfn0_ok := AbiCallOk.mono_ctx (ctx' := stage2Ctx)
    (by dsimp only [stage2Ctx, crtCtx, auxCalleeCtx]; unfold MutantStartupCliCtx MuslAllocDepsCtx; sep_cancel)
    (init_have_lse_atomics_atom_ok onExit pl auxCalleeCtx (pl.symAddr "__libc") auxvPtr
      .discarded .discarded auxvPairs 0#8 hgetauxval hpl.cliAll.ven_lse_aux)
  have hfn1_ok := AbiCallOk.mono_ctx (ctx' := stage2Ctx)
    (by dsimp only [stage2Ctx, crtCtx]; sep_cancel) (do_init_atom_ok onExit pl hpl.reg_frame_zero)
  have hfn2_ok := AbiCallOk.mono_ctx (ctx' := stage2Ctx)
    (by dsimp only [stage2Ctx, crtCtx, auxCalleeCtx]; unfold MutantStartupCliCtx MuslAllocDepsCtx; sep_cancel)
    (init_cpu_features_sym_ok auxCalleeCtx (pl.symAddr "__libc") auxvPtr .discarded .discarded
      auxvPairs 0#64 hpl.cliAll.sym_init_cpu_features hgetauxval
      hpl.cliAll.ven_cpu_aux1 hpl.cliAll.ven_cpu_aux2 hpl.cliAll.ven_cpu_ctor)
  have hfini_ok := AbiCallOk.mono_ctx (ctx' := stage2Ctx)
    (by dsimp only [stage2Ctx, crtCtx]; sep_cancel)
    (do_fini_atom_ok onExit pl hpl.cxa_fin_zero hpl.dereg_frame_zero)
  have hlock_ok := AbiCallOk.mono_ctx (ctx' := stage2Ctx)
    (by dsimp only [stage2Ctx, crtCtx]; unfold MutantStartupCliCtx MuslAllocDepsCtx; sep_cancel)
    (lock_sym_ok (onExit := onExit) .discarded hpl.cliAll.sym_lock)
  let tlsTail := ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32
  let envSlot := ptsToU64 (pl.symAddr "__environ") .full (AtomSep.Process.execveEnvpPtr sp0 inputs)
  let auxShared := ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
    ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗ ErrnoOwn
  let P0 := auxShared ∗ ptsToU8 lseP .full 0#8 ∗ ptsTo initP .full [0#8] ∗ ptsToU64 featP .full 0#64 ∗ envSlot ∗ tlsTail
  let P1 := auxShared ∗ ptsToU8 lseP .full lseVal ∗ ptsTo initP .full [0#8] ∗ ptsToU64 featP .full 0#64 ∗ envSlot ∗ tlsTail
  let P2 := auxShared ∗ ptsToU8 lseP .full lseVal ∗ ptsToU64 featP .full 0#64 ∗ envSlot ∗ tlsTail
  let P3 := ErrnoOwn ∗ ptsToU8 lseP .full lseVal ∗
    (∃ₛ featWord : BitVec 64, ⌜featWord ≠ 0#64⌝ ∗ ptsToU64 featP .full featWord) ∗ envSlot ∗ tlsTail
  let hk : MuslRustStage2Hooks onExit pl stage2Ctx :=
    { fn0 := fn0, fn1 := fn1, fn2 := fn2, fnFini0 := fnFini0, sInit := 112, sFini := 0
      spec0 := initHaveLseAtomicsSpec lseP (pl.symAddr "__libc") auxvPtr .discarded .discarded auxvPairs 0#8
      spec1 := doInitSpec pl
      spec2 := initCpuFeaturesSpec featP (pl.symAddr "__libc") auxvPtr .discarded .discarded auxvPairs 0#64
      specFini0 := doFiniSpec pl
      P0 := P0, P1 := P1, P2 := P2, P3 := P3
      R0 := ptsTo initP .full [0#8] ∗ ptsToU64 featP .full 0#64 ∗ envSlot ∗ tlsTail
      R1 := auxShared ∗ ptsToU8 lseP .full lseVal ∗ ptsToU64 featP .full 0#64 ∗ envSlot ∗ tlsTail
      R2 := ptsToU8 lseP .full lseVal ∗ envSlot ∗ tlsTail
      QFini0 := ptsTo finP .full [0#8], QFini1 := ptsTo finP .full [1#8], RFini0 := emp
      dqOfl := .full, dqStdin := .full, dqStdout := .full, dqStderr := .full, dqFile := .full
      fPtr := pl.atomAddr stderr_FILEAtom.id, fileBs := fileBs
      outBytes := finalOut, errBytes := [], dqFs := .full, entries := finalEntries
      hs0 := by dsimp only [initHaveLseAtomicsSpec]; decide
      hs1 := by dsimp only [doInitSpec]; decide
      hs2 := by dsimp only [initCpuFeaturesSpec]; decide
      hx30_0 := initHaveLseAtomicsSpec_frameX30 _ _ _ _ _ _ _
      hx30_1 := doInitSpec_frameX30 pl, hx30_2 := initCpuFeaturesSpec_frameX30 _ _ _ _ _ _ _
      hfn0 := hfn0_ok, hfn1 := hfn1_ok, hfn2 := hfn2_ok
      hpre0 := fun _ => by
        dsimp only [P0, auxShared, initHaveLseAtomicsSpec]; conv => rhs; rw [sepConj_assoc]
        exact pure_sepConj_intro_left ⟨hauxv_nz, hauxv_end⟩ (by sep_perm)
      hpost0 := fun _ _ _ => by dsimp only [P1, auxShared, initHaveLseAtomicsSpec, lseVal]; sep_perm
      hpre1 := fun _ => by dsimp only [P1, doInitSpec]; sep_perm
      hpost1 := fun _ _ _ => by dsimp only [P2, auxShared, doInitSpec]; sep_cancel
      hpre2 := fun _ => by
        dsimp only [P2, auxShared, initCpuFeaturesSpec]; conv => rhs; rw [sepConj_assoc]
        exact pure_sepConj_intro_left ⟨hauxv_nz, hauxv_end⟩ (by sep_perm)
      hpost2 := fun _ _ _ => by dsimp only [P3, initCpuFeaturesSpec]; sep_cancel
      hsFini := by dsimp only [doFiniSpec]; decide
      hx30_fini := doFiniSpec_frameX30 pl, hfnFini0 := hfini_ok
      hpreFini0 := fun _ => by dsimp only [doFiniSpec]; sep_frame
      hpostFini0 := fun _ _ _ => by dsimp only [doFiniSpec]; sep_cancel
      hf_ne := hpl.startup.stderr_file_ne_zero, huntouched := hunt, hlock := hlock_ok }
  let outerMainSpec : AbiSpec :=
    { stackNeed := 6283264
      pre := fun rb =>
        ⌜rb.x0 = BitVec.ofNat 64 ((transparentArgvPairs inputs).length + 1) ∧
          rb.x1 = execveArgvPtr sp0⌝ ∗ P3 ∗ mallocPre ∗ mainNonHeap ∗ abortCore
      post := fun _ rbOut => outerPost rbOut }
  have houter_ok : AbiCallOk onExit (pl.symAddr "main") stage2Ctx outerMainSpec :=
    mutant_outer_main_ok vg mkM lseVal
      (fun γ => by
        have hdup_p : postCtx ⊢ postCtx ∗ postCtx := by rw [← pers_dup postCtx]; exact Entails.rfl
        have hm_in : (MallocngLoadedAtoms pl ∗ (postCtx ∗
            ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
            ptsTo randPtr .discarded rand16) ∗ MutantStartupCliCtx pl) ⊢ (mkM γ).Ctx :=
          Entails.trans (sepConj_mono Entails.rfl (sepConj_mono
            (pure_sepConj_intro_left ⟨hauxv_nz, hauxv_rand, hauxv_end, hrand_len, hrand_end⟩ Entails.rfl)
            (by unfold MutantStartupCliCtx; sep_cancel))) (hmk_ctx γ)
        refine Entails.trans (by dsimp only [stage2Ctx, crtCtx]; sep_cancel : stage2Ctx ⊢
          postCtx ∗ (MallocngLoadedAtoms pl ∗ ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗
            ptsTo randPtr .discarded rand16 ∗ MutantStartupCliCtx pl) ∗
          ((LoadedCtx ∗ ExtraCtx) ∗ MaxLogOffCtx pl ∗
            CliArgvCstrsOwn (execveArgvPtr sp0 + 8#64) (transparentArgvPairs inputs) ∗ E)) ?_
        refine Entails.trans (sepConj_mono_left _ hdup_p) ?_
        refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hm_in) (by sep_perm)))
      hmk_init (fun m => by dsimp only [mainNonHeap, CliMainSpatialPre]; sep_perm)
      (by
        dsimp only [tlsTail, CliAbortEnv, abortCore]
        have h1 := pers_dup (tpidrOwn .discarded tp)
        have h2 := pers_dup (ptsToU32 (tp - 0xa8#64) .discarded 1#32)
        dsimp only [tp] at h1 h2; conv_lhs => rw [h1, h2]
        sep_perm)
      hmain_gen
  have hinit_libc_ok : AbiCallOk onExit (pl.symAddr "__init_libc") crtCtx
      ((initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        phdrBytes tdataBytes 0#64).frame initArrGlobals) := by
    have hmset := AbiCallOk.mono_ctx (ctx' := initLibcRustCtx pl)
      (by unfold initLibcRustCtx; sep_cancel) (memset_uninit_sym_ok (onExit := onExit) hpl.sym_memset)
    have hmcpy := AbiCallOk.mono_ctx (ctx' := initLibcRustCtx pl)
      (by unfold initLibcRustCtx; sep_cancel)
      (memcpy_sym_ok (onExit := onExit) .discarded (List.replicate 48 0#8) tdataBytes hpl.cliAll.hrm.sym_memcpy)
    exact AbiCallOk.mono_ctx (by dsimp only [crtCtx]; sep_cancel) (AbiCallOk.frame initArrGlobals
      (init_libc_with_tid_sym_ok sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        phdrBytes tdataBytes 0#64 hpl.startup.toMuslRustInitLibcPlacement hmset hmcpy))
  have hargc_eq : BitVec.ofNat 64 inputs.argv.length =
      BitVec.ofNat 64 ((transparentArgvPairs inputs).length + 1) := by
    rw [transparentArgvPairs_cliInputs0_length]
    simp [inputs, cliInputs0, cliProcessInputs, CryptoVerification.SignalSession.processInputs]
  exact muslRust_start_tid_reaches
    (postCtx := postCtx)
    (preInit := ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
      initLibcRustGlobalsInit pl ∗ tpidrOwn .full 0#64 ∗ initArrGlobals)
    (initLibcSpec := (initLibcTidSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
      phdrBytes tdataBytes 0#64).frame initArrGlobals)
    (mainSpec := outerMainSpec)
    (R := mainRest ∗ StdioExitUntouchedGlobals pl .full .full .full .full .full
      (pl.atomAddr stderr_FILEAtom.id) fileBs)
    (R_main := ptsTo finP .full [0#8] ∗
      StdioExitUntouchedGlobals pl .full .full .full .full .full
        (pl.atomAddr stderr_FILEAtom.id) fileBs)
    (R_exit := emp)
    hpl.startup.toMuslRustStartPlacement hk
    (by dsimp only [crtCtx]; sep_cancel)
    (by dsimp only [AbiSpec.frame, initLibcTidSpec, outerMainSpec, hk, stage2StackNeed,
      sp0, inputs] at hcap_raw ⊢; omega)
    hinit_libc_ok
    (fun rb_in _ hx0 hx1 => by
      dsimp only [AbiSpec.frame, initLibcTidSpec, initMachineRegs] at hx0 ⊢; rw [sepConj_assoc]
      exact pure_sepConj_intro_left
        ⟨hx0, hx1, htls.phnum_lt, htls.phdr_pos, htls.phdr_len, htls.phdr_bound,
          htls.tls_lt, htls.phdr6, htls.tls_iff, htls.tls_vaddr, htls.tls_filesz,
          htls.tls_memsz, htls.tls_align, htls.tdata_align, htls.tdata_bound, htls.tdata_len⟩
        (by sep_perm))
    (fun _ _ _ _ _ _ => by
      dsimp only [AbiSpec.frame, initLibcTidSpec, VerifiedLibraries.MuslRust.initLibcRustGlobalsPost,
        postCtx, hk, P0, auxShared, envSlot, tlsTail, initArrGlobals]
      have hdup_p : LibcPostInitCtx (pl.symAddr "__libc") auxvPtr ⊢
          LibcPostInitCtx (pl.symAddr "__libc") auxvPtr ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr := by
        conv => lhs; rw [pers_dup (LibcPostInitCtx (pl.symAddr "__libc") auxvPtr)]
        exact sepConj_mono_right _ (by unfold LibcPostInitCtx; sep_cancel)
      refine Entails.trans (by sep_cancel : _ ⊢ LibcPostInitCtx (pl.symAddr "__libc") auxvPtr ∗
        (ptsTo auxvPtr .discarded (encodeAuxvPairs auxvPairs) ∗ ErrnoOwn ∗
          ptsToU8 lseP .full 0#8 ∗ ptsTo initP .full [0#8] ∗ ptsToU64 featP .full 0#64 ∗
          ptsToU64 (pl.symAddr "__environ") .full (AtomSep.Process.execveEnvpPtr sp0 inputs) ∗
          ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
          tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) .discarded 1#32)) ?_
      exact Entails.trans (sepConj_mono_left _ hdup_p) (by sep_perm))
    libcPostInitCtx_need_locks_zero houter_ok ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    (fun rb_in _ hx0 hx1 _ => by
      dsimp only [outerMainSpec, mainRest, hk, initMachineRegs] at hx0 hx1 ⊢
      rw [hargc_eq] at hx0; conv => rhs; rw [sepConj_assoc]
      exact pure_sepConj_intro_left ⟨hx0, hx1⟩ (by sep_cancel))
    (fun _ rb_main _ _ _ _ _ => by
      dsimp only [outerMainSpec, MuslRustStage2Hooks.exitSpec, exitRustSpec, hk]
      exact Entails.trans (sepConj_mono_left _ (hpost_to_exit rb_main)) (by sep_perm))

/-- Whole-process `_start → .init_array → main → .fini_array → exit` `ExecAt` bridge
parametric only in `LibsignalCliCoreLoaded` + `MutantStartupCliCtx` + `LibsignalCliStaticWritable`. -/
theorem cli_mutant_start_execAt_of_mallocng (vg : VaGranularity) {elf : ElfImage}
    {i : Inputs} {s0 : State} {P : Outcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes finalOut : List (BitVec 8)}
    {finalEntries : FsPath → Option FsEntry} {LoadedCtx ExtraCtx WritableInit : SepProp}
    [SepPersistent LoadedCtx] [SepPersistent ExtraCtx]
    (hpl : MutantCliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hentry : elf.entry = entryAddr) (hphdr : elf.phdrVaddr = phdrAddr)
    (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hcarve : memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (LoadedCtx ∗ WritableInit))
    (hloaded_core : LoadedCtx ⊢
      LibsignalCliCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ MutantStartupCliCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (mkM : GName → MallocngIface (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) pl)
    (hmk_ctx : ∀ γ, (MallocngLoadedAtoms pl ∗ MallocngLibcAuxvCtx (pl.symAddr "__libc")
      (execveAuxvPtr s0.sp (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 ∗
      MuslAllocDepsCtx pl) ⊢ (mkM γ).Ctx)
    (hmk_init : ((MallocngGlobalsInit pl ∗ brkOwn elf.brkStart elf.brkStart ∗
      physMem (2 ^ 30) ∗ vaSlotsAt vg vg.initSupply) ∗
      (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl)) ⊢
      |==> ∃ₛ γ : GName, (mkM γ).HeapCore (2 ^ 30) vg.initSupply)
    (hmain : CliMainStepPlainAt vg pl (LoadedCtx ∗ ExtraCtx) s0.sp i P mkM
      phdrAddr entryAddr phnum tdataBytes finalOut finalEntries) :
    (fullStateWorldAt vg s0 ∗ ExtraCtx) ⊢
      ExecAt (fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out) elf.entry :=
  cli_mutant_start_execAt_core vg (finalOut := finalOut) (finalEntries := finalEntries)
    (outerPost := fun rbOut =>
      ∃ₛ code : Nat,
        ⌜code < 256 ∧ rbOut.x0 = BitVec.ofNat 64 code ∧
          P (.exited code finalOut
            (fsView { initFsState (cliProcessInputs i) with entries := finalEntries }))⌝ ∗
        stdoutStream finalOut ∗ stderrStream [] ∗ fsEntries .full finalEntries)
    hpl htls hentry hphdr hphent hphnum hbrk hascii hfit hload hcarve
    (Entails.trans hloaded_core libsignalCliCoreLoaded_to_mutantStartupCoreLoaded)
    hloaded_cli hwritable mkM hmk_ctx hmk_init
    (fun γ lse feat hnz =>
      let ⟨s, b, R, _, h1, h2, h3, h4⟩ := hmain γ lse feat hnz
      ⟨s, b, R, h1, h2, h3, h4⟩)
    (fun rb_main => by
      refine sepExists_elim fun code => ?_
      refine pure_sepConj_elim_left fun ⟨hcode, hx0_c, hP⟩ => ?_
      refine pure_sepConj_intro_left (fun fs hfs_ent => ?_) Entails.rfl
      refine ⟨.exited code finalOut (fsView fs), ?_, ?_⟩
      · rw [fsView_eq_of_entries_eq
          (fs2 := { initFsState (cliProcessInputs i) with entries := finalEntries }) hfs_ent]
        exact hP
      · rw [hx0_c]; exact outcomeMatchesProcess_exited_of_u8 hcode)

/-- Whole-process `_start → .init_array → main` `ExecAt` bridge for a diverging/aborting `main`
under an arbitrary `onExit : ProcessOutcome → Prop`. -/
theorem cli_mutant_start_execAt_abort (vg : VaGranularity) {elf : ElfImage}
    {i : Inputs} {s0 : State} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64} {phnum tlsIdx : Nat}
    {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx ExtraCtx WritableInit : SepProp}
    [SepPersistent LoadedCtx] [SepPersistent ExtraCtx]
    (hpl : MutantCliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hentry : elf.entry = entryAddr) (hphdr : elf.phdrVaddr = phdrAddr)
    (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hcarve : memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (LoadedCtx ∗ WritableInit))
    (hloaded_core : LoadedCtx ⊢
      MutantStartupCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ MutantStartupCliCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (mkM : GName → MallocngIface onExit pl)
    (hmk_ctx : ∀ γ, (MallocngLoadedAtoms pl ∗ MallocngLibcAuxvCtx (pl.symAddr "__libc")
      (execveAuxvPtr s0.sp (cliInputs0 i))
      (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
      (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 ∗
      MuslAllocDepsCtx pl) ⊢ (mkM γ).Ctx)
    (hmk_init : ((MallocngGlobalsInit pl ∗ brkOwn elf.brkStart elf.brkStart ∗
      physMem (2 ^ 30) ∗ vaSlotsAt vg vg.initSupply) ∗
      (Sha256HwStorageInv pl ∗ Sha512HwStorageInv pl)) ⊢
      |==> ∃ₛ γ : GName, (mkM γ).HeapCore (2 ^ 30) vg.initSupply)
    (hmain : CliMainStepAbortAt vg pl (LoadedCtx ∗ ExtraCtx) s0.sp i onExit mkM
      phdrAddr entryAddr phnum tdataBytes) :
    (fullStateWorldAt vg s0 ∗ ExtraCtx) ⊢ ExecAt onExit elf.entry :=
  cli_mutant_start_execAt_core vg (finalOut := [])
    (finalEntries := (initFsState (cliProcessInputs i)).entries)
    (outerPost := fun _ => ⌜False⌝)
    hpl htls hentry hphdr hphent hphnum hbrk hascii hfit hload hcarve
    hloaded_core
    hloaded_cli hwritable mkM hmk_ctx hmk_init
    (fun γ lse feat hnz =>
      let ⟨s, b, R, _, h1, h2, h3, h4⟩ := hmain γ lse feat hnz
      ⟨s, b, R, h1, h2, h3, h4⟩)
    (fun _ => AtomSep.pure_elim fun hf => False.elim hf)

/-- Unconditional (`0`-excuse) `.gib2` `cliRun elf i = some o` adequacy for mutant ELFs
via `MutantCliStartupPlacement` and `LibsignalCliCoreLoaded`. -/
theorem cli_mutant_runsTo_of_main_gib2 {elf : ElfImage} {i : Inputs} {o : Outcome}
    {pl : LinkPlacement} {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx : Nat} {phdrBytes tdataBytes finalOut : List (BitVec 8)}
    {finalEntries : FsPath → Option FsEntry} {LoadedCtx WritableInit : SepProp}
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
      LibsignalCliCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ MutantStartupCliCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hmain : ∀ s0, elf.loadState (cliProcessInputs i) = .ok s0 →
      CliMainStepPlainAt .gib2 pl (LoadedCtx ∗ emp) s0.sp i (· = o)
        (mutantMkMallocngGib2 hpl s0.sp i (· = o) phdrAddr phnum)
        phdrAddr entryAddr phnum tdataBytes finalOut finalEntries) :
    CliRunsTo elf i o ∧ cliRun elf i = some o := by
  obtain ⟨s0, hload⟩ := cli_loadState_ok hwf hbrk hascii hfit hdirs hfiles
  have hwf' := (cli_loadState_sp_and_cap hbrk hascii hfit hload).1
  obtain ⟨hb_min, hb_lim⟩ := brk_bounds_of_wellFormed hwf' hentry hpl.entry_ge_mmap_min hbrk
  let onExit := fun out => ∃ o', o' = o ∧ OutcomeMatchesProcess o' out
  let muslDeps := cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno
  have hexec : fullStateWorldAt .gib2 s0 ⊢ ExecAt onExit elf.entry := by
    rw [← sepConj_emp (fullStateWorldAt .gib2 s0)]
    exact cli_mutant_start_execAt_of_mallocng .gib2 hpl htls hentry hphdr hphent hphnum
      hbrk hascii hfit hload (hcarve s0 hload) hloaded_core hloaded_cli hwritable
      (mutantMkMallocngGib2 hpl s0.sp i (· = o) phdrAddr phnum)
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
          (by decide : 2 ^ 30 ≤ AtomSep.VaGranularity.gib2.slotBytes)
        refine Entails.trans (AtomSep.sepConj_mono_left (cliShaHwStorageInv pl) hinit) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ (cliShaHwStorageInv pl)) (AtomSep.bupd_mono ?_)
        rw [AtomSep.sepExists_sepConj_left]
        exact Entails.rfl)
      (hmain s0 hload)
  have htop : (cliProcessInputs i).init.stackTop.toNat ≤ USER_VA_LIMIT := by
    change ({ stackSize := 8388608, auxv := { hwcap := 0x2319fb#64 } } : ProcessInit).stackTop.toNat ≤
      USER_VA_LIMIT
    decide
  have hruns : CliRunsTo elf i o :=
    ⟨s0, hload, processRunsTo_mono (fun _ ⟨_, rfl, hm⟩ => hm)
      (elf_loadState_adequacy_at .gib2 htop rfl hload hexec)⟩
  exact ⟨hruns, cliRun_eq_some_of_runsTo hruns⟩

end BugInjection.Proofs.Computational.Tier1b.MutantStartup

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Runtime.Utf8Step
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunInit1
import LibsignalBinary.Proofs.Cli.MainRunInit2
import LibsignalBinary.Proofs.Cli.MainRunInit5
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Cli.MainRunKeygenPrelude
import LibsignalBinary.Proofs.Cli.MainRunKeygenLoopOpk
import LibsignalBinary.Proofs.Cli.MainRunKeygenLoopKyber
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli::run` `Call::Keygen` Top-Level Assembly (`Cli.MainRunKeygenTop`)

Composes `MainRunKeygenPrelude` (`C12`), `MainRunKeygenLoopOpk` (`C13`), and
`MainRunKeygenLoopKyber` (`C14`) by induction on `n - k` into `run_keygen_loop_at`,
`run_keygen_0220_at`, and the full `DeserHeap0` `AbiCallOk` contract `cli_run_keygen_deser_ok` (`C15`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunKeygenTop

open Arm64 (FsPath FsEntry normalizePath ancestorWalkErrno?)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails GName MachineRegs AbiSpec AbiCallOk Reaches ReachesAt
  CodeAtomLoaded regsOwn StackBelow fdCredit fsEntries emp ptsTo ptsToU64 ptsToUninit
  ptsTo_nil ptsToUninit_add bupd_intro ValidRelFilePath cStringOfBytes
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  ErrnoOwn memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngBlock MallocngHeapPAt_eq_errno_sep)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  memrchrSym memrchrSpec memrchrSpec_frameX16 memrchrSpec_frameX30 memrchr_sym_ok
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
)
open VerifiedLibraries.RustStd.Pure (findLastByte)
open LibsignalBinary.Proofs.Runtime.Defs (
  FromUtf8ResultOwn fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  openatCap
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Runtime.Utf8Step (from_utf8_sym_ok)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (Sha512HwStorageInv)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttDivBase (SampleNttExcuseCtxKeygen)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserPoolHeap DeserHeap0)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  DirOwn StoresState StoresOwn CliCallOwn CliRunResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.IoBase (readFileSym)
open LibsignalBinary.Proofs.Cli.IoDefs (
  readFileMissingSpec readFileMissingSpec_frameX16 readFileMissingSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.Io (read_file_missing_sym_ok)
open LibsignalBinary.Proofs.Cli.StoresDefs (DirValidRead)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (reaches_forget_ptsTo reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne shiftAtomPl_no_veneers
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx cliRunAtom
  cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_stores cliAllLoadedCtx_to_mainCore
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (addressFileBytes)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (pers_pair reaches_drop_ro)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RunSimdSaved runSimdSaved_refl runSimdSaved_step RunSavedRegs AbiRetPost
)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (
  sp_off_props hrm_to_cli_run extract_ro_pts_bnd hrm_ro_54
  reaches_forget_u64 reaches_forget_u32 reaches_forget_u64_2 reaches_forget_u64_3
  liftRunSymOk liftRunAtomOk reaches_enter_cliRunSub
)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (ptsToU64_eq_u32_pair)
open LibsignalBinary.Proofs.Cli.MainRunInit5 (reaches_exit_cliRunSub_bv)
open LibsignalBinary.Proofs.Cli.MainRun1 (
  cliRunSub0000Atom cliRunSub0000Atom_ok cliRunSub064cAtom cliRunSub064cAtom_ok
  run_finish_2c84
)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (CliKeygenPlacement CliKeygenLoadedCtx)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  PRELUDE_POOL_PHYS PRELUDE_POOL_SLOTS6400 ITER_POOL_PHYS ITER_POOL_SLOTS6400
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  CLI_RUN_KEYGEN_ENTRY_OFF CLI_RUN_KEYGEN_LOOP_HDR_OFF CLI_RUN_KEYGEN_LOOP_EXIT_OFF
  keygenCoinsOff keygenStoresFinal KeygenRunDeps KeygenEpilogueFrame KeygenLoopInv
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenPrelude (
  run_keygen_prelude_at run_keygen_epilogue_at
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenLoopOpk (run_keygen_loop_opk_at)
open LibsignalBinary.Proofs.Cli.MainRunKeygenLoopKyber (run_keygen_loop_kyber_at)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_54Atom
  rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom
  rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memrchrSpec_frameX16 memrchrSpec_frameX30
  readFileMissingSpec_frameX16 readFileMissingSpec_frameX30
  fromUtf8Spec_frameX16 fromUtf8Spec_frameX30

private def cliAddressEmptySpec (sretPtr strPtr : BitVec 64) : AbiSpec where
  stackNeed := 1200
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = strPtr ∧ rb.x2 = 0#64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 24

private #derive_abi_frames cliAddressEmptySpec

private theorem cli_address_empty_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr strPtr : BitVec 64)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id) ctx
      (cliAddressEmptySpec sretPtr strPtr) := by
  have hparse := cliAllLoadedCtx_to_parse hctx
  have hcode : ctx ⊢ CodeAtomLoaded rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom pl :=
    Entails.trans hparse (by unfold Cli.ParseDefs.CliParseLoadedCtx; sep_cancel)
  have hmr_ctx : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl :=
    Entails.trans hparse (by unfold Cli.ParseDefs.CliParseLoadedCtx; sep_cancel)
  have v40 := hpl.hrm.no_veneers rNvCs1I412x8Eqqt_13libsignal_cli7addressAtom.id 0x40
  have hmemrchr : AbiCallOk onExit (pl.symAddr memrchrSym) ctx (memrchrSpec strPtr .full []) :=
    AbiCallOk.mono_ctx hmr_ctx (memrchr_sym_ok strPtr .full [] hpl.sym_memrchr)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [cliAddressEmptySpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hsret32⟩
  subst hx0 hx1
  sym_stack_alloc 96
  sym_steps to 0x40
  rw [hx2]
  have hpure_mr : rb.x1 = rb.x1 ∧ (0#64 : BitVec 64) = BitVec.ofNat 64 ([] : List (BitVec 8)).length ∧
      rb.x1.toNat + ([] : List (BitVec 8)).length ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length < 2 ^ 64 :=
    ⟨rfl, rfl, by simp; exact Nat.le_of_lt rb.x1.isLt, by decide⟩
  rw [← AtomSep.sepConj_emp (ptsToUninit rb.x0 32), ← ptsTo_nil rb.x1 .full]
  sym_call hmemrchr
  sym_open_inv as ⟨hmr_post⟩
  have hfind : findLastByte [] (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 46#64))) = none := rfl
  rw [hfind] at hmr_post
  rw [ptsTo_nil rb.x1 .full, AtomSep.emp_sepConj]
  rw [ptsToUninit_add (addr := rb.x0) (m := 8) (n := 24) (by decide)]
  sym_steps; rw [hmr_post]; sym_steps
  sym_stack_free
  sym_ret

private def dirGetMissingEmptyDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 8432
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = namePtr ∧ rb.x3 = 7#64 ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ namePtr.toNat + 7 ≤ 2 ^ 64 ∧
      DirValidRead entries [] [] addressFileBytes ∧
      entries (normalizePath "address") = none ∧
      poolAllocPhys 7 ≤ remPhys ∧ poolAllocSlots6400 7 ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 48 ∗
    DirOwn (MallocngBlock γ) dirPtr 1#64 0 dqDir [] ∗
    ptsTo namePtr dqName addressFileBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ptsToU64 sretPtr .full resultOkNeg2Word ∗
    ptsToU64 (sretPtr + 8#64) .full 0#64 ∗
    ptsToU64 (sretPtr + 16#64) .full 1#64 ∗
    ptsToU64 (sretPtr + 24#64) .full 0#64 ∗
    ptsToUninit (sretPtr + 32#64) 16 ∗
    DirOwn (MallocngBlock γ) dirPtr 1#64 0 dqDir [] ∗
    ptsTo namePtr dqName addressFileBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7)

private #derive_abi_frames dirGetMissingEmptyDeserSpec

private theorem dir_get_missing_empty_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id) ctx
      (dirGetMissingEmptyDeserSpec γ pl sretPtr dirPtr namePtr dqDir dqName dqFs entries
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hstores := cliAllLoadedCtx_to_stores hctx
  have hcode : ctx ⊢ CodeAtomLoaded rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom pl :=
    Entails.trans hstores (by
      unfold Cli.StoresSpecs.CliStoresLoadedCtx Cli.StoresSpecs.CliStoresCodeCtxPart1
        Cli.StoresSpecs.CliStoresCodeCtxPart2 Cli.StoresSpecs.CliStoresCodeCtxPart3
      sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_parse hctx) (by unfold Cli.ParseDefs.CliParseLoadedCtx; sep_cancel)
  have hio_ctx : ctx ⊢ Cli.IoBase.IoLoadedCtx pl :=
    Entails.trans (cliAllLoadedCtx_to_mainCore hctx) (by unfold Cli.ExtDepsPlacement.CliMainCoreLoadedCtx; sep_cancel)
  have v_e0 := hpl.hrm.no_veneers rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id 0xe0
  have v_f0 := hpl.hrm.no_veneers rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id 0xf0
  have v_104 := hpl.hrm.no_veneers rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id 0x104
  have v_14c := hpl.hrm.no_veneers rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id 0x14c
  have v_1dc := hpl.hrm.no_veneers rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id 0x1dc
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.hrm.runtime hrt
  have halloc := deps.pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor 7 remPhys remSlots6400
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqName addressFileBytes) :=
    AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqName addressFileBytes hpl.hrm.sym_memcpy)
  have hread := read_file_missing_sym_ok (onExit := onExit) (pl := pl) (ctx := ctx)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [dirGetMissingEmptyDeserSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hsret48, hname7, hvalid, hentNone, hphys7, hslots7⟩
  subst hx0 hx1 hx2
  have hcstr : cStringOfBytes addressFileBytes = "address" := by decide
  have hvalid' : addressFileBytes.length < 4096 ∧ 0#8 ∉ addressFileBytes ∧
      ValidRelFilePath "address" ∧ ancestorWalkErrno? { entries := entries } "address" = none := by
    dsimp only [DirValidRead, Cli.StoresDefs.dirLookup, Cli.StoresDefs.dirEffectivePath] at hvalid
    simp only [List.isEmpty_nil, ↓reduceIte, hcstr] at hvalid
    exact ⟨hvalid.2.1, hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.2⟩
  sym_stack_alloc 112
  apply Reaches.assert_pure (φ := 8432 ≤ (rb.sp - 112#64).toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hspF_ge
  have hspF_al : (rb.sp - 112#64).toNat % 8 = 0 := by bv_omega
  have hspF_ne : rb.sp - 112#64 ≠ 0#64 := fun h0 => by
    rw [h0] at hspF_ge; simp at hspF_ge
  have hspF_bnd : (rb.sp - 112#64).toNat + 112 ≤ 2 ^ 64 := by bv_omega
  -- Open DirOwn on empty changed (precondition only)
  have hunfold_dir : DirOwn (MallocngBlock γ) rb.x1 1#64 0 dqDir [] ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜rb.x1.toNat + 40 ≤ 2 ^ 64 ∧ ([] : List (List (BitVec 8) × List (BitVec 8))).length ≤ cap ∧
         cap < 2 ^ 63 ∧ 48 * cap < 2 ^ 63 ∧
         bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧
         bufPtr.toNat + 48 * cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 rb.x1 dqDir (BitVec.ofNat 64 cap) ∗
        ptsToU64 (rb.x1 + 8#64) dqDir bufPtr ∗
        ptsToU64 (rb.x1 + 16#64) dqDir (BitVec.ofNat 64 ([] : List (List (BitVec 8) × List (BitVec 8))).length) ∗
        ptsToU64 (rb.x1 + 24#64) dqDir 1#64 ∗
        ptsToU64 (rb.x1 + 32#64) dqDir (BitVec.ofNat 64 0) ∗
        (if cap = 0 then emp
         else Cli.ExtDepsTypes.DirEntrySliceOwn (MallocngBlock γ) bufPtr dqDir [] ∗
           if dqDir = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * ([] : List (List (BitVec 8) × List (BitVec 8))).length)) (48 * (cap - ([] : List (List (BitVec 8) × List (BitVec 8))).length)) ∗
             MallocngBlock γ bufPtr (48 * cap) else emp) := by
    unfold DirOwn; exact Entails.rfl
  sep_rw [hunfold_dir]
  sym_open_inv as ⟨cap, bufPtr, hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩
  have hfold_dir : (ptsToU64 rb.x1 dqDir (BitVec.ofNat 64 cap) ∗
      ptsToU64 (rb.x1 + 8#64) dqDir bufPtr ∗
      ptsToU64 (rb.x1 + 16#64) dqDir (BitVec.ofNat 64 ([] : List (List (BitVec 8) × List (BitVec 8))).length) ∗
      ptsToU64 (rb.x1 + 24#64) dqDir 1#64 ∗
      ptsToU64 (rb.x1 + 32#64) dqDir (BitVec.ofNat 64 0) ∗
      (if cap = 0 then emp
       else Cli.ExtDepsTypes.DirEntrySliceOwn (MallocngBlock γ) bufPtr dqDir [] ∗
         if dqDir = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * ([] : List (List (BitVec 8) × List (BitVec 8))).length)) (48 * (cap - ([] : List (List (BitVec 8) × List (BitVec 8))).length)) ∗
           MallocngBlock γ bufPtr (48 * cap) else emp)) ⊢
      DirOwn (MallocngBlock γ) rb.x1 1#64 0 dqDir [] := by
    unfold DirOwn
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ cap)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ bufPtr)
    exact AtomSep.pure_sepConj_intro_left ⟨hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩ (by sep_cancel)
  sym_steps to 0xc8
  rw [hx3]
  sym_steps to 0xe0
  sym_call hshim
  sym_steps to 0xf0
  have h7_le : 1 ≤ (7 : Nat) ∧ (7 : Nat) ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
      (1 : Nat) ≤ 16 ∧ (1 : Nat) ≤ (7 : Nat) := by decide
  sym_call halloc
  sym_open_inv as ⟨hptrNe, _, hptrUva, hptrBnd⟩
  sym_bind_regs rbAlloc
  set effPtr := rbAlloc.x0
  have heffNe : effPtr ≠ 0#64 := hptrNe
  have heffBnd : effPtr.toNat + 7 ≤ 2 ^ 64 := by omega
  sym_branch hoom
  · exfalso; exact heffNe (by simpa using hoom)
  sym_steps to 0x104
  have hmc_pure : addressFileBytes.length = (7#64 : BitVec 64).toNat ∧
      effPtr.toNat + (7#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      rb.x2.toNat + (7#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    ⟨by decide, by simpa using heffBnd, by simpa using hname7⟩
  sym_call hmemcpy
  sym_steps to 0x14c
  have hsplit_errno : DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7) ⊢
      (ErrnoOwn ∗
        VerifiedLibraries.Mallocng.MallocngHeapCorePAt .gib2
          (LibsignalBinary.Proofs.Protocol.PoolAlloc5d.DeserPoolBPred gid0 ma0 m0 0 0
            (paFloor + (remPhys - poolAllocPhys 7)) (6400 * saFloor + (remSlots6400 - poolAllocSlots6400 7)))
          γ pl 0 0) :=
    Entails.of_eq (MallocngHeapPAt_eq_errno_sep .gib2 _ γ pl 0 0)
  sep_rw [hsplit_errno]
  have hrf_pure : (rb.sp - 112#64) ≠ 0#64 ∧ (rb.sp - 112#64).toNat % 8 = 0 ∧
      (rb.sp - 112#64).toNat + 24 ≤ 2 ^ 64 ∧
      addressFileBytes.length < 4096 ∧ 0#8 ∉ addressFileBytes ∧
      effPtr.toNat + addressFileBytes.length ≤ 2 ^ 64 ∧
      ValidRelFilePath (cStringOfBytes addressFileBytes) ∧
      entries (normalizePath (cStringOfBytes addressFileBytes)) = none ∧
      ancestorWalkErrno? { entries := entries } (cStringOfBytes addressFileBytes) = none := by
    rw [hcstr]
    exact ⟨hspF_ne, hspF_al, by omega, hvalid'.1, hvalid'.2.1, heffBnd, hvalid'.2.2.1, hentNone, hvalid'.2.2.2⟩
  obtain ⟨hrf1, hrf2, hrf3, hrf4, hrf5, hrf6, hrf7, hrf8, hrf9⟩ := hrf_pure
  sym_call (hread (rb.sp - 112#64) effPtr dqFs .full entries addressFileBytes hpl.io hio_ctx)
  have hrejoin : (ErrnoOwn ∗
      VerifiedLibraries.Mallocng.MallocngHeapCorePAt .gib2
        (LibsignalBinary.Proofs.Protocol.PoolAlloc5d.DeserPoolBPred gid0 ma0 m0 0 0
          (paFloor + (remPhys - poolAllocPhys 7)) (6400 * saFloor + (remSlots6400 - poolAllocSlots6400 7)))
        γ pl 0 0) ⊢
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7) :=
    Entails.of_eq (MallocngHeapPAt_eq_errno_sep .gib2 _ γ pl 0 0).symm
  sep_rw [hrejoin]
  sym_steps to 0x1dc
  refine reaches_forget_ptsTo effPtr 7 (by sep_frame; exact Entails.rfl) (by decide) ?_
  sym_call (deps.pool.rust_dealloc_ok effPtr 7 gid0 ma0 m0 paFloor saFloor
    (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7))
  sym_steps
  -- Forget the 48-byte local stack frame `[spF..spF+48)` before `sym_stack_free`
  refine reaches_forget_ptsTo (rb.sp - 112#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (rb.sp - 112#64 + 8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (rb.sp - 112#64 + 16#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (rb.sp - 112#64 + 24#64) 16 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_forget_ptsTo (rb.sp - 112#64 + 40#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (rb.sp - 112#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb.sp - 112#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb.sp - 112#64) 24 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (rb.sp - 112#64) 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_stack_free
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  sep_rw [hfold_dir]
  sep_cancel

private theorem run_keygen_loop_at_aux
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 : MachineRegs) (remCap : Nat)
    (hpl : CliAllPlacement pl) (hplK : CliKeygenPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hstack : 65536 ≤ remCap) :
    ∀ (rem : Nat) (inv : KeygenLoopInv pl γ) (rb : MachineRegs),
      inv.n - inv.k = rem →
      inv.spF.toNat % 16 = 0 →
      inv.spF.toNat + 10736 ≤ 2 ^ 64 →
      inv.regsOk rb →
      RunSimdSaved rb0 rb →
      ReachesAt onExit
        (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_LOOP_HDR_OFF)
        (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_LOOP_EXIT_OFF)
        (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow inv.spF remCap ∗ inv.sepProp)
        (∃ₛ rb1 : MachineRegs,
          ⌜rb1.sp = inv.spF ∧ rb1.x29 = inv.fp ∧ rb1.x19 = inv.storesPtr ∧
            rb1.x23 = inv.x23Val ∧ rb1.x28 = inv.x28Val ∧ RunSimdSaved rb0 rb1⌝ ∗
          CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow inv.spF remCap ∗
          KeygenEpilogueFrame γ inv.spF inv.sretPtr inv.storesPtr inv.n inv.tape inv.x23Val inv.x28Val ∗
          StoresOwn pl (MallocngBlock γ) inv.storesPtr .full
            (keygenStoresFinal inv.meName inv.meDev inv.n inv.tape) ∗
          ptsTo inv.nextPtr inv.dqTape
            (inv.tape.take (Nat.min (keygenCoinsOff inv.n) inv.tape.length)) ∗
          CoinsState pl inv.dqTape
            (inv.nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff inv.n) inv.tape.length))
            (inv.tape.drop (keygenCoinsOff inv.n)) ∗
          Sha512HwStorageInv pl ∗
          DeserHeap0 γ pl inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
            (inv.remPhys0 - inv.n * ITER_POOL_PHYS)
            (inv.remSlots0 - inv.n * ITER_POOL_SLOTS6400)) := by
  intro rem
  induction rem with
  | zero =>
    intro inv _ hrem
    have := inv.hk_lt
    omega
  | succ d ih =>
    intro inv rb hrem hsp_al hsp_bnd hregs hsimd
    have hopk := run_keygen_loop_opk_at deps inv rb0 rb remCap hpl hplK hctx hctxK hrt
      hsp_al hsp_bnd (by omega) hregs hsimd
    refine ReachesAt.trans
      (ReachesAt.conseq (by sep_cancel) Entails.rfl (ReachesAt.frame_left ctx hopk)) ?_
    dsimp only [ReachesAt]
    sym_open_inv as ⟨rbMid, mid, hbase, hregsMid, hsimdMid⟩
    have hsp_al_m : mid.base.spF.toNat % 16 = 0 := hbase ▸ hsp_al
    have hsp_bnd_m : mid.base.spF.toNat + 10736 ≤ 2 ^ 64 := hbase ▸ hsp_bnd
    have hkyb := run_keygen_loop_kyber_at deps mid rb0 rbMid remCap hpl hplK hctx hctxK hrt hntt
      hsp_al_m hsp_bnd_m hstack hregsMid hsimdMid
    dsimp only at hkyb
    rw [hbase] at hkyb
    by_cases hlt : inv.k + 1 < inv.n
    · simp only [hlt, ↓reduceIte, ↓reduceDIte] at hkyb
      refine ReachesAt.trans
        (ReachesAt.conseq (by sep_cancel) Entails.rfl (ReachesAt.frame_left ctx hkyb)) ?_
      dsimp only [ReachesAt]
      sym_open_inv as ⟨rb1, _, _, _, _, _, hsimd1, hregs1⟩
      let invNext : KeygenLoopInv pl γ := { inv with k := inv.k + 1, hk_lt := hlt }
      have hnext := ih invNext rb1 (by dsimp only [invNext]; omega)
        hsp_al hsp_bnd hregs1 hsimd1
      exact ReachesAt.conseq (by sep_cancel) Entails.rfl hnext
    · simp only [hlt, ↓reduceIte, ↓reduceDIte] at hkyb
      exact ReachesAt.conseq (by sep_cancel) Entails.rfl hkyb

/-- Inductive loop theorem (`cliRunAtom + 0x1c70..+0x233c`) discharging all remaining iterations
`k .. n - 1` by composing `C13` and `C14` (`C15`). -/
theorem run_keygen_loop_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (inv : KeygenLoopInv pl γ) (rb0 rb : MachineRegs) (remCap : Nat)
    (hpl : CliAllPlacement pl) (hplK : CliKeygenPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hsp_al : inv.spF.toNat % 16 = 0) (hsp_bnd : inv.spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 65536 ≤ remCap)
    (hregs : inv.regsOk rb) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_LOOP_HDR_OFF)
      (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_LOOP_EXIT_OFF)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow inv.spF remCap ∗ inv.sepProp)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = inv.spF ∧ rb1.x29 = inv.fp ∧ rb1.x19 = inv.storesPtr ∧
          rb1.x23 = inv.x23Val ∧ rb1.x28 = inv.x28Val ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow inv.spF remCap ∗
        KeygenEpilogueFrame γ inv.spF inv.sretPtr inv.storesPtr inv.n inv.tape inv.x23Val inv.x28Val ∗
        StoresOwn pl (MallocngBlock γ) inv.storesPtr .full
          (keygenStoresFinal inv.meName inv.meDev inv.n inv.tape) ∗
        ptsTo inv.nextPtr inv.dqTape
          (inv.tape.take (Nat.min (keygenCoinsOff inv.n) inv.tape.length)) ∗
        CoinsState pl inv.dqTape
          (inv.nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff inv.n) inv.tape.length))
          (inv.tape.drop (keygenCoinsOff inv.n)) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl inv.gid0 inv.ma0 inv.m0 inv.paFloor inv.saFloor
          (inv.remPhys0 - inv.n * ITER_POOL_PHYS)
          (inv.remSlots0 - inv.n * ITER_POOL_SLOTS6400)) :=
  run_keygen_loop_at_aux deps rb0 remCap hpl hplK hctx hctxK hrt hntt hstack
    (inv.n - inv.k) inv rb rfl hsp_al hsp_bnd hregs hsimd

/-- End-to-end `Call::Keygen` arm (`cliRunAtom + 0x0220..+0x2c84`) on `DeserHeap0` (`C15`). -/
theorem run_keygen_0220_at
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (rb0 rb : MachineRegs) (spF fp sretPtr callPtr storesPtr nextPtr : BitVec 64)
    (dqTape : Dfrac) (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap : Nat)
    (hpl : CliAllPlacement pl) (hplK : CliKeygenPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (hname : meName.length ≤ 8180)
    (hn_le : n ≤ 100)
    (hphys : PRELUDE_POOL_PHYS + n * ITER_POOL_PHYS ≤ remPhys)
    (hslots : PRELUDE_POOL_SLOTS6400 + n * ITER_POOL_SLOTS6400 ≤ remSlots6400)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hstack : 65536 ≤ remCap)
    (hsp : rb.sp = spF) (hfp : rb.x29 = fp) (hx19 : rb.x19 = storesPtr)
    (hx20 : rb.x20 = sretPtr) (hx21 : rb.x21 = 0xffffffffffffffff#64)
    (hx25 : rb.x25 = callPtr) (hx27 : rb.x27 = spF + 0x1750#64)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_ENTRY_OFF)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗ ptsToUninit sretPtr 344 ∗
        CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full {} ∗
        CoinsState pl dqTape nextPtr tape ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗ ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
        CliRunResultOwn pl (MallocngBlock γ) sretPtr
          (some (keygenStoresFinal meName meDev n tape, [])) ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
          (tape.drop (keygenCoinsOff n)) ∗
        Sha512HwStorageInv pl ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - PRELUDE_POOL_PHYS - n * ITER_POOL_PHYS)
          (remSlots6400 - PRELUDE_POOL_SLOTS6400 - n * ITER_POOL_SLOTS6400)) := by
  have hpre := run_keygen_prelude_at deps rb0 rb spF fp sretPtr callPtr storesPtr nextPtr
    dqTape meName meDev n tape gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remCap
    hpl hplK hctx hctxK hrt hntt hname hn_le hphys hslots hsp_al hsp_bnd hsret hstores hstack
    hsp hfp hx19 hx20 hx21 hx25 hx27 hsimd
  refine ReachesAt.trans
    (ReachesAt.conseq (by sep_cancel) Entails.rfl (ReachesAt.frame_left ctx hpre)) ?_
  dsimp only [ReachesAt]
  sym_open_inv as ⟨rb1, x23Val, x28Val, hsp1, hfp1, hx19_1, hx23_1, hx28_1, hsimd1⟩
  by_cases hn0 : n = 0
  · subst hn0
    simp only [↓reduceIte, ↓reduceDIte, Nat.zero_mul, Nat.sub_zero]
    have hepi := run_keygen_epilogue_at deps rb0 rb1 spF fp sretPtr storesPtr nextPtr x23Val x28Val
      dqTape meName meDev 0 tape gid0 ma0 m0 paFloor saFloor
      (remPhys - PRELUDE_POOL_PHYS) (remSlots6400 - PRELUDE_POOL_SLOTS6400) remCap
      hpl hplK hctx hctxK hrt hsp_al hsp_bnd hsret hstores (by omega)
      hsp1 hfp1 hx19_1 hx23_1 hx28_1 hsimd1
    refine ReachesAt.trans
      (ReachesAt.conseq (by sep_perm) Entails.rfl
        (ReachesAt.frame_left (ptsToUninit callPtr 56 ∗ Sha512HwStorageInv pl) hepi)) ?_
    dsimp only [ReachesAt]; sym_open_inv as ⟨rb2, hsp2, hsimd2⟩
    sym_pack_post [rb2]
  · simp only [hn0, ↓reduceIte, ↓reduceDIte]
    sym_open_inv as ⟨hregs1⟩
    let inv : KeygenLoopInv pl γ :=
      { k := 0, n := n, hk_lt := Nat.pos_of_ne_zero hn0, hn_le := hn_le,
        spF := spF, fp := fp, storesPtr := storesPtr, sretPtr := sretPtr,
        x23Val := x23Val, x28Val := x28Val,
        meName := meName, meDev := meDev, tape := tape, nextPtr := nextPtr, dqTape := dqTape,
        gid0 := gid0, ma0 := ma0, m0 := m0, paFloor := paFloor, saFloor := saFloor,
        remPhys0 := remPhys - PRELUDE_POOL_PHYS,
        remSlots0 := remSlots6400 - PRELUDE_POOL_SLOTS6400,
        hphys_rem := by omega, hslots_rem := by omega }
    have hloop := run_keygen_loop_at deps inv rb0 rb1 remCap
      hpl hplK hctx hctxK hrt hntt hsp_al hsp_bnd hstack hregs1 hsimd1
    refine ReachesAt.trans
      (ReachesAt.conseq (by sep_cancel) Entails.rfl
        (ReachesAt.frame_left (ctx ∗ ptsToUninit sretPtr 344 ∗ ptsToUninit callPtr 56) hloop)) ?_
    dsimp only [ReachesAt, inv]
    sym_open_inv as ⟨rb2, hsp2, hfp2, hx19_2, hx23_2, hx28_2, hsimd2⟩
    have hepi := run_keygen_epilogue_at deps rb0 rb2 spF fp sretPtr storesPtr nextPtr x23Val x28Val
      dqTape meName meDev n tape gid0 ma0 m0 paFloor saFloor
      (remPhys - PRELUDE_POOL_PHYS - n * ITER_POOL_PHYS)
      (remSlots6400 - PRELUDE_POOL_SLOTS6400 - n * ITER_POOL_SLOTS6400) remCap
      hpl hplK hctx hctxK hrt hsp_al hsp_bnd hsret hstores (by omega)
      hsp2 hfp2 hx19_2 hx23_2 hx28_2 hsimd2
    refine ReachesAt.trans
      (ReachesAt.conseq (by sep_perm) Entails.rfl
        (ReachesAt.frame_left (ptsToUninit callPtr 56 ∗ Sha512HwStorageInv pl) hepi)) ?_
    dsimp only [ReachesAt]; sym_open_inv as ⟨rb3, hsp3, hsimd3⟩
    sym_pack_post [rb3]

/-- Whole-function `libsignal_cli::run` `AbiSpec` specialized to `Call::Keygen` on `DeserHeap0`
(handling the unconditional `s.identity.address()?` prologue on empty/valid directories). -/
@[expose] noncomputable def cliRunKeygenDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (input tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 98304
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = callPtr ∧ rb.x2 = storesPtr ∧
      rb.x3 = inputPtr ∧ rb.x4 = BitVec.ofNat 64 input.length ∧
      sretPtr.toNat + 344 ≤ 2 ^ 64 ∧ storesPtr.toNat + 320 ≤ 2 ^ 64 ∧
      inputPtr.toNat + input.length ≤ 2 ^ 64 ∧
      meName.length ≤ 8180 ∧ n ≤ 100 ∧ DirValidRead entries [] [] addressFileBytes ∧
      entries (Arm64.normalizePath "address") = none ∧
      poolAllocPhys 7 + PRELUDE_POOL_PHYS + n * ITER_POOL_PHYS ≤ remPhys ∧
      poolAllocSlots6400 7 + PRELUDE_POOL_SLOTS6400 + n * ITER_POOL_SLOTS6400 ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 344 ∗
    CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
    StoresOwn pl (MallocngBlock γ) storesPtr .full {} ∗
    ptsTo inputPtr dqIn input ∗
    CoinsState pl dqTape nextPtr tape ∗
    CliHwStorageInv pl ∗ Sha512HwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    CliRunResultOwn pl (MallocngBlock γ) sretPtr
      (some (keygenStoresFinal meName meDev n tape, [])) ∗
    ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
    ptsTo inputPtr dqIn input ∗
    ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
    CoinsState pl dqTape
      (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
      (tape.drop (keygenCoinsOff n)) ∗
    CliHwStorageInv pl ∗ Sha512HwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 7 - PRELUDE_POOL_PHYS - n * ITER_POOL_PHYS)
      (remSlots6400 - poolAllocSlots6400 7 - PRELUDE_POOL_SLOTS6400 - n * ITER_POOL_SLOTS6400)

#derive_abi_frames cliRunKeygenDeserSpec

private theorem reaches_exit_cliRunSub_any {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {P rest : SepProp} {post : BitVec 64 → SepProp}
    (subAtom : AtomSep.ObjLink.CodeAtom) (startOff : Nat) {pc : BitVec 64} (targetOff : BitVec 64)
    (hpc : pc = pl.atomAddr cliRunAtom.id + targetOff)
    (hperm : P ⊢ CodeAtomLoaded subAtom (shiftAtomPl pl cliRunAtom.id subAtom.id startOff) ∗ rest)
    (hk : Reaches onExit (pl.atomAddr cliRunAtom.id + targetOff) rest post) :
    Reaches onExit pc P post := by
  rw [hpc]; exact Reaches.mono_pre (Entails.trans hperm (AtomSep.sepConj_elim_right _ _)) hk

/-- Whole-function `cliRunAtom` `AbiCallOk` contract for `Call::Keygen` on `DeserHeap0` (`C15`). -/
theorem cli_run_keygen_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (deps : KeygenRunDeps onExit pl ctx γ)
    (hpl : CliAllPlacement pl) (hplK : CliKeygenPlacement pl)
    (hctx : ctx ⊢ CliAllLoadedCtx pl) (hctxK : ctx ⊢ CliKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hntt : ctx ⊢ SampleNttExcuseCtxKeygen onExit pl)
    (sretPtr callPtr storesPtr inputPtr nextPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (meName : List (BitVec 8)) (meDev : BitVec 8) (n : Nat)
    (input tape : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliRunAtom.id) ctx
      (cliRunKeygenDeserSpec γ pl sretPtr callPtr storesPtr inputPtr nextPtr dqIn dqFs dqTape
        entries meName meDev n input tape gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode := hrm_to_cli_run hctx
  have vSub := shiftAtomPl_no_veneers (parentId := cliRunAtom.id) (subId := cliRunSub0000Atom.id)
    (startOff := 0x0000) hpl.hrm.no_veneers
  have v05c := vSub cliRunSub0000Atom.id 0x005c
  have v084 := vSub cliRunSub0000Atom.id 0x0084
  have v1c8 := vSub cliRunSub0000Atom.id 0x01c8
  have h54_eq : (shiftAtomPl pl cliRunAtom.id cliRunSub0000Atom.id 0x0000).atomAddr
      lanon_003f00a79e91920624d59726495b7b90_54Atom.id =
      pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id :=
    shiftAtomPl_atomAddr_ne pl cliRunAtom.id cliRunSub0000Atom.id
      lanon_003f00a79e91920624d59726495b7b90_54Atom.id 0x0000
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [cliRunKeygenDeserSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hsret, hstores, hin_bnd, hname, hn_le, hvalid, hentNone, hphys, hslots⟩
  set remCap : Nat := 98304 - 10832
  have hstk_eq : (98304 : Nat) = (remCap + 10736) + 96 := by omega
  rw [hstk_eq, show pl.atomAddr cliRunAtom.id = pl.atomAddr cliRunAtom.id + 0#64 from (BitVec.add_zero _).symm]
  refine Reaches.mono_pre
    (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _)
      (AtomSep.sepConj_mono_left _ (pers_pair Entails.rfl hcode))) ?_
  refine reaches_enter_cliRunSub cliRunSub0000Atom 0x0000 0x000 cliRunSub0000Atom_ok (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  have hrb0 : rb0 = { rb0 with x0 := sretPtr, x1 := callPtr, x2 := storesPtr, x3 := inputPtr,
                               x4 := BitVec.ofNat 64 input.length } := by
    cases rb0; dsimp only at *; rw [hx0, hx1, hx2, hx3, hx4]
  conv_lhs => rw [show regsOwn rb0 =
    regsOwn { rb0 with x0 := sretPtr, x1 := callPtr, x2 := storesPtr, x3 := inputPtr,
                       x4 := BitVec.ofNat 64 input.length } from congrArg regsOwn hrb0]
  have hstk_split : (remCap + 10736) + 96 = 96 + (4096 + (4096 + (2544 + remCap))) := by
    generalize (remCap : Nat) = rc; clear * -; omega
  sep_rw [Entails.of_eq (congrArg (StackBelow rb0.sp) hstk_split)]
  sym_stack_alloc 96; have hsp96 : 96 ≤ rb0.sp.toNat := by omega
  sym_steps to 0x001c
  sep_rw [show (ptsTo (rb0.sp - 96#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
    ptsTo ((rb0.sp - 96#64) + 16#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27) ∗
    ptsTo ((rb0.sp - 96#64) + 32#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
    ptsTo ((rb0.sp - 96#64) + 48#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
    ptsTo ((rb0.sp - 96#64) + 64#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
    ptsTo ((rb0.sp - 96#64) + 80#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)) ⊢
    RunSavedRegs (rb0.sp - 96#64) rb0 from Entails.rfl]
  sym_stack_alloc 4096; have ha1 : 4096 ≤ (rb0.sp - 96#64).toNat := by omega
  sym_steps to 0x0024
  refine reaches_forget_ptsTo ((rb0.sp - 96#64) - 4096#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit ((rb0.sp - 96#64) - 4096#64) 8 4088 (by decide) (by sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 4096; have ha2 : 4096 ≤ ((rb0.sp - 96#64) - 4096#64).toNat := by omega
  sym_steps to 0x002c
  refine reaches_forget_ptsTo (((rb0.sp - 96#64) - 4096#64) - 4096#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (((rb0.sp - 96#64) - 4096#64) - 4096#64) 8 4088 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (((rb0.sp - 96#64) - 4096#64) - 4096#64) 4096 4096 (by decide)
    (by rw [show (((rb0.sp - 96#64) - 4096#64) - 4096#64) + 4096#64 = (rb0.sp - 96#64) - 4096#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
  sym_stack_alloc 2544; have ha3 : 2544 ≤ (((rb0.sp - 96#64) - 4096#64) - 4096#64).toNat := by omega
  sym_step
  set spF := (rb0.sp - 96#64) - 10736#64
  have hspF_eq : (((rb0.sp - 96#64) - 4096#64) - 4096#64) - 2544#64 = spF := by dsimp only [spF]; bv_omega
  have hstk_cap : 96 + (4096 + (4096 + (2544 + remCap))) - 96 - 4096 - 4096 - 2544 = remCap := by
    generalize (remCap : Nat) = rc; clear * -; omega
  rw [hspF_eq, hstk_cap]
  refine reaches_merge_uninit spF 2544 8192 (by decide)
    (by rw [show spF + 2544#64 = ((rb0.sp - 96#64) - 4096#64) - 4096#64 by dsimp only [spF]; bv_omega]; sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd]
  apply Reaches.assert_pure (φ := remCap ≤ spF.toNat) (by dsimp only [StackBelow]; sep_frame); intro hspF_rem
  have hsp10736 : 10736 ≤ (rb0.sp - 96#64).toNat := by clear * - ha1 ha2 ha3; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; clear * - hsp0 hsp96 hsp10736; bv_omega
  have hspF_bnd : spF.toNat + 10736 ≤ 2 ^ 64 := by dsimp only [spF]; clear * - hsp10736; bv_omega
  have hspF_nz : spF ≠ 0#64 := fun h0 => by rw [h0] at hspF_rem; simp [remCap] at hspF_rem
  rcases sp_off_props 0x4d0 48 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with ⟨h4d0_nz, h4d0_al, h4d0_bnd⟩
  rcases sp_off_props 0x1750 32 hspF_nz hspF_al hspF_bnd (by decide) (by decide) (by decide) with ⟨_, _, h1750_bnd⟩
  have hro54 := extract_ro_pts_bnd (hrm_ro_54 hctx)
  refine Reaches.mono_pre
    (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ctx ∗ _)
      (AtomSep.sepConj_mono_left _ (pers_pair Entails.rfl hro54))) ?_
  sym_open_inv as ⟨h54_bnd⟩
  rw [show lanon_003f00a79e91920624d59726495b7b90_54Atom.bytes = addressFileBytes from rfl] at h54_bnd ⊢
  rw [ptsToUninit_add (addr := spF) (m := 0x4d0) (n := 10736 - 0x4d0) (by decide),
      ptsToUninit_add (addr := spF + 0x4d0#64) (m := 48) (n := 10736 - 0x500) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x005c
  refine reaches_forget_ptsTo spF 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit spF 8 (0x4d0 - 8) (by decide) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Nat.reduceAdd, StoresOwn]; sym_open_inv as ⟨_⟩
  have h54_7 : (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id).toNat + 7 ≤ 2 ^ 64 := by
    simpa [addressFileBytes] using h54_bnd
  have hphys7 : poolAllocPhys 7 ≤ remPhys := by omega
  have hslots7 : poolAllocSlots6400 7 ≤ remSlots6400 := by omega
  simp only [h54_eq]
  sym_call (liftRunAtomOk cliRunSub0000Atom 0x0000
    (dir_get_missing_empty_deser_atom_ok deps (spF + 0x4d0#64) storesPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id)
      .full .discarded dqFs entries gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpl hctx hrt))
  have hcs_dg := ‹AtomSep.CalleeSavedPreserved _ _›
  have hsimd_dg := runSimdSaved_step hcs_dg (runSimdSaved_refl rb0)
  refine reaches_drop_ro (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_54Atom.id) .discarded addressFileBytes)
    (by sep_frame; exact Entails.rfl) ?_
  have hfold_st : (DirOwn (MallocngBlock γ) storesPtr 1#64 0 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 40#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 80#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 120#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 160#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 200#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 240#64) (pl.atomAddr Generated.Cli.cst8Atom.id) 8 .full [] ∗
      DirOwn (MallocngBlock γ) (storesPtr + 280#64) (pl.atomAddr Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full []) ⊢
      StoresOwn pl (MallocngBlock γ) storesPtr .full {} :=
    AtomSep.pure_sepConj_intro_left hstores (by sep_cancel)
  sep_rw [hfold_st]
  simp only [show resultOkNeg2Word = 0xfffffffffffffffe#64 from rfl]
  sym_steps to 0x0074; sym_branch _hbr_ok; sym_steps to 0x0084
  refine reaches_forget_u64 (spF + 0x4d0#64) 0xfffffffffffffffe#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_3 (spF + 0x4d8#64) 0#64 1#64 0#64
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 8 24 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := spF + 0x4d0#64) (m := 24) (n := 8) (by decide)]
  refine reaches_merge_uninit ((spF + 0x4d0#64) + 24#64) 8 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [← AtomSep.emp_sepConj (ptsToUninit (spF + 0x4d0#64) 24), ← ptsTo_nil 1#64 .full]
  sym_call (liftRunSymOk cliRunSub0000Atom 0x0000
    (from_utf8_sym_ok 1#64 (spF + 0x4d0#64) .full [] hpl.hrm.runtime hrt))
  have hcs_u8 := ‹AtomSep.CalleeSavedPreserved _ _›
  have hsimd_u8 := runSimdSaved_step hcs_u8 hsimd_dg
  rw [ptsTo_nil 1#64 .full, AtomSep.emp_sepConj,
    show LibsignalBinary.Proofs.Runtime.Defs.utf8Validate [] = none by
      simp [LibsignalBinary.Proofs.Runtime.Defs.utf8Validate,
        LibsignalBinary.Proofs.Runtime.Defs.utf8ValidateAux]]
  dsimp only [FromUtf8ResultOwn]
  rw [ptsToU64_eq_u32_pair (spF + 0x4d0#64) .full 0#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, show (0#64 : BitVec 64).truncate 32 = 0#32 from rfl]
  sym_steps to 0x008c; sym_branch _htbz
  refine reaches_forget_u32 (spF + 0x4d0#64) 0#32 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u32 (spF + 0x4d4#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64_2 (spF + 0x4d8#64) 1#64 0#64
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 4 4 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 8 16 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 24 24 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x4d0#64) 48 (10736 - 0x500) (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x4d0 (10736 - 0x4d0) (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := spF) (m := 0x1750) (n := 10736 - 0x1750) (by decide),
      ptsToUninit_add (addr := spF + 0x1750#64) (m := 32) (n := 10736 - 0x1770) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x01c8
  sym_call (liftRunAtomOk cliRunSub0000Atom 0x0000
    (cli_address_empty_atom_ok (spF + 0x1750#64) 1#64 hpl hctx))
  have hcs_ca := ‹AtomSep.CalleeSavedPreserved _ _›
  have hsimd_ca := runSimdSaved_step hcs_ca hsimd_u8
  simp only [show vecNoneNicheWord = 0xffffffffffffffff#64 from rfl]
  sym_steps to 0x01d4; sym_branch _hcmn_none
  refine reaches_forget_u64 (spF + 0x1750#64) 0xffffffffffffffff#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x1750#64) 8 24 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x1750#64) 32 (10736 - 0x1770) (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x1750 (10736 - 0x1750) (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 0x064c#64 0x064c#64 rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_enter_cliRunSub cliRunSub064cAtom 0x064c 0x000 cliRunSub064cAtom_ok (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  refine reaches_exit_cliRunSub_any pl cliRunSub064cAtom 0x064c 0x01f8#64
    (by rw [shiftAtomPl_atomAddr_self]; bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_enter_cliRunSub cliRunSub0000Atom 0x0000 0x01f8 cliRunSub0000Atom_ok (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  -- Dispatch `Call::Keygen` (`tag = speTagBaseWord = 0x8000000000000000#64`) straight to `+0x0220`.
  dsimp only [CliCallOwn]; sym_open_inv as ⟨tail12, hcall56, htail12⟩
  simp only [show speTagBaseWord = 0x8000000000000000#64 from rfl]
  sym_steps to 0x0218; sym_branch _hgt; sym_branch _hcbnz
  refine reaches_exit_cliRunSub_bv cliRunSub0000Atom 0x0000 CLI_RUN_KEYGEN_ENTRY_OFF
    CLI_RUN_KEYGEN_ENTRY_OFF rfl (by sep_frame; exact Entails.rfl) ?_
  have hrepack_kg :
      (ptsToU64 callPtr .full 0x8000000000000000#64 ∗
        Cli.ExtDepsTypes.CliAddressOwn (MallocngBlock γ) (callPtr + 8#64) .full meName meDev ∗
        AtomSep.ptsToU32 (callPtr + 40#64) .full (BitVec.ofNat 32 n) ∗
        ptsTo (callPtr + 44#64) .full tail12) ⊢
      CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) := by
    unfold CliCallOwn
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ tail12)
    exact AtomSep.pure_sepConj_intro_left ⟨hcall56, htail12⟩ (by sep_cancel)
  sep_rw [hrepack_kg]
  sym_bind_regs rbD
  dsimp only [Nat.reduceSub, Nat.reduceAdd]
  have hrun := run_keygen_0220_at deps rb0 rbD spF (rb0.sp - 96#64) sretPtr callPtr storesPtr nextPtr
    dqTape meName meDev n tape gid0 ma0 m0 paFloor saFloor
    (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7) remCap
    hpl hplK hctx hctxK hrt hntt hname hn_le (by omega) (by omega)
    hspF_al hspF_bnd hsret hstores (by dsimp only [remCap]; decide)
    rfl rfl rfl rfl rfl rfl rfl hsimd_ca
  have hrun_f : ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + CLI_RUN_KEYGEN_ENTRY_OFF)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rbD ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗ ptsToUninit sretPtr 344 ∗
        CliCallOwn (MallocngBlock γ) callPtr .full (.keygen meName meDev (BitVec.ofNat 32 n)) ∗
        StoresOwn pl (MallocngBlock γ) storesPtr .full {} ∗
        ptsTo inputPtr dqIn input ∗
        CoinsState pl dqTape nextPtr tape ∗
        CliHwStorageInv pl ∗ Sha512HwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 7) (remSlots6400 - poolAllocSlots6400 7))
      (∃ₛ rb1 : MachineRegs, ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit spF 10736 ∗
        (CliRunResultOwn pl (MallocngBlock γ) sretPtr
          (some (keygenStoresFinal meName meDev n tape, [])) ∗
        ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
        ptsTo inputPtr dqIn input ∗
        ptsTo nextPtr dqTape (tape.take (Nat.min (keygenCoinsOff n) tape.length)) ∗
        CoinsState pl dqTape
          (nextPtr + BitVec.ofNat 64 (Nat.min (keygenCoinsOff n) tape.length))
          (tape.drop (keygenCoinsOff n)) ∗
        CliHwStorageInv pl ∗ Sha512HwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 7 - PRELUDE_POOL_PHYS - n * ITER_POOL_PHYS)
          (remSlots6400 - poolAllocSlots6400 7 - PRELUDE_POOL_SLOTS6400 - n * ITER_POOL_SLOTS6400))) := by
    refine ReachesAt.conseq (by sep_perm) ?_
      (ReachesAt.frame_left (ptsTo inputPtr dqIn input ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries) hrun)
    rw [AtomSep.sepExists_sepConj_right]
    exact AtomSep.sepExists_mono fun _ => by sep_perm
  exact Reaches.mono_pre (by sep_cancel)
    (run_finish_2c84 rb0 remCap hsp0 hsp96 hsp10736 hrun_f)

end LibsignalBinary.Proofs.Cli.MainRunKeygenTop

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartInit
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas8Acq
public import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation

/-! # Rust `std::rt::lang_start_internal` Cleanup Context, Invariants & `Once::call` Builders (`LangStartCleanup`)

Defines `langStartCleanupCodeCtx`, `LangStartCleanupLinked`, `langStartThreadInfoGlobals`,
`stdoutReentrantLockUnlocked`, `stdoutLineWriterCleaned`, `langStartCleanupPreCommon`,
`langStartCleanupPostCommon`, and compositional `Once::call` builders for both the
initialized-`STDOUT` and uninitialized-`STDOUT` cleanup paths consumed by the ProofLib V4
`LangStart` and `LangStartAt` tie-ins.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

abbrev cleanupVtableAtomId : AtomId := lanon_1699e6c0cf99637dfdb5a66151c647f0_10AtomId
abbrev cleanupPanicLocAtomId : AtomId := lanon_1699e6c0cf99637dfdb5a66151c647f0_343AtomId
abbrev cleanupVtableAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr cleanupVtableAtomId
abbrev onceCallSym : String :=
  "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call"

/-- Halves an owned fractional permission while leaving `.discarded` idempotent. -/
@[expose] def dfracHalf : Dfrac → Dfrac | .own q => .own q.div2 | .discarded => .discarded

theorem ptsToU8_dfracHalf_eq (addr : BitVec 64) (dq : Dfrac) (v : BitVec 8) :
    ptsToU8 addr dq v = (ptsToU8 addr (dfracHalf dq) v ∗ ptsToU8 addr (dfracHalf dq) v) := by
  cases dq with | own q => exact ptsTo_halve addr q [v] | discarded => exact pers_dup _

theorem ptsTo_dfracHalf_eq (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs = (ptsTo addr (dfracHalf dq) bs ∗ ptsTo addr (dfracHalf dq) bs) := by
  cases dq with | own q => exact ptsTo_halve addr q bs | discarded => exact pers_dup _

/-- Persistent `CodeAtomLoaded` + `GotSlotFrozen` bundle for `lang_start_internal`'s cleanup path
    (`Once::call`, `rt::cleanup` closure, `drop_handler`, and outline LSE atomic builtins). -/
@[expose] def langStartCleanupCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded langStartInternalAtom pl ∗
  CodeAtomLoaded rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl ∗
  CodeAtomLoaded rtCleanupClosureAtom pl ∗ CodeAtomLoaded dropHandlerAtom pl ∗
  CodeAtomLoaded aarch64_cas4_acqAtom pl ∗ CodeAtomLoaded aarch64_cas8_acqAtom pl ∗
  CodeAtomLoaded aarch64_swp4_relAtom pl ∗ GotSlotFrozen pl (.sym globalPanicCountSym false)

instance instSepPersistentLangStartCleanupCodeCtx (pl : LinkPlacement) :
    SepPersistent (langStartCleanupCodeCtx pl) := by
  unfold langStartCleanupCodeCtx; infer_instance

/-- Static symbol, alignment, and non-veneer placement invariants for `lang_start_internal` cleanup. -/
structure LangStartCleanupLinked (pl : LinkPlacement) : Prop where
  sym_once_call : pl.symAddr onceCallSym =
    pl.atomAddr rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id
  sym_cas4_acq : pl.symAddr "__aarch64_cas4_acq" = pl.atomAddr aarch64_cas4_acqAtom.id
  sym_cas8_acq : pl.symAddr "__aarch64_cas8_acq" = pl.atomAddr aarch64_cas8_acqAtom.id
  sym_swp4_rel : pl.symAddr "__aarch64_swp4_rel" = pl.atomAddr aarch64_swp4_relAtom.id
  cleanup_align : (cleanupGlobalAddr pl).toNat % 4 = 0
  stdout_align : (stdoutGlobalAddr pl).toNat % 8 = 0
  stdout_bound : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64
  unix_align : (unixGlobalsAddr pl).toNat % 8 = 0
  unix_bound : (unixGlobalsAddr pl).toNat + 112 ≤ 2 ^ 64
  ven_ls_560 : pl.veneerAt langStartInternalAtom.id 0x560 = none
  ven_ls_3a8 : pl.veneerAt langStartInternalAtom.id 0x3a8 = none
  ven_ls_3c0 : pl.veneerAt langStartInternalAtom.id 0x3c0 = none
  ven_once_60 :
    pl.veneerAt rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x60 = none
  ven_once_1f4 :
    pl.veneerAt rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x1f4 = none
  ven_once_124 :
    pl.veneerAt rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x124 = none
  ven_drop_28 : pl.veneerAt dropHandlerAtom.id 0x28 = none
  ven_drop_58 : pl.veneerAt dropHandlerAtom.id 0x58 = none
  ven_drop_64 : pl.veneerAt dropHandlerAtom.id 0x64 = none
  ven_drop_68 : pl.veneerAt dropHandlerAtom.id 0x68 = none
  ven_drop_84 : pl.veneerAt dropHandlerAtom.id 0x84 = none
  ven_drop_c8 : pl.veneerAt dropHandlerAtom.id 0xc8 = none
  ven_drop_2d4 : pl.veneerAt dropHandlerAtom.id 0x2d4 = none
  ven_cl_ec : pl.veneerAt rtCleanupClosureAtom.id 0xec = none
  ven_cl_138 : pl.veneerAt rtCleanupClosureAtom.id 0x138 = none
  ven_cl_178 : pl.veneerAt rtCleanupClosureAtom.id 0x178 = none
  ven_cl_18c : pl.veneerAt rtCleanupClosureAtom.id 0x18c = none
  ven_cl_1bc : pl.veneerAt rtCleanupClosureAtom.id 0x1bc = none

/-- `GLOBAL_PANIC_COUNT` and empty `THREAD_INFO` mutex/`BTreeMap` globals preserved across cleanup. -/
@[expose] def langStartThreadInfoGlobals (pl : LinkPlacement) (dqPanic dqRoot dqPoison : Dfrac) : SepProp :=
  ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗ ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗
  ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗ ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64

/-- Unlocked `STDOUT` `ReentrantLock` header at `stdoutGlobalAddr pl + 0 .. + 24`. -/
@[expose] def stdoutReentrantLockUnlocked (pl : LinkPlacement) : SepProp :=
  ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗ ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
  ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64

/-- Post-cleanup `STDOUT` `RefCell<LineWriter<StdoutRaw>>` bytes at `stdoutGlobalAddr pl + 24#64`. -/
@[expose] def stdoutLineWriterCleaned (pl : LinkPlacement) : SepProp :=
  ∃ₛ padBs : List (BitVec 8), ⌜padBs.length = 7⌝ ∗
    ptsTo (stdoutGlobalAddr pl + 24#64) .full
      (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64 ++ [0#8] ++ padBs)

/-- Shared pre-cleanup runtime state (before `STDOUT`-specific resources). -/
@[expose] def langStartCleanupPreCommon (pl : LinkPlacement) (tp auxvPtr base : BitVec 64)
    (dqLse dqCleanupVtab dqHandler dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler (base + 4096#64) ∗
  ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
  langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison ∗
  ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  ErrnoOwn ∗ altStackInstalled base auxPairs

/-- Shared post-cleanup runtime state after `rt::cleanup` and epilogue. -/
@[expose] def langStartCleanupPostCommon (pl : LinkPlacement) (tp auxvPtr base : BitVec 64)
    (dqLse dqCleanupVtab dqHandler dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler (base + 4096#64) ∗
  ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 104#64) .full (tp - 0xa4#64) ∗
  langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison ∗
  ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
  ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
  ErrnoOwn ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
  physMem (altStackTotalPgLen auxPairs - 4096)

private theorem base_add_4096_ne_zero {base : BitVec 64} {pgLen : Nat}
    (hmin : MMAP_MIN_ADDR ≤ base.toNat) (hlim : base.toNat + pgLen ≤ USER_VA_LIMIT) :
    base + 4096#64 ≠ 0#64 := by
  intro heq
  have h0 : (base + 4096#64).toNat = 0 := by rw [heq]; rfl
  have hmin' : 0x10000 ≤ base.toNat := hmin
  have hlim' : base.toNat + pgLen ≤ 2 ^ 48 := hlim
  have hM : 2 ^ 48 + 4096 < 2 ^ 64 := by decide
  rw [BitVec.toNat_add, show (4096#64 : BitVec 64).toNat = 4096 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h0
  omega

/-- Precondition update rule for `AbiCallOk` allowing a ghost/view-shift update (`|==>`) on `pre`. -/
theorem abiCallOk_bupd_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec1 spec2 : AbiSpec} {flavor : AbiFlavor}
    (hStack : spec1.stackNeed ≤ spec2.stackNeed)
    (hPre : ∀ rb : MachineRegs, spec2.pre rb ⊢ |==> spec1.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, spec1.post rb rb' ⊢ spec2.post rb rb')
    (hOk : AbiCallOk onExit entry ctx spec1 flavor) :
    AbiCallOk onExit entry ctx spec2 flavor := by
  rw [AbiCallOk.def_iff] at hOk ⊢
  intro rb cap hsp hcap
  refine Reaches.bupd_left
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb))))
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
        (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _)))) ?_
  refine Reaches.mono_post (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb')))))
    (hOk rb cap hsp (Nat.le_trans hStack hcap))

private def dropActiveCorePre (pl : LinkPlacement) (auxvPtr base : BitVec 64)
    (dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  let pgLen := altStackTotalPgLen auxPairs
  ⌜base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
    base.toNat + pgLen ≤ USER_VA_LIMIT ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
    (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
  sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
  protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
  langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison

private def dropActiveCorePost (pl : LinkPlacement) (auxvPtr : BitVec 64)
    (dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
  ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
  sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
  physMem (altStackTotalPgLen auxPairs - 4096) ∗
  langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison

private theorem drop_handler_active_cleanup_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (tp auxvPtr base : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (hlk : LangStartCleanupLinked pl)
    (hclCode : ctx ⊢ langStartCleanupCodeCtx pl)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") ctx
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv auxPairs))
    (hsas_disable : AbiCallOk onExit (pl.symAddr "sigaltstack") ctx
      (sigaltstackDisablePadSpec
        { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
        (altStackDataSize auxPairs)))
    (hmunmap : AbiCallOk onExit (pl.symAddr "munmap") ctx
      (munmapSpec (protNoneRange base 4096 ∗
        ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
        (altStackTotalPgLen auxPairs - 4096)))
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp)) :
    AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerCallSpec (base + 4096#64) 304
        (tpidrOwn .discarded tp ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
          ErrnoOwn ∗
          dropActiveCorePre pl auxvPtr base dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv auxPairs)
        (tpidrOwn .discarded tp ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
          ErrnoOwn ∗
          dropActiveCorePost pl auxvPtr dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv auxPairs)) := by
  have hcas4 := AbiCallOk.mono_ctx (ctx' := ctx)
    (Entails.trans hclCode (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
    (aarch64_cas4_acq_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 0#32 hlk.sym_cas4_acq)
  have hcas8 := AbiCallOk.mono_ctx (ctx' := ctx)
    (Entails.trans hclCode (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
    (aarch64_cas8_acq_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 0#64 hlk.sym_cas8_acq)
  have hswp4 := AbiCallOk.mono_ctx (ctx' := ctx)
    (Entails.trans hclCode (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
    (aarch64_swp4_rel_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 1#32 hlk.sym_swp4_rel)
  have hraw := drop_handler_active_ok_of_deps onExit pl ctx
    tp (pl.symAddr "__libc") auxvPtr base
    (dfracHalf dqLse) dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs
    hgetauxval hsas_disable hmunmap herrno hcas4 hcas8 hswp4
    hlk.ven_drop_28 hlk.ven_drop_58 hlk.ven_drop_64 hlk.ven_drop_68
    hlk.ven_drop_84 hlk.ven_drop_c8 hlk.ven_drop_2d4
  have hdropCtx : ctx ⊢ CodeAtomLoaded dropHandlerAtom pl ∗
      GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ ctx :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx)
      (Entails.trans (sepConj_mono_left ctx hclCode) (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
  have hcall := drop_handler_active_call_ok (ctx := ctx) tp (pl.symAddr "__libc") auxvPtr base
    (dfracHalf dqLse) dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs
    (AbiCallOk.mono_ctx hdropCtx hraw)
  refine AbiCallOk.conseq (Nat.le_refl 304) ?_ ?_ hcall
  · intro rb; dsimp only [dropHandlerCallSpec, dropHandlerActiveCallPre, dropHandlerMutexSep,
      dropActiveCorePre, langStartThreadInfoGlobals]
    generalize altStackTotalPgLen auxPairs = pgLen; sep_frame
  · intro rb rb'; dsimp only [dropHandlerCallSpec, dropHandlerActiveCallPost, dropHandlerMutexSep,
      dropActiveCorePost, langStartThreadInfoGlobals]
    generalize altStackTotalPgLen auxPairs = pgLen; sep_frame

/-- Builds the `Once::call` cleanup contract for `lang_start_internal` when `STDOUT` was
    initialized by `main` (`Once = 0#32`), consuming `altStackInstalled base auxPairs`
    (dropping `anonRange` via ghost update) and producing `stdoutLineWriterCleaned pl` and
    `physMem (altStackTotalPgLen auxPairs - 4096)`. -/
theorem lang_start_once_init_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (ab0 tp auxvPtr base : BitVec 64)
    (dqTidOut dqLse dqCleanupVtab dqOnce dqPanic dqRoot dqPoison dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (dropGlueStack : Nat) (lineWriterPre lineWriterPost : SepProp)
    (hlk : LangStartCleanupLinked pl)
    (hclCode : ctx ⊢ langStartCleanupCodeCtx pl)
    (hab0_al : ab0.toNat % 8 = 0)
    (htls_al : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0)
    (hbase_min : MMAP_MIN_ADDR ≤ base.toNat) (hbase_pg : base.toNat % PAGE_SIZE = 0)
    (hbase_lim : base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT)
    (haux_51 : (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35)
    (haux_nz : ∀ p ∈ auxPairs, p.1 ≠ 0#64)
    (haux_bnd : auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) ctx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost)))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") ctx
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv auxPairs))
    (hsas_disable : AbiCallOk onExit (pl.symAddr "sigaltstack") ctx
      (sigaltstackDisablePadSpec
        { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
        (altStackDataSize auxPairs)))
    (hmunmap : AbiCallOk onExit (pl.symAddr "munmap") ctx
      (munmapSpec (protNoneRange base 4096 ∗
        ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
        (altStackTotalPgLen auxPairs - 4096)))
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp)) :
    AbiCallOk onExit (pl.symAddr onceCallSym) ctx
      (onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
        (cleanupGlobalAddr pl) ab0 (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
        (dfracHalf dqLse) dqCleanupVtab lseFlag (96 + Nat.max dropGlueStack 304)
        (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 1#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
         (tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          stdoutReentrantLockUnlocked pl ∗ lineWriterPre ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn ∗ altStackInstalled base auxPairs ∗
          langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison))
        (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 0#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
         (tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
          physMem (altStackTotalPgLen auxPairs - 4096) ∗
          langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison))) := by
  have hbase_ne0 := base_add_4096_ne_zero hbase_min hbase_lim
  have hdrop := drop_handler_active_cleanup_ok onExit pl ctx tp auxvPtr base
    dqLse dqPanic dqRoot dqPoison .full dqLibc dqAuxv lseFlag auxPairs
    hlk hclCode hgetauxval hsas_disable hmunmap herrno
  have hcas4_cl := AbiCallOk.mono_ctx (ctx' := ctx)
    (Entails.trans hclCode (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
    (aarch64_cas4_acq_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 0#32 hlk.sym_cas4_acq)
  have hswp4_cl := AbiCallOk.mono_ctx (ctx' := ctx)
    (Entails.trans hclCode (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
    (aarch64_swp4_rel_sym_ok (onExit := onExit) (dfracHalf dqLse) lseFlag 1#32 hlk.sym_swp4_rel)
  have hclos_raw := rt_cleanup_closure_init_ok_of_deps onExit pl ctx
    tp 1#64 ab0 (ab0 + 156#64) (base + 4096#64)
    dqTidOut (dfracHalf dqLse) .full .full dqOnce lseFlag dropGlueStack 304 lineWriterPre lineWriterPost
    (dropActiveCorePre pl auxvPtr base dqPanic dqRoot dqPoison .full dqLibc dqAuxv auxPairs)
    (dropActiveCorePost pl auxvPtr dqPanic dqRoot dqPoison .full dqLibc dqAuxv auxPairs)
    hcas4_cl hdrop_glue hswp4_cl hdrop
    hlk.ven_cl_ec hlk.ven_cl_138 hlk.ven_cl_178 hlk.ven_cl_18c
  have hunix_bnd := hlk.unix_bound
  have hp_cl : ab0.toNat % 8 = 0 ∧ (1#64 : BitVec 64) ≠ 0#64 ∧
      (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64 :=
    ⟨hab0_al, by decide, htls_al, hlk.stdout_align, hlk.stdout_bound, hlk.unix_align, by omega⟩
  have hp_drop : base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
    ⟨hbase_ne0, hbase_min, hbase_pg, hbase_lim, hlk.unix_align, by omega, haux_51, haux_nz, haux_bnd⟩
  have hclosCtx : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl ∗ ctx :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx)
      (Entails.trans (sepConj_mono_left ctx hclCode) (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
  have hfn : AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id) ctx
      (onceClosureSpec ab0 (96 + Nat.max dropGlueStack 304)
        (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 1#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
         (tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          stdoutReentrantLockUnlocked pl ∗ lineWriterPre ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn ∗ altStackInstalled base auxPairs ∗
          langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison))
        (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 0#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
         (tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTidOut 1#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          stdoutReentrantLockUnlocked pl ∗ stdoutLineWriterCleaned pl ∗ lineWriterPost ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
          physMem (altStackTotalPgLen auxPairs - 4096) ∗
          langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison))) := by
    refine abiCallOk_bupd_pre (Nat.le_refl (96 + Nat.max dropGlueStack 304)) ?_ ?_
      (AbiCallOk.mono_ctx hclosCtx hclos_raw)
    · intro rb1
      dsimp only [onceClosureSpec, rtCleanupInitPre, stdoutReentrantLockUnlocked,
        dropActiveCorePre, altStackInstalled, langStartThreadInfoGlobals]
      generalize altStackTotalPgLen auxPairs = pgLen at hp_drop ⊢
      refine Entails.trans (Q := anonRange base pgLen ∗ _) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (anonRange_drop base pgLen)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      sep_frame
    · intro rb1 rb2
      dsimp only [onceClosureSpec, rtCleanupInitPost, stdoutReentrantLockUnlocked,
        stdoutLineWriterCleaned, dropActiveCorePost, langStartThreadInfoGlobals]
      generalize altStackTotalPgLen auxPairs = pgLen
      sep_frame
  exact once_call_incomplete_builtins_sym_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (cleanupGlobalAddr pl) ab0 (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
    (dfracHalf dqLse) dqCleanupVtab lseFlag (96 + Nat.max dropGlueStack 304) _ _
    hlk.sym_once_call hlk.sym_cas4_acq hlk.sym_swp4_rel
    (Entails.trans hclCode (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
    (Entails.trans hclCode (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
    (Entails.trans hclCode (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
    hlk.ven_once_60 hlk.ven_once_1f4 hlk.ven_once_124 hfn

/-- Builds the `Once::call` cleanup contract for `lang_start_internal` when `STDOUT` was never
    initialized (`Once = 3#32`), consuming `altStackInstalled base auxPairs` (dropping `anonRange`
    via ghost update) and invoking `hinit` + `drop_handler`. -/
theorem lang_start_once_uninit_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (ab0 tp auxvPtr base : BitVec 64)
    (dqLse dqCleanupVtab dqPanic dqRoot dqPoison dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (initStack : Nat) (stdoutInitPre stdoutInitPost : SepProp)
    (hlk : LangStartCleanupLinked pl)
    (hclCode : ctx ⊢ langStartCleanupCodeCtx pl)
    (hab0_al : ab0.toNat % 8 = 0)
    (hbase_min : MMAP_MIN_ADDR ≤ base.toNat) (hbase_pg : base.toNat % PAGE_SIZE = 0)
    (hbase_lim : base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT)
    (haux_51 : (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35)
    (haux_nz : ∀ p ∈ auxPairs, p.1 ≠ 0#64)
    (haux_bnd : auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (hinit : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) ctx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") ctx
      (getauxvalSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv auxPairs))
    (hsas_disable : AbiCallOk onExit (pl.symAddr "sigaltstack") ctx
      (sigaltstackDisablePadSpec
        { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
        (altStackDataSize auxPairs)))
    (hmunmap : AbiCallOk onExit (pl.symAddr "munmap") ctx
      (munmapSpec (protNoneRange base 4096 ∗
        ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
        (altStackTotalPgLen auxPairs - 4096)))
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp)) :
    AbiCallOk onExit (pl.symAddr onceCallSym) ctx
      (onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
        (cleanupGlobalAddr pl) ab0 (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
        (dfracHalf dqLse) dqCleanupVtab lseFlag (96 + Nat.max initStack 304)
        (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 1#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
         (ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ stdoutInitPre ∗
          tpidrOwn .discarded tp ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn ∗ altStackInstalled base auxPairs ∗
          langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison))
        (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 0#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
         (ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗
          tpidrOwn .discarded tp ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
          physMem (altStackTotalPgLen auxPairs - 4096) ∗
          langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison))) := by
  have hbase_ne0 := base_add_4096_ne_zero hbase_min hbase_lim
  have hdrop := drop_handler_active_cleanup_ok onExit pl ctx tp auxvPtr base
    dqLse dqPanic dqRoot dqPoison .full dqLibc dqAuxv lseFlag auxPairs
    hlk hclCode hgetauxval hsas_disable hmunmap herrno
  have hclos_raw := rt_cleanup_closure_uninit_ok_of_deps onExit pl ctx
    ab0 (ab0 + 156#64) (base + 4096#64) .full .full
    initStack 304 stdoutInitPre stdoutInitPost
    (tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
      ErrnoOwn ∗ dropActiveCorePre pl auxvPtr base dqPanic dqRoot dqPoison .full dqLibc dqAuxv auxPairs)
    (tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
      ErrnoOwn ∗ dropActiveCorePost pl auxvPtr dqPanic dqRoot dqPoison .full dqLibc dqAuxv auxPairs)
    hinit hdrop hlk.ven_cl_1bc hlk.ven_cl_18c
  have hunix_bnd := hlk.unix_bound
  have hp_cl : ab0.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64 :=
    ⟨hab0_al, hlk.stdout_align, hlk.stdout_bound, hlk.unix_align, by omega⟩
  have hp_drop : base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
    ⟨hbase_ne0, hbase_min, hbase_pg, hbase_lim, hlk.unix_align, by omega, haux_51, haux_nz, haux_bnd⟩
  have hclosCtx : ctx ⊢ CodeAtomLoaded rtCleanupClosureAtom pl ∗ ctx :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx)
      (Entails.trans (sepConj_mono_left ctx hclCode) (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
  have hfn : AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id) ctx
      (onceClosureSpec ab0 (96 + Nat.max initStack 304)
        (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 1#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
         (ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ stdoutInitPre ∗
          tpidrOwn .discarded tp ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn ∗ altStackInstalled base auxPairs ∗
          langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison))
        (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 0#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
         (ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗
          tpidrOwn .discarded tp ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn ∗ sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
          physMem (altStackTotalPgLen auxPairs - 4096) ∗
          langStartThreadInfoGlobals pl dqPanic dqRoot dqPoison))) := by
    refine abiCallOk_bupd_pre (Nat.le_refl (96 + Nat.max initStack 304)) ?_ ?_
      (AbiCallOk.mono_ctx hclosCtx hclos_raw)
    · intro rb1
      dsimp only [onceClosureSpec, rtCleanupUninitPre, dropActiveCorePre,
        altStackInstalled, langStartThreadInfoGlobals]
      generalize altStackTotalPgLen auxPairs = pgLen at hp_drop ⊢
      refine Entails.trans (Q := anonRange base pgLen ∗ _) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_left _ (anonRange_drop base pgLen)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      sep_frame
    · intro rb1 rb2
      dsimp only [onceClosureSpec, rtCleanupUninitPost, dropActiveCorePost, langStartThreadInfoGlobals]
      generalize altStackTotalPgLen auxPairs = pgLen
      sep_frame
  exact once_call_incomplete_builtins_sym_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (cleanupGlobalAddr pl) ab0 (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
    (dfracHalf dqLse) dqCleanupVtab lseFlag (96 + Nat.max initStack 304) _ _
    hlk.sym_once_call hlk.sym_cas4_acq hlk.sym_swp4_rel
    (Entails.trans hclCode (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
    (Entails.trans hclCode (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
    (Entails.trans hclCode (by dsimp only [langStartCleanupCodeCtx]; sep_cancel))
    hlk.ven_once_60 hlk.ven_once_1f4 hlk.ven_once_124 hfn

end VerifiedLibraries.RustStd

end

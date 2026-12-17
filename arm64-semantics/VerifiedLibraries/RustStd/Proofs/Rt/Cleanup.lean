/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Rt.StackOverflow
public import VerifiedLibraries.RustStd.Proofs.Sync.Once
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Rt.V4StepHelpers
import VerifiedLibraries.RustStd.Proofs.Rt.CleanupV4
import VerifiedLibraries.RustStd.Proofs.Rt.CleanupInitV4

/-! # Rust `std::rt::cleanup` Closure & Vtable Shim Proofs (`Cleanup`) -/

set_option autoImplicit false
public section
namespace VerifiedLibraries.RustStd
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.RtV4

abbrev stdoutGlobalAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId
abbrev cleanupGlobalAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr rNvNvNtCsiKaSbYLw9fL_3std2rt7cleanup7CLEANUPAtomId
abbrev currentThreadIdSym : String := "_RNvNtNtNtCsiKaSbYLw9fL_3std6thread7current2id2ID"
abbrev currentThreadIdTlsOff (pl : LinkPlacement) : BitVec 64 :=
  pl.symAddr currentThreadIdSym &&& 0xffffffff#64
abbrev rtCleanupClosureAtom : CodeAtom :=
  rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom
abbrev rtCleanupVtableShimAtom : CodeAtom :=
  rNSNvYNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtBd_4Once9call_onceNCNvNtBh_2rt7cleanup0E0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceTRNtBd_9OnceStateEE9call_once6vtableBhAtom
abbrev onceLockStdoutCleanupInitAtomId : AtomId :=
  rINvMNtNtCsiKaSbYLw9fL_3std4sync9once_lockINtB3_8OnceLockINtNtB5_14reentrant_lock13ReentrantLockINtNtCs2kXltWtc1W_4core4cell7RefCellINtNtNtNtB7_2io8buffered10linewriter10LineWriterNtNtB2d_5stdio9StdoutRawEEEE10initializeNCINvB2_11get_or_initNCNvB2U_7cleanup0E0zEB7AtomId
abbrev dropGlueLineWriterStdoutAtomId : AtomId :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std2io8buffered10linewriter10LineWriterNtNtBH_5stdio9StdoutRawEEBJAtomId

/-- Contract for `OnceLock<Stdout>::initialize` on `rt::cleanup`'s uninitialized `STDOUT` path. -/
@[expose] def onceLockStdoutCleanupInitSpec (pl : LinkPlacement) (initStack : Nat)
    (stdoutInitPre stdoutInitPost : SepProp) : AbiSpec where
  stackNeed := initStack
  pre := fun rb => ptsToU8 rb.x0 .full 0#8 ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ stdoutInitPre
  post := fun rb _ => ptsToU8 rb.x0 .full 1#8 ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost

#derive_abi_frames onceLockStdoutCleanupInitSpec

/-- Contract for `core::ptr::drop_glue<LineWriter<StdoutRaw>>` at `stdoutGlobalAddr pl + 24#64`. -/
@[expose] def dropGlueLineWriterStdoutSpec (pl : LinkPlacement) (dropGlueStack : Nat)
    (lineWriterPre lineWriterPost : SepProp) : AbiSpec where
  stackNeed := dropGlueStack
  pre := fun rb => ⌜rb.x0 = stdoutGlobalAddr pl + 24#64⌝ ∗ lineWriterPre
  post := fun _ _ => ptsToUninit (stdoutGlobalAddr pl + 24#64) 32 ∗ lineWriterPost

#derive_abi_frames dropGlueLineWriterStdoutSpec

/-- Stack-pointer-independent call contract for `drop_handler(handlerVal)` at `+0x18c`. -/
@[expose] def dropHandlerCallSpec (handlerVal : BitVec 64) (dropStack : Nat) (dropPre dropPost : SepProp) : AbiSpec where
  stackNeed := dropStack
  pre := fun rb => ⌜rb.x0 = handlerVal⌝ ∗ dropPre
  post := fun _ _ => dropPost

#derive_abi_frames dropHandlerCallSpec

/-- Stack-pointer-independent precondition for `drop_handler(base + 4096)`. -/
@[expose] def dropHandlerActiveCallPre (pl : LinkPlacement) (tp libcAddr auxvPtr base : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  let pgLen := altStackTotalPgLen auxPairs
  ⌜base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
    base.toNat + pgLen ≤ USER_VA_LIMIT ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
    (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗ ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ErrnoOwn ∗
  sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
  protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
  dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag

/-- Postcondition for `drop_handler(base + 4096)` via `dropHandlerCallSpec`. -/
@[expose] def dropHandlerActiveCallPost (pl : LinkPlacement) (tp libcAddr auxvPtr : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗ ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ErrnoOwn ∗
  sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
  physMem (altStackTotalPgLen auxPairs - 4096) ∗
  dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag

/-- Contract for `rtCleanupVtableShimAtom` (`FnOnce::call_once` vtable shim, `stackNeed := 32 + cs`). -/
@[expose] def rtCleanupVtableShimSpec (shimPtr optPtr : BitVec 64) (dqShim : Dfrac)
    (closureStack : Nat) (bodyPre bodyPost : SepProp) : AbiSpec where
  stackNeed := 32 + closureStack
  pre := fun rb => ⌜rb.x0 = shimPtr ∧ shimPtr.toNat % 8 = 0⌝ ∗ ptsToU64 shimPtr dqShim optPtr ∗ bodyPre
  post := fun _ _ => ptsToU64 shimPtr dqShim optPtr ∗ bodyPost

#derive_abi_frames rtCleanupVtableShimSpec

/-- Bridge from `dropHandlerZeroSpec` to `dropHandlerCallSpec 0#64 240`. -/
theorem drop_handler_zero_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (tp : BitVec 64) (dqLse dqPanic dqRoot dqPoison : Dfrac) (lseFlag : BitVec 8)
    (hok : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerZeroSpec pl tp dqLse dqPanic dqRoot dqPoison lseFlag)) :
    AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerCallSpec 0#64 240
        (⌜(unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64⌝ ∗
          dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag)
        (dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag)) := by
  intro rb cap hsp hcap; dsimp only [dropHandlerCallSpec]
  apply Reaches.assert_pure (φ := rb.x0 = 0#64 ∧
    (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hx0, hal, hbnd⟩; refine Reaches.mono_pre ?_ (hok rb cap hsp hcap); dsimp only [dropHandlerZeroSpec]
  have hp : rb.x0 = 0#64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 :=
    ⟨hx0, hal, hbnd⟩
  sep_frame

private theorem carve_uninit7_mid (addr : BitVec 64) (off total : Nat)
    (hle : off + 7 ≤ total) (htot : total ≤ 2 ^ 64) :
    ptsToUninit addr total ⊢ ptsToUninit (addr + BitVec.ofNat 64 off) 7 ∗
      (ptsToUninit addr off ∗ ptsToUninit (addr + BitVec.ofNat 64 (off + 7)) (total - (off + 7))) := by
  have h1 := ptsToUninit_add (addr := addr) (m := off) (n := total - off) (by omega)
  have h2 := ptsToUninit_add (addr := addr + BitVec.ofNat 64 off) (m := 7) (n := total - (off + 7)) (by omega)
  rw [show off + (total - off) = total by omega] at h1
  rw [show 7 + (total - (off + 7)) = total - off by omega,
    show addr + BitVec.ofNat 64 off + BitVec.ofNat 64 7 = addr + BitVec.ofNat 64 (off + 7) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at h2
  rw [h1, h2]; exact Entails.of_eq (by ac_rfl)

private theorem with_pair_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B rest : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (A ∗ B) ∗ rest) (k : ∀ rest' : SepProp, Reaches onExit pc ((A ∗ B) ∗ rest') post) :
    Reaches onExit pc P post := Reaches.mono_pre hperm (k rest)

private theorem uninit7_disjoint_of_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (hperm : P ⊢ (ptsToUninit addr 7 ∗ ptsToUninit addr 7) ∗ R) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (Reaches.mono_pre
    (P' := ptsToUninit addr 7 ∗ (ptsToUninit addr 7 ∗ R)) (Entails.of_eq (by ac_rfl))
    (Reaches.materialize_uninit addr 7 fun bs1 hbs1 => ?_))
  refine Reaches.mono_pre (P' := ptsToUninit addr 7 ∗ (ptsTo addr .full bs1 ∗ R))
    (Entails.of_eq (by ac_rfl)) (Reaches.materialize_uninit addr 7 fun bs2 hbs2 => ?_)
  have hd := ptsTo_disjoint_full (addr := addr) (dq := .full) (bs1 := bs2) (bs2 := bs1) (by omega) (by omega)
  have hfalse : (ptsTo addr .full bs2 ∗ (ptsTo addr .full bs1 ∗ R)) ⊢ ⌜False⌝ ∗ R :=
    Entails.trans (Entails.of_eq (by ac_rfl)) (sepConj_mono_left _ hd)
  exact Reaches.assert_pure (φ := False) (by refine Entails.trans hfalse ?_; sep_frame) False.elim

private theorem onSigStack_overlap_off {sp base stackSz : BitVec 64} {pgLen : Nat}
    (hsp_cap : 304 ≤ sp.toNat) (hbase_lim : base.toNat + pgLen ≤ USER_VA_LIMIT)
    (hsz_lo : 0x3000 ≤ stackSz.toNat) (hsz_pg : stackSz.toNat + 4096 ≤ pgLen)
    (hon : ({ sp := base + 4096#64, size := stackSz, ssFlags := 0#32 } : SigAltStack).onSigStack
      (sp - 256#64) = true) :
    ∃ offS offA : Nat, offS + 7 ≤ 304 ∧ offA + 7 ≤ pgLen - 4096 ∧
      (sp - 304#64) + BitVec.ofNat 64 offS = (base + 4096#64) + BitVec.ofNat 64 offA := by
  unfold SigAltStack.onSigStack SigAltStack.autodisarm at hon
  simp only [Bool.and_eq_true, BitVec.ult, BitVec.ule, decide_eq_true_eq] at hon
  rcases hon with ⟨⟨_, hlt⟩, hle⟩
  let M := 2 ^ 64; let U := USER_VA_LIMIT
  have hlim_U : base.toNat + pgLen ≤ U := hbase_lim
  have hU_M : U < M := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 48 < 64)
  have hsp_M : sp.toNat < M := sp.isLt
  have hbase4096 : (base + 4096#64).toNat = base.toNat + 4096 := by
    rw [BitVec.toNat_add, show (4096#64 : BitVec 64).toNat = 4096 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hsp256 : (sp - 256#64).toNat = sp.toNat - 256 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 256 ≤ sp.toNat; omega))]; rfl
  have hsp304 : (sp - 304#64).toNat = sp.toNat - 304 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 304 ≤ sp.toNat; omega))]; rfl
  rw [hbase4096, hsp256] at hlt
  have hdiff : (sp - 256#64 - (base + 4096#64)).toNat = (sp.toNat - 256) - (base.toNat + 4096) := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hbase4096, hsp256]; omega)), hbase4096, hsp256]
  rw [hdiff] at hle; let d := (sp.toNat - 256) - (base.toNat + 4096)
  have hd_lo : 1 ≤ d := by omega
  have hd_hi : d ≤ stackSz.toNat := hle
  let oS := if 7 ≤ d then 41 else 47; let oA := if 7 ≤ d then d - 7 else d - 1
  refine ⟨oS, oA, by dsimp [oS]; split <;> decide, by dsimp [oA]; split <;> omega, BitVec.eq_of_toNat_eq ?_⟩
  have hoS : (BitVec.ofNat 64 oS).toNat = oS := by dsimp [oS]; split <;> rfl
  have hoA : (BitVec.ofNat 64 oA).toNat = oA := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by dsimp [oA]; split <;> omega)
  rw [BitVec.toNat_add, hsp304, hoS, Nat.mod_eq_of_lt (by dsimp [oS]; split <;> omega),
    BitVec.toNat_add, hbase4096, hoA, Nat.mod_eq_of_lt (by dsimp [oA]; split <;> omega)]
  dsimp [oS, oA]; split <;> omega

/-- Bridge from `dropHandlerActiveSpec` to `dropHandlerCallSpec (base + 4096#64) 304`, proving
    `onSigStack (rb.sp - 256#64) = false` automatically from spatial separation. -/
theorem drop_handler_active_call_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (tp libcAddr auxvPtr base : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (hok : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerActiveSpec pl tp libcAddr auxvPtr base
        dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs)) :
    AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) ctx
      (dropHandlerCallSpec (base + 4096#64) 304
        (dropHandlerActiveCallPre pl tp libcAddr auxvPtr base
          dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs)
        (dropHandlerActiveCallPost pl tp libcAddr auxvPtr
          dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [dropHandlerCallSpec, dropHandlerActiveCallPre]
  let stackSz := altStackDataSize auxPairs; let pgLen := altStackTotalPgLen auxPairs
  let sas : SigAltStack := { sp := base + 4096#64, size := stackSz, ssFlags := 0#32 }
  cases hon : sas.onSigStack (rb.sp - 256#64)
  · apply Reaches.assert_pure (φ := rb.x0 = base + 4096#64 ∧ base + 4096#64 ≠ 0#64 ∧
      MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧ base.toNat + pgLen ≤ USER_VA_LIMIT ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧ (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64) (by sep_frame)
    rintro ⟨hx0, hne0, hmin, hpg, hlim, hal, hbnd, haux, hkeys, hptr⟩
    refine Reaches.mono_pre ?_ (hok rb 304 hsp (Nat.le_refl _)); dsimp only [dropHandlerActiveSpec]
    have hp : rb.x0 = base + 4096#64 ∧ base + 4096#64 ≠ 0#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧ base.toNat + pgLen ≤ USER_VA_LIMIT ∧
        sas.onSigStack (rb.sp - 256#64) = false ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
        (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
        (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
      ⟨hx0, hne0, hmin, hpg, hlim, hon, hal, hbnd, haux, hkeys, hptr⟩
    sep_frame
  · apply Reaches.assert_pure (φ := 304 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
    intro hsp_cap
    apply Reaches.assert_pure
      (φ := base.toNat + pgLen ≤ USER_VA_LIMIT ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35)
      (by sep_frame)
    rintro ⟨hbase_lim, haux_hi⟩
    obtain ⟨hsz_lo, _, hsz_add, _, _, hpg_hi⟩ := altStackDataSize_bounds haux_hi
    have hsz_pg : stackSz.toNat + 4096 ≤ pgLen := by
      change (altStackDataSize auxPairs).toNat + 4096 ≤
        Arm64.pageAlignUp (altStackDataSize auxPairs + 4096#64).toNat
      rw [← hsz_add]; unfold Arm64.pageAlignUp Arm64.PAGE_SIZE; omega
    obtain ⟨offS, offA, hoffS, hoffA, haddr_eq⟩ :=
      onSigStack_overlap_off hsp_cap hbase_lim hsz_lo hsz_pg hon
    have hcarveS : StackBelow rb.sp 304 ⊢
        ptsToUninit ((rb.sp - 304#64) + BitVec.ofNat 64 offS) 7 ∗
        (⌜304 ≤ rb.sp.toNat⌝ ∗ (ptsToUninit (rb.sp - 304#64) offS ∗
          ptsToUninit ((rb.sp - 304#64) + BitVec.ofNat 64 (offS + 7)) (304 - (offS + 7)))) := by
      dsimp only [StackBelow]
      exact Entails.trans (sepConj_mono_right _ (carve_uninit7_mid (rb.sp - 304#64) offS 304 hoffS (by decide)))
        (Entails.of_eq (by ac_rfl))
    have hpg_2_64 : pgLen - 4096 ≤ 2 ^ 64 := Nat.le_trans (Nat.sub_le pgLen 4096)
      (Nat.le_trans hpg_hi (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 36 ≤ 64)))
    have hcarveA := carve_uninit7_mid (base + 4096#64) offA (pgLen - 4096) hoffA hpg_2_64
    rw [← haddr_eq] at hcarveA
    let rS := ⌜304 ≤ rb.sp.toNat⌝ ∗ (ptsToUninit (rb.sp - 304#64) offS ∗
      ptsToUninit ((rb.sp - 304#64) + BitVec.ofNat 64 (offS + 7)) (304 - (offS + 7)))
    let rA := ptsToUninit (base + 4096#64) offA ∗
      ptsToUninit (base + 4096#64 + BitVec.ofNat 64 (offA + 7)) (pgLen - 4096 - (offA + 7))
    have hboth := Entails.trans (sepConj_mono hcarveS hcarveA) (Entails.of_eq (show _ =
      (ptsToUninit ((rb.sp - 304#64) + BitVec.ofNat 64 offS) 7 ∗
        ptsToUninit ((rb.sp - 304#64) + BitVec.ofNat 64 offS) 7) ∗ (rS ∗ rA) by dsimp only [rS, rA]; ac_rfl))
    refine with_pair_front (A := StackBelow rb.sp 304)
      (B := ptsToUninit (base + 4096#64) (pgLen - 4096)) (by sep_frame; exact Entails.rfl) fun rest' =>
      uninit7_disjoint_of_entails ((rb.sp - 304#64) + BitVec.ofNat 64 offS)
        (R := (rS ∗ rA) ∗ rest') (Entails.trans (sepConj_mono_left _ hboth) (Entails.of_eq (by ac_rfl)))

private theorem cleanup_ab_rel {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayout 96
      [.localAlloca 0 32, .saved, .saved, .saved, .localAlloca 1 8, .saved, .saved, .saved, .saved] ab) :
    ab 0 + 32#64 + 0x1c#64 = ab 1 + 4#64 := by
  rcases hAb with ⟨sp0, _, rfl⟩
  simp only [frameChunksAb, frameChunkAllocaOffAux, FrameChunk.bytes]
  change sp0 + (-96#64) + 32#64 + 28#64 = sp0 + (-40#64) + 4#64
  bv_omega

private theorem cleanup_shim_ab0_align {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayout 32 [.pad 8, .localAlloca 0 8, .saved, .saved] ab) :
    (ab 0).toNat % 8 = 0 := by
  rcases hAb with ⟨sp0, hsp16, rfl⟩
  simp only [frameChunksAb, frameChunkAllocaOffAux, FrameChunk.bytes]
  change (sp0 + (-24#64)).toNat % 8 = 0
  bv_omega

private theorem split_uninit8_at4 (a : BitVec 64) :
    ptsToUninit a 8 =
      (ptsToUninit a 4 ∗ ptsToUninit (a + 4#64) 1 ∗ ptsToUninit (a + 5#64) 3) := by
  have h1 := ptsToUninit_add (addr := a) (m := 4) (n := 4) (by decide)
  have h2 := ptsToUninit_add (addr := a + 4#64) (m := 1) (n := 3) (by decide)
  rw [h1, h2]
  simp only [BitVec.add_assoc]
  rfl

private theorem split_uninit32_lw (a : BitVec 64) :
    ptsToUninit a 32 =
      (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 8 ∗
        ptsToUninit (a + 24#64) 1 ∗ ptsToUninit (a + 25#64) 7) := by
  have h1 := ptsToUninit_add (addr := a) (m := 16) (n := 16) (by decide)
  have h2 := ptsToUninit_add (addr := a + 16#64) (m := 8) (n := 8) (by decide)
  have h3 := ptsToUninit_add (addr := a + 24#64) (m := 1) (n := 7) (by decide)
  rw [h1, h2, show a + 16#64 + 8#64 = a + 24#64 by bv_omega, h3]
  simp only [BitVec.add_assoc]
  rfl

private theorem reclaim_uninit8_at4 (a : BitVec 64) (b : BitVec 8) :
    (ptsToUninit a 4 ∗ ptsTo (a + 4#64) .full [b] ∗ ptsToUninit (a + 5#64) 3) ⊢
      |==> ptsToUninit a 8 := by
  rw [split_uninit8_at4 a]
  have hu : ptsTo (a + 4#64) .full [b] ⊢ |==> ptsToUninit (a + 4#64) 1 :=
    ptsTo_uninit_of_full (a + 4#64) [b]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hu)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
  exact bupd_frame_l _ _

private theorem reclaim_uninit32_two16 (a : BitVec 64) (bs0 bs1 : List (BitVec 8))
    (h0 : bs0.length = 16) (h1 : bs1.length = 16) :
    (ptsTo a .full bs0 ∗ ptsTo (a + 16#64) .full bs1) ⊢ |==> ptsToUninit a 32 := by
  have hu0 : ptsTo a .full bs0 ⊢ |==> ptsToUninit a 16 := h0 ▸ ptsTo_uninit_of_full a bs0
  have hu1 : ptsTo (a + 16#64) .full bs1 ⊢ |==> ptsToUninit (a + 16#64) 16 :=
    h1 ▸ ptsTo_uninit_of_full (a + 16#64) bs1
  refine Entails.trans (sepConj_mono hu0 hu1) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [← ptsToUninit_add (addr := a) (m := 16) (n := 16) (by decide)]
  exact Entails.rfl

private theorem merge_lw_stack16 (a : BitVec 64) (padBs : List (BitVec 8)) (hpad : padBs.length = 7) :
    (ptsTo (a + 16#64) .full (leBytes64 0#64) ∗
      ptsTo (a + 24#64) .full [0#8] ∗
      ptsTo (a + 25#64) .full padBs) =
      ptsTo (a + 16#64) .full (leBytes64 0#64 ++ [0#8] ++ padBs) := by
  have h1 := ptsTo_append (addr := a + 24#64) (dq := .full) (bs1 := [0#8]) (bs2 := padBs) (by simp [hpad])
  have h2 := ptsTo_append (addr := a + 16#64) (dq := .full) (bs1 := leBytes64 0#64)
    (bs2 := [0#8] ++ padBs) (by simp [leBytes64, hpad])
  simp only [List.length_singleton, length_leBytes64, List.append_assoc] at h1 h2 ⊢
  rw [show a + 24#64 + 1#64 = a + 25#64 by bv_omega] at h1
  rw [show a + 16#64 + 8#64 = a + 24#64 by bv_omega] at h2
  rw [h2, h1]

private theorem merge_lw_global32_v4 (addr : BitVec 64) (padBs : List (BitVec 8)) (hpad : padBs.length = 7) :
    (ptsTo addr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (addr + 16#64) .full (leBytes64 0#64 ++ [0#8] ++ padBs)) ⊢
    (∃ₛ p : List (BitVec 8), ⌜p.length = 7⌝ ∗
      ptsTo addr .full (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64 ++ [0#8] ++ p)) := by
  have happ := ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 0#64 ++ leBytes64 1#64) (bs2 := leBytes64 0#64 ++ [0#8] ++ padBs)
    (by simp [leBytes64, hpad])
  have hlen : (leBytes64 0#64 ++ leBytes64 1#64).length = 16 := by simp [leBytes64]
  rw [hlen] at happ
  rw [← happ]
  refine Entails.trans ?_ (sepExists_intro _ padBs)
  simp only [List.append_assoc]
  exact pure_sepConj_intro_left hpad Entails.rfl

private theorem stdout56_align_mask {s : BitVec 64} (hal : s.toNat % 8 = 0) (_hbnd : s.toNat + 64 ≤ 2 ^ 64) :
    (s + 56#64) &&& 3#64 = 0#64 := by
  have hmod : (s + 56#64).toNat % 4 = 0 := by bv_omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact hmod

private theorem abiCallOk_frame_materialize_uninit {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (addr : BitVec 64) (len : Nat)
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx {
      stackNeed := spec.stackNeed,
      pre := fun rb => spec.pre rb ∗ ptsToUninit addr len,
      post := fun rb rb' => spec.post rb rb' ∗
        (∃ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ ∗ ptsTo addr .full bs)
    } := by
  intro rb cap hsp hcap
  dsimp only
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ptsToUninit addr len ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb)) ?_
  refine Reaches.materialize_uninit addr len fun bs hbs => ?_
  have hframe := Reaches.frame (ptsTo addr .full bs) (hok rb cap hsp hcap)
  refine Reaches.conseq (by sep_perm) (fun pc' => ?_) hframe
  refine Entails.trans (by sep_perm : _ ⊢ ⌜pc' = rb.x30⌝ ∗
      ((∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb') ∗ ptsTo addr .full bs)) ?_
  refine sepConj_mono_right _ ?_
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_right (ptsTo addr .full bs) _)) (sepExists_mono fun rb' => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ (spec.post rb rb' ∗ ptsTo addr .full bs)) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  exact Entails.trans (pure_sepConj_intro_left hbs Entails.rfl) (sepExists_intro (fun bs => ⌜bs.length = len⌝ ∗ ptsTo addr .full bs) bs)

/-- Precondition for `rtCleanupClosureAtom` when `STDOUT` is uninitialized (`[stdout + 56] = 3#32`). -/
@[expose] def rtCleanupUninitPre (pl : LinkPlacement) (closurePtr optPtr handlerVal : BitVec 64)
    (dqCl dqHandler : Dfrac) (stdoutInitPre dropPre : SepProp) : SepProp :=
  ⌜closurePtr.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64⌝ ∗
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 1#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗
  ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ stdoutInitPre ∗ dropPre

/-- Postcondition for `rtCleanupClosureAtom` when `STDOUT` is uninitialized. -/
@[expose] def rtCleanupUninitPost (pl : LinkPlacement) (closurePtr optPtr handlerVal : BitVec 64)
    (dqCl dqHandler : Dfrac) (stdoutInitPost dropPost : SepProp) : SepProp :=
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 0#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗
  ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost ∗ dropPost

/-- `rtCleanupClosureAtom` proof when `STDOUT` is uninitialized (`[stdout + 56] = 3#32`). -/
theorem rt_cleanup_closure_uninit_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (closurePtr optPtr handlerVal : BitVec 64) (dqCl dqHandler : Dfrac)
    (initStack dropStack : Nat) (stdoutInitPre stdoutInitPost dropPre dropPost : SepProp)
    (hinit : AbiCallOk onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId) calleeCtx
      (onceLockStdoutCleanupInitSpec pl initStack stdoutInitPre stdoutInitPost))
    (hdrop : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) calleeCtx
      (dropHandlerCallSpec handlerVal dropStack dropPre dropPost))
    (hven_1bc : pl.veneerAt rtCleanupClosureAtom.id 0x1bc = none)
    (hven_18c : pl.veneerAt rtCleanupClosureAtom.id 0x18c = none) :
    AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id)
      (CodeAtomLoaded rtCleanupClosureAtom pl ∗ calleeCtx)
      (onceClosureSpec closurePtr (96 + Nat.max initStack dropStack)
        (rtCleanupUninitPre pl closurePtr optPtr handlerVal dqCl dqHandler stdoutInitPre dropPre)
        (rtCleanupUninitPost pl closurePtr optPtr handlerVal dqCl dqHandler stdoutInitPost dropPost)) := by
  let initV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 1 0,
    pre := fun args =>
      match args with
      | [.int .w64 p] => ptsToU8 p .full 0#8 ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 3#32 ∗ stdoutInitPre
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args, rets with
      | [.int .w64 p], [] => ptsToU8 p .full 1#8 ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) .full 0#32 ∗ stdoutInitPost
      | _, _ => ⌜False⌝
  }
  let dropV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 1 0,
    pre := fun args => ⌜args = [.int .w64 handlerVal]⌝ ∗ dropPre,
    post := fun _ _ => dropPost
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s => if s == 0 then stdoutGlobalAddr pl else unixGlobalsAddr pl,
    calls := fun sym cc spec =>
      (sym = 0 ∧ cc = ccId_gpr 1 0 ∧ spec = initV4) ∨
      (sym = 1 ∧ cc = ccId_gpr 1 0 ∧ spec = dropV4),
    callsInd := fun _ _ _ => False
  }
  have hCall0 : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 1 0) spec →
      (CodeAtomLoaded rtCleanupClosureAtom pl ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr onceLockStdoutCleanupInitAtomId)
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 0 initStack .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc1_0 initStack .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] from rfl]
          dsimp only [initV4, onceLockStdoutCleanupInitSpec]; exact Entails.rfl)
        (fun rb rb' => by
          rw [show readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] from rfl,
              show readCallConvRets cc1_0 rb' = [] from rfl]
          dsimp only [initV4, onceLockStdoutCleanupInitSpec]; exact Entails.rfl)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hinit)
    · nomatch h01
  have hCall1 : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 1 0) spec →
      (CodeAtomLoaded rtCleanupClosureAtom pl ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr dropHandlerAtom.id)
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 0 dropStack .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h10, _, _⟩ | ⟨_, _, rfl⟩
    · nomatch h10
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc1_0 dropStack .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] from rfl]
          dsimp only [dropV4, dropHandlerCallSpec]
          apply pure_sepConj_elim_left; intro h
          have hx0 : rb.x0 = handlerVal := by simpa using h
          exact pure_sepConj_intro_left hx0 Entails.rfl)
        (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hdrop)
  have hLower := rtCleanupClosureUninit_lower_l2 (envCtx := envCtx) initStack dropStack
    (sepConj_elim_left _ _) hven_1bc hven_18c rfl rfl hCall0 hCall1
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 1 0,
    pre := fun args => ⌜args = [.int .w64 closurePtr]⌝ ∗
      rtCleanupUninitPre pl closurePtr optPtr handlerVal dqCl dqHandler stdoutInitPre dropPre,
    post := fun _ _ =>
      rtCleanupUninitPost pl closurePtr optPtr handlerVal dqCl dqHandler stdoutInitPost dropPost
  }
  refine abiCallOk_of_v4_noTpidrWith (v4Spec := v4Spec) (Nat.le_refl _)
    (fun rb => by
      rw [show readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] from rfl]
      dsimp only [onceClosureSpec, v4Spec]
      apply pure_sepConj_elim_left; intro hx0
      exact pure_sepConj_intro_left (by rw [hx0]) Entails.rfl)
    (fun _ _ => Entails.rfl) hLower ?_
  intro args ab hAb
  have hAbRel := cleanup_ab_rel hAb
  dsimp only [v4Spec, rtCleanupUninitPre, rtCleanupUninitPost, allocaRes, allocaResAux,
    rtCleanupClosureUninit_l2, ptsToU64, ptsToU32, ptsToU8]
  refine Entails.trans (by sep_cancel : _ ⊢
    ⌜args = [.int .w64 closurePtr]⌝ ∗
    ⌜closurePtr.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64⌝ ∗
    ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
    (ptsTo closurePtr dqCl (leBytes64 optPtr) ∗ ptsTo optPtr .full [1#8] ∗
      ptsTo (unixGlobalsAddr pl + 80#64) dqHandler (leBytes64 handlerVal) ∗
      ptsTo (stdoutGlobalAddr pl + 56#64) .full (leBytes32 3#32) ∗
      stdoutInitPre ∗ dropPre ∗ ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 1) 8)) ?_
  apply pure_sepConj_elim_left; rintro rfl
  apply pure_sepConj_elim_left; rintro ⟨_, hstd_al, hstd_bnd, _, _⟩
  apply pure_sepConj_elim_left; intro hB0
  apply pure_sepConj_elim_left; intro hB1
  have hstd56_mask := stdout56_align_mask hstd_al hstd_bnd
  rw [split_uninit8_at4 (ab 1)]
  -- Block 0: env = [.int .w64 closurePtr]
  apply wpBlockTerm_step_erased (blk := rtCleanupClosureUninit_l2.blocks[0]!) (hBlk := rfl)
  apply wpOps_pure_eq (.int .w64 (ab 0 + 32#64)) rfl
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo closurePtr dqCl (leBytes64 optPtr) ∗ _) ?_
  apply wpOps_load_eq closurePtr dqCl (leBytes64 optPtr) (.int .w64 optPtr) rfl rfl (decodeLE_w64 optPtr)
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo optPtr .full [1#8] ∗ _) ?_
  apply wpOps_load_eq optPtr .full [1#8] (.int .w8 1#8) rfl rfl (decodeLE_w8 1#8)
  apply wpOps_pure_eq (.int .w8 0#8) rfl
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo optPtr .full [1#8] ∗ _) ?_
  apply wpOps_store_full_eq optPtr [1#8] [0#8] rfl rfl (encodeLE_w8 0#8)
  apply wpOps_pure_eq (.int .w32 1#32) rfl
  apply wpOps_pure_eq (.int .w32 1#32) rfl
  apply wpOps_pure_eq (.bool false) rfl
  apply wpOps_nil_erased (A := arm64V4Arch)
  apply wpTerm_condBr_false [.int .w64 (ab 0 + 32#64)] rfl rfl
  -- Block 1: env = [.int .w64 (ab 0 + 32#64)]
  apply wpBlockTerm_step_erased (blk := rtCleanupClosureUninit_l2.blocks[1]!) (hBlk := rfl)
  apply wpOps_pure_eq (.int .w64 0x1c#64) rfl
  apply wpOps_pure_eq (.int .w64 (ab 1 + 4#64)) (by
    change Val.int .w64 (ab 0 + 32#64 + 0x1c#64) = Val.int .w64 (ab 1 + 4#64); rw [hAbRel])
  apply wpOps_pure_eq (.int .w8 0#8) rfl
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 1 + 4#64) MemW.w8.bytes ∗ _) ?_
  apply wpOps_store_uninit_eq (ab 1 + 4#64) [0#8] rfl (encodeLE_w8 0#8)
  apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl + 56#64)) rfl
  apply wpOps_pure_eq (.int .w64 3#64) rfl
  apply wpOps_pure_eq (.int .w64 0#64) (by
    change Val.int .w64 ((stdoutGlobalAddr pl + 56#64) &&& 3#64) = Val.int .w64 0#64; rw [hstd56_mask])
  apply wpOps_pure_eq (.int .w64 0#64) rfl
  apply wpOps_pure_eq (.bool true) rfl
  apply wpOps_assert_erased (A := arm64V4Arch) rfl
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (stdoutGlobalAddr pl + 56#64) .full (leBytes32 3#32) ∗ _) ?_
  apply wpOps_loadAtm_eq (stdoutGlobalAddr pl + 56#64) .full (leBytes32 3#32) (.int .w32 3#32) rfl rfl (decodeLE_w32 3#32)
  apply wpOps_pure_eq (.int .w32 0#32) rfl
  apply wpOps_pure_eq (.bool true) rfl
  apply wpOps_nil_erased (A := arm64V4Arch)
  apply wpTerm_condBr_true [.int .w64 (ab 0 + 32#64)] rfl rfl
  -- Block 6: env = [.int .w64 (ab 0 + 32#64)]
  apply wpBlockTerm_step_erased (blk := rtCleanupClosureUninit_l2.blocks[6]!) (hBlk := rfl)
  apply wpOps_pure_eq (.int .w64 0x1c#64) rfl
  apply wpOps_pure_eq (.int .w64 (ab 1 + 4#64)) (by
    change Val.int .w64 (ab 0 + 32#64 + 0x1c#64) = Val.int .w64 (ab 1 + 4#64); rw [hAbRel])
  refine Entails.trans (by
    dsimp only [initV4, ptsToU8, ptsToU32]
    sep_frame; exact Entails.rfl : _ ⊢ initV4.pre [.int .w64 (ab 1 + 4#64)] ∗ _) ?_
  apply wpOps_call_eq initV4 [.int .w64 (ab 1 + 4#64)] rfl (Or.inl ⟨rfl, rfl, rfl⟩)
  intro retInit
  cases retInit with
  | cons _ _ => dsimp only [initV4]; refine Entails.trans (by sep_cancel : _ ⊢ ⌜False⌝) (pure_elim False.elim)
  | nil =>
  dsimp only [initV4, ptsToU8, ptsToU32, List.reverse_nil, List.nil_append]
  apply wpOps_pure_eq (.int .w64 0x1c#64) rfl
  apply wpOps_pure_eq (.int .w64 (ab 1 + 4#64)) (by
    change Val.int .w64 (ab 0 + 32#64 + 0x1c#64) = Val.int .w64 (ab 1 + 4#64); rw [hAbRel])
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (ab 1 + 4#64) .full [1#8] ∗ _) ?_
  apply wpOps_load_eq (ab 1 + 4#64) .full [1#8] (.int .w8 1#8) rfl rfl (decodeLE_w8 1#8)
  apply wpOps_pure_eq (.int .w64 1#64) rfl
  apply wpOps_pure_eq (.int .w64 1#64) rfl
  apply wpOps_pure_eq (.int .w64 1#64) (by
    change Val.int .w64 (1#64 &&& 1#64) = Val.int .w64 1#64; rw [BitVec.and_self])
  apply wpOps_pure_eq (.int .w64 0#64) rfl
  apply wpOps_pure_eq (.bool false) rfl
  apply wpOps_nil_erased (A := arm64V4Arch)
  apply wpTerm_condBr_false [] rfl rfl
  -- Block 7 -> Block 4
  apply wpBlockTerm_step_erased (blk := rtCleanupClosureUninit_l2.blocks[7]!) (hBlk := rfl)
  apply wpOps_nil_erased (A := arm64V4Arch)
  apply wpTerm_br_eq [] rfl
  apply wpBlockTerm_step_erased (blk := rtCleanupClosureUninit_l2.blocks[4]!) (hBlk := rfl)
  apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 80#64)) rfl
  apply wpOps_pure_eq (.int .w64 0xfffffffffffff000#64) rfl
  apply wpOps_pure_eq (.int .w64 ((unixGlobalsAddr pl + 80#64) &&& 0xfffffffffffff000#64)) rfl
  apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 80#64)) rfl
  apply wpOps_pure_eq (.int .w64 0xfff#64) rfl
  apply wpOps_pure_eq (.int .w64 ((unixGlobalsAddr pl + 80#64) &&& 0xfff#64)) rfl
  apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 80#64)) (by
    change Val.int .w64 (((unixGlobalsAddr pl + 80#64) &&& 0xfffffffffffff000#64) +
      ((unixGlobalsAddr pl + 80#64) &&& 0xfff#64)) = Val.int .w64 (unixGlobalsAddr pl + 80#64)
    rw [bv_page_lo12_add])
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (unixGlobalsAddr pl + 80#64) dqHandler (leBytes64 handlerVal) ∗ _) ?_
  apply wpOps_load_eq (unixGlobalsAddr pl + 80#64) dqHandler (leBytes64 handlerVal) (.int .w64 handlerVal) rfl rfl (decodeLE_w64 handlerVal)
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ dropPre ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (by
    dsimp only [dropV4]; exact pure_sepConj_intro_left rfl Entails.rfl :
      dropPre ⊢ dropV4.pre [.int .w64 handlerVal])) ?_
  apply wpOps_call_eq dropV4 [.int .w64 handlerVal] rfl (Or.inr ⟨rfl, rfl, rfl⟩)
  intro _
  dsimp only [dropV4]
  apply wpOps_nil_erased (A := arm64V4Arch)
  apply wpTerm_ret_eq [] rfl
  refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (ab 1 + 4#64) .full [1#8] ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full (ab 1 + 4#64) [1#8])) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left hB0 (sepConj_mono_right _ (pure_sepConj_intro_left hB1 Entails.rfl))))
    sep_cancel))

/-- Precondition for `rtCleanupClosureAtom` when `STDOUT` is initialized (`[stdout + 56] = 0#32`). -/
@[expose] def rtCleanupInitPre (pl : LinkPlacement) (tp tid closurePtr optPtr handlerVal : BitVec 64)
    (dqTid dqLse dqCl dqHandler dqOnce : Dfrac) (lseFlag : BitVec 8)
    (lineWriterPre dropPre : SepProp) : SepProp :=
  ⌜closurePtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
    (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
    (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64⌝ ∗
  tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 1#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗
  ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗ ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
  ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
  ErrnoOwn ∗ lineWriterPre ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ dropPre

/-- Postcondition for `rtCleanupClosureAtom` when `STDOUT` is initialized. -/
@[expose] def rtCleanupInitPost (pl : LinkPlacement) (tp tid closurePtr optPtr handlerVal : BitVec 64)
    (dqTid dqLse dqCl dqHandler dqOnce : Dfrac) (lseFlag : BitVec 8)
    (lineWriterPost dropPost : SepProp) : SepProp :=
  tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 closurePtr dqCl optPtr ∗ ptsToU8 optPtr .full 0#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 80#64) dqHandler handlerVal ∗
  ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗ ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
  ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
  (∃ₛ padBs : List (BitVec 8), ⌜padBs.length = 7⌝ ∗
    ptsTo (stdoutGlobalAddr pl + 24#64) .full
      (leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 0#64 ++ [0#8] ++ padBs)) ∗
  ErrnoOwn ∗ lineWriterPost ∗ ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ dropPost

/-- `rtCleanupClosureAtom` proof when `STDOUT` is initialized (`[stdout + 56] = 0#32`, `tid ≠ 0#64`),
    threading `ErrnoOwn` sequentially through `drop_glue<LineWriter<StdoutRaw>>` (`+0x138`) and
    `drop_handler` (`+0x18c`). -/
theorem rt_cleanup_closure_init_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp tid closurePtr optPtr handlerVal : BitVec 64)
    (dqTid dqLse dqCl dqHandler dqOnce : Dfrac) (lseFlag : BitVec 8)
    (dropGlueStack dropStack : Nat) (lineWriterPre lineWriterPost dropPre dropPost : SepProp)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") calleeCtx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hdrop_glue : AbiCallOk onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId) calleeCtx
      (dropGlueLineWriterStdoutSpec pl dropGlueStack
        (ErrnoOwn ∗ lineWriterPre) (ErrnoOwn ∗ lineWriterPost)))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") calleeCtx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hdrop : AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id) calleeCtx
      (dropHandlerCallSpec handlerVal dropStack
        (tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ErrnoOwn ∗ dropPre)
        (tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ErrnoOwn ∗ dropPost)))
    (hven_ec : pl.veneerAt rtCleanupClosureAtom.id 0xec = none)
    (hven_138 : pl.veneerAt rtCleanupClosureAtom.id 0x138 = none)
    (hven_178 : pl.veneerAt rtCleanupClosureAtom.id 0x178 = none)
    (hven_18c : pl.veneerAt rtCleanupClosureAtom.id 0x18c = none) :
    AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id)
      (CodeAtomLoaded rtCleanupClosureAtom pl ∗ calleeCtx)
      (onceClosureSpec closurePtr (96 + Nat.max dropGlueStack dropStack)
        (rtCleanupInitPre pl tp tid closurePtr optPtr handlerVal dqTid dqLse dqCl dqHandler dqOnce lseFlag lineWriterPre dropPre)
        (rtCleanupInitPost pl tp tid closurePtr optPtr handlerVal dqTid dqLse dqCl dqHandler dqOnce lseFlag lineWriterPost dropPost)) := by
  let cas4V4 : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1,
    pre := fun args =>
      match args with
      | [.int .w64 _, .int .w64 _, .int .w64 addr] =>
          ⌜addr.toNat % 4 = 0⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 addr .full 0#32
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args, rets with
      | [.int .w64 x0, .int .w64 x1, .int .w64 addr], [.int .w64 r0] =>
          ⌜r0 = (0#32).zeroExtend 64⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 addr .full (if 0#32 == x0.truncate 32 then x1.truncate 32 else 0#32)
      | _, _ => ⌜False⌝
  }
  let dropGlueV4 (padAddr : BitVec 64) : V4CallSpec SepProp := {
    cc := ccId_gpr 1 0,
    pre := fun args => ⌜args = [.int .w64 (stdoutGlobalAddr pl + 24#64)]⌝ ∗
      ErrnoOwn ∗ lineWriterPre ∗ ptsToUninit padAddr 7,
    post := fun _ rets => ⌜rets = []⌝ ∗ ptsToUninit (stdoutGlobalAddr pl + 24#64) 32 ∗
      ErrnoOwn ∗ lineWriterPost ∗
      (∃ₛ padBs : List (BitVec 8), ⌜padBs.length = 7⌝ ∗ ptsTo padAddr .full padBs)
  }
  let swp4V4 : V4CallSpec SepProp := {
    cc := ccId_gpr 2 1,
    pre := fun args =>
      match args with
      | [.int .w64 _, .int .w64 addr] =>
          ⌜addr.toNat % 4 = 0⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 addr .full 1#32
      | _ => ⌜False⌝,
    post := fun args rets =>
      match args, rets with
      | [.int .w64 x0, .int .w64 addr], [.int .w64 r0] =>
          ⌜r0 = (1#32).zeroExtend 64⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 addr .full (x0.truncate 32)
      | _, _ => ⌜False⌝
  }
  let dropV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 1 0,
    pre := fun args => ⌜args = [.int .w64 handlerVal]⌝ ∗
      tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ErrnoOwn ∗ dropPre,
    post := fun _ _ =>
      tpidrOwn .discarded tp ∗ ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ErrnoOwn ∗ dropPost
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s =>
      if s == 0 then stdoutGlobalAddr pl
      else if s == 1 then unixGlobalsAddr pl
      else currentThreadIdTlsOff pl,
    calls := fun sym cc spec =>
      (sym = 0 ∧ cc = ccId_gpr 3 1 ∧ spec = cas4V4) ∨
      (sym = 1 ∧ cc = ccId_gpr 1 0 ∧ ∃ padAddr, spec = dropGlueV4 padAddr) ∨
      (sym = 2 ∧ cc = ccId_gpr 2 1 ∧ spec = swp4V4) ∨
      (sym = 3 ∧ cc = ccId_gpr 1 0 ∧ spec = dropV4),
    callsInd := fun _ _ _ => False
  }
  have hCall0 : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 3 1) spec →
      (CodeAtomLoaded rtCleanupClosureAtom pl ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__aarch64_cas4_acq")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨_, _, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl]
          dsimp only [cas4V4, aarch64Cas4AcqSpec]; exact Entails.rfl)
        (fun rb rb' => by
          rw [show readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] from rfl,
              show readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [cas4V4, aarch64Cas4AcqSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx0', _⟩
          exact pure_sepConj_intro_left hx0' Entails.rfl)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hcas4)
    · nomatch h
    · nomatch h
    · nomatch h
  have hCall1 : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 1 0) spec →
      (CodeAtomLoaded rtCleanupClosureAtom pl ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr dropGlueLineWriterStdoutAtomId)
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 0 dropGlueStack .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨_, _, padAddr, rfl⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc1_0 dropGlueStack .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] from rfl]
          dsimp only [dropGlueV4, dropGlueLineWriterStdoutSpec]
          apply pure_sepConj_elim_left; intro h
          have hx0 : rb.x0 = stdoutGlobalAddr pl + 24#64 := by simpa using h
          refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hx0 Entails.rfl))
          sep_cancel)
        (fun _ rb' => by
          rw [show readCallConvRets cc1_0 rb' = [] from rfl]
          dsimp only [dropGlueV4, dropGlueLineWriterStdoutSpec]
          refine Entails.trans ?_ (pure_sepConj_intro_left rfl Entails.rfl)
          sep_cancel)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
          (abiCallOk_frame_materialize_uninit padAddr 7 hdrop_glue))
    · nomatch h
    · nomatch h
  have hCall2 : ∀ spec : V4CallSpec SepProp, envCtx.calls 2 (ccId_gpr 2 1) spec →
      (CodeAtomLoaded rtCleanupClosureAtom pl ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "__aarch64_swp4_rel")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 0 .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _, _⟩
    · nomatch h
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc2_1 0 .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] from rfl]
          dsimp only [swp4V4, aarch64Swp4RelSpec]; exact Entails.rfl)
        (fun rb rb' => by
          rw [show readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] from rfl,
              show readCallConvRets cc2_1 rb' = [.int .w64 rb'.x0] from rfl]
          dsimp only [swp4V4, aarch64Swp4RelSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx0', _⟩
          exact pure_sepConj_intro_left hx0' Entails.rfl)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hswp4)
    · nomatch h
  have hCall3 : ∀ spec : V4CallSpec SepProp, envCtx.calls 3 (ccId_gpr 1 0) spec →
      (CodeAtomLoaded rtCleanupClosureAtom pl ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr dropHandlerAtom.id)
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 0 dropStack .sysv) spec) := by
    intro spec hc
    rcases hc with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, rfl⟩
    · nomatch h
    · nomatch h
    · nomatch h
    · exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc1_0 dropStack .sysv) (Nat.le_refl _)
        (fun rb => by
          rw [show readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] from rfl]
          dsimp only [dropV4, dropHandlerCallSpec]
          apply pure_sepConj_elim_left; intro h
          have hx0 : rb.x0 = handlerVal := by simpa using h
          exact pure_sepConj_intro_left hx0 Entails.rfl)
        (fun _ _ => Entails.rfl)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hdrop)
  have hLower := rtCleanupClosureInit_lower_l2 (envCtx := envCtx) dropGlueStack dropStack
    (sepConj_elim_left _ _) hven_ec hven_138 hven_178 hven_18c rfl rfl rfl
    hCall0 hCall1 hCall2 hCall3
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 1 0,
    pre := fun args => ⌜args = [.int .w64 closurePtr]⌝ ∗
      rtCleanupInitPre pl tp tid closurePtr optPtr handlerVal dqTid dqLse dqCl dqHandler dqOnce lseFlag lineWriterPre dropPre,
    post := fun _ _ =>
      rtCleanupInitPost pl tp tid closurePtr optPtr handlerVal dqTid dqLse dqCl dqHandler dqOnce lseFlag lineWriterPost dropPost
  }
  have hTpOk := abiCallOk_of_abiLowerSoundTermTpidrWith_withTpidr tp v4Spec hLower (by
    intro args ab hAb
    have hAbRel := cleanup_ab_rel hAb
    dsimp only [v4Spec, rtCleanupInitPre, rtCleanupInitPost, allocaRes, allocaResAux,
      rtCleanupClosureInit_l2, ptsToU64, ptsToU32, ptsToU8]
    refine Entails.trans (by sep_cancel : _ ⊢
      ⌜args = [.int .w64 closurePtr]⌝ ∗
      ⌜closurePtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
        (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
        (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 88 ≤ 2 ^ 64⌝ ∗
      ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ⌜(ab 1).toNat + 8 ≤ 2 ^ 64⌝ ∗
      (tpidrOwn .discarded tp ∗ ptsTo (tp + currentThreadIdTlsOff pl) dqTid (leBytes64 tid) ∗
        ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
        ptsTo closurePtr dqCl (leBytes64 optPtr) ∗ ptsTo optPtr .full [1#8] ∗
        ptsTo (unixGlobalsAddr pl + 80#64) dqHandler (leBytes64 handlerVal) ∗
        ptsTo (stdoutGlobalAddr pl) .full (leBytes64 0#64) ∗
        ptsTo (stdoutGlobalAddr pl + 8#64) .full (leBytes32 0#32) ∗
        ptsTo (stdoutGlobalAddr pl + 12#64) .full (leBytes32 0#32) ∗
        ptsTo (stdoutGlobalAddr pl + 16#64) .full (leBytes64 0#64) ∗
        ErrnoOwn ∗ lineWriterPre ∗ ptsTo (stdoutGlobalAddr pl + 56#64) dqOnce (leBytes32 0#32) ∗
        dropPre ∗ ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 1) 8)) ?_
    apply pure_sepConj_elim_left; rintro rfl
    apply pure_sepConj_elim_left; rintro ⟨_, htid_ne0, _, hstd_al, hstd_bnd, _, _⟩
    apply pure_sepConj_elim_left; intro hB0
    apply pure_sepConj_elim_left; intro hB1
    have hstd56_mask := stdout56_align_mask hstd_al hstd_bnd
    have hstd8_al : (stdoutGlobalAddr pl + 8#64).toNat % 4 = 0 := by bv_omega
    rw [split_uninit8_at4 (ab 1), split_uninit32_lw (ab 0)]
    -- Block 0: env = [.int .w64 closurePtr]
    apply wpBlockTerm_step_erased (blk := rtCleanupClosureInit_l2.blocks[0]!) (hBlk := rfl)
    apply wpOps_pure_eq (.int .w64 (ab 0 + 32#64)) rfl
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo closurePtr dqCl (leBytes64 optPtr) ∗ _) ?_
    apply wpOps_load_eq closurePtr dqCl (leBytes64 optPtr) (.int .w64 optPtr) rfl rfl (decodeLE_w64 optPtr)
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo optPtr .full [1#8] ∗ _) ?_
    apply wpOps_load_eq optPtr .full [1#8] (.int .w8 1#8) rfl rfl (decodeLE_w8 1#8)
    apply wpOps_pure_eq (.int .w8 0#8) rfl
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo optPtr .full [1#8] ∗ _) ?_
    apply wpOps_store_full_eq optPtr [1#8] [0#8] rfl rfl (encodeLE_w8 0#8)
    apply wpOps_pure_eq (.int .w32 1#32) rfl
    apply wpOps_pure_eq (.int .w32 1#32) rfl
    apply wpOps_pure_eq (.bool false) rfl
    apply wpOps_nil_erased (A := arm64V4Arch)
    apply wpTerm_condBr_false [.int .w64 (ab 0 + 32#64)] rfl rfl
    -- Block 1: env = [.int .w64 (ab 0 + 32#64)]
    apply wpBlockTerm_step_erased (blk := rtCleanupClosureInit_l2.blocks[1]!) (hBlk := rfl)
    apply wpOps_pure_eq (.int .w64 0x1c#64) rfl
    apply wpOps_pure_eq (.int .w64 (ab 1 + 4#64)) (by
      change Val.int .w64 (ab 0 + 32#64 + 0x1c#64) = Val.int .w64 (ab 1 + 4#64); rw [hAbRel])
    apply wpOps_pure_eq (.int .w8 0#8) rfl
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 1 + 4#64) MemW.w8.bytes ∗ _) ?_
    apply wpOps_store_uninit_eq (ab 1 + 4#64) [0#8] rfl (encodeLE_w8 0#8)
    apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl + 56#64)) rfl
    apply wpOps_pure_eq (.int .w64 3#64) rfl
    apply wpOps_pure_eq (.int .w64 0#64) (by
      change Val.int .w64 ((stdoutGlobalAddr pl + 56#64) &&& 3#64) = Val.int .w64 0#64; rw [hstd56_mask])
    apply wpOps_pure_eq (.int .w64 0#64) rfl
    apply wpOps_pure_eq (.bool true) rfl
    apply wpOps_assert_erased (A := arm64V4Arch) rfl
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (stdoutGlobalAddr pl + 56#64) dqOnce (leBytes32 0#32) ∗ _) ?_
    apply wpOps_loadAtm_eq (stdoutGlobalAddr pl + 56#64) dqOnce (leBytes32 0#32) (.int .w32 0#32) rfl rfl (decodeLE_w32 0#32)
    apply wpOps_pure_eq (.int .w32 0#32) rfl
    apply wpOps_pure_eq (.bool false) rfl
    apply wpOps_nil_erased (A := arm64V4Arch)
    apply wpTerm_condBr_false [.int .w64 (ab 0 + 32#64)] rfl rfl
    -- Block 2: env = [.int .w64 (ab 0 + 32#64)]
    apply wpBlockTerm_step_erased (blk := rtCleanupClosureInit_l2.blocks[2]!) (hBlk := rfl)
    apply wpOps_pure_eq (.int .w64 0x1c#64) rfl
    apply wpOps_pure_eq (.int .w64 (ab 1 + 4#64)) (by
      change Val.int .w64 (ab 0 + 32#64 + 0x1c#64) = Val.int .w64 (ab 1 + 4#64); rw [hAbRel])
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (ab 1 + 4#64) .full [0#8] ∗ _) ?_
    apply wpOps_load_eq (ab 1 + 4#64) .full [0#8] (.int .w8 0#8) rfl rfl (decodeLE_w8 0#8)
    apply wpOps_pure_eq (.int .w64 0#64) rfl
    apply wpOps_pure_eq (.int .w64 1#64) rfl
    apply wpOps_pure_eq (.int .w64 0#64) (by
      change Val.int .w64 (0#64 &&& 1#64) = Val.int .w64 0#64; rw [BitVec.zero_and])
    apply wpOps_pure_eq (.int .w64 0#64) rfl
    apply wpOps_pure_eq (.bool false) rfl
    apply wpOps_nil_erased (A := arm64V4Arch)
    apply wpTerm_condBr_false [] rfl rfl
    -- Block 3: TLS load
    apply wpBlockTerm_step_erased (blk := rtCleanupClosureInit_l2.blocks[3]!) (hBlk := rfl)
    apply wpOps_pure_eq (.int .w64 (currentThreadIdTlsOff pl)) (by
      change Val.int .w64 (currentThreadIdTlsOff pl + 0#64) = Val.int .w64 (currentThreadIdTlsOff pl)
      rw [BitVec.add_zero])
    apply wpOps_pure_eq (.int .w64 tp) rfl
    apply wpOps_pure_eq (.int .w64 (tp + currentThreadIdTlsOff pl)) rfl
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (tp + currentThreadIdTlsOff pl) dqTid (leBytes64 tid) ∗ _) ?_
    apply wpOps_load_eq (tp + currentThreadIdTlsOff pl) dqTid (leBytes64 tid) (.int .w64 tid) rfl rfl (decodeLE_w64 tid)
    apply wpOps_pure_eq (.int .w64 0#64) rfl
    apply wpOps_pure_eq (.bool false) (by
      change Val.bool (tid == 0#64) = Val.bool false; rw [beq_false_of_ne htid_ne0])
    apply wpOps_nil_erased (A := arm64V4Arch)
    apply wpTerm_condBr_false [.int .w64 tid] rfl rfl
    -- Block 4: check owner == tid
    apply wpBlockTerm_step_erased (blk := rtCleanupClosureInit_l2.blocks[4]!) (hBlk := rfl)
    apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl)) (by
      change Val.int .w64 (stdoutGlobalAddr pl + 0#64) = Val.int .w64 (stdoutGlobalAddr pl); rw [BitVec.add_zero])
    apply wpOps_pure_eq (.int .w64 0xfffffffffffff000#64) rfl
    apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl &&& 0xfffffffffffff000#64)) rfl
    apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl)) (by
      change Val.int .w64 (stdoutGlobalAddr pl + 0#64) = Val.int .w64 (stdoutGlobalAddr pl); rw [BitVec.add_zero])
    apply wpOps_pure_eq (.int .w64 0xfff#64) rfl
    apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl &&& 0xfff#64)) rfl
    apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl)) (by
      change Val.int .w64 ((stdoutGlobalAddr pl &&& 0xfffffffffffff000#64) +
        (stdoutGlobalAddr pl &&& 0xfff#64)) = Val.int .w64 (stdoutGlobalAddr pl)
      rw [bv_page_lo12_add])
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (stdoutGlobalAddr pl) .full (leBytes64 0#64) ∗ _) ?_
    apply wpOps_load_eq (stdoutGlobalAddr pl) .full (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_w64 0#64)
    apply wpOps_pure_eq (.bool true) (by
      change Val.bool (tid != 0#64) = Val.bool true; rw [bne_iff_ne.mpr htid_ne0])
    apply wpOps_nil_erased (A := arm64V4Arch)
    apply wpTerm_condBr_true [.int .w64 (stdoutGlobalAddr pl &&& 0xfffffffffffff000#64), .int .w64 tid] rfl rfl
    -- Block 7: __aarch64_cas4_acq
    apply wpBlockTerm_step_erased (blk := rtCleanupClosureInit_l2.blocks[7]!) (hBlk := rfl)
    apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl + 8#64)) rfl
    apply wpOps_pure_eq (.int .w32 0#32) rfl
    apply wpOps_pure_eq (.int .w32 0#32) rfl
    apply wpOps_pure_eq (.int .w32 0#32) rfl
    apply wpOps_pure_eq (.int .w64 0#64) rfl
    apply wpOps_pure_eq (.int .w32 1#32) rfl
    apply wpOps_pure_eq (.int .w64 1#64) rfl
    refine Entails.trans (by
      sep_frame; exact Entails.rfl : _ ⊢
        (ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
         ptsTo (stdoutGlobalAddr pl + 8#64) .full (leBytes32 0#32)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (by
      dsimp only [cas4V4, ptsToU8, ptsToU32]
      exact pure_sepConj_intro_left hstd8_al Entails.rfl :
        (ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
         ptsTo (stdoutGlobalAddr pl + 8#64) .full (leBytes32 0#32)) ⊢
          cas4V4.pre [.int .w64 0#64, .int .w64 1#64, .int .w64 (stdoutGlobalAddr pl + 8#64)])) ?_
    apply wpOps_call_eq cas4V4 [.int .w64 0#64, .int .w64 1#64, .int .w64 (stdoutGlobalAddr pl + 8#64)] rfl (Or.inl ⟨rfl, rfl, rfl⟩)
    intro retVals
    cases retVals with
    | nil => dsimp only [cas4V4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
    | cons r0 rs =>
      cases rs with
      | cons _ _ =>
        cases r0 with
        | bool _ | v128 _ =>
          dsimp only [cas4V4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
        | int w _ =>
          cases w <;> (dsimp only [cas4V4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))
      | nil =>
        cases r0 with
        | bool _ | v128 _ =>
          dsimp only [cas4V4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
        | int w r0v =>
          cases w with
          | w8 | w16 | w32 =>
            dsimp only [cas4V4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
          | w64 =>
            dsimp only [cas4V4, ptsToU8, ptsToU32]
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜r0v = (0#32).zeroExtend 64⌝ ∗ _) ?_
            apply pure_sepConj_elim_left; rintro rfl
            apply wpOps_pure_eq (.int .w32 0#32) rfl
            apply wpOps_pure_eq (.int .w32 0#32) rfl
            apply wpOps_pure_eq (.bool false) rfl
            apply wpOps_nil_erased (A := arm64V4Arch)
            apply wpTerm_condBr_false [.int .w64 (stdoutGlobalAddr pl &&& 0xfffffffffffff000#64), .int .w64 tid] rfl rfl
            -- Block 8
            apply wpBlockTerm_step_erased (blk := rtCleanupClosureInit_l2.blocks[8]!) (hBlk := rfl)
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl)) (by
              change Val.int .w64 (stdoutGlobalAddr pl + 0#64) = Val.int .w64 (stdoutGlobalAddr pl); rw [BitVec.add_zero])
            apply wpOps_pure_eq (.int .w64 0xfff#64) rfl
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl &&& 0xfff#64)) rfl
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl)) (by
              change Val.int .w64 ((stdoutGlobalAddr pl &&& 0xfffffffffffff000#64) +
                (stdoutGlobalAddr pl &&& 0xfff#64)) = Val.int .w64 (stdoutGlobalAddr pl)
              rw [bv_page_lo12_add])
            apply wpOps_pure_eq (.int .w32 1#32) rfl
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl + 12#64)) rfl
            apply wpOps_pure_eq (.int .w64 (ab 0 + 16#64)) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 (ab 0)) (by
              change Val.int .w64 (ab 0 + 0#64) = Val.int .w64 (ab 0); rw [BitVec.add_zero])
            apply wpOps_pure_eq (.int .w64 4#64) rfl
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl + 16#64)) (by
              change Val.int .w64 (stdoutGlobalAddr pl + 12#64 + 4#64) = Val.int .w64 (stdoutGlobalAddr pl + 16#64)
              congr 1; bv_omega)
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (stdoutGlobalAddr pl) .full (leBytes64 0#64) ∗ _) ?_
            apply wpOps_store_full_eq (stdoutGlobalAddr pl) (leBytes64 0#64) (leBytes64 tid) rfl rfl (encodeLE_w64 tid)
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 16#64) MemW.w64.bytes ∗ _) ?_
            apply wpOps_store_uninit_eq (ab 0 + 16#64) (leBytes64 0#64) rfl (encodeLE_w64 0#64)
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (stdoutGlobalAddr pl + 12#64) .full (leBytes32 0#32) ∗ _) ?_
            apply wpOps_store_full_eq (stdoutGlobalAddr pl + 12#64) (leBytes32 0#32) (leBytes32 1#32) rfl rfl (encodeLE_w32 1#32)
            apply wpOps_pure_eq (.v128 0x00000000000000010000000000000000#128) rfl
            have hq0_bytes : Val.encodeLE .w128 (.v128 0x00000000000000010000000000000000#128) =
                leBytes64 0#64 ++ leBytes64 1#64 := by decide
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0) MemW.w128.bytes ∗ _) ?_
            apply wpOps_store_uninit_eq (ab 0) (leBytes64 0#64 ++ leBytes64 1#64) rfl hq0_bytes
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (stdoutGlobalAddr pl + 16#64) .full (leBytes64 0#64) ∗ _) ?_
            apply wpOps_load_eq (stdoutGlobalAddr pl + 16#64) .full (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_w64 0#64)
            apply wpOps_pure_eq (.int .w64 (ab 0 + 24#64)) rfl
            apply wpOps_pure_eq (.int .w8 0#8) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.bool false) rfl
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (ab 0 + 24#64) MemW.w8.bytes ∗ _) ?_
            apply wpOps_store_uninit_eq (ab 0 + 24#64) [0#8] rfl (encodeLE_w8 0#8)
            apply wpOps_nil_erased (A := arm64V4Arch)
            apply wpTerm_condBr_false [.int .w64 (stdoutGlobalAddr pl + 12#64)] rfl rfl
            -- Block 9
            apply wpBlockTerm_step_erased (blk := rtCleanupClosureInit_l2.blocks[9]!) (hBlk := rfl)
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl + 16#64)) rfl
            apply wpOps_pure_eq (.int .w64 0xffffffffffffffff#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl + 16#64)) (by
              change Val.int .w64 (0#64 ||| (stdoutGlobalAddr pl + 16#64)) = Val.int .w64 (stdoutGlobalAddr pl + 16#64)
              rw [BitVec.zero_or])
            apply wpOps_pure_eq (.int .w64 8#64) rfl
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl + 24#64)) (by
              change Val.int .w64 (stdoutGlobalAddr pl + 16#64 + 8#64) = Val.int .w64 (stdoutGlobalAddr pl + 24#64)
              congr 1; bv_omega)
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (stdoutGlobalAddr pl + 16#64) .full (leBytes64 0#64) ∗ _) ?_
            apply wpOps_store_full_eq (stdoutGlobalAddr pl + 16#64) (leBytes64 0#64) (leBytes64 0xffffffffffffffff#64) rfl rfl (encodeLE_w64 0xffffffffffffffff#64)
            refine Entails.trans (by
              sep_frame; exact Entails.rfl : _ ⊢
                (ErrnoOwn ∗ lineWriterPre ∗ ptsToUninit (ab 0 + 25#64) 7) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ (by
              dsimp only [dropGlueV4]
              exact pure_sepConj_intro_left rfl Entails.rfl :
                (ErrnoOwn ∗ lineWriterPre ∗ ptsToUninit (ab 0 + 25#64) 7) ⊢
                  (dropGlueV4 (ab 0 + 25#64)).pre [.int .w64 (stdoutGlobalAddr pl + 24#64)])) ?_
            apply wpOps_call_eq (dropGlueV4 (ab 0 + 25#64)) [.int .w64 (stdoutGlobalAddr pl + 24#64)] rfl
              (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 25#64, rfl⟩))
            intro retDg
            dsimp only [dropGlueV4]
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜retDg = []⌝ ∗ _) ?_
            apply pure_sepConj_elim_left; rintro rfl
            dsimp only [List.reverse_nil, List.nil_append]
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
              (∃ₛ padBs : List (BitVec 8), ⌜padBs.length = 7⌝ ∗ ptsTo (ab 0 + 25#64) .full padBs) ∗ _) ?_
            rw [sepExists_sepConj_left]
            apply sepExists_elim; intro padBs
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜padBs.length = 7⌝ ∗ _) ?_
            apply pure_sepConj_elim_left; intro hpad
            have hstack16 := merge_lw_stack16 (ab 0) padBs hpad
            have hstack16_len : (leBytes64 0#64 ++ [0#8] ++ padBs).length = MemW.w128.bytes := by
              simp [leBytes64, MemW.bytes, hpad]
            have hq0_len : (leBytes64 0#64 ++ leBytes64 1#64).length = MemW.w128.bytes := by decide
            apply wpOps_pure_eq (.int .w64 (ab 0)) (by
              change Val.int .w64 (ab 0 + 0#64) = Val.int .w64 (ab 0); rw [BitVec.add_zero])
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗ _) ?_
            apply wpOps_load_eq (ab 0) .full (leBytes64 0#64 ++ leBytes64 1#64)
              (Val.decodeLE .w128 (leBytes64 0#64 ++ leBytes64 1#64)) rfl hq0_len rfl
            apply wpOps_pure_eq (.int .w64 16#64) rfl
            apply wpOps_pure_eq (.int .w64 (ab 0 + 16#64)) rfl
            refine Entails.trans (by
              rw [← hstack16]; sep_frame; exact Entails.rfl : _ ⊢ ptsTo (ab 0 + 16#64) .full (leBytes64 0#64 ++ [0#8] ++ padBs) ∗ _) ?_
            apply wpOps_load_eq (ab 0 + 16#64) .full (leBytes64 0#64 ++ [0#8] ++ padBs)
              (Val.decodeLE .w128 (leBytes64 0#64 ++ [0#8] ++ padBs)) rfl hstack16_len rfl
            apply wpOps_pure_eq (.int .w64 4#64) rfl
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl + 16#64)) (by
              change Val.int .w64 (stdoutGlobalAddr pl + 12#64 + 4#64) = Val.int .w64 (stdoutGlobalAddr pl + 16#64)
              congr 1; bv_omega)
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (stdoutGlobalAddr pl + 16#64) .full (leBytes64 0xffffffffffffffff#64) ∗ _) ?_
            apply wpOps_load_eq (stdoutGlobalAddr pl + 16#64) .full (leBytes64 0xffffffffffffffff#64)
              (.int .w64 0xffffffffffffffff#64) rfl rfl (decodeLE_w64 0xffffffffffffffff#64)
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (stdoutGlobalAddr pl + 12#64) .full (leBytes32 1#32) ∗ _) ?_
            apply wpOps_load_eq (stdoutGlobalAddr pl + 12#64) .full (leBytes32 1#32)
              (.int .w32 1#32) rfl rfl (decodeLE_w32 1#32)
            apply wpOps_pure_eq (.int .w64 1#64) rfl
            apply wpOps_pure_eq (.int .w64 0#64) (by
              change Val.int .w64 (0xffffffffffffffff#64 + 1#64) = Val.int .w64 0#64; congr 1)
            apply wpOps_pure_eq (.int .w32 1#32) rfl
            apply wpOps_pure_eq (.int .w32 0#32) (by
              change Val.int .w32 (1#32 - 1#32) = Val.int .w32 0#32; congr 1)
            apply wpOps_pure_eq (.int .w64 12#64) rfl
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl + 24#64)) (by
              change Val.int .w64 (stdoutGlobalAddr pl + 12#64 + 12#64) = Val.int .w64 (stdoutGlobalAddr pl + 24#64)
              congr 1; bv_omega)
            have hstd24_split := ptsToUninit_add (addr := stdoutGlobalAddr pl + 24#64) (m := 16) (n := 16) (by decide)
            have hstd40 : stdoutGlobalAddr pl + 24#64 + 16#64 = stdoutGlobalAddr pl + 40#64 := by bv_omega
            rw [hstd40] at hstd24_split
            rw [hstd24_split]
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (stdoutGlobalAddr pl + 24#64) MemW.w128.bytes ∗ _) ?_
            apply wpOps_store_uninit_eq (stdoutGlobalAddr pl + 24#64) (leBytes64 0#64 ++ leBytes64 1#64) rfl
              (Val.encodeLE_decodeLE .w128 hq0_len)
            apply wpOps_pure_eq (.int .w64 28#64) rfl
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl + 40#64)) (by
              change Val.int .w64 (stdoutGlobalAddr pl + 12#64 + 28#64) = Val.int .w64 (stdoutGlobalAddr pl + 40#64)
              congr 1; bv_omega)
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToUninit (stdoutGlobalAddr pl + 40#64) MemW.w128.bytes ∗ _) ?_
            apply wpOps_store_uninit_eq (stdoutGlobalAddr pl + 40#64) (leBytes64 0#64 ++ [0#8] ++ padBs) rfl
              (Val.encodeLE_decodeLE .w128 hstack16_len)
            apply wpOps_pure_eq (.int .w64 4#64) rfl
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl + 16#64)) (by
              change Val.int .w64 (stdoutGlobalAddr pl + 12#64 + 4#64) = Val.int .w64 (stdoutGlobalAddr pl + 16#64)
              congr 1; bv_omega)
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (stdoutGlobalAddr pl + 16#64) .full (leBytes64 0xffffffffffffffff#64) ∗ _) ?_
            apply wpOps_store_full_eq (stdoutGlobalAddr pl + 16#64) (leBytes64 0xffffffffffffffff#64) (leBytes64 0#64) rfl rfl (encodeLE_w64 0#64)
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (stdoutGlobalAddr pl + 12#64) .full (leBytes32 1#32) ∗ _) ?_
            apply wpOps_store_full_eq (stdoutGlobalAddr pl + 12#64) (leBytes32 1#32) (leBytes32 0#32) rfl rfl (encodeLE_w32 0#32)
            apply wpOps_pure_eq (.bool false) rfl
            apply wpOps_nil_erased (A := arm64V4Arch)
            apply wpTerm_condBr_false [] rfl rfl
            -- Block 10: __aarch64_swp4_rel
            apply wpBlockTerm_step_erased (blk := rtCleanupClosureInit_l2.blocks[10]!) (hBlk := rfl)
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl)) (by
              change Val.int .w64 (stdoutGlobalAddr pl + 0#64) = Val.int .w64 (stdoutGlobalAddr pl); rw [BitVec.add_zero])
            apply wpOps_pure_eq (.int .w32 0#32) rfl
            apply wpOps_pure_eq (.int .w32 0#32) rfl
            apply wpOps_pure_eq (.int .w32 0#32) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            apply wpOps_pure_eq (.int .w64 8#64) rfl
            apply wpOps_pure_eq (.int .w64 (stdoutGlobalAddr pl + 8#64)) rfl
            apply wpOps_pure_eq (.int .w64 0#64) rfl
            refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (stdoutGlobalAddr pl) .full (leBytes64 tid) ∗ _) ?_
            apply wpOps_store_full_eq (stdoutGlobalAddr pl) (leBytes64 tid) (leBytes64 0#64) rfl rfl (encodeLE_w64 0#64)
            refine Entails.trans (by
              sep_frame; exact Entails.rfl : _ ⊢
                (ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
                 ptsTo (stdoutGlobalAddr pl + 8#64) .full (leBytes32 1#32)) ∗ _) ?_
            refine Entails.trans (sepConj_mono_left _ (by
              dsimp only [swp4V4, ptsToU8, ptsToU32]
              exact pure_sepConj_intro_left hstd8_al Entails.rfl :
                (ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
                 ptsTo (stdoutGlobalAddr pl + 8#64) .full (leBytes32 1#32)) ⊢
                  swp4V4.pre [.int .w64 0#64, .int .w64 (stdoutGlobalAddr pl + 8#64)])) ?_
            apply wpOps_call_eq swp4V4 [.int .w64 0#64, .int .w64 (stdoutGlobalAddr pl + 8#64)] rfl
              (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
            intro retVals2
            cases retVals2 with
            | nil => dsimp only [swp4V4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
            | cons r1 rs1 =>
              cases rs1 with
              | cons _ _ =>
                cases r1 with
                | bool _ | v128 _ =>
                  dsimp only [swp4V4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                | int w _ =>
                  cases w <;> (dsimp only [swp4V4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim))
              | nil =>
                cases r1 with
                | bool _ | v128 _ =>
                  dsimp only [swp4V4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                | int w1 r1v =>
                  cases w1 with
                  | w8 | w16 | w32 =>
                    dsimp only [swp4V4]; exact Entails.trans (sepConj_elim_right _ _) (pure_elim False.elim)
                  | w64 =>
                    dsimp only [swp4V4, ptsToU8, ptsToU32]
                    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ⌜r1v = (1#32).zeroExtend 64⌝ ∗ _) ?_
                    apply pure_sepConj_elim_left; rintro rfl
                    apply wpOps_pure_eq (.int .w32 1#32) rfl
                    apply wpOps_pure_eq (.int .w32 2#32) rfl
                    apply wpOps_pure_eq (.bool false) rfl
                    apply wpOps_nil_erased (A := arm64V4Arch)
                    apply wpTerm_condBr_false [] rfl rfl
                    -- Block 11: drop_handler
                    apply wpBlockTerm_step_erased (blk := rtCleanupClosureInit_l2.blocks[11]!) (hBlk := rfl)
                    apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 80#64)) rfl
                    apply wpOps_pure_eq (.int .w64 0xfffffffffffff000#64) rfl
                    apply wpOps_pure_eq (.int .w64 ((unixGlobalsAddr pl + 80#64) &&& 0xfffffffffffff000#64)) rfl
                    apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 80#64)) rfl
                    apply wpOps_pure_eq (.int .w64 0xfff#64) rfl
                    apply wpOps_pure_eq (.int .w64 ((unixGlobalsAddr pl + 80#64) &&& 0xfff#64)) rfl
                    apply wpOps_pure_eq (.int .w64 (unixGlobalsAddr pl + 80#64)) (by
                      change Val.int .w64 (((unixGlobalsAddr pl + 80#64) &&& 0xfffffffffffff000#64) +
                        ((unixGlobalsAddr pl + 80#64) &&& 0xfff#64)) = Val.int .w64 (unixGlobalsAddr pl + 80#64)
                      rw [bv_page_lo12_add])
                    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (unixGlobalsAddr pl + 80#64) dqHandler (leBytes64 handlerVal) ∗ _) ?_
                    apply wpOps_load_eq (unixGlobalsAddr pl + 80#64) dqHandler (leBytes64 handlerVal) (.int .w64 handlerVal) rfl rfl (decodeLE_w64 handlerVal)
                    refine Entails.trans (by
                      sep_frame; exact Entails.rfl : _ ⊢
                        (tpidrOwn .discarded tp ∗ ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
                         ErrnoOwn ∗ dropPre) ∗ _) ?_
                    refine Entails.trans (sepConj_mono_left _ (by
                      dsimp only [dropV4, ptsToU8]; exact pure_sepConj_intro_left rfl Entails.rfl :
                        (tpidrOwn .discarded tp ∗ ptsTo (pl.symAddr "__aarch64_have_lse_atomics") dqLse [lseFlag] ∗
                         ErrnoOwn ∗ dropPre) ⊢ dropV4.pre [.int .w64 handlerVal])) ?_
                    apply wpOps_call_eq dropV4 [.int .w64 handlerVal] rfl
                      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
                    intro _
                    dsimp only [dropV4, ptsToU8]
                    apply wpOps_nil_erased (A := arm64V4Arch)
                    apply wpTerm_ret_eq [] rfl
                    have hgl32 := merge_lw_global32_v4 (stdoutGlobalAddr pl + 24#64) padBs hpad
                    rw [show stdoutGlobalAddr pl + 24#64 + 16#64 = stdoutGlobalAddr pl + 40#64 by bv_omega] at hgl32
                    have hreclaim0 := reclaim_uninit32_two16 (ab 0) (leBytes64 0#64 ++ leBytes64 1#64)
                      (leBytes64 0#64 ++ [0#8] ++ padBs) hq0_len hstack16_len
                    have hreclaimBoth :
                        ((ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
                            ptsTo (ab 0 + 16#64) .full (leBytes64 0#64 ++ [0#8] ++ padBs)) ∗
                          ptsTo (ab 1 + 4#64) .full [0#8]) ⊢
                        |==> (ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 1 + 4#64) 1) :=
                      Entails.trans (sepConj_mono hreclaim0 (ptsTo_uninit_of_full (ab 1 + 4#64) [0#8])) (bupd_sepConj _ _)
                    refine Entails.trans (by
                      sep_frame; exact Entails.rfl : _ ⊢
                        ((ptsTo (ab 0) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
                            ptsTo (ab 0 + 16#64) .full (leBytes64 0#64 ++ [0#8] ++ padBs)) ∗
                          ptsTo (ab 1 + 4#64) .full [0#8]) ∗ _) ?_
                    refine Entails.trans (sepConj_mono_left _ hreclaimBoth) ?_
                    refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by
                      rw [← split_uninit32_lw (ab 0)]
                      refine Entails.trans ?_ (sepConj_mono_left _
                        (pure_sepConj_intro_left hB0 (sepConj_mono_right _ (pure_sepConj_intro_left hB1 Entails.rfl))))
                      refine Entails.trans (by
                        sep_frame; exact Entails.rfl : _ ⊢
                          (ptsTo (stdoutGlobalAddr pl + 24#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
                            ptsTo (stdoutGlobalAddr pl + 40#64) .full (leBytes64 0#64 ++ [0#8] ++ padBs)) ∗ _) ?_
                      refine Entails.trans (sepConj_mono_left _ hgl32) ?_
                      sep_cancel)))
  refine AbiCallOk.conseq ?_ ?_ ?_ hTpOk
  · exact Nat.le_refl _
  · intro rb
    dsimp only [onceClosureSpec, v4Spec]
    rw [show readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] from rfl]
    apply pure_sepConj_elim_left; intro hx0
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left (by rw [hx0]) Entails.rfl))
    have hdup : tpidrOwn .discarded tp = (tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp) :=
      pers_dup (tpidrOwn .discarded tp)
    dsimp only [rtCleanupInitPre]
    rw [hdup]
    sep_cancel
  · intro _ _
    dsimp only [onceClosureSpec, v4Spec]
    sep_cancel

/-- `rtCleanupVtableShimAtom` proof forwarding any `onceClosureSpec` on `rtCleanupClosureAtom`. -/
theorem rt_cleanup_vtable_shim_ok_of_closure (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (shimPtr optPtr : BitVec 64) (dqShim : Dfrac) (closureStack : Nat) (bodyPre bodyPost : SepProp)
    (hclosure : ∀ closurePtr : BitVec 64, closurePtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.atomAddr rtCleanupClosureAtom.id) calleeCtx
        (onceClosureSpec closurePtr closureStack
          (ptsToU64 closurePtr .full optPtr ∗ bodyPre) (ptsToU64 closurePtr .full optPtr ∗ bodyPost)))
    (hven_18 : pl.veneerAt rtCleanupVtableShimAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.atomAddr rtCleanupVtableShimAtom.id)
      (CodeAtomLoaded rtCleanupVtableShimAtom pl ∗ calleeCtx)
      (rtCleanupVtableShimSpec shimPtr optPtr dqShim closureStack bodyPre bodyPost) := by
  let callV4 (closurePtr : BitVec 64) : V4CallSpec SepProp := {
    cc := ccId_gpr 1 0,
    pre := fun args => ⌜args = [.int .w64 closurePtr]⌝ ∗ ptsToU64 closurePtr .full optPtr ∗ bodyPre,
    post := fun _ _ => ptsToU64 closurePtr .full optPtr ∗ bodyPost
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64,
    calls := fun sym cc spec =>
      sym = 0 ∧ cc = ccId_gpr 1 0 ∧ ∃ closurePtr : BitVec 64, closurePtr.toNat % 8 = 0 ∧ spec = callV4 closurePtr,
    callsInd := fun _ _ _ => False
  }
  have hCall : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 1 0) spec →
      (CodeAtomLoaded rtCleanupVtableShimAtom pl ∗ calleeCtx) ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr rtCleanupClosureAtom.id)
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 0 closureStack .sysv) spec) := by
    rintro spec ⟨_, _, closurePtr, hAl, rfl⟩
    exact fnSpecAt_of_abiCallOk_v4 (callConvToCallSig?_cc1_0 closureStack .sysv) (Nat.le_refl _)
      (fun rb => by
        rw [show readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] from rfl]
        dsimp only [callV4, onceClosureSpec]
        apply pure_sepConj_elim_left; intro h
        have hx0 : rb.x0 = closurePtr := by simpa using h
        exact pure_sepConj_intro_left hx0 Entails.rfl)
      (fun _ _ => Entails.rfl)
      (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hclosure closurePtr hAl))
  have hLower := rtCleanupVtableShim_lower_l2 (envCtx := envCtx) closureStack
    (sepConj_elim_left _ _) hven_18 hCall
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 1 0,
    pre := fun args => ⌜args = [.int .w64 shimPtr]⌝ ∗ ptsToU64 shimPtr dqShim optPtr ∗ bodyPre,
    post := fun _ _ => ptsToU64 shimPtr dqShim optPtr ∗ bodyPost
  }
  refine abiCallOk_of_v4_noTpidrWith (v4Spec := v4Spec) (Nat.le_refl _)
    (fun rb => by
      rw [show readCallConvArgs cc1_0 rb = [.int .w64 rb.x0] from rfl]
      dsimp only [rtCleanupVtableShimSpec, v4Spec]
      apply pure_sepConj_elim_left; rintro ⟨hx0, _⟩
      exact pure_sepConj_intro_left (by rw [hx0]) Entails.rfl)
    (fun _ _ => Entails.rfl) hLower ?_
  intro args ab hAb
  have hAl := cleanup_shim_ab0_align hAb
  dsimp only [v4Spec]
  refine Entails.trans (by sep_cancel : _ ⊢ ⌜args = [.int .w64 shimPtr]⌝ ∗ ((ptsToU64 shimPtr dqShim optPtr ∗ bodyPre) ∗ allocaRes rtCleanupVtableShim_l2.allocas ab)) ?_
  apply pure_sepConj_elim_left; rintro rfl
  exact rtCleanupVtableShim_wpFn (envCtx := envCtx) (ab := ab) ⟨rfl, rfl, ab 0, hAl, rfl⟩
end VerifiedLibraries.RustStd
end

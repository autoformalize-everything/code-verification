/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNested
import VerifiedLibraries.Mallocng.Proofs.V4.NontrivialFreeV4
import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-! # Top-Level `nontrivial_free` Entry & Recursive Induction (`NontrivialFree`) -/

public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 VerifiedLibraries.MuslRust
  ProofLib.V4 ProofLib.Arm64.V4 VerifiedLibraries.Mallocng.CcTable

/-! ## 1. Pure Bitfield, `ErrnoOwn` & Non-All-Free Group Lemmas -/

private theorem packMetaFlags_lo8_ubfx5_nf {lastIdx : Nat} (freeable : Bool) (sc mapPages : Nat)
    (hlast : lastIdx < 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (Pure.packMetaFlags lastIdx freeable sc mapPages)) &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1) = BitVec.ofNat 64 lastIdx := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hlast]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.truncate]
  by_cases hi5 : i < 5
  · have h31 : (BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1)).getLsbD i = true := by revert hi5; decide +revert
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable <;> (revert hi5; decide +revert)
    simp only [show i < 64 by omega, show i < 8 by omega, h31, hfr, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show i < 6 by omega, show i < 12 by omega, decide_true,
      Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.or_false]
  · have hp5 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)
    have h31 := getLsbD_ofNat_false_nf (w := 64) (Nat.lt_of_lt_of_le (by decide : Nat.shiftLeft 1 5 - 1 < 2 ^ 5) hp5)
    have hli := getLsbD_ofNat_false_nf (w := 64) (Nat.lt_of_lt_of_le (show lastIdx < 2 ^ 5 by omega) hp5)
    simp only [h31, hli, Bool.and_false]

private theorem bv32_zero_of_lt2_lsb0 {m : BitVec 32} (hlt : m.toNat < 2) (hb0 : m.getLsbD 0 = false) :
    m = 0#32 := by
  have hm_or : m.toNat = 0 ∨ m.toNat = 1 := by omega
  rcases hm_or with h0 | h1
  · exact BitVec.eq_of_toNat_eq h0
  · exfalso
    have hm1 : m = 1#32 := BitVec.eq_of_toNat_eq h1
    rw [hm1] at hb0
    exact Bool.noConfusion hb0

/-- When a vacated slot does not make its group all-free, the group is multi-slot (`lastIdx ≠ 0`),
    has `sc < 48` and `sizeClassStride sc ≤ stride`, and if `(freedMask ||| availMask) ≠ 0#32`
    then it already resides in `activeRings[sc]`. -/
private theorem non_allfree_vacated_facts {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hnall : (1#32 <<< idx) + ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) ≠
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx) :
    let g := st.groups[gPos]'hvac.1
    g.sc < 48 ∧ Pure.sizeClassStride g.sc ≤ g.stride ∧
    ((g.freedMask ||| g.availMask) ≠ 0#32 →
      ∀ hsc : g.sc < st.activeRings.length, g.groupId ∈ st.activeRings[g.sc]'hsc) := by
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl, hinv_w⟩ := hvac
  dsimp only
  let g := st.groups[gPos]'hgPos
  let gw : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  let stw : Pure.MallocngState := { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 }
  have hinv_stw : Pure.MallocngStateInv stw := by
    rwa [← show Pure.withDummyUserAlloc st gPos idx req off = stw by
      simp [Pure.withDummyUserAlloc, hgPos, g, gw, stw]]
  have hgw_mem : gw ∈ stw.groups :=
    List.mem_of_getElem (i := gPos) (h := by simp [stw, hgPos]) (by simp [stw])
  have hgw : Pure.GroupWf stw gw := inv_groups_wf hinv_stw gw hgw_mem
  obtain ⟨_, _, _, _, _, hidx_le_act, hact_le_last, _, _, hav_i, hfm_i, _⟩ :=
    Pure.VacatedSlotState.groupWf_wit ⟨hgPos, hidx, hdr3, req, off, hsl, hinv_w⟩
  change idx ≤ g.activeIdx at hidx_le_act
  change g.activeIdx ≤ g.lastIdx at hact_le_last
  change g.availMask.getLsbD idx = false at hav_i
  change g.freedMask.getLsbD idx = false at hfm_i
  have hlast_ne0 : g.lastIdx ≠ 0 := fun hlast0 => by
    have hidx0 : idx = 0 := by omega
    have hav_lt2 : g.availMask.toNat < 2 := by
      have h := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [gw] at h; rw [hlast0] at h; exact h
    have hfm_lt2 : g.freedMask.toNat < 2 := by
      have h := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [gw] at h; rw [hlast0] at h; exact h
    rw [hidx0] at hav_i hfm_i
    have hav0 := bv32_zero_of_lt2_lsb0 hav_lt2 hav_i
    have hfm0 := bv32_zero_of_lt2_lsb0 hfm_lt2 hfm_i
    apply hnall
    change (1#32 <<< idx) + (g.freedMask ||| g.availMask) = Pure.fullSlotMask32 g.lastIdx
    rw [hidx0, hlast0, hav0, hfm0]
    rfl
  have hsc_or : g.sc < 48 ∨ g.sc = Pure.MMAP_SC := hgw.2.2.2.2.2.2.2.2.1
  have hmmap_imp : g.sc = Pure.MMAP_SC → g.lastIdx = 0 := fun hm => (hgw.2.2.2.2.2.2.2.2.2.1 hm).1
  have hsc48 : g.sc < 48 := by
    rcases hsc_or with h48 | hm
    · exact h48
    · exact absurd (hmmap_imp hm) hlast_ne0
  have hstride_eq : g.stride = Pure.sizeClassStride g.sc :=
    Pure.groupStride_multi_slot hsc48 (Or.inl hlast_ne0)
  refine ⟨hsc48, by rw [hstride_eq]; exact Nat.le_refl _, fun hnz hsc => ?_⟩
  exact Classical.byContradiction fun hnot_in => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, horph⟩, _, _⟩ := hinv_stw
    have ho := horph gw hgw_mem (Or.inr fun hsc_w => by
      dsimp only [stw, gw] at hsc_w ⊢; exact hnot_in)
    obtain ⟨hav0, hfm0⟩ := ho.2.2 hsc48
    dsimp only [gw] at hav0 hfm0
    apply hnz
    rw [hav0, hfm0]
    rfl

private theorem vacatedSlotState_extra {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx) :
    (∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx) ∧
    (∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages →
      (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) ∧
    (∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31) := by
  obtain ⟨hgPos, _, _, req, off, _, hinv_w⟩ := hvac
  unfold Pure.withDummyUserAlloc at hinv_w
  rw [List.getElem?_eq_getElem hgPos] at hinv_w
  dsimp only at hinv_w
  let g0 := st.groups[gPos]'hgPos
  let gw : Pure.GroupDesc := { g0 with slots := g0.slots.set idx (.userAlloc st.nextAllocId req off) }
  let stw : Pure.MallocngState := { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw }
  change Pure.MallocngStateInv stw at hinv_w
  have hmem_map : ∀ gx ∈ st.groups, ∃ gy ∈ stw.groups,
      gy.sc = gx.sc ∧ gy.activeIdx = gx.activeIdx ∧ gy.lastIdx = gx.lastIdx ∧
      gy.mapPages = gx.mapPages ∧ gy.stride = gx.stride := by
    intro gx hgx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_w : i < stw.groups.length := by dsimp only [stw]; rw [List.length_set]; exact hi
    refine ⟨stw.groups[i]'hi_w, List.getElem_mem hi_w, ?_⟩
    dsimp only [stw]
    by_cases heq : i = gPos
    · subst heq; rw [List.getElem_set_self]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [List.getElem_set_ne (Ne.symm heq)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun gx hgx h0 => ?_, fun gx hgx h48 hl0 hmp => ?_, fun gx hgx h48 => ?_⟩
  · obtain ⟨gy, hgy, h1, h2, h3, _, _⟩ := hmem_map gx hgx
    rw [← h2, ← h3]; exact hinv_w.sc0_active_eq_last gy hgy (h1.trans h0)
  · obtain ⟨gy, hgy, h1, _, h3, h4, _⟩ := hmem_map gx hgx
    rw [← h1, ← h4]; exact hinv_w.single_mmap_sc_ge28 gy hgy (h1 ▸ h48) (h3.trans hl0) (h4 ▸ hmp)
  · obtain ⟨gy, hgy, h1, _, _, _, h5⟩ := hmem_map gx hgx
    rw [← h5]; exact hinv_w.stride_lt_2pow31 gy hgy (h1 ▸ h48)

/-! ## 2. V4 Entry Dispatch (`blk 0 -> blk 1/2/4 -> blk 75/69/allfree`) -/

/-- V4 entry `blk 0` (`+0x00 .. +0x58`): loads `availMask`, `freedMask`, and `flags`, and
    dispatches to:
    - `blk 4` (`nf_v4_allfree_blk4`) when all slots are free,
    - `blk 75` (`nf_v4_rec_llsc_blk75`) when `(freedMask | availMask) ≠ 0`,
    - `blk 69` (`nf_v4_rec_queue_blk69`) when `freedMask = 0 ∧ availMask = 0`. -/
theorem nf_v4_entry_blk0 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget fuel : Nat} {x1Raw : BitVec 64}
    (hpl : MallocngPlacement pl) (henv : NfEnvOk pl envCtx)
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hx1 : x1Raw.truncate 32 = BitVec.ofNat 32 idx)
    (h_nested_blk49 : ∀ (stMid1 : Pure.MallocngState),
      NestedCollapseCtx st stMid1 (st.groups[gPos]'hvac.1) →
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
        allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups) ⊢
      nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 49
        [.int .w64 (st.groups[gPos]'hvac.1).metaAddr]) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
      allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
    nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 0
      [.int .w64 (st.groups[gPos]'hvac.1).metaAddr, .int .w64 x1Raw] := by
  obtain ⟨hsc0_st, hlast0_st, hsc48_stride_st⟩ := vacatedSlotState_extra hvac
  let g := st.groups[gPos]'hvac.1
  obtain ⟨_, _, _, _, _, hidx_le_act, hact_le_last, hlast32, _, _, _, _⟩ := Pure.VacatedSlotState.groupWf_wit hvac
  change idx ≤ g.activeIdx at hidx_le_act
  change g.activeIdx ≤ g.lastIdx at hact_le_last
  change g.lastIdx < 32 at hlast32
  have hidx32 : idx < 32 := by omega
  have hsc64 : g.sc < 64 := by
    obtain ⟨hgPos, hidx, _, req, off, _, hinv_w⟩ := hvac
    let stw := Pure.withDummyUserAlloc st gPos idx req off
    have hgPos_w : gPos < stw.groups.length := by simp [stw, Pure.withDummyUserAlloc, hgPos]
    have hgw := inv_groups_wf hinv_w _ (List.getElem_mem hgPos_w)
    have hsc_or : (stw.groups[gPos]'hgPos_w).sc < 48 ∨ (stw.groups[gPos]'hgPos_w).sc = Pure.MMAP_SC :=
      hgw.2.2.2.2.2.2.2.2.1
    have hsc_eq : (stw.groups[gPos]'hgPos_w).sc = g.sc := by simp [stw, Pure.withDummyUserAlloc, hgPos, g]
    rw [hsc_eq] at hsc_or; unfold Pure.MMAP_SC at hsc_or; omega
  let gFlags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  obtain ⟨hsp_g, _⟩ := sepList_pos_split (groupSepAt vg) st.groups hvac.1 g
  obtain ⟨GRest, hg_sep⟩ : ∃ GRest : SepProp, groupSepAt vg g =
      (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
       ptsToU64 (g.metaAddr + 32#64) .full gFlags ∗ GRest) := by
    obtain ⟨MRest, hm_sep⟩ : ∃ R : SepProp, groupMetaOnlySep g =
        (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
         ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
         ptsToU64 (g.metaAddr + 32#64) .full gFlags ∗ R) :=
      ⟨ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr,
        by unfold groupMetaOnlySep; dsimp only [gFlags]; ac_rfl⟩
    refine ⟨MRest ∗ groupHdrOnlySep g ∗ sepList (slotSep g) g.slots.zipIdx ∗ groupTailSepAt vg g, ?_⟩
    rw [groupSepAt_eq_parts (vg := vg) g, hm_sep]; ac_rfl
  obtain ⟨hg_fl8, hg_fl16⟩ := ptsToU64_lo8_lo16_eq (g.metaAddr + 32#64) gFlags
  dsimp only [gFlags] at hg_fl8 hg_fl16
  have hx1_mod : (BitVec.truncate 32 x1Raw).toNat % 32 = idx := by
    rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt hidx32]
  have h1_shl : BitVec.truncate 32 (BitVec.zeroExtend 64 1#32) <<< ((BitVec.truncate 32 x1Raw).toNat % 32) = 1#32 <<< idx := by
    rw [hx1_mod]; rfl
  have hlast_w32 : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 gFlags)) &&& 0x1f#32) = BitVec.ofNat 64 g.lastIdx :=
    packMetaFlags_lo8_and1f_w32 g.freeable g.sc g.mapPages hlast32
  have hlast_w64 : BitVec.zeroExtend 64 (BitVec.truncate 8 gFlags) &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx :=
    packMetaFlags_lo8_ubfx5_nf g.freeable g.sc g.mapPages hlast32
  have hsc_w64 : (BitVec.zeroExtend 64 (BitVec.truncate 16 gFlags) >>> ((6#64).toNat % 64)) &&& 0x3f#64 = BitVec.ofNat 64 g.sc :=
    packMetaFlags_lo16_ubfx6_nf g.lastIdx g.freeable g.mapPages hsc64
  have hlast_shl : BitVec.truncate 32 (BitVec.zeroExtend 64 2#32) <<< ((BitVec.truncate 32 (BitVec.ofNat 64 g.lastIdx)).toNat % 32) =
      2#32 <<< BitVec.ofNat 32 g.lastIdx :=
    (by decide : ∀ k : Fin 32,
      BitVec.truncate 32 (BitVec.zeroExtend 64 2#32) <<< ((BitVec.truncate 32 (BitVec.ofNat 64 k.val)).toNat % 32) =
        2#32 <<< BitVec.ofNat 32 k.val) ⟨g.lastIdx, hlast32⟩
  have htz32 : ∀ v : BitVec 32, BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := fun v => by
    apply BitVec.eq_of_toNat_eq; simp
  have hor0 : 0#64 ||| g.metaAddr = g.metaAddr := BitVec.zero_or
  -- Step blk 0 (+0x00): 4 loads (`lo8`, `freedMask`, `availMask`, `lo16`) + pure mask arithmetic
  rw [hsp_g, show st.groups[gPos]'hvac.1 = g from rfl, hg_sep, hg_fl8]
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[0] rfl _ ?_
  nf_pure
  nf_pull (ptsTo (g.metaAddr + 32#64) _ _)
  refine ShallowHelpers.wpOps_load_u8_erased (addr := g.metaAddr + 32#64) (by simp [envGet, hor0]) ?_
  nf_pure
  nf_pull (ptsToU32 (g.metaAddr + 28#64) _ _)
  refine ShallowHelpers.wpOps_load_u32_erased (addr := g.metaAddr + 28#64) (by simp [envGet, hor0]) ?_
  nf_pure
  nf_pull (ptsToU32 (g.metaAddr + 24#64) _ _)
  refine ShallowHelpers.wpOps_load_u32_erased (addr := g.metaAddr + 24#64) (by simp [envGet, hor0]) ?_
  nf_pure
  -- Recombine `hg_fl8` and split `hg_fl16` for `op 29: load .w16` at `g.metaAddr + 32#64`:
  have hswap_fl16 :
      (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
        ptsTo (g.metaAddr + 32#64) .full [BitVec.truncate 8 gFlags] ∗
        RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 gFlags).drop 1) ∗
        GRest ∗ sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ⊢
      (ptsToU16 (g.metaAddr + 32#64) .full (BitVec.truncate 16 gFlags) ∗
        ptsTo ((g.metaAddr + 32#64) + 2#64) .full ((leBytes64 gFlags).drop 2) ∗
        ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
        RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        GRest ∗ sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) :=
    Entails.trans (Q := ptsToU64 (g.metaAddr + 32#64) .full gFlags ∗
        (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
         ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
         RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
         allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
         GRest ∗ sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)))
      (by rw [hg_fl8]; sep_perm) (by rw [hg_fl16]; sep_perm)
  refine Entails.trans hswap_fl16 ?_
  refine ShallowHelpers.wpOps_load_u16_erased (addr := g.metaAddr + 32#64) (by simp [envGet, hor0]) ?_
  refine wpOps_nfSkipPure _ _ ?_
  dsimp only [nfSkipPure, evalCorePureOp, envGetList, envGet, argAt, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool,
    evalBinOp, evalCmpPred, evalOvfPred, W.bits]
  simp only [Val.asInt_int]
  -- Refold full `groupSepAt vg g` & `sepList (groupSepAt vg) st.groups`:
  have hrefold :
      (ptsToU16 (g.metaAddr + 32#64) .full (BitVec.truncate 16 gFlags) ∗
        ptsTo ((g.metaAddr + 32#64) + 2#64) .full ((leBytes64 gFlags).drop 2) ∗
        ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
        RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        GRest ∗ sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ⊢
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) := by
    rw [hsp_g, show st.groups[gPos]'hvac.1 = g from rfl, hg_sep, hg_fl16]; sep_perm
  refine Entails.trans hrefold ?_
  by_cases hall : (1#32 <<< idx) + (g.freedMask ||| g.availMask) = Pure.fullSlotMask32 g.lastIdx
  · -- Branch 1: all slots free -> blk 4 (`nf_v4_allfree_blk4`)
    have heq_t :
        ((BitVec.truncate 32 (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (1#32 <<< idx)) +
              BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 g.freedMask) |||
                BitVec.truncate 32 (BitVec.zeroExtend 64 g.availMask))))) -
          BitVec.truncate 32 (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (2#32 <<< BitVec.ofNat 32 g.lastIdx)) - 1#32))) == 0#32) = true := by
      simp only [htz32]; unfold Pure.fullSlotMask32 at hall; rw [hall, BitVec.sub_self]; rfl
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
      (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 ((1#32 <<< idx).zeroExtend 64),
        .int .w64 ((g.freedMask ||| g.availMask).zeroExtend 64),
        .int .w64 (BitVec.ofNat 64 g.lastIdx), .int .w64 g.metaAddr])
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
          rw [h1_shl, hlast_w64, hlast_shl]; exact heq_t)
      (by dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
          rw [hsc_w64, h1_shl, htz32, htz32, hlast_w32, hor0]) ?_)
    exact nf_v4_allfree_blk4 hpl henv hvac hall hsc0_st hlast0_st hsc48_stride_st h_nested_blk49
  · -- Non-all-free -> blk 1
    have heq_f :
        ((BitVec.truncate 32 (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (1#32 <<< idx)) +
              BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 g.freedMask) |||
                BitVec.truncate 32 (BitVec.zeroExtend 64 g.availMask))))) -
          BitVec.truncate 32 (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (2#32 <<< BitVec.ofNat 32 g.lastIdx)) - 1#32))) == 0#32) = false := by
      simp only [htz32]; unfold Pure.fullSlotMask32 at hall
      apply beq_false_of_ne; intro h0; exact hall (by bv_omega)
    obtain ⟨hsc48, hstride, hin_ring_fn⟩ := non_allfree_vacated_facts hvac hall
    change g.sc < 48 at hsc48; change Pure.sizeClassStride g.sc ≤ g.stride at hstride
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
      (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 ((1#32 <<< idx).zeroExtend 64),
        .int .w64 ((g.freedMask ||| g.availMask).zeroExtend 64), .int .w64 g.metaAddr])
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
          rw [h1_shl, hlast_w64, hlast_shl]; exact heq_f)
      (by dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
          rw [hsc_w64, h1_shl, htz32, htz32, hor0]) ?_)
    -- Drop `RODataAtomLoaded` (not needed on non-all-free paths):
    refine Entails.trans (sepConj_elim_right (RODataAtomLoaded malloc_size_classesAtom pl) _) ?_
    -- blk 1 (+0x50): test `(freedMask ||| availMask) ≠ 0#32`
    refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[1] rfl _ ?_
    nf_pure
    by_cases hnz : (g.freedMask ||| g.availMask) ≠ 0#32
    · -- Branch 2: `(freedMask ||| availMask) ≠ 0` -> blk 75 (`nf_v4_rec_llsc_blk75`)
      have hne_t : (!(BitVec.truncate 32 ((g.freedMask ||| g.availMask).zeroExtend 64) == 0#32)) = true := by
        rw [htz32]; simp [beq_false_of_ne hnz]
      refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
        (args' := [.int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 g.metaAddr])
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]; exact hne_t)
        rfl ?_)
      exact nf_v4_rec_llsc_blk75 hvac hlast0_st ⟨hsc48, hstride, hin_ring_fn hnz⟩ (Or.inl hall)
    · -- Branch 3: `freedMask = 0 ∧ availMask = 0` -> blk 2 -> blk 69 (`nf_v4_rec_queue_blk69`)
      have hz_or : (g.freedMask ||| g.availMask) = 0#32 := Classical.byContradiction hnz
      have hav0 : g.availMask = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h := congrArg (fun v => BitVec.getLsbD v i) hz_or
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h
        rw [BitVec.getLsbD_zero]; exact h.2
      have hfm0 : g.freedMask = 0#32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h := congrArg (fun v => BitVec.getLsbD v i) hz_or
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h
        rw [BitVec.getLsbD_zero]; exact h.1
      have hne_f : (!(BitVec.truncate 32 ((g.freedMask ||| g.availMask).zeroExtend 64) == 0#32)) = false := by
        rw [hz_or]; rfl
      refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
        (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 g.metaAddr])
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]; exact hne_f)
        rfl ?_)
      -- blk 2 (+0x54): check `w0 ≤s 47` (`true` since `g.sc < 48`) -> blk 69
      have hle_t :
          (!(!((BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 0x2f#32) == 0#32) &&
            !((BitVec.truncate 32 (BitVec.ofNat 64 g.sc) - 0x2f#32).slt 0#32 !=
              decide ((BitVec.truncate 32 (BitVec.ofNat 64 g.sc)).toInt - (0x2f#32).toInt < -↑(2 ^ (32 - 1)) ∨
                ↑(2 ^ (32 - 1)) ≤ (BitVec.truncate 32 (BitVec.ofNat 64 g.sc)).toInt - (0x2f#32).toInt)))) = true :=
        (by decide : ∀ k : Fin 48,
          (!(!((BitVec.truncate 32 (BitVec.ofNat 64 k.val) - 0x2f#32) == 0#32) &&
            !((BitVec.truncate 32 (BitVec.ofNat 64 k.val) - 0x2f#32).slt 0#32 !=
              decide ((BitVec.truncate 32 (BitVec.ofNat 64 k.val)).toInt - (0x2f#32).toInt < -↑(2 ^ (32 - 1)) ∨
                ↑(2 ^ (32 - 1)) ≤ (BitVec.truncate 32 (BitVec.ofNat 64 k.val)).toInt - (0x2f#32).toInt)))) = true) ⟨g.sc, hsc48⟩
      refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[2] rfl _ ?_
      nf_pure
      refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
        (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 ((1#32 <<< idx).zeroExtend 64), .int .w64 g.metaAddr])
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]; exact hle_t)
        rfl ?_)
      exact nf_v4_rec_queue_blk69 henv hvac hlast0_st hall hsc48 hstride hav0 hfm0

/-! ## 3. Recursive Depth Induction (`AbiCallOk` via ProofLib V4) & Top-Level Contracts -/

private def nfDepthAbiSpec (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (gPos idx : Nat) (hvac : Pure.VacatedSlotState st gPos idx)
    (physBudget slotsBudget d : Nat) : AbiSpec where
  stackNeed := (d + 1) * 32
  pre rb :=
    ⌜rb.x0 = (st.groups[gPos]'hvac.1).metaAddr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 idx⌝ ∗
    RODataAtomLoaded malloc_size_classesAtom pl ∗
    allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
    sepList (groupSepAt vg) st.groups
  post _rb rb' :=
    nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget
      [.int .w64 rb'.x0, .int .w64 rb'.x1]

/-- Depth-indexed `AbiCallOk` proof of `nontrivial_free` via ProofLib V4 (`V4.nontrivialFree_lower` +
    `ShallowHelpers.abiCallOk_of_v4_noTpidrWith_exclFuel`), handling self-recursion at depth `d + 1`
    by wiring the depth-`d` `AbiCallOk` IH into `envCtx.calls V4.nfSelfSym ccId2_2` via
    `ShallowHelpers.fnSpecAt_of_abiCallOk_v4_cc`. -/
private theorem nontrivial_free_abi_depth {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    {physBudget slotsBudget : Nat} :
    ∀ (d : Nat) (st : Pure.MallocngState) (gPos idx : Nat) (hvac : Pure.VacatedSlotState st gPos idx),
      48 - (st.groups[gPos]'hvac.1).sc ≤ d →
      AbiCallOk onExit (pl.atomAddr nontrivial_freeAtom.id) ctx
        (nfDepthAbiSpec vg pl st gPos idx hvac physBudget slotsBudget d)
  | 0, st, gPos, idx, hvac, hd => by
      let envCtx : Arm64EnvCtx :=
        { symAddr := fun s =>
            if s = V4.nfCtxSym then pl.atomAddr malloc_contextAtom.id
            else if s = V4.nfScSym then pl.atomAddr malloc_size_classesAtom.id
            else pl.atomAddr nontrivial_freeAtom.id
          calls := fun _ _ _ => False
          callsInd := fun _ _ _ => False }
      have henv : NfEnvOk pl envCtx := ⟨rfl, rfl⟩
      have hLower := V4.nontrivialFree_lower (onExit := onExit) (ctx := ctx) (envCtx := envCtx)
        (maxCalleeStack := 0) hpl hcode rfl rfl (fun _ _ _ h => False.elim h)
      refine ShallowHelpers.abiCallOk_of_v4_noTpidrWith_exclFuel
        (post := fun _ rets => nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget rets)
        (by decide : 32 + 0 ≤ (0 + 1) * 32) ?_ hLower ?_
      · intro rb rb' _; exact Entails.refl _
      · intro fuel rb ab _
        unfold nfDepthAbiSpec wpFnTerm
        have hArgs22 : readCallConvArgs cc2_2 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
        rw [hArgs22]
        dsimp only [V4.nontrivialFreeFn]
        refine Entails.trans (Q := ⌜rb.x0 = (st.groups[gPos]'hvac.1).metaAddr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 idx⌝ ∗
            (allocaRes [] ab ∗ (RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
              allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)))
          (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
        refine Entails.trans (sepConj_elim_right (allocaRes [] ab) _) ?_
        rw [hx0]
        refine Entails.trans
          (nf_v4_entry_blk0 hpl henv hvac hx1 fun _ hctx => absurd hctx.hsc48 (by omega))
          (wpBlockTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } V4.nontrivialFreeFn ab
            (fun vs => Entails.trans (by
              unfold allocaRes allocaResAux; rw [emp_sepConj]
              exact Entails.refl _) (bupd_intro _))
            (fun vs => Entails.trans (by
              unfold allocaRes allocaResAux; rw [emp_sepConj]
              exact Entails.refl _) (bupd_intro _))
            (fun _ _ h => h) 0 _)
  | d + 1, st, gPos, idx, hvac, hd => by
      let envCtx : Arm64EnvCtx :=
        { symAddr := fun s =>
            if s = V4.nfCtxSym then pl.atomAddr malloc_contextAtom.id
            else if s = V4.nfScSym then pl.atomAddr malloc_size_classesAtom.id
            else pl.atomAddr nontrivial_freeAtom.id
          calls := fun sym cc spec =>
            sym = V4.nfSelfSym ∧ cc = ccId2_2 ∧
            ∃ (st' : Pure.MallocngState) (pPos' pidx' : Nat) (hvac' : Pure.VacatedSlotState st' pPos' pidx'),
              48 - (st'.groups[pPos']'hvac'.1).sc ≤ d ∧
              spec = nfSelfV4Spec vg pl st' pPos' pidx' hvac' physBudget slotsBudget
          callsInd := fun _ _ _ => False }
      have henv : NfEnvOk pl envCtx := ⟨rfl, rfl⟩
      have hLower := V4.nontrivialFree_lower (onExit := onExit) (ctx := ctx) (envCtx := envCtx)
        (maxCalleeStack := (d + 1) * 32) hpl hcode rfl rfl (by
          intro sig spec hsig ⟨_, _, st', pPos', pidx', hvac', hd', hspec⟩
          subst hspec
          have hih := nontrivial_free_abi_depth (vg := vg) (onExit := onExit) (ctx := ctx)
            hpl hcode hsc_ro (physBudget := physBudget) (slotsBudget := slotsBudget) d st' pPos' pidx' hvac' hd'
          let abiSelf : AbiSpec :=
            { stackNeed := (d + 1) * 32
              pre := fun rb =>
                ⌜rb.x0 = (st'.groups[pPos']'hvac'.1).metaAddr ∧ rb.x1 = BitVec.ofNat 64 pidx'⌝ ∗
                |==> (allocMetaStateSepAt vg pl st' physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups)
              post := fun _rb rb' =>
                nfV4RecPostAt vg pl st' (st'.groups[pPos']'hvac'.1) physBudget slotsBudget
                  [.int .w64 rb'.x0, .int .w64 rb'.x1] }
          have habiSelf : AbiCallOk onExit (pl.atomAddr nontrivial_freeAtom.id) ctx abiSelf := by
            rw [AbiCallOk.def_iff] at hih ⊢
            intro rb cap hsp hcap
            dsimp only [abiSelf]
            refine Reaches.mono_pre (P' := ⌜rb.x0 = (st'.groups[pPos']'hvac'.1).metaAddr ∧ rb.x1 = BitVec.ofNat 64 pidx'⌝ ∗
                (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
                  |==> (allocMetaStateSepAt vg pl st' physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups)))
              (by sep_perm) ?_
            refine Reaches.pure_left fun ⟨hx0', hx1'⟩ => ?_
            have hx1_tr : rb.x1.truncate 32 = BitVec.ofNat 32 pidx' := by
              rw [hx1']; apply BitVec.eq_of_toNat_eq
              obtain ⟨_, _, _, _, _, h1, h2, h3, _, _, _, _⟩ := Pure.VacatedSlotState.groupWf_wit hvac'
              simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : pidx' < 2 ^ 32)]
            refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
                (allocMetaStateSepAt vg pl st' physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups))
              (Entails.trans
                (Q := (|==> (allocMetaStateSepAt vg pl st' physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups)) ∗
                  (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap))
                (by sep_perm)
                (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))) ?_
            have hdup_ro : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
                (allocMetaStateSepAt vg pl st' physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups)) ⊢
                (RODataAtomLoaded malloc_size_classesAtom pl ∗
                  (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
                    (allocMetaStateSepAt vg pl st' physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups))) :=
              extract_pers (Entails.trans (sepConj_elim_left ctx _) hsc_ro)
            refine Reaches.mono_pre (Entails.trans hdup_ro ?_) (hih rb cap hsp hcap)
            unfold nfDepthAbiSpec; dsimp only
            refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
                (RODataAtomLoaded malloc_size_classesAtom pl ∗
                  allocMetaStateSepAt vg pl st' physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups))
              (by sep_perm) ?_
            exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
              (pure_sepConj_intro_left ⟨hx0', hx1_tr⟩ (Entails.refl _))))
          have hflav : sig.flavor = .sysv := by
            unfold callConvToCallSig? at hsig; dsimp only [cc2_2] at hsig
            injection hsig with hs; rw [← hs]
          refine ShallowHelpers.fnSpecAt_of_abiCallOk_v4_cc (cc := cc2_2) (stackNeed := (d + 1) * 32)
            (abiSpec := abiSelf) (v4Spec := nfSelfV4Spec vg pl st' pPos' pidx' hvac' physBudget slotsBudget)
            hsig hflav (Nat.le_refl _) ?_ ?_ habiSelf
          · intro rb; unfold nfSelfV4Spec
            have hArgs22 : readCallConvArgs cc2_2 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
            rw [hArgs22]; dsimp only [abiSelf]
            refine pure_sepConj_elim_left fun hargs => ?_
            have hx0' : rb.x0 = (st'.groups[pPos']'hvac'.1).metaAddr :=
              congrArg (fun l => match l with | .int .w64 v :: _ => v | _ => 0#64) hargs
            have hx1' : rb.x1 = BitVec.ofNat 64 pidx' :=
              congrArg (fun l => match l with | _ :: .int .w64 v :: _ => v | _ => 0#64) hargs
            exact pure_sepConj_intro_left ⟨hx0', hx1'⟩ (Entails.refl _)
          · intro _ rb'; exact Entails.refl _)
      refine ShallowHelpers.abiCallOk_of_v4_noTpidrWith_exclFuel
        (post := fun _ rets => nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget rets)
        (by omega : 32 + (d + 1) * 32 ≤ (d + 1 + 1) * 32) ?_ hLower ?_
      · intro rb rb' _; exact Entails.refl _
      · intro fuel rb ab _
        unfold nfDepthAbiSpec wpFnTerm
        have hArgs22 : readCallConvArgs cc2_2 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
        rw [hArgs22]
        dsimp only [V4.nontrivialFreeFn]
        refine Entails.trans (Q := ⌜rb.x0 = (st.groups[gPos]'hvac.1).metaAddr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 idx⌝ ∗
            (allocaRes [] ab ∗ (RODataAtomLoaded malloc_size_classesAtom pl ∗ exclFuel fuel ∗
              allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)))
          (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
        refine Entails.trans (sepConj_elim_right (allocaRes [] ab) _) ?_
        rw [hx0]
        refine Entails.trans
          (nf_v4_entry_blk0 hpl henv hvac hx1 fun stMid1 hctx =>
            nf_v4_nested_blk49 hpl henv hctx fun stRec pPos pidx hvacRec hlt hpg48 =>
              ⟨rfl, rfl, stRec, pPos, pidx, hvacRec, by omega, rfl⟩)
          (wpBlockTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } V4.nontrivialFreeFn ab
            (fun vs => Entails.trans (by
              unfold allocaRes allocaResAux; rw [emp_sepConj]
              exact Entails.refl _) (bupd_intro _))
            (fun vs => Entails.trans (by
              unfold allocaRes allocaResAux; rw [emp_sepConj]
              exact Entails.refl _) (bupd_intro _))
            (fun _ _ h => h) 0 _)

/-- Fuel-inductive proof of `nontrivial_free` across arbitrary nested-group collapse chains
    (`48 - g.sc ≤ fuel`, decreasing strictly along `g.sc < pg.sc < 48`). -/
theorem nontrivial_free_rec_fuel {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    {physBudget slotsBudget : Nat} :
    ∀ (fuel : Nat) (rb0 : MachineRegs) (st : Pure.MallocngState) (gPos idx stackRem : Nat)
      (hvac : Pure.VacatedSlotState st gPos idx),
      48 - (st.groups[gPos]'hvac.1).sc ≤ fuel →
      rb0.sp.toNat % 16 = 0 →
      stackRem + 32 ≤ rb0.sp.toNat →
      nontrivialFreeStackNeed (st.groups[gPos]'hvac.1).sc ≤ stackRem + 32 →
      (∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx) →
      (∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) →
      (∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31) →
      rb0.x0 = (st.groups[gPos]'hvac.1).metaAddr →
      rb0.x1.truncate 32 = BitVec.ofNat 32 idx →
      Reaches onExit (pl.atomAddr nontrivial_freeAtom.id)
        (ctx ∗ regsOwn rb0 ∗
          ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
        (nontrivialFreeRecPostAt vg pl rb0 st
          (st.groups[gPos]'hvac.1)
          physBudget slotsBudget stackRem) := by
  intro _fuel rb0 st gPos idx stackRem hvac _ hsp_al hsp_bnd hneed _ _ _ hx0 hx1
  let d := 48 - (st.groups[gPos]'hvac.1).sc
  have hd_stack : (d + 1) * 32 ≤ stackRem + 32 := by
    unfold nontrivialFreeStackNeed at hneed; dsimp only [d]; split at hneed <;> omega
  have habi := nontrivial_free_abi_depth (vg := vg) (onExit := onExit) (ctx := ctx)
    hpl hcode hsc_ro (physBudget := physBudget) (slotsBudget := slotsBudget) d st gPos idx hvac (Nat.le_refl _)
  rw [AbiCallOk.def_iff] at habi
  have hreach := habi rb0 (stackRem + 32) hsp_al hd_stack
  have hdup_ro :
      (ctx ∗ regsOwn rb0 ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups) ⊢
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        (ctx ∗ regsOwn rb0 ∗
          ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)) :=
    extract_pers (Entails.trans (sepConj_elim_left ctx _) hsc_ro)
  refine Reaches.mono_pre (Entails.trans hdup_ro ?_) (Reaches.mono_post ?_ hreach)
  · unfold nfDepthAbiSpec StackBelow; dsimp only
    refine Entails.trans (Q := ctx ∗ regsOwn rb0 ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
        (RODataAtomLoaded malloc_size_classesAtom pl ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups))
      (by sep_perm) ?_
    refine sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_)
    refine sepConj_mono (pure_sepConj_intro_left hsp_bnd (Entails.refl _)) ?_
    exact pure_sepConj_intro_left ⟨hx0, hx1⟩ (Entails.refl _)
  · intro pcRet
    unfold nfDepthAbiSpec nontrivialFreeRecPostAt nfV4RecPostAt StackBelow; dsimp only
    refine pure_sepConj_elim_left fun hpc => ?_
    refine sepExists_elim fun rbOut => ?_
    refine pure_sepConj_elim_left fun hcs => ?_
    refine Entails.trans (Q := ⌜stackRem + 32 ≤ rb0.sp.toNat⌝ ∗
        (∃ₛ (x0 x1 : BitVec 64) (stOut : Pure.MallocngState) (unmapPages : Nat),
          ⌜[Val.int .w64 rbOut.x0, Val.int .w64 rbOut.x1] = [Val.int .w64 x0, Val.int .w64 x1] ∧
            Pure.MallocngStateInv stOut ∧
            (∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight stOut k) ∧
            stOut.allocTable = st.allocTable ∧ stOut.metaAreas = st.metaAreas ∧
            Pure.slottedUserAllocCount stOut = Pure.slottedUserAllocCount st ∧
            Pure.mmap63UserAllocCount stOut = Pure.mmap63UserAllocCount st ∧
            (∀ gidLo, Pure.slottedUserAllocCountAfter stOut gidLo = Pure.slottedUserAllocCountAfter st gidLo) ∧
            stOut.nextGroupId = st.nextGroupId ∧ stOut.availMetaCount = st.availMetaCount ∧
            stOut.groups.length + stOut.freeMetaRing.length = st.groups.length + st.freeMetaRing.length ∧
            (∀ gx ∈ stOut.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) ∧
            GroupsSubPreserved stOut.groups st.groups ∧
            (stOut.groups.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 = (st.groups.map Pure.GroupDesc.physBytes).sum ∧
            ((st.groups[gPos]'hvac.1).sc = Pure.MMAP_SC → unmapPages = (st.groups[gPos]'hvac.1).mapPages ∧ ∀ g' ∈ stOut.groups, g'.groupId ≠ (st.groups[gPos]'hvac.1).groupId) ∧
            ((st.groups[gPos]'hvac.1).sc < 48 ∧ (st.groups[gPos]'hvac.1).lastIdx = 0 ∧ 0 < (st.groups[gPos]'hvac.1).mapPages ∧ (st.groups[gPos]'hvac.1).stride < Pure.sizeClassStride (st.groups[gPos]'hvac.1).sc → unmapPages = (st.groups[gPos]'hvac.1).mapPages) ∧
            (Pure.PoolStructInv st → 39 ≤ (st.groups[gPos]'hvac.1).sc ∧ (st.groups[gPos]'hvac.1).sc < 48 ∧ 0 < (st.groups[gPos]'hvac.1).mapPages ∧ (st.groups[gPos]'hvac.1).userAllocCount = 0 → unmapPages = (st.groups[gPos]'hvac.1).mapPages) ∧
            (0 < unmapPages → ∃ g ∈ st.groups, 0 < g.mapPages ∧ unmapPages = g.mapPages ∧ ∀ g' ∈ stOut.groups, g'.groupId ≠ g.groupId)⌝ ∗
          nontrivialFreeUnmapPayloadAt vg unmapPages x0 x1 ∗
          allocMetaStateSepAt vg pl stOut physBudget slotsBudget ∗
          sepList (groupSepAt vg) stOut.groups) ∗
        (regsOwn rbOut ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32)))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun _ => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun x0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun x1 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun stOut => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun unmapPages => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hp => ?_
    obtain ⟨hrets, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hp
    have ⟨hx0_eq, hx1_eq⟩ : rbOut.x0 = x0 ∧ rbOut.x1 = x1 := by cases hrets; exact ⟨rfl, rfl⟩
    subst hx0_eq; subst hx1_eq
    refine pure_sepConj_intro_left hpc ?_
    refine Entails.trans ?_ (sepExists_intro _ rbOut)
    refine Entails.trans ?_ (sepExists_intro _ stOut)
    refine Entails.trans ?_ (sepExists_intro _ unmapPages)
    exact pure_sepConj_intro_left
      ⟨hcs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
      (by sep_perm)

/-- Strengthened recursive contract (`nontrivialFreeRecPost`, preserving `stOut.metaAreas = st.metaAreas`)
    for `nontrivial_free(g.metaAddr, idx)` at `pl.atomAddr nontrivial_freeAtom.id`. -/
theorem nontrivial_free_rec_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 : MachineRegs} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget stackRem : Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : stackRem + 32 ≤ rb0.sp.toNat)
    (hneed : nontrivialFreeStackNeed (st.groups[gPos]'hvac.1).sc ≤ stackRem + 32)
    (hx0 : rb0.x0 = (st.groups[gPos]'hvac.1).metaAddr)
    (hx1 : rb0.x1.truncate 32 = BitVec.ofNat 32 idx) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id)
      (ctx ∗ regsOwn rb0 ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (nontrivialFreeRecPostAt vg pl rb0 st
        (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
  obtain ⟨hsc0_st, hlast0_st, hsc48_stride_st⟩ := vacatedSlotState_extra hvac
  exact nontrivial_free_rec_fuel (vg := vg) hpl hcode hsc_ro (48 - (st.groups[gPos]'hvac.1).sc)
    rb0 st gPos idx stackRem hvac (Nat.le_refl _) hsp_al hsp_bound hneed
    hsc0_st hlast0_st hsc48_stride_st hx0 hx1

/-- Top-level `nontrivialFreeRetPost` contract for `nontrivial_free(g.metaAddr, idx)` at
    `pl.atomAddr nontrivial_freeAtom.id`. -/
theorem nontrivial_free_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 : MachineRegs} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget stackRem : Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : stackRem + 32 ≤ rb0.sp.toNat)
    (hneed : nontrivialFreeStackNeed (st.groups[gPos]'hvac.1).sc ≤ stackRem + 32)
    (hx0 : rb0.x0 = (st.groups[gPos]'hvac.1).metaAddr)
    (hx1 : rb0.x1.truncate 32 = BitVec.ofNat 32 idx) :
    Reaches onExit (pl.atomAddr nontrivial_freeAtom.id)
      (ctx ∗ regsOwn rb0 ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (nontrivialFreeRetPostAt vg pl rb0 st
        (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) :=
  Reaches.mono_post (nontrivialFreeRecPost_to_retPost (vg := vg) pl rb0 st _ physBudget slotsBudget stackRem)
    (nontrivial_free_rec_ok (vg := vg) hpl hcode hsc_ro hvac hsp_al hsp_bound hneed hx0 hx1)

/-- Symbol-addressed `nontrivial_free` contract at `pl.symAddr "nontrivial_free"` for any
    `stackRem ≥ 1536` (`1568` bytes total stack, sufficient for all size classes `sc`). -/
theorem nontrivial_free_sym_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 : MachineRegs} {st : Pure.MallocngState}
    {gPos idx physBudget slotsBudget stackRem : Nat}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : stackRem + 32 ≤ rb0.sp.toNat)
    (hrem : 1536 ≤ stackRem)
    (hx0 : rb0.x0 = (st.groups[gPos]'hvac.1).metaAddr)
    (hx1 : rb0.x1.truncate 32 = BitVec.ofNat 32 idx) :
    Reaches onExit (pl.symAddr "nontrivial_free")
      (ctx ∗ regsOwn rb0 ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (nontrivialFreeRetPostAt vg pl rb0 st
        (st.groups[gPos]'hvac.1) physBudget slotsBudget stackRem) := by
  rw [hpl.sym_nontrivial_free]
  have h1568 := nontrivialFreeStackNeed_le_1568 (st.groups[gPos]'hvac.1).sc
  exact nontrivial_free_ok (vg := vg) hpl hcode hsc_ro hvac hsp_al hsp_bound (by omega) hx0 hx1

end VerifiedLibraries.Mallocng

end

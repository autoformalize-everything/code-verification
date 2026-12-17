/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapBase
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotSep
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Nested Group Helpers, `size_to_class` Stepper, & Bitfield Lemmas (`AllocSlotNewNestedBase`)

Provides:
1. Standalone preservation theorems for the consolidation invariants (`hsc0_act`, `hlast0_sc`,
   `hsc48_stride`) across `Pure.insertNestedGroupState`.
2. `AllocSlotMetaMono` and `allocSlotSpecMono`, together with spatial disjointness lemmas
   recovering `CarvedMetaOk st3 m` across a recursive `bl alloc_slot` call.
3. Bitfield extraction (`packMetaFlags`), free-slot uninit splitting, nested-slot header
   reassembly, `activeHeadMetaAddr_insertNested`, and `step_nested_sizeToClass_664_to_6e4`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 VerifiedLibraries.MuslRust

/-! ## 1. Consolidation Invariants, `AllocSlotMetaMono`, & `CarvedMetaOk` Preservation -/

private theorem mem_set_cases {α : Type} {xs : List α} {i : Nat} {v x : α}
    (h : x ∈ xs.set i v) : x = v ∨ x ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      exact h.elim Or.inl (fun hm => Or.inr (List.mem_cons_of_mem a hm))
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | hm
      · exact Or.inr (List.Mem.head rest)
      · exact (ih hm).elim Or.inl (fun hms => Or.inr (List.mem_cons_of_mem a hms))

/-- `insertNestedGroupState` preserves `g.sc = 0 → g.activeIdx = g.lastIdx`. -/
theorem insertNestedGroupState_sc0_act {st : Pure.MallocngState}
    {pPos pOff sc lastIdx parentReq : Nat} {childMeta : BitVec 64}
    (hpPos : pPos < st.groups.length)
    (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    let pg := st.groups[pPos]'hpPos
    let pIdx := Pure.ctz32Pure pg.availMask
    let pg' := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (Pure.SlotStatus.nestedGroup st.nextGroupId parentReq pOff) }
    let childG := Pure.mkNestedChildGroup st pg pIdx pOff childMeta sc lastIdx parentReq
    ∀ g ∈ (Pure.insertNestedGroupState st pPos pg' sc childG).groups,
      g.sc = 0 → g.activeIdx = g.lastIdx := by
  dsimp only [Pure.insertNestedGroupState]; intro g hmem h0
  rcases List.mem_append.mp hmem with hset | hnew
  · rcases mem_set_cases hset with rfl | hin
    · exact h (st.groups[pPos]'hpPos) (List.getElem_mem hpPos) h0
    · exact h g hin h0
  · simp only [List.mem_singleton] at hnew; subst hnew; rfl

/-- `insertNestedGroupState` preserves `g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc`. -/
theorem insertNestedGroupState_last0_sc {st : Pure.MallocngState}
    {pPos pOff sc lastIdx parentReq : Nat} {childMeta : BitVec 64}
    (hpPos : pPos < st.groups.length)
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc) :
    let pg := st.groups[pPos]'hpPos
    let pIdx := Pure.ctz32Pure pg.availMask
    let pg' := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (Pure.SlotStatus.nestedGroup st.nextGroupId parentReq pOff) }
    let childG := Pure.mkNestedChildGroup st pg pIdx pOff childMeta sc lastIdx parentReq
    ∀ g ∈ (Pure.insertNestedGroupState st pPos pg' sc childG).groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc := by
  dsimp only [Pure.insertNestedGroupState]; intro g hmem h48 hl0 hmp
  rcases List.mem_append.mp hmem with hset | hnew
  · rcases mem_set_cases hset with rfl | hin
    · exact h (st.groups[pPos]'hpPos) (List.getElem_mem hpPos) h48 hl0 hmp
    · exact h g hin h48 hl0 hmp
  · simp only [List.mem_singleton] at hnew; subst hnew
    dsimp only [Pure.mkNestedChildGroup] at hmp; omega

/-- `insertNestedGroupState` preserves `g.sc < 48 → g.stride < 2 ^ 31`. -/
theorem insertNestedGroupState_sc48_stride {st : Pure.MallocngState}
    {pPos pOff sc lastIdx parentReq : Nat} {childMeta : BitVec 64}
    (hpPos : pPos < st.groups.length)
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    let pg := st.groups[pPos]'hpPos
    let pIdx := Pure.ctz32Pure pg.availMask
    let pg' := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (Pure.SlotStatus.nestedGroup st.nextGroupId parentReq pOff) }
    let childG := Pure.mkNestedChildGroup st pg pIdx pOff childMeta sc lastIdx parentReq
    ∀ g ∈ (Pure.insertNestedGroupState st pPos pg' sc childG).groups,
      g.sc < 48 → g.stride < 2 ^ 31 := by
  dsimp only [Pure.insertNestedGroupState]; intro g hmem h48
  rcases List.mem_append.mp hmem with hset | hnew
  · rcases mem_set_cases hset with rfl | hin
    · exact h (st.groups[pPos]'hpPos) (List.getElem_mem hpPos) h48
    · exact h g hin h48
  · simp only [List.mem_singleton] at hnew; subst hnew
    dsimp only [Pure.GroupDesc.stride, Pure.mkNestedChildGroup] at h48 ⊢
    rw [Pure.groupStride_multi_slot h48 (Or.inr rfl)]
    have := (Pure.sizeClassStride_bounds h48).2; omega

/-- Monotonicity of `metaAreas` across `alloc_slot`: existing meta-areas keep their `base` and
    never shrink `carvedSlots`. -/
abbrev AllocSlotMetaMono (st st' : Pure.MallocngState) : Prop :=
  Pure.AllocSlotMetaMono st st'

theorem AllocSlotMetaMono.refl (st : Pure.MallocngState) : AllocSlotMetaMono st st :=
  Pure.AllocSlotMetaMono.refl st

theorem AllocSlotMetaMono.trans {st1 st2 st3 : Pure.MallocngState}
    (h12 : AllocSlotMetaMono st1 st2) (h23 : AllocSlotMetaMono st2 st3) :
    AllocSlotMetaMono st1 st3 :=
  Pure.AllocSlotMetaMono.trans h12 h23

theorem insertNestedGroupState_metaMono (st : Pure.MallocngState) (pPos : Nat)
    (pg' : Pure.GroupDesc) (sc : Nat) (childG : Pure.GroupDesc) :
    AllocSlotMetaMono st (Pure.insertNestedGroupState st pPos pg' sc childG) :=
  fun ma hma => ⟨ma, hma, rfl, Nat.le_refl _⟩

/-- Alias for `allocSlotSpecAt` (which now carries `Pure.AllocSlotMetaMono st st'` directly in `.post`). -/
abbrev allocSlotSpecMonoAt (vg : VaGranularity) (pl : LinkPlacement) (sc req : Nat) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) (fastSmall : Bool := false) : AbiSpec :=
  allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall

abbrev allocSlotSpecMono (pl : LinkPlacement) (sc req : Nat) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) (fastSmall : Bool := false) : AbiSpec :=
  allocSlotSpecMonoAt .gib64 pl sc req st physBudget slotsBudget fastSmall

#derive_abi_frames allocSlotSpecMonoAt as allocSlotSpecMono

theorem abiCallOk_allocSlotSpec_of_mono {vg : VaGranularity} {fastSmall : Bool} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {pl : LinkPlacement} {sc req : Nat}
    {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hok : AbiCallOk onExit entry ctx
      (allocSlotSpecMonoAt vg pl sc req st physBudget slotsBudget fastSmall)) :
    AbiCallOk onExit entry ctx (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  hok

theorem inv_initDone_eq_one_of_groups_pos {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hpos : 0 < st.groups.length) : st.initDone = 1 := by
  have hle1 := hinv.1; have h0 := hinv.2.2.2.2.2.2.2.2.1
  by_cases hz : st.initDone = 0
  · rw [(h0 hz).2.2.2.2.2.1] at hpos; simp at hpos
  · omega

theorem carved_not_in_freeMetaRing_sep {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) (m v : BitVec 64) :
    (ptsToU64 m .full v ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget) ⊢ ⌜m ∉ st.freeMetaRing⌝ := by
  by_cases hmem : m ∈ st.freeMetaRing
  · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hi_z : i < st.freeMetaRing.zipIdx.length := by rw [List.length_zipIdx]; exact hi
    have hget_z : st.freeMetaRing.zipIdx[i]'hi_z = (m, i) := by simp [List.getElem_zipIdx, hget]
    unfold allocMetaStateSepAt
    rw [sepList_extract (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx i hi_z, hget_z]
    unfold freeMetaNodeSep ptsToU64; dsimp only
    refine Entails.trans (Q := ptsTo m .full (leBytes64 v) ∗
        ptsTo m .full (leBytes64 (Pure.ringPrev st.freeMetaRing i))) (by sep_frame) ?_
    exact Entails.trans (ptsTo_disjoint_full (by simp) (by simp)) (false_elim _)
  · exact pure_intro hmem

private theorem sepList_groupSep_not_mem_metaAddr {vg : VaGranularity} (gs : List Pure.GroupDesc) (m v : BitVec 64) :
    (ptsToU64 m .full v ∗ sepList (groupSepAt vg) gs) ⊢ ⌜m ∉ gs.map Pure.GroupDesc.metaAddr⌝ := by
  by_cases hmem : m ∈ gs.map Pure.GroupDesc.metaAddr
  · obtain ⟨g, hg_mem, hg_ma⟩ := List.mem_map.mp hmem
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hg_mem
    rw [sepList_extract (groupSepAt vg) gs i hi, hget]; unfold groupSepAt ptsToU64; dsimp only; rw [hg_ma]
    refine Entails.trans (Q := ptsTo m .full (leBytes64 v) ∗ ptsTo m .full (leBytes64 g.prevMeta))
      (by sep_frame) (Entails.trans (ptsTo_disjoint_full (by simp) (by simp)) (false_elim _))
  · exact pure_intro hmem

theorem carved_not_in_groupsPost_sep {vg : VaGranularity} (st : Pure.MallocngState) (pPos : Nat) (m v : BitVec 64) :
    (ptsToU64 m .full v ∗ allocSlotGroupsPostSepAt vg st pPos) ⊢ ⌜m ∉ st.groups.map Pure.GroupDesc.metaAddr⌝ := by
  unfold allocSlotGroupsPostSepAt
  cases hget : st.groups[pPos]? with
  | none => simpa [hget] using sepList_groupSep_not_mem_metaAddr (vg := vg) st.groups m v
  | some g =>
    dsimp only
    by_cases hmem : m ∈ st.groups.map Pure.GroupDesc.metaAddr
    · obtain ⟨g0, hg0_mem, hg0_ma⟩ := List.mem_map.mp hmem
      obtain ⟨i, hi, hi_get⟩ := List.getElem_of_mem hg0_mem
      have hpPos : pPos < st.groups.length := Classical.byContradiction fun hge => by
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
        cases hget
      have hgp : st.groups[pPos]'hpPos = g := by
        rw [List.getElem?_eq_getElem hpPos] at hget
        exact Option.some.inj hget
      by_cases hip : i = pPos
      · subst hip
        have hg_ma : g.metaAddr = m := by rw [← hgp, hi_get, hg0_ma]
        have hdisj : (ptsToU64 m .full v ∗ groupSepPoppedForSlotAt vg g) ⊢ ⌜False⌝ := by
          unfold groupSepPoppedForSlotAt groupSepPoppedAt groupSepAt ptsToU64
          split
          · dsimp only; rw [hg_ma]
            refine Entails.trans (Q := ptsTo m .full (leBytes64 v) ∗ ptsTo m .full (leBytes64 g.prevMeta))
              (by sep_frame) (ptsTo_disjoint_full (by simp) (by simp))
          · dsimp only; rw [hg_ma]
            refine Entails.trans (Q := ptsTo m .full (leBytes64 v) ∗ ptsTo m .full (leBytes64 g.prevMeta))
              (by sep_frame) (ptsTo_disjoint_full (by simp) (by simp))
        exact Entails.trans (Q := ptsToU64 m .full v ∗ groupSepPoppedForSlotAt vg g)
          (by sep_frame) (Entails.trans hdisj (false_elim _))
      · have hg0_rest : g0 ∈ st.groups.take pPos ++ st.groups.drop (pPos + 1) := by
          rw [List.mem_append]
          by_cases hlt : i < pPos
          · left
            have : i < (st.groups.take pPos).length := by simp [List.length_take]; omega
            rw [← hi_get, ← List.getElem_take (h := this)]
            exact List.getElem_mem this
          · right
            have : i - (pPos + 1) < (st.groups.drop (pPos + 1)).length := by simp [List.length_drop]; omega
            have hidx : pPos + 1 + (i - (pPos + 1)) = i := by omega
            have hget_d : (st.groups.drop (pPos + 1))[i - (pPos + 1)]'this = g0 := by
              rw [List.getElem_drop]; simpa [hidx] using hi_get
            rw [← hget_d]
            exact List.getElem_mem this
        have hmem_rest : m ∈ (st.groups.take pPos ++ st.groups.drop (pPos + 1)).map Pure.GroupDesc.metaAddr :=
          List.mem_map.mpr ⟨g0, hg0_rest, hg0_ma⟩
        have hnot := sepList_groupSep_not_mem_metaAddr (vg := vg)
          (st.groups.take pPos ++ st.groups.drop (pPos + 1)) m v
        rw [sepList_append] at hnot
        refine Entails.trans (Q := ptsToU64 m .full v ∗
            (sepList (groupSepAt vg) (st.groups.take pPos) ∗ sepList (groupSepAt vg) (st.groups.drop (pPos + 1))))
          (by sep_frame) (Entails.trans hnot (pure_elim fun h => False.elim (h hmem_rest)))
    · exact pure_intro hmem

theorem CarvedMetaOk.of_metaMono {st2 st3 : Pure.MallocngState} {m : BitVec 64}
    (hcm : CarvedMetaOk st2 m) (hmono : AllocSlotMetaMono st2 st3)
    (hinv3 : Pure.MallocngStateInv st3) (hpos : 0 < st3.groups.length)
    (hnf : m ∉ st3.freeMetaRing) (hfr : m ∉ st3.groups.map Pure.GroupDesc.metaAddr) :
    CarvedMetaOk st3 m := by
  obtain ⟨ma, hma, k, hk, hm_eq⟩ := hcm.carved
  obtain ⟨ma', hma', hbase, hcarved_le⟩ := hmono ma hma
  exact ⟨inv_initDone_eq_one_of_groups_pos hinv3 hpos, hcm.nz, hcm.align8, hcm.min_addr,
    hcm.va_bound, ⟨ma', hma', k, Nat.lt_of_lt_of_le hk hcarved_le, by rw [hbase]; exact hm_eq⟩, hnf, hfr⟩

/-! ## 2. Bitfield, Free/Nested Slot Spatial, & `activeHeadMetaAddr` Helpers -/

private theorem pow2_mono_nb (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

theorem getLsbD_ofNat_false_of_lt {w x i : Nat} (hx : x < 2 ^ i) :
    (BitVec.ofNat w x).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_lt_two_pow hx]
  · simp [hi]

theorem sbfmSxtw64_ofNat_lt2p31 {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 64 n &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if (BitVec.ofNat 64 n).getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 n := by
  rw [getLsbD_ofNat_false_of_lt hn]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq; change (n % 2 ^ 64 &&& 4294967295) = n % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

theorem packMetaFlags_lo8_and1f {lastIdx sc mapPages : Nat} {freeable : Bool} (hlast : lastIdx < 32) :
    (BitVec.zeroExtend 64
      (BitVec.truncate 8 (Pure.packMetaFlags lastIdx freeable sc mapPages))) &&& 0x1f#64 =
      BitVec.ofNat 64 lastIdx := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hlast]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  by_cases hi5 : i < 5
  · have h31 : (0x1f#64 : BitVec 64).getLsbD i = true := by revert hi5; decide +revert
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable <;> (revert hi5; decide +revert)
    simp only [hi, show i < 8 by omega, h31, hfr, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      show i < 6 by omega, show i < 12 by omega, decide_true, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.and_true, Bool.or_false]
  · have h31 := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5) (pow2_mono_nb 5 i (by omega)))
    have hli := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (show lastIdx < 2 ^ 5 by omega) (pow2_mono_nb 5 i (by omega)))
    simp only [h31, hli, Bool.and_false]

theorem packMetaFlags_and_hi52_zero {lastIdx sc : Nat} {freeable : Bool} :
    (Pure.packMetaFlags lastIdx freeable sc 0) &&& 0xfffffffffffff000#64 = 0#64 := by
  unfold Pure.packMetaFlags; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  by_cases hi12 : i < 12
  · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert hi12; decide +revert
    simp [hmask]
  · have hli := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono_nb 5 i (by omega)))
    have hsc6 := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (show sc % 64 < 2 ^ 6 by omega) (pow2_mono_nb 6 (i - 6) (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 12) (pow2_mono_nb 12 i (by omega)))
    simp [hi12, show ¬(i < 6) by omega, hli, hfr, hsc6]

theorem packMetaFlags_lo16_ubfx6 {lastIdx sc mapPages : Nat} {freeable : Bool} (hsc : sc < 64) :
    ((BitVec.zeroExtend 64
      (BitVec.truncate 16 (Pure.packMetaFlags lastIdx freeable sc mapPages))) >>> 6) &&& 0x3f#64 =
      BitVec.ofNat 64 sc := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hsc]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend, BitVec.truncate,
    BitVec.getLsbD_setWidth]
  by_cases hi6 : i < 6
  · have h63 : (0x3f#64 : BitVec 64).getLsbD i = true := by revert hi6; decide +revert
    have hli := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono_nb 5 (6 + i) (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD (6 + i) = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (pow2_mono_nb 6 (6 + i) (by omega)))
    simp only [show 6 + i < 64 by omega, show 6 + i < 16 by omega, h63, hli, hfr, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show ¬(6 + i < 6) by omega, show 6 + i < 12 by omega, show 6 + i - 6 = i by omega,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.false_or, Bool.or_false]
  · have h63 := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6) (pow2_mono_nb 6 i (by omega)))
    have hsc_hi := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (show sc < 2 ^ 6 by omega) (pow2_mono_nb 6 i (by omega)))
    simp only [h63, hsc_hi, Bool.and_false]

/-! ## 3. Nested `size_to_class(prod + 12)` V4 Stepper (`blk 89..90 -> blk 91`) -/

private theorem sxtw32_lsl1_ofNat32_nb {n : Nat} (hn : n < 48) :
    (BitVec.ofNat 32 n).signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * n) :=
  (by decide : ∀ k : Fin 48,
    (BitVec.ofNat 32 k.val).signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * k.val)) ⟨n, hn⟩

private theorem sxtw32_lsl1_ofNat_nb {n : Nat} (hn : n < 48) :
    ((BitVec.ofNat 64 n).truncate 32).signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * n) :=
  (by decide : ∀ k : Fin 48,
    ((BitVec.ofNat 64 k.val).truncate 32).signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * k.val)) ⟨n, hn⟩

private theorem blk90_debruijn_idx_bv {q : Nat} (hq : q ≤ 127) :
    let w1 := BitVec.truncate 32 (BitVec.ofNat 64 q + 1#64)
    let s0 := (w1 >>> ((2#32 : BitVec 32).toNat % 32)) ||| (w1 >>> ((1#32 : BitVec 32).toNat % 32))
    let s2 := s0 ||| (s0 >>> ((2#32 : BitVec 32).toNat % 32))
    let s4 := s2 ||| (s2 >>> ((4#32 : BitVec 32).toNat % 32))
    let s8 := s4 ||| (s4 >>> ((8#32 : BitVec 32).toNat % 32))
    let s16 := s8 ||| (s8 >>> ((16#32 : BitVec 32).toNat % 32))
    let p2 := (s16 + 1#32) &&& ~~~s16
    let mul := 0#32 + (p2 * 0x076be629#32)
    BitVec.zeroExtend 64 (mul >>> ((0x1b#32 : BitVec 32).toNat % 32)) =
      BitVec.ofNat 64 (Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1))) :=
  (by decide : ∀ q' : Fin 128,
    let w1 := BitVec.truncate 32 (BitVec.ofNat 64 q'.val + 1#64)
    let s0 := (w1 >>> ((2#32 : BitVec 32).toNat % 32)) ||| (w1 >>> ((1#32 : BitVec 32).toNat % 32))
    let s2 := s0 ||| (s0 >>> ((2#32 : BitVec 32).toNat % 32))
    let s4 := s2 ||| (s2 >>> ((4#32 : BitVec 32).toNat % 32))
    let s8 := s4 ||| (s4 >>> ((8#32 : BitVec 32).toNat % 32))
    let s16 := s8 ||| (s8 >>> ((16#32 : BitVec 32).toNat % 32))
    let p2 := (s16 + 1#32) &&& ~~~s16
    let mul := 0#32 + (p2 * 0x076be629#32)
    BitVec.zeroExtend 64 (mul >>> ((0x1b#32 : BitVec 32).toNat % 32)) =
      BitVec.ofNat 64 (Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q'.val + 1)))) ⟨q, by omega⟩

private theorem blk90_k_offsets {bDeb : BitVec 8} {k : Nat} (hk_eq : bDeb.toNat = k)
    (hk_lo : 3 ≤ k) (hk_hi : k ≤ 12) :
    let base := (k - 1) * 4
    let b32 := (BitVec.truncate 32 (BitVec.zeroExtend 64 bDeb) - 1#32) <<< ((2#32 : BitVec 32).toNat % 32)
    b32 = BitVec.ofNat 32 base ∧
    b32 + 1#32 = BitVec.ofNat 32 (base + 1) ∧
    b32 + 2#32 = BitVec.ofNat 32 (base + 2) := by
  have hb : bDeb = BitVec.ofNat 8 k := by
    apply BitVec.eq_of_toNat_eq; rw [hk_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  subst hb
  exact (by decide : ∀ kf : Fin 13, 3 ≤ kf.val →
    let base := (kf.val - 1) * 4
    let b32 := (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 kf.val)) - 1#32) <<< ((2#32 : BitVec 32).toNat % 32)
    b32 = BitVec.ofNat 32 base ∧
    b32 + 1#32 = BitVec.ofNat 32 (base + 1) ∧
    b32 + 2#32 = BitVec.ofNat 32 (base + 2)) ⟨k, by omega⟩ hk_lo

private theorem bv64_ugt_iff_nb (a b : BitVec 64) :
    (BitVec.ule b a && !(a - b == 0#64)) = decide (b.toNat < a.toNat) := by
  by_cases h : b.toNat < a.toNat
  · have hule : BitVec.ule b a = true := by simpa [BitVec.ule] using Nat.le_of_lt h
    have hne : a - b ≠ 0#64 := fun hz => by
      have : a = b := by bv_omega
      subst this; omega
    simp [h, hule, beq_eq_false_iff_ne.mpr hne]
  · simp only [h, decide_false]
    by_cases heq : a = b
    · subst heq; simp
    · have hlt : a.toNat < b.toNat := by
        have hne : a.toNat ≠ b.toNat := fun hn => heq (BitVec.eq_of_toNat_eq hn)
        omega
      have hule : BitVec.ule b a = false := by
        change decide (b.toNat ≤ a.toNat) = false; exact decide_eq_false (by omega)
      simp [hule]

private def evalPureNLocal (sym ab : Nat → BitVec 64) (tls : BitVec 64) :
    Nat → List Op → List Val → List Val × List Op
  | 0, ops, env => (env, ops)
  | n + 1, .pure pop argVars :: rest, env =>
    evalPureNLocal sym ab tls n rest (evalCorePureOp sym ab tls pop (envGetList env argVars) :: env)
  | _, ops, env => (env, ops)

private theorem wpOps_evalPureNLocal {envCtx cfg ab onExit ops env k} {P : SepProp} (n : Nat)
    (h : let r := evalPureNLocal envCtx.symAddr ab cfg.tlsBase n ops env
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit r.2 r.1 k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction n generalizing ops env with
  | zero => exact h
  | succ n ih =>
    cases ops with
    | nil => exact h
    | cons op rest =>
      cases op with
      | pure pop argVars =>
        simp only [wpOps, wpOp_pure_erased_eq]
        exact ih h
      | _ => exact h

private theorem bv_trunc32_zext64_nb (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem bv64_add_ofInt0_nb (a : BitVec 64) :
    a + BitVec.ofInt 64 0 = a := BitVec.add_zero a

private theorem bv64_shl_1_nb (a : BitVec 64) :
    a <<< ((1#64 : BitVec 64).toNat % 64) = a <<< 1 := rfl

private theorem wpOps_evalN_step {envCtx cfg ab onExit ops env k n env' ops'} {P : SepProp}
    (heq : evalPureNLocal envCtx.symAddr ab cfg.tlsBase n ops env = (env', ops'))
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops' env' k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  refine wpOps_evalPureNLocal n ?_
  rw [heq]; exact h

private theorem envGet_cons_zero (a : Val) (xs : List Val) :
    envGet (a :: xs) 0 = a := rfl

private theorem envGet_cons_succ (a : Val) (xs : List Val) (n : Nat) :
    envGet (a :: xs) (n + 1) = envGet xs n := rfl

private def blk90Ops0 : List Op := [
  .pure (.const .w64 0x1#64) [], .pure (.bin .add .w64) [3, 0],
  .pure (.const .w32 0xe629#32) [], .pure (.zext .w32 .w64) [0],
  .pure (.trunc .w64 .w32) [0], .pure (.const .w32 0x76b#32) [],
  .pure (.insertBits .w32 16 16) [1, 0], .pure (.zext .w32 .w64) [0],
  .pure (.symAddr 12 0) [], .pure (.const .w64 0xfffffffffffff000#64) [],
  .pure (.bin .and .w64) [1, 0], .pure (.trunc .w64 .w32) [9],
  .pure (.const .w32 0x2#32) [], .pure (.bin .lshr .w32) [1, 0],
  .pure (.zext .w32 .w64) [0], .pure (.symAddr 12 0) [],
  .pure (.const .w64 0xfff#64) [], .pure (.bin .and .w64) [1, 0]]

private def blk90Ops18 : List Op := [
  .pure (.bin .add .w64) [7, 0], .pure (.trunc .w64 .w32) [4],
  .pure (.trunc .w64 .w32) [18], .pure (.const .w32 0x1#32) [],
  .pure (.bin .lshr .w32) [1, 0], .pure (.bin .or .w32) [3, 0],
  .pure (.zext .w32 .w64) [0], .pure (.symAddr 11 0) [],
  .pure (.const .w64 0xfff#64) [], .pure (.bin .and .w64) [1, 0],
  .pure (.bin .add .w64) [29, 0], .pure (.trunc .w64 .w32) [4],
  .pure (.trunc .w64 .w32) [5], .pure (.const .w32 0x2#32) [],
  .pure (.bin .lshr .w32) [1, 0], .pure (.bin .or .w32) [3, 0],
  .pure (.zext .w32 .w64) [0]]

private def blk90OpsOrLshr (sh : BitVec 32) : List Op := [
  .pure (.trunc .w64 .w32) [0], .pure (.trunc .w64 .w32) [1],
  .pure (.const .w32 sh) [], .pure (.bin .lshr .w32) [1, 0],
  .pure (.bin .or .w32) [3, 0], .pure (.zext .w32 .w64) [0]]

private def blk90Ops53 : List Op := [
  .pure (.trunc .w64 .w32) [0], .pure (.const .w32 0x1#32) [],
  .pure (.bin .add .w32) [1, 0], .pure (.zext .w32 .w64) [0],
  .pure (.trunc .w64 .w32) [0], .pure (.trunc .w64 .w32) [5],
  .pure (.un .not .w32) [0], .pure (.bin .and .w32) [2, 0],
  .pure (.zext .w32 .w64) [0], .pure (.trunc .w64 .w32) [0],
  .pure (.trunc .w64 .w32) [55], .pure (.const .w32 0x0#32) [],
  .pure (.bin .mul .w32) [2, 1], .pure (.bin .add .w32) [1, 0],
  .pure (.zext .w32 .w64) [0], .pure (.trunc .w64 .w32) [0],
  .pure (.const .w32 0x1b#32) [], .pure (.bin .lshr .w32) [1, 0],
  .pure (.zext .w32 .w64) [0], .pure (.trunc .w64 .w32) [0],
  .pure (.zext .w32 .w64) [0], .pure (.bin .add .w64) [55, 0]]

private def blk90Ops76 : List Op := [
  .pure (.zext .w8 .w64) [0], .pure (.const .w64 0x0#64) [],
  .pure (.bin .or .w64) [0, 49], .pure (.trunc .w64 .w32) [2],
  .pure (.const .w32 0x1#32) [], .pure (.bin .sub .w32) [1, 0],
  .pure (.zext .w32 .w64) [0], .pure (.trunc .w64 .w32) [0],
  .pure (.const .w32 0x2#32) [], .pure (.bin .shl .w32) [1, 0],
  .pure (.zext .w32 .w64) [0], .pure (.trunc .w64 .w32) [0],
  .pure (.const .w32 0x1#32) [], .pure (.bin .add .w32) [1, 0],
  .pure (.zext .w32 .w64) [0], .pure (.trunc .w64 .w32) [4],
  .pure (.const .w32 0x2#32) [], .pure (.bin .add .w32) [1, 0],
  .pure (.zext .w32 .w64) [0], .pure (.trunc .w64 .w32) [4],
  .pure (.sext .w32 .w64) [0], .pure (.const .w64 0x1#64) [],
  .pure (.bin .shl .w64) [1, 0], .pure (.bin .add .w64) [70, 0]]

private def blk90Ops101 : List Op := [
  .pure (.zext .w16 .w64) [0], .pure (.bin .sub .w64) [100, 0],
  .pure (.const .w64 0x0#64) [], .pure (.cmp .slt .w64) [1, 0],
  .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [104, 4],
  .pure (.ovf .subS .w64) [105, 5], .pure .boolNot [2],
  .pure .boolAnd [2, 0], .pure (.trunc .w64 .w32) [15],
  .pure (.trunc .w64 .w32) [24], .pure (.select (.int .w32)) [2, 1, 0],
  .pure (.zext .w32 .w64) [0], .pure (.trunc .w64 .w32) [0],
  .pure (.sext .w32 .w64) [0], .pure (.const .w64 0x1#64) [],
  .pure (.bin .shl .w64) [1, 0], .pure (.bin .add .w64) [39, 0]]

private def blk90Ops120 : List Op := [
  .pure (.zext .w16 .w64) [0], .pure (.bin .sub .w64) [119, 0],
  .pure (.const .w64 0x0#64) [], .pure (.cmp .slt .w64) [1, 0],
  .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .uge .w64) [123, 4],
  .pure (.ovf .subS .w64) [124, 5], .pure .boolNot [2],
  .pure .boolAnd [2, 0], .pure .boolNot [0],
  .pure (.trunc .w64 .w32) [16], .pure (.trunc .w64 .w32) [17],
  .pure (.const .w32 0x1#32) [], .pure (.bin .add .w32) [1, 0],
  .pure (.select (.int .w32)) [4, 3, 0], .pure (.zext .w32 .w64) [0]]

private theorem blk90_seg0_17 (sym ab : Nat → BitVec 64) (tls : BitVec 64)
    {debAddr : BitVec 64} {q : Nat}
    (hSymDeb : sym 12 = debAddr)
    (e0 : List Val) (rest : List Op) (he0_2 : envGet e0 2 = .int .w64 (BitVec.ofNat 64 q)) :
    let w1 := BitVec.truncate 32 (BitVec.ofNat 64 q + 1#64)
    ∃ env18,
      evalPureNLocal sym ab tls 18 (blk90Ops0 ++ rest) e0 = (env18, rest) ∧
      envGet env18 0 = .int .w64 (debAddr &&& 0xfff#64) ∧
      envGet env18 3 = .int .w64 (BitVec.zeroExtend 64 (w1 >>> ((2#32 : BitVec 32).toNat % 32))) ∧
      envGet env18 7 = .int .w64 (debAddr &&& 0xfffffffffffff000#64) ∧
      envGet env18 10 = .int .w64 (BitVec.zeroExtend 64 0x076be629#32) ∧
      envGet env18 16 = .int .w64 (BitVec.ofNat 64 q + 1#64) ∧
      (∀ i, envGet env18 (i + 18) = envGet e0 i) := by
  intro w1
  have hkConst : bvInsertBits 16 16 0xe629#32 0x076b#32 = 0x076be629#32 := rfl
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [blk90Ops0, List.cons_append, List.nil_append, evalPureNLocal, evalCorePureOp, evalBinOp,
      envGetList, envGet_cons_zero, envGet_cons_succ, List.map_cons, List.map_nil, argAt,
      Val.asInt, ↓reduceDIte, W.bits, bv_trunc32_zext64_nb, bv64_add_ofInt0_nb, he0_2, hSymDeb, hkConst]
    rfl
  · simp only [envGet_cons_zero]
  · simp only [envGet_cons_zero, envGet_cons_succ]; rfl
  · simp only [envGet_cons_zero, envGet_cons_succ]
  · simp only [envGet_cons_zero, envGet_cons_succ]
  · simp only [envGet_cons_zero, envGet_cons_succ]
  · intro i; simp only [envGet_cons_succ]

private theorem blk90_seg18_34 (sym ab : Nat → BitVec 64) (tls : BitVec 64)
    {scAddr debAddr : BitVec 64} {q : Nat}
    (hSymSc : sym 11 = scAddr)
    (env18 : List Val) (rest : List Op)
    (h0 : envGet env18 0 = .int .w64 (debAddr &&& 0xfff#64))
    (h3 : envGet env18 3 = .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 q + 1#64) >>> ((2#32 : BitVec 32).toNat % 32))))
    (h7 : envGet env18 7 = .int .w64 (debAddr &&& 0xfffffffffffff000#64))
    (h16 : envGet env18 16 = .int .w64 (BitVec.ofNat 64 q + 1#64))
    (h19 : envGet env18 19 = .int .w64 (Arm64.Obj.pageOf scAddr)) :
    let w1 := BitVec.truncate 32 (BitVec.ofNat 64 q + 1#64)
    let s0 := (w1 >>> ((2#32 : BitVec 32).toNat % 32)) ||| (w1 >>> ((1#32 : BitVec 32).toNat % 32))
    let s2 := s0 ||| (s0 >>> ((2#32 : BitVec 32).toNat % 32))
    ∃ tail35,
      evalPureNLocal sym ab tls 17 (blk90Ops18 ++ rest) env18 =
        (.int .w64 (BitVec.zeroExtend 64 s2) :: tail35, rest) ∧
      envGet tail35 5 = .int .w64 scAddr ∧
      envGet tail35 15 = .int .w64 debAddr ∧
      (∀ i, envGet tail35 (i + 16) = envGet env18 i) := by
  intro w1 s0 s2
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [blk90Ops18, List.cons_append, List.nil_append, evalPureNLocal, evalCorePureOp, evalBinOp,
      envGetList, envGet_cons_zero, envGet_cons_succ, List.map_cons, List.map_nil, argAt,
      Val.asInt, ↓reduceDIte, W.bits, bv_trunc32_zext64_nb, bv64_add_ofInt0_nb, h0, h3, h7, h16, h19,
      hSymSc, bv64_pageOf_add_lo12, bv64_pageOf_add_lo12']
    rfl
  · simp only [envGet_cons_zero, envGet_cons_succ]
  · simp only [envGet_cons_zero, envGet_cons_succ]
  · intro i; simp only [envGet_cons_succ]

private theorem blk90_seg_or_lshr (sym ab : Nat → BitVec 64) (tls : BitVec 64)
    (sh : BitVec 32) (v : BitVec 32) (tail : List Val) (rest : List Op) :
    let w := v ||| (v >>> (sh.toNat % 32))
    ∃ tail',
      evalPureNLocal sym ab tls 6 (blk90OpsOrLshr sh ++ rest) (.int .w64 (BitVec.zeroExtend 64 v) :: tail) =
        (.int .w64 (BitVec.zeroExtend 64 w) :: tail', rest) ∧
      (∀ i, envGet tail' (i + 5) = envGet (.int .w64 (BitVec.zeroExtend 64 v) :: tail) i) := by
  intro w
  apply Exists.intro
  refine ⟨?_, ?_⟩
  · simp only [blk90OpsOrLshr, w, List.cons_append, List.nil_append, evalPureNLocal, evalCorePureOp,
      evalBinOp, envGetList, envGet_cons_zero, envGet_cons_succ, List.map_cons, List.map_nil,
      argAt, Val.asInt, ↓reduceDIte, W.bits, bv_trunc32_zext64_nb]
    rfl
  · intro i; simp only [envGet_cons_succ]

private theorem blk90_seg53_74 (sym ab : Nat → BitVec 64) (tls : BitVec 64)
    {debAddr : BitVec 64} {s16 : BitVec 32} (tail53 : List Val) (rest : List Op)
    (hDeb : envGet tail53 33 = .int .w64 debAddr)
    (hK : envGet tail53 44 = .int .w64 (BitVec.zeroExtend 64 0x076be629#32)) :
    let p2 := (s16 + 1#32) &&& ~~~s16
    let mul := 0#32 + (p2 * 0x076be629#32)
    ∃ env75,
      evalPureNLocal sym ab tls 22 (blk90Ops53 ++ rest)
        (.int .w64 (BitVec.zeroExtend 64 s16) :: tail53) = (env75, rest) ∧
      (envGet env75 0).as64 = debAddr + BitVec.zeroExtend 64 (mul >>> ((0x1b#32 : BitVec 32).toNat % 32)) ∧
      (∀ i, envGet env75 (i + 22) = envGet (.int .w64 (BitVec.zeroExtend 64 s16) :: tail53) i) := by
  intro p2 mul
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · simp only [blk90Ops53, List.cons_append, List.nil_append, evalPureNLocal, evalCorePureOp, evalBinOp,
      evalUnOp, envGetList, envGet_cons_zero, envGet_cons_succ, List.map_cons, List.map_nil,
      argAt, Val.asInt, ↓reduceDIte, W.bits, bv_trunc32_zext64_nb, hDeb, hK]
    rfl
  · simp only [envGet_cons_zero, Val.as64]; rfl
  · intro i; simp only [envGet_cons_succ]

private theorem blk90_seg76_99 (sym ab : Nat → BitVec 64) (tls : BitVec 64)
    {scAddr : BitVec 64} {bDeb : BitVec 8} {base : Nat} (env75 : List Val) (rest : List Op)
    (hSc : envGet env75 46 = .int .w64 scAddr)
    (hb32 : (BitVec.truncate 32 (BitVec.zeroExtend 64 bDeb) - 1#32) <<< ((2#32 : BitVec 32).toNat % 32) =
      BitVec.ofNat 32 base)
    (hb1 : (BitVec.truncate 32 (BitVec.zeroExtend 64 bDeb) - 1#32) <<< ((2#32 : BitVec 32).toNat % 32) + 1#32 =
      BitVec.ofNat 32 (base + 1))
    (hb2 : (BitVec.truncate 32 (BitVec.zeroExtend 64 bDeb) - 1#32) <<< ((2#32 : BitVec 32).toNat % 32) + 2#32 =
      BitVec.ofNat 32 (base + 2)) :
    ∃ env100,
      evalPureNLocal sym ab tls 24 (blk90Ops76 ++ rest) (.int .w8 bDeb :: env75) = (env100, rest) ∧
      (envGet env100 0).as64 = scAddr + (BitVec.ofNat 32 (base + 1)).signExtend 64 <<< 1 ∧
      envGet env100 5 = .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (base + 2))) ∧
      envGet env100 13 = .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 base)) ∧
      envGet env100 21 = .int .w64 scAddr ∧
      (∀ i, envGet env100 (i + 25) = envGet env75 i) := by
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [blk90Ops76, List.cons_append, List.nil_append, evalPureNLocal, evalCorePureOp, evalBinOp,
      envGetList, envGet_cons_zero, envGet_cons_succ, List.map_cons, List.map_nil, argAt,
      Val.asInt, ↓reduceDIte, W.bits, bv_trunc32_zext64_nb, bv64_shl_1_nb, BitVec.zero_or, hSc]
    rfl
  · simp only [envGet_cons_zero, Val.as64, hb1]
  · simp only [envGet_cons_zero, envGet_cons_succ, hb2]
  · simp only [envGet_cons_zero, envGet_cons_succ, hb32]
  · simp only [envGet_cons_zero, envGet_cons_succ]
  · intro i; simp only [envGet_cons_succ]

private theorem blk90_seg101_118 (sym ab : Nat → BitVec 64) (tls : BitVec 64)
    {scAddr : BitVec 64} {q base cur : Nat} {u1 : BitVec 16} (env100 : List Val) (rest : List Op)
    (hQ1 : envGet env100 98 = .int .w64 (BitVec.ofNat 64 (q + 1)))
    (hB2 : envGet env100 5 = .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (base + 2))))
    (hB0 : envGet env100 13 = .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 base)))
    (hSc : envGet env100 21 = .int .w64 scAddr)
    (hCmp1 : (BitVec.ule (BitVec.zeroExtend 64 u1) (BitVec.ofNat 64 (q + 1)) &&
      !(BitVec.ofNat 64 (q + 1) - BitVec.zeroExtend 64 u1 == 0#64)) = decide (u1.toNat < q + 1))
    (hCur : (if decide (u1.toNat < q + 1) = true then BitVec.ofNat 32 (base + 2) else BitVec.ofNat 32 base) =
      BitVec.ofNat 32 cur) :
    ∃ env119,
      evalPureNLocal sym ab tls 18 (blk90Ops101 ++ rest) (.int .w16 u1 :: env100) = (env119, rest) ∧
      (envGet env119 0).as64 = scAddr + (BitVec.ofNat 32 cur).signExtend 64 <<< 1 ∧
      envGet env119 5 = .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 cur)) ∧
      (∀ i, envGet env119 (i + 19) = envGet env100 i) := by
  have hsel32 : ∀ (b : Bool) (x y : BitVec 32),
      Val.asInt W.w32 (if (if b = true then Val.int W.w32 x else Val.int W.w32 y).ty = Ty.int W.w32 then
        if b = true then Val.int W.w32 x else Val.int W.w32 y
      else Val.default (Ty.int W.w32)) = if b = true then x else y := fun b x y => by
    cases b <;> simp [Val.ty, Val.asInt]
  dsimp only [Val.asInt] at hsel32
  apply Exists.intro
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [blk90Ops101, List.cons_append, List.nil_append, evalPureNLocal, evalCorePureOp, evalBinOp,
      evalCmpPred, evalOvfPred, envGetList, envGet_cons_zero, envGet_cons_succ, List.map_cons,
      List.map_nil, argAt, Val.asInt, Val.asBool, ↓reduceDIte, W.bits,
      bv_trunc32_zext64_nb, bv64_shl_1_nb, hQ1, hB2, hB0, hSc, hCmp1, hsel32, hCur]
    rfl
  · simp only [envGet_cons_zero, Val.as64]
  · simp only [envGet_cons_zero, envGet_cons_succ]
  · intro i; simp only [envGet_cons_succ]

private theorem blk90_seg120_135 (sym ab : Nat → BitVec 64) (tls : BitVec 64)
    {q cur pSc : Nat} {uCur : BitVec 16} (env119 : List Val)
    (hQ1 : envGet env119 117 = .int .w64 (BitVec.ofNat 64 (q + 1)))
    (hCur : envGet env119 5 = .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 cur)))
    (hCmp2 : (!(BitVec.ule (BitVec.zeroExtend 64 uCur) (BitVec.ofNat 64 (q + 1)) &&
      !(BitVec.ofNat 64 (q + 1) - BitVec.zeroExtend 64 uCur == 0#64))) = decide (¬ uCur.toNat < q + 1))
    (hPsc : BitVec.zeroExtend 64
      (if decide (¬ uCur.toNat < q + 1) = true then BitVec.ofNat 32 cur else BitVec.ofNat 32 cur + 1#32) =
      BitVec.ofNat 64 pSc) :
    ∃ env136,
      evalPureNLocal sym ab tls 16 blk90Ops120 (.int .w16 uCur :: env119) = (env136, []) ∧
      envGet env136 0 = .int .w64 (BitVec.ofNat 64 pSc) ∧
      (∀ i, envGet env136 (i + 17) = envGet env119 i) := by
  have hsel32 : ∀ (b : Bool) (x y : BitVec 32),
      Val.asInt W.w32 (if (if b = true then Val.int W.w32 x else Val.int W.w32 y).ty = Ty.int W.w32 then
        if b = true then Val.int W.w32 x else Val.int W.w32 y
      else Val.default (Ty.int W.w32)) = if b = true then x else y := fun b x y => by
    cases b <;> simp [Val.ty, Val.asInt]
  dsimp only [Val.asInt] at hsel32
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · simp only [blk90Ops120, evalPureNLocal, evalCorePureOp, evalBinOp, evalCmpPred, evalOvfPred,
      envGetList, envGet_cons_zero, envGet_cons_succ, List.map_cons, List.map_nil, argAt,
      Val.asInt, Val.asBool, ↓reduceDIte, W.bits,
      bv_trunc32_zext64_nb, hQ1, hCur, hCmp2, hsel32, hPsc]
    rfl
  · simp only [envGet_cons_zero]
  · intro i; simp only [envGet_cons_succ]

private theorem blk90_find_eq :
    allocSlotFn.blocks[90]? = some (asFnBlocks4[10]'(by decide)) := rfl

set_option maxRecDepth 2000 in
private theorem blk90_ops_decomp :
    (asFnBlocks4[10]'(by decide)).ops =
    blk90Ops0 ++ (blk90Ops18 ++ (blk90OpsOrLshr 4#32 ++ (blk90OpsOrLshr 8#32 ++ (blk90OpsOrLshr 16#32 ++
      (blk90Ops53 ++ (.load .w8 0 :: (blk90Ops76 ++ (.load .w16 0 ::
        (blk90Ops101 ++ (.load .w16 0 :: blk90Ops120)))))))))) := rfl

private theorem blk90_term_eq :
    (asFnBlocks4[10]'(by decide)).term = .br 91 [145, 144, 143, 142, 141, 140, 139, 0, 137, 136] := rfl

private theorem blk90_cmp1_iff {q : Nat} (hq : q ≤ 127) (u : BitVec 16) :
    (BitVec.ule (BitVec.zeroExtend 64 u) (BitVec.ofNat 64 (q + 1)) &&
      !(BitVec.ofNat 64 (q + 1) - BitVec.zeroExtend 64 u == 0#64)) = decide (u.toNat < q + 1) := by
  rw [bv64_ugt_iff_nb]
  have hu : u.toNat < 2 ^ 64 :=
    Nat.lt_trans u.isLt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 16 < 64))
  have hq' : q + 1 < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by omega : q + 1 < 2 ^ 16) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 16 ≤ 64))
  simp only [BitVec.zeroExtend, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hq', Nat.mod_eq_of_lt hu]

private theorem blk90_cmp2_iff {q : Nat} (hq : q ≤ 127) (u : BitVec 16) :
    (!(BitVec.ule (BitVec.zeroExtend 64 u) (BitVec.ofNat 64 (q + 1)) &&
      !(BitVec.ofNat 64 (q + 1) - BitVec.zeroExtend 64 u == 0#64))) = decide (¬ u.toNat < q + 1) := by
  rw [blk90_cmp1_iff hq u]
  by_cases hc : u.toNat < q + 1 <;> simp [hc]

private theorem blk90_psc_bv {cur : Nat} (hcur : cur < 48) (b : Bool) :
    BitVec.zeroExtend 64 (if b = true then BitVec.ofNat 32 cur else BitVec.ofNat 32 cur + 1#32) =
      BitVec.ofNat 64 (if b = true then cur else cur + 1) :=
  (by decide : ∀ (c : Fin 48) (f : Bool),
    BitVec.zeroExtend 64 (if f = true then BitVec.ofNat 32 c.val else BitVec.ofNat 32 c.val + 1#32) =
      BitVec.ofNat 64 (if f = true then c.val else c.val + 1)) ⟨cur, hcur⟩ b

/-- Steps `alloc_slot+0x664 .. 0x6e4` (`blk 89..90 -> blk 91`) in ProofLib V4, computing
    `preq = prod + 12` and `pSc = Pure.sizeToClass preq`. -/
theorem step_nested_sizeToClass_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {rPost ePost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {sc cnt : Nat} {x19 x20 x21 x22 x23 x24 x28 : BitVec 64}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsctab : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (_hsc : sc < 48) (_hcnt2 : 2 ≤ cnt) (_hcnt31 : cnt ≤ 31)
    (hfit : cnt * Pure.sizeClassStride sc + 16 ≤ 2048)
    (hcont :
      let preq := cnt * Pure.sizeClassStride sc + 12
      let pSc := Pure.sizeToClass preq
      (ctx ∗ F) ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 91
        [.int .w64 (BitVec.ofNat 64 preq), .int .w64 x19, .int .w64 x20, .int .w64 x21,
          .int .w64 x22, .int .w64 x23, .int .w64 x24, .int .w64 (BitVec.ofNat 64 pSc),
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId)), .int .w64 x28]) :
    (ctx ∗ F) ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab rPost ePost onExit 89
      [.int .w64 (BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc)), .int .w64 x19, .int .w64 x20,
        .int .w64 x21, .int .w64 x22, .int .w64 x23, .int .w64 x24,
        .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId)), .int .w64 x28] := by
  let prod := cnt * Pure.sizeClassStride sc
  let q := cnt * Pure.sizeClassUnits sc
  let preq := prod + 12
  have hprod_eq : prod = 16 * q := by dsimp only [prod, q, Pure.sizeClassStride, Pure.UNIT]; ac_rfl
  have hq_hi : q ≤ 127 := by omega
  have hpreq_q : (preq + 3) / 16 = q := by omega
  have hpSc_eq : Pure.sizeToClass preq = Pure.sizeToClassFromQ q := by unfold Pure.sizeToClass; rw [hpreq_q]
  have hlsr_q : BitVec.ofNat 64 prod >>> 4 = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : prod < 2 ^ 64), Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]
    omega
  have hadd_preq : BitVec.ofNat 64 prod + 12#64 = BitVec.ofNat 64 preq := by
    apply BitVec.eq_of_toNat_eq
    simp [preq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : prod < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : prod + 12 < 2 ^ 64)]
  -- `blk 89`: check `prod ≤ 0x90` (`q ≤ 9`)
  wp_erased_enter
  wp_erased_pure
  wp_erased_term
  rw [hadd_preq, hlsr_q]
  have hle9_iff :
      (!(BitVec.ule 0x90#64 (BitVec.ofNat 64 prod) && !(BitVec.ofNat 64 prod - 0x90#64 == 0#64))) =
      decide (q ≤ 9) := by
    rw [hprod_eq]
    exact (by decide : ∀ q' : Fin 128,
      (!(BitVec.ule 0x90#64 (BitVec.ofNat 64 (16 * q'.val)) &&
        !(BitVec.ofNat 64 (16 * q'.val) - 0x90#64 == 0#64))) = decide (q'.val ≤ 9)) ⟨q, by omega⟩
  rw [hle9_iff]
  by_cases hq9 : q ≤ 9
  · simp only [hq9, decide_true, ↓reduceIte]
    have hsc_q : Pure.sizeToClass preq = q := by rw [hpSc_eq]; unfold Pure.sizeToClassFromQ; simp [hq9]
    rw [← hsc_q]
    exact hcont
  · simp only [hq9, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hq_gt9 : 9 < q := by omega
    obtain ⟨hidx_lt, hk_lo, hk_hi, hb3_lt, _, _⟩ := Pure.sizeToClassFromQ_large_bounds hq_gt9 (by omega)
    generalize hidx_eq : Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1)) = idx at hidx_lt hk_lo hk_hi hb3_lt
    generalize hbDeb_eq : Pure.debruijn32Bytes.getD idx 0#8 = bDeb at hk_lo hk_hi hb3_lt
    generalize hk_eq : bDeb.toNat = k at hk_lo hk_hi hb3_lt
    generalize hbase_eq : (k - 1) * 4 = base at hb3_lt
    generalize hcur_raw : (if Pure.sizeClassUnits (base + 1) < q + 1 then base + 2 else base) = cur
    have hcur_lt48 : cur < 48 := by rw [← hcur_raw]; split <;> omega
    generalize hu1_eq : BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)) = u1
    generalize huCur_eq : BitVec.ofNat 16 (Pure.sizeClassUnits cur) = uCur
    have hu1_tn : u1.toNat = Pure.sizeClassUnits (base + 1) := by
      have := Pure.sizeClassUnits_le (show base + 1 < 48 by omega)
      rw [← hu1_eq]; simp [Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits (base + 1) < 65536)]
    have huCur_tn : uCur.toNat = Pure.sizeClassUnits cur := by
      have := Pure.sizeClassUnits_le hcur_lt48
      rw [← huCur_eq]; simp [Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits cur < 65536)]
    have hsc_eq : Pure.sizeToClass preq = if uCur.toNat < q + 1 then cur + 1 else cur := by
      rw [hpSc_eq]; unfold Pure.sizeToClassFromQ; simp only [show ¬(q ≤ 9) by omega, ↓reduceIte]
      rw [hidx_eq, hbDeb_eq, hk_eq, hbase_eq, hcur_raw, huCur_tn]
    have hdeb_id : debruijn32_4681Atom.id = debruijn32_4681AtomId := rfl
    have hmsc_id : malloc_size_classesAtom.id = malloc_size_classesAtomId := rfl
    have hro0 : ctx ⊢ ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb := by
      rw [← hdeb_id, ← hbDeb_eq]; exact Entails.trans hdeb (roData_debruijn4681_u8 hidx_lt)
    have hro1 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 := by
      rw [← hmsc_id, ← hu1_eq]; exact Entails.trans hsctab (roData_sizeClass_u16 (by omega))
    have hro2 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded uCur := by
      rw [← hmsc_id, ← huCur_eq]; exact Entails.trans hsctab (roData_sizeClass_u16 hcur_lt48)
    have hsymSc : envCtx.symAddr 11 = pl.atomAddr malloc_size_classesAtomId := hSym.symSc
    have hsymDeb : envCtx.symAddr 12 = pl.atomAddr debruijn32_4681AtomId := hSym.symDeb
    have hq1_eq : BitVec.ofNat 64 q + 1#64 = BitVec.ofNat 64 (q + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
    -- `blk 90`: De Bruijn table lookup + 2-step binary search in `malloc_size_classes`
    obtain ⟨hk_base, hk_b1, hk_b2⟩ := blk90_k_offsets hk_eq hk_lo hk_hi
    rw [hbase_eq] at hk_base hk_b1 hk_b2
    have hcmp1_iff := blk90_cmp1_iff hq_hi u1
    have hcur_bv :
        (if decide (u1.toNat < q + 1) = true then BitVec.ofNat 32 (base + 2) else BitVec.ofNat 32 base) =
        BitVec.ofNat 32 cur := by
      rw [← hcur_raw, ← hu1_tn]
      by_cases hc : u1.toNat < q + 1 <;> simp [hc]
    have hcmp2_iff := blk90_cmp2_iff hq_hi uCur
    have hpSc_bv :
        BitVec.zeroExtend 64
          (if decide (¬ uCur.toNat < q + 1) = true then BitVec.ofNat 32 cur else BitVec.ofNat 32 cur + 1#32) =
        BitVec.ofNat 64 (Pure.sizeToClass preq) := by
      rw [blk90_psc_bv hcur_lt48, hsc_eq]
      by_cases hc : uCur.toNat < q + 1 <;> simp [hc]
    wp_erased_enter with blk90_find_eq
    rw [blk90_ops_decomp, blk90_term_eq]
    let e0 : List Val :=
      [Val.int W.w64 (BitVec.ofNat 64 preq), Val.int W.w64 x19, Val.int W.w64 x20,
        Val.int W.w64 x21, Val.int W.w64 x22, Val.int W.w64 x23, Val.int W.w64 x24,
        Val.int W.w64 (BitVec.ofNat 64 q),
        Val.int W.w64 (Obj.pageOf (pl.atomAddr malloc_size_classesAtomId)), Val.int W.w64 x28].reverse
    obtain ⟨env18, h18, h18_0, h18_3, h18_7, h18_k, h18_q1, h18_sh⟩ :=
      blk90_seg0_17 envCtx.symAddr ab cfg.tlsBase hsymDeb e0 _ rfl
    refine wpOps_evalN_step h18 ?_
    have h18_19 : envGet env18 19 = .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId)) := by
      rw [show (19 : Nat) = 1 + 18 from rfl, h18_sh]; rfl
    obtain ⟨tail35, h35, h35_sc, h35_deb, h35_18⟩ :=
      blk90_seg18_34 envCtx.symAddr ab cfg.tlsBase hsymSc env18 _ h18_0 h18_3 h18_7 h18_q1 h18_19
    refine wpOps_evalN_step h35 ?_
    have h35_k : envGet tail35 26 = .int .w64 (BitVec.zeroExtend 64 0x076be629#32) := by
      rw [show (26 : Nat) = 10 + 16 from rfl, h35_18]; exact h18_k
    have h35_q1 : envGet tail35 32 = .int .w64 (BitVec.ofNat 64 q + 1#64) := by
      rw [show (32 : Nat) = 16 + 16 from rfl, h35_18]; exact h18_q1
    have h35_sh : ∀ i, envGet tail35 (i + 34) = envGet e0 i := fun i => by
      rw [show (34 : Nat) = 18 + 16 from rfl, ← Nat.add_assoc, h35_18, h18_sh]
    let w1 := BitVec.truncate 32 (BitVec.ofNat 64 q + 1#64)
    let s0 := (w1 >>> ((2#32 : BitVec 32).toNat % 32)) ||| (w1 >>> ((1#32 : BitVec 32).toNat % 32))
    let s2 := s0 ||| (s0 >>> ((2#32 : BitVec 32).toNat % 32))
    let s4 := s2 ||| (s2 >>> ((4#32 : BitVec 32).toNat % 32))
    let s8 := s4 ||| (s4 >>> ((8#32 : BitVec 32).toNat % 32))
    let s16 := s8 ||| (s8 >>> ((16#32 : BitVec 32).toNat % 32))
    obtain ⟨tail41, h41, h41_sh⟩ := blk90_seg_or_lshr envCtx.symAddr ab cfg.tlsBase 4#32 s2 tail35 _
    refine wpOps_evalN_step h41 ?_
    obtain ⟨tail47, h47, h47_sh⟩ := blk90_seg_or_lshr envCtx.symAddr ab cfg.tlsBase 8#32 s4 tail41 _
    refine wpOps_evalN_step h47 ?_
    obtain ⟨tail53, h53, h53_sh⟩ := blk90_seg_or_lshr envCtx.symAddr ab cfg.tlsBase 16#32 s8 tail47 _
    refine wpOps_evalN_step h53 ?_
    have h53_deb : envGet tail53 33 = .int .w64 (pl.atomAddr debruijn32_4681AtomId) := by
      rw [show (33 : Nat) = 28 + 5 from rfl, h53_sh, envGet_cons_succ,
        show (27 : Nat) = 22 + 5 from rfl, h47_sh, envGet_cons_succ,
        show (21 : Nat) = 16 + 5 from rfl, h41_sh, envGet_cons_succ]; exact h35_deb
    have h53_k : envGet tail53 44 = .int .w64 (BitVec.zeroExtend 64 0x076be629#32) := by
      rw [show (44 : Nat) = 39 + 5 from rfl, h53_sh, envGet_cons_succ,
        show (38 : Nat) = 33 + 5 from rfl, h47_sh, envGet_cons_succ,
        show (32 : Nat) = 27 + 5 from rfl, h41_sh, envGet_cons_succ]; exact h35_k
    obtain ⟨env75, h75, h75_a0, h75_sh⟩ :=
      blk90_seg53_74 (s16 := s16) envCtx.symAddr ab cfg.tlsBase tail53 _ h53_deb h53_k
    refine wpOps_evalN_step h75 ?_
    refine ShallowHelpers.wpOps_load_u8_ro_erased hro0 (by rw [h75_a0, blk90_debruijn_idx_bv hq_hi, hidx_eq]) ?_
    have h75_sc : envGet env75 46 = .int .w64 (pl.atomAddr malloc_size_classesAtomId) := by
      rw [show (46 : Nat) = 24 + 22 from rfl, h75_sh, envGet_cons_succ,
        show (23 : Nat) = 18 + 5 from rfl, h53_sh, envGet_cons_succ,
        show (17 : Nat) = 12 + 5 from rfl, h47_sh, envGet_cons_succ,
        show (11 : Nat) = 6 + 5 from rfl, h41_sh, envGet_cons_succ]; exact h35_sc
    have h75_q1 : envGet env75 73 = .int .w64 (BitVec.ofNat 64 (q + 1)) := by
      rw [show (73 : Nat) = 51 + 22 from rfl, h75_sh, envGet_cons_succ,
        show (50 : Nat) = 45 + 5 from rfl, h53_sh, envGet_cons_succ,
        show (44 : Nat) = 39 + 5 from rfl, h47_sh, envGet_cons_succ,
        show (38 : Nat) = 33 + 5 from rfl, h41_sh, envGet_cons_succ, h35_q1, hq1_eq]
    obtain ⟨env100, h100, h100_a1, h100_b2, h100_b0, h100_sc, h100_sh⟩ :=
      blk90_seg76_99 envCtx.symAddr ab cfg.tlsBase env75 _ h75_sc hk_base hk_b1 hk_b2
    refine wpOps_evalN_step h100 ?_
    refine ShallowHelpers.wpOps_load_u16_ro_erased hro1 (by rw [h100_a1, sxtw32_lsl1_ofNat32_nb (by omega : base + 1 < 48)]) ?_
    have h100_q1 : envGet env100 98 = .int .w64 (BitVec.ofNat 64 (q + 1)) := by
      rw [show (98 : Nat) = 73 + 25 from rfl, h100_sh]; exact h75_q1
    obtain ⟨env119, h119, h119_a2, h119_cur, h119_sh⟩ :=
      blk90_seg101_118 envCtx.symAddr ab cfg.tlsBase env100 _ h100_q1 h100_b2 h100_b0 h100_sc hcmp1_iff hcur_bv
    refine wpOps_evalN_step h119 ?_
    refine ShallowHelpers.wpOps_load_u16_ro_erased hro2 (by rw [h119_a2, sxtw32_lsl1_ofNat32_nb hcur_lt48]) ?_
    have h119_q1 : envGet env119 117 = .int .w64 (BitVec.ofNat 64 (q + 1)) := by
      rw [show (117 : Nat) = 98 + 19 from rfl, h119_sh]; exact h100_q1
    obtain ⟨env136, h136, h136_psc, h136_sh⟩ :=
      blk90_seg120_135 envCtx.symAddr ab cfg.tlsBase env119 h119_q1 h119_cur hcmp2_iff hpSc_bv
    refine wpOps_evalN_step h136 ?_
    simp only [wpOps, wpTerm]
    have h136_e0 : ∀ i, envGet env136 (i + 136) = envGet e0 i := fun i => by
      rw [show (136 : Nat) = 119 + 17 from rfl, ← Nat.add_assoc, h136_sh,
        show (119 : Nat) = 100 + 19 from rfl, ← Nat.add_assoc, h119_sh,
        show (100 : Nat) = 75 + 25 from rfl, ← Nat.add_assoc, h100_sh,
        show (75 : Nat) = 53 + 22 from rfl, ← Nat.add_assoc, h75_sh,
        show (53 : Nat) = 52 + 1 from rfl, ← Nat.add_assoc, envGet_cons_succ,
        show (52 : Nat) = 47 + 5 from rfl, ← Nat.add_assoc, h53_sh,
        show (47 : Nat) = 46 + 1 from rfl, ← Nat.add_assoc, envGet_cons_succ,
        show (46 : Nat) = 41 + 5 from rfl, ← Nat.add_assoc, h47_sh,
        show (41 : Nat) = 40 + 1 from rfl, ← Nat.add_assoc, envGet_cons_succ,
        show (40 : Nat) = 35 + 5 from rfl, ← Nat.add_assoc, h41_sh,
        show (35 : Nat) = 34 + 1 from rfl, ← Nat.add_assoc, envGet_cons_succ]
      exact h35_sh i
    have hargs : envGetList env136 [145, 144, 143, 142, 141, 140, 139, 0, 137, 136] =
        [.int .w64 (BitVec.ofNat 64 preq), .int .w64 x19, .int .w64 x20, .int .w64 x21,
          .int .w64 x22, .int .w64 x23, .int .w64 x24, .int .w64 (BitVec.ofNat 64 (Pure.sizeToClass preq)),
          .int .w64 (Obj.pageOf (pl.atomAddr malloc_size_classesAtomId)), .int .w64 x28] := by
      simp only [envGetList, List.map_cons, List.map_nil]
      have g9 : envGet env136 145 = envGet e0 9 := h136_e0 9
      have g8 : envGet env136 144 = envGet e0 8 := h136_e0 8
      have g7 : envGet env136 143 = envGet e0 7 := h136_e0 7
      have g6 : envGet env136 142 = envGet e0 6 := h136_e0 6
      have g5 : envGet env136 141 = envGet e0 5 := h136_e0 5
      have g4 : envGet env136 140 = envGet e0 4 := h136_e0 4
      have g3 : envGet env136 139 = envGet e0 3 := h136_e0 3
      have g1 : envGet env136 137 = envGet e0 1 := h136_e0 1
      have g0 : envGet env136 136 = envGet e0 0 := h136_e0 0
      rw [g9, g8, g7, g6, g5, g4, g3, h136_psc, g1, g0]
      rfl
    rw [hargs]
    exact hcont

theorem bv64_add_ofNat_nb (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem freeNone_slotSep_eq (g : Pure.GroupDesc) (i : Nat) :
    let cur := g.groupAddr + BitVec.ofNat 64 (12 + i * g.stride)
    (ptsTo cur .full [0#8] ∗ ptsToUninit (cur + 1#64) 3 ∗
      ptsToUninit (cur + 4#64) (g.stride - 4)) = slotSep g (.free none, i) := by
  dsimp only [slotSep, Pure.GroupDesc.slotAddr]
  have h1 : (g.groupAddr + BitVec.ofNat 64 (16 + i * g.stride)) - 4#64 =
      g.groupAddr + BitVec.ofNat 64 (12 + i * g.stride) := by
    rw [show 16 + i * g.stride = (12 + i * g.stride) + 4 by omega, ← bv64_add_ofNat_nb]
    change (g.groupAddr + BitVec.ofNat 64 (12 + i * g.stride) + 4#64) - 4#64 = _; rw [BitVec.add_sub_cancel]
  have h2 : (g.groupAddr + BitVec.ofNat 64 (16 + i * g.stride)) - 3#64 =
      (g.groupAddr + BitVec.ofNat 64 (12 + i * g.stride)) + 1#64 := by
    rw [← h1]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have h3 : g.groupAddr + BitVec.ofNat 64 (12 + i * g.stride) + 4#64 =
      g.groupAddr + BitVec.ofNat 64 (16 + i * g.stride) := by
    change g.groupAddr + BitVec.ofNat 64 (12 + i * g.stride) + BitVec.ofNat 64 4 = _
    rw [bv64_add_ofNat_nb]; congr 2; omega
  rw [h1, h2, h3]

/-! ## 4. Empty-Ring Entry Relation & `fastSmall` Parent Precondition -/

/-- State relation between `alloc_slot` entry `st0` and empty-ring cut-point `st1` (`0x280`). -/
@[expose] def AllocSlotEmptyRingRel (st0 st1 : Pure.MallocngState) : Prop :=
  AllocSlotPreActRel st0 st1 ∧
  st1.usageByClass = st0.usageByClass ∧
  ∀ (i : Nat) (h1 : i < st1.groups.length) (h0 : i < st0.groups.length),
    (st1.groups[i]'h1).availMask = (st0.groups[i]'h0).availMask ∧
    (st1.groups[i]'h1).freedMask = (st0.groups[i]'h0).freedMask

theorem AllocSlotEmptyRingRel_refl (st : Pure.MallocngState) :
    AllocSlotEmptyRingRel st st :=
  ⟨AllocSlotPreActRel_refl st, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩

private theorem dequeueGroupMap_same_core (gid0 : Nat) (restAddrs : List (BitVec 64))
    (rest : List Nat) (g : Pure.GroupDesc) :
    let g' := Pure.dequeueGroupMap gid0 restAddrs rest g
    g'.groupId = g.groupId ∧ g'.sc = g.sc ∧ g'.lastIdx = g.lastIdx ∧
    g'.mapPages = g.mapPages ∧ g'.stride = g.stride ∧ g'.slots = g.slots ∧
    g'.availMask = g.availMask ∧ g'.freedMask = g.freedMask := by
  unfold Pure.dequeueGroupMap
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases rest.idxOf? g.groupId <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem AllocSlotEmptyRingRel_dequeueEmptyHead {st0 : Pure.MallocngState}
    {sc g0Pos : Nat} {rest0 : List Nat}
    (hinv0 : Pure.MallocngStateInv st0) (hsc : sc < 48)
    (hg0Pos : g0Pos < st0.groups.length)
    (hring0 : st0.activeRings[sc]? = some ((st0.groups[g0Pos]'hg0Pos).groupId :: rest0))
    (hav0 : (st0.groups[g0Pos]'hg0Pos).availMask = 0#32)
    (hfm0 : (st0.groups[g0Pos]'hg0Pos).freedMask = 0#32) :
    AllocSlotEmptyRingRel st0
      (Pure.dequeueEmptyHeadState st0 sc (st0.groups[g0Pos]'hg0Pos).groupId rest0) := by
  have hg0_empty : ∀ g ∈ st0.groups,
      g.groupId = (st0.groups[g0Pos]'hg0Pos).groupId → g.availMask = 0#32 ∧ g.freedMask = 0#32 := by
    intro g hg hgid
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hj_eq : j = g0Pos :=
      Pure.nodup_map_getElem_eq (inv_groups_nodup hinv0).1 hj hg0Pos hgid
    subst hj_eq; exact ⟨hav0, hfm0⟩
  refine ⟨⟨fun k hp =>
      (Pure.PoolStructInvWithInFlight_dequeueEmptyHead hinv0 hp hsc hring0 hg0_empty).1,
      by simp [Pure.dequeueEmptyHeadState], ?_, rfl, rfl, rfl⟩, rfl, ?_⟩
  · intro i h1 h0
    simp only [Pure.dequeueEmptyHeadState, List.getElem_map]
    obtain ⟨e1, e2, e3, e4, e5, e6, _, _⟩ := dequeueGroupMap_same_core _ _ _ (st0.groups[i]'h0)
    exact ⟨e1, e2, e3, e4, e5, e6⟩
  · intro i h1 h0
    simp only [Pure.dequeueEmptyHeadState, List.getElem_map]
    obtain ⟨_, _, _, _, _, _, e7, e8⟩ := dequeueGroupMap_same_core _ _ _ (st0.groups[i]'h0)
    exact ⟨e7, e8⟩

theorem allocSlot_nested_parent_mode_pre {fastSmall : Bool}
    {sc req cnt physBudget slotsBudget physBudget2 slotsBudget2 : Nat}
    {st0 st1 st2 : Pure.MallocngState} {m : BitVec 64}
    (hsc : sc < 48) (hcnt2 : 2 ≤ cnt) (_hcnt31 : cnt ≤ 31)
    (hfit2048 : cnt * Pure.sizeClassStride sc + 16 ≤ 2048)
    (hrcnt : ReachableSlotCnt sc (st2.usageByClass.getD sc 0#64).toNat cnt)
    (hinv0 : Pure.MallocngStateInv st0) (hinv2 : Pure.MallocngStateInv st2)
    (hrel1 : AllocSlotEmptyRingRel st0 st1)
    (ham2 : Pure.AllocMetaPostPure st1 st2 m)
    (hstep2 : AllocMetaCallStep fastSmall st1 st2 physBudget slotsBudget physBudget2 slotsBudget2)
    (hring2 : st2.activeRings[sc]? = some [])
    (hphys_lo2 : physBudget - 4096 ≤ physBudget2)
    (hslots_lo2 : slotsBudget - 2 ≤ slotsBudget2)
    (hmode_pre : if fastSmall then AllocSlotFastSmallPre sc req st0 physBudget slotsBudget
      else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget) :
    let preq := cnt * Pure.sizeClassStride sc + 12
    let pSc := Pure.sizeToClass preq
    (sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18 ∧ sc < pSc ∧ pSc ≤ 23) ∧
    (fastSmall = true →
      Pure.isSwissSmallChainSc sc = true ∧
      Pure.isSwissSmallChainSc pSc = true ∧
      Pure.sizeClassStride pSc + 16 ≤ Arm64.pageAlignUp (preq + 20)) ∧
    (if fastSmall then AllocSlotFastSmallPre pSc preq st2 physBudget2 slotsBudget2
      else Pure.allocSlotPhysNeed pSc preq ≤ physBudget2 ∧ Pure.allocSlotSlotsNeed pSc ≤ slotsBudget2) := by
  intro preq pSc
  obtain ⟨hsc19, hsc_ne16, hsc_ne18, _, _, hsc_lt_p, hpSc23, hsw_step⟩ :=
    nested_branch_sc_bounds hsc hrcnt hfit2048
  change sc < pSc at hsc_lt_p
  change pSc ≤ 23 at hpSc23
  change Pure.isSwissSmallChainSc sc = true → Pure.isSwissSmallChainSc pSc = true at hsw_step
  obtain ⟨_, _, hdepth_lt⟩ := Pure.allocSlotMaxDepth_rec hsc hcnt2 (by omega : cnt ≤ 32) hfit2048
  change Pure.allocSlotMaxDepth pSc < Pure.allocSlotMaxDepth sc at hdepth_lt
  have hpg_eq : Arm64.pageAlignUp (preq + 20) = 4096 := by
    unfold Arm64.pageAlignUp Arm64.PAGE_SIZE; dsimp only [preq]; omega
  have hp_str_le : Pure.sizeClassStride pSc + 16 ≤ 4096 :=
    (by decide : ∀ s : Fin 24, Pure.sizeClassStride s.val + 16 ≤ 4096) ⟨pSc, by omega⟩
  refine ⟨⟨hsc19, hsc_ne16, hsc_ne18, hsc_lt_p, hpSc23⟩, ?_⟩
  cases fastSmall
  · change Pure.allocSlotPhysNeed sc req ≤ physBudget ∧
      Pure.allocSlotSlotsNeed sc ≤ slotsBudget at hmode_pre
    obtain ⟨hphys_rec, hslots_rec⟩ :=
      Pure.allocSlotPhysNeed_rec (req := req) hsc hcnt2 (by omega : cnt ≤ 32) hfit2048
    change Pure.allocSlotPhysNeed pSc preq + 4096 ≤ Pure.allocSlotPhysNeed sc req at hphys_rec
    change Pure.allocSlotSlotsNeed pSc + 2 ≤ Pure.allocSlotSlotsNeed sc at hslots_rec
    refine ⟨Bool.noConfusion, ?_⟩
    change Pure.allocSlotPhysNeed pSc preq ≤ physBudget2 ∧ Pure.allocSlotSlotsNeed pSc ≤ slotsBudget2
    exact ⟨by omega, by omega⟩
  · simp only [↓reduceIte, AllocSlotFastSmallPre] at hmode_pre ⊢
    rcases hmode_pre with ⟨h0_usg, h0_meta, h39 | ⟨hsw_or_32, _, hsb2⟩ | ⟨gPos0, hg0, rest0, hring0_ne, hmask0_ne⟩⟩
    · omega
    · rcases hsw_or_32 with ⟨hsw_sc, hpb_imp⟩ | ⟨h32_36, _⟩
      · rcases hstep2 with ⟨_, hfm2_len, hpb2_eq, hsb2_eq⟩ | ⟨hf, _⟩
        · have hall0_sc : ∀ g0 ∈ st0.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32 := by
            intro g0 hg0 hg0_sc
            obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
            have hi1 : i < st1.groups.length := hrel1.1.2.1.symm ▸ hi0
            have hi2 : i < st2.groups.length := ham2.2.2.1.symm ▸ hi1
            have h21 : st2.groups[i]'hi2 = st1.groups[i]'hi1 := by simp [ham2.2.2.1]
            have hc2 : (st2.groups[i]'hi2).sc = sc := by rw [h21, (hrel1.1.2.2.1 i hi1 hi0).2.1, hg0_sc]
            obtain ⟨hav2, hfm2, _⟩ := Pure.empty_ring_group_all_nonFree hinv2 hsc hring2 (List.getElem_mem hi2) hc2
            rw [h21, (hrel1.2.2 i hi1 hi0).1] at hav2; rw [h21, (hrel1.2.2 i hi1 hi0).2] at hfm2
            exact ⟨hav2, hfm2⟩
          have hpb8k : 8192 ≤ physBudget := by
            have h := hpb_imp hall0_sc
            simp only [show sc ≤ 23 by omega, ↓reduceIte] at h
            exact h
          refine ⟨fun _ => ⟨hsw_sc, hsw_step hsw_sc, by omega⟩, ?_, ?_, ?_⟩
          · intro c hc hall2
            rw [ham2.2.2.2.2.1, hrel1.2.1]
            refine h0_usg c hc fun g0 hg0 hg0_c => ?_
            obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
            have hi1 : i < st1.groups.length := hrel1.1.2.1.symm ▸ hi0
            have hi2 : i < st2.groups.length := ham2.2.2.1.symm ▸ hi1
            have h21 : st2.groups[i]'hi2 = st1.groups[i]'hi1 := by simp [ham2.2.2.1]
            have hc2 : (st2.groups[i]'hi2).sc = c := by rw [h21, (hrel1.1.2.2.1 i hi1 hi0).2.1, hg0_c]
            obtain ⟨ha2, hf2⟩ := hall2 _ (List.getElem_mem hi2) hc2
            rw [h21, (hrel1.2.2 i hi1 hi0).1] at ha2; rw [h21, (hrel1.2.2 i hi1 hi0).2] at hf2
            exact ⟨ha2, hf2⟩
          · have h1_meta := hrel1.1.2.2.2.2.1; omega
          · exact Or.inr (Or.inl ⟨Or.inl ⟨hsw_step hsw_sc, fun _ => by simp only [hpSc23, ↓reduceIte]; omega⟩,
              by omega, by omega⟩)
        · nomatch hf
      · omega
    · have hg0_sc : (st0.groups[gPos0]'hg0).sc = sc :=
        group_sc_of_mem_activeRing hinv0 hg0 hring0_ne (List.Mem.head _)
      have hg1 : gPos0 < st1.groups.length := hrel1.1.2.1.symm ▸ hg0
      have hg2 : gPos0 < st2.groups.length := ham2.2.2.1.symm ▸ hg1
      have hg2_eq1 : st2.groups[gPos0]'hg2 = st1.groups[gPos0]'hg1 := by simp [ham2.2.2.1]
      have hg2_sc : (st2.groups[gPos0]'hg2).sc = sc := by
        rw [hg2_eq1, (hrel1.1.2.2.1 gPos0 hg1 hg0).2.1, hg0_sc]
      obtain ⟨hav2, hfm2, _⟩ := Pure.empty_ring_group_all_nonFree hinv2 hsc hring2 (List.getElem_mem hg2) hg2_sc
      rw [hg2_eq1, (hrel1.2.2 gPos0 hg1 hg0).1] at hav2
      rw [hg2_eq1, (hrel1.2.2 gPos0 hg1 hg0).2] at hfm2
      rw [hav2, hfm2] at hmask0_ne; simp at hmask0_ne

end VerifiedLibraries.Mallocng

end

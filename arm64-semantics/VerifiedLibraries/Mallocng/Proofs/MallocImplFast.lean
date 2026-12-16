/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotDequeue
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotRingBase
public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotNewPure
public import VerifiedLibraries.Mallocng.Generated.MallocImplDecomp
public import VerifiedLibraries.Mallocng.Generated.MallocDecomp
import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Pure.Align
import ProofLib.Sep.Tactics

/-!
# V4 Slotted Path Helpers, Prologue, `size_to_class`, & `get_stride` (`MallocImplFast`)

Consolidation invariants (`hsc0_act`, `hlast0_sc`, `hsc48_stride`), `packMetaFlags` bitfield
lemmas, `groupSep` enframe decomposition, shared V4 `wpBlockTerm` helpers (`MallocImplEnvOk`,
`miWp`, `sep_dup_pers_extract`, `abiCallOk_of_ctx_in_pre`), and V4 block steppers for
`__libc_malloc_impl`:
- `step_prologue_blk0`: entry blocks `0 -> 1` (`0x00 .. 0x38`) dispatching to block `24` (`mmap`)
  or block `2` (`size_to_class`).
- `step_sizeToClass_blk2`: blocks `2 -> 3/4/5 -> 6` (`0x3c .. 0xc4`).
- `step_stride_blk40`: block `40 -> 41` (`0x32c .. 0x344`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.ErasedSteps
open VerifiedLibraries.Mallocng.Generated.MallocImplDecomp
open VerifiedLibraries.Mallocng.Generated.MallocDecomp

/-! ## 1. Consolidation Invariants (`hsc0_act`, `hlast0_sc`), `packMetaFlags`, & `groupSep` Helpers -/

theorem commitUserAllocState_sc0_act {st : Pure.MallocngState} {gPos : Nat} {g' : Pure.GroupDesc}
    (hgPos : gPos < st.groups.length) (hsc_eq : g'.sc = (st.groups[gPos]'hgPos).sc)
    (hact_eq : g'.activeIdx = (st.groups[gPos]'hgPos).activeIdx)
    (hlast_eq : g'.lastIdx = (st.groups[gPos]'hgPos).lastIdx)
    (hsc0 : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.commitUserAllocState st gPos g').groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  intro grp hmem h0; rcases List.mem_or_eq_of_mem_set hmem with hin | rfl
  · exact hsc0 grp hin h0
  · rw [hact_eq, hlast_eq]; exact hsc0 _ (List.getElem_mem hgPos) (hsc_eq ▸ h0)

theorem commitUserAllocState_last0_sc {st : Pure.MallocngState} {gPos : Nat} {g' : Pure.GroupDesc}
    (hgPos : gPos < st.groups.length) (hsc_eq : g'.sc = (st.groups[gPos]'hgPos).sc)
    (hlast_eq : g'.lastIdx = (st.groups[gPos]'hgPos).lastIdx)
    (hmp_eq : g'.mapPages = (st.groups[gPos]'hgPos).mapPages)
    (hlast0 : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc) :
    ∀ g ∈ (Pure.commitUserAllocState st gPos g').groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc := by
  intro grp hmem h48 hl0 hmp; rcases List.mem_or_eq_of_mem_set hmem with hin | rfl
  · exact hlast0 grp hin h48 hl0 hmp
  · rw [hsc_eq] at h48 ⊢; exact hlast0 _ (List.getElem_mem hgPos) h48 (hlast_eq ▸ hl0) (hmp_eq ▸ hmp)

theorem commitTrimmedRootUserAlloc_sc0_act {st₁ : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc mapPages req off : Nat} {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hsc0 : ∀ g ∈ st₁.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    let newG := Pure.mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3
    let st' := Pure.insertRootMmapGroupState st₁ sc newG
    let sls' := newG.slots.set (Pure.ctz32Pure newG.availMask) (.userAlloc st'.nextAllocId req off)
    let g' := { newG with availMask := Pure.popLowestBit32 newG.availMask, slots := sls' }
    ∀ g ∈ (Pure.commitUserAllocState st' st₁.groups.length g').groups,
      g.sc = 0 → g.activeIdx = g.lastIdx := by
  dsimp only; intro grp hmem h0; rcases List.mem_or_eq_of_mem_set hmem with hin | rfl
  · rw [Pure.insertRootMmapGroupState] at hin; rcases List.mem_append.mp hin with hin1 | hnew
    · exact hsc0 grp hin1 h0
    · simp only [List.mem_singleton] at hnew; subst hnew; rfl
  · rfl

theorem commitTrimmedRootUserAlloc_last0_sc {st₁ : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc mapPages req off : Nat} {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hsc28 : 28 ≤ sc)
    (hlast0 : ∀ g ∈ st₁.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc) :
    let newG := Pure.mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3
    let st' := Pure.insertRootMmapGroupState st₁ sc newG
    let sls' := newG.slots.set (Pure.ctz32Pure newG.availMask) (.userAlloc st'.nextAllocId req off)
    let g' := { newG with availMask := Pure.popLowestBit32 newG.availMask, slots := sls' }
    ∀ g ∈ (Pure.commitUserAllocState st' st₁.groups.length g').groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc := by
  dsimp only; intro grp hmem h48 hl0 hmp; rcases List.mem_or_eq_of_mem_set hmem with hin | rfl
  · rw [Pure.insertRootMmapGroupState] at hin; rcases List.mem_append.mp hin with hin1 | hnew
    · exact hlast0 grp hin1 h48 hl0 hmp
    · simp only [List.mem_singleton] at hnew; subst hnew; exact hsc28
  · exact hsc28

theorem commitUserAllocState_sc48_stride {st : Pure.MallocngState} {gPos : Nat} {g' : Pure.GroupDesc}
    (hgPos : gPos < st.groups.length) (hsc_eq : g'.sc = (st.groups[gPos]'hgPos).sc)
    (hstr_eq : g'.stride = (st.groups[gPos]'hgPos).stride)
    (hstr : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.commitUserAllocState st gPos g').groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  intro grp hmem h48; rcases List.mem_or_eq_of_mem_set hmem with hin | rfl
  · exact hstr grp hin h48
  · rw [hstr_eq]; exact hstr _ (List.getElem_mem hgPos) (hsc_eq ▸ h48)

theorem commitTrimmedRootUserAlloc_sc48_stride {st₁ : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc mapPages req off : Nat} {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hmp_lt : mapPages * 4096 < 2 ^ 31)
    (hstr : ∀ g ∈ st₁.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    let newG := Pure.mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3
    let st' := Pure.insertRootMmapGroupState st₁ sc newG
    let sls' := newG.slots.set (Pure.ctz32Pure newG.availMask) (.userAlloc st'.nextAllocId req off)
    let g' := { newG with availMask := Pure.popLowestBit32 newG.availMask, slots := sls' }
    ∀ g ∈ (Pure.commitUserAllocState st' st₁.groups.length g').groups,
      g.sc < 48 → g.stride < 2 ^ 31 := by
  dsimp only; intro grp hmem h48
  have hnew_str : (Pure.groupStride sc 0 mapPages) < 2 ^ 31 := by
    unfold Pure.groupStride; split
    · split
      · omega
      · rename_i hlt48 _; have := (Pure.sizeClassStride_bounds hlt48).2; omega
    · omega
  rcases List.mem_or_eq_of_mem_set hmem with hin | rfl
  · rw [Pure.insertRootMmapGroupState] at hin; rcases List.mem_append.mp hin with hin1 | hnew
    · exact hstr grp hin1 h48
    · simp only [List.mem_singleton] at hnew; subst hnew; exact hnew_str
  · exact hnew_str

theorem mi_ptsToU64_eq_u8_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU8 addr dq (v.extractLsb' 0 8) ∗ ptsTo (addr + 1#64) dq ((leBytes64 v).drop 1)) := by
  have heq : leBytes64 v = [v.extractLsb' 0 8] ++ (leBytes64 v).drop 1 := rfl
  have happ := ptsTo_append (addr := addr) (dq := dq)
    (bs1 := [v.extractLsb' 0 8]) (bs2 := (leBytes64 v).drop 1) (by simp)
  dsimp only [ptsToU64, ptsToU8]; rw [heq, happ]; rfl

theorem mi_ptsToU64_eq_u16_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU16 addr dq (v.extractLsb' 0 16) ∗ ptsTo (addr + 2#64) dq ((leBytes64 v).drop 2)) := by
  have hb0 : (v.extractLsb' 0 16).extractLsb' 0 8 = v.extractLsb' 0 8 := by ext i hi; simp
  have hb1 : (v.extractLsb' 0 16).extractLsb' 8 8 = v.extractLsb' 8 8 := by ext i hi; simp
  have heq : leBytes64 v = leBytes16 (v.extractLsb' 0 16) ++ (leBytes64 v).drop 2 := by
    dsimp only [leBytes64, leBytes16, List.drop]; rw [hb0, hb1]; rfl
  have happ := ptsTo_append (addr := addr) (dq := dq)
    (bs1 := leBytes16 (v.extractLsb' 0 16)) (bs2 := (leBytes64 v).drop 2) (by simp [leBytes16])
  dsimp only [ptsToU64, ptsToU16]; rw [heq, happ]; rfl

private theorem pow2_mono (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem getLsbD_ofNat_false_of_lt {w x i : Nat} (hx : x < 2 ^ i) :
    (BitVec.ofNat w x).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_lt_two_pow hx]
  · simp [hi]

theorem mi_packMetaFlags_lo8_and1f {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hlast : lastIdx < 32) :
    (BitVec.zeroExtend 64
      ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 8)) &&& 0x1f#64 =
      BitVec.ofNat 64 lastIdx := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hlast]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi5 : i < 5
  · have hi8 : i < 8 := by omega
    have h31 : (0x1f#64 : BitVec 64).getLsbD i = true := by revert hi5; decide +revert
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable <;> (revert hi5; decide +revert)
    simp only [hi8, hi, h31, hfr, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      show i < 6 by omega, show i < 12 by omega, decide_true, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.and_true, Bool.or_false]
  · have h31 : (0x1f#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5) (pow2_mono 5 i (by omega)))
    have hli : (BitVec.ofNat 64 lastIdx).getLsbD i = false :=
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (show lastIdx < 2 ^ 5 by omega) (pow2_mono 5 i (by omega)))
    simp only [h31, hli, Bool.and_false]

theorem packMetaFlags_and_hi52 {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hmp : mapPages < 2 ^ 52) :
    (Pure.packMetaFlags lastIdx freeable sc mapPages) &&& 0xfffffffffffff000#64 =
      BitVec.ofNat 64 (mapPages * 4096) := by
  have hsh : (BitVec.ofNat 64 mapPages <<< 12) = BitVec.ofNat 64 (mapPages * 4096) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : mapPages < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : mapPages * 4096 < 2 ^ 64)]; omega
  rw [← hsh]; unfold Pure.packMetaFlags; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hi12 : i < 12
  · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert hi12; decide +revert
    simp only [hmask, hi12, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
  · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by revert hi12 hi; decide +revert
    have hli : (BitVec.ofNat 64 (lastIdx % 32)).getLsbD i = false :=
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono 5 i (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 12) (pow2_mono 12 i (by omega)))
    have hsc6 : (BitVec.ofNat 64 (sc % 64)).getLsbD (i - 6) = false :=
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (show sc % 64 < 2 ^ 6 by omega) (pow2_mono 6 (i - 6) (by omega)))
    simp only [hmask, hi12, hli, hfr, hsc6, show ¬(i < 6) by omega, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_true, Bool.false_or]

theorem mi_packMetaFlags_lo16_ubfx6 {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hsc : sc < 64) :
    ((BitVec.zeroExtend 64
      ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 16)) >>> 6) &&& 0x3f#64 =
      BitVec.ofNat 64 sc := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hsc]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi6 : i < 6
  · have h63 : (0x3f#64 : BitVec 64).getLsbD i = true := by revert hi6; decide +revert
    have hli : (BitVec.ofNat 64 (lastIdx % 32)).getLsbD (6 + i) = false :=
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono 5 (6 + i) (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD (6 + i) = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (pow2_mono 6 (6 + i) (by omega)))
    simp only [show 6 + i < 64 by omega, show 6 + i < 16 by omega, h63, hli, hfr, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show ¬(6 + i < 6) by omega, show 6 + i < 12 by omega, show 6 + i - 6 = i by omega,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.false_or, Bool.or_false]
  · have h63 : (0x3f#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6) (pow2_mono 6 i (by omega)))
    have hsc_hi : (BitVec.ofNat 64 sc).getLsbD i = false :=
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (show sc < 2 ^ 6 by omega) (pow2_mono 6 i (by omega)))
    simp only [h63, hsc_hi, Bool.and_false]

private theorem zipIdx_set_aux {α : Type} (xs : List α) (i k : Nat) (hi : i < xs.length) (v : α) :
    (xs.set i v).zipIdx k = (xs.zipIdx k).set i (v, k + i) := by
  induction xs generalizing i k with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.set_cons_succ, List.zipIdx_cons, ih j (k + 1) (Nat.lt_of_succ_lt_succ hi)]
      rw [show k + 1 + j = k + (j + 1) by omega]

theorem slotSep_with_slots (g : Pure.GroupDesc) (s : List Pure.SlotStatus) :
    slotSep { g with slots := s } = slotSep g := by
  funext ⟨sl, _⟩; cases sl <;> rfl

@[expose] def groupSepEnframeRestAt (vg : VaGranularity) (g : Pure.GroupDesc) (idx : Nat) : SepProp :=
  let cnt := g.lastIdx + 1
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + cnt * g.stride)
  ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
  ptsToU64 g.groupAddr .full g.metaAddr ∗
  (∃ₛ activeByte : BitVec 8,
    ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
    ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
  ptsToUninit (g.groupAddr + 9#64) 3 ∗
  sepList (slotSep g) (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
  (if 0 < g.mapPages then
     ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (g.mapPages * 4096 - (13 + cnt * g.stride)) ∗
     anonRange g.groupAddr (g.mapPages * 4096) ∗ vmaTokenAt vg g.groupAddr (g.mapPages * 4096)
   else if 12 + cnt * g.stride < g.nestedBytes then
     ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (g.nestedBytes - (13 + cnt * g.stride))
   else emp)

theorem groupSepAt_eq_enframe (vg : VaGranularity) (g : Pure.GroupDesc) {idx : Nat}
    (hidx : idx < g.slots.length) :
    groupSepAt vg g =
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        slotSep g (g.slots[idx]'hidx, idx) ∗ groupSepEnframeRestAt vg g idx) := by
  have hzlen : idx < g.slots.zipIdx.length := by simp [hidx]
  have hget : g.slots.zipIdx[idx]'hzlen = (g.slots[idx]'hidx, idx) := by simp
  unfold groupSepAt groupSepEnframeRestAt; dsimp only
  rw [sepList_extract (slotSep g) g.slots.zipIdx idx hzlen, hget]; sep_perm

theorem groupSepAt_set_slot (vg : VaGranularity) (g : Pure.GroupDesc) {idx : Nat}
    (hidx : idx < g.slots.length) (sl' : Pure.SlotStatus) :
    (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      slotSep g (sl', idx) ∗ groupSepEnframeRestAt vg g idx) =
    groupSepAt vg { g with slots := g.slots.set idx sl' } := by
  have hzlen : idx < g.slots.zipIdx.length := by simp [hidx]
  have hzset : (g.slots.set idx sl').zipIdx = g.slots.zipIdx.set idx (sl', idx) := by
    simpa using zipIdx_set_aux g.slots idx 0 hidx sl'
  have hss :
      sepList (slotSep { g with slots := g.slots.set idx sl' }) ((g.slots.set idx sl').zipIdx) =
        (slotSep g (sl', idx) ∗
          sepList (slotSep g) (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1))) := by
    rw [slotSep_with_slots, hzset, ← sepList_set (slotSep g) g.slots.zipIdx idx hzlen (sl', idx)]
  unfold groupSepAt groupSepEnframeRestAt; dsimp only [Pure.GroupDesc.stride] at hss ⊢; rw [hss]; sep_perm

@[expose] def groupSepEnframeRest (g : Pure.GroupDesc) (idx : Nat) : SepProp :=
  groupSepEnframeRestAt .gib64 g idx

@[simp] theorem groupSepEnframeRestAt_gib64 : groupSepEnframeRestAt .gib64 = groupSepEnframeRest := rfl

theorem groupSep_eq_enframe (g : Pure.GroupDesc) {idx : Nat} (hidx : idx < g.slots.length) :
    groupSep g =
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        slotSep g (g.slots[idx]'hidx, idx) ∗ groupSepEnframeRest g idx) := by
  simpa [groupSepAt_gib64, groupSepEnframeRestAt_gib64] using groupSepAt_eq_enframe .gib64 g hidx

theorem groupSep_set_slot (g : Pure.GroupDesc) {idx : Nat} (hidx : idx < g.slots.length)
    (sl' : Pure.SlotStatus) :
    (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      slotSep g (sl', idx) ∗ groupSepEnframeRest g idx) =
    groupSep { g with slots := g.slots.set idx sl' } := by
  simpa [groupSepAt_gib64, groupSepEnframeRestAt_gib64] using groupSepAt_set_slot .gib64 g hidx sl'

theorem slotSep_free_bupd_uninit (g : Pure.GroupDesc) (idx : Nat)
    (hdr3 : Option (BitVec 8 × BitVec 16)) :
    slotSep g (.free hdr3, idx) ⊢
      |==> (ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
            ptsToUninit (g.slotAddr idx - 3#64) 1 ∗
            ptsToUninit (g.slotAddr idx - 2#64) 2 ∗
            ptsToUninit (g.slotAddr idx) (g.stride - 4)) := by
  have hsub3 : (g.slotAddr idx - 4#64) + 1#64 = g.slotAddr idx - 3#64 := by bv_omega
  have hsub2 : (g.slotAddr idx - 3#64) + 1#64 = g.slotAddr idx - 2#64 := by bv_omega
  have hu3 : ptsToUninit (g.slotAddr idx - 3#64) 3 =
      (ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ ptsToUninit (g.slotAddr idx - 2#64) 2) := by
    rw [ptsToUninit_add (by decide : 1 + 2 ≤ 2 ^ 64)]
    change (ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ ptsToUninit ((g.slotAddr idx - 3#64) + 1#64) 2) = _
    rw [hsub2]
  cases hdr3 with
  | none => unfold slotSep; dsimp only; rw [hu3, sepConj_assoc]; exact bupd_intro _
  | some p =>
    rcases p with ⟨b3, off16⟩; unfold slotSep; dsimp only
    have happ := ptsTo_append (addr := g.slotAddr idx - 4#64) (dq := .full)
      (bs1 := [0#8]) (bs2 := [b3] ++ leBytes16 off16) (by simp [leBytes16])
    change (ptsTo (g.slotAddr idx - 4#64) .full ([0#8] ++ ([b3] ++ leBytes16 off16)) ∗
      ptsToUninit (g.slotAddr idx) (g.stride - 4)) ⊢ _
    rw [happ, sepConj_assoc]
    change (ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
      ptsTo ((g.slotAddr idx - 4#64) + 1#64) .full ([b3] ++ leBytes16 off16) ∗
      ptsToUninit (g.slotAddr idx) (g.stride - 4)) ⊢ _
    rw [hsub3]
    have hbu : ptsTo (g.slotAddr idx - 3#64) .full ([b3] ++ leBytes16 off16) ⊢
        |==> ptsToUninit (g.slotAddr idx - 3#64) 3 := by
      have hl : ([b3] ++ leBytes16 off16).length = 3 := by simp [leBytes16]
      rw [← hl]; exact ptsTo_uninit_of_full _ _
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hbu) (bupd_frame_r _ _))) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_); rw [hu3]; sep_perm

/-! ## 2. Shared V4 Infrastructure for `mallocImpl_l2` (`MallocImplDecomp`) -/

abbrev miSymDebruijn4681 : SymId := 0
abbrev miSymSizeClasses : SymId := 1
abbrev miSymLibc : SymId := 2
abbrev miSymMallocLock : SymId := 3
abbrev miSymMallocContext : SymId := 4
abbrev miSymUnlock : SymId := 5
abbrev miSymErrnoLoc : SymId := 6
abbrev miSymMmap : SymId := 7
abbrev miSymAllocMeta : SymId := 8
abbrev miSymLock : SymId := 9
abbrev miSymMunmap : SymId := 10
abbrev miSymAllocSlot : SymId := 11

abbrev miCcUnlock : CallConvId := 1
abbrev miCcErrnoLoc : CallConvId := 2
abbrev miCcMmap : CallConvId := 3
abbrev miCcAllocMeta : CallConvId := 2
abbrev miCcLock : CallConvId := 1
abbrev miCcMunmap : CallConvId := 4
abbrev miCcAllocSlot : CallConvId := 4

abbrev mwSymLibcMallocImpl : SymId := 0
abbrev mwCcLibcMallocImpl : CallConvId := 1

abbrev mallocImplV4L2 : V4Fn := mallocImpl_l2
abbrev mallocImplV4Chunks : List FrameChunk := mallocImpl_hints.chunks
abbrev mallocImplV4Callees : List Arm64AtomCalleeDesc := mallocImpl_hints.callees
abbrev mallocWrapV4L2 : V4Fn := malloc_l2

private theorem mallocImplV4_call_reloc_offs :
    ∀ r ∈ mallocng_malloc_libc_malloc_implAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ ([0x1a0, 0x1c8, 0x1fc, 0x240, 0x290, 0x2c0, 0x2cc, 0x2ec, 0x2fc, 0x324] : List Nat) := by
  decide

private theorem mallocImplV4_veneers_loaded {pl : LinkPlacement} (hpl : MallocngPlacement pl) :
    emp ⊢ ABI.V2.AtomVeneersLoaded mallocng_malloc_libc_malloc_implAtom pl := by
  refine ABI.V2.atomVeneersLoaded_of_relocs ?_
  intro r hr hk
  have hoff := mallocImplV4_call_reloc_offs r hr hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact hpl.ven_mi_unlock1
  · exact hpl.ven_mi_errno
  · exact hpl.ven_mi_mmap
  · exact hpl.ven_mi_am
  · exact hpl.ven_mi_lock1
  · exact hpl.ven_mi_unlock2
  · exact hpl.ven_mi_munmap
  · exact hpl.ven_mi_lock2
  · exact hpl.ven_mi_as
  · exact hpl.ven_mi_unlock3

private theorem mallocWrap_reloc_offs_malloc :
    ∀ r ∈ mallocAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset = 0x0 := by
  decide

theorem mallocImplV4_lower_l2_noTpidr
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hpl : MallocngPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hLe : ∀ d ∈ mallocImplV4Callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      desc ∈ mallocImplV4Callees →
      mallocImpl_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ ABI.V2.FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSymDeb : envCtx.symAddr miSymDebruijn4681 = pl.atomAddr debruijn32_4681AtomId)
    (hSymSc : envCtx.symAddr miSymSizeClasses = pl.atomAddr malloc_size_classesAtomId)
    (hSymLibc : envCtx.symAddr miSymLibc = pl.symAddr "__libc")
    (hSymLock : envCtx.symAddr miSymMallocLock = pl.symAddr "__malloc_lock")
    (hSymCtx : envCtx.symAddr miSymMallocContext = pl.atomAddr malloc_contextAtomId) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
      ctx envCtx mallocImpl_cc (80 + maxCalleeStack) .sysv (FrameChunksAbLayout 80 mallocImplV4Chunks)
      mallocImplV4L2 := by
  have hVen : ctx ⊢ ABI.V2.AtomVeneersLoaded mallocng_malloc_libc_malloc_implAtom pl :=
    Entails.trans (affine_elim ctx) (mallocImplV4_veneers_loaded hpl)
  refine mallocImpl_lowerSoundWith onExit pl ctx envCtx maxCalleeStack calleeStack
    hCode hVen hLe hCalls ?_ ?_
  · intro desc hd
    simp only [mallocImpl_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSymSc]
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSymLibc]
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSymDeb]
  · intro desc hd
    simp only [mallocImpl_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSymDeb]
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSymLock]
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSymCtx]

theorem mallocImplV4_lower_l2
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat) (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hpl : MallocngPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hLe : ∀ d ∈ mallocImplV4Callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      desc ∈ mallocImplV4Callees →
      mallocImpl_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ ABI.V2.FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSymDeb : envCtx.symAddr miSymDebruijn4681 = pl.atomAddr debruijn32_4681AtomId)
    (hSymSc : envCtx.symAddr miSymSizeClasses = pl.atomAddr malloc_size_classesAtomId)
    (hSymLibc : envCtx.symAddr miSymLibc = pl.symAddr "__libc")
    (hSymLock : envCtx.symAddr miSymMallocLock = pl.symAddr "__malloc_lock")
    (hSymCtx : envCtx.symAddr miSymMallocContext = pl.atomAddr malloc_contextAtomId) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
      ctx envCtx mallocImpl_cc (80 + maxCalleeStack) .sysv (FrameChunksAbLayout 80 mallocImplV4Chunks)
      mallocImplV4L2 :=
  (mallocImplV4_lower_l2_noTpidr onExit pl ctx envCtx maxCalleeStack calleeStack
    hpl hCode hLe hCalls hSymDeb hSymSc hSymLibc hSymLock hSymCtx).to_tpidr

theorem malloc_lower_l2_noTpidr
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (calleeStackNeed : Nat)
    (hpl : MallocngPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocAtom pl)
    (hCallImpl : ∀ (spec : V4CallSpec SepProp),
      envCtx.calls mwSymLibcMallocImpl mwCcLibcMallocImpl spec →
      ctx ⊢ ABI.V2.FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
        (V4CallSpec.toCallSpec (ABI.V2.CallSig.c 1 1 calleeStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr mallocAtom.id)
      ctx envCtx malloc_cc calleeStackNeed .sysv (FrameChunksAbLayout 0 []) mallocWrapV4L2 := by
  have hVen : ctx ⊢ ABI.V2.AtomVeneersLoaded mallocAtom pl :=
    Entails.trans (affine_elim ctx) (ABI.V2.atomVeneersLoaded_of_relocs (fun r hr hk => by
      rw [mallocWrap_reloc_offs_malloc r hr hk]; exact hpl.ven_malloc))
  have hLower := malloc_lowerSoundWith onExit pl ctx envCtx calleeStackNeed (fun _ => calleeStackNeed)
    hCode hVen (fun _ _ => Nat.le_refl _) (by
      intro desc calleeCc sig spec hd hlu hsig hcall
      simp only [malloc_hints, List.mem_singleton] at hd
      subst hd
      have hcc : calleeCc = cc1_1 := Option.some.inj (hlu.symm.trans rfl)
      subst hcc
      have hsig_eq : sig = ABI.V2.CallSig.c 1 1 calleeStackNeed .sysv := Option.some.inj (hsig.symm.trans rfl)
      subst hsig_eq
      refine ⟨by simp [LinkPlacement.isUndefWeakTarget, hpl.ndef_libc_malloc_impl], ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCallImpl spec hcall)
  simpa only [show malloc_hints.frameSize = 0 from rfl, show malloc_hints.chunks = [] from rfl,
    Nat.zero_add] using hLower

theorem malloc_lower_l2
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (calleeStackNeed : Nat)
    (hpl : MallocngPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded mallocAtom pl)
    (hCallImpl : ∀ (spec : V4CallSpec SepProp),
      envCtx.calls mwSymLibcMallocImpl mwCcLibcMallocImpl spec →
      ctx ⊢ ABI.V2.FnSpecAt onExit (pl.symAddr "__libc_malloc_impl")
        (V4CallSpec.toCallSpec (ABI.V2.CallSig.c 1 1 calleeStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr mallocAtom.id)
      ctx envCtx malloc_cc calleeStackNeed .sysv (FrameChunksAbLayout 0 []) mallocWrapV4L2 :=
  (malloc_lower_l2_noTpidr onExit pl ctx envCtx calleeStackNeed hpl hCode hCallImpl).to_tpidr

/-- Symbol-address assumptions on `envCtx` matching `mallocImpl_hints`. -/
structure MallocImplEnvOk (pl : LinkPlacement) (envCtx : Arm64EnvCtx) : Prop where
  symDeb : envCtx.symAddr miSymDebruijn4681 = pl.atomAddr debruijn32_4681AtomId
  symSc : envCtx.symAddr miSymSizeClasses = pl.atomAddr malloc_size_classesAtomId
  symLibc : envCtx.symAddr miSymLibc = pl.symAddr "__libc"
  symLock : envCtx.symAddr miSymMallocLock = pl.symAddr "__malloc_lock"
  symCtx : envCtx.symAddr miSymMallocContext = pl.atomAddr malloc_contextAtomId

/-- Shorthand for `wpBlockTerm` over `mallocImplV4L2` in `.erased` mode. -/
abbrev miWp (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased envCtx cfg mallocImplV4L2 ab post tailPost onExit blkId args

/-- Duplicate persistent `ctx` and extract a persistent fact `A` into `ctx ∗ A ∗ P`. -/
theorem sep_dup_pers_extract {ctx A P Q : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hCont : (ctx ∗ A ∗ P) ⊢ Q) : (ctx ∗ P) ⊢ Q :=
  Entails.trans (show (ctx ∗ P) ⊢ (ctx ∗ ctx ∗ P) by sep_frame)
    (Entails.trans (sepConj_mono_right ctx (sepConj_mono_left P hA)) hCont)

/-- Lift an `AbiCallOk` whose precondition includes persistent `ctx` to one without `ctx` in `pre`. -/
theorem abiCallOk_of_ctx_in_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (h : AbiCallOk onExit entry ctx { spec with pre := fun rb => ctx ∗ spec.pre rb }) :
    AbiCallOk onExit entry ctx spec := by
  intro rb cap hsp hcap
  refine Reaches.dupl_pers (Reaches.mono_pre ?_ (h rb cap hsp hcap))
  dsimp only
  sep_frame

/-- `ADRP` page-aligned base plus `:lo12:` offset reconstructs the original 64-bit address. -/
theorem bv64_add_page_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a :=
  AtomSep.Pure.pageOf_add_lo12Of a

/-- Run a `|==>` ghost update right before a `.store` op that writes to initialized `ptsTo` bytes. -/
theorem wpOps_store_bupd_full {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {addr : BitVec 64} {oldBs : List (BitVec 8)}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hBupd : P ⊢ |==> (ptsTo addr .full oldBs ∗ R))
    (hCont : (ptsTo addr .full (Val.encodeLE w (envGet env valVar)) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  refine Entails.trans (Entails.of_eq (emp_sepConj P).symm) ?_
  refine wpOp_store_bupd_intro arm64V4Arch .erased envCtx cfg ab onExit w addrVar valVar env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) ?_
  rw [hAddr]
  refine Entails.trans hBupd (bupd_mono ?_)
  refine Entails.trans (sepConj_mono_left R (show ptsTo addr .full oldBs ⊢ wpWritable arm64V4Arch.logic addr w.bytes by
    unfold wpWritable
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ oldBs)
    exact pure_sepConj_intro_left hLen Entails.rfl)) ?_
  refine sepConj_mono_right _ (sepImp_intro ?_)
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont

/-- Run a `|==>` ghost update right before a `.store` op that writes to `ptsToUninit` bytes. -/
theorem wpOps_store_bupd_uninit {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {addr : BitVec 64}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hBupd : P ⊢ |==> (ptsToUninit addr w.bytes ∗ R))
    (hCont : (ptsTo addr .full (Val.encodeLE w (envGet env valVar)) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  refine wpOps_cons_store_bupd_erased envCtx cfg ab onExit w addrVar valVar rest env k P R addr
    hAddr hBupd ?_
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont

/-- Run a `|==>` ghost update right before a `.store .w8` op writing `newV` to `ptsToUninit addr 1`. -/
theorem wpOps_store_bupd_uninit_w8 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {addr : BitVec 64} {newV : BitVec 8}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w8 newV)
    (hBupd : P ⊢ |==> (ptsToUninit addr 1 ∗ R))
    (hCont : (ptsToU8 addr .full newV ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  refine wpOps_store_bupd_uninit (w := .w8) hAddr hBupd ?_
  rw [hVal]; exact hCont

/-- Run a `|==>` ghost update right before a `.store .w8` op writing `newV` to `ptsToU8 addr .full oldV`. -/
theorem wpOps_store_bupd_w8 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {addr : BitVec 64} {oldV newV : BitVec 8}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w8 newV)
    (hBupd : P ⊢ |==> (ptsToU8 addr .full oldV ∗ R))
    (hCont : (ptsToU8 addr .full newV ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  refine wpOps_store_bupd_full (w := .w8) (oldBs := [oldV]) hAddr rfl hBupd ?_
  rw [hVal]; exact hCont

/-- Run a `|==>` ghost update right before a `.store .w64` op writing `newV` to `ptsToUninit addr 8`. -/
theorem wpOps_store_bupd_uninit_w64 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar valVar : VarId} {addr : BitVec 64} {newV : BitVec 64}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {P R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w64 newV)
    (hBupd : P ⊢ |==> (ptsToUninit addr 8 ∗ R))
    (hCont : (ptsToU64 addr .full newV ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  refine wpOps_store_bupd_uninit (w := .w64) hAddr hBupd ?_
  rw [hVal]; exact hCont

theorem mi_envGet_zero (v : Val) (env : List Val) : envGet (v :: env) 0 = v := rfl
theorem mi_envGet_succ (v : Val) (env : List Val) (n : Nat) : envGet (v :: env) (n + 1) = envGet env n := rfl
theorem mi_argAt_zero (v : Val) (xs : List Val) : argAt (v :: xs) 0 = v := rfl
theorem mi_argAt_succ (v : Val) (xs : List Val) (n : Nat) : argAt (v :: xs) (n + 1) = argAt xs n := rfl
theorem mi_val_asInt_same (w : W) (v : BitVec w.bits) : (Val.int w v).asInt w = v := by simp [Val.asInt]
theorem mi_val_as64_int (v : BitVec 64) : (Val.int .w64 v).as64 = v := rfl
theorem mi_val_asBool_bool (b : Bool) : (Val.bool b).asBool = b := rfl
theorem mi_ofInt64_zero : BitVec.ofInt 64 0 = 0#64 := rfl
theorem mi_ofInt64_ofNat0 : BitVec.ofInt 64 (Int.ofNat 0) = 0#64 := rfl
theorem mi_sh64_1 : (1#64 : BitVec 64).toNat % 64 = 1 := rfl
theorem mi_sh64_2 : (2#64 : BitVec 64).toNat % 64 = 2 := rfl
theorem mi_sh64_3 : (3#64 : BitVec 64).toNat % 64 = 3 := rfl
theorem mi_sh64_4 : (4#64 : BitVec 64).toNat % 64 = 4 := rfl
theorem mi_sh64_5 : (5#64 : BitVec 64).toNat % 64 = 5 := rfl
theorem mi_sh64_6 : (6#64 : BitVec 64).toNat % 64 = 6 := rfl
theorem mi_sh64_32 : (0x20#64 : BitVec 64).toNat % 64 = 32 := rfl
theorem mi_sh32_1 : (1#32 : BitVec 32).toNat % 32 = 1 := rfl
theorem mi_sh32_2 : (2#32 : BitVec 32).toNat % 32 = 2 := rfl
theorem mi_sh32_4 : (4#32 : BitVec 32).toNat % 32 = 4 := rfl
theorem mi_sh32_5 : (5#32 : BitVec 32).toNat % 32 = 5 := rfl
theorem mi_sh32_8 : (8#32 : BitVec 32).toNat % 32 = 8 := rfl
theorem mi_sh32_27 : (0x1b#32 : BitVec 32).toNat % 32 = 27 := rfl

theorem mi_evalSelect_int {sym : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (w : W) (b : Bool) (t e : BitVec w.bits) :
    evalCorePureOp sym ab tls (.select (.int w)) [.bool b, .int w t, .int w e] =
      .int w (if b then t else e) := by
  cases b <;> simp [evalCorePureOp, argAt, Val.asBool, Val.ty]

/-- Strip leading `.pure` ops from an op list. -/
@[expose] def dropPureOps : List Op → List Op
  | .pure _ _ :: rest => dropPureOps rest
  | ops => ops

/-- Evaluate all leading `.pure` ops into `env`. -/
@[expose] def miEvalPureN (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    : List Op → List Val → List Val
  | .pure op argVars :: rest, env =>
      miEvalPureN symAddr ab tls rest (evalCorePureOp symAddr ab tls op (envGetList env argVars) :: env)
  | _, env => env

/-- Single-step `.pure` op rule for `.erased` `wpOps` (used by `v4_pure1` without requiring
    downstream callers to import `Arm64ErasedSteps`). -/
theorem mi_wpOps_pure_cons {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pop : CorePureOp} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (evalCorePureOp envCtx.symAddr ab cfg.tlsBase pop (envGetList env argVars) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure pop argVars :: rest) env k :=
  wpOps_cons_pure_erased envCtx cfg ab onExit pop argVars rest env k P h

/-- Step past an entire contiguous run of `.pure` ops in O(1) proof-term size, binding the
    resulting environment to an atomic variable `env'` (preventing AST blowup in long blocks). -/
theorem mi_wpOps_evalPureN {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ops rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (hRest : dropPureOps ops = rest)
    (h : ∀ env' : List Val, env' = miEvalPureN envCtx.symAddr ab cfg.tlsBase ops env →
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  subst hRest
  induction ops generalizing env with
  | nil => exact h env rfl
  | cons op rest ih =>
      cases op with
      | pure pop argVars => exact mi_wpOps_pure_cons (ih h)
      | _ => exact h env rfl

/-- `wpTerm_condBr` with pre-evaluated condition and branch argument lists, avoiding any `rw`
    traversal over `wpBlockTerm` / `SepProp`. -/
theorem wpTerm_condBr_eq {envCtx : Arm64EnvCtx} {blkId : BlockId}
    {cont : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tBlk fBlk : BlockId} {tArgs fArgs : List VarId} {env : List Val} {P : SepProp}
    {c : Bool} {tVals fVals : List Val}
    (hc : (envGet env cVar).asBool = c)
    (ht : envGetList env tArgs = tVals)
    (hf : envGetList env fArgs = fVals)
    (h : P ⊢ if c = true then cont tBlk tVals else cont fBlk fVals) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId cont post tailPost (.condBr cVar tBlk tArgs fBlk fArgs) env := by
  refine wpTerm_condBr_erased envCtx blkId cont post tailPost cVar tBlk tArgs fBlk fArgs env P ?_
  rw [hc, ht, hf]; exact h

/-- `wpTerm_br` with pre-evaluated branch argument list. -/
theorem mi_wpTerm_br_eq {envCtx : Arm64EnvCtx} {blkId : BlockId}
    {cont : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {target : BlockId} {argVars : List VarId} {env : List Val} {P : SepProp}
    {argVals : List Val}
    (hArgs : envGetList env argVars = argVals)
    (h : P ⊢ cont target argVals) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId cont post tailPost (.br target argVars) env := by
  refine wpTerm_br_erased envCtx blkId cont post tailPost target argVars env P ?_
  rw [hArgs]; exact h

/-- Evaluate a single `.pure` op, zooming directly to `env.head` (`rhs; arg 8; arg 1`) with zero
    subterm search and zero traversal of `P`, `rest`, tail `env`, or `k`. -/
syntax "v4_pure1" : tactic
macro_rules
  | `(tactic| v4_pure1) =>
      `(tactic| (apply mi_wpOps_pure_cons
                 conv =>
                   rhs; arg 8; arg 1
                   dsimp only [envGetList, List.map, List.reverse, List.reverseAux,
                     mi_envGet_zero, mi_envGet_succ]
                   try rw [mi_evalSelect_int]
                   try dsimp only [evalCorePureOp, mi_argAt_zero, mi_argAt_succ, Val.asBool,
                     L2.cmpPredInvert]
                   try simp only [mi_val_asInt_same, mi_val_as64_int, mi_val_asBool_bool,
                     mi_ofInt64_zero, mi_ofInt64_ofNat0, BitVec.add_zero,
                     evalBinOp, evalUnOp, evalCmpPred, evalOvfPred, W.bits,
                     mi_sh64_1, mi_sh64_2, mi_sh64_3, mi_sh64_4, mi_sh64_5, mi_sh64_6,
                     mi_sh64_32, mi_sh32_1, mi_sh32_2, mi_sh32_4, mi_sh32_5, mi_sh32_8, mi_sh32_27]))

/-- Evaluate all leading `.pure` ops in `wpOps` while keeping `env` flat. -/
syntax "mi_v4_pures" : tactic
macro_rules
  | `(tactic| mi_v4_pures) => `(tactic| repeat v4_pure1)

/-- Simplify `envGet`/`envGetList` in the goal after `wpTerm_*` definitionally (O(1) proof term). -/
syntax "v4_term_simp" : tactic
macro_rules
  | `(tactic| v4_term_simp) =>
      `(tactic| (try dsimp only [envGetList, List.map, List.reverse, List.reverseAux,
                   mi_envGet_zero, mi_envGet_succ, Val.as64, Val.asBool, W.bits];
                 try simp only [mi_ofInt64_zero, mi_ofInt64_ofNat0, BitVec.add_zero]))

/-! ## 3. V4 Block Steppers: Prologue (`0 -> 1`), `size_to_class` (`2 -> 6`), & `get_stride` (`40 -> 41`) -/

/-- V4 prologue stepper: blocks `0 -> 1` (`0x00 .. 0x38`), dispatching `req ≤ MAX_MALLOC_REQ`
    to block `24` (`MMAP_THRESHOLD ≤ req`) or block `2` (`req < MMAP_THRESHOLD`). -/
theorem step_prologue_blk0 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {P : SepProp} {req : Nat}
    (_hreq_lo : 1 ≤ req) (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ)
    (hmmap : Pure.MMAP_THRESHOLD ≤ req →
      P ⊢ miWp envCtx cfg ab post tailPost onExit 24 [.int .w64 (BitVec.ofNat 64 req)])
    (hslot : req < Pure.MMAP_THRESHOLD →
      P ⊢ miWp envCtx cfg ab post tailPost onExit 2 [.int .w64 (BitVec.ofNat 64 req)]) :
    P ⊢ miWp envCtx cfg ab post tailPost onExit 0 [.int .w64 (BitVec.ofNat 64 req)] := by
  have hmax : Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hth : Pure.MMAP_THRESHOLD = 131052 := rfl
  wp_erased_enter_l2
  mi_v4_pures
  apply wpOps_nil_erased
  apply wpTerm_condBr_erased
  v4_term_simp
  have hlim : bvInsertBits 48 16 0xffffffffffffeffe#64 0x0000000000007fff#64 =
      0x7fffffffffffeffe#64 := by decide
  have hcmp0 : (0x7fffffffffffeffe#64 : BitVec 64).ult (BitVec.ofNat 64 req) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [hlim, hcmp0]; simp only [Bool.false_eq_true, ↓reduceIte]
  wp_erased_enter_l2
  mi_v4_pures
  apply wpOps_nil_erased
  apply wpTerm_condBr_erased
  v4_term_simp
  have hth_bv : bvInsertBits 16 16 0x000000000000ffeb#64 0x0000000000000001#64 =
      0x1ffeb#64 := by decide
  rw [BitVec.zero_or, hth_bv]
  by_cases hm : Pure.MMAP_THRESHOLD ≤ req
  · have hgt : (0x1ffeb#64 : BitVec 64).ult (BitVec.ofNat 64 req) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    rw [hgt]; simp only [↓reduceIte]; exact hmmap hm
  · have hle : (0x1ffeb#64 : BitVec 64).ult (BitVec.ofNat 64 req) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    rw [hle]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hslot (by omega)

/-- V4 `get_stride` block `40 -> 41` (`0x32c .. 0x344`): reads `g.sc` from `[m + 0x20]` and
    looks up `g.stride = sizeClassStride g.sc` in `malloc_size_classesAtom`. -/
theorem step_stride_blk40 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {ctx F : SepProp} [SepPersistent ctx]
    {g : Pure.GroupDesc} {v19 v20 v21 v23 : BitVec 64}
    (henv : MallocImplEnvOk pl envCtx)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsc : g.sc < 48)
    (hstride : g.stride = Pure.sizeClassStride g.sc)
    (hcont : (ctx ∗ ptsToU64 (g.metaAddr + 32#64) .full
        (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F) ⊢
      miWp envCtx cfg ab post tailPost onExit 41
        [.int .w64 v20, .int .w64 v19, .int .w64 v21, .int .w64 g.metaAddr,
         .int .w64 v23, .int .w64 (BitVec.ofNat 64 g.stride)]) :
    (ctx ∗ ptsToU64 (g.metaAddr + 32#64) .full
        (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F) ⊢
      miWp envCtx cfg ab post tailPost onExit 40
        [.int .w64 v20, .int .w64 v19, .int .w64 v21, .int .w64 g.metaAddr, .int .w64 v23] := by
  have hlsl1 : (BitVec.ofNat 64 g.sc <<< 1) = BitVec.ofNat 64 (2 * g.sc) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * g.sc < 2 ^ 64)]; omega
  have hro : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc))
      .discarded (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)) :=
    Entails.trans hsc_ro (roData_sizeClass_u16 (pl := pl) hsc)
  refine sep_dup_pers_extract hro ?_
  rw [mi_ptsToU64_eq_u16_rest (g.metaAddr + 32#64)]
  wp_erased_enter_l2
  mi_v4_pures
  let rest0 : SepProp :=
    ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc)) .discarded
      (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)) ∗
    ctx ∗
    ptsTo (g.metaAddr + 32#64 + 2#64) .full
      ((leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)).drop 2) ∗ F
  refine Entails.trans (Q := ptsToU16 (g.metaAddr + 32#64) .full
      ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16) ∗ rest0)
    (by dsimp only [rest0]; sep_perm) (wpOps_load_u16_erased rfl ?_)
  mi_v4_pures
  let rest1 : SepProp :=
    ptsToU16 (g.metaAddr + 32#64) .full
      ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16) ∗
    ctx ∗
    ptsTo (g.metaAddr + 32#64 + 2#64) .full
      ((leBytes64 (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages)).drop 2) ∗ F
  refine Entails.trans (Q := ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc))
      .discarded (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)) ∗ rest1)
    (by dsimp only [rest0, rest1]; sep_perm) (wpOps_load_u16_erased (by
      v4_term_simp
      rw [henv.symSc]
      have h6 := mi_packMetaFlags_lo16_ubfx6 (lastIdx := g.lastIdx) (freeable := g.freeable)
        (sc := g.sc) (mapPages := g.mapPages) (by omega)
      change pl.atomAddr malloc_size_classesAtomId +
          ((BitVec.zeroExtend 64
            ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16) >>> 6 &&& 0x3f#64) <<< 1) = _
      rw [h6, hlsl1]) ?_)
  mi_v4_pures
  apply wpOps_nil_erased
  apply wpTerm_br_erased
  v4_term_simp
  have hstr_val :
      BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)) <<< 4 =
      BitVec.ofNat 64 g.stride := by
    rw [hstride]; dsimp only [Pure.sizeClassStride, Pure.UNIT]
    have hu_lt : Pure.sizeClassUnits g.sc < 65536 := by
      have := (Pure.sizeClassStride_bounds hsc).2
      unfold Pure.sizeClassStride Pure.UNIT at this; omega
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hu_lt,
      Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits g.sc < 2 ^ 64)]; omega
  change _ ⊢ miWp envCtx cfg ab post tailPost onExit 41
    [.int .w64 v20, .int .w64 v19, .int .w64 v21, .int .w64 g.metaAddr, .int .w64 v23,
     .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)) <<< 4)]
  rw [hstr_val]
  refine Entails.trans ?_ hcont
  rw [mi_ptsToU64_eq_u16_rest (g.metaAddr + 32#64)]
  dsimp only [rest1]; sep_frame

private theorem bv64_shl32_ashr32_ofNat_lt48 {n : Nat} (hn : n < 48) :
    (BitVec.ofNat 64 n <<< 32).sshiftRight 32 = BitVec.ofNat 64 n :=
  (by decide : ∀ k : Fin 48,
    (BitVec.ofNat 64 k.val <<< 32).sshiftRight 32 = BitVec.ofNat 64 k.val) ⟨n, hn⟩

private theorem sxtw32_lsl1_ofNat {n : Nat} (hn : n < 48) :
    (BitVec.ofNat 32 n).signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * n) :=
  (by decide : ∀ k : Fin 48,
    (BitVec.ofNat 32 k.val).signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * k.val)) ⟨n, hn⟩

private theorem blk3_base_arith (bDeb : BitVec 8) (hk_lo : 1 ≤ bDeb.toNat) (hk_hi : bDeb.toNat ≤ 12) :
    let base := (bDeb.toNat - 1) * 4
    (BitVec.zeroExtend 32 bDeb - 1#32) <<< 2 = BitVec.ofNat 32 base ∧
    ((BitVec.zeroExtend 32 bDeb - 1#32) <<< 2) + 1#32 = BitVec.ofNat 32 (base + 1) ∧
    ((BitVec.zeroExtend 32 bDeb - 1#32) <<< 2) + 2#32 = BitVec.ofNat 32 (base + 2) := by
  revert bDeb hk_lo hk_hi; decide

private theorem blk3_cur64 {cur : Nat} (hcur : cur < 48) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 cur) = BitVec.ofNat 64 cur :=
  (by decide : ∀ c : Fin 48, BitVec.zeroExtend 64 (BitVec.ofNat 32 c.val) = BitVec.ofNat 64 c.val) ⟨cur, hcur⟩

private theorem blk3_cur1 {cur : Nat} (hcur : cur < 48) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cur) + 1#32) =
      BitVec.ofNat 64 (cur + 1) :=
  (by decide : ∀ c : Fin 48, BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.val) + 1#32) =
    BitVec.ofNat 64 (c.val + 1)) ⟨cur, hcur⟩

private theorem bv32_ze64_eq_ofNat (v : BitVec 32) :
    BitVec.zeroExtend 64 v = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 2 ^ 32 < 2 ^ 64))]

/-- Evaluate a single `.pure` step of `miEvalPureN`, binding the new value via `let` / `have`
    when needed to avoid expression duplication. -/
theorem evalPureN_pure (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (op : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val) :
    miEvalPureN symAddr ab tls (.pure op argVars :: rest) env =
      miEvalPureN symAddr ab tls rest (evalCorePureOp symAddr ab tls op (envGetList env argVars) :: env) :=
  rfl

private def blk3PrefixOps : List Op :=
  [Op.pure (CorePureOp.const W.w64 1#64) [], Op.pure (CorePureOp.bin BinOp.add W.w64) [1, 0],
   Op.pure (CorePureOp.const W.w32 0xe629#32) [], Op.pure (CorePureOp.const W.w32 0x76b#32) [],
   Op.pure (CorePureOp.insertBits W.w32 16 16) [1, 0], Op.pure (CorePureOp.symAddr 0 0) [],
   Op.pure (CorePureOp.const W.w64 0xfffffffffffff000#64) [],
   Op.pure (CorePureOp.bin BinOp.and W.w64) [1, 0], Op.pure (CorePureOp.trunc W.w64 W.w32) [6],
   Op.pure (CorePureOp.const W.w32 2#32) [], Op.pure (CorePureOp.bin BinOp.lshr W.w32) [1, 0],
   Op.pure (CorePureOp.symAddr 0 0) [], Op.pure (CorePureOp.const W.w64 0xfff#64) [],
   Op.pure (CorePureOp.bin BinOp.and W.w64) [1, 0], Op.pure (CorePureOp.bin BinOp.add W.w64) [6, 0],
   Op.pure (CorePureOp.trunc W.w64 W.w32) [13], Op.pure (CorePureOp.const W.w32 1#32) [],
   Op.pure (CorePureOp.bin BinOp.lshr W.w32) [1, 0], Op.pure (CorePureOp.bin BinOp.or W.w32) [7, 0],
   Op.pure (CorePureOp.symAddr 1 0) [], Op.pure (CorePureOp.const W.w32 2#32) [],
   Op.pure (CorePureOp.bin BinOp.lshr W.w32) [2, 0], Op.pure (CorePureOp.bin BinOp.or W.w32) [3, 0],
   Op.pure (CorePureOp.const W.w32 4#32) [], Op.pure (CorePureOp.bin BinOp.lshr W.w32) [1, 0],
   Op.pure (CorePureOp.bin BinOp.or W.w32) [2, 0], Op.pure (CorePureOp.const W.w32 8#32) [],
   Op.pure (CorePureOp.bin BinOp.lshr W.w32) [1, 0], Op.pure (CorePureOp.bin BinOp.or W.w32) [2, 0],
   Op.pure (CorePureOp.const W.w32 1#32) [], Op.pure (CorePureOp.bin BinOp.add W.w32) [1, 0],
   Op.pure (CorePureOp.un UnOp.not W.w32) [2], Op.pure (CorePureOp.bin BinOp.and W.w32) [1, 0],
   Op.pure (CorePureOp.bin BinOp.mul W.w32) [0, 28], Op.pure (CorePureOp.const W.w32 0x1b#32) [],
   Op.pure (CorePureOp.bin BinOp.lshr W.w32) [1, 0], Op.pure (CorePureOp.zext W.w32 W.w64) [0],
   Op.pure (CorePureOp.bin BinOp.add W.w64) [22, 0]]

/-- Evaluate the 38-op bit-smearing prefix of `BLK 3` cleanly so the 5-stage bit-smear never
    expands inside `wpOps` or the kernel. -/
private theorem blk3_eval_prefix {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {pl : LinkPlacement} {req q : Nat} {rest : List Op} {env1 : List Val}
    (henv : MallocImplEnvOk pl envCtx) (hq : q < 8191)
    (henv1 : miEvalPureN envCtx.symAddr ab tls (blk3PrefixOps ++ Op.load MemW.w8 0 :: rest)
      [.int .w64 (BitVec.ofNat 64 q), .int .w64 (BitVec.ofNat 64 req)] = env1) :
    (envGet env1 0).as64 =
      pl.atomAddr debruijn32_4681AtomId +
        BitVec.ofNat 64 (Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1))) ∧
    envGet env1 18 = .int .w64 (pl.atomAddr malloc_size_classesAtomId) ∧
    envGet env1 36 = .int .w64 (BitVec.ofNat 64 (q + 1)) ∧
    envGet env1 39 = .int .w64 (BitVec.ofNat 64 req) := by
  have hadd_q1 : BitVec.ofNat 64 q + 1#64 = BitVec.ofNat 64 (q + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
  have htr_q1 : BitVec.truncate 32 (BitVec.ofNat 64 (q + 1)) = BitVec.ofNat 32 (q + 1) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have hmul_const : bvInsertBits 16 16 0x0000e629#32 0x0000076b#32 = 0x076be629#32 := by decide
  have hdeb_addr :
      (envCtx.symAddr 0 &&& 0xfffffffffffff000#64) + (envCtx.symAddr 0 &&& 0xfff#64) =
      pl.atomAddr debruijn32_4681AtomId := by
    rw [henv.symDeb, bv64_add_page_lo12]
  generalize hs1 : (BitVec.ofNat 32 (q + 1) >>> 2 ||| BitVec.ofNat 32 (q + 1) >>> 1) = s1
  generalize hs2 : (s1 ||| s1 >>> 2) = s2
  generalize hs4 : (s2 ||| s2 >>> 4) = s4
  generalize hs8 : (s4 ||| s4 >>> 8) = s8
  generalize hp2 : ((s8 + 1#32) &&& ~~~s8) = p2
  have hidx : Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1)) = ((p2 * 0x076be629#32) >>> 27).toNat := by
    dsimp only [Pure.sizeClassDebruijnIdx, Pure.sizeClassBitSmearP2, Pure.sizeClassBitSmear]
    rw [hs1, hs2, hs4, hs8, hp2]
  replace henv1 := henv1.symm
  dsimp only [blk3PrefixOps, List.cons_append, List.nil_append] at henv1
  repeat (
    rw [evalPureN_pure] at henv1
    conv at henv1 =>
      pattern (evalCorePureOp _ _ _ _ _)
      dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ,
        evalCorePureOp, mi_argAt_zero, mi_argAt_succ]
      try simp only [mi_val_asInt_same, mi_val_as64_int, mi_ofInt64_zero, BitVec.add_zero,
        evalBinOp, evalUnOp, W.bits,
        mi_sh32_1, mi_sh32_2, mi_sh32_4, mi_sh32_8, mi_sh32_27,
        henv.symSc, hadd_q1, htr_q1, hmul_const, hdeb_addr, hs1, hs2, hs4, hs8, hp2])
  dsimp only [miEvalPureN] at henv1
  subst henv1
  refine ⟨?_, rfl, rfl, rfl⟩
  dsimp only [mi_envGet_zero, Val.as64]
  rw [hidx]; congr 1; exact bv32_ze64_eq_ofNat _

set_option maxRecDepth 1500 in
/-- V4 `size_to_class` stepper: blocks `2 -> 3/4/5 -> 6` (`0x3c .. 0xc4`), computing
    `sc = Pure.sizeToClass req` into both `x19` and `x21`. -/
theorem step_sizeToClass_blk2 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {ctx F : SepProp} [SepPersistent ctx]
    {req : Nat}
    (henv : MallocImplEnvOk pl envCtx)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (_hreq_lo : 1 ≤ req) (hreq_hi : req < Pure.MMAP_THRESHOLD)
    (hcont : (ctx ∗ F) ⊢ miWp envCtx cfg ab post tailPost onExit 6
      [.int .w64 (BitVec.ofNat 64 req),
       .int .w64 (BitVec.ofNat 64 (Pure.sizeToClass req)),
       .int .w64 (BitVec.ofNat 64 (Pure.sizeToClass req))]) :
    (ctx ∗ F) ⊢ miWp envCtx cfg ab post tailPost onExit 2 [.int .w64 (BitVec.ofNat 64 req)] := by
  have hth : Pure.MMAP_THRESHOLD = 131052 := rfl
  let q := (req + 3) / 16
  have hq_hi : q < 8191 := by omega
  have hlsr_q : (BitVec.ofNat 64 req + 3#64) >>> 4 = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : req + 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]; omega
  wp_erased_enter_l2
  mi_v4_pures
  apply wpOps_nil_erased
  apply wpTerm_condBr_erased
  v4_term_simp
  rw [hlsr_q]
  by_cases hq9 : q ≤ 9
  · have hle : (BitVec.ofNat 64 req + 3#64).ule 0x9f#64 = true := by
      rw [BitVec.ule_iff_toNat_le]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : req + 3 < 2 ^ 64)]; omega
    have hsc_eq : Pure.sizeToClass req = q := by
      unfold Pure.sizeToClass Pure.sizeToClassFromQ; simp [q, hq9]
    simp only [hle, ↓reduceIte]
    wp_erased_enter_l2
    mi_v4_pures
    apply wpOps_nil_erased
    apply wpTerm_br_erased
    v4_term_simp
    have hsh := bv64_shl32_ashr32_ofNat_lt48 (by omega : q < 48)
    rw [hsh, ← hsc_eq]
    exact hcont
  · have hgt9 : 9 < q := by omega
    have hgt : (BitVec.ofNat 64 req + 3#64).ule 0x9f#64 = false := by
      simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : req + 3 < 2 ^ 64), decide_eq_false_iff_not]; omega
    simp only [hgt, Bool.false_eq_true, ↓reduceIte]
    have ⟨hidx_lt, hk_lo, hk_hi, hb3_lt, _, _⟩ := Pure.sizeToClassFromQ_large_bounds hgt9 hq_hi
    generalize hidx_eq : Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1)) = idx at hidx_lt hk_lo hk_hi hb3_lt
    generalize hbDeb_eq : Pure.debruijn32Bytes.getD idx 0#8 = bDeb at hk_lo hk_hi hb3_lt
    generalize hk_eq : bDeb.toNat = k at hk_lo hk_hi hb3_lt
    generalize hbase_eq : (k - 1) * 4 = base at hb3_lt
    generalize hcur_raw : (if Pure.sizeClassUnits (base + 1) < q + 1 then base + 2 else base) = cur
    have hcur_lt : cur < 48 := by rw [← hcur_raw]; split <;> omega
    generalize hu1_eq : BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)) = u1
    generalize huCur_eq : BitVec.ofNat 16 (Pure.sizeClassUnits cur) = uCur
    have hu1_tn : u1.toNat = Pure.sizeClassUnits (base + 1) := by
      have := (Pure.sizeClassStride_bounds (show base + 1 < 48 by omega)).2
      unfold Pure.sizeClassStride Pure.UNIT at this
      rw [← hu1_eq]; simp [Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits (base + 1) < 65536)]
    have huCur_tn : uCur.toNat = Pure.sizeClassUnits cur := by
      have := (Pure.sizeClassStride_bounds hcur_lt).2
      unfold Pure.sizeClassStride Pure.UNIT at this
      rw [← huCur_eq]; simp [Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits cur < 65536)]
    have hsc_eq : Pure.sizeToClass req = if uCur.toNat < q + 1 then cur + 1 else cur := by
      change Pure.sizeToClassFromQ q = _; unfold Pure.sizeToClassFromQ
      simp only [show ¬(q ≤ 9) by omega, ↓reduceIte]
      rw [hidx_eq, hbDeb_eq, hk_eq, hbase_eq, hcur_raw, huCur_tn]
    have ⟨hbase32, hb1_32, hb2_32⟩ := blk3_base_arith bDeb (by omega) (by omega)
    rw [hk_eq, hbase_eq] at hbase32 hb1_32 hb2_32
    have hb1_lt : base + 1 < 48 := by omega
    have hhi_eq : (BitVec.zeroExtend 64 u1).ult (BitVec.ofNat 64 (q + 1)) =
        decide (Pure.sizeClassUnits (base + 1) < q + 1) := by
      have hu1_64 : (BitVec.zeroExtend 64 u1).toNat = Pure.sizeClassUnits (base + 1) := by
        rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hu1_tn]
        exact Nat.mod_eq_of_lt (by have := u1.isLt; omega)
      simp only [BitVec.ult, hu1_64, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
    have hsel : (if (BitVec.zeroExtend 64 u1).ult (BitVec.ofNat 64 (q + 1)) = true then
        ((BitVec.zeroExtend 32 bDeb - 1#32) <<< 2) + 2#32
      else (BitVec.zeroExtend 32 bDeb - 1#32) <<< 2) =
        BitVec.ofNat 32 cur := by
      rw [hhi_eq, hb2_32, hbase32, ← hcur_raw]
      by_cases hc : Pure.sizeClassUnits (base + 1) < q + 1 <;> simp [hc]
    have hcur64 := blk3_cur64 hcur_lt
    have hule_eq : (BitVec.ofNat 64 (q + 1)).ule (BitVec.zeroExtend 64 uCur) =
        decide (q + 1 ≤ uCur.toNat) := by
      have huCur_64 : (BitVec.zeroExtend 64 uCur).toNat = uCur.toNat := by
        rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (by have := uCur.isLt; omega)
      simp only [BitVec.ule, huCur_64, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
    have hro0 : ctx ⊢ ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb := by
      rw [← hbDeb_eq]; exact Entails.trans hdeb (roData_debruijn4681_u8 hidx_lt)
    have hro1 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 := by
      rw [← hu1_eq]; exact Entails.trans hsc_ro (roData_sizeClass_u16 hb1_lt)
    have hro2 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded uCur := by
      rw [← huCur_eq]; exact Entails.trans hsc_ro (roData_sizeClass_u16 hcur_lt)
    have hle_out : q + 1 ≤ uCur.toNat → Pure.sizeToClass req = cur := fun hle => by
      rw [hsc_eq]; simp [show ¬(uCur.toNat < q + 1) by omega]
    have hgt_out : ¬(q + 1 ≤ uCur.toNat) → Pure.sizeToClass req = cur + 1 ∧ cur + 1 < 48 := fun hgt => by
      refine ⟨by rw [hsc_eq]; simp [show uCur.toNat < q + 1 by omega], ?_⟩
      rw [← hcur_raw]; split <;> omega
    refine sep_dup_pers_extract hro0 (sep_dup_pers_extract hro1 (sep_dup_pers_extract hro2 ?_))
    wp_erased_enter_l2
    refine mi_wpOps_evalPureN rfl fun env1 henv1 => ?_
    have ⟨he1_0, he1_18, he1_36, he1_38⟩ := blk3_eval_prefix henv hq_hi henv1.symm
    rw [hidx_eq] at he1_0
    clear henv1
    let rA : SepProp :=
      ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗
      ctx ∗
      ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗ F
    refine Entails.trans (Q := ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb ∗ rA)
      (by dsimp only [rA]; sep_perm) (wpOps_load_u8_erased he1_0 ?_)
    mi_v4_pures
    let rB : SepProp :=
      ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb ∗
      ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗
      ctx ∗ F
    refine Entails.trans (Q := ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗ rB)
      (by dsimp only [rA, rB]; sep_perm) (wpOps_load_u16_erased (by
        v4_term_simp
        rw [he1_18, mi_val_asInt_same, hb1_32, sxtw32_lsl1_ofNat hb1_lt]) ?_)
    mi_v4_pures
    let rC : SepProp :=
      ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗
      ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb ∗
      ctx ∗ F
    refine Entails.trans (Q := ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗ rC)
      (by dsimp only [rB, rC]; sep_perm) (wpOps_load_u16_erased (by
        dsimp only [mi_envGet_zero, Val.as64]
        rw [he1_18, he1_36, mi_val_asInt_same, mi_val_asInt_same, hsel, sxtw32_lsl1_ofNat hcur_lt]) ?_)
    mi_v4_pures
    apply wpOps_nil_erased
    refine wpTerm_condBr_eq
      (c := decide (q + 1 ≤ uCur.toNat))
      (tVals := [.int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 cur)])
      (fVals := [.int .w64 (BitVec.ofNat 64 req), .int .w64 (BitVec.ofNat 64 cur)])
      (by dsimp only [mi_envGet_zero, Val.asBool]; rw [he1_36, mi_val_asInt_same, hule_eq])
      (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]
          rw [he1_36, he1_38, mi_val_asInt_same, hsel, hcur64, bv64_shl32_ashr32_ofNat_lt48 hcur_lt])
      (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]
          rw [he1_36, he1_38, mi_val_asInt_same, hsel, hcur64])
      ?_
    by_cases hle : q + 1 ≤ uCur.toNat
    · have hout := hle_out hle
      simp only [hle, decide_true, ↓reduceIte, ← hout]
      exact Entails.trans (by dsimp only [rC]; sep_frame) hcont
    · have ⟨hout, hc1_lt⟩ := hgt_out hle
      simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter_l2
      mi_v4_pures
      apply wpOps_nil_erased
      apply wpTerm_br_erased
      v4_term_simp
      rw [blk3_cur1 hcur_lt]
      wp_erased_enter_l2
      mi_v4_pures
      apply wpOps_nil_erased
      apply wpTerm_br_erased
      v4_term_simp
      rw [bv64_shl32_ashr32_ofNat_lt48 hc1_lt, ← hout]
      exact Entails.trans (by dsimp only [rC]; sep_frame) hcont

end VerifiedLibraries.Mallocng
end

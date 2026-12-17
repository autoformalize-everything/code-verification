/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.V4.FreeV4
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedQueue

import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# `__libc_free` V4 Validation, `get_meta`, `get_stride`, & IB Canaries (`FreeFastMid`)

ProofLib V4 `wpBlockTerm` / `wpOps` proofs for `libcFreeV4Fn`:
1. `wp_libc_free_null`: null early-return path (blocks `0 -> 59`).
2. `wp_libc_free_validate_0_to_38`: full non-null pre-vacate validation (blocks `0 -> 1 -> 3 -> 8
   -> 10 -> 12 -> 14 -> 16 -> 18 -> (19 -> 21 | 23) -> 25 -> (55 | 26 -> 54 -> (56 | 55)) -> 56
   -> (32 | 57 -> 28 -> 30 -> 32) -> 34 -> 36 -> 38`), leaving execution at block `38` (`+0x200`).
3. Pure `MallocngStateInv` / `packMetaFlags` / IB-header / fast-path ring helpers shared with
   `FreeFast.lean`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4

public section

/-! ## 1. Pure `MallocngStateInv`, `packMetaFlags`, & IB-Header Helpers -/

private theorem getElem_of_list_eq {α : Type} {l1 l2 : List α} (h : l1 = l2)
    {i : Nat} {h1 : i < l1.length} {h2 : i < l2.length} :
    l1[i]'h1 = l2[i]'h2 := by
  subst h; rfl

private theorem getElem_of_both_eq {α : Type} {l1 l2 : List α} (hl : l1 = l2)
    {i1 i2 : Nat} (hi : i1 = i2) {h1 : i1 < l1.length} {h2 : i2 < l2.length} :
    l1[i1]'h1 = l2[i2]'h2 := by
  subst hl; subst hi; rfl

/-- Extract `(∀ g ∈ st.groups, GroupWf st g)`, `metaAreas` bounds, and non-ring clause
    cleanly from `MallocngStateInv st`. -/
theorem mallocngStateInv_group_props {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) :
    (∀ g ∈ st.groups, Pure.GroupWf st g) ∧
    (∀ ma ∈ st.metaAreas,
      ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      Pure.PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧
      ma.base.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ Pure.META_AREA_NSLOTS) ∧
    (∀ g ∈ st.groups,
      (g.sc ≥ 48 ∨ ∀ (hsc : g.sc < st.activeRings.length), g.groupId ∉ st.activeRings[g.sc]'hsc) →
        g.prevMeta = 0#64 ∧ g.nextMeta = 0#64 ∧
        (g.sc < 48 → g.availMask = 0#32 ∧ g.freedMask = 0#32)) := by
  unfold Pure.MallocngStateInv at hinv
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hma, _, _, _, _, _, hgw, _, _, ⟨_, hnotin⟩, _, _⟩
  exact ⟨hgw, hma, hnotin⟩

/-- When `g.freedMask ≠ 0#32` on a vacated `.userAlloc` group `g = st.groups[gPos]`, `g` is a
    slotted `sc < 48` group already present in `st.activeRings[g.sc]` with `freePhysRefund req = 0`. -/
theorem vacated_fastpath_in_ring {st : Pure.MallocngState} {gPos idx allocId req off : Nat}
    {hdr3 : BitVec 8 × BitVec 16}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hvac : Pure.VacatedSlotState (Pure.vacateSlotState st gPos idx hdr3) gPos idx)
    (hfm_nz : (st.groups[gPos]'hgPos).freedMask ≠ 0#32) :
    let st1 := Pure.vacateSlotState st gPos idx hdr3
    let g1 := st1.groups[gPos]'hvac.1
    (g1.sc < 48 ∧
      Pure.sizeClassStride g1.sc ≤ g1.stride ∧
      ∀ hsc : g1.sc < st1.activeRings.length, g1.groupId ∈ st1.activeRings[g1.sc]'hsc) ∧
    Pure.freePhysRefund req = 0 := by
  intro st1 g1
  obtain ⟨hgw_all, _, hnotin_all⟩ := mallocngStateInv_group_props hinv
  let g := st.groups[gPos]'hgPos
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := hgw_all g hg_mem
  have hfacts := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hgrps : st1.groups = st.groups.set gPos { g with slots := g.slots.set idx (.free (some hdr3)) } := by
    dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]
  have hg1_eq : g1 = { g with slots := g.slots.set idx (.free (some hdr3)) } := by
    have hlen : gPos < (st.groups.set gPos { g with slots := g.slots.set idx (.free (some hdr3)) }).length := by
      simpa using hgPos
    change st1.groups[gPos]'hvac.1 = _
    rw [getElem_of_list_eq hgrps (h1 := hvac.1) (h2 := hlen), List.getElem_set_self]
  have hg1_sc : g1.sc = g.sc := by rw [hg1_eq]
  have hg1_gid : g1.groupId = g.groupId := by rw [hg1_eq]
  have hg1_stride : g1.stride = g.stride := by rw [hg1_eq]; rfl
  have hsc48 : g.sc < 48 := by
    rcases hfacts.sc_cases with h48 | h63
    · exact h48
    · exfalso
      have hlast0 : g.lastIdx = 0 := (hgw.2.2.2.2.2.2.2.2.2.1 h63).1
      have hfm_lt : g.freedMask.toNat < 2 ^ (g.lastIdx + 1) :=
        hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hlast0] at hfm_lt
      have hidx0 : idx = 0 := by have := hfacts.idx_le_act; have := hfacts.act_le_last; omega
      have hb0 : g.freedMask.getLsbD 0 = false := by simpa [hidx0] using hfacts.freed_false
      apply hfm_nz; apply BitVec.eq_of_toNat_eq; change g.freedMask.toNat = 0
      have hmod : g.freedMask.toNat % 2 = 0 := by simpa [BitVec.getLsbD] using hb0
      omega
  have hstride_ge : Pure.sizeClassStride g.sc ≤ g.stride :=
    hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsc48 (Or.inr hfm_nz)
  have hin_ring : ∀ hsc : g.sc < st.activeRings.length, g.groupId ∈ st.activeRings[g.sc]'hsc := by
    intro hsc
    exact Classical.byContradiction fun hnot => by
      have hnotin_inv := hnotin_all g hg_mem (Or.inr fun _ => hnot)
      exact hfm_nz (hnotin_inv.2.2 hsc48).2
  have hreq_lt : req < Pure.MMAP_THRESHOLD :=
    Classical.byContradiction fun hge => by
      have hw_slot := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
      rw [hsl] at hw_slot
      have h63 : g.sc = Pure.MMAP_SC := hw_slot.2.2.2.2.1 (by omega)
      change g.sc = 63 at h63; omega
  have href0 : Pure.freePhysRefund req = 0 := by unfold Pure.freePhysRefund; simp [hreq_lt]
  have har_eq : st1.activeRings = st.activeRings := by
    dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]
  refine ⟨⟨by rw [hg1_sc]; exact hsc48, by rw [hg1_sc, hg1_stride]; exact hstride_ge, ?_⟩, href0⟩
  intro hsc1
  have hsc0 : g.sc < st.activeRings.length := by rw [← hg1_sc, ← har_eq]; exact hsc1
  rw [getElem_of_both_eq har_eq hg1_sc (h1 := hsc1) (h2 := hsc0), hg1_gid]
  exact hin_ring hsc0

theorem ibHeaderBytes_split_free (ptr : BitVec 64) (idx remSlack offset16 : Nat) :
    ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) =
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗
       ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
       ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16)) := by
  unfold Pure.ibHeaderBytes ptsToU8 ptsToU16
  have h1 : [0#8, Pure.ibHdrByte idx remSlack] ++ leBytes16 (BitVec.ofNat 16 offset16) =
      [0#8] ++ ([Pure.ibHdrByte idx remSlack] ++ leBytes16 (BitVec.ofNat 16 offset16)) := rfl
  rw [h1, ptsTo_append (by simp), ptsTo_append (by simp)]
  have a1 : (ptr - 4#64) + BitVec.ofNat 64 [0#8].length = ptr - 3#64 := by dsimp; bv_omega
  have a2 : (ptr - 3#64) + BitVec.ofNat 64 [Pure.ibHdrByte idx remSlack].length = ptr - 2#64 := by
    dsimp; bv_omega
  rw [a1, a2]

private theorem free_ptsToU64_eq_u8_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU8 addr dq (v.extractLsb' 0 8) ∗ ptsTo (addr + 1#64) dq ((leBytes64 v).drop 1)) := by
  have heq : leBytes64 v = [v.extractLsb' 0 8] ++ (leBytes64 v).drop 1 := rfl
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := [v.extractLsb' 0 8])
    (bs2 := (leBytes64 v).drop 1) (by simp)
  dsimp only [ptsToU64, ptsToU8]; rw [heq, happ]; rfl

private theorem free_ptsToU64_eq_u16_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU16 addr dq (v.extractLsb' 0 16) ∗ ptsTo (addr + 2#64) dq ((leBytes64 v).drop 2)) := by
  have hb0 : (v.extractLsb' 0 16).extractLsb' 0 8 = v.extractLsb' 0 8 := by ext i hi; simp
  have hb1 : (v.extractLsb' 0 16).extractLsb' 8 8 = v.extractLsb' 8 8 := by ext i hi; simp
  have heq : leBytes64 v = leBytes16 (v.extractLsb' 0 16) ++ (leBytes64 v).drop 2 := by
    dsimp only [leBytes64, leBytes16, List.drop]; rw [hb0, hb1]; rfl
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes16 (v.extractLsb' 0 16))
    (bs2 := (leBytes64 v).drop 2) (by simp [leBytes16])
  dsimp only [ptsToU64, ptsToU16]; rw [heq, happ]; rfl

private theorem getLsbD_ofNat_false_f {w x i : Nat} (hx : x < 2 ^ i) :
    (BitVec.ofNat w x).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_lt_two_pow hx]
  · simp [hi]

private theorem free_packMetaFlags_lo8_and1f {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hlast : lastIdx < 32) :
    (BitVec.zeroExtend 64
      ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 8)) &&& 0x1f#64 =
      BitVec.ofNat 64 lastIdx := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hlast]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi5 : i < 5
  · have h31 : (0x1f#64 : BitVec 64).getLsbD i = true := by revert hi5; decide +revert
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable <;> (revert hi5; decide +revert)
    simp only [show i < 8 by omega, hi, h31, hfr, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      show i < 6 by omega, show i < 12 by omega, decide_true, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.and_true, Bool.or_false]
  · have h31 : (0x1f#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega)))
    have hli : (BitVec.ofNat 64 lastIdx).getLsbD i = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (show lastIdx < 2 ^ 5 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [h31, hli, Bool.and_false]

private theorem free_packMetaFlags_lo8_and1f_w32 {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hlast : lastIdx < 32) :
    (BitVec.zeroExtend 32 ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 8)) &&& 0x1f#32 =
      BitVec.ofNat 32 lastIdx := by
  have h64 := free_packMetaFlags_lo8_and1f (sc := sc) (mapPages := mapPages) (freeable := freeable) hlast
  have htr := congrArg (BitVec.truncate 32) h64
  simpa [BitVec.truncate, BitVec.zeroExtend] using htr

private theorem free_packMetaFlags_and_hi52 {lastIdx sc mapPages : Nat} {freeable : Bool}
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
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 12) (Nat.pow_le_pow_right (by decide) (by omega)))
    have hsc6 : (BitVec.ofNat 64 (sc % 64)).getLsbD (i - 6) = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (show sc % 64 < 2 ^ 6 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [hmask, hi12, hli, hfr, hsc6, show ¬(i < 6) by omega, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_true, Bool.false_or]

private theorem free_packMetaFlags_lo16_ubfx6 {lastIdx sc mapPages : Nat} {freeable : Bool}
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
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD (6 + i) = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [show 6 + i < 64 by omega, show 6 + i < 16 by omega, h63, hli, hfr, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show ¬(6 + i < 6) by omega, show 6 + i < 12 by omega, show 6 + i - 6 = i by omega,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.false_or, Bool.or_false]
  · have h63 : (0x3f#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) (by omega)))
    have hsc_hi : (BitVec.ofNat 64 sc).getLsbD i = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (show sc < 2 ^ 6 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [h63, hsc_hi, Bool.and_false]

private theorem free_packMetaFlags_lo16_and_fc0_w32 {lastIdx mapPages : Nat} {freeable : Bool} :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 ((Pure.packMetaFlags lastIdx freeable 63 mapPages).extractLsb' 0 16)) &&&
      0xfc0#32 = 0xfc0#32 := by
  unfold Pure.packMetaFlags; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi12 : i < 12
  · by_cases hi6 : i < 6
    · have hm : (0xfc0#32 : BitVec 32).getLsbD i = false := by revert hi6; decide +revert
      simp only [hi, hm, Bool.and_false]
    · have hm : (0xfc0#32 : BitVec 32).getLsbD i = true := by revert hi6 hi12; decide +revert
      have h63 : (BitVec.ofNat 64 (63 % 64)).getLsbD (i - 6) = true := by revert hi6 hi12; decide +revert
      simp only [hi, show i < 64 by omega, show i < 16 by omega, show ¬(i < 6) by omega, hi12,
        hm, h63, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true, Bool.or_true, Bool.true_or]
  · have hm : (0xfc0#32 : BitVec 32).getLsbD i = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (by decide : 0xfc0 < 2 ^ 12) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp only [hm, Bool.and_false]

private theorem free_page_and_of_lt4096 {base : BitVec 64} {d : Nat}
    (hal : base.toNat % 4096 = 0) (_hbnd : base.toNat + 4096 ≤ 2 ^ 64) (hd : d < 4096) :
    (base + BitVec.ofNat 64 d) &&& 0xfffffffffffff000#64 = base := by
  have hsh : ∀ v : BitVec 64, v &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 ((v.toNat / 4096) * 4096) := by
    intro v
    have h1 : v &&& 0xfffffffffffff000#64 = (v >>> 12) <<< 12 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      by_cases hi12 : i < 12
      · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert hi12; decide +revert
        simp only [hm, hi12, decide_true, Bool.and_false, Bool.not_true, Bool.false_and]
      · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by revert hi12 hi; decide +revert
        simp only [hm, hi12, hi, show 12 + (i - 12) = i by omega,
          decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
    rw [h1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rw [hsh]; apply BitVec.eq_of_toNat_eq
  have hadd : (base + BitVec.ofNat 64 d).toNat = base.toNat + d := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + d < 2 ^ 64)]
  rw [hadd, show (base.toNat + d) / 4096 * 4096 = base.toNat by omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt base.isLt]

private theorem free_page_lo12_add (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0x0000000000000fff#64) = a := by
  have hdisj : (a &&& 0xfffffffffffff000#64) &&& (a &&& 0x0000000000000fff#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi12 : i < 12
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert hi12; decide +revert
      simp [hm]
    · have hm : (0x0000000000000fff#64 : BitVec 64).getLsbD i = false := by revert hi12 hi; decide +revert
      simp [hm]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hi12 : i < 12
  · have h1 : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert hi12; decide +revert
    have h2 : (0x0000000000000fff#64 : BitVec 64).getLsbD i = true := by revert hi12; decide +revert
    simp [h1, h2]
  · have h1 : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by revert hi12 hi; decide +revert
    have h2 : (0x0000000000000fff#64 : BitVec 64).getLsbD i = false := by
      clear h1; revert hi12 hi; decide +revert
    simp [h1, h2]

private theorem ibHdrByte_toNat_eq_free {idx remSlack : Nat} (hidx : idx < 32) :
    (Pure.ibHdrByte idx remSlack).toNat = idx + 32 * Pure.ibHdrTag5 remSlack := by
  have htag : Pure.ibHdrTag5 remSlack < 8 := by
    unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
  unfold Pure.ibHdrByte
  have hfin : ∀ (i : Fin 32) (j : Fin 8),
      (BitVec.ofNat 8 ((i.val % 32) ||| (j.val <<< 5))).toNat = i.val + 32 * j.val := by decide
  exact hfin ⟨idx, hidx⟩ ⟨Pure.ibHdrTag5 remSlack, htag⟩

private theorem ibHdrByte_and1f_w32 {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) &&& 0x1f#32 = BitVec.ofNat 32 idx := by
  have htn := ibHdrByte_toNat_eq_free (remSlack := remSlack) hidx
  have htag_le : Pure.ibHdrTag5 remSlack ≤ 5 := by
    unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, htn,
    Nat.mod_eq_of_lt (by omega : idx + 32 * Pure.ibHdrTag5 remSlack < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
  change (idx + 32 * Pure.ibHdrTag5 remSlack) &&& (2 ^ 5 - 1) = idx
  rw [Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem activeSlotSuffix_ge5_split_free (pEnd slotEnd : BitVec 64) {remSlack : Nat}
    (hge5 : 5 ≤ remSlack) :
    ∃ Mid : SepProp,
      activeSlotSuffixSep pEnd slotEnd remSlack =
        (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
         ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack) ∗ Mid) := by
  have hsub4 : (slotEnd - 5#64) + 1#64 = slotEnd - 4#64 := by bv_omega
  have hsplit5 : ∀ v : BitVec 32,
      ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 v) =
        (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full v) := by
    intro v
    have ha := ptsTo_append (addr := slotEnd - 5#64) (dq := .full) (bs1 := [0#8]) (bs2 := leBytes32 v) (by simp)
    dsimp only [ptsToU8, ptsToU32]; rw [ha]; dsimp only [List.length]; rw [hsub4]
  unfold activeSlotSuffixSep
  simp only [beq_false_of_ne (by omega : remSlack ≠ 0), show ¬(remSlack ≤ 4) by omega,
    Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : remSlack == 5
  · have hr := beq_iff_eq.mp h5; subst hr
    simp only [beq_self_eq_true, ↓reduceIte]; rw [hsplit5]; exact ⟨emp, by simp⟩
  · simp only [h5, Bool.false_eq_true, ↓reduceIte]; rw [hsplit5]
    exact ⟨ptsTo pEnd .full [0#8] ∗ ptsToUninit (pEnd + 1#64) (remSlack - 6),
      Entails.antisymm (by sep_frame) (by sep_frame)⟩

private theorem free_sizeClassUnits_bounds {sc : Nat} (hsc : sc < 48) :
    1 ≤ Pure.sizeClassUnits sc ∧ Pure.sizeClassUnits sc ≤ 8192 :=
  (show ∀ k : Fin 48, 1 ≤ Pure.sizeClassUnits k.val ∧ Pure.sizeClassUnits k.val ≤ 8192 by decide) ⟨sc, hsc⟩

private theorem free_sizeClassStride_shl4 {sc : Nat} (hsc : sc < 48) :
    BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) <<< 4 =
      BitVec.ofNat 64 (Pure.sizeClassStride sc) :=
  (show ∀ k : Fin 48,
      BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits k.val)) <<< 4 =
        BitVec.ofNat 64 (Pure.sizeClassStride k.val) by decide) ⟨sc, hsc⟩

private theorem bv32_sle_ofNat_true {a b : Nat} (hb : b < 2 ^ 31) (hab : a ≤ b) :
    (BitVec.ofNat 32 a).sle (BitVec.ofNat 32 b) = true := by
  have hm1 : (BitVec.ofNat 32 a).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32)]; omega
  have hm2 : (BitVec.ofNat 32 b).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp [Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]; omega
  rw [BitVec.sle_eq_ule_of_msb_eq (hm1.trans hm2.symm)]
  simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), hab]

private theorem bv32_slt_ofNat_true {a b : Nat} (hb : b < 2 ^ 31) (hab : a < b) :
    (BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) = true := by
  have hm1 : (BitVec.ofNat 32 a).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32)]; omega
  have hm2 : (BitVec.ofNat 32 b).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp [Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]; omega
  rw [BitVec.slt_eq_ult, hm1, hm2]
  simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), hab]

private theorem free_sxtw32_lsl1_ofNat {n : Nat} (hn : n < 48) :
    (BitVec.ofNat 32 n).signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * n) :=
  (show ∀ k : Fin 48, (BitVec.ofNat 32 k.val).signExtend 64 <<< 1 =
      BitVec.ofNat 64 (2 * k.val) by decide) ⟨n, hn⟩

private theorem free_lsr32_bit0_eq_zero {m : BitVec 32} {idx : Nat}
    (_hidx : idx < 32) (hf : m.getLsbD idx = false) :
    BitVec.zeroExtend 64 (m >>> idx) &&& 1#64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hi0 : i = 0
  · subst hi0; simp [BitVec.zeroExtend, hf]
  · have h1 : (1#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h1]

theorem wpBlockTerm_args_eq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {P : SepProp} {bid : BlockId} {args1 args2 : List Val}
    (hEq : args1 = args2)
    (h : P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args2) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args1 := by
  rw [hEq]; exact h

theorem wpOps_pure_cons_eq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {P : SepProp} {op : CorePureOp} {argVars : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {v : Val}
    (hv : evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) = v)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure op argVars :: rest) env k := by
  exact wpOps_pure_erased_step_val (A := arm64V4Arch) hv h

local macro "v4_pure" : tactic =>
  `(tactic| (
    try dsimp only [List.reverse, List.reverseAux]
    repeat (refine wpOps_pure_cons_eq (by
      simp only [evalCorePureOp, evalBinOp, evalCmpPred, envGetList, envGet, argAt,
        Val.asBool, Val.as64, Val.asInt, List.map, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        W.bits, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, ↓reduceDIte]; rfl) ?_)))

local macro "v4_cond" : tactic =>
  `(tactic| refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_erased (A := arm64V4Arch) ?_) <;>
    dsimp only [envGetList, envGet, Val.asBool, List.map,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some])

local macro "v4_br" : tactic =>
  `(tactic| refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) ?_) <;>
    dsimp only [envGetList, envGet, List.map,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some])

/-! ## 2. V4 Null Early-Return Proof (`wp_libc_free_null`) -/

/-- ProofLib V4 WP proof of the `__libc_free(NULL)` early-return path (blocks `0 -> 59`). -/
theorem wp_libc_free_null {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {P : SepProp}
    (hRet : P ⊢ post []) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit
      0 [.int .w64 0#64] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[0]) rfl ?_
  v4_pure
  v4_cond
  change P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 59 []
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[59]) rfl ?_
  exact wpOps_nil_erased (A := arm64V4Arch) (wpTerm_ret_erased (A := arm64V4Arch) hRet)

/-! ## 3. V4 Non-Null Validation: `get_meta`, `get_stride`, & IB Canaries (Blocks `0 -> 38`) -/

/-- Steps blocks `0 -> 1 -> 3 -> 8` of `libcFreeV4Fn` (non-null, 16B alignment, IB header decode). -/
private theorem wp_libc_free_getmeta_0_to_8
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {st : Pure.MallocngState} {gPos idx allocId req off : Nat} {ptr : BitVec 64} {F : SepProp}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hcont8 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      let offset16 := idx * (g.stride / 16) + off
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 8
        [.int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 offset16),
         .int .w64 (BitVec.ofNat 64 idx)]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    let offset16 := idx * (g.stride / 16) + off
    (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit
      0 [.int .w64 ptr] := by
  intro g remSlack offset16
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  -- Block 0 (`cbz x0, 0x358`): `ptr ≠ 0` -> Block 1
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[0]) rfl ?_
  v4_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_false_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool, beq_false_of_ne hptr_nz]) ?_)
  dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 1 (`ands x5, x0, #0xf; b.eq 0x18`): `ptr % 16 = 0` -> Block 3
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[1]) rfl ?_
  v4_pure
  have hal_eq : (ptr &&& 0xf#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    change (ptr.toNat &&& (2 ^ 4 - 1)) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact hptr_al
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool, hal_eq]) ?_)
  dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 3 (`+0x18 .. +0x38`): load `[ptr - 4]`, `[ptr - 3]`, `[ptr - 2]` -> Block 8
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[3]) rfl ?_
  rw [ibHeaderBytes_split_free ptr idx remSlack offset16]
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u8_erased (addr := ptr - 4#64) (dq := .full) (v := 0#8)
      (by
        dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, dite_true]
        exact (BitVec.sub_eq_add_neg ptr 4#64).symm) ?_)
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u8_erased (addr := ptr - 3#64) (dq := .full) (v := Pure.ibHdrByte idx remSlack)
      (by
        dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, dite_true]
        exact (BitVec.sub_eq_add_neg ptr 3#64).symm) ?_)
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u16_erased (addr := ptr - 2#64) (dq := .full) (v := BitVec.ofNat 16 offset16)
      (by
        dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, dite_true]
        exact (BitVec.sub_eq_add_neg ptr 2#64).symm) ?_)
  v4_pure
  have hzext_idx : BitVec.zeroExtend 64 (BitVec.ofNat 32 idx) = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
  have hzext_off : BitVec.zeroExtend 64 (BitVec.ofNat 16 offset16) = BitVec.ofNat 64 offset16 := by
    have := hsf.offset16_le
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 16),
      Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by
    dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]; rfl) (wpBlockTerm_args_eq (by
    conv =>
      lhs
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      rw [ibHdrByte_and1f_w32 hidx_lt32, hzext_idx, hzext_off]
    try rfl) ?_))
  refine Entails.trans ?_ hcont8
  rw [ibHeaderBytes_split_free]; sep_perm

private theorem free_groupAddr_from_offset16 (grpAddr ptr : BitVec 64) (offset16 : Nat)
    (hoff_le : offset16 ≤ 65535)
    (hptr_g : ptr = grpAddr + BitVec.ofNat 64 (16 + 16 * offset16)) :
    ptr + (0xfffffffffffffff0#64 -
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4)) = grpAddr := by
  have hsh : BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4 = BitVec.ofNat 32 (16 * offset16) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.toNat_shiftLeft,
      Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32)]; omega
  have hse : BitVec.signExtend 64 (BitVec.ofNat 32 (16 * offset16)) = BitVec.ofNat 64 (16 * offset16) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 32 (16 * offset16)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      simp [Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32)]; omega
    simp [hmsb, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 64)]
  rw [hsh, hse, hptr_g]
  apply BitVec.eq_of_toNat_eq
  have hlt1 : 16 + 16 * offset16 < 2 ^ 64 := by omega
  have hlt2 : 16 * offset16 < 2 ^ 64 := by omega
  have hsub : (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * offset16)).toNat =
      2 ^ 64 - (16 + 16 * offset16) := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]; omega))]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]; omega
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, hsub]
  have hg := grpAddr.isLt
  have hmod : ((grpAddr.toNat + (16 + 16 * offset16)) % 2 ^ 64 + (2 ^ 64 - (16 + 16 * offset16))) % 2 ^ 64 =
      grpAddr.toNat := by
    by_cases hc : grpAddr.toNat + (16 + 16 * offset16) < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hc]
      have h1 : grpAddr.toNat + (16 + 16 * offset16) + (2 ^ 64 - (16 + 16 * offset16)) =
          grpAddr.toNat + 2 ^ 64 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hg]
    · have h1 : (grpAddr.toNat + (16 + 16 * offset16)) % 2 ^ 64 =
          grpAddr.toNat + (16 + 16 * offset16) - 2 ^ 64 := by omega
      rw [h1]
      have h2 : grpAddr.toNat + (16 + 16 * offset16) - 2 ^ 64 + (2 ^ 64 - (16 + 16 * offset16)) =
          grpAddr.toNat := by omega
      rw [h2, Nat.mod_eq_of_lt hg]
  exact hmod

/-- Steps block `8 -> 10` of `libcFreeV4Fn` (`group->meta->group == group`). -/
private theorem wp_libc_free_blk8_a
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {k : List Val → SepProp} {P : SepProp}
    (idx remSlack offset16 : Nat) (ptr : BitVec 64)
    (hcont :
      let x := ptr + (0xfffffffffffffff0#64 -
        BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4))
      let s := BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4)
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
        [.load .w64 0,
         .pure (.const .w64 16#64) [],
         .pure (.bin .add .w64) [1, 0],
         .load .w64 0,
         .pure (.cmp .eq .w64) [5, 0]]
        [.int .w64 x, .int .w64 x, .int .w64 (0xfffffffffffffff0#64 - s), .int .w64 s,
         .int .w64 0xfffffffffffffff0#64,
         .int .w32 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4),
         .int .w32 4#32,
         .int .w32 (BitVec.truncate 32 (BitVec.ofNat 64 offset16)),
         .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 offset16),
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 ptr] k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      libcFreeV4Fn.blocks[8].ops
      [.int .w64 (BitVec.ofNat 64 idx),
       .int .w64 (BitVec.ofNat 64 offset16),
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 ptr] k := by
  dsimp only [libcFreeV4Fn, List.getElem_cons_succ, List.getElem_cons_zero]
  v4_pure
  exact hcont

private theorem wp_libc_free_blk8
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    (g : Pure.GroupDesc) (idx remSlack offset16 : Nat) (ptr : BitVec 64) (F : SepProp)
    (hgrp_addr : ptr + (0xfffffffffffffff0#64 -
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16) <<< 4)) = g.groupAddr)
    (hcont10 :
      (groupMetaOnlySep g ∗ groupHdrOnlySep g ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 10
        [.int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 offset16),
         .int .w64 g.groupAddr,
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx)]) :
    (groupMetaOnlySep g ∗ groupHdrOnlySep g ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 8
      [.int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 offset16),
       .int .w64 (BitVec.ofNat 64 idx)] := by
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[8]) rfl ?_
  dsimp only [List.reverse, List.reverseAux]
  refine wp_libc_free_blk8_a idx remSlack offset16 ptr ?_
  dsimp only
  rw [hgrp_addr]
  obtain ⟨HdrRest, hhdr_split⟩ : ∃ R, groupHdrOnlySep g = (ptsToU64 g.groupAddr .full g.metaAddr ∗ R) := ⟨_, rfl⟩
  rw [hhdr_split]; unfold groupMetaOnlySep
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u64_erased (addr := g.groupAddr) (dq := .full) (v := g.metaAddr) rfl ?_)
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr + 16#64) (dq := .full) (v := g.groupAddr) rfl ?_)
  v4_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by simp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some, beq_self_eq_true]) ?_)
  refine wpBlockTerm_args_eq
    (args2 :=
      [.int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 offset16),
       .int .w64 g.groupAddr,
       .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 idx)])
    rfl ?_
  refine Entails.trans ?_ hcont10
  unfold groupMetaOnlySep; rw [hhdr_split]; sep_perm

private theorem wp_libc_free_getmeta_8_to_10
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {st : Pure.MallocngState} {gPos idx allocId req off : Nat} {ptr : BitVec 64} {F : SepProp}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hcont10 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      let offset16 := idx * (g.stride / 16) + off
      (groupMetaOnlySep g ∗ groupHdrOnlySep g ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 10
        [.int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 offset16),
         .int .w64 g.groupAddr,
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx)]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    let offset16 := idx * (g.stride / 16) + off
    (groupMetaOnlySep g ∗ groupHdrOnlySep g ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 8
      [.int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 offset16),
       .int .w64 (BitVec.ofNat 64 idx)] := by
  intro g remSlack offset16
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hptr_g : ptr = g.groupAddr + BitVec.ofNat 64 (16 + 16 * offset16) := by
    have hmul := hsf.offset16_mul16
    dsimp only [g, offset16] at hmul hptr ⊢
    rw [hptr]; unfold Pure.GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, hmul]
  exact wp_libc_free_blk8 g idx remSlack offset16 ptr F
    (free_groupAddr_from_offset16 g.groupAddr ptr offset16 hsf.offset16_le hptr_g) hcont10

/-- Steps block `10 -> 12` of `libcFreeV4Fn` (`idx ≤ lastIdx`). -/
private theorem wp_libc_free_getmeta_10_to_12
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {st : Pure.MallocngState} {gPos idx allocId req off : Nat} {ptr : BitVec 64} {F : SepProp}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hcont12 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      let offset16 := idx * (g.stride / 16) + off
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      (groupMetaOnlySep g ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 12
        [.int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 offset16),
         .int .w64 g.groupAddr,
         .int .w64 ((flags.extractLsb' 0 8).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 g.lastIdx),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx)]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    let offset16 := idx * (g.stride / 16) + off
    (groupMetaOnlySep g ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 10
      [.int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 offset16),
       .int .w64 g.groupAddr,
       .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 idx)] := by
  intro g remSlack offset16
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[10]) rfl ?_
  unfold groupMetaOnlySep
  rw [free_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags]
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u8_erased (addr := g.metaAddr + 32#64) (dq := .full) (v := flags.extractLsb' 0 8)
      (by
        dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, dite_true]) ?_)
  v4_pure
  have htr_idx : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have hsle : (BitVec.ofNat 32 idx).sle (BitVec.ofNat 32 g.lastIdx) = true :=
    bv32_sle_ofNat_true (by have := hsf.last_lt32; omega) (Nat.le_trans hsf.idx_le_act hsf.act_le_last)
  have hfl_last64 : BitVec.zeroExtend 64 (flags.extractLsb' 0 8) &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx :=
    free_packMetaFlags_lo8_and1f hsf.last_lt32
  have hfl_last32 : BitVec.zeroExtend 32 (flags.extractLsb' 0 8) &&& 0x1f#32 = BitVec.ofNat 32 g.lastIdx :=
    free_packMetaFlags_lo8_and1f_w32 hsf.last_lt32
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by
    dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [hfl_last32, htr_idx, hsle])
    (wpBlockTerm_args_eq (by
      conv =>
        lhs
        dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        rw [hfl_last64]
      try rfl) ?_))
  refine Entails.trans ?_ hcont12
  unfold groupMetaOnlySep
  rw [free_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags]
  dsimp only [flags]; sep_perm

/-- Steps blocks `12 -> 14 -> 16 -> 18 -> (19 -> 21 | 23) -> 25` of `libcFreeV4Fn`
    (masks, secret check, `sc` decode & offset range check). -/
private theorem wp_libc_free_getmeta_12_to_25 {pl : LinkPlacement}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {st : Pure.MallocngState} {gPos idx allocId req off : Nat} {ptr : BitVec 64} {F : SepProp}
    (hSymCtx : envCtx.symAddr lfSymMallocContext = pl.atomAddr malloc_contextAtom.id)
    (hSymSc : envCtx.symAddr lfSymSizeClasses = pl.atomAddr malloc_size_classesAtom.id)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hcont25 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      let offset16 := idx * (g.stride / 16) + off
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        groupMetaOnlySep g ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 25
        [.int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 offset16),
         .int .w64 g.groupAddr,
         .int .w64 ((flags.extractLsb' 0 8).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 (BitVec.ofNat 64 g.lastIdx),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx)]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    let offset16 := idx * (g.stride / 16) + off
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      groupMetaOnlySep g ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 12
      [.int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 offset16),
       .int .w64 g.groupAddr,
       .int .w64 ((flags.extractLsb' 0 8).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 g.lastIdx),
       .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 idx)] := by
  intro g remSlack offset16 flags
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hsc_lt64 : g.sc < 64 := by
    have : Pure.MMAP_SC = 63 := rfl
    rcases hsf.sc_cases with h | h <;> omega
  have htr_idx : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have hidx_mod32 : (BitVec.ofNat 32 idx).toNat % 32 = idx := by
    simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt hidx_lt32]
  -- Block 12 (`+0xac .. +0xb4`): load `availMask`, check `(availMask >>> idx) &&& 1 == 0`
  unfold groupMetaOnlySep
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[12]) rfl ?_
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u32_erased (addr := g.metaAddr + 24#64) (dq := .full) (v := g.availMask)
      (by simp [envGet]) ?_)
  v4_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by
    dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [htr_idx, hidx_mod32, free_lsr32_bit0_eq_zero hidx_lt32 hsf.avail_false]
    exact beq_self_eq_true _) ?_)
  dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 14 (`+0xc4 .. +0xcc`): load `freedMask`, check `(freedMask >>> idx) &&& 1 == 0`
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[14]) rfl ?_
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u32_erased (addr := g.metaAddr + 28#64) (dq := .full) (v := g.freedMask)
      (by simp [envGet]) ?_)
  v4_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by
    dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [htr_idx, hidx_mod32, free_lsr32_bit0_eq_zero hidx_lt32 hsf.freed_false]
    exact beq_self_eq_true _) ?_)
  dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 16 (`+0xdc .. +0xf0`): load `meta_area.check` and `ctx.secret`, check equal
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[16]) rfl ?_
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  obtain ⟨maPos, hmaPos, hma_get⟩ := List.mem_iff_getElem.mp hma_mem
  have ⟨_, hma_al, _, hma_va, hma_cs⟩ := (mallocngStateInv_group_props hinv).2.1 ma hma_mem
  have hma_mask : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    have hva : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
    have hdk : 24 + 40 * k < 4096 := by have : Pure.META_AREA_NSLOTS = 101 := rfl; omega
    dsimp only [g]; rw [hmeta_eq]
    exact free_page_and_of_lt4096 hma_al (by omega) hdk
  rw [sepList_extract (metaAreaSep st.secret) st.metaAreas maPos hmaPos, hma_get]
  obtain ⟨MaRest, hma_split⟩ : ∃ R, metaAreaSep st.secret ma = (ptsToU64 ma.base .full st.secret ∗ R) := ⟨_, rfl⟩
  obtain ⟨CtxRest, hctx_split⟩ :
      ∃ R, mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
        (ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗ R) := ⟨_, rfl⟩
  rw [hma_split, hctx_split]
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u64_erased (addr := pl.atomAddr malloc_contextAtom.id) (dq := .full) (v := st.secret)
      (by
        dsimp only [lfSymMallocContext] at hSymCtx
        simp [envGet, hSymCtx, free_page_lo12_add]) ?_)
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u64_erased (addr := ma.base) (dq := .full) (v := st.secret)
      (by simp [envGet, hma_mask]) ?_)
  v4_pure
  refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_)
  dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Reassemble `mallocCtxSep` and `metaAreaSep` before Block 18
  refine Entails.trans
    (show _ ⊢ ptsToU64 (g.metaAddr + 32#64) .full flags ∗
        ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
        ptsToU64 g.metaAddr .full g.prevMeta ∗
        ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        RODataAtomLoaded malloc_size_classesAtom pl ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗ F by
      rw [sepList_extract (metaAreaSep st.secret) st.metaAreas maPos hmaPos, hma_get,
        hma_split, hctx_split]
      dsimp only [flags]; sep_perm) ?_
  -- Block 18 (`+0x100 .. +0x10c`): load `u16` at `meta + 32`, extract `sc`, branch `sc > 47`
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[18]) rfl ?_
  rw [free_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u16_erased (addr := g.metaAddr + 32#64) (dq := .full) (v := flags.extractLsb' 0 16)
      (by simp [envGet]) ?_)
  v4_pure
  have htr_sc : BitVec.truncate 32 (BitVec.ofNat 64 g.sc) = BitVec.ofNat 32 g.sc := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  -- Restore `groupMetaOnlySep g`
  refine Entails.trans
    (show _ ⊢ RODataAtomLoaded malloc_size_classesAtom pl ∗
        groupMetaOnlySep g ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗ F by
      unfold groupMetaOnlySep
      rw [free_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]; dsimp only [flags]; sep_perm) ?_
  have hfl_sc : (BitVec.zeroExtend 64 (flags.extractLsb' 0 16) >>> 6) &&& 0x3f#64 = BitVec.ofNat 64 g.sc :=
    free_packMetaFlags_lo16_ubfx6 hsc_lt64
  rcases hsf.sc_cases with hsc48 | hsc63
  · -- `sc < 48`: `sc > 47` is false -> Block 19 -> Block 21 -> Block 25
    have hgt_f : BitVec.ult 0x2f#32 (BitVec.ofNat 32 g.sc) = false := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 32)]; omega
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by simp [envGet, Val.asBool, hfl_sc, htr_sc, hgt_f])
      (wpBlockTerm_args_eq (by
        conv =>
          lhs
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          rw [hfl_sc]
        try rfl) ?_))
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[19]) rfl ?_
    obtain ⟨u, hu_eq⟩ : ∃ u, Pure.sizeClassUnits g.sc = u := ⟨_, rfl⟩
    have hu_bnds := hu_eq ▸ free_sizeClassUnits_bounds hsc48
    have hidx_u_lt : idx * u < 2 ^ 32 := by
      have := Nat.mul_le_mul (Nat.le_of_lt hidx_lt32) hu_bnds.2; omega
    have hsc_u16 : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        RODataAtomLoaded malloc_size_classesAtom pl ∗
          ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * g.sc))
            .discarded (BitVec.ofNat 16 u) :=
      Entails.trans (by sep_frame : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        RODataAtomLoaded malloc_size_classesAtom pl ∗ RODataAtomLoaded malloc_size_classesAtom pl)
        (sepConj_mono Entails.rfl (hu_eq ▸ roData_sizeClass_u16 hsc48))
    refine Entails.trans (sepConj_mono_left _ hsc_u16) ?_
    v4_pure
    refine Entails.trans (by sep_perm)
      (ShallowHelpers.wpOps_load_u16_erased
        (addr := pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * g.sc))
        (dq := .discarded) (v := BitVec.ofNat 16 u)
        (by
          dsimp only [lfSymSizeClasses] at hSymSc
          simp [envGet, hSymSc, free_sxtw32_lsl1_ofNat hsc48]) ?_)
    v4_pure
    have hmul_eq : BitVec.truncate 32 (BitVec.ofNat 64 idx) *
        BitVec.zeroExtend 32 (BitVec.ofNat 16 u) = BitVec.ofNat 32 (idx * u) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.zeroExtend,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : u < 2 ^ 16),
        Nat.mod_eq_of_lt (by omega : u < 2 ^ 32),
        Nat.mod_eq_of_lt hidx_u_lt]
    have htr_off : BitVec.truncate 32 (BitVec.ofNat 64 offset16) = BitVec.ofNat 32 offset16 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    have hsc_bnds := hsf.sc48_offset_bounds (hinv.single_mmap_sc_ge28 g hg_mem) hsc48
    have hoff_ge : idx * u ≤ offset16 := by
      dsimp only [offset16]; rw [← hu_eq]; exact hsc_bnds.1
    have hoff_lt : offset16 < idx * u + u := by
      dsimp only [offset16]; rw [← hu_eq]; have := hsc_bnds.2; rw [Nat.succ_mul] at this; exact this
    have hsge : (BitVec.ofNat 32 (idx * u)).sle (BitVec.ofNat 32 offset16) = true :=
      bv32_sle_ofNat_true (by have := hsf.offset16_le; omega) hoff_ge
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by
      dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      rw [hmul_eq, htr_off, hsge])
      (wpBlockTerm_args_eq (by
        conv =>
          lhs
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          rw [hmul_eq]
        try rfl) ?_))
    -- Block 21 (`+0x134 .. +0x13c`): `offset16 < u + idx * u` -> Block 25
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[21]) rfl ?_
    v4_pure
    have hadd_lt31 : u + idx * u < 2 ^ 31 := by
      have := Nat.mul_le_mul (Nat.le_of_lt hidx_lt32) hu_bnds.2
      have := hu_bnds.2; omega
    have hadd_eq : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 u)) +
        BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (idx * u))) =
        BitVec.ofNat 32 (u + idx * u) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.zeroExtend,
        Nat.mod_eq_of_lt (by omega : u < 2 ^ 16),
        Nat.mod_eq_of_lt hidx_u_lt,
        Nat.mod_eq_of_lt (by omega : u + idx * u < 2 ^ 32)]
    have hslt : (BitVec.ofNat 32 offset16).slt (BitVec.ofNat 32 (u + idx * u)) = true :=
      bv32_slt_ofNat_true hadd_lt31 (by omega)
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by
      dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      rw [htr_off, hadd_eq, hslt]) ?_)
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    exact Entails.trans (by sep_frame) hcont25
  · -- `sc = 63`: `sc > 47` is true -> Block 23 -> Block 25
    have h63 : g.sc = 63 := hsc63
    have hgt_t : BitVec.ult 0x2f#32 (BitVec.ofNat 32 g.sc) = true := by rw [h63]; decide
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp [envGet, Val.asBool, hfl_sc, htr_sc, hgt_t])
      (wpBlockTerm_args_eq (by
        conv =>
          lhs
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          rw [hfl_sc]
        try rfl) ?_))
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[23]) rfl ?_
    v4_pure
    have hfc0 : BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 16)) &&& 0xfc0#32 = 0xfc0#32 := by
      dsimp only [flags]; rw [h63]; exact free_packMetaFlags_lo16_and_fc0_w32
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by
      dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      rw [hfc0]; exact beq_self_eq_true _) ?_)
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    exact hcont25

/-- Steps blocks `25 -> (55 | 26 -> 54 -> (56 | 55)) -> 56` (`get_stride(g)`). -/
private theorem wp_libc_free_stride_25_to_56 {pl : LinkPlacement}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {st : Pure.MallocngState} {gPos idx allocId req off : Nat} {ptr : BitVec 64} {F : SepProp}
    (hSymSc : envCtx.symAddr lfSymSizeClasses = pl.atomAddr malloc_size_classesAtom.id)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hcont56 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ groupMetaOnlySep g ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 56
        [.int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 (BitVec.ofNat 64 g.stride),
         .int .w64 g.groupAddr,
         .int .w64 (BitVec.ofNat 64 g.lastIdx),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx)]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    let offset16 := idx * (g.stride / 16) + off
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    (RODataAtomLoaded malloc_size_classesAtom pl ∗ groupMetaOnlySep g ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 25
      [.int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 offset16),
       .int .w64 g.groupAddr,
       .int .w64 ((flags.extractLsb' 0 8).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 g.sc),
       .int .w64 (BitVec.ofNat 64 g.lastIdx),
       .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 idx)] := by
  intro g remSlack offset16 flags
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hmp_lt52 : g.mapPages < 2 ^ 52 := by
    by_cases hmp : 0 < g.mapPages
    · have := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp).2.2.2.2; omega
    · omega
  -- Helper for Block 55 (`+0x310`: load `sizeClassStride g.sc`)
  have hblk55 : g.sc < 48 → g.stride = Pure.sizeClassStride g.sc →
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ groupMetaOnlySep g ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 55
        [.int .w64 ptr,
         .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
         .int .w64 g.groupAddr,
         .int .w64 (BitVec.ofNat 64 g.sc),
         .int .w64 (BitVec.ofNat 64 g.lastIdx),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx)] := by
    intro hsc48 hstr_eq
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[55]) rfl ?_
    have hsc_u16 : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        RODataAtomLoaded malloc_size_classesAtom pl ∗
          ptsToU16 (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * g.sc))
            .discarded (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)) :=
      Entails.trans (by sep_frame : RODataAtomLoaded malloc_size_classesAtom pl ⊢
        RODataAtomLoaded malloc_size_classesAtom pl ∗ RODataAtomLoaded malloc_size_classesAtom pl)
        (sepConj_mono Entails.rfl (roData_sizeClass_u16 hsc48))
    refine Entails.trans (sepConj_mono_left _ hsc_u16) ?_
    v4_pure
    refine Entails.trans (by sep_perm)
      (ShallowHelpers.wpOps_load_u16_erased
        (addr := pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * g.sc))
        (dq := .discarded) (v := BitVec.ofNat 16 (Pure.sizeClassUnits g.sc))
        (by
          dsimp only [lfSymSizeClasses] at hSymSc
          simp [envGet, hSymSc, free_sxtw32_lsl1_ofNat hsc48]) ?_)
    v4_pure
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_br_erased (A := arm64V4Arch) (wpBlockTerm_args_eq
      (by
        conv =>
          lhs
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          rw [free_sizeClassStride_shl4 hsc48, ← hstr_eq]
        try rfl) ?_))
    exact Entails.trans (by sep_frame) hcont56
  -- Block 25 (`+0x164`): load `flags`, test `(flags &&& ~0xfff) == 0`
  have hfl_hi52 : flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (g.mapPages * 4096) :=
    free_packMetaFlags_and_hi52 hmp_lt52
  have hfl_last64 : BitVec.zeroExtend 64 (flags.extractLsb' 0 8) &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx :=
    free_packMetaFlags_lo8_and1f hsf.last_lt32
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[25]) rfl ?_
  unfold groupMetaOnlySep
  v4_pure
  refine Entails.trans (by sep_perm)
    (ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr + 32#64) (dq := .full) (v := flags)
      (by simp [envGet]) ?_)
  v4_pure
  refine Entails.trans
    (show _ ⊢ RODataAtomLoaded malloc_size_classesAtom pl ∗ groupMetaOnlySep g ∗ F by
      unfold groupMetaOnlySep; sep_perm) ?_
  by_cases hmp0 : g.mapPages = 0
  · refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp [envGet, Val.asBool, hfl_hi52, hmp0]) ?_)
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    have hsc48 : g.sc < 48 := by
      rcases hsf.sc_cases with h | h
      · exact h
      · have := (hgw.2.2.2.2.2.2.2.2.2.1 h).2.1; omega
    exact hblk55 hsc48 (Pure.groupStride_multi_slot hsc48 (Or.inr hmp0))
  · have hmp_pos : 0 < g.mapPages := Nat.pos_of_ne_zero hmp0
    have hmp_va := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.2.2
    have hnz : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = false := by
      apply beq_false_of_ne; intro hz
      have htn := congrArg BitVec.toNat hz
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)] at htn
      omega
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by simp [envGet, Val.asBool, hfl_hi52, hnz]) ?_)
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    -- Block 26 (`+0x170`): check `((mapPages * 4096) >>> 4) - 1 ≥ offset16` -> Block 54
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[26]) rfl ?_
    v4_pure
    have hoff_mp : offset16 ≤ g.mapPages * 256 - 1 := hsf.mp_offset_bound hmp_pos
    have hlsr_mp : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) - 1#64 =
        BitVec.ofNat 64 (g.mapPages * 256 - 1) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : BitVec.ofNat 64 (g.mapPages * 4096) >>> 4 = BitVec.ofNat 64 (g.mapPages * 256) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega
      rw [h1, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega))]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]
    have hsxtw_off : (BitVec.ofNat 32 offset16).signExtend 64 = BitVec.ofNat 64 offset16 := by
      have := hsf.offset16_le
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
      have hmsb : (BitVec.ofNat 32 offset16).msb = false := by
        rw [BitVec.msb_eq_false_iff_two_mul_lt]
        simp [Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32)]; omega
      simp [hmsb, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]
    have huge_t : BitVec.ule (BitVec.ofNat 64 offset16) (BitVec.ofNat 64 (g.mapPages * 256 - 1)) = true := by
      have := hsf.offset16_le
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64), hoff_mp]
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp [envGet, Val.asBool, hfl_hi52, hlsr_mp, hsxtw_off, huge_t])
      (wpBlockTerm_args_eq (by
        conv =>
          lhs
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          rw [hfl_hi52]
        try rfl) ?_))
    -- Block 54 (`+0x304`): `stride = mapPages * 4096 - 16`, branch `lastIdx == 0`
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[54]) rfl ?_
    v4_pure
    have hsub16 : BitVec.ofNat 64 (g.mapPages * 4096) - 16#64 = BitVec.ofNat 64 (g.mapPages * 4096 - 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)]; omega))]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64)]
    by_cases hl0 : g.lastIdx = 0
    · have hstr_mp : g.stride = g.mapPages * 4096 - 16 := by
        unfold Pure.GroupDesc.stride Pure.groupStride; simp [hl0, hmp_pos]
      refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch)
        (by simp [envGet, Val.asBool, hfl_last64, hl0])
        (wpBlockTerm_args_eq (by
          conv =>
            lhs
            dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]
            rw [hsub16, ← hstr_mp]
          try rfl) ?_))
      exact hcont56
    · have hnz_l : (BitVec.ofNat 64 g.lastIdx == 0#64) = false := by
        apply beq_false_of_ne; intro hz
        have htn := congrArg BitVec.toNat hz
        have := hsf.last_lt32
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)] at htn
        exact hl0 htn
      refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_false_erased (A := arm64V4Arch)
        (by simp [envGet, Val.asBool, hfl_last64, hnz_l]) ?_)
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      have hsc48 : g.sc < 48 := by
        rcases hsf.sc_cases with h | h
        · exact h
        · have := (hgw.2.2.2.2.2.2.2.2.2.1 h).1; omega
      exact hblk55 hsc48 (Pure.groupStride_multi_slot hsc48 (Or.inl hl0))

/-- Steps blocks `56 -> (32 | 57 -> 28 -> 30 -> 32) -> 34 -> 36 -> 38` (IB slack decode
    and `[p + req] == 0` / `[slotEnd] == 0` canary verification). -/
private theorem wp_libc_free_canaries_56_to_38 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {st : Pure.MallocngState} {gPos idx allocId req off : Nat} {ptr : BitVec 64} {F : SepProp}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hcont38 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      (activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 38
        [.int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 g.lastIdx),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx)]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    (activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 56
      [.int .w64 ptr,
       .int .w64 ((Pure.ibHdrByte idx remSlack).zeroExtend 64),
       .int .w64 (BitVec.ofNat 64 g.stride),
       .int .w64 g.groupAddr,
       .int .w64 (BitVec.ofNat 64 g.lastIdx),
       .int .w64 g.metaAddr,
       .int .w64 (BitVec.ofNat 64 idx)] := by
  intro g remSlack
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hrem_lt : remSlack < 2 ^ 31 := hsf.remSlack_lt_2p31 (hinv.stride_lt_2pow31 g hg_mem)
  let maxReq := (g.stride - 4) - 16 * off
  have hfit := hsf.fit_stride
  have hmax_eq : maxReq = req + remSlack := by omega
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hva_end := hsf.va_end_le
  have hcnt_pos : idx + 1 ≤ g.lastIdx + 1 := by
    have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ hcnt_pos
  have hidx_mul : idx * g.stride + g.stride = (idx + 1) * g.stride := (Nat.succ_mul idx g.stride).symm
  let slotAddr := g.slotAddr idx
  let slotEnd := g.slotEndAddr idx
  let pEnd := ptr + BitVec.ofNat 64 req
  let endOff := idx * g.stride + (g.stride - 4)
  have hslotEnd_g : slotEnd = g.groupAddr + BitVec.ofNat 64 (12 + (idx + 1) * g.stride) := rfl
  have hslotEnd_eq : slotEnd = slotAddr + BitVec.ofNat 64 (g.stride - 4) := by
    rw [hslotEnd_g]; unfold slotAddr Pure.GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hslotEnd_x5x3 : (g.groupAddr + 16#64) + BitVec.ofNat 64 endOff = slotEnd := by
    rw [hslotEnd_g, BitVec.add_assoc]; congr 1
    change BitVec.ofNat 64 16 + BitVec.ofNat 64 endOff = _
    rw [← BitVec.ofNat_add]; congr 1; omega
  have hpEnd_add_rem : pEnd + BitVec.ofNat 64 remSlack = slotEnd := by
    rw [show pEnd = ptr + BitVec.ofNat 64 req from rfl, hptr,
      BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      hslotEnd_eq]; dsimp only [slotAddr, remSlack, g] at *; congr 2; omega
  -- Join point at Block 32 (`+0x1bc`): check `slotEnd - ptr ≥ remSlack`, `[pEnd] == 0`, `[slotEnd] == 0`
  have hjoin32 :
      (activeSlotSuffixSep pEnd slotEnd remSlack ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 32
        [.int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 remSlack),
         .int .w64 (BitVec.ofNat 64 endOff),
         .int .w64 slotEnd,
         .int .w64 (g.groupAddr + 16#64),
         .int .w64 (BitVec.ofNat 64 g.lastIdx),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx)] := by
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[32]) rfl ?_
    v4_pure
    have hsub_max : slotEnd - ptr = BitVec.ofNat 64 maxReq := by
      rw [← hpEnd_add_rem]; dsimp only [pEnd]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hmax_eq]; bv_omega
    have huge_max : BitVec.ule (BitVec.ofNat 64 remSlack) (BitVec.ofNat 64 maxReq) = true := by
      simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 64)]; omega
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp [envGet, Val.asBool, hsub_max, huge_max]) ?_)
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    -- Block 34 (`+0x1d4`): load `[pEnd]` (byte 0) -> Block 36 (`+0x1ec`): load `[slotEnd]` (byte 0) -> Block 38
    have hsub_pEnd : slotEnd - BitVec.ofNat 64 remSlack = pEnd := by
      rw [← hpEnd_add_rem, BitVec.add_sub_cancel]
    obtain ⟨CanRest, hcan⟩ := slotEndCanary_extract (vg := vg) hinv hgPos hidx
    change (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) = (ptsToU8 slotEnd .full 0#8 ∗ CanRest) at hcan
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[34]) rfl ?_
    by_cases hr0 : remSlack = 0
    · have hpEnd_eq : pEnd = slotEnd := by have h := hpEnd_add_rem; rw [hr0] at h; simpa using h
      refine Entails.trans
        (show _ ⊢ ptsToU8 pEnd .full 0#8 ∗ (CanRest ∗ activeSlotSuffixSep pEnd slotEnd remSlack ∗ F) by
          rw [hpEnd_eq]
          refine Entails.trans (show _ ⊢
              (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
                sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ∗
              (activeSlotSuffixSep slotEnd slotEnd remSlack ∗ F) by sep_perm) ?_
          rw [hcan]; sep_perm) ?_
      v4_pure
      refine ShallowHelpers.wpOps_load_u8_erased (addr := pEnd) (dq := .full) (v := 0#8) (by simp [envGet, hsub_pEnd]) ?_
      v4_pure
      refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_)
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[36]) rfl ?_
      v4_pure
      refine ShallowHelpers.wpOps_load_u8_erased (addr := pEnd) (dq := .full) (v := 0#8)
        (by simp [envGet, hslotEnd_x5x3, hpEnd_eq]) ?_
      v4_pure
      refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_)
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      refine Entails.trans ?_ hcont38
      have hback : (ptsToU8 slotEnd .full 0#8 ∗ CanRest) =
          (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
            sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) := hcan.symm
      refine Entails.trans
        (show _ ⊢ (ptsToU8 slotEnd .full 0#8 ∗ CanRest) ∗ activeSlotSuffixSep pEnd slotEnd remSlack ∗ F by
          rw [← hpEnd_eq]; sep_perm)
        (by rw [hback]; sep_perm)
    · obtain ⟨SufRest, hsuf⟩ := activeSlotSuffixSep_first_byte_zero pEnd slotEnd
        (Nat.pos_of_ne_zero hr0) hpEnd_add_rem
      change activeSlotSuffixSep pEnd slotEnd remSlack = (ptsToU8 pEnd .full 0#8 ∗ SufRest) at hsuf
      refine Entails.trans
        (show _ ⊢ ptsToU8 pEnd .full 0#8 ∗ ptsToU8 slotEnd .full 0#8 ∗ SufRest ∗ CanRest ∗ F by
          refine Entails.trans (show _ ⊢
              activeSlotSuffixSep pEnd slotEnd remSlack ∗
              (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
                sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ∗ F by sep_perm) ?_
          rw [hsuf, hcan]; sep_perm) ?_
      v4_pure
      refine ShallowHelpers.wpOps_load_u8_erased (addr := pEnd) (dq := .full) (v := 0#8) (by simp [envGet, hsub_pEnd]) ?_
      v4_pure
      refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_)
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[36]) rfl ?_
      v4_pure
      refine Entails.trans (by sep_perm)
        (ShallowHelpers.wpOps_load_u8_erased (addr := slotEnd) (dq := .full) (v := 0#8)
          (by simp [envGet, hslotEnd_x5x3]) ?_)
      v4_pure
      refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_)
      dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      refine Entails.trans ?_ hcont38
      have hback1 : (ptsToU8 pEnd .full 0#8 ∗ SufRest) = activeSlotSuffixSep pEnd slotEnd remSlack := hsuf.symm
      have hback2 : (ptsToU8 slotEnd .full 0#8 ∗ CanRest) =
          (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
            sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) := hcan.symm
      refine Entails.trans
        (show _ ⊢ (ptsToU8 pEnd .full 0#8 ∗ SufRest) ∗ (ptsToU8 slotEnd .full 0#8 ∗ CanRest) ∗ F by sep_perm)
        (by rw [hback1, hback2]; sep_perm)
  -- Block 56 (`+0x320 .. +0x340`): compute `endOff`, `slotEnd`, `tag = ibHdrByte >>> 5`, branch `ibHdrByte ≤ 0x9f`
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[56]) rfl ?_
  v4_pure
  have hand_idx : BitVec.ofNat 64 idx &&& 0xff#64 = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq
    change (idx % 2 ^ 64 &&& (2 ^ 8 - 1)) = idx % 2 ^ 64
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 8)]
  have hstr_sub4 : BitVec.ofNat 64 g.stride - 4#64 = BitVec.ofNat 64 (g.stride - 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.stride < 2 ^ 64)]; omega))]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.stride - 4 < 2 ^ 64)]
  have hmadd_endOff :
      BitVec.ofNat 64 (g.stride - 4) + BitVec.ofNat 64 idx * BitVec.ofNat 64 g.stride =
        BitVec.ofNat 64 endOff := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, endOff,
      Nat.mod_eq_of_lt (by omega : g.stride - 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.stride - 4 + idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx * g.stride + (g.stride - 4) < 2 ^ 64)]; omega
  have htag_le5 : Pure.ibHdrTag5 remSlack ≤ 5 := by
    unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
  have htn_ib := ibHdrByte_toNat_eq_free (remSlack := remSlack) hidx_lt32
  have htag_w32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack)) >>> 5 =
      BitVec.ofNat 32 (Pure.ibHdrTag5 remSlack) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, htn_ib,
      Nat.mod_eq_of_lt (by omega : idx + 32 * Pure.ibHdrTag5 remSlack < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : Pure.ibHdrTag5 remSlack < 2 ^ 32)]; omega
  have htag_w64 : (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack) >>> 5) &&& 7#64 =
      BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, htn_ib,
      Nat.mod_eq_of_lt (by omega : idx + 32 * Pure.ibHdrTag5 remSlack < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : Pure.ibHdrTag5 remSlack < 2 ^ 64)]
    change ((idx + 32 * Pure.ibHdrTag5 remSlack) / 32) &&& (2 ^ 3 - 1) = Pure.ibHdrTag5 remSlack
    rw [show (idx + 32 * Pure.ibHdrTag5 remSlack) / 32 = Pure.ibHdrTag5 remSlack by omega,
      Nat.and_two_pow_sub_one_eq_mod]; omega
  by_cases hrem4 : remSlack ≤ 4
  · have htag_eq : Pure.ibHdrTag5 remSlack = remSlack := by
      unfold Pure.ibHdrTag5; split <;> (try split) <;> simp_all <;> omega
    have hule_t : BitVec.ule (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack))) 0x9f#32 = true := by
      simp [BitVec.ule, BitVec.truncate, BitVec.zeroExtend, htn_ib, htag_eq,
        Nat.mod_eq_of_lt (by omega : idx + 32 * remSlack < 2 ^ 32)]; omega
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hule_t)
      (wpBlockTerm_args_eq (by
        conv =>
          lhs
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          rw [hand_idx, hstr_sub4, hmadd_endOff, hslotEnd_x5x3, htag_w64, htag_eq]
        try rfl) ?_))
    exact hjoin32
  · have hge5 : 5 ≤ remSlack := by omega
    have htag5 : Pure.ibHdrTag5 remSlack = 5 := by
      unfold Pure.ibHdrTag5; simp [beq_false_of_ne (by omega : remSlack ≠ 0), hrem4]
    have hule_f : BitVec.ule (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack))) 0x9f#32 = false := by
      simp [BitVec.ule, BitVec.truncate, BitVec.zeroExtend, htn_ib, htag5,
        Nat.mod_eq_of_lt (by omega : idx + 32 * 5 < 2 ^ 32)]
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_false_erased (A := arm64V4Arch)
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hule_f)
      (wpBlockTerm_args_eq (by
        conv =>
          lhs
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          rw [hand_idx, hstr_sub4, hmadd_endOff, hslotEnd_x5x3, htag_w32, htag5]
        try rfl) ?_))
    -- Block 57 (`+0x344`): `tag == 5` -> Block 28
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[57]) rfl ?_
    v4_pure
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_)
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    -- Block 28 (`+0x190`): load `u32` at `slotEnd - 4` (`remSlack > 4`) -> Block 30 (`+0x1a8`): load `u8` at `slotEnd - 5` (`0#8`) -> Block 32
    obtain ⟨MidSuf, hsuf5⟩ := activeSlotSuffix_ge5_split_free pEnd slotEnd hge5
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[28]) rfl ?_
    rw [hsuf5]
    v4_pure
    refine Entails.trans (by sep_perm)
      (ShallowHelpers.wpOps_load_u32_erased (addr := slotEnd - 4#64) (dq := .full) (v := BitVec.ofNat 32 remSlack)
        (by simp [envGet]; bv_omega) ?_)
    v4_pure
    have hze_rem : BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack) = BitVec.ofNat 64 remSlack := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]
    have hugt4 : BitVec.ult 4#64 (BitVec.ofNat 64 remSlack) = true := by
      simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]; omega
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch)
      (by simp [envGet, Val.asBool, hze_rem, hugt4])
      (wpBlockTerm_args_eq (by
        conv =>
          lhs
          dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          rw [hze_rem]
        try rfl) ?_))
    refine wpBlockTerm_enter_erased (A := arm64V4Arch) (blk := libcFreeV4Fn.blocks[30]) rfl ?_
    v4_pure
    refine Entails.trans (by sep_perm)
      (ShallowHelpers.wpOps_load_u8_erased (addr := slotEnd - 5#64) (dq := .full) (v := 0#8)
        (by simp [envGet]; bv_omega) ?_)
    v4_pure
    refine wpOps_nil_erased (A := arm64V4Arch) (wpTerm_condBr_true_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_)
    dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    refine Entails.trans ?_ hjoin32
    rw [hsuf5]; sep_perm

/-- Combined ProofLib V4 validation proof for `__libc_free(ptr)` (`ptr ≠ 0#64`): steps from
    entry block `0` through `get_meta`, `get_stride`, and IB canary checks to block `38` (`+0x200`). -/
theorem wp_libc_free_validate_0_to_38 {vg : VaGranularity} {pl : LinkPlacement}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {st : Pure.MallocngState} {gPos idx allocId req off : Nat} {ptr : BitVec 64} {F : SepProp}
    (hSymCtx : envCtx.symAddr lfSymMallocContext = pl.atomAddr malloc_contextAtom.id)
    (hSymSc : envCtx.symAddr lfSymSizeClasses = pl.atomAddr malloc_size_classesAtom.id)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hcont38 :
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      let offset16 := idx * (g.stride / 16) + off
      (RODataAtomLoaded malloc_size_classesAtom pl ∗
        ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
        groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit 38
        [.int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 g.lastIdx),
         .int .w64 g.metaAddr,
         .int .w64 (BitVec.ofNat 64 idx)]) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    let offset16 := idx * (g.stride / 16) + off
    (RODataAtomLoaded malloc_size_classesAtom pl ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
      groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
      sepList (metaAreaSep st.secret) st.metaAreas ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg libcFreeV4Fn ab post tailPost onExit
      0 [.int .w64 ptr] := by
  intro g remSlack offset16
  refine Entails.trans (by sep_perm)
    (wp_libc_free_getmeta_0_to_8 hinv hgPos hidx hsl hptr_nz hptr_al ?_)
  refine Entails.trans (by sep_perm)
    (wp_libc_free_getmeta_8_to_10 hinv hgPos hidx hsl hptr ?_)
  refine Entails.trans (by sep_perm)
    (wp_libc_free_getmeta_10_to_12 hinv hgPos hidx hsl ?_)
  refine Entails.trans (by sep_perm)
    (wp_libc_free_getmeta_12_to_25 hSymCtx hSymSc hinv hgPos hidx hsl ?_)
  refine Entails.trans (by sep_perm)
    (wp_libc_free_stride_25_to_56 hSymSc hinv hgPos hidx hsl ?_)
  refine Entails.trans (by sep_perm)
    (wp_libc_free_canaries_56_to_38 (vg := vg) hinv hgPos hidx hsl hptr ?_)
  exact Entails.trans (by sep_perm) hcont38

end

end VerifiedLibraries.Mallocng

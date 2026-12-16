/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedUnlink
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-! # Nested-Group Collapse Base Helpers & `get_meta` Prefix (`+0x304 .. +0x390`) -/

public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust ProofLib.V4 ProofLib.Arm64.V4

/-! ## 1. Stack Requirement & Pure Parent-Slot / Bitfield Lemmas -/

/-- Worst-case stack bytes required by `nontrivial_free` starting from size class `sc`:
    at most `49` frames of `32` bytes (`1568` bytes total) since every nested recursion
    strictly increases `sc` within `0 .. 47`. -/
@[expose] def nontrivialFreeStackNeed (sc : Nat) : Nat :=
  if sc < 48 then (49 - sc) * 32 else 32

theorem nontrivialFreeStackNeed_le_1568 (sc : Nat) :
    nontrivialFreeStackNeed sc ≤ 1568 := by
  unfold nontrivialFreeStackNeed
  split <;> omega

theorem nontrivialFreeStackNeed_parent {sc psc stackRem : Nat}
    (hlt : sc < psc) (hpsc48 : psc < 48)
    (hneed : nontrivialFreeStackNeed sc ≤ stackRem + 32) :
    32 ≤ stackRem ∧ nontrivialFreeStackNeed psc ≤ stackRem := by
  have hsc48 : sc < 48 := Nat.lt_trans hlt hpsc48
  unfold nontrivialFreeStackNeed at hneed ⊢
  simp only [hsc48, hpsc48, ↓reduceIte] at hneed ⊢
  omega

theorem getLsbD_ofNat_false_nf {w x i : Nat} (hx : x < 2 ^ i) :
    (BitVec.ofNat w x).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_lt_two_pow hx]
  · simp [hi]

theorem packMetaFlags_lo8_and1f_nf {lastIdx : Nat} (freeable : Bool) (sc mapPages : Nat)
    (hlast : lastIdx < 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 8 (Pure.packMetaFlags lastIdx freeable sc mapPages)) &&& 133143986207#64)) =
      BitVec.ofNat 64 lastIdx := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hlast]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi,
    decide_true, Bool.true_and]
  by_cases hi5 : i < 5
  · have h31 : (133143986207#64 : BitVec 64).getLsbD i = true := by revert hi5; decide +revert
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable <;> (revert hi5; decide +revert)
    simp only [show i < 32 by omega, show i < 8 by omega, hi, h31, hfr, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show i < 6 by omega, show i < 12 by omega, decide_true,
      Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.or_false]
  · have hp5 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)
    have hli := getLsbD_ofNat_false_nf (w := 64) (Nat.lt_of_lt_of_le (show lastIdx < 2 ^ 5 by omega) hp5)
    by_cases hi32 : i < 32
    · have h31 : (133143986207#64 : BitVec 64).getLsbD i = false :=
        (by decide : ∀ k : Fin 32, ¬(k.val < 5) → (133143986207#64 : BitVec 64).getLsbD k.val = false) ⟨i, hi32⟩ hi5
      simp only [hi32, decide_true, h31, hli, Bool.and_false]
    · simp only [hi32, decide_false, Bool.false_and, hli]

theorem packMetaFlags_lo8_and1f_w32 {lastIdx : Nat} (freeable : Bool) (sc mapPages : Nat)
    (hlast : lastIdx < 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 (Pure.packMetaFlags lastIdx freeable sc mapPages))) &&& 0x1f#32) =
      BitVec.ofNat 64 lastIdx := by
  have h := packMetaFlags_lo8_and1f_nf (lastIdx := lastIdx) freeable sc mapPages hlast
  rw [← h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi,
    decide_true, Bool.true_and]
  by_cases hi32 : i < 32
  · have hmask : (0x1f#32 : BitVec 32).getLsbD i = (133143986207#64 : BitVec 64).getLsbD i :=
      (by decide : ∀ k : Fin 32, (0x1f#32 : BitVec 32).getLsbD k.val = (133143986207#64 : BitVec 64).getLsbD k.val) ⟨i, hi32⟩
    simp only [hi32, decide_true, Bool.true_and, hmask]
  · simp only [hi32, decide_false, Bool.false_and]

theorem packMetaFlags_lo16_ubfx6_nf (lastIdx : Nat) (freeable : Bool) {sc : Nat} (mapPages : Nat)
    (hsc : sc < 64) :
    ((BitVec.zeroExtend 64 (BitVec.truncate 16 (Pure.packMetaFlags lastIdx freeable sc mapPages))) >>> 6) &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) = BitVec.ofNat 64 sc := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hsc]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.truncate]
  by_cases hi6 : i < 6
  · have h63 : (BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)).getLsbD i = true := by revert hi6; decide +revert
    have hp5 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ 6 + i by omega)
    have hp6 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ 6 + i by omega)
    have hli := getLsbD_ofNat_false_nf (w := 64) (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) hp5)
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD (6 + i) = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_nf (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) hp6)
    simp only [show 6 + i < 64 by omega, show 6 + i < 16 by omega, h63, hli, hfr, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show ¬(6 + i < 6) by omega, show 6 + i < 12 by omega, show 6 + i - 6 = i by omega,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.false_or, Bool.or_false]
  · have hp6 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ i by omega)
    have h63 := getLsbD_ofNat_false_nf (w := 64) (Nat.lt_of_lt_of_le (by decide : Nat.shiftLeft 1 6 - 1 < 2 ^ 6) hp6)
    have hsc_hi := getLsbD_ofNat_false_nf (w := 64) (Nat.lt_of_lt_of_le (show sc < 2 ^ 6 by omega) hp6)
    simp only [h63, hsc_hi, Bool.and_false]

theorem page_mask_metaArea_nf {base : BitVec 64} {d : Nat}
    (hal : base.toNat % 4096 = 0) (hbnd : base.toNat + 4096 ≤ USER_VA_LIMIT) (hd : d < 4096) :
    (base + BitVec.ofNat 64 d) &&& 0xfffffffffffff000#64 = base := by
  have hlim : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hmask : ∀ v : BitVec 64, v &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 ((v.toNat / 4096) * 4096) := by
    intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h12 : (v.toNat / 4096) * 4096 = (v.toNat >>> 12) <<< 12 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [h12, BitVec.getLsbD_and]
    by_cases hlt : i < 12
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert hlt; decide +revert
      rw [hm, Bool.and_false, BitVec.getLsbD_ofNat]
      simp [hi, Nat.testBit_shiftLeft, show ¬(12 ≤ i) by omega]
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by revert hi hlt; decide +revert
      rw [hm, Bool.and_true, BitVec.getLsbD_ofNat]
      simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft,
        decide_eq_true (show 12 ≤ i by omega), Nat.testBit_shiftRight, show 12 + (i - 12) = i by omega]
      exact BitVec.getLsbD_eq_getElem hi
  rw [hmask]; apply BitVec.eq_of_toNat_eq
  have htn : (base + BitVec.ofNat 64 d).toNat = base.toNat + d := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [htn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sizeClassUnits_ge28 {sc : Nat} (h28 : 28 ≤ sc) (h48 : sc < 48) :
    256 ≤ Pure.sizeClassUnits sc ∧ Pure.sizeClassUnits sc ≤ 8191 := by
  have hfin : ∀ k : Fin 48, 28 ≤ k.val → 256 ≤ Pure.sizeClassUnits k.val ∧ Pure.sizeClassUnits k.val ≤ 8191 := by
    decide
  exact hfin ⟨sc, h48⟩ h28

theorem sizeClassUnits_le8191 {sc : Nat} (h48 : sc < 48) :
    1 ≤ Pure.sizeClassUnits sc ∧ Pure.sizeClassUnits sc ≤ 8191 := by
  have hfin : ∀ k : Fin 48, 1 ≤ Pure.sizeClassUnits k.val ∧ Pure.sizeClassUnits k.val ≤ 8191 := by decide
  exact hfin ⟨sc, h48⟩

/-- Pure geometric & bounds summary for `get_meta(g.groupAddr)` on a nested child group. -/
theorem nested_parent_geom {st0 stMid : Pure.MallocngState} {g : Pure.GroupDesc}
    (hctx : NestedCollapseCtx st0 stMid g) :
    let pg := stMid.groups[hctx.pPosMid]'hctx.hpMid
    let pidx := hctx.pidx
    let poff := hctx.poff
    let baseOff := pidx * (pg.stride / 16)
    let off16 := baseOff + poff
    let u := Pure.sizeClassUnits pg.sc
    pidx ≤ pg.lastIdx ∧ pidx < 32 ∧
    pg.stride % 16 = 0 ∧ 16 ≤ pg.stride ∧ pg.stride ≤ USER_VA_LIMIT ∧
    off16 < 65536 ∧
    16 + 16 * off16 ≤ USER_VA_LIMIT ∧
    pg.groupAddr + BitVec.ofNat 64 (16 + 16 * off16) = g.groupAddr ∧
    pidx * u ≤ off16 ∧ off16 < (pidx + 1) * u ∧ (pidx + 1) * u < 2 ^ 20 ∧
    (0 < pg.mapPages → off16 ≤ pg.mapPages * 256 - 1 ∧ pg.mapPages * 4096 ≤ USER_VA_LIMIT) := by
  intro pg pidx poff baseOff off16 u
  have hpidx_le : pidx ≤ pg.lastIdx := Nat.le_trans hctx.hpidx_le_act hctx.hpg_act_le
  have hpidx32 : pidx < 32 := Nat.lt_of_le_of_lt hpidx_le hctx.hpg_last32
  have hsc48 : pg.sc < 48 := hctx.hpg_sc48
  obtain ⟨_, hu_hi⟩ := sizeClassUnits_le8191 hsc48
  have hnb_ge16 : 16 ≤ g.nestedBytes := by
    have : g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.le_mul_of_pos_left _ (by omega)
    have := hctx.hnb_fit; have := hctx.hg_s4; omega
  have hpfit_raw : 16 * poff + g.nestedBytes + 4 ≤ pg.stride := hctx.hpfit
  have hpfit16 : 16 * poff + 20 ≤ pg.stride := by omega
  have hstr_mod : pg.stride % 16 = 0 := by
    change Pure.groupStride pg.sc pg.lastIdx pg.mapPages % 16 = 0
    unfold Pure.groupStride; simp only [hsc48, ↓reduceIte]
    by_cases hc : (pg.lastIdx == 0 && decide (0 < pg.mapPages)) = true
    · simp only [hc, ↓reduceIte]
      have hmp : 0 < pg.mapPages := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2
      omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; unfold Pure.sizeClassStride Pure.UNIT; omega
  have hpg_lim_raw : pg.groupAddr.toNat + 12 + (pg.lastIdx + 1) * pg.stride ≤ USER_VA_LIMIT := hctx.hpg_g_lim
  have hstr_lim : pg.stride ≤ USER_VA_LIMIT := by
    have : pg.stride ≤ (pg.lastIdx + 1) * pg.stride := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hdiv16 : 16 * (pg.stride / 16) = pg.stride := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hstr_mod)
  have h16_off : 16 * off16 = pidx * pg.stride + 16 * poff := by
    calc 16 * off16 = 16 * (pidx * (pg.stride / 16)) + 16 * poff := by dsimp only [off16, baseOff]; omega
      _ = pidx * (16 * (pg.stride / 16)) + 16 * poff := by rw [← Nat.mul_assoc, Nat.mul_comm 16 pidx, Nat.mul_assoc]
      _ = pidx * pg.stride + 16 * poff := by rw [hdiv16]
  have hcnt_raw : (pg.lastIdx + 1) * pg.stride ≤ 0xfffff ∨ pg.lastIdx = 0 := hctx.hpg_cnt_bound
  have hpoff255_raw : poff ≤ 255 := hctx.hpoff255
  have hoff16_lt : off16 < 65536 := by
    rcases hcnt_raw with hcnt | hlast0
    · have : (pidx + 1) * pg.stride ≤ (pg.lastIdx + 1) * pg.stride := Nat.mul_le_mul_right _ (by omega)
      have : pidx * pg.stride + pg.stride = (pidx + 1) * pg.stride := by rw [Nat.add_one_mul]
      omega
    · have hp0 : pidx = 0 := by omega
      dsimp only [off16, baseOff]; rw [hp0]; omega
  have h16_lim : 16 + 16 * off16 ≤ USER_VA_LIMIT := by
    have hlim_val : USER_VA_LIMIT = 2 ^ 48 := rfl
    omega
  have hcaddr_eq : pg.groupAddr + BitVec.ofNat 64 (16 + 16 * off16) = g.groupAddr := by
    rw [hctx.hcaddr]; unfold Pure.GroupDesc.slotAddr
    change pg.groupAddr + _ = pg.groupAddr + BitVec.ofNat 64 (16 + pidx * pg.stride) + BitVec.ofNat 64 (16 * poff)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h16_off, Nat.add_assoc]
  have hu_bounds : pidx * u ≤ off16 ∧ off16 < (pidx + 1) * u := by
    by_cases hc : pg.lastIdx = 0 ∧ 0 < pg.mapPages
    · have hp0 : pidx = 0 := by omega
      have hcases : 28 ≤ pg.sc ∨ (pg.sc = 27 ∧ pg.mapPages = 1) := hctx.hpg_last0_sc hc.1 hc.2
      rcases hcases with h28 | ⟨hsc27, hmp1⟩
      · have ⟨hu256, _⟩ := sizeClassUnits_ge28 h28 hsc48
        dsimp only [off16, baseOff, u]; rw [hp0]; omega
      · have hstr4080 : pg.stride = 4080 := by
          change Pure.groupStride pg.sc pg.lastIdx pg.mapPages = 4080
          rw [hsc27, hc.1, hmp1]; decide
        have hu255 : u = 255 := by dsimp only [u]; rw [hsc27]; decide
        dsimp only [off16, baseOff]; rw [hp0, hu255]; omega
    · have hdisj : pg.lastIdx ≠ 0 ∨ pg.mapPages = 0 := by
        by_cases h0 : pg.lastIdx = 0
        · exact Or.inr (by omega)
        · exact Or.inl h0
      have hmul : pg.stride = 16 * u := by
        have hms : pg.stride = Pure.sizeClassStride pg.sc := Pure.groupStride_multi_slot hsc48 hdisj
        rw [hms]; unfold Pure.sizeClassStride Pure.UNIT; exact Nat.mul_comm _ 16
      have hdiv_u : pg.stride / 16 = u := by omega
      have hpoff_u : poff < u := by omega
      dsimp only [off16, baseOff]; rw [hdiv_u]
      exact ⟨by omega, by rw [Nat.add_one_mul]; omega⟩
  have hu_20 : (pidx + 1) * u < 2 ^ 20 := by
    have : (pidx + 1) * u ≤ 32 * 8191 := Nat.mul_le_mul (by omega) hu_hi
    omega
  have hmp_fn : 0 < pg.mapPages → off16 ≤ pg.mapPages * 256 - 1 ∧ pg.mapPages * 4096 ≤ USER_VA_LIMIT := by
    intro hmp
    obtain ⟨hfit_mp, hlim_mp⟩ : 16 + (pg.lastIdx + 1) * pg.stride ≤ pg.mapPages * 4096 ∧
        pg.mapPages * 4096 ≤ USER_VA_LIMIT := hctx.hpg_mp_fit hmp
    have : (pidx + 1) * pg.stride ≤ (pg.lastIdx + 1) * pg.stride := Nat.mul_le_mul_right _ (by omega)
    have : pidx * pg.stride + pg.stride = (pidx + 1) * pg.stride := by rw [Nat.add_one_mul]
    exact ⟨by omega, hlim_mp⟩
  exact ⟨hpidx_le, hpidx32, hstr_mod, by omega, hstr_lim, hoff16_lt, h16_lim,
    hcaddr_eq, hu_bounds.1, hu_bounds.2, hu_20, hmp_fn⟩

private theorem nestedHdr_split4 (addr : BitVec 64) (b1 : BitVec 8) (v16 : BitVec 16) :
    ptsTo (addr - 4#64) .full ([0#8, b1] ++ leBytes16 v16) =
      (ptsTo (addr - 4#64) .full [0#8] ∗
       ptsTo (addr - 3#64) .full [b1] ∗
       ptsToU16 (addr - 2#64) .full v16) := by
  have ha1 : (addr - 4#64) + 1#64 = addr - 3#64 := by
    rw [BitVec.sub_eq_add_neg addr 4#64, BitVec.sub_eq_add_neg addr 3#64, BitVec.add_assoc]; rfl
  have ha2 : (addr - 3#64) + 1#64 = addr - 2#64 := by
    rw [BitVec.sub_eq_add_neg addr 3#64, BitVec.sub_eq_add_neg addr 2#64, BitVec.add_assoc]; rfl
  have hl1 : ([0#8] : List (BitVec 8)).length + ([b1] ++ leBytes16 v16).length ≤ 2 ^ 64 := by
    unfold leBytes16; simp
  have hl2 : ([b1] : List (BitVec 8)).length + (leBytes16 v16).length ≤ 2 ^ 64 := by
    unfold leBytes16; simp
  have hs1 := ptsTo_append (addr := addr - 4#64) (dq := .full) (bs1 := [0#8]) (bs2 := [b1] ++ leBytes16 v16) hl1
  have hs2 := ptsTo_append (addr := addr - 3#64) (dq := .full) (bs1 := [b1]) (bs2 := leBytes16 v16) hl2
  simp only [List.cons_append, List.nil_append, List.length_singleton] at hs1 hs2 ⊢
  rw [ha1] at hs1; rw [ha2] at hs2
  unfold ptsToU16
  rw [hs1, hs2]

private def metaAreaRestSep (ma : Pure.MetaAreaDesc) : SepProp :=
  (if ma.next == 0#64 then ptsToUninit (ma.base + 8#64) 8
   else ptsToU64 (ma.base + 8#64) .full ma.next) ∗
  ptsToU32 (ma.base + 16#64) .full 101#32 ∗ ptsToUninit (ma.base + 20#64) 4 ∗
  ptsToUninit (ma.base + BitVec.ofNat 64 (24 + 40 * ma.carvedSlots))
    (40 * (Pure.META_AREA_NSLOTS - ma.carvedSlots)) ∗
  ptsToUninit (ma.base + 4064#64) 32 ∗
  (if ma.fromMmap then vaSlotsAt (metaAreaVg ma.vgTag) 2 else emp)

theorem allocMetaStateSep_secret_area_split {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState)
    {maIdx : Nat} (hma : maIdx < st.metaAreas.length) (physB slotsB : Nat) :
    ∃ Rest : SepProp,
      allocMetaStateSepAt vg pl st physB slotsB =
        (ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
         ptsToU64 (st.metaAreas[maIdx]'hma).base .full st.secret ∗ Rest) := by
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  let ma := st.metaAreas[maIdx]'hma
  obtain ⟨hma_sp, _⟩ := sepList_pos_split (metaAreaSep st.secret) st.metaAreas hma ma
  have hma_eq : metaAreaSep st.secret ma = (ptsToU64 ma.base .full st.secret ∗ metaAreaRestSep ma) := by
    unfold metaAreaSep metaAreaRestSep; rfl
  refine ⟨ptsToU32 (ctxAddr + 0x08#64) .full (BitVec.ofNat 32 st.initDone) ∗
    ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
    mallocCtxMidSep ctxAddr st ∗ mallocCtxActiveSep ctxAddr st ∗ mallocCtxUsageSep ctxAddr st ∗
    mallocCtxUnmapSep ctxAddr st ∗ mallocCtxBouncesSep ctxAddr st ∗ ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗
    ptsTo (ctxAddr + 0x391#64) .full (List.replicate 7 0#8) ∗ ptsToU64 (ctxAddr + 0x398#64) .full st.ctxBrk ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗ protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    metaAreaRestSep ma ∗ sepList (metaAreaSep st.secret) (Pure.eraseAt st.metaAreas maIdx) ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗ physMem physB ∗ vaSlotsAt vg slotsB, ?_⟩
  rw [allocMetaStateSep_eq_slotFields pl st physB slotsB]
  unfold mallocCtxHeadSep mallocCtxTailSepAt
  dsimp only [ctxAddr, ma] at hma_sp hma_eq ⊢
  rw [hma_sp, hma_eq]
  ac_rfl

/-! ## 2. V4 `get_meta` Prefix (`blk 49 -> blk 51 -> blk 55 -> blk 56 -> blk 57 -> blk 58 -> blk 59`) -/

theorem sub32_signed_lt_iff {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (((BitVec.ofNat 32 a - BitVec.ofNat 32 b).slt 0#32) !=
      decide ((BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt < -↑(2 ^ (32 - 1)) ∨
        ↑(2 ^ (32 - 1)) ≤ (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt)) = decide (a < b) := by
  have hta : (BitVec.ofNat 32 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  have htb : (BitVec.ofNat 32 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; split <;> omega
  have hnovf : decide ((BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt < -↑(2 ^ (32 - 1)) ∨
      ↑(2 ^ (32 - 1)) ≤ (BitVec.ofNat 32 a).toInt - (BitVec.ofNat 32 b).toInt) = false := by
    rw [hta, htb]; apply decide_eq_false; omega
  rw [hnovf, Bool.bne_false, BitVec.slt_eq_decide]
  have hsub : (BitVec.ofNat 32 a - BitVec.ofNat 32 b).toInt < (0#32 : BitVec 32).toInt ↔ a < b := by
    rw [BitVec.toInt_sub, hta, htb]; simp only [BitVec.toInt_zero, Int.bmod_def]; omega
  exact decide_eq_decide.mpr hsub

private theorem nf_v4_nested_blk56_to_59 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp}
    {pg : Pure.GroupDesc} {pidx : Nat} {gAddr offVal mAddr : BitVec 64}
    (hpidx_le : pidx ≤ pg.lastIdx) (hlast32 : pg.lastIdx < 32)
    (hmask : (pg.availMask ||| pg.freedMask).getLsbD pidx = false)
    (hcont :
      (groupSepAt vg pg ∗ F) ⊢
      nfBlk envCtx cfg ab onExit post 59
        [.int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 pidx),
         .int .w64 gAddr, .int .w64 offVal, .int .w64 mAddr]) :
    (groupSepAt vg pg ∗ F) ⊢
    nfBlk envCtx cfg ab onExit post 56
      [.int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 pidx),
       .int .w64 gAddr, .int .w64 offVal, .int .w64 mAddr] := by
  have hpidx32 : pidx < 32 := Nat.lt_of_le_of_lt hpidx_le hlast32
  let pgFlags := Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages
  obtain ⟨hpg_fl8, _⟩ := ptsToU64_lo8_lo16_eq (pg.metaAddr + 32#64) pgFlags
  obtain ⟨PgRest, hpg_sep⟩ : ∃ R : SepProp, groupSepAt vg pg =
      (ptsTo (pg.metaAddr + 32#64) .full [BitVec.truncate 8 pgFlags] ∗
       ptsToU32 (pg.metaAddr + 24#64) .full pg.availMask ∗
       ptsToU32 (pg.metaAddr + 28#64) .full pg.freedMask ∗ R) := by
    obtain ⟨MRest, hm⟩ : ∃ R : SepProp, groupMetaOnlySep pg =
        (ptsTo (pg.metaAddr + 32#64) .full [BitVec.truncate 8 pgFlags] ∗
         ptsToU32 (pg.metaAddr + 24#64) .full pg.availMask ∗
         ptsToU32 (pg.metaAddr + 28#64) .full pg.freedMask ∗ R) :=
      ⟨ptsTo ((pg.metaAddr + 32#64) + 1#64) .full ((leBytes64 pgFlags).drop 1) ∗
        ptsToU64 pg.metaAddr .full pg.prevMeta ∗ ptsToU64 (pg.metaAddr + 8#64) .full pg.nextMeta ∗
        ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr,
        by unfold groupMetaOnlySep; dsimp only [pgFlags]; rw [hpg_fl8]; ac_rfl⟩
    refine ⟨MRest ∗ groupHdrOnlySep pg ∗ sepList (slotSep pg) pg.slots.zipIdx ∗ groupTailSepAt vg pg, ?_⟩
    rw [groupSepAt_eq_parts pg, hm]; ac_rfl
  -- blk 56 (+0x368): load `pg.lastIdx` byte, verify `pidx ≤ pg.lastIdx`
  rw [hpg_sep]
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[20] rfl _ ?_
  nf_pure
  nf_pull (ptsTo (pg.metaAddr + 32#64) _ _)
  refine ShallowHelpers.wpOps_load_u8_erased (addr := pg.metaAddr + 32#64) rfl ?_
  refine wpOps_nfSkipPure _ _ ?_
  dsimp only [nfSkipPure, evalCorePureOp, envGetList, envGet, argAt, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool,
    evalBinOp, evalCmpPred, evalOvfPred, W.bits]
  simp only [Val.asInt_int]
  have hgt_false :
      (!((BitVec.truncate 32 (BitVec.ofNat 64 pidx) - BitVec.truncate 32 (BitVec.ofNat 64 pg.lastIdx)) == 0#32) &&
        !((BitVec.truncate 32 (BitVec.ofNat 64 pidx) - BitVec.truncate 32 (BitVec.ofNat 64 pg.lastIdx)).slt 0#32 !=
          decide ((BitVec.truncate 32 (BitVec.ofNat 64 pidx)).toInt - (BitVec.truncate 32 (BitVec.ofNat 64 pg.lastIdx)).toInt < -↑(2 ^ (32 - 1)) ∨
            ↑(2 ^ (32 - 1)) ≤ (BitVec.truncate 32 (BitVec.ofNat 64 pidx)).toInt - (BitVec.truncate 32 (BitVec.ofNat 64 pg.lastIdx)).toInt))) = false := by
    have htr_a : BitVec.truncate 32 (BitVec.ofNat 64 pidx) = BitVec.ofNat 32 pidx := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, Nat.mod_eq_of_lt (show pidx < 2 ^ 32 by omega)]
    have htr_b : BitVec.truncate 32 (BitVec.ofNat 64 pg.lastIdx) = BitVec.ofNat 32 pg.lastIdx := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, Nat.mod_eq_of_lt (show pg.lastIdx < 2 ^ 32 by omega)]
    rw [htr_a, htr_b, sub32_signed_lt_iff (by omega) (by omega)]
    by_cases heq : pidx = pg.lastIdx
    · rw [heq, BitVec.sub_self]; rfl
    · rw [decide_eq_true (by omega)]; simp
  have hpg_last_and : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 8 pgFlags)) &&& 0x1f#32) =
      BitVec.ofNat 64 pg.lastIdx := packMetaFlags_lo8_and1f_w32 pg.freeable pg.sc pg.mapPages hlast32
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
    (args' := [.int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 pidx),
      .int .w64 gAddr, .int .w64 offVal, .int .w64 mAddr])
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
        rw [hpg_last_and]; exact hgt_false) rfl ?_)
  -- blk 57 (+0x378): load `pg.availMask`, check bit `pidx` is 0
  have hav_pidx : pg.availMask.getLsbD pidx = false ∧ pg.freedMask.getLsbD pidx = false := by
    rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at hmask; exact hmask
  have htr_pidx : ((BitVec.ofNat 64 pidx).truncate 32).toNat % 32 = pidx :=
    (by decide : ∀ k : Fin 32, ((BitVec.ofNat 64 k.val).truncate 32).toNat % 32 = k.val) ⟨pidx, hpidx32⟩
  have hlsr_zero : ∀ m : BitVec 32, m.getLsbD pidx = false →
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 m) >>> ((BitVec.truncate 32 (BitVec.ofNat 64 pidx)).toNat % 32)) &&& 1#64) = 0#64 := by
    intro m hm
    rw [htr_pidx]
    have htm : BitVec.truncate 32 (BitVec.zeroExtend 64 m) = m := by apply BitVec.eq_of_toNat_eq; simp
    rw [htm]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simp [BitVec.zeroExtend, hm]
    · have h1 := getLsbD_ofNat_false_nf (w := 64) (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i by omega)))
      simp [h1]
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[21] rfl _ ?_
  nf_pure
  nf_pull (ptsToU32 (pg.metaAddr + 24#64) _ _)
  refine ShallowHelpers.wpOps_load_u32_erased (addr := pg.metaAddr + 24#64) rfl ?_
  nf_pure
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
    (args' := [.int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 pidx),
      .int .w64 gAddr, .int .w64 offVal, .int .w64 mAddr])
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
        rw [hlsr_zero pg.availMask hav_pidx.1]; rfl) rfl ?_)
  -- blk 58 (+0x384): load `pg.freedMask`, check bit `pidx` is 0 -> blk 59
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks3[0] rfl _ ?_
  nf_pure
  nf_pull (ptsToU32 (pg.metaAddr + 28#64) _ _)
  refine ShallowHelpers.wpOps_load_u32_erased (addr := pg.metaAddr + 28#64) rfl ?_
  nf_pure
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
    (args' := [.int .w64 pg.metaAddr, .int .w64 (BitVec.ofNat 64 pidx),
      .int .w64 gAddr, .int .w64 offVal, .int .w64 mAddr])
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
        rw [hlsr_zero pg.freedMask hav_pidx.2]; rfl) rfl ?_)
  refine Entails.trans ?_ hcont
  rw [hpg_sep]; sep_perm

private theorem wpOps_nfSkipPure_eq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {P : SepProp} {k : List Val → SepProp} {ops ops' : List Op} {env env' : List Val}
    (hEq : nfSkipPure envCtx.symAddr ab cfg.tlsBase ops env = (ops', env'))
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops' env' k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  refine wpOps_nfSkipPure _ _ ?_
  rw [hEq]; exact h

private theorem nf_v4_nested_blk55_to_56
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp}
    {pgMeta pgGroup gGroup gMeta : BitVec 64} {pidx off16 : Nat}
    (hoff16_lt : off16 < 65536)
    (hcaddr_eq : pgGroup + BitVec.ofNat 64 (16 + 16 * off16) = gGroup)
    (hcont :
      (ptsToU64 pgGroup .full pgMeta ∗ ptsToU64 (pgMeta + 16#64) .full pgGroup ∗ F) ⊢
      nfBlk envCtx cfg ab onExit post 56
        [.int .w64 pgMeta, .int .w64 (BitVec.ofNat 64 pidx), .int .w64 gGroup,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)), .int .w64 gMeta]) :
    (ptsToU64 pgGroup .full pgMeta ∗ ptsToU64 (pgMeta + 16#64) .full pgGroup ∗ F) ⊢
    nfBlk envCtx cfg ab onExit post 55
      [.int .w64 (BitVec.ofNat 64 pidx), .int .w64 gGroup,
       .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)), .int .w64 gMeta] := by
  have hsh_off : BitVec.signExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)) <<< 4))) =
      BitVec.ofNat 64 (16 * off16) := by
    have h64 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)) = BitVec.ofNat 32 off16 := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hoff16_lt, Nat.mod_eq_of_lt (show off16 < 2 ^ 32 by omega)]
    have hlsl : (BitVec.ofNat 32 off16) <<< 4 = BitVec.ofNat 32 (16 * off16) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off16 < 2 ^ 32 by omega),
        Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * off16 < 2 ^ 32 by omega)]
      omega
    have htz : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (16 * off16))) = BitVec.ofNat 32 (16 * off16) := by
      apply BitVec.eq_of_toNat_eq; simp
    rw [h64, hlsl, htz]
    have hb31 : (BitVec.ofNat 32 (16 * off16)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 16 * off16 < 2 ^ 32 by omega)]
      omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hb31]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show 16 * off16 < 2 ^ 32 by omega)]
  have hg_plus_x0 : gGroup + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * off16)) = pgGroup := by
    rw [← hcaddr_eq]
    have hd : BitVec.ofNat 64 (16 + 16 * off16) + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * off16)) = 0#64 := by
      have h1 : (16#64 : BitVec 64) + 0xfffffffffffffff0#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [BitVec.ofNat_add, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 (16 * off16)),
          BitVec.add_comm (BitVec.ofNat 64 (16 * off16)) 0xfffffffffffffff0#64, BitVec.add_assoc 0xfffffffffffffff0#64,
          ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
      exact h1
    rw [BitVec.add_assoc, hd, BitVec.add_zero]
  have h4mod : (4#32 : BitVec 32).toNat % 32 = 4 := by decide
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[19] rfl _ ?_
  let off64 := BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)
  let initEnv : List Val := [.int .w64 gMeta, .int .w64 off64, .int .w64 gGroup, .int .w64 (BitVec.ofNat 64 pidx)]
  have hSkip1 : nfSkipPure envCtx.symAddr ab cfg.tlsBase (V4.nfFnBlocks2[19]).ops initEnv =
      ((V4.nfFnBlocks2[19]).ops.drop 10,
       [.int .w64 pgGroup, .int .w64 pgGroup,
        .int .w64 (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * off16)),
        .int .w64 (BitVec.ofNat 64 (16 * off16)),
        .int .w32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 off64 <<< 4))),
        .int .w64 0xfffffffffffffff0#64,
        .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 off64 <<< 4)),
        .int .w32 (BitVec.truncate 32 off64 <<< 4),
        .int .w32 4#32,
        .int .w32 (BitVec.truncate 32 off64)] ++ initEnv) := by
    simp only [V4.nfFnBlocks2, V4.nontrivialFreeFn, List.getElem_take,
      List.getElem_cons_zero, List.getElem_cons_succ, List.drop]
    dsimp only [initEnv, nfSkipPure, evalCorePureOp, envGetList, envGet, argAt, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
      evalBinOp, W.bits, List.cons_append, List.nil_append]
    simp only [Val.asInt_int, h4mod]
    dsimp only [off64]
    simp only [hsh_off, hg_plus_x0]
  refine wpOps_nfSkipPure_eq (ops' := (V4.nfFnBlocks2[19]).ops.drop 10) hSkip1 ?_
  simp only [V4.nfFnBlocks2, V4.nontrivialFreeFn, List.getElem_take,
    List.getElem_cons_zero, List.getElem_cons_succ, List.drop, List.cons_append, List.nil_append]
  refine ShallowHelpers.wpOps_load_u64_erased (addr := pgGroup) rfl ?_
  refine wpOps_nfSkipPure_eq (ops' := (V4.nfFnBlocks2[19]).ops.drop 13)
    (env' := [.int .w64 (pgMeta + 16#64), .int .w64 16#64, .int .w64 pgMeta,
      .int .w64 pgGroup, .int .w64 pgGroup,
      .int .w64 (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * off16)),
      .int .w64 (BitVec.ofNat 64 (16 * off16)),
      .int .w32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 off64 <<< 4))),
      .int .w64 0xfffffffffffffff0#64,
      .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 off64 <<< 4)),
      .int .w32 (BitVec.truncate 32 off64 <<< 4),
      .int .w32 4#32,
      .int .w32 (BitVec.truncate 32 off64)] ++ initEnv)
    (by simp only [V4.nfFnBlocks2, V4.nontrivialFreeFn, List.getElem_take,
          List.getElem_cons_zero, List.getElem_cons_succ, List.drop]
        dsimp only [initEnv, nfSkipPure, evalCorePureOp, envGetList, envGet, argAt, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
          evalBinOp, W.bits, List.cons_append, List.nil_append]
        simp only [Val.asInt_int]) ?_
  simp only [V4.nfFnBlocks2, V4.nontrivialFreeFn, List.getElem_take,
    List.getElem_cons_zero, List.getElem_cons_succ, List.drop, List.cons_append, List.nil_append]
  nf_pull (ptsToU64 (pgMeta + 16#64) _ _)
  refine ShallowHelpers.wpOps_load_u64_erased (addr := pgMeta + 16#64) rfl ?_
  refine wpOps_nfSkipPure_eq (ops' := [])
    (env' := [.bool false,
      .bool (evalOvfPred .subS .w64 pgGroup pgGroup),
      .bool (pgGroup.ule pgGroup),
      .bool true,
      .bool ((0#64 : BitVec 64).slt 0#64),
      .int .w64 0#64,
      .int .w64 0#64,
      .int .w64 pgGroup,
      .int .w64 (pgMeta + 16#64), .int .w64 16#64, .int .w64 pgMeta,
      .int .w64 pgGroup, .int .w64 pgGroup,
      .int .w64 (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * off16)),
      .int .w64 (BitVec.ofNat 64 (16 * off16)),
      .int .w32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 off64 <<< 4))),
      .int .w64 0xfffffffffffffff0#64,
      .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 off64 <<< 4)),
      .int .w32 (BitVec.truncate 32 off64 <<< 4),
      .int .w32 4#32,
      .int .w32 (BitVec.truncate 32 off64)] ++ initEnv)
    (by dsimp only [initEnv, nfSkipPure, evalCorePureOp, envGetList, envGet, argAt, List.map, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
          evalBinOp, evalCmpPred, W.bits, Val.asBool, List.cons_append, List.nil_append]
        simp only [Val.asInt_int, BitVec.sub_self, beq_self_eq_true, Bool.not_true]) ?_
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
    (args' := [.int .w64 pgMeta, .int .w64 (BitVec.ofNat 64 pidx), .int .w64 gGroup,
      .int .w64 off64, .int .w64 gMeta]) rfl rfl ?_)
  exact Entails.trans (by sep_perm) hcont

private theorem nf_v4_nested_blk51_to_55
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp}
    {gGroup gMeta : BitVec 64} {pidx off16 : Nat}
    (hpidx32 : pidx < 32)
    (hcont :
      (ptsTo (gGroup - 4#64) .full [0#8] ∗
       ptsTo (gGroup - 3#64) .full [(BitVec.ofNat 8 (pidx % 32)) ||| 0xc0#8] ∗
       ptsToU16 (gGroup - 2#64) .full (BitVec.ofNat 16 off16) ∗ F) ⊢
      nfBlk envCtx cfg ab onExit post 55
        [.int .w64 (BitVec.ofNat 64 pidx), .int .w64 gGroup,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)), .int .w64 gMeta]) :
    (ptsTo (gGroup - 4#64) .full [0#8] ∗
     ptsTo (gGroup - 3#64) .full [(BitVec.ofNat 8 (pidx % 32)) ||| 0xc0#8] ∗
     ptsToU16 (gGroup - 2#64) .full (BitVec.ofNat 16 off16) ∗ F) ⊢
    nfBlk envCtx cfg ab onExit post 51 [.int .w64 gGroup, .int .w64 gMeta] := by
  have hm4_eq : gGroup + 0xfffffffffffffffc#64 = gGroup - 4#64 := by bv_omega
  have hm3_eq : gGroup + 0xfffffffffffffffd#64 = gGroup - 3#64 := by bv_omega
  have hm2_eq : gGroup + 0xfffffffffffffffe#64 = gGroup - 2#64 := by bv_omega
  have hb3_pidx : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 (pidx % 32) ||| 0xc0#8)) &&& 0x1f#32) =
      BitVec.ofNat 64 pidx := by
    rw [Nat.mod_eq_of_lt hpidx32]
    exact (by decide : ∀ k : Fin 32,
      BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 k.val ||| 0xc0#8)) &&& 0x1f#32) =
        BitVec.ofNat 64 k.val) ⟨pidx, hpidx32⟩
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[15] rfl _ ?_
  nf_pure
  refine ShallowHelpers.wpOps_load_u8_erased (addr := gGroup - 4#64) (by simp [envGet, hm4_eq]) ?_
  nf_pure
  nf_pull (ptsTo (gGroup - 3#64) _ _)
  refine ShallowHelpers.wpOps_load_u8_erased (addr := gGroup - 3#64) (by simp [envGet, hm3_eq]) ?_
  nf_pure
  nf_pull (ptsToU16 (gGroup - 2#64) _ _)
  refine ShallowHelpers.wpOps_load_u16_erased (addr := gGroup - 2#64) (by simp [envGet, hm2_eq]) ?_
  nf_pure
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
    (args' := [.int .w64 (BitVec.ofNat 64 pidx), .int .w64 gGroup,
      .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16 off16)), .int .w64 gMeta])
    (by simp [envGet, Val.asBool])
    (by dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; rw [hb3_pidx]) ?_)
  exact Entails.trans (by sep_perm) hcont

/-- V4 cut-point `blk 49` (`+0x304 .. +0x390` -> `blk 59`): reads `g.groupAddr`, decodes parent IB
    header (`pidx`, `off16`), computes `pg.groupAddr`, reads `pg.metaAddr`, verifies `pg.groupAddr`
    back-link, `pidx ≤ pg.lastIdx`, and `(availMask | freedMask)[pidx] = 0`. -/
theorem nf_v4_nested_get_meta_blk49 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp}
    {st0 stMid : Pure.MallocngState} {g : Pure.GroupDesc}
    (hctx : NestedCollapseCtx st0 stMid g)
    (hcont :
      (groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
        sepList (groupSepAt vg) stMid.groups ∗ F) ⊢
      nfBlk envCtx cfg ab onExit post 59
        [.int .w64 (stMid.groups[hctx.pPosMid]'hctx.hpMid).metaAddr,
         .int .w64 (BitVec.ofNat 64 hctx.pidx),
         .int .w64 g.groupAddr,
         .int .w64 (BitVec.zeroExtend 64 (BitVec.ofNat 16
           (hctx.pidx * ((stMid.groups[hctx.pPosMid]'hctx.hpMid).stride / 16) + hctx.poff))),
         .int .w64 g.metaAddr]) :
    (groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
      sepList (groupSepAt vg) stMid.groups ∗ F) ⊢
    nfBlk envCtx cfg ab onExit post 49 [.int .w64 g.metaAddr] := by
  let gZero : Pure.GroupDesc := { g with prevMeta := 0#64, nextMeta := 0#64 }
  let pg := stMid.groups[hctx.pPosMid]'hctx.hpMid
  let pidx := hctx.pidx
  let poff := hctx.poff
  let baseOff := pidx * (pg.stride / 16)
  let off16 := baseOff + poff
  obtain ⟨hpidx_le, hpidx32, _, _, _, hoff16_lt, _, hcaddr_eq, _, _, _, _⟩ := nested_parent_geom hctx
  change pidx ≤ pg.lastIdx at hpidx_le
  change off16 < 65536 at hoff16_lt
  change pg.groupAddr + BitVec.ofNat 64 (16 + 16 * off16) = g.groupAddr at hcaddr_eq
  obtain ⟨hsp_pg, _⟩ := sepList_pos_split (groupSepAt vg) stMid.groups hctx.hpMid pg
  obtain ⟨PgRest, hpg_slot_sep⟩ : ∃ PgRest : SepProp, groupSepAt vg pg =
      (ptsTo (g.groupAddr - 4#64) .full [0#8] ∗
       ptsTo (g.groupAddr - 3#64) .full [(BitVec.ofNat 8 (pidx % 32)) ||| 0xc0#8] ∗
       ptsToU16 (g.groupAddr - 2#64) .full (BitVec.ofNat 16 off16) ∗
       ptsToU64 pg.groupAddr .full pg.metaAddr ∗
       ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗ PgRest) := by
    obtain ⟨SlRest, hsl_sep⟩ : ∃ R : SepProp, slotSep pg (.nestedGroup g.groupId g.nestedBytes poff, pidx) =
        (ptsTo (g.groupAddr - 4#64) .full
           ([0#8, (BitVec.ofNat 8 (pidx % 32)) ||| 0xc0#8] ++ leBytes16 (BitVec.ofNat 16 off16)) ∗ R) := by
      unfold slotSep; dsimp only
      rw [nestedSlotPrefixSep_expose_hdr (pg.slotAddr pidx) pidx baseOff poff, ← hctx.hcaddr, sepConj_assoc]
      exact ⟨_, rfl⟩
    obtain ⟨MetaRest, hmeta_sep⟩ : ∃ R : SepProp, groupMetaOnlySep pg =
        (ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗ R) :=
      ⟨ptsToU64 pg.metaAddr .full pg.prevMeta ∗ ptsToU64 (pg.metaAddr + 8#64) .full pg.nextMeta ∗
        ptsToU32 (pg.metaAddr + 24#64) .full pg.availMask ∗ ptsToU32 (pg.metaAddr + 28#64) .full pg.freedMask ∗
        ptsToU64 (pg.metaAddr + 32#64) .full (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages),
        by unfold groupMetaOnlySep; ac_rfl⟩
    obtain ⟨HdrRest, hhdr_sep⟩ : ∃ R : SepProp, groupHdrOnlySep pg =
        (ptsToU64 pg.groupAddr .full pg.metaAddr ∗ R) := by
      unfold groupHdrOnlySep; exact ⟨_, rfl⟩
    refine ⟨SlRest ∗ MetaRest ∗ HdrRest ∗ sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pidx) ∗ groupTailSepAt vg pg, ?_⟩
    rw [groupSepAt_extract_slot pg pidx hctx.hpidx, hctx.hpg_slot, hsl_sep, nestedHdr_split4 g.groupAddr _ _,
        hmeta_sep, hhdr_sep]
    ac_rfl
  obtain ⟨GzRest, hgZero_sep⟩ : ∃ GzRest : SepProp, groupSepAt vg gZero =
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ GzRest) := by
    obtain ⟨GzMetaRest, hgz_meta⟩ : ∃ R : SepProp, groupMetaOnlySep gZero =
        (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ R) :=
      ⟨ptsToU64 g.metaAddr .full 0#64 ∗ ptsToU64 (g.metaAddr + 8#64) .full 0#64 ∗
        ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages),
        by unfold groupMetaOnlySep; dsimp only [gZero]; ac_rfl⟩
    refine ⟨GzMetaRest ∗ groupHdrOnlySep gZero ∗ sepList (slotSep gZero) gZero.slots.zipIdx ∗ groupTailSepAt vg gZero, ?_⟩
    rw [groupSepAt_eq_parts gZero, hgz_meta]; ac_rfl
  have hg_and15 : g.groupAddr &&& 0xf#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 4 = 16 from rfl, hctx.hg_al16]
    rfl
  -- blk 49 (+0x304) -> blk 51 -> blk 55 -> blk 56 -> blk 59:
  change (groupSepAt vg gZero ∗ sepList (groupSepAt vg) stMid.groups ∗ F) ⊢ _
  rw [hgZero_sep]
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[13] rfl _ ?_
  nf_pure
  nf_pull (ptsToU64 (g.metaAddr + 16#64) _ _)
  refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr + 16#64) rfl ?_
  nf_pure
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
    (args' := [.int .w64 g.groupAddr, .int .w64 g.metaAddr])
    (by simp [envGet, Val.asBool, hg_and15]) rfl ?_)
  refine Entails.trans (Q := ptsTo (g.groupAddr - 4#64) .full [0#8] ∗
      ptsTo (g.groupAddr - 3#64) .full [(BitVec.ofNat 8 (pidx % 32)) ||| 0xc0#8] ∗
      ptsToU16 (g.groupAddr - 2#64) .full (BitVec.ofNat 16 off16) ∗
      (ptsToU64 pg.groupAddr .full pg.metaAddr ∗ ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
        PgRest ∗ groupSepAt vg gZero ∗ sepList (groupSepAt vg) (Pure.eraseAt stMid.groups hctx.pPosMid) ∗ F))
    (by rw [hgZero_sep, hsp_pg, show stMid.groups[hctx.pPosMid]'hctx.hpMid = pg from rfl, hpg_slot_sep]; sep_perm) ?_
  refine nf_v4_nested_blk51_to_55 hpidx32 ?_
  refine Entails.trans (Q := ptsToU64 pg.groupAddr .full pg.metaAddr ∗
      ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
      (ptsTo (g.groupAddr - 4#64) .full [0#8] ∗
       ptsTo (g.groupAddr - 3#64) .full [(BitVec.ofNat 8 (pidx % 32)) ||| 0xc0#8] ∗
       ptsToU16 (g.groupAddr - 2#64) .full (BitVec.ofNat 16 off16) ∗
       PgRest ∗ groupSepAt vg gZero ∗ sepList (groupSepAt vg) (Pure.eraseAt stMid.groups hctx.pPosMid) ∗ F))
    (by sep_perm) ?_
  refine nf_v4_nested_blk55_to_56 hoff16_lt hcaddr_eq ?_
  refine Entails.trans (Q := groupSepAt vg pg ∗
      (groupSepAt vg gZero ∗ sepList (groupSepAt vg) (Pure.eraseAt stMid.groups hctx.pPosMid) ∗ F))
    (by rw [hpg_slot_sep]; sep_perm) ?_
  refine nf_v4_nested_blk56_to_59 hpidx_le hctx.hpg_last32 hctx.hpg_mask_false ?_
  refine Entails.trans ?_ hcont
  rw [hsp_pg, show stMid.groups[hctx.pPosMid]'hctx.hpMid = pg from rfl]; sep_perm

end VerifiedLibraries.Mallocng

end

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplCycling
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Shared V4 In-Band Framing Base Helpers & Tail (`BLK 51, 52, 53, 54`, `MallocImplEnframeBase`)

Provides arithmetic/spatial helpers and the inner V4 `enframe` tail lemmas for `MallocImplEnframe`:
1. `enframeOuterPrefixSep` & `enframeOuterPrefixSep_merge`: merges optional `0xe0` cycling header
   with the in-band header at `p - 4`.
2. `step_ret_blk52`: `BLK 52 -> 53` — writes `[p - 3] = ibHdrByte idx remSlack` and returns `p`.
3. `step_ib_blk51`: `BLK 51 -> 52 -> 53` — writes slack footer for `remSlack = 5` and `remSlack ≥ 6`.
4. `step_ib_blk54`: `BLK 54 -> 52 -> 53` — computes inline tag for `1 ≤ remSlack ≤ 4`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.ErasedSteps

/-! ## 1. Pure Arithmetic & Spatial Merging Helpers for `enframe` (`BLK 47 .. 54`) -/

@[expose] def enframeOuterPrefixSep (slot : BitVec 64) (off : Nat) : SepProp :=
  if off == 0 then emp
  else
    ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)) ∗
    ptsToUninit slot (16 * off - 4)

theorem enframeOuterPrefixSep_merge (slot : BitVec 64) (idx remSlack baseOffUnits off : Nat) :
    let p := slot + BitVec.ofNat 64 (16 * off)
    (enframeOuterPrefixSep slot off ∗
      ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack (baseOffUnits + off))) =
    activeSlotPrefixSep slot idx remSlack baseOffUnits off := by
  dsimp only [enframeOuterPrefixSep, activeSlotPrefixSep]
  by_cases h0 : off = 0
  · subst h0; simp [emp_sepConj]
  · have hb : (off == 0) = false := beq_false_of_ne h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte]; rw [sepConj_assoc]

theorem groupStride_mod16 {g : Pure.GroupDesc}
    (hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages)) :
    g.stride % 16 = 0 := by
  rcases hsc_cases with h48 | ⟨hmm, _, hmp⟩
  · unfold Pure.GroupDesc.stride Pure.groupStride
    simp only [h48, ↓reduceIte]
    by_cases hc : (g.lastIdx == 0 && decide (0 < g.mapPages)) = true
    · simp only [hc, ↓reduceIte]
      have hpos : 0 < g.mapPages := by simp at hc; exact hc.2
      omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      unfold Pure.sizeClassStride Pure.UNIT
      omega
  · unfold Pure.GroupDesc.stride
    rw [hmm, Pure.groupStride_mmap]
    omega

theorem sxtw_neg_ofNat {k : Nat} (hk0 : 1 ≤ k) (hk : k < 2 ^ 31) :
    BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 k) = 0#64 - BitVec.ofNat 64 k := by
  have hsub32 : (0#32 - BitVec.ofNat 32 k).toNat = 2 ^ 32 - k := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]; omega
  have hmsb : (0#32 - BitVec.ofNat 32 k).msb = true := by
    rw [BitVec.msb_eq_toNat, hsub32, decide_eq_true_eq]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, hmsb]; simp only [↓reduceIte]
  rw [BitVec.toNat_setWidth, hsub32, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - k < 2 ^ 64), BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega

theorem sxtw32_pos {k : Nat} (hk : k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  have hmsb : (BitVec.ofNat 32 k).msb = false := by
    rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
      decide_eq_false_iff_not]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, hmsb]; simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega

theorem bv_add_sub4 (a b : BitVec 64) :
    (a + b) - 4#64 = a + (b - 4#64) := by bv_omega

theorem bv_sub_steps (x : BitVec 64) :
    ((x - 4#64) + 1#64 = x - 3#64) ∧
    ((x - 3#64) + 1#64 = x - 2#64) ∧
    ((x - 2#64) + 2#64 = x) ∧
    ((x - 5#64) + 1#64 = x - 4#64) ∧
    (x + 0xfffffffffffffffb#64 = x - 5#64) ∧
    (x + 0xfffffffffffffffc#64 = x - 4#64) ∧
    (x + 0xfffffffffffffffd#64 = x - 3#64) ∧
    (x + 0xfffffffffffffffe#64 = x - 2#64) := by
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega,
    by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

theorem tr16_ofNat64 (n : Nat) :
    BitVec.truncate 16 (BitVec.ofNat 64 n) = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]

theorem tr32_ofNat64 (n : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]

theorem tr32_add_sub_cancel (req remSlack : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) -
      BitVec.truncate 32 (BitVec.ofNat 64 req) =
    BitVec.ofNat 32 remSlack := by
  rw [tr32_ofNat64, tr32_ofNat64, BitVec.ofNat_add]; bv_omega

theorem tr8_ofNat32_lt256 {n : Nat} (hn : n < 256) :
    BitVec.truncate 8 (BitVec.ofNat 32 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, Nat.mod_eq_of_lt hn]

theorem and32_ff_ofNat_lt256 {n : Nat} (hn : n < 256) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) &&& 0xff#32 = BitVec.ofNat 32 n := by
  rw [tr32_ofNat64]; apply BitVec.eq_of_toNat_eq
  have hand : n &&& 255 = n := Nat.and_two_pow_sub_one_eq_mod n 8 ▸ Nat.mod_eq_of_lt hn
  simp [BitVec.toNat_and, hand, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

theorem ze64_ofNat8_lt256 {n : Nat} (hn : n < 256) :
    BitVec.zeroExtend 64 (BitVec.ofNat 8 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem ibHdr_byte_calc_v4 {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.truncate 8
      (BitVec.truncate 32 (BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack <<< 5)) +
        (BitVec.truncate 32 (BitVec.ofNat 64 idx) &&& 0x1f#32)) =
    Pure.ibHdrByte idx remSlack := by
  have htag : Pure.ibHdrTag5 remSlack < 8 := by
    unfold Pure.ibHdrTag5
    by_cases h0 : remSlack == 0
    · simp [h0]
    · by_cases h4 : remSlack ≤ 4
      · simp [h0, h4]; omega
      · simp [h0, h4]
  unfold Pure.ibHdrByte
  revert hidx htag
  generalize Pure.ibHdrTag5 remSlack = t
  intro hidx ht
  rw [tr32_ofNat64, tr32_ofNat64]
  have hfin : ∀ (i : Fin 32) (j : Fin 8),
      BitVec.truncate 8
        (BitVec.ofNat 32 (j.val <<< 5) + (BitVec.ofNat 32 i.val &&& 0x1f#32)) =
      BitVec.ofNat 8 ((i.val % 32) ||| (j.val <<< 5)) := by decide
  exact hfin ⟨idx, hidx⟩ ⟨t, ht⟩

private theorem ubfiz32_tag_le4_v4 {remSlack : Nat} (h1 : 1 ≤ remSlack) (h4 : remSlack ≤ 4) :
    BitVec.zeroExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 remSlack) &&& 7#32) <<< 5) =
    BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack <<< 5) := by
  have htag : Pure.ibHdrTag5 remSlack = remSlack := by
    unfold Pure.ibHdrTag5
    have hne : (remSlack == 0) = false := beq_false_of_ne (by omega)
    simp [hne, h4]
  rw [htag]
  rcases (by omega : remSlack = 1 ∨ remSlack = 2 ∨ remSlack = 3 ∨ remSlack = 4) with rfl | rfl | rfl | rfl <;> rfl

/-! ## 2. `BLK 52 -> 53`: IB `[p - 3]` Tag Write & Return -/

/-- V4 `BLK 52 -> 53`: writes `[p - 3] := ibHdrByte idx remSlack`, merges the 4-byte IB header at
    `p - 4`, and returns `p` in `x0`. -/
theorem step_ret_blk52 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {R : SepProp} {p : BitVec 64} {idx remSlack offset16 : Nat} {oldB : BitVec 8}
    (hidx : idx < 32)
    (hpost : (ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗ R) ⊢
      post [.int .w64 p]) :
    (ptsTo (p - 4#64) .full [0#8] ∗
      ptsToU8 (p - 3#64) .full oldB ∗
      ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ R) ⊢
      miWp envCtx cfg ab post tailPost onExit 52
        [.int .w64 p, .int .w64 (BitVec.ofNat 64 idx),
         .int .w64 (BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack <<< 5))] := by
  have hbyte := ibHdr_byte_calc_v4 (remSlack := remSlack) hidx
  have hneg3 := (bv_sub_steps p).2.2.2.2.2.2.1
  have hhdr_merge :
      (ptsTo (p - 4#64) .full [0#8] ∗
        ptsToU8 (p - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
        ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16))) =
      ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) := by
    have hm2 := ptsTo_append (addr := p - 3#64) (dq := .full)
      (bs1 := [Pure.ibHdrByte idx remSlack]) (bs2 := leBytes16 (BitVec.ofNat 16 offset16))
      (by simp [leBytes16])
    have hm1 := ptsTo_append (addr := p - 4#64) (dq := .full)
      (bs1 := [0#8]) (bs2 := [Pure.ibHdrByte idx remSlack] ++ leBytes16 (BitVec.ofNat 16 offset16))
      (by simp [leBytes16])
    dsimp only [List.length] at hm1 hm2
    unfold Pure.ibHeaderBytes ptsToU8
    have heq : [0#8, Pure.ibHdrByte idx remSlack] ++ leBytes16 (BitVec.ofNat 16 offset16) =
        [0#8] ++ ([Pure.ibHdrByte idx remSlack] ++ leBytes16 (BitVec.ofNat 16 offset16)) := rfl
    rw [heq, hm1, (bv_sub_steps p).1, hm2, (bv_sub_steps p).2.1]
  wp_erased_enter_l2
  mi_v4_pures
  let rSt : SepProp :=
    ptsTo (p - 4#64) .full [0#8] ∗
    ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ R
  refine Entails.trans (Q := ptsToU8 (p - 3#64) .full oldB ∗ rSt)
    (by dsimp only [rSt]; sep_perm)
    (wpOps_store_u8_erased (newV := Pure.ibHdrByte idx remSlack)
      (by dsimp only [mi_envGet_zero, mi_envGet_succ, Val.as64]; exact hneg3)
      (by dsimp only [mi_envGet_zero]; rw [hbyte]) ?_)
  apply wpOps_nil_erased
  refine mi_wpTerm_br_eq (argVals := [.int .w64 p]) rfl ?_
  wp_erased_enter_l2
  apply wpOps_nil_erased
  apply wpTerm_ret_erased
  dsimp only [envGetList, List.map, mi_envGet_zero]
  refine Entails.trans ?_ hpost
  rw [← hhdr_merge]; dsimp only [rSt]; sep_perm

/-! ## 3. `BLK 54 -> 52 -> 53`: Small-Slack Tag (`1 ≤ remSlack ≤ 4`) -/

/-- V4 `BLK 54 -> 52 -> 53`: reloads `[p - 3]` (`idx`), shifts `remSlack` (`1 ≤ remSlack ≤ 4`)
    into the upper 3 bits of the IB tag, and enters `step_ret_blk52`. -/
theorem step_ib_blk54 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {R : SepProp} {p : BitVec 64} {idx remSlack offset16 : Nat}
    (hidx : idx < 32) (h1 : 1 ≤ remSlack) (h4 : remSlack ≤ 4)
    (hpost : (ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗ R) ⊢
      post [.int .w64 p]) :
    (ptsTo (p - 4#64) .full [0#8] ∗
      ptsToU8 (p - 3#64) .full (BitVec.ofNat 8 idx) ∗
      ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ R) ⊢
      miWp envCtx cfg ab post tailPost onExit 54
        [.int .w64 p, .int .w64 (BitVec.ofNat 64 remSlack)] := by
  have hneg3 := (bv_sub_steps p).2.2.2.2.2.2.1
  have hze := ze64_ofNat8_lt256 (by omega : idx < 256)
  have htag := ubfiz32_tag_le4_v4 h1 h4
  wp_erased_enter_l2
  mi_v4_pures
  let rLd : SepProp :=
    ptsTo (p - 4#64) .full [0#8] ∗
    ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ R
  refine Entails.trans (Q := ptsToU8 (p - 3#64) .full (BitVec.ofNat 8 idx) ∗ rLd)
    (by dsimp only [rLd]; sep_perm)
    (wpOps_load_u8_erased (by dsimp only [mi_envGet_zero, Val.as64]; exact hneg3) ?_)
  mi_v4_pures
  apply wpOps_nil_erased
  refine mi_wpTerm_br_eq
    (argVals := [.int .w64 p, .int .w64 (BitVec.ofNat 64 idx),
                 .int .w64 (BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack <<< 5))])
    (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]; rw [hze, htag]) ?_
  refine Entails.trans (by dsimp only [rLd]; sep_perm)
    (step_ret_blk52 (oldB := BitVec.ofNat 8 idx) hidx hpost)

/-! ## 4. `BLK 51 -> 52 -> 53`: Large-Slack Footer (`5 ≤ remSlack`) -/

/-- V4 `BLK 51 -> 52 -> 53`: writes `[slotEnd - 5] := 0#8` and `[slotEnd - 4] := remSlack`
    (u32 LE), reloads `[p - 3]` (`idx`), and enters `step_ret_blk52` with tag `5 <<< 5 = 0xa0`. -/
theorem step_ib_blk51 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {R : SepProp} {p pEnd slotEnd : BitVec 64} {idx remSlack offset16 : Nat}
    (hidx : idx < 32)
    (h5 : 5 ≤ remSlack) (hrem_lt : remSlack < 2 ^ 31)
    (hend_eq : pEnd + BitVec.ofNat 64 remSlack = slotEnd)
    (hpost : (ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotSuffixSep pEnd slotEnd remSlack ∗ R) ⊢
      post [.int .w64 p]) :
    (ptsTo (p - 4#64) .full [0#8] ∗
      ptsToU8 (p - 3#64) .full (BitVec.ofNat 8 idx) ∗
      ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
      ptsTo pEnd .full [0#8] ∗
      ptsToUninit (pEnd + 1#64) (remSlack - 1) ∗ R) ⊢
      miWp envCtx cfg ab post tailPost onExit 51
        [.int .w64 p, .int .w64 (BitVec.ofNat 64 remSlack), .int .w64 slotEnd] := by
  have hneg3 := (bv_sub_steps p).2.2.2.2.2.2.1
  have hneg4_e := (bv_sub_steps slotEnd).2.2.2.2.2.1
  have hneg5_e := (bv_sub_steps slotEnd).2.2.2.2.1
  have hze := ze64_ofNat8_lt256 (by omega : idx < 256)
  have htr32 := tr32_ofNat64 remSlack
  have htag5 : (0xa0#64 : BitVec 64) = BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack <<< 5) := by
    unfold Pure.ibHdrTag5
    have hne : (remSlack == 0) = false := beq_false_of_ne (by omega)
    have hgt4 : ¬(remSlack ≤ 4) := by omega
    simp [hne, hgt4]
  have hrem_le64 : remSlack ≤ 2 ^ 64 := by omega
  by_cases h5eq : remSlack = 5
  · subst h5eq
    have he5 : pEnd = slotEnd - 5#64 := by rw [← hend_eq]; bv_omega
    have he4 : pEnd + 1#64 = slotEnd - 4#64 := by rw [he5]; bv_omega
    have hsuf5 :
        (ptsTo (slotEnd - 5#64) .full [0#8] ∗
          ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 5)) =
        activeSlotSuffixSep pEnd slotEnd 5 := by
      unfold activeSlotSuffixSep ptsToU32
      have hm := ptsTo_append (addr := slotEnd - 5#64) (dq := .full)
        (bs1 := [0#8]) (bs2 := leBytes32 (BitVec.ofNat 32 5)) (by simp [leBytes32])
      dsimp only [List.length] at hm
      rw [he5, (show ([0#8] ++ leBytes32 (BitVec.ofNat 32 5)) = [0#8] ++ leBytes32 5#32 from rfl),
        hm, (bv_sub_steps slotEnd).2.2.2.1]
      simp [leBytes32]
    wp_erased_enter_l2
    mi_v4_pures
    let r1 : SepProp :=
      ptsTo (p - 4#64) .full [0#8] ∗
      ptsToU8 (p - 3#64) .full (BitVec.ofNat 8 idx) ∗
      ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
      ptsToUninit (slotEnd - 4#64) 4 ∗ R
    refine Entails.trans (Q := ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ r1)
      (by dsimp only [r1]; rw [← he5, ← he4]; sep_perm)
      (wpOps_store_u8_erased (newV := 0#8) (by dsimp only [mi_envGet_zero, mi_envGet_succ, Val.as64]; exact hneg5_e) rfl ?_)
    mi_v4_pures
    let r2 : SepProp :=
      ptsTo (slotEnd - 5#64) .full [0#8] ∗
      ptsTo (p - 4#64) .full [0#8] ∗
      ptsToU8 (p - 3#64) .full (BitVec.ofNat 8 idx) ∗
      ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ R
    refine Entails.trans (Q := ptsToUninit (slotEnd - 4#64) 4 ∗ r2)
      (by dsimp only [r1, r2]; sep_perm)
      (wpOps_store_uninit_u32_erased (newV := BitVec.ofNat 32 5)
        (by dsimp only [mi_envGet_zero, mi_envGet_succ, Val.as64]; exact hneg4_e)
        (by dsimp only [mi_envGet_zero]; rw [htr32]) ?_)
    mi_v4_pures
    let r3 : SepProp :=
      ptsTo (p - 4#64) .full [0#8] ∗
      ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
      activeSlotSuffixSep pEnd slotEnd 5 ∗ R
    refine Entails.trans (Q := ptsToU8 (p - 3#64) .full (BitVec.ofNat 8 idx) ∗ r3)
      (by dsimp only [r2, r3]; rw [← hsuf5]; sep_perm)
      (wpOps_load_u8_erased (by dsimp only [mi_envGet_zero, Val.as64]; exact hneg3) ?_)
    mi_v4_pures
    apply wpOps_nil_erased
    refine mi_wpTerm_br_eq
      (argVals := [.int .w64 p, .int .w64 (BitVec.ofNat 64 idx),
                   .int .w64 (BitVec.ofNat 64 (Pure.ibHdrTag5 5 <<< 5))])
      (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]; rw [hze, htag5]) ?_
    refine Entails.trans (by dsimp only [r3]; sep_perm)
      (step_ret_blk52 (oldB := BitVec.ofNat 8 idx) (R := activeSlotSuffixSep pEnd slotEnd 5 ∗ R) hidx hpost)
  · have h6 : 6 ≤ remSlack := by omega
    have hsplit : remSlack - 1 = (remSlack - 6) + (1 + 4) := by omega
    have h64_1 : (remSlack - 6) + (1 + 4) ≤ 2 ^ 64 := by omega
    have ha_e5 : (pEnd + 1#64) + BitVec.ofNat 64 (remSlack - 6) = slotEnd - 5#64 := by
      have h1 : BitVec.ofNat 64 (remSlack - 6) + 6#64 = BitVec.ofNat 64 remSlack := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : remSlack - 6 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]; omega
      rw [← hend_eq, ← h1]; bv_omega
    have hu_split :
        ptsToUninit (pEnd + 1#64) (remSlack - 1) =
        (ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
          ptsToUninit (slotEnd - 5#64) 1 ∗
          ptsToUninit (slotEnd - 4#64) 4) := by
      rw [hsplit, ptsToUninit_add h64_1, ha_e5, ptsToUninit_add (by decide : 1 + 4 ≤ 2 ^ 64),
        show (slotEnd - 5#64) + BitVec.ofNat 64 1 = slotEnd - 4#64 from (bv_sub_steps slotEnd).2.2.2.1]
    have hsuf6 :
        (ptsTo pEnd .full [0#8] ∗
          ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
          ptsTo (slotEnd - 5#64) .full [0#8] ∗
          ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack)) =
        activeSlotSuffixSep pEnd slotEnd remSlack := by
      unfold activeSlotSuffixSep ptsToU32
      have hne0 : (remSlack == 0) = false := beq_false_of_ne (by omega)
      have hgt4 : ¬(remSlack ≤ 4) := by omega
      have hne5 : (remSlack == 5) = false := beq_false_of_ne h5eq
      simp only [hne0, hgt4, hne5, Bool.false_eq_true, ↓reduceIte]
      have hm := ptsTo_append (addr := slotEnd - 5#64) (dq := .full)
        (bs1 := [0#8]) (bs2 := leBytes32 (BitVec.ofNat 32 remSlack)) (by simp [leBytes32])
      dsimp only [List.length] at hm
      rw [hm, (bv_sub_steps slotEnd).2.2.2.1]
    wp_erased_enter_l2
    mi_v4_pures
    let r1 : SepProp :=
      ptsTo (p - 4#64) .full [0#8] ∗
      ptsToU8 (p - 3#64) .full (BitVec.ofNat 8 idx) ∗
      ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
      ptsTo pEnd .full [0#8] ∗
      ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
      ptsToUninit (slotEnd - 4#64) 4 ∗ R
    refine Entails.trans (Q := ptsToUninit (slotEnd - 5#64) 1 ∗ r1)
      (by dsimp only [r1]; rw [hu_split]; sep_perm)
      (wpOps_store_uninit_u8_erased (newV := 0#8)
        (by dsimp only [mi_envGet_zero, mi_envGet_succ, Val.as64]; exact hneg5_e) rfl ?_)
    mi_v4_pures
    let r2 : SepProp :=
      ptsTo (slotEnd - 5#64) .full [0#8] ∗
      ptsTo (p - 4#64) .full [0#8] ∗
      ptsToU8 (p - 3#64) .full (BitVec.ofNat 8 idx) ∗
      ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
      ptsTo pEnd .full [0#8] ∗
      ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗ R
    refine Entails.trans (Q := ptsToUninit (slotEnd - 4#64) 4 ∗ r2)
      (by dsimp only [r1, r2]; sep_perm)
      (wpOps_store_uninit_u32_erased (newV := BitVec.ofNat 32 remSlack)
        (by dsimp only [mi_envGet_zero, mi_envGet_succ, Val.as64]; exact hneg4_e)
        (by dsimp only [mi_envGet_zero]; rw [htr32]) ?_)
    mi_v4_pures
    let r3 : SepProp :=
      ptsTo (p - 4#64) .full [0#8] ∗
      ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
      activeSlotSuffixSep pEnd slotEnd remSlack ∗ R
    refine Entails.trans (Q := ptsToU8 (p - 3#64) .full (BitVec.ofNat 8 idx) ∗ r3)
      (by dsimp only [r2, r3]; rw [← hsuf6]; sep_perm)
      (wpOps_load_u8_erased (by dsimp only [mi_envGet_zero, Val.as64]; exact hneg3) ?_)
    mi_v4_pures
    apply wpOps_nil_erased
    refine mi_wpTerm_br_eq
      (argVals := [.int .w64 p, .int .w64 (BitVec.ofNat 64 idx),
                   .int .w64 (BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack <<< 5))])
      (by dsimp only [envGetList, List.map, mi_envGet_zero, mi_envGet_succ]; rw [hze, htag5]) ?_
    refine Entails.trans (by dsimp only [r3]; sep_perm)
      (step_ret_blk52 (oldB := BitVec.ofNat 8 idx) (R := activeSlotSuffixSep pEnd slotEnd remSlack ∗ R) hidx hpost)

end VerifiedLibraries.Mallocng
end

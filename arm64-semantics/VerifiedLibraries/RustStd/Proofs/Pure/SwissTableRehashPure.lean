/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControl
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableControlOps
public import VerifiedLibraries.RustStd.Proofs.Pure.SwissTableModel

/-!
# Pure In-Place SwissTable Rehash Model & Invariant (`SwissTableRehashPure`)

ISA-free pure theory for `hashbrown::raw::RawTableInner::rehash_in_place` over arbitrary
`SwissTableState K V` tables (`2^k` buckets, `2 ≤ k ≤ 30`):

- Control-byte conversion (`rehashInitEntry`, `rehashConvPrefix`, 8-byte step, 4-bucket &
  `≥ 8`-bucket mirror refresh bridges).
- Same-group optimization predicate `rehashSameGroupTest` and its triangular-probe witness
  theorem `rehashSameGroup_witness`.
- Intermediate loop invariant `RehashInPlaceInv` tracking the logical control-byte array
  (`ctrlEntries`) and physical bucket array (`physEntries`) across all four transitions:
  `step_skip`, `step_sameGroup`, `step_moveEmpty`, `step_swapDeleted`, plus `of_tableInv`,
  `first_special_group`, `four_fallback`, and `finish` (recovering `SwissTableState.Inv` with
  zero tombstones and exact key-value preservation).

Depends only on `ProofLib.Pure` and sibling `Pure.SwissTable*` modules.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.SwissTable

open Arm64 AtomSep.Pure

/-! ## 1. Initial Control-Byte Conversion & Prefix Map -/

/-- Logical bucket state after Phase 1 (`convert_special_to_empty_and_full_to_deleted`):
    special buckets become `.empty`; full buckets become `.deleted` pending re-placement. -/
@[expose] def rehashInitEntry {K V : Type} : BucketEntry K V → BucketEntry K V
  | .empty => .empty
  | .deleted => .empty
  | .full _ _ => .deleted

@[simp] theorem rehashInitEntry_empty {K V : Type} :
    rehashInitEntry (BucketEntry.empty : BucketEntry K V) = .empty := rfl

@[simp] theorem rehashInitEntry_deleted {K V : Type} :
    rehashInitEntry (BucketEntry.deleted : BucketEntry K V) = .empty := rfl

@[simp] theorem rehashInitEntry_full {K V : Type} (k : K) (v : V) :
    rehashInitEntry (BucketEntry.full k v) = .deleted := rfl

theorem ctrlByte_rehashInitEntry {K V : Type} (hash : K → BitVec 64) (e : BucketEntry K V) :
    (rehashInitEntry e).ctrlByte hash = rehashCtrlByte (e.ctrlByte hash) := by
  cases e <;> simp [rehashInitEntry, BucketEntry.ctrlByte]

theorem map_ctrlByte_rehashInitEntry {K V : Type} (hash : K → BitVec 64)
    (entries : List (BucketEntry K V)) :
    (entries.map rehashInitEntry).map (BucketEntry.ctrlByte hash) =
      (entries.map (BucketEntry.ctrlByte hash)).map rehashCtrlByte := by
  induction entries with
  | nil => rfl
  | cons e es ih => simp [ctrlByte_rehashInitEntry, ih]

/-- Prefix-converted control bytes during the 8-byte SIMD conversion loop. -/
@[expose] def rehashConvPrefix (bs : List (BitVec 8)) (len : Nat) : List (BitVec 8) :=
  (bs.take len).map rehashCtrlByte ++ bs.drop len

@[simp] theorem rehashConvPrefix_zero (bs : List (BitVec 8)) : rehashConvPrefix bs 0 = bs := by
  simp [rehashConvPrefix]

@[simp] theorem rehashConvPrefix_length (bs : List (BitVec 8)) (len : Nat) :
    (rehashConvPrefix bs len).length = bs.length := by
  simp [rehashConvPrefix, List.length_take, List.length_drop]; omega

theorem rehashConvPrefix_drop_self (bs : List (BitVec 8)) {off : Nat} (h : off ≤ bs.length) :
    (rehashConvPrefix bs off).drop off = bs.drop off := by
  unfold rehashConvPrefix
  have htlen : ((bs.take off).map rehashCtrlByte).length = off := by simp; omega
  have hd := List.drop_append_length (l₁ := (bs.take off).map rehashCtrlByte) (l₂ := bs.drop off)
  rwa [htlen] at hd

theorem rehashConvPrefix_take_self (bs : List (BitVec 8)) (off : Nat) :
    (rehashConvPrefix bs off).take off = (bs.take off).map rehashCtrlByte := by
  by_cases h : off ≤ bs.length
  · unfold rehashConvPrefix
    have htlen : ((bs.take off).map rehashCtrlByte).length = off := by simp; omega
    have ht := List.take_append_length (l₁ := (bs.take off).map rehashCtrlByte) (l₂ := bs.drop off)
    rwa [htlen] at ht
  · have hc : (rehashConvPrefix bs off).length ≤ off := by rw [rehashConvPrefix_length]; omega
    have hb : bs.length ≤ off := by omega
    rw [List.take_of_length_le hc, List.take_of_length_le hb]
    unfold rehashConvPrefix
    rw [List.take_of_length_le hb, List.drop_of_length_le hb, List.append_nil]

theorem leWord64_rehashConvPrefix_self (bs : List (BitVec 8)) {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    leWord64 (rehashConvPrefix bs off) off = leWord64 bs off := by
  have hd := rehashConvPrefix_drop_self bs (off := off) (by omega)
  have hget : ∀ j : Nat, (rehashConvPrefix bs off).getD (off + j) 0#8 = bs.getD (off + j) 0#8 := by
    intro j
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        ← List.getElem?_drop, ← List.getElem?_drop, hd]
  have hget0 : (rehashConvPrefix bs off).getD off 0#8 = bs.getD off 0#8 := by
    simpa only [Nat.add_zero] using hget 0
  unfold leWord64 word64OfBytesLE word32OfBytesLE
  simp only [Nat.add_assoc, hget, hget0]

private theorem take_add_eq_take_append_drop_take {α : Type} (xs : List α) (a b : Nat) :
    xs.take (a + b) = xs.take a ++ (xs.drop a).take b := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a => simp [Nat.succ_add, ih a]

theorem rehashConvPrefix_step_eight (bs : List (BitVec 8)) {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    writeSlice (rehashConvPrefix bs off) off ((leBytes64 (leWord64 bs off)).map rehashCtrlByte) =
      rehashConvPrefix bs (off + 8) := by
  dsimp only [writeSlice]
  have hplen : ((leBytes64 (leWord64 bs off)).map rehashCtrlByte).length = 8 := by simp
  rw [hplen, rehashConvPrefix_take_self]
  have hd8 : (rehashConvPrefix bs off).drop (off + 8) = bs.drop (off + 8) := by
    rw [← List.drop_drop, rehashConvPrefix_drop_self bs (by omega), List.drop_drop]
  rw [hd8]
  have hw : leBytes64 (leWord64 bs off) = (bs.drop off).take 8 :=
    leBytes64_word64OfBytesLE hbnd
  rw [hw, ← List.map_append, ← take_add_eq_take_append_drop_take]
  rfl

theorem mirrorCtrlBytes_take_buckets {k : Nat} {primary : List (BitVec 8)}
    (hk3 : 3 ≤ k) (hp : primary.length = 2 ^ k) :
    (mirrorCtrlBytes (2 ^ k) primary).take (2 ^ k) = primary := by
  have hpow8 : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk3
  dsimp only [mirrorCtrlBytes]
  rw [ite_eq_right (by omega : 2 ^ k ≠ 4)]
  have ht := List.take_append_length (l₁ := primary) (l₂ := primary.take 8)
  rwa [hp] at ht

/-! ## 2. Same-Group Optimization & Triangular-Probe Preservation -/

/-- Exact AArch64 same-group predicate
    `(((newIdx - h1Pos) ^ (scanIdx - h1Pos)) & (buckets - 1)) < 8` in `rehash_in_place`. -/
@[expose] def rehashSameGroupTest (buckets scanIdx h1Pos newIdx : Nat) : Bool :=
  decide ((((BitVec.ofNat 64 newIdx - BitVec.ofNat 64 h1Pos) ^^^
            (BitVec.ofNat 64 scanIdx - BitVec.ofNat 64 h1Pos)) &&&
           BitVec.ofNat 64 (buckets - 1)).toNat < 8)

theorem decide_lt8_eq_rehashSameGroupTest (buckets scanIdx h1Pos newIdx : Nat) :
    decide
      ((((BitVec.ofNat 64 newIdx - BitVec.ofNat 64 h1Pos) ^^^
         (BitVec.ofNat 64 scanIdx - BitVec.ofNat 64 h1Pos)) &&&
        BitVec.ofNat 64 (buckets - 1)) < 8#64) =
      rehashSameGroupTest buckets scanIdx h1Pos newIdx := by
  unfold rehashSameGroupTest; simp [BitVec.lt_def]

theorem rehashSameGroupTest_of_four (scanIdx h1Pos newIdx : Nat) :
    rehashSameGroupTest 4 scanIdx h1Pos newIdx = true := by
  unfold rehashSameGroupTest
  let x := (BitVec.ofNat 64 newIdx - BitVec.ofNat 64 h1Pos) ^^^
           (BitVec.ofNat 64 scanIdx - BitVec.ofNat 64 h1Pos)
  change decide ((x &&& BitVec.ofNat 64 (2 ^ 2 - 1)).toNat < 8) = true
  rw [and_bucketMask_toNat x (by decide : 2 ≤ 63)]
  have hlt : x.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  exact decide_eq_true (by omega)

theorem rehashSameGroupTest_false_ne {k scanIdx h1Pos newIdx : Nat}
    (hk2 : 2 ≤ k) (hfalse : rehashSameGroupTest (2 ^ k) scanIdx h1Pos newIdx = false) :
    3 ≤ k ∧ newIdx ≠ scanIdx := by
  have hk3 : 3 ≤ k := by
    apply Classical.byContradiction; intro hlt
    obtain rfl : k = 2 := by omega
    rw [rehashSameGroupTest_of_four] at hfalse
    exact Bool.noConfusion hfalse
  refine ⟨hk3, ?_⟩
  rintro rfl
  unfold rehashSameGroupTest at hfalse
  simp at hfalse

private theorem sub_and_pow2_sub1_toNat {k a b : Nat}
    (hk30 : k ≤ 30) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    ((BitVec.ofNat 64 a - BitVec.ofNat 64 b) &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat =
      (a + 2 ^ k - b) % 2 ^ k := by
  rw [and_bucketMask_toNat _ (by omega : k ≤ 63), BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30
  change ((2 ^ 64 - b % 2 ^ 64 + a % 2 ^ 64) % 2 ^ 64) % 2 ^ k = (a + 2 ^ k - b) % 2 ^ k
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  by_cases hba : b ≤ a
  · rw [show (2 ^ 64 - b + a) % 2 ^ 64 = a - b by omega,
        show a + 2 ^ k - b = (a - b) + 2 ^ k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - b + a < 2 ^ 64)]
    have hm : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add]; congr 1; omega
    cases hq : 2 ^ (64 - k) with
    | zero => rw [hq, Nat.mul_zero] at hm; omega
    | succ q =>
      rw [hq, Nat.mul_succ] at hm
      rw [show 2 ^ 64 - b + a = (a + 2 ^ k - b) + 2 ^ k * q by omega, Nat.add_mul_mod_self_left]

private theorem bv_xor_and_distrib (x y m : BitVec 64) :
    (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
      BitVec.getLsbD_and, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases m.getLsbD i <;> rfl

private theorem div8_eq_of_xor_lt8 {u v : BitVec 64} (hlt : (u ^^^ v).toNat < 8) :
    u.toNat / 8 = v.toNat / 8 := by
  have hshr : u >>> 3 = v >>> 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
    by_cases h64 : 3 + i < 64
    · have hxor_f : (u ^^^ v).getLsbD (3 + i) = false := by
        have hrepr : u ^^^ v = BitVec.ofNat 64 (u ^^^ v).toNat := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u ^^^ v).isLt]
        rw [hrepr, BitVec.getLsbD_ofNat]
        have hp : 2 ^ 3 ≤ 2 ^ (3 + i) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        rw [Nat.testBit_lt_two_pow (by omega), Bool.and_false]
      rw [BitVec.getLsbD_xor] at hxor_f
      cases hu : u.getLsbD (3 + i) <;> cases hv : v.getLsbD (3 + i) <;> simp [hu, hv] at hxor_f ⊢
    · rw [BitVec.getLsbD_of_ge u (3 + i) (by omega), BitVec.getLsbD_of_ge v (3 + i) (by omega)]
  have htn := congrArg BitVec.toNat hshr
  rwa [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
       Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at htn

private theorem eight_mul_mod_eight_mul (t P : Nat) (hP : 0 < P) :
    (8 * t) % (8 * P) = 8 * (t % P) := by
  have ht : t = t % P + P * (t / P) := by have := (Nat.div_add_mod t P).symm; omega
  have h8t : 8 * t = 8 * (t % P) + (8 * P) * (t / P) := by
    conv => lhs; rw [ht]; rw [Nat.left_distrib, ← Nat.mul_assoc]
  rw [h8t, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt t hP; omega)]

/-- If `newIdx` lies in the same 8-byte probe group as `scanIdx` (from `hash`), then `scanIdx`
    inherits the exact same special-free prefix of probe groups. -/
theorem rehashSameGroup_witness {k scanIdx newIdx : Nat} {primary : List (BitVec 8)}
    (hash : BitVec 64)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30)
    (hlen : primary.length = 2 ^ k)
    (hscan : scanIdx < 2 ^ k) (hnew : newIdx < 2 ^ k)
    (hsame : rehashSameGroupTest (2 ^ k) scanIdx (hash.toNat % 2 ^ k) newIdx = true)
    (hreach :
      k = 2 ∨
      ∃ step lane : Nat,
        step < 2 ^ k ∧ lane < 8 ∧
        (probeGroupPos hash (2 ^ k) step + lane) % 2 ^ k = newIdx ∧
        (∀ s l : Nat, s < step → l < 8 →
          isSpecialTag (groupLaneByte primary (probeGroupPos hash (2 ^ k) s) l) = false)) :
    ∃ step' lane' : Nat,
      step' < 2 ^ k ∧ lane' < 8 ∧
      ¬ (2 ^ k = 4 ∧
          4 ≤ probeGroupPos hash (2 ^ k) step' + lane' ∧
          probeGroupPos hash (2 ^ k) step' + lane' < 8) ∧
      (probeGroupPos hash (2 ^ k) step' + lane') % 2 ^ k = scanIdx ∧
      (∀ s l : Nat, s < step' → l < 8 →
        isSpecialTag (groupLaneByte primary (probeGroupPos hash (2 ^ k) s) l) = false) := by
  by_cases hk_eq2 : k = 2
  · subst hk_eq2
    have hpos0 : probeGroupPos hash 4 0 < 4 := by
      rw [probeGroupPos_zero]; exact Nat.mod_lt _ (by decide)
    have ⟨hl_lt, hnot_pad, hmod4, _⟩ :=
      four_window_covers_bucket (primary := primary) hlen hpos0 hscan
    exact ⟨0, _, by decide, hl_lt, fun ⟨_, hlo, hhi⟩ => hnot_pad ⟨hlo, hhi⟩, hmod4,
      fun _ _ hs _ => False.elim (by omega)⟩
  · rcases hreach with rfl | ⟨step, lane, hstep, hlane, hmod_new, hprev⟩
    · exact False.elim (hk_eq2 rfl)
    · have hk3 : 3 ≤ k := by omega
      let B := 2 ^ k
      let P := 2 ^ (k - 3)
      have hP_pos : 0 < P := Nat.two_pow_pos (k - 3)
      have hB_eq : B = 8 * P := by
        dsimp only [B, P]; conv => lhs; rw [show k = 3 + (k - 3) by omega, Nat.pow_add]
      let h1Pos := hash.toNat % B
      have hh1_lt : h1Pos < B := Nat.mod_lt _ (Nat.two_pow_pos k)
      unfold rehashSameGroupTest at hsame
      have hlt8 := of_decide_eq_true hsame
      rw [bv_xor_and_distrib] at hlt8
      let u := (BitVec.ofNat 64 newIdx - BitVec.ofNat 64 h1Pos) &&& BitVec.ofNat 64 (B - 1)
      let v := (BitVec.ofNat 64 scanIdx - BitVec.ofNat 64 h1Pos) &&& BitVec.ofNat 64 (B - 1)
      have hu_nat : u.toNat = (newIdx + B - h1Pos) % B :=
        sub_and_pow2_sub1_toNat hk30 hnew hh1_lt
      have hv_nat : v.toNat = (scanIdx + B - h1Pos) % B :=
        sub_and_pow2_sub1_toNat hk30 hscan hh1_lt
      have hdiv_eq : ((newIdx + B - h1Pos) % B) / 8 = ((scanIdx + B - h1Pos) % B) / 8 := by
        rw [← hu_nat, ← hv_nat]; exact div8_eq_of_xor_lt8 hlt8
      have hpos_mod : (hash.toNat + 8 * triNum step) % B = (h1Pos + 8 * (triNum step % P)) % B := by
        dsimp only [h1Pos]; rw [hB_eq, Nat.add_mod, eight_mul_mod_eight_mul (triNum step) P hP_pos]
      have hu_decomp : (newIdx + B - h1Pos) % B = 8 * (triNum step % P) + lane := by
        rw [← hmod_new, probeGroupPos_eq_triNum]
        have hlhs_mod : ((hash.toNat + 8 * triNum step) % B + lane) % B =
            ((8 * (triNum step % P) + lane) + h1Pos) % B := by
          rw [hpos_mod, Nat.mod_add_mod]; congr 1; omega
        rw [hlhs_mod,
            show ((8 * (triNum step % P) + lane) + h1Pos) % B + B - h1Pos =
              ((8 * (triNum step % P) + lane) + h1Pos + B - h1Pos) -
                B * (((8 * (triNum step % P) + lane) + h1Pos) / B) by
              have hdm := Nat.div_add_mod ((8 * (triNum step % P) + lane) + h1Pos) B
              have hrem := Nat.mod_lt ((8 * (triNum step % P) + lane) + h1Pos) (Nat.two_pow_pos k)
              omega]
        have hlt_B : 8 * (triNum step % P) + lane < B := by
          have := Nat.mod_lt (triNum step) hP_pos; omega
        by_cases hwrap : (8 * (triNum step % P) + lane) + h1Pos < B
        · rw [Nat.div_eq_of_lt hwrap, Nat.mul_zero, Nat.sub_zero,
              show (8 * (triNum step % P) + lane) + h1Pos + B - h1Pos =
                (8 * (triNum step % P) + lane) + B by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hlt_B]
        · have hdiv1 : ((8 * (triNum step % P) + lane) + h1Pos) / B = 1 := by
            apply Nat.le_antisymm
            · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
            · exact Nat.div_pos (by omega) (by omega)
          rw [hdiv1, Nat.mul_one,
              show (8 * (triNum step % P) + lane) + h1Pos + B - h1Pos - B =
                8 * (triNum step % P) + lane by omega,
              Nat.mod_eq_of_lt hlt_B]
      have hu_div8 : ((newIdx + B - h1Pos) % B) / 8 = triNum step % P := by rw [hu_decomp]; omega
      let lane' := ((scanIdx + B - h1Pos) % B) % 8
      have hlane'_lt : lane' < 8 := Nat.mod_lt _ (by decide)
      have hv_decomp : (scanIdx + B - h1Pos) % B = 8 * (triNum step % P) + lane' := by
        have hdm := (Nat.div_add_mod ((scanIdx + B - h1Pos) % B) 8).symm
        rwa [← hdiv_eq, hu_div8] at hdm
      have hnot_four : ¬ (B = 4 ∧ 4 ≤ probeGroupPos hash B step + lane' ∧
          probeGroupPos hash B step + lane' < 8) := by
        rintro ⟨hb4_eq, _⟩
        have : 8 ≤ B := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk3)
        omega
      refine ⟨step, lane', hstep, hlane'_lt, hnot_four, ?_, hprev⟩
      change (probeGroupPos hash B step + lane') % B = scanIdx
      rw [probeGroupPos_eq_triNum, hpos_mod, Nat.mod_add_mod, Nat.add_assoc, ← hv_decomp,
          Nat.add_mod_mod, show h1Pos + (scanIdx + B - h1Pos) = scanIdx + B by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hscan]

private theorem groupLaneByte_nonSpecial_set_special {primary : List (BitVec 8)} {idx : Nat}
    (b' : BitVec 8) (hidx : idx < primary.length)
    (hspec : isSpecialTag (primary[idx]'hidx) = true)
    {pos lane : Nat}
    (hns : isSpecialTag (groupLaneByte primary pos lane) = false) :
    isSpecialTag (groupLaneByte (primary.set idx b') pos lane) = false := by
  rw [groupLaneByte_set b' hidx pos lane]
  by_cases hpad : primary.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8
  · exfalso
    rw [groupLaneByte_of_four_pad hpad.1 hpad.2.1 hpad.2.2, tagEmpty_isSpecialTag] at hns
    exact Bool.noConfusion hns
  · rw [ite_eq_right hpad]
    by_cases hhit : (pos + lane) % primary.length = idx
    · exfalso
      have hgl : groupLaneByte primary pos lane = primary[idx]'hidx := by
        dsimp only [groupLaneByte]
        rw [ite_eq_right hpad, hhit, List.getElem?_eq_getElem hidx, Option.getD_some]
      rw [hgl, hspec] at hns
      exact Bool.noConfusion hns
    · rw [ite_eq_right hhit]; exact hns

/-! ## 3. General `RehashInPlaceInv` & Transition Lemmas -/

private theorem mem_filterMap_key?_iff {K V : Type} {xs : List (BucketEntry K V)} {k : K} :
    k ∈ xs.filterMap BucketEntry.key? ↔ ∃ (i : Nat) (v : V), xs[i]? = some (.full k v) := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    cases hd with
    | empty =>
      simp only [List.filterMap_cons, BucketEntry.key?, ih]
      constructor
      · rintro ⟨i, v, hi⟩; exact ⟨i + 1, v, by simpa using hi⟩
      · rintro ⟨i, v, hi⟩; cases i with
        | zero => simp at hi
        | succ i => exact ⟨i, v, by simpa using hi⟩
    | deleted =>
      simp only [List.filterMap_cons, BucketEntry.key?, ih]
      constructor
      · rintro ⟨i, v, hi⟩; exact ⟨i + 1, v, by simpa using hi⟩
      · rintro ⟨i, v, hi⟩; cases i with
        | zero => simp at hi
        | succ i => exact ⟨i, v, by simpa using hi⟩
    | full k0 v0 =>
      simp only [List.filterMap_cons, BucketEntry.key?, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, v, hi⟩)
        · exact ⟨0, v0, rfl⟩
        · exact ⟨i + 1, v, by simpa using hi⟩
      · rintro ⟨i, v, hi⟩; cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq, BucketEntry.full.injEq] at hi
                  exact Or.inl hi.1.symm
        | succ i => exact Or.inr ⟨i, v, by simpa using hi⟩

private theorem nodup_filterMap_key?_of_unique {K V : Type} :
    ∀ {xs : List (BucketEntry K V)},
      (∀ {i j : Nat} {k : K} {v₁ v₂ : V},
        xs[i]? = some (.full k v₁) → xs[j]? = some (.full k v₂) → i = j) →
      (xs.filterMap BucketEntry.key?).Nodup
  | [], _ => List.nodup_nil
  | hd :: tl, huniq => by
    have htl : (tl.filterMap BucketEntry.key?).Nodup :=
      nodup_filterMap_key?_of_unique fun hi hj =>
        Nat.succ.inj (huniq (i := _ + 1) (j := _ + 1) (by simpa using hi) (by simpa using hj))
    cases hd with
    | empty => simpa [List.filterMap_cons, BucketEntry.key?] using htl
    | deleted => simpa [List.filterMap_cons, BucketEntry.key?] using htl
    | full k0 v0 =>
      simp only [List.filterMap_cons, BucketEntry.key?, List.nodup_cons]
      refine ⟨fun hmem => ?_, htl⟩
      obtain ⟨j, v', hj⟩ := mem_filterMap_key?_iff.mp hmem
      have h0 : (0 : Nat) = j + 1 := huniq (i := 0) (j := j + 1) rfl (by simpa using hj)
      omega

private theorem getElem?_set_eq_ite {α : Type} (xs : List α) (i j : Nat) (x : α)
    (hi : i < xs.length) :
    (xs.set i x)[j]? = if i = j then some x else xs[j]? := by
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, List.getElem?_eq_getElem (by simp [hi]), List.getElem_set_self]
  · rw [ite_eq_right hij]
    by_cases hj : j < xs.length
    · rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem_set_ne hij,
          List.getElem?_eq_getElem hj]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

private theorem exists_of_countP_pos {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, 0 < xs.countP p → ∃ i : Nat, ∃ hlt : i < xs.length, p (xs[i]'hlt) = true
  | [], h => by simp at h
  | x :: tl, h => by
    by_cases hpx : p x = true
    · exact ⟨0, by simp, hpx⟩
    · simp only [List.countP_cons, hpx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨i, hlt, hi⟩ := exists_of_countP_pos h
      exact ⟨i + 1, Nat.succ_lt_succ hlt, hi⟩

private theorem first_witness_le {P : Nat → Prop} :
    ∀ {bound : Nat}, (∃ s ≤ bound, P s) → ∃ s ≤ bound, P s ∧ ∀ t < s, ¬ P t
  | 0, ⟨s, hs, hps⟩ => by
    obtain rfl : s = 0 := by omega
    exact ⟨0, Nat.le_refl 0, hps, fun _ ht => False.elim (by omega)⟩
  | bound + 1, ⟨s, hs, hps⟩ => by
    by_cases hex : ∃ s' ≤ bound, P s'
    · obtain ⟨s₀, hs₀, hps₀, hmin⟩ := first_witness_le hex
      exact ⟨s₀, by omega, hps₀, hmin⟩
    · obtain rfl : s = bound + 1 := Classical.byContradiction fun hne => hex ⟨s, by omega, hps⟩
      exact ⟨bound + 1, Nat.le_refl _, hps, fun t ht hpt => hex ⟨t, by omega, hpt⟩⟩

/-- Intermediate loop invariant for `RawTableInner::rehash_in_place` over arbitrary `K V`. -/
@[expose] def RehashInPlaceInv {K V : Type} (hash : K → BitVec 64) (k : Nat)
    (ctrlEntries physEntries origEntries : List (BucketEntry K V)) (scanIdx : Nat) : Prop :=
  2 ≤ k ∧ k ≤ 30 ∧
  ctrlEntries.length = 2 ^ k ∧
  physEntries.length = 2 ^ k ∧
  scanIdx ≤ 2 ^ k ∧
  origEntries.countP BucketEntry.isFull ≤ bucketToGrowthLeft (2 ^ k) ∧
  physEntries.countP BucketEntry.isFull = origEntries.countP BucketEntry.isFull ∧
  (physEntries.filterMap BucketEntry.key?).Nodup ∧
  (∀ (key : K) (val : V),
    (∃ i : Nat, physEntries[i]? = some (.full key val)) ↔
    (∃ i : Nat, origEntries[i]? = some (.full key val))) ∧
  (∀ j : Nat, (hc : j < ctrlEntries.length) → (hp : j < physEntries.length) →
    match ctrlEntries[j]'hc with
    | .empty => (physEntries[j]'hp).isFull = false
    | .deleted => scanIdx ≤ j ∧ (physEntries[j]'hp).isFull = true
    | .full key val =>
      physEntries[j]'hp = .full key val ∧
      ∃ step lane : Nat,
        step < 2 ^ k ∧ lane < 8 ∧
        ¬ (2 ^ k = 4 ∧ 4 ≤ probeGroupPos (hash key) (2 ^ k) step + lane ∧
            probeGroupPos (hash key) (2 ^ k) step + lane < 8) ∧
        (probeGroupPos (hash key) (2 ^ k) step + lane) % 2 ^ k = j ∧
        (∀ s l : Nat, s < step → l < 8 →
          isSpecialTag (groupLaneByte (ctrlEntries.map (BucketEntry.ctrlByte hash))
            (probeGroupPos (hash key) (2 ^ k) s) l) = false))

theorem RehashInPlaceInv_of_tableInv {K V : Type} {hash : K → BitVec 64}
    {st : SwissTableState K V} (hinv : st.Inv hash) (hne : st.entries ≠ []) :
    ∃ k : Nat,
      2 ≤ k ∧ k ≤ 30 ∧ st.entries.length = 2 ^ k ∧
      st.items = st.entries.countP BucketEntry.isFull ∧
      RehashInPlaceInv hash k (st.entries.map rehashInitEntry) st.entries st.entries 0 := by
  rcases hinv with ⟨hnil, _⟩ | ⟨k, hk2, hk30, hlen, hitems, hgl, hnd, _⟩
  · exact absurd hnil hne
  · refine ⟨k, hk2, hk30, hlen, hitems, hk2, hk30, by simp [hlen], hlen, Nat.zero_le _,
      by omega, rfl, hnd, fun _ _ => Iff.rfl, ?_⟩
    intro j hc hp
    rw [List.getElem_map]
    cases st.entries[j]'hp <;> simp [rehashInitEntry, BucketEntry.isFull]

/-- Unconditional initial-state non-vacuity witness for `RehashInPlaceInv` on an empty 4-bucket
    table (`k = 2`). -/
theorem RehashInPlaceInv_init {K V : Type} (hash : K → BitVec 64) :
    RehashInPlaceInv hash 2
      ((List.replicate 4 (BucketEntry.empty : BucketEntry K V)).map rehashInitEntry)
      (List.replicate 4 BucketEntry.empty) (List.replicate 4 BucketEntry.empty) 0 := by
  refine ⟨by decide, by decide, by simp, by simp, Nat.zero_le _, ?_, rfl, ?_,
    fun _ _ => Iff.rfl, ?_⟩
  · change 0 ≤ bucketToGrowthLeft 4; decide
  · simp [List.filterMap, BucketEntry.key?]
  · intro j hc hp
    rw [List.getElem_map, List.getElem_replicate]
    rfl

theorem RehashInPlaceInv_phys_of_deleted {K V : Type} {hash : K → BitVec 64} {k idx : Nat}
    {ctrlEntries physEntries origEntries : List (BucketEntry K V)} {scanIdx : Nat}
    (hinv : RehashInPlaceInv hash k ctrlEntries physEntries origEntries scanIdx)
    (hidx : idx < 2 ^ k)
    (hdel : ctrlEntries[idx]'(by have := hinv.2.2.1; omega) = .deleted) :
    ∃ (key : K) (val : V), physEntries[idx]'(by have := hinv.2.2.2.1; omega) = .full key val := by
  have hcj := hinv.2.2.2.2.2.2.2.2.2 idx (by have := hinv.2.2.1; omega) (by have := hinv.2.2.2.1; omega)
  rw [hdel] at hcj
  have hf := hcj.2
  cases hp : physEntries[idx]'(by have := hinv.2.2.2.1; omega) with
  | empty => rw [hp] at hf; simp [BucketEntry.isFull] at hf
  | deleted => rw [hp] at hf; simp [BucketEntry.isFull] at hf
  | full key val => exact ⟨key, val, rfl⟩

theorem RehashInPlaceInv_phys_not_full_of_empty {K V : Type} {hash : K → BitVec 64} {k idx : Nat}
    {ctrlEntries physEntries origEntries : List (BucketEntry K V)} {scanIdx : Nat}
    (hinv : RehashInPlaceInv hash k ctrlEntries physEntries origEntries scanIdx)
    (hidx : idx < 2 ^ k)
    (hemp : ctrlEntries[idx]'(by have := hinv.2.2.1; omega) = .empty) :
    (physEntries[idx]'(by have := hinv.2.2.2.1; omega)).isFull = false := by
  have hcj := hinv.2.2.2.2.2.2.2.2.2 idx (by have := hinv.2.2.1; omega) (by have := hinv.2.2.2.1; omega)
  rwa [hemp] at hcj

theorem RehashInPlaceInv_exists_empty {K V : Type} {hash : K → BitVec 64} {k : Nat}
    {ctrlEntries physEntries origEntries : List (BucketEntry K V)} {scanIdx : Nat}
    (hinv : RehashInPlaceInv hash k ctrlEntries physEntries origEntries scanIdx) :
    ∃ idx : Nat, ∃ hlt : idx < ctrlEntries.length, ctrlEntries[idx]'hlt = .empty := by
  obtain ⟨hk2, _, hlc, hlp, _, hle, hcnt, _, _, hclass⟩ := hinv
  have hgl_lt := bucketToGrowthLeft_lt_pow2 hk2
  have hnf_pos : 0 < physEntries.countP (fun e => !e.isFull) := by
    have hsum : ∀ (xs : List (BucketEntry K V)),
        xs.countP BucketEntry.isFull + xs.countP (fun e => !e.isFull) = xs.length := by
      intro xs; induction xs with
      | nil => simp
      | cons e es ih =>
        simp only [List.countP_cons, List.length_cons]
        cases hfe : e.isFull <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega
    have := hsum physEntries
    omega
  obtain ⟨idx, hidx_p, hnf⟩ := exists_of_countP_pos hnf_pos
  have hidx_c : idx < ctrlEntries.length := by omega
  have hci := hclass idx hidx_c hidx_p
  refine ⟨idx, hidx_c, ?_⟩
  cases hce : ctrlEntries[idx]'hidx_c with
  | empty => rfl
  | deleted =>
    rw [hce] at hci; rw [hci.2] at hnf; exact Bool.noConfusion hnf
  | full key val =>
    rw [hce] at hci; rw [hci.1] at hnf; simp [BucketEntry.isFull] at hnf

theorem RehashInPlaceInv_first_special_group {K V : Type} {hash : K → BitVec 64} {k : Nat}
    {ctrlEntries physEntries origEntries : List (BucketEntry K V)} {scanIdx : Nat}
    (hinv : RehashInPlaceInv hash k ctrlEntries physEntries origEntries scanIdx) (h : BitVec 64) :
    let primary := ctrlEntries.map (BucketEntry.ctrlByte hash)
    ∃ step : Nat,
      step ≤ 2 ^ k / 8 ∧ step < 2 ^ k ∧
      (∃ lane : Nat, lane < 8 ∧
        isSpecialTag (groupLaneByte primary (probeGroupPos h (2 ^ k) step) lane) = true) ∧
      (∀ s l : Nat, s < step → l < 8 →
        isSpecialTag (groupLaneByte primary (probeGroupPos h (2 ^ k) s) l) = false) := by
  dsimp only
  obtain ⟨idx, hidx_c, hidx_emp⟩ := RehashInPlaceInv_exists_empty hinv
  have hk2 := hinv.1; have hlc := hinv.2.2.1
  let primary := ctrlEntries.map (BucketEntry.ctrlByte hash)
  have hplen : primary.length = 2 ^ k := by simp [primary, hlc]
  have hidx_p : idx < 2 ^ k := by omega
  obtain ⟨s0, l0, hs0_div, _, hl0, _, _, hgl⟩ := probe_visits_all_buckets hk2 hplen hidx_p h
  have hhas : ∃ s ≤ 2 ^ k / 8,
      ∃ l < 8, isSpecialTag (groupLaneByte primary (probeGroupPos h (2 ^ k) s) l) = true := by
    refine ⟨s0, hs0_div, l0, hl0, ?_⟩
    rw [hgl]; simp [primary, hidx_emp, BucketEntry.ctrlByte]
  obtain ⟨step, hstep_le, hp, hmin⟩ := first_witness_le hhas
  have hpow4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk2
  refine ⟨step, hstep_le, by omega, hp, ?_⟩
  intro s l hs hl
  cases hb : isSpecialTag (groupLaneByte primary (probeGroupPos h (2 ^ k) s) l)
  · rfl
  · exact False.elim (hmin s hs ⟨l, hl, hb⟩)

theorem RehashInPlaceInv_four_fallback {K V : Type} {hash : K → BitVec 64}
    {ctrlEntries physEntries origEntries : List (BucketEntry K V)} {scanIdx : Nat}
    (hinv : RehashInPlaceInv hash 2 ctrlEntries physEntries origEntries scanIdx) :
    let primary := ctrlEntries.map (BucketEntry.ctrlByte hash)
    let m8 := packMask8 (fun l => isSpecialTag (groupLaneByte primary 0 l))
    ∃ hlt : lowestSetBit8 m8 < 4,
      (ctrlEntries[lowestSetBit8 m8]'(by have := hinv.2.2.1; omega)).isSpecial = true := by
  dsimp only
  have hlc : ctrlEntries.length = 4 := hinv.2.2.1
  let primary := ctrlEntries.map (BucketEntry.ctrlByte hash)
  have hp4 : primary.length = 4 := by simp [primary, hlc]
  obtain ⟨j, hj_lt, hj_emp⟩ := RehashInPlaceInv_exists_empty hinv
  have hj4 : j < 4 := by omega
  let m8 := packMask8 (fun l => isSpecialTag (groupLaneByte primary 0 l))
  have hgl0 (t : Nat) (ht : t < 4) : groupLaneByte primary 0 t = primary[t]'(by omega) := by
    rw [groupLaneByte_of_four_bucket hp4 (by omega)]; simp [Nat.mod_eq_of_lt ht]
  have hj_true : isSpecialTag (groupLaneByte primary 0 j) = true := by
    rw [hgl0 j hj4]; simp [primary, hj_emp, BucketEntry.ctrlByte]
  have hm_ne : m8 ≠ 0#8 := (packMask8_ne_zero_iff _).mpr ⟨j, by omega, hj_true⟩
  obtain ⟨hlsb_lt8, hlsb_true, hlsb_min⟩ := lowestSetBit8_spec hm_ne
  have hlsb_lt4 : lowestSetBit8 m8 < 4 := by
    apply Classical.byContradiction; intro hge4
    have hf := hlsb_min j (by omega)
    dsimp only [m8] at hf; rw [packMask8_getLsbD _ (by omega), hj_true] at hf
    exact Bool.noConfusion hf
  refine ⟨hlsb_lt4, ?_⟩
  dsimp only [m8] at hlsb_true
  rw [packMask8_getLsbD _ hlsb_lt8, hgl0 _ hlsb_lt4] at hlsb_true
  simp only [primary, List.getElem_map] at hlsb_true
  cases hce : ctrlEntries[lowestSetBit8 m8]'(by omega) <;>
    simp [hce, BucketEntry.ctrlByte, BucketEntry.isSpecial] at hlsb_true ⊢

theorem RehashInPlaceInv_step_skip {K V : Type} {hash : K → BitVec 64} {k scanIdx : Nat}
    {ctrlEntries physEntries origEntries : List (BucketEntry K V)}
    (hinv : RehashInPlaceInv hash k ctrlEntries physEntries origEntries scanIdx)
    (hscan : scanIdx < 2 ^ k)
    (hnot_del : ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) ≠ .deleted) :
    RehashInPlaceInv hash k ctrlEntries physEntries origEntries (scanIdx + 1) := by
  obtain ⟨hk2, hk30, hlc, hlp, _, hle, hcnt, hnd, hkv, hclass⟩ := hinv
  refine ⟨hk2, hk30, hlc, hlp, by omega, hle, hcnt, hnd, hkv, ?_⟩
  intro j hc hp
  have hcj := hclass j hc hp
  cases hce : ctrlEntries[j]'hc with
  | empty => rw [hce] at hcj; exact hcj
  | full key val => rw [hce] at hcj; exact hcj
  | deleted =>
    rw [hce] at hcj
    have hj_ne : j ≠ scanIdx := fun heq => by subst heq; exact hnot_del hce
    exact ⟨by omega, hcj.2⟩

theorem RehashInPlaceInv_step_sameGroup {K V : Type} {hash : K → BitVec 64}
    {k scanIdx newIdx : Nat} {key : K} {val : V}
    {ctrlEntries physEntries origEntries : List (BucketEntry K V)}
    (hinv : RehashInPlaceInv hash k ctrlEntries physEntries origEntries scanIdx)
    (hscan : scanIdx < 2 ^ k) (hnew : newIdx < 2 ^ k)
    (hdel : ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) = .deleted)
    (hphys : physEntries[scanIdx]'(by have := hinv.2.2.2.1; omega) = .full key val)
    (hsame : rehashSameGroupTest (2 ^ k) scanIdx ((hash key).toNat % 2 ^ k) newIdx = true)
    (hreach :
      k = 2 ∨
      ∃ step lane : Nat,
        step < 2 ^ k ∧ lane < 8 ∧
        (probeGroupPos (hash key) (2 ^ k) step + lane) % 2 ^ k = newIdx ∧
        (∀ s l : Nat, s < step → l < 8 →
          isSpecialTag (groupLaneByte (ctrlEntries.map (BucketEntry.ctrlByte hash))
            (probeGroupPos (hash key) (2 ^ k) s) l) = false)) :
    let ctrlEntries' := ctrlEntries.set scanIdx (.full key val)
    RehashInPlaceInv hash k ctrlEntries' physEntries origEntries (scanIdx + 1) ∧
    mirrorCtrlBytes (2 ^ k) (ctrlEntries'.map (BucketEntry.ctrlByte hash)) =
      setCtrl (2 ^ k) (mirrorCtrlBytes (2 ^ k) (ctrlEntries.map (BucketEntry.ctrlByte hash)))
        scanIdx (h2Tag (hash key)) := by
  dsimp only
  obtain ⟨hk2, hk30, hlc, hlp, _, hle, hcnt, hnd, hkv, hclass⟩ := hinv
  let primary := ctrlEntries.map (BucketEntry.ctrlByte hash)
  have hplen : primary.length = 2 ^ k := by simp [primary, hlc]
  have hscan_c : scanIdx < ctrlEntries.length := by omega
  have hscan_p : scanIdx < primary.length := by omega
  have hspec_scan : isSpecialTag (primary[scanIdx]'hscan_p) = true := by
    simp [primary, hdel, BucketEntry.ctrlByte]
  have hmir :
      mirrorCtrlBytes (2 ^ k) ((ctrlEntries.set scanIdx (.full key val)).map (BucketEntry.ctrlByte hash)) =
        setCtrl (2 ^ k) (mirrorCtrlBytes (2 ^ k) primary) scanIdx (h2Tag (hash key)) := by
    rw [List.map_set]
    exact (setCtrl_mirrorCtrlBytes (h2Tag (hash key)) hk2 hk30 hplen hscan).symm
  refine ⟨⟨hk2, hk30, by simp [hlc], hlp, by omega, hle, hcnt, hnd, hkv, ?_⟩, hmir⟩
  intro j hc hp
  have hgc := getElem?_set_eq_ite ctrlEntries scanIdx j (.full key val) hscan_c
  rw [List.getElem?_eq_getElem hc] at hgc
  by_cases hsj : scanIdx = j
  · subst hsj
    rw [ite_eq_left rfl] at hgc; injection hgc with hce_eq; rw [hce_eq]
    obtain ⟨step', lane', hst', hln', hnp', hmod', hprev'⟩ :=
      rehashSameGroup_witness (hash key) hk2 hk30 hplen hscan hnew hsame hreach
    refine ⟨hphys, step', lane', hst', hln', hnp', hmod', ?_⟩
    intro s l hs_step hl
    rw [List.map_set]
    exact groupLaneByte_nonSpecial_set_special _ hscan_p hspec_scan (hprev' s l hs_step hl)
  · have hc0 : j < ctrlEntries.length := by rwa [List.length_set] at hc
    rw [ite_eq_right hsj, List.getElem?_eq_getElem hc0] at hgc; injection hgc with hce_eq; rw [hce_eq]
    have hcj := hclass j hc0 hp
    cases hce : ctrlEntries[j]'hc0 with
    | empty => rw [hce] at hcj; exact hcj
    | deleted => rw [hce] at hcj; exact ⟨by omega, hcj.2⟩
    | full key' val' =>
      rw [hce] at hcj
      obtain ⟨hpi', step', lane', hst', hln', hnp', hmod', hprev'⟩ := hcj
      refine ⟨hpi', step', lane', hst', hln', hnp', hmod', ?_⟩
      intro s l hs_step hl
      rw [List.map_set]
      exact groupLaneByte_nonSpecial_set_special _ hscan_p hspec_scan (hprev' s l hs_step hl)

theorem RehashInPlaceInv_step_moveEmpty {K V : Type} {hash : K → BitVec 64}
    {k scanIdx newIdx step lane : Nat} {key : K} {val : V}
    {ctrlEntries physEntries origEntries : List (BucketEntry K V)}
    (hinv : RehashInPlaceInv hash k ctrlEntries physEntries origEntries scanIdx)
    (hscan : scanIdx < 2 ^ k) (hnew : newIdx < 2 ^ k)
    (hdel : ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) = .deleted)
    (hphys : physEntries[scanIdx]'(by have := hinv.2.2.2.1; omega) = .full key val)
    (hdiff : rehashSameGroupTest (2 ^ k) scanIdx ((hash key).toNat % 2 ^ k) newIdx = false)
    (hemp_new : ctrlEntries[newIdx]'(by have := hinv.2.2.1; omega) = .empty)
    (hstep : step < 2 ^ k) (hlane : lane < 8)
    (hmod : (probeGroupPos (hash key) (2 ^ k) step + lane) % 2 ^ k = newIdx)
    (hprev : ∀ s l : Nat, s < step → l < 8 →
      isSpecialTag (groupLaneByte (ctrlEntries.map (BucketEntry.ctrlByte hash))
        (probeGroupPos (hash key) (2 ^ k) s) l) = false) :
    let ctrlEntries' := (ctrlEntries.set newIdx (.full key val)).set scanIdx .empty
    let physEntries' := (physEntries.set scanIdx .empty).set newIdx (.full key val)
    RehashInPlaceInv hash k ctrlEntries' physEntries' origEntries (scanIdx + 1) := by
  dsimp only
  obtain ⟨hk3, hne_ns⟩ := rehashSameGroupTest_false_ne hinv.1 hdiff
  obtain ⟨hk2, hk30, hlc, hlp, _, hle, hcnt, hnd, hkv, hclass⟩ := hinv
  have hpow8 : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk3
  have hscan_c : scanIdx < ctrlEntries.length := by omega
  have hnew_c : newIdx < ctrlEntries.length := by omega
  have hscan_p : scanIdx < physEntries.length := by omega
  have hnew_p : newIdx < physEntries.length := by omega
  have hnew_nf : (physEntries[newIdx]'hnew_p).isFull = false := by
    have hcn := hclass newIdx hnew_c hnew_p; rwa [hemp_new] at hcn
  have hcnt' : ((physEntries.set scanIdx .empty).set newIdx (.full key val)).countP BucketEntry.isFull =
      origEntries.countP BucketEntry.isFull := by
    have hc1 := countP_set BucketEntry.isFull physEntries (idx := scanIdx) (old := .full key val) (new := .empty)
      (by rw [List.getElem?_eq_getElem hscan_p, hphys])
    have hget_new : (physEntries.set scanIdx .empty)[newIdx]? = some (physEntries[newIdx]'hnew_p) := by
      rw [getElem?_set_eq_ite physEntries scanIdx newIdx .empty hscan_p, ite_eq_right hne_ns.symm,
          List.getElem?_eq_getElem hnew_p]
    have hc2 := countP_set BucketEntry.isFull (physEntries.set scanIdx .empty)
      (idx := newIdx) (old := physEntries[newIdx]'hnew_p) (new := .full key val) hget_new
    rw [hnew_nf] at hc2
    simp only [BucketEntry.isFull, Bool.false_eq_true, ite_true, ite_false] at hc1 hc2
    omega
  have hget_phys' (j : Nat) :
      ((physEntries.set scanIdx .empty).set newIdx (.full key val))[j]? =
        if newIdx = j then some (.full key val)
        else if scanIdx = j then some .empty
        else physEntries[j]? := by
    rw [getElem?_set_eq_ite _ newIdx j _ (by simp [hnew_p])]
    split
    · rfl
    · exact getElem?_set_eq_ite physEntries scanIdx j .empty hscan_p
  have hnd' : (((physEntries.set scanIdx .empty).set newIdx (.full key val)).filterMap BucketEntry.key?).Nodup := by
    refine nodup_filterMap_key?_of_unique fun {i j key' v1 v2} hi hj => ?_
    rw [hget_phys'] at hi hj
    by_cases hni : newIdx = i
    · subst hni; rw [ite_eq_left rfl] at hi
      injection hi with heq1; injection heq1 with hk1 _
      by_cases hnj : newIdx = j
      · exact hnj
      · rw [ite_eq_right hnj] at hj
        by_cases hsj : scanIdx = j
        · rw [ite_eq_left hsj] at hj; simp at hj
        · rw [ite_eq_right hsj] at hj
          have hp_scan : physEntries[scanIdx]? = some (.full key val) := by
            rw [List.getElem?_eq_getElem hscan_p, hphys]
          subst hk1
          have := (nodup_filterMap_key?_unique hnd hp_scan hj).1
          exact absurd this hsj
    · rw [ite_eq_right hni] at hi
      by_cases hsi : scanIdx = i
      · rw [ite_eq_left hsi] at hi; simp at hi
      · rw [ite_eq_right hsi] at hi
        by_cases hnj : newIdx = j
        · subst hnj; rw [ite_eq_left rfl] at hj
          injection hj with heq2; injection heq2 with hk2' _
          have hp_scan : physEntries[scanIdx]? = some (.full key val) := by
            rw [List.getElem?_eq_getElem hscan_p, hphys]
          subst hk2'
          have := (nodup_filterMap_key?_unique hnd hp_scan hi).1
          exact absurd this hsi
        · rw [ite_eq_right hnj] at hj
          by_cases hsj : scanIdx = j
          · rw [ite_eq_left hsj] at hj; simp at hj
          · rw [ite_eq_right hsj] at hj
            exact (nodup_filterMap_key?_unique hnd hi hj).1
  have hkv' : ∀ (key' : K) (val' : V),
      (∃ i : Nat, ((physEntries.set scanIdx .empty).set newIdx (.full key val))[i]? = some (.full key' val')) ↔
      (∃ i : Nat, origEntries[i]? = some (.full key' val')) := by
    intro key' val'
    rw [← hkv key' val']
    constructor
    · rintro ⟨i, hi⟩
      rw [hget_phys'] at hi
      by_cases hni : newIdx = i
      · rw [ite_eq_left hni] at hi
        injection hi with heq; injection heq with hk' hv'; subst hk' hv'
        exact ⟨scanIdx, by rw [List.getElem?_eq_getElem hscan_p, hphys]⟩
      · rw [ite_eq_right hni] at hi
        by_cases hsi : scanIdx = i
        · rw [ite_eq_left hsi] at hi; simp at hi
        · rw [ite_eq_right hsi] at hi; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      by_cases hsi : scanIdx = i
      · subst hsi
        rw [List.getElem?_eq_getElem hscan_p, hphys] at hi
        injection hi with heq; injection heq with hk' hv'; subst hk' hv'
        exact ⟨newIdx, by rw [hget_phys', ite_eq_left rfl]⟩
      · have hni : newIdx ≠ i := by
          intro hni; subst hni
          rw [List.getElem?_eq_getElem hnew_p] at hi
          injection hi with heq; rw [heq] at hnew_nf; simp [BucketEntry.isFull] at hnew_nf
        exact ⟨i, by rw [hget_phys', ite_eq_right hni, ite_eq_right hsi]; exact hi⟩
  let primary := ctrlEntries.map (BucketEntry.ctrlByte hash)
  have hplen : primary.length = 2 ^ k := by simp [primary, hlc]
  have hnew_pr : newIdx < primary.length := by omega
  have hscan_pr : scanIdx < primary.length := by omega
  have hspec_new_pr : isSpecialTag (primary[newIdx]'hnew_pr) = true := by
    simp [primary, hemp_new, BucketEntry.ctrlByte]
  have hspec_scan_pr1 : isSpecialTag ((primary.set newIdx (h2Tag (hash key)))[scanIdx]'(by simp [hscan_pr])) = true := by
    rw [List.getElem_set_ne hne_ns]; simp [primary, hdel, BucketEntry.ctrlByte]
  have hpres_chain : ∀ {pos l : Nat},
      isSpecialTag (groupLaneByte primary pos l) = false →
      isSpecialTag (groupLaneByte (((ctrlEntries.set newIdx (.full key val)).set scanIdx .empty).map
        (BucketEntry.ctrlByte hash)) pos l) = false := by
    intro pos l hns
    rw [List.map_set, List.map_set]
    exact groupLaneByte_nonSpecial_set_special _ (by simp [hscan_pr]) hspec_scan_pr1
      (groupLaneByte_nonSpecial_set_special _ hnew_pr hspec_new_pr hns)
  refine ⟨hk2, hk30, by simp [hlc], by simp [hlp], by omega, hle, hcnt', hnd', hkv', ?_⟩
  intro j hc hp
  have hgc : ((ctrlEntries.set newIdx (.full key val)).set scanIdx .empty)[j]? =
      if scanIdx = j then some .empty
      else if newIdx = j then some (.full key val)
      else ctrlEntries[j]? := by
    rw [getElem?_set_eq_ite _ scanIdx j _ (by simp [hscan_c])]
    split
    · rfl
    · exact getElem?_set_eq_ite ctrlEntries newIdx j (.full key val) hnew_c
  rw [List.getElem?_eq_getElem hc] at hgc
  have hgp := hget_phys' j
  rw [List.getElem?_eq_getElem hp] at hgp
  by_cases hsj : scanIdx = j
  · subst hsj
    rw [ite_eq_left rfl] at hgc; injection hgc with hce; rw [hce]
    rw [ite_eq_right hne_ns, ite_eq_left rfl] at hgp; injection hgp with hpe; rw [hpe]; rfl
  · rw [ite_eq_right hsj] at hgc
    by_cases hnj : newIdx = j
    · subst hnj
      rw [ite_eq_left rfl] at hgc; injection hgc with hce; rw [hce]
      rw [ite_eq_left rfl] at hgp; injection hgp with hpe
      refine ⟨hpe, step, lane, hstep, hlane, by intro ⟨h4, _⟩; omega, hmod, ?_⟩
      intro s l hs_step hl
      exact hpres_chain (hprev s l hs_step hl)
    · have hc0 : j < ctrlEntries.length := by simp [hlc] at hc; omega
      have hp0 : j < physEntries.length := by simp [hlp] at hp; omega
      rw [ite_eq_right hnj, List.getElem?_eq_getElem hc0] at hgc; injection hgc with hce; rw [hce]
      rw [ite_eq_right hnj, ite_eq_right hsj, List.getElem?_eq_getElem hp0] at hgp; injection hgp with hpe
      have hcj := hclass j hc0 hp0
      cases hce0 : ctrlEntries[j]'hc0 with
      | empty => rw [hce0] at hcj; rw [hpe]; exact hcj
      | deleted => rw [hce0] at hcj; rw [hpe]; exact ⟨by omega, hcj.2⟩
      | full key' val' =>
        rw [hce0] at hcj
        obtain ⟨hpi', step', lane', hst', hln', hnp', hmod', hprev'⟩ := hcj
        refine ⟨hpe.trans hpi', step', lane', hst', hln', hnp', hmod', ?_⟩
        intro s l hs_step hl
        exact hpres_chain (hprev' s l hs_step hl)

theorem RehashInPlaceInv_step_swapDeleted {K V : Type} {hash : K → BitVec 64}
    {k scanIdx newIdx step lane : Nat} {k1 k2 : K} {v1 v2 : V}
    {ctrlEntries physEntries origEntries : List (BucketEntry K V)}
    (hinv : RehashInPlaceInv hash k ctrlEntries physEntries origEntries scanIdx)
    (hscan : scanIdx < 2 ^ k) (hnew : newIdx < 2 ^ k)
    (hdel_scan : ctrlEntries[scanIdx]'(by have := hinv.2.2.1; omega) = .deleted)
    (hphys_scan : physEntries[scanIdx]'(by have := hinv.2.2.2.1; omega) = .full k1 v1)
    (hdiff : rehashSameGroupTest (2 ^ k) scanIdx ((hash k1).toNat % 2 ^ k) newIdx = false)
    (hdel_new : ctrlEntries[newIdx]'(by have := hinv.2.2.1; omega) = .deleted)
    (hphys_new : physEntries[newIdx]'(by have := hinv.2.2.2.1; omega) = .full k2 v2)
    (hstep : step < 2 ^ k) (hlane : lane < 8)
    (hmod : (probeGroupPos (hash k1) (2 ^ k) step + lane) % 2 ^ k = newIdx)
    (hprev : ∀ s l : Nat, s < step → l < 8 →
      isSpecialTag (groupLaneByte (ctrlEntries.map (BucketEntry.ctrlByte hash))
        (probeGroupPos (hash k1) (2 ^ k) s) l) = false) :
    let ctrlEntries' := ctrlEntries.set newIdx (.full k1 v1)
    let physEntries' := (physEntries.set scanIdx (.full k2 v2)).set newIdx (.full k1 v1)
    RehashInPlaceInv hash k ctrlEntries' physEntries' origEntries scanIdx ∧
    ctrlEntries'.countP BucketEntry.isDeleted + 1 = ctrlEntries.countP BucketEntry.isDeleted := by
  dsimp only
  obtain ⟨hk3, hne_ns⟩ := rehashSameGroupTest_false_ne hinv.1 hdiff
  obtain ⟨hk2, hk30, hlc, hlp, hscan_le, hle, hcnt, hnd, hkv, hclass⟩ := hinv
  have hpow8 : 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk3
  have hnew_c : newIdx < ctrlEntries.length := by omega
  have hscan_p : scanIdx < physEntries.length := by omega
  have hnew_p : newIdx < physEntries.length := by omega
  have hdel_dec : (ctrlEntries.set newIdx (.full k1 v1)).countP BucketEntry.isDeleted + 1 =
      ctrlEntries.countP BucketEntry.isDeleted := by
    have hcs := countP_set BucketEntry.isDeleted ctrlEntries (idx := newIdx)
      (old := .deleted) (new := .full k1 v1) (by rw [List.getElem?_eq_getElem hnew_c, hdel_new])
    simp only [BucketEntry.isDeleted, Bool.false_eq_true, ite_true, ite_false] at hcs; omega
  have hcnt' : ((physEntries.set scanIdx (.full k2 v2)).set newIdx (.full k1 v1)).countP BucketEntry.isFull =
      origEntries.countP BucketEntry.isFull := by
    have hc1 := countP_set BucketEntry.isFull physEntries (idx := scanIdx)
      (old := .full k1 v1) (new := .full k2 v2) (by rw [List.getElem?_eq_getElem hscan_p, hphys_scan])
    have hget_new : (physEntries.set scanIdx (.full k2 v2))[newIdx]? = some (.full k2 v2) := by
      rw [getElem?_set_eq_ite physEntries scanIdx newIdx (.full k2 v2) hscan_p,
          ite_eq_right hne_ns.symm, List.getElem?_eq_getElem hnew_p, hphys_new]
    have hc2 := countP_set BucketEntry.isFull (physEntries.set scanIdx (.full k2 v2))
      (idx := newIdx) (old := .full k2 v2) (new := .full k1 v1) hget_new
    simp only [BucketEntry.isFull, ite_true] at hc1 hc2; omega
  have hget_phys' (j : Nat) :
      ((physEntries.set scanIdx (.full k2 v2)).set newIdx (.full k1 v1))[j]? =
        if newIdx = j then some (.full k1 v1)
        else if scanIdx = j then some (.full k2 v2)
        else physEntries[j]? := by
    rw [getElem?_set_eq_ite _ newIdx j _ (by simp [hnew_p])]
    split
    · rfl
    · exact getElem?_set_eq_ite physEntries scanIdx j (.full k2 v2) hscan_p
  have hp_scan_q : physEntries[scanIdx]? = some (.full k1 v1) := by
    rw [List.getElem?_eq_getElem hscan_p, hphys_scan]
  have hp_new_q : physEntries[newIdx]? = some (.full k2 v2) := by
    rw [List.getElem?_eq_getElem hnew_p, hphys_new]
  have hnd' : (((physEntries.set scanIdx (.full k2 v2)).set newIdx (.full k1 v1)).filterMap
      BucketEntry.key?).Nodup := by
    refine nodup_filterMap_key?_of_unique fun {i j key' va vb} hi hj => ?_
    rw [hget_phys'] at hi hj
    by_cases hni : newIdx = i
    · subst hni; rw [ite_eq_left rfl] at hi
      injection hi with heq; injection heq with hk1' _; subst hk1'
      by_cases hnj : newIdx = j
      · exact hnj
      · rw [ite_eq_right hnj] at hj
        by_cases hsj : scanIdx = j
        · rw [ite_eq_left hsj] at hj
          injection hj with heq2; injection heq2 with hk2' _
          have := (nodup_filterMap_key?_unique hnd hp_scan_q (hk2' ▸ hp_new_q)).1
          exact absurd this.symm hne_ns
        · rw [ite_eq_right hsj] at hj
          exact absurd (nodup_filterMap_key?_unique hnd hp_scan_q hj).1 hsj
    · rw [ite_eq_right hni] at hi
      by_cases hsi : scanIdx = i
      · subst hsi; rw [ite_eq_left rfl] at hi
        injection hi with heq; injection heq with hk2' _; subst hk2'
        by_cases hnj : newIdx = j
        · rw [ite_eq_left hnj] at hj
          injection hj with heq2; injection heq2 with hk1' _
          have := (nodup_filterMap_key?_unique hnd hp_new_q (hk1' ▸ hp_scan_q)).1
          exact absurd this hne_ns
        · rw [ite_eq_right hnj] at hj
          by_cases hsj : scanIdx = j
          · exact hsj
          · rw [ite_eq_right hsj] at hj
            exact absurd (nodup_filterMap_key?_unique hnd hp_new_q hj).1 hnj
      · rw [ite_eq_right hsi] at hi
        by_cases hnj : newIdx = j
        · subst hnj; rw [ite_eq_left rfl] at hj
          injection hj with heq; injection heq with hk1' _; subst hk1'
          exact absurd (nodup_filterMap_key?_unique hnd hp_scan_q hi).1 hsi
        · rw [ite_eq_right hnj] at hj
          by_cases hsj : scanIdx = j
          · subst hsj; rw [ite_eq_left rfl] at hj
            injection hj with heq; injection heq with hk2' _; subst hk2'
            exact absurd (nodup_filterMap_key?_unique hnd hp_new_q hi).1 hni
          · rw [ite_eq_right hsj] at hj
            exact (nodup_filterMap_key?_unique hnd hi hj).1
  have hkv' : ∀ (key' : K) (val' : V),
      (∃ i : Nat, ((physEntries.set scanIdx (.full k2 v2)).set newIdx (.full k1 v1))[i]? =
          some (.full key' val')) ↔
      (∃ i : Nat, origEntries[i]? = some (.full key' val')) := by
    intro key' val'
    rw [← hkv key' val']
    constructor
    · rintro ⟨i, hi⟩; rw [hget_phys'] at hi
      by_cases hni : newIdx = i
      · rw [ite_eq_left hni] at hi
        injection hi with heq; injection heq with hk' hv'; subst hk' hv'
        exact ⟨scanIdx, hp_scan_q⟩
      · rw [ite_eq_right hni] at hi
        by_cases hsi : scanIdx = i
        · rw [ite_eq_left hsi] at hi
          injection hi with heq; injection heq with hk' hv'; subst hk' hv'
          exact ⟨newIdx, hp_new_q⟩
        · rw [ite_eq_right hsi] at hi; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      by_cases hsi : scanIdx = i
      · subst hsi; rw [hp_scan_q] at hi
        injection hi with heq; injection heq with hk' hv'; subst hk' hv'
        exact ⟨newIdx, by rw [hget_phys', ite_eq_left rfl]⟩
      · by_cases hni : newIdx = i
        · subst hni; rw [hp_new_q] at hi
          injection hi with heq; injection heq with hk' hv'; subst hk' hv'
          exact ⟨scanIdx, by rw [hget_phys', ite_eq_right hne_ns, ite_eq_left rfl]⟩
        · exact ⟨i, by rw [hget_phys', ite_eq_right hni, ite_eq_right hsi]; exact hi⟩
  let primary := ctrlEntries.map (BucketEntry.ctrlByte hash)
  have hplen : primary.length = 2 ^ k := by simp [primary, hlc]
  have hnew_pr : newIdx < primary.length := by omega
  have hspec_new_pr : isSpecialTag (primary[newIdx]'hnew_pr) = true := by
    simp [primary, hdel_new, BucketEntry.ctrlByte]
  refine ⟨⟨hk2, hk30, by simp [hlc], by simp [hlp], hscan_le, hle, hcnt', hnd', hkv', ?_⟩, hdel_dec⟩
  intro j hc hp
  have hgc := getElem?_set_eq_ite ctrlEntries newIdx j (.full k1 v1) hnew_c
  rw [List.getElem?_eq_getElem hc] at hgc
  have hgp := hget_phys' j
  rw [List.getElem?_eq_getElem hp] at hgp
  by_cases hnj : newIdx = j
  · subst hnj
    rw [ite_eq_left rfl] at hgc hgp; injection hgc with hce; injection hgp with hpe
    rw [hce]
    refine ⟨hpe, step, lane, hstep, hlane, by intro ⟨h4, _⟩; omega, hmod, ?_⟩
    intro s l hs_step hl
    rw [List.map_set]
    exact groupLaneByte_nonSpecial_set_special _ hnew_pr hspec_new_pr (hprev s l hs_step hl)
  · have hc0 : j < ctrlEntries.length := by simp [hlc] at hc; omega
    have hp0 : j < physEntries.length := by simp [hlp] at hp; omega
    rw [ite_eq_right hnj, List.getElem?_eq_getElem hc0] at hgc; injection hgc with hce; rw [hce]
    rw [ite_eq_right hnj] at hgp
    by_cases hsj : scanIdx = j
    · subst hsj
      rw [hdel_scan]; rw [ite_eq_left rfl] at hgp; injection hgp with hpe
      exact ⟨Nat.le_refl _, by rw [hpe]; rfl⟩
    · rw [ite_eq_right hsj, List.getElem?_eq_getElem hp0] at hgp; injection hgp with hpe
      have hcj := hclass j hc0 hp0
      cases hce0 : ctrlEntries[j]'hc0 with
      | empty => rw [hce0] at hcj; rw [hpe]; exact hcj
      | deleted => rw [hce0] at hcj; rw [hpe]; exact hcj
      | full key' val' =>
        rw [hce0] at hcj
        obtain ⟨hpi', step', lane', hst', hln', hnp', hmod', hprev'⟩ := hcj
        refine ⟨hpe.trans hpi', step', lane', hst', hln', hnp', hmod', ?_⟩
        intro s l hs_step hl
        rw [List.map_set]
        exact groupLaneByte_nonSpecial_set_special _ hnew_pr hspec_new_pr (hprev' s l hs_step hl)

/-- At `scanIdx = 2 ^ k`, all tombstones are gone, `ctrlEntries` and `physEntries` agree on every
    full bucket (and every empty bucket in `ctrlEntries` is non-full in `physEntries`), and the
    resulting `SwissTableState` satisfies `SwissTableState.Inv hash` with zero deleted slots and
    exact key-value preservation. -/
theorem RehashInPlaceInv_finish {K V : Type} {hash : K → BitVec 64} {k : Nat}
    {ctrlEntries physEntries origEntries : List (BucketEntry K V)}
    (hinv : RehashInPlaceInv hash k ctrlEntries physEntries origEntries (2 ^ k)) :
    let items := origEntries.countP BucketEntry.isFull
    let st' : SwissTableState K V :=
      { entries := ctrlEntries
        growthLeft := bucketToGrowthLeft (2 ^ k) - items
        items := items }
    ctrlEntries.countP BucketEntry.isDeleted = 0 ∧
    (∀ j : Nat, (hc : j < ctrlEntries.length) → (hp : j < physEntries.length) →
      (ctrlEntries[j]'hc = .empty ∧ (physEntries[j]'hp).isFull = false) ∨
      (∃ (key : K) (val : V), ctrlEntries[j]'hc = .full key val ∧ physEntries[j]'hp = .full key val)) ∧
    st'.Inv hash ∧
    (∀ (key : K) (val : V),
      (∃ i : Nat, st'.entries[i]? = some (.full key val)) ↔
      (∃ i : Nat, origEntries[i]? = some (.full key val))) := by
  dsimp only
  obtain ⟨hk2, hk30, hlc, hlp, _, hle, hcnt, hnd, hkv, hclass⟩ := hinv
  have hpoint : ∀ j : Nat, (hc : j < ctrlEntries.length) → (hp : j < physEntries.length) →
      (ctrlEntries[j]'hc = .empty ∧ (physEntries[j]'hp).isFull = false) ∨
      (∃ (key : K) (val : V), ctrlEntries[j]'hc = .full key val ∧ physEntries[j]'hp = .full key val) := by
    intro j hc hp
    have hcj := hclass j hc hp
    cases hce : ctrlEntries[j]'hc with
    | empty => rw [hce] at hcj; exact Or.inl ⟨rfl, hcj⟩
    | deleted => rw [hce] at hcj; omega
    | full key val => rw [hce] at hcj; exact Or.inr ⟨key, val, rfl, hcj.1⟩
  have hdel0 : ctrlEntries.countP BucketEntry.isDeleted = 0 := by
    apply Classical.byContradiction; intro hne
    obtain ⟨j, hj, hd⟩ := exists_of_countP_pos (by omega : 0 < ctrlEntries.countP BucketEntry.isDeleted)
    rcases hpoint j hj (by omega) with ⟨he, _⟩ | ⟨key, val, hf, _⟩
    · rw [he] at hd; simp [BucketEntry.isDeleted] at hd
    · rw [hf] at hd; simp [BucketEntry.isDeleted] at hd
  have hget_full_iff : ∀ (j : Nat) (key : K) (val : V),
      ctrlEntries[j]? = some (.full key val) ↔ physEntries[j]? = some (.full key val) := by
    intro j key val
    by_cases hj : j < 2 ^ k
    · rw [List.getElem?_eq_getElem (by omega : j < ctrlEntries.length),
          List.getElem?_eq_getElem (by omega : j < physEntries.length)]
      rcases hpoint j (by omega) (by omega) with ⟨he, hnf⟩ | ⟨key0, val0, hfc, hfp⟩
      · rw [he]; constructor
        · intro h; simp at h
        · intro h; injection h with hpe; rw [hpe] at hnf; simp [BucketEntry.isFull] at hnf
      · rw [hfc, hfp]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hcnt_ctrl : ctrlEntries.countP BucketEntry.isFull = physEntries.countP BucketEntry.isFull := by
    have haux : ∀ (xs ys : List (BucketEntry K V)), xs.length = ys.length →
        (∀ j (hx : j < xs.length) (hy : j < ys.length), (xs[j]'hx).isFull = (ys[j]'hy).isFull) →
        xs.countP BucketEntry.isFull = ys.countP BucketEntry.isFull := by
      intro xs ys; induction xs generalizing ys with
      | nil => intro hl _; cases ys with | nil => rfl | cons _ _ => simp at hl
      | cons x xs ih =>
        intro hl hpt; cases ys with
        | nil => simp at hl
        | cons y ys =>
          simp only [List.countP_cons]
          have h0 := hpt 0 (by simp) (by simp)
          simp only [List.getElem_cons_zero] at h0
          rw [h0, ih ys (by simp at hl; exact hl) (fun j hx hy => by
            simpa using hpt (j + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy))]
    refine haux ctrlEntries physEntries (by omega) fun j hx hy => ?_
    rcases hpoint j hx hy with ⟨he, hnf⟩ | ⟨key, val, hfc, hfp⟩
    · rw [he, hnf]; rfl
    · rw [hfc, hfp]
  have hnd_ctrl : (ctrlEntries.filterMap BucketEntry.key?).Nodup :=
    nodup_filterMap_key?_of_unique fun hi hj =>
      (nodup_filterMap_key?_unique hnd ((hget_full_iff _ _ _).mp hi) ((hget_full_iff _ _ _).mp hj)).1
  have hkv_ctrl : ∀ (key : K) (val : V),
      (∃ i : Nat, ctrlEntries[i]? = some (.full key val)) ↔
      (∃ i : Nat, origEntries[i]? = some (.full key val)) := by
    intro key val
    rw [← hkv key val]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, (hget_full_iff i key val).mp hi⟩,
           fun ⟨i, hi⟩ => ⟨i, (hget_full_iff i key val).mpr hi⟩⟩
  refine ⟨hdel0, hpoint, ?_, hkv_ctrl⟩
  refine Or.inr ⟨k, hk2, hk30, hlc, ?_, ?_, hnd_ctrl, ?_⟩
  · change origEntries.countP BucketEntry.isFull = ctrlEntries.countP BucketEntry.isFull
    omega
  · change origEntries.countP BucketEntry.isFull + ctrlEntries.countP BucketEntry.isDeleted +
      (bucketToGrowthLeft (2 ^ k) - origEntries.countP BucketEntry.isFull) = bucketToGrowthLeft (2 ^ k)
    omega
  · intro idx key val hget
    change ctrlEntries[idx]? = some (.full key val) at hget
    have hidx_lt : idx < ctrlEntries.length := by
      apply Classical.byContradiction; intro hge
      rw [List.getElem?_eq_none (by omega)] at hget; simp at hget
    rw [List.getElem?_eq_getElem hidx_lt] at hget
    injection hget with hce
    have hcj := hclass idx hidx_lt (by omega)
    rw [hce] at hcj
    obtain ⟨_, step, lane, hst, hln, hnp, hmod, hprev⟩ := hcj
    refine ⟨step, lane, by change step < ctrlEntries.length; omega, hln,
      by change ¬ (ctrlEntries.length = 4 ∧ _); rwa [hlc],
      by change (probeGroupPos (hash key) ctrlEntries.length step + lane) % ctrlEntries.length = idx; rwa [hlc], ?_⟩
    intro s l hs hl hemp
    have hns := hprev s l hs hl
    dsimp only [SwissTableState.laneByte, SwissTableState.ctrlBytes] at hemp
    rw [hlc] at hemp; rw [hemp, tagEmpty_isSpecialTag] at hns
    exact Bool.noConfusion hns

end VerifiedLibraries.RustStd.Pure.SwissTable

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import CaseStudies.Hashbrown.Proofs.V2.SimdStep
public import CaseStudies.Hashbrown.Proofs.V2.RehashInPlace
import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
import CaseStudies.Hashbrown.Proofs.Pure.SwissTable
import CaseStudies.Hashbrown.Generated.InsertDecomp
import ProofLib.VDec.V2
import ProofLib.VDec.IR.SimdLib

/-!
# Machine Verification of `hashbrown_insert` (`CaseStudies.Hashbrown.Proofs.Insert`)

Verifies `hashbrown_insert(&mut map, k, v)` (`hbInsertAtom`) against `hbInsertSpec` via
`ProofLib.VDec.V2` + `ProofLib.IPM`, parameterized by `hreserve : AbiCallOk ... (reserveRehashOneSpec ...)`
so `Insert.lean` and `ReserveRehash.lean` compile independently in parallel:
- Entry (`Blk 0`) & `growthLeft == 0` slow path (`Blk 16`, calling `reserve_rehash`).
- Shared non-empty body (`Blk 1` → `Blk 2`):
  - Triangular 8-byte NEON probe loop (`hb_insert_outer_loop` on `Blk 2`, `hb_insert_inner_loop`
    on `Blk 3..4`, first-special-slot tracker on `Blk 5..7`, and `TAG_EMPTY` check on `Blk 8..11`).
  - Key-hit overwrite (`Blk 12` → `Blk 15` via `Pure.SwissTableInv_insert_overwrite`).
  - Vacant-slot insertion (`Blk 13`, `buckets = 4` padding fallback `Blk 17`, commit `Blk 14` →
    `Blk 15` via `Pure.four_fallback_slot_spec` and `Pure.SwissTableInv_insert_vacant`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.IPM AtomSep.ABI.V2
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Generated
open VDec.IR VDec.V2

/-! ## 1. Pure Refinement, Arithmetic, & SIMD Bridge Helpers -/

private theorem assocLookup_eq_cliMapLookup (k : BitVec 64) :
    ∀ m : CliMap, assocLookup k m = cliMapLookup k m
  | [] => rfl
  | (_k', _v') :: rest => by
    unfold assocLookup cliMapLookup
    split
    · rfl
    · exact assocLookup_eq_cliMapLookup k rest

private theorem assocErase_eq_cliMapErase (k : BitVec 64) :
    ∀ m : CliMap, assocErase k m = cliMapErase k m
  | [] => rfl
  | (_k', _v') :: rest => by
    unfold assocErase cliMapErase
    split
    · exact assocErase_eq_cliMapErase k rest
    · rw [assocErase_eq_cliMapErase k rest]

private theorem assocInsert_eq_cliMapInsert (k v : BitVec 64) (m : CliMap) :
    assocInsert k v m = cliMapInsert k v m := by
  unfold assocInsert cliMapInsert
  rw [assocErase_eq_cliMapErase]

private theorem liveTableCost_of_length_eq {e1 e2 : List BucketEntry} (h : e1.length = e2.length) :
    liveTableCost e1 = liveTableCost e2 := by
  unfold liveTableCost
  cases e1 <;> cases e2 <;> simp_all

private theorem pow2_shape {k : Nat} (hk2 : 2 ≤ k) : 2 ^ k = 4 ∨ 8 ≤ 2 ^ k := by
  by_cases h2 : k = 2
  · exact Or.inl (by subst h2; rfl)
  · exact Or.inr (by have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 3 ≤ k by omega); omega)

private theorem fullCapacity_lt_pow2 {k : Nat} (hk2 : 2 ≤ k) :
    fullCapacity (2 ^ k) < 2 ^ k := by
  have hlo : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2; omega
  unfold fullCapacity
  split
  · omega
  · split
    · omega
    · have hk4 : 4 ≤ k := by
        match k with | 0 | 1 | 2 | 3 => omega | _ + 4 => omega
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rw [Nat.pow_add]
      have hm_pos : 0 < 2 ^ m := Nat.two_pow_pos m
      change (2 ^ m * 8) / 8 * 7 < 2 ^ m * 8
      rw [Nat.mul_div_cancel _ (by omega)]
      omega

private theorem cliMapLookup_none_of_probe_empty
    {entries : List BucketEntry} {k growthLeft items step emptyLane : Nat}
    {m : CliMap} (key : BitVec 64)
    (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hempty_lt : emptyLane < 8)
    (hempty : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) step) emptyLane = TAG_EMPTY)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match : ∀ s l : Nat, s ≤ step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
      ∀ val : BitVec 64,
        entries[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key val)) :
    cliMapLookup key m = none := by
  cases hlook : cliMapLookup key m with
  | none => rfl
  | some val =>
    exfalso
    have hassoc : assocLookup key m = some val := (assocLookup_eq_cliMapLookup key m).trans hlook
    obtain ⟨idx, hget⟩ := (href.2.2 key val).mp hassoc
    rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, hprobe⟩
    · simp at hget
    · obtain ⟨tStep, tLane, _htStep_lt, htLane_lt, hnot_pad, htIdx, htNoEmpty⟩ :=
        hprobe idx key val hget
      rw [hlen] at hnot_pad htIdx htNoEmpty
      by_cases hle : tStep ≤ step
      · have hgl : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) tStep) tLane =
            h2Tag key := by
          unfold groupLaneByte
          simp only [hlen, hnot_pad, ↓reduceIte, htIdx, hget]
          rfl
        exact hno_match tStep tLane hle htLane_lt hgl val (by rw [htIdx]; exact hget)
      · exact htNoEmpty step emptyLane (by omega) hempty_lt hempty

private theorem sub_add_of_add_eq_zero (a b c d : BitVec 64) (h : c + d = 0#64) :
    (a - b) + d = a - (b + c) := by
  calc
    (a - b) + d = ((a - b) + d + (b + c)) - (b + c) := by rw [BitVec.add_sub_cancel]
    _ = ((a - b) + b + (c + d)) - (b + c) := by
      congr 1
      calc
        (a - b) + d + (b + c) = (a - b) + (d + (b + c)) := by rw [BitVec.add_assoc]
        _ = (a - b) + (b + (c + d)) := by
          congr 1
          rw [BitVec.add_comm d (b + c), BitVec.add_assoc]
        _ = (a - b) + b + (c + d) := by rw [← BitVec.add_assoc]
    _ = a - (b + c) := by rw [BitVec.sub_add_cancel, h, BitVec.add_zero]

private theorem inner_slot_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  have _ := hidx
  unfold bucketSlotAddr
  have h16 : (BitVec.ofNat 64 idx <<< 4) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  rw [← h16]
  exact sub_add_of_add_eq_zero ctrl _ 16#64 0xfffffffffffffff0#64 rfl

private theorem inner_val_addr_eq (ctrl : BitVec 64) {idx : Nat} (hidx : idx < 2 ^ 30) :
    (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64 =
      bucketSlotAddr ctrl idx + 8#64 := by
  have h16 := inner_slot_addr_eq ctrl hidx
  calc
    (ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff8#64
      = (ctrl - (BitVec.ofNat 64 idx <<< 4)) + (0xfffffffffffffff0#64 + 8#64) := rfl
    _ = ((ctrl - (BitVec.ofNat 64 idx <<< 4)) + 0xfffffffffffffff0#64) + 8#64 := by
        rw [← BitVec.add_assoc]
    _ = bucketSlotAddr ctrl idx + 8#64 := by rw [h16]

private theorem bv64_add_ofNat_toNat {a b : Nat} (h : a + b < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = a + b := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem and_two_pow_sub_one_eq (x : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  have _ := hk
  have hmask : BitVec.ofNat 64 (2 ^ k - 1) = (BitVec.allOnes k).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_allOnes]
  have hand : x &&& (BitVec.allOnes k).setWidth 64 = (x.setWidth k).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases hlt : i < k <;> simp [hlt, hi]
  rw [hmask, hand]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem probeGroupPos_step_succ (hash : BitVec 64) {k step : Nat}
    (hk : k ≤ 30) (hstep : step < 2 ^ k) :
    (BitVec.ofNat 64 ((step + 1) * 8) + BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) step)) &&&
      BitVec.ofNat 64 (2 ^ k - 1) =
    BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) (step + 1)) := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hlt : probeGroupPos hash (2 ^ k) (step + 1) < 2 ^ k := by
    unfold probeGroupPos; exact Nat.mod_lt _ (Nat.two_pow_pos k)
  rw [BitVec.add_comm, Nat.mul_comm (step + 1) 8]
  apply BitVec.eq_of_toNat_eq
  rw [probeGroupPos_succ_bv hash hk hstep, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem clear_bit8_getLsbD (m8 : BitVec 8) {lane j : Nat}
    (hl : lane < 8) (hj : j < 8) :
    (m8 &&& ~~~(1#8 <<< lane)).getLsbD j = (m8.getLsbD j && (j != lane)) := by
  have h1 : ∀ d < 8, (1#8 : BitVec 8).getLsbD d = decide (d = 0) := by
    intro d hd; match d with | 0 => rfl | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    hj, decide_true, Bool.true_and]
  by_cases hlt : j < lane
  · have hne : (j != lane) = true := bne_iff_ne.mpr (by omega)
    simp [hlt, hne]
  · rw [h1 (j - lane) (by omega)]
    by_cases heq : j = lane
    · subst heq; simp
    · have hne : (j != lane) = true := bne_iff_ne.mpr heq
      have hsub : j - lane ≠ 0 := by omega
      simp [hlt, hne, hsub]

private theorem clear_bit8_lt {m8 : BitVec 8} {lane : Nat}
    (hl : lane < 8) (hset : m8.getLsbD lane = true) :
    (m8 &&& ~~~(1#8 <<< lane)).toNat < m8.toNat := by
  have hle : (m8 &&& ~~~(1#8 <<< lane)).toNat ≤ m8.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hne : m8 &&& ~~~(1#8 <<< lane) ≠ m8 := by
    intro heq
    have hbit := congrArg (fun x : BitVec 8 => x.getLsbD lane) heq
    rw [clear_bit8_getLsbD m8 hl hl] at hbit
    simp [hset] at hbit
  exact Nat.lt_of_le_of_ne hle (fun h => hne (BitVec.eq_of_toNat_eq h))

private theorem full_of_groupLaneByte_eq_h2Tag {entries : List BucketEntry} {k pos lane : Nat}
    {key : BitVec 64}
    (hlen : entries.length = 2 ^ k)
    (hgl : groupLaneByte entries pos lane = h2Tag key) :
    ∃ k' v' : BitVec 64,
      entries[(pos + lane) % (2 ^ k)]? = some (.full k' v') ∧ h2Tag k' = h2Tag key := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hidx_lt : (pos + lane) % (2 ^ k) < entries.length := by
    rw [hlen]; exact Nat.mod_lt _ hpow_pos
  have hnot_pad : ¬(entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) := by
    intro hpad
    have : groupLaneByte entries pos lane = TAG_EMPTY := by
      unfold groupLaneByte; simp [hpad]
    exact h2Tag_ne_tagEmpty key (hgl.symm.trans this)
  obtain ⟨e, he⟩ : ∃ e, entries[(pos + lane) % (2 ^ k)]? = some e :=
    ⟨entries[(pos + lane) % (2 ^ k)]'hidx_lt, List.getElem?_eq_getElem hidx_lt⟩
  have hcb : e.ctrlByte = h2Tag key := by
    rw [hlen] at hnot_pad
    unfold groupLaneByte at hgl
    simp only [hlen, hnot_pad, ↓reduceIte, he] at hgl
    exact hgl
  obtain ⟨k', v', rfl, hh2⟩ := isFull_of_ctrlByte_eq_h2Tag hcb
  exact ⟨k', v', he, hh2⟩

private theorem dup8b_h2Tag_trunc32 (key : BitVec 64) :
    (((h2Tag key).zeroExtend 64).truncate 32).truncate 8 = h2Tag key := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem word64OfBytesLE_take_drop {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    Arm64.word64OfBytesLE ((bs.drop off).take 8) 0 = leWord64 bs off := by
  change Arm64.word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0 = leWord64 bs off
  rw [show AtomSep.Pure.readSlice bs off 8 = leBytes64 (leWord64 bs off) from
    (AtomSep.Pure.leBytes64_word64OfBytesLE hbnd).symm]
  exact AtomSep.Pure.word64OfBytesLE_leBytes64 (leWord64 bs off)

private theorem take_one_drop_eq {bs : List (BitVec 8)} {off : Nat} (h : off < bs.length) :
    (bs.drop off).take 1 = [bs[off]'h] := by
  have hlen : ((bs.drop off).take 1).length = 1 := by simp; omega
  match hlist : (bs.drop off).take 1 with
  | [] => simp [hlist] at hlen
  | [b] =>
    have hb : b = bs[off]'h := by
      have h0 : ((bs.drop off).take 1)[0]'(by omega) = b := by simp [hlist]
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero] at h0
      exact h0.symm
    rw [hb]
  | _ :: _ :: _ => simp [hlist] at hlen

private theorem irPackMask8_eq_pure (p : Nat → Bool) :
    VDec.IR.packMask8 p = Pure.packMask8 p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [VDec.IR.packMask8_getLsbD p hi, Pure.packMask8_getLsbD p hi]

private theorem irExpandByteMask_eq_pure (m : BitVec 8) :
    VDec.IR.expandByteMask m = Pure.expandByteMask m := by
  have aux : ∀ x : BitVec 8, VDec.IR.expandByteMask x = Pure.expandByteMask x := by decide +kernel
  exact aux m

private theorem mirror_ctrl_addr_eq (ctrl : BitVec 64) {k idx : Nat} (hk30 : k ≤ 30) :
    (ctrl + ((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (2 ^ k - 1))) + 8#64 =
      ctrl + BitVec.ofNat 64 (mirrorWriteOffset (2 ^ k) idx) := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hgb_lt : groupBeforeOffset (2 ^ k) idx < 2 ^ k := groupBeforeOffset_lt hk30
  have hgb : (BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 (groupBeforeOffset (2 ^ k) idx) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [hgb, BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold mirrorWriteOffset
  omega

private theorem mirrorCtrlBytes_getElem_primary_ins {k idx : Nat} {entries : List BucketEntry}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte))[idx]'(by
      rw [mirrorCtrlBytes_length (by simp [hlen]) (pow2_shape hk2)]; omega) =
      (entries[idx]'(by omega)).ctrlByte := by
  have hget := mirrorCtrlBytes_getElem_groupLaneByte
    (entries := entries) (pos := idx) (lane := 0)
    (by rw [hlen]; exact pow2_shape hk2) (by omega) (by omega)
  simp only [hlen, Nat.add_zero] at hget
  rw [hget]
  unfold groupLaneByte
  have hnot_pad : ¬(entries.length = 4 ∧ 4 ≤ idx + 0 ∧ idx + 0 < 8) := by omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_pad)]
  simp only [Nat.add_zero, hlen, Nat.mod_eq_of_lt hidx,
    List.getElem?_eq_getElem (by omega : idx < entries.length)]
  rfl

private theorem countLeadingZeros_loop_eq_ins (bv : BitVec 64) :
    ∀ n : Nat, Arm64.countLeadingZeros.loop bv n = Pure.clz64.loop bv n
  | 0 => rfl
  | n + 1 => by
    unfold Arm64.countLeadingZeros.loop Pure.clz64.loop
    split
    · rfl
    · exact countLeadingZeros_loop_eq_ins bv n

private theorem countLeadingZeros64_eq_clz64_ins (bv : BitVec 64) :
    Arm64.countLeadingZeros bv = Pure.clz64 bv :=
  countLeadingZeros_loop_eq_ins bv 64

private theorem reverseBits64_eq_rbit64_ins (bv : BitVec 64) :
    Arm64.reverseBits bv = Pure.rbit64 bv := rfl

/-! ## 2. Ownership Open/Close, Bucket Focusing, & V2 `CallSpec` Definitions -/

private abbrev noKeyInGroup (entries : List BucketEntry) (k pos : Nat) (key : BitVec 64) : Prop :=
  ∀ l < 8, groupLaneByte entries pos l = h2Tag key →
    ∀ val, entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)

private abbrev ctrlBytesOf (k : Nat) (entries : List BucketEntry) : List (BitVec 8) :=
  mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)

private def specialMaskOf (entries : List BucketEntry) (pos : Nat) : BitVec 8 :=
  Pure.packMask8 (fun i => (groupLaneByte entries pos i).getLsbD 7)

/-- Candidate-slot invariant tracking `(x13, x11)` across probe groups `0..step-1`. -/
private def InsertCandInv (entries : List BucketEntry) (key : BitVec 64) (k step : Nat)
    (candFlag candIdxBv : BitVec 64) : Prop :=
  candFlag = 0#64 ∨
  (candFlag = 1#64 ∧
    ∃ candIdx s₀ l₀ : Nat,
      candIdx < 2 ^ k ∧
      candIdxBv = BitVec.ofNat 64 candIdx ∧
      s₀ < step ∧ l₀ < 8 ∧
      (probeGroupPos (fxHash key) (2 ^ k) s₀ + l₀) % (2 ^ k) = candIdx ∧
      (groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s₀) l₀).getLsbD 7 = true)

private abbrev hbInsertCallSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (mapPtr k v : BitVec 64) (entries : List BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) (mallocStackNeed freeStackNeed : Nat) : CallSpec :=
  CallSpec.fn3_pair (256 + Nat.max mallocStackNeed freeStackNeed)
    (pre := fun x0 x1 x2 =>
      ⌜x0 = mapPtr ∧ x1 = k ∧ x2 = v ∧ InsertBudgetOk entries k m netBudget liveUsed⌝ ∗
      U64MapOwn block mapPtr entries m ∗
      pool netBudget liveUsed (liveTableCount entries) sc)
    (post := fun _ _ _ r0 r1 =>
      ∃ₛ entries' : List BucketEntry,
        ⌜entries'.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted ∧
          liveUsed - liveTableCost entries + liveTableCost entries' ≤ netBudget ∧
          (match cliMapLookup k m with
           | some oldV => r0 = 1#64 ∧ r1 = oldV
           | none => r0 = 0#64)⌝ ∗
        U64MapOwn block mapPtr entries' (cliMapInsert k v m) ∗
        pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries')
          (liveTableCount entries') sc)

private def reserveRehashCallSpec (pool : Nat → Nat → Nat → Bool → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (mapPtr k : BitVec 64) (entries : List BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) (mallocStackNeed freeStackNeed : Nat) : CallSpec :=
  CallSpec.fn4 (192 + Nat.max mallocStackNeed freeStackNeed)
    (pre := fun x0 x1 _x2 x3 =>
      ⌜x0 = mapPtr ∧
        x1 = 1#64 ∧
        x3 = 1#64 ∧
        (entries = [] ∨
          entries.countP BucketEntry.isFull + entries.countP BucketEntry.isDeleted =
            fullCapacity entries.length) ∧
        InsertBudgetOk entries k m netBudget liveUsed⌝ ∗
      U64MapOwn block mapPtr entries m ∗
      pool netBudget liveUsed (liveTableCount entries) sc)
    (post := fun _ _ _ _ _ =>
      ∃ₛ (entries₁ : List BucketEntry) (h₁ : RawMapHdr),
        ⌜entries₁ ≠ [] ∧
          0 < h₁.growthLeft.toNat ∧
          entries₁.countP BucketEntry.isDeleted = 0 ∧
          liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget ∧
          mapPtr ≠ 0#64 ∧
          mapPtr.toNat % 8 = 0 ∧
          mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat ∧
          RefinesAssocMap entries₁ m⌝ ∗
        rawMapHdrOwn mapPtr .full h₁ ∗
        TableBackingOwn block h₁ entries₁ ∗
        pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
          (liveTableCount entries₁) sc)

private theorem u64MapOwn_open (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) :
    U64MapOwn block mapPtr entries m ⊢
      ∃ₛ h : RawMapHdr,
        ⌜mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m⌝ ∗
        ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
        ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
        ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
        ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
        TableBackingOwn block h entries := by
  unfold U64MapOwn rawMapHdrOwn ptsToU64
  ipm enter
  ipm have exists h, [pure hp, [hc, hb, hg, hi], hBack] from hyp H
  ipm goal exists h
  ipm goal split left []
  · ipm goal pure; exact hp
  · ipm frame

private theorem rawMapHdrOwn_open (mapPtr : BitVec 64) (h : RawMapHdr) :
    rawMapHdrOwn mapPtr .full h ⊢
      ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
      ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
      ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
      ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) := by
  unfold rawMapHdrOwn ptsToU64
  ipm enter
  ipm frame

private theorem u64MapOwn_close (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) (h : RawMapHdr)
    (hp : mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧ RefinesAssocMap entries m) :
    (ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
     ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
     ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
     ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
     TableBackingOwn block h entries) ⊢
      U64MapOwn block mapPtr entries m := by
  unfold U64MapOwn rawMapHdrOwn ptsToU64
  ipm enter
  ipm goal exists h
  ipm goal split left []
  · ipm goal pure; exact hp
  · ipm frame

private theorem tableBackingOwn_allocated (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr)
    (entries : List BucketEntry) {k : Nat} (hlen : entries.length = 2 ^ k) :
    TableBackingOwn block h entries ⊢
      ⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) ∧
        h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
        h.items = BitVec.ofNat 64 h.items.toNat ∧
        h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k) ≠ 0#64 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat % 16 = 0 ∧
        h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + 16 * 2 ^ k ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat +
          tableAllocBytes (2 ^ k) ≤ USER_VA_LIMIT ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat +
          tableAllocBytes (2 ^ k) ≤ 2 ^ 64⌝ ∗
      block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k)) ∗
      TableBucketsOwn h.ctrl entries ∗
      ptsTo h.ctrl .full (ctrlBytesOf k entries) := by
  have hne : entries.isEmpty = false := by
    cases entries with
    | nil => have := Nat.two_pow_pos k; simp at hlen; omega
    | cons _ _ => rfl
  unfold TableBackingOwn
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]
  ipm enter as [pure hbp, hBlk, hBkt, hCtrl]
  ipm goal split left []
  · ipm goal pure; exact hbp
  · ipm frame

private theorem tableBackingOwn_close (block : BitVec 64 → Nat → SepProp)
    (h' : RawMapHdr) (entries' : List BucketEntry) {k : Nat}
    (hlen' : entries'.length = 2 ^ k)
    (hbp :
      h'.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) ∧
      h'.growthLeft = BitVec.ofNat 64 h'.growthLeft.toNat ∧
      h'.items = BitVec.ofNat 64 h'.items.toNat ∧
      h'.ctrl - BitVec.ofNat 64 (16 * 2 ^ k) ≠ 0#64 ∧
      (h'.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat % 16 = 0 ∧
      h'.ctrl.toNat = (h'.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + 16 * 2 ^ k ∧
      (h'.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ USER_VA_LIMIT ∧
      (h'.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ 2 ^ 64) :
    (block (h'.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k)) ∗
     TableBucketsOwn h'.ctrl entries' ∗
     ptsTo h'.ctrl .full (ctrlBytesOf k entries')) ⊢
      TableBackingOwn block h' entries' := by
  have hne : entries'.isEmpty = false := by
    cases entries' with
    | nil => have := Nat.two_pow_pos k; simp at hlen'; omega
    | cons _ _ => rfl
  unfold TableBackingOwn
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen']
  ipm enter
  ipm goal split left []
  · ipm goal pure; exact hbp
  · ipm frame

private theorem tableBucketsOwn_focus_full (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} {k' v' : BitVec 64}
    (hidx : idx < entries.length) (hget : entries[idx]? = some (.full k' v')) :
    TableBucketsOwn ctrl entries ⊢
      ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
      ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') ∗
      TableBucketsHole ctrl entries idx entries.length := by
  have hval : entries[idx]'hidx = .full k' v' :=
    Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hget)
  have hf := tableBucketsOwn_focus ctrl entries hidx
  rw [hval] at hf
  dsimp only [BucketSlotOwn] at hf
  have hsp : ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k' ++ leBytes64 v') =
      (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
       ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v')) := by
    rw [ptsTo_append (by simp [leBytes64])]; rfl
  rw [hf, hsp]
  sep_perm

private theorem tableBucketsOwn_unfocus_full (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} (k' v' : BitVec 64) (hidx : idx < entries.length) :
    (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
     ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') ∗
     TableBucketsHole ctrl entries idx entries.length) ⊢
      TableBucketsOwn ctrl (entries.set idx (.full k' v')) := by
  have hu := tableBucketsOwn_unfocus ctrl entries hidx (.full k' v')
  dsimp only [BucketSlotOwn] at hu
  have hsp : ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k' ++ leBytes64 v') =
      (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
       ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v')) := by
    rw [ptsTo_append (by simp [leBytes64])]; rfl
  rw [← hu, hsp]
  sep_perm

private theorem tableBucketsOwn_unfocus_same (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} {k' v' : BitVec 64}
    (hidx : idx < entries.length) (hget : entries[idx]? = some (.full k' v')) :
    (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
     ptsTo (bucketSlotAddr ctrl idx + 8#64) .full (leBytes64 v') ∗
     TableBucketsHole ctrl entries idx entries.length) ⊢
      TableBucketsOwn ctrl entries := by
  have hval : entries[idx]'hidx = .full k' v' :=
    Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hget)
  have hset : entries.set idx (.full k' v') = entries := by
    rw [← hval]; exact List.set_getElem_self hidx
  have h := tableBucketsOwn_unfocus_full ctrl entries k' v' hidx
  rwa [hset] at h

private theorem tableBucketsOwn_focus_special (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} (hidx : idx < entries.length) (hspec : (entries[idx]'hidx).isSpecial = true) :
    TableBucketsOwn ctrl entries ⊢
      ptsToUninit (bucketSlotAddr ctrl idx) 16 ∗
      TableBucketsHole ctrl entries idx entries.length := by
  have hf := tableBucketsOwn_focus ctrl entries hidx
  have hun : BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]'hidx) =
      ptsToUninit (bucketSlotAddr ctrl idx) 16 := by
    cases he : entries[idx]'hidx with
    | empty => rfl
    | deleted => rfl
    | full _ _ => rw [he] at hspec; exact Bool.noConfusion hspec
  rw [hf, hun]
  exact Entails.rfl

/-! ## 3. Commit Tails (`Blk 14` Vacant Write, `Blk 13` + `Blk 17` Entry) -/

/-- Vacant-slot commit tail (`Blk 14` → `Blk 15`): writes primary and mirror `h2Tag` bytes,
    writes `(key, val)` to the vacant bucket slot, updates `(growthLeft, items)`, and returns `0`. -/
private theorem hb_insert_blk14 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp}
    (mapPtr ctrl key val h₁_gl h₁_items oldByte64 : BitVec 64)
    (k idx : Nat) (entries₁ : List BucketEntry)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries₁.length = 2 ^ k) (hidx : idx < 2 ^ k)
    (hspec : (entries₁[idx]'(by omega)).isSpecial = true)
    (hret : ∀ ret1 : BitVec 64,
      (ptsTo (mapPtr + 16#64) .full (leBytes64 (h₁_gl - (oldByte64 &&& 1#64))) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 (h₁_items + 1#64)) ∗
       TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries₁.set idx (.full key val))) ∗ Frame) ⊢
        post [.i64 0#64, .i64 ret1]) :
    (ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl) ∗
     ptsTo (mapPtr + 24#64) .full (leBytes64 h₁_items) ∗
     TableBucketsOwn ctrl entries₁ ∗
     ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
      wpBlock onExit cfg InsertDecomp.hbInsertIR allocaBase post 14
        [.i64 (BitVec.ofNat 64 idx), .i64 oldByte64, .i64 ctrl,
         .i64 ((h2Tag key).zeroExtend 64), .i64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .i64 mapPtr, .i64 key, .i64 val] tailPost := by
  have hpow : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hclen : (ctrlBytesOf k entries₁).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
  have hmOff_lt : mirrorWriteOffset (2 ^ k) idx < ((ctrlBytesOf k entries₁).set idx (h2Tag key)).length := by
    rw [List.length_set, hclen]; exact mirrorWriteOffset_lt hk30
  have hmir_addr := mirror_ctrl_addr_eq ctrl (idx := idx) hk30
  have hslot_addr := inner_slot_addr_eq ctrl (show idx < 2 ^ 30 by omega)
  have h16_add8 : (mapPtr + 16#64) + 8#64 = mapPtr + 24#64 := by
    rw [BitVec.add_assoc]; rfl
  have hctrl_after :
      ((ctrlBytesOf k entries₁).set idx (h2Tag key)).set
        (mirrorWriteOffset (2 ^ k) idx) (h2Tag key) =
        ctrlBytesOf k (entries₁.set idx (.full key val)) := by
    dsimp only [ctrlBytesOf]
    rw [setCtrl_mirrorCtrlBytes (h2Tag key) hk2 hk30 (by simp [hlen]) hidx, List.map_set]
    rfl
  ipm enter as [hGl, hItems, hBkt, hCtrl, hFrame]
  wp_steps
  -- Primary control byte write at `ctrl + idx`
  ipm have [hB1, hCtrlBack1] consuming hCtrl by ptsTo_byte idx
  wp_step
  ipm have hCtrl from hyp hCtrlBack1 with [val (h2Tag key), hyp hB1]
  wp_steps
  -- `loadPair64` at `mapPtr + 16#64`
  rw [← h16_add8]
  wp_steps
  -- Mirror control byte write at `(ctrl + ((idx - 8) &&& mask)) + 8`
  rw [hmir_addr]
  ipm have [hB2, hCtrlBack2] consuming hCtrl by ptsTo_byte (mirrorWriteOffset (2 ^ k) idx)
  wp_step
  ipm have hCtrl from hyp hCtrlBack2 with [val (h2Tag key), hyp hB2]
  rw [hctrl_after]
  wp_steps
  -- `storePair64` `(key, val)` at `bucketSlotAddr ctrl idx` (`ptsToUninit ... 16`)
  rw [hslot_addr]
  ipm have [hSlotUninit, hHole] consuming hBkt by
    tableBucketsOwn_focus_special ctrl entries₁ (by omega) hspec
  refine EnvsEntails.conseq_goal VDec.V2.wpOps_storePair64_uninit ?_
  dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]
  ipm frame [hSlotUninit]
  ipm intro [hK', hV']
  ipm have hBkt' consuming [hK', hV', hHole] by
    tableBucketsOwn_unfocus_full ctrl entries₁ (idx := idx) key val (by omega)
  wp_steps
  -- `storePair64` `(gl', items')` at `mapPtr + 16#64`
  rw [show mapPtr + BitVec.ofNat 64 (16 + 8) = (mapPtr + 16#64) + 8#64 from h16_add8.symm]
  wp_steps
  rw [show BitVec.ofNat 64 (16 + 8) = 24#64 from rfl]
  wp_jump
  wp_steps
  wp_ret_raw
  ipm goal apply by hret _
  ipm frame

/-- Vacant-slot entry (`Blk 13`, plus `buckets = 4` padding fallback `Blk 17`) dispatching into
    `hb_insert_blk14`. -/
private theorem hb_insert_blk13 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp}
    (mapPtr ctrl key val h₁_gl h₁_items : BitVec 64)
    (k candIdx s₀ l₀ : Nat) (entries₁ : List BucketEntry)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries₁.length = 2 ^ k)
    (hcand_lt : candIdx < 2 ^ k) (hs₀_lt : s₀ < 2 ^ k) (hl₀_lt : l₀ < 8)
    (hcand_eq : (probeGroupPos (fxHash key) (2 ^ k) s₀ + l₀) % (2 ^ k) = candIdx)
    (hl₀_spec : (groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s₀) l₀).getLsbD 7 = true)
    (hprev_s₀ : ∀ s l : Nat, s < s₀ → l < 8 →
      groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (hcommit : ∀ (idx : Nat) (hidx : idx < 2 ^ k) (oldByte64 ret1 : BitVec 64),
      (entries₁[idx]'(by omega)).isSpecial = true →
      (oldByte64 &&& 1#64 = if entries₁[idx]'(by omega) = .empty then 1#64 else 0#64) →
      (entries₁.length = 4 ∨
        ∃ step lane : Nat,
          step < entries₁.length ∧ lane < 8 ∧
          (probeGroupPos (fxHash key) entries₁.length step + lane) % entries₁.length = idx ∧
          (∀ s l : Nat, s < step → l < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s) l ≠ TAG_EMPTY)) →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 (h₁_gl - (oldByte64 &&& 1#64))) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 (h₁_items + 1#64)) ∗
       TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries₁.set idx (.full key val))) ∗ Frame) ⊢
        post [.i64 0#64, .i64 ret1]) :
    (ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl) ∗
     ptsTo (mapPtr + 24#64) .full (leBytes64 h₁_items) ∗
     TableBucketsOwn ctrl entries₁ ∗
     ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
      wpBlock onExit cfg InsertDecomp.hbInsertIR allocaBase post 13
        [.i64 ctrl, .i64 (BitVec.ofNat 64 candIdx), .i64 ((h2Tag key).zeroExtend 64),
         .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 mapPtr, .i64 key, .i64 val] tailPost := by
  have hclen : (ctrlBytesOf k entries₁).length = 2 ^ k + 8 :=
    mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
  have hb_cand : (ctrlBytesOf k entries₁)[candIdx]'(by rw [hclen]; omega) =
      (entries₁[candIdx]'(by omega)).ctrlByte :=
    mirrorCtrlBytes_getElem_primary_ins hk2 hlen hcand_lt
  have htake_cand : ((ctrlBytesOf k entries₁).drop candIdx).take 1 =
      [(entries₁[candIdx]'(by omega)).ctrlByte] := by
    rw [take_one_drop_eq (by rw [hclen]; omega), hb_cand]
  ipm enter as [hGl, hItems, hBkt, hCtrl, hFrame]
  wp_steps
  ipm have [hB, hCtrlBack] consuming hCtrl by ptsTo_slice_ro candIdx 1
  rw [htake_cand]
  wp_step
  rw [← htake_cand]
  ipm have hCtrl from hyp hCtrlBack with [hyp hB]
  wp_steps
  wp_branch
  · -- `bitZero64 31`: `(entries₁[candIdx]).isSpecial = false`, forcing `k = 2` fallback (`Blk 17`)
    intro hbr
    simp only [VDec.IR.evalCond, VDec.IR.Val.as64, signExtend32_zext64_getLsbD_31,
      ctrlByte_getLsbD_7] at hbr
    have hnot_spec : (entries₁[candIdx]'(by omega)).isSpecial = false := by
      cases h : (entries₁[candIdx]'(by omega)).isSpecial
      · rfl
      · rw [h] at hbr; simp at hbr
    have hk_eq2 : k = 2 := by
      apply Classical.byContradiction
      intro hne2
      have hk3 : 3 ≤ k := by omega
      have hb8 : 8 ≤ entries₁.length := by
        rw [hlen]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hk3
      have hgl := groupLaneByte_of_ge_eight
        (pos := probeGroupPos (fxHash key) (2 ^ k) s₀) (lane := l₀) hb8
      simp only [hlen, hcand_eq] at hgl
      rw [hgl, ctrlByte_getLsbD_7] at hl₀_spec
      rw [hl₀_spec] at hnot_spec
      exact Bool.noConfusion hnot_spec
    have hb4 : entries₁.length = 4 := by rw [hlen, hk_eq2]
    let m8_0 := specialMaskOf entries₁ 0
    let fbIdx := lowestSetBit8 m8_0
    obtain ⟨hlt4, hspec4⟩ := four_fallback_slot_spec hinv hb4
    have hfb_lt : fbIdx < 2 ^ k := by rw [hk_eq2]; exact hlt4
    have hw0 : Arm64.word64OfBytesLE (((ctrlBytesOf k entries₁).drop 0).take 8) 0 =
        leWord64 (ctrlBytesOf k entries₁) 0 :=
      word64OfBytesLE_take_drop (by rw [hclen]; omega)
    have hlane0 : ∀ l < 8,
        VDec.IR.byteLane64 (leWord64 (ctrlBytesOf k entries₁) 0) l =
          groupLaneByte entries₁ 0 l := fun l hl => by
      have h := byteLane64_leWord64_mirrorCtrlBytes
        (entries := entries₁) (pos := 0) (by rw [hlen]; exact pow2_shape hk2)
        (by rw [hlen]; exact Nat.two_pow_pos k) hl
      rwa [hlen] at h
    have hfb_bv :
        BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits
          ((VDec.IR.evalCmltZero8b ((leWord64 (ctrlBytesOf k entries₁) 0).zeroExtend 128)).truncate 64))) >>> 3 =
          BitVec.ofNat 64 fbIdx := by
      rw [VDec.IR.evalCmltZero8b_eq, Pure.truncate64_zeroExtend128,
          VDec.IR.packMask8_congr (q := fun i => (groupLaneByte entries₁ 0 i).getLsbD 7)
            (fun i hi => by rw [hlane0 i hi]),
          irPackMask8_eq_pure, irExpandByteMask_eq_pure,
          reverseBits64_eq_rbit64_ins, countLeadingZeros64_eq_clz64_ins,
          clz64_rbit64_expandByteMask_shr3]
      rfl
    have hb_fb : (ctrlBytesOf k entries₁)[fbIdx]'(by rw [hclen]; omega) =
        (entries₁[fbIdx]'(by omega)).ctrlByte :=
      mirrorCtrlBytes_getElem_primary_ins hk2 hlen hfb_lt
    have htake_fb : ((ctrlBytesOf k entries₁).drop fbIdx).take 1 =
        [(entries₁[fbIdx]'(by omega)).ctrlByte] := by
      rw [take_one_drop_eq (by rw [hclen]; omega), hb_fb]
    wp_steps
    ipm have [hG0, hCtrlBack0] consuming hCtrl by ptsTo_slice_ro0 8
    wp_step
    ipm have hCtrl from hyp hCtrlBack0 with [hyp hG0]
    wp_steps
    rw [show (ctrlBytesOf k entries₁).take 8 = ((ctrlBytesOf k entries₁).drop 0).take 8 from rfl,
        hw0, hfb_bv]
    ipm have [hBfb, hCtrlBackFb] consuming hCtrl by ptsTo_slice_ro fbIdx 1
    rw [htake_fb]
    wp_step
    rw [← htake_fb]
    ipm have hCtrl from hyp hCtrlBackFb with [hyp hBfb]
    wp_steps
    wp_jump
    have hx12_fb :
        ((((entries₁[fbIdx]'(by omega)).ctrlByte).zeroExtend 32).zeroExtend 64) &&& 1#64 =
          if entries₁[fbIdx]'(by omega) = .empty then 1#64 else 0#64 := by
      have hze :
          (((entries₁[fbIdx]'(by omega)).ctrlByte).zeroExtend 32).zeroExtend 64 =
            ((entries₁[fbIdx]'(by omega)).ctrlByte).zeroExtend 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      rw [hze]
      exact special_zeroExtend_and_one hspec4
    ipm goal apply by hb_insert_blk14 mapPtr ctrl key val h₁_gl h₁_items _ k fbIdx entries₁
      hk2 hk30 hlen hfb_lt hspec4 (fun ret1 => hcommit fbIdx hfb_lt _ ret1 hspec4 hx12_fb (Or.inl hb4))
    ipm frame
  · -- Not taken: `(entries₁[candIdx]).isSpecial = true`, jump directly to `Blk 14`
    intro hbr
    simp only [VDec.IR.evalCond, VDec.IR.Val.as64, signExtend32_zext64_getLsbD_31,
      ctrlByte_getLsbD_7] at hbr
    have hspec_cand : (entries₁[candIdx]'(by omega)).isSpecial = true := by
      cases h : (entries₁[candIdx]'(by omega)).isSpecial
      · rw [h] at hbr; simp at hbr
      · rfl
    have hreach_cand :
        entries₁.length = 4 ∨
        ∃ step lane : Nat,
          step < entries₁.length ∧ lane < 8 ∧
          (probeGroupPos (fxHash key) entries₁.length step + lane) % entries₁.length = candIdx ∧
          (∀ s l : Nat, s < step → l < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s) l ≠ TAG_EMPTY) := by
      right
      refine ⟨s₀, l₀, by rw [hlen]; exact hs₀_lt, hl₀_lt, ?_, ?_⟩
      · simpa only [hlen] using hcand_eq
      · intro s l hs hl; simpa only [hlen] using hprev_s₀ s l hs hl
    ipm goal apply by hb_insert_blk14 mapPtr ctrl key val h₁_gl h₁_items _ k candIdx entries₁
      hk2 hk30 hlen hcand_lt hspec_cand
      (fun ret1 => hcommit candIdx hcand_lt _ ret1 hspec_cand
        (special_signExtend_and_one hspec_cand) hreach_cand)
    ipm frame

/-! ## 4. VDec V2 Inner & Outer NEON Probe Loops (Structural Recursion) -/

/-- Inner key-comparison loop (`Blk 3..4`): iterates set bits of `m8`, overwriting in place via
    `Blk 12 → Blk 15` on key hit or continuing to `hblock5` (`Blk 5`) on miss. -/
private theorem hb_insert_inner_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp}
    (mapPtr ctrl key val candFlag candIdxBv step8 : BitVec 64) (w128 h2v : BitVec 128)
    (k pos : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hk30 : k ≤ 30) (hlen : entries₁.length = 2 ^ k) (hpos : pos < 2 ^ k)
    (href : RefinesAssocMap entries₁ mapM)
    (hret1 : ∀ (idx : Nat) (oldV : BitVec 64),
      idx < 2 ^ k → entries₁[idx]? = some (.full key oldV) →
      cliMapLookup key mapM = some oldV →
      (TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗ Frame) ⊢
        post [.i64 1#64, .i64 oldV])
    (hblock5 : noKeyInGroup entries₁ k pos key →
      (TableBucketsOwn ctrl entries₁ ∗ Frame) ⊢
        wpBlock onExit cfg InsertDecomp.hbInsertIR allocaBase post 5
          [.i64 candFlag, .v128 w128, .v128 0xffffffffffffffffffffffffffffffff#128,
           .i64 ctrl, .i64 candIdxBv, .i64 (BitVec.ofNat 64 pos),
           .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 ((h2Tag key).zeroExtend 64),
           .i64 mapPtr, .i64 key, .i64 val, .i64 step8, .v128 h2v] tailPost) :
    ∀ (cnt : Nat) (m8 : BitVec 8),
      m8.toNat ≤ cnt → m8 ≠ 0#8 →
      (∀ l < 8, m8.getLsbD l = true → groupLaneByte entries₁ pos l = h2Tag key) →
      (∀ l < 8, groupLaneByte entries₁ pos l = h2Tag key → m8.getLsbD l = false →
        ∀ v', entries₁[(pos + l) % (2 ^ k)]? ≠ some (.full key v')) →
      (TableBucketsOwn ctrl entries₁ ∗ Frame) ⊢
        wpBlock onExit cfg InsertDecomp.hbInsertIR allocaBase post 3
          [.i64 (VDec.IR.expandByteMask m8 &&& 0x8080808080808080#64),
           .i64 (BitVec.ofNat 64 pos), .i64 (BitVec.ofNat 64 (2 ^ k - 1)),
           .i64 ctrl, .i64 key, .i64 val, .i64 candFlag, .v128 w128,
           .v128 0xffffffffffffffffffffffffffffffff#128, .i64 candIdxBv,
           .i64 ((h2Tag key).zeroExtend 64), .i64 mapPtr, .i64 step8, .v128 h2v] tailPost
  | 0, m8, hcnt, hm8_ne, _, _ =>
      absurd (BitVec.eq_of_toNat_eq (by have : (0#8 : BitVec 8).toNat = 0 := rfl; omega)) hm8_ne
  | cnt + 1, m8, hcnt, hm8_ne, hsub, hchecked => by
    let mask64 := VDec.IR.expandByteMask m8 &&& 0x8080808080808080#64
    have hspec := rbit_clz_lsr3_msbMask_spec m8 hm8_ne
    let lane := (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask64)) >>> 3).toNat
    have hlane_lt : lane < 8 := hspec.1
    have hlane_set : m8.getLsbD lane = true := hspec.2.1
    have hclear_eq := hspec.2.2.2
    obtain ⟨k', v', hget, _⟩ := full_of_groupLaneByte_eq_h2Tag hlen (hsub lane hlane_lt hlane_set)
    have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
    let idx := (pos + lane) % (2 ^ k)
    have hidx_lt : idx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hlane_bv :
        BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask64)) >>> 3 =
          BitVec.ofNat 64 lane :=
      BitVec.eq_of_toNat_eq (by
        simp only [BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt (by omega : lane < 2 ^ 64)).symm)
    have hidx_bv :
        (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane) &&& BitVec.ofNat 64 (2 ^ k - 1) =
          BitVec.ofNat 64 idx := by
      rw [and_two_pow_sub_one_eq _ hk30,
          show (BitVec.ofNat 64 pos + BitVec.ofNat 64 lane).toNat = pos + lane by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    have hkey_addr := inner_slot_addr_eq ctrl (show idx < 2 ^ 30 by omega)
    ipm enter as [hBkt, hFrame]
    wp_steps
    rw [hlane_bv, hidx_bv, hkey_addr]
    ipm have [hK, hV, hHole] consuming hBkt by tableBucketsOwn_focus_full ctrl entries₁ (by omega) hget
    wp_steps
    wp_branch
    · intro hbr
      simp only [VDec.IR.evalCond, VDec.IR.Val.asFlags, AtomSep.conditionHolds_EQ_subPState] at hbr
      have heq : key = k' := beq_iff_eq.mp hbr
      subst heq
      have hlook : cliMapLookup key mapM = some v' := by
        rw [← assocLookup_eq_cliMapLookup]
        exact (href.2.2 key v').mpr ⟨idx, hget⟩
      have hval_addr := inner_val_addr_eq ctrl (show idx < 2 ^ 30 by omega)
      wp_steps
      rw [hval_addr]
      wp_steps
      rw [hval_addr]
      wp_steps
      wp_jump
      wp_steps
      wp_ret_raw
      simp only [show (0x1#32 : BitVec 32).zeroExtend 64 = 1#64 from rfl]
      ipm have hBkt' consuming [hK, hV, hHole] by
        tableBucketsOwn_unfocus_full ctrl entries₁ (idx := idx) key val (by omega)
      ipm goal apply by hret1 idx v' hidx_lt hget hlook
      ipm frame
    · intro hbr
      simp only [VDec.IR.evalCond, VDec.IR.Val.asFlags, AtomSep.conditionHolds_EQ_subPState] at hbr
      have hne : key ≠ k' := beq_eq_false_iff_ne.mp hbr
      ipm have hBkt consuming [hK, hV, hHole] by
        tableBucketsOwn_unfocus_same ctrl entries₁ (by omega) hget
      wp_steps
      let m8' := m8 &&& ~~~(1#8 <<< lane)
      have hchecked' : ∀ l < 8, groupLaneByte entries₁ pos l = h2Tag key → m8'.getLsbD l = false →
          ∀ v'', entries₁[(pos + l) % (2 ^ k)]? ≠ some (.full key v'') :=
        fun l hl hgl' hclr v'' hfull => by
          rw [clear_bit8_getLsbD m8 hlane_lt hl] at hclr
          by_cases hll : l = lane
          · subst hll; rw [hget] at hfull; cases hfull; exact hne rfl
          · rw [bne_iff_ne.mpr hll, Bool.and_true] at hclr
            exact hchecked l hl hgl' hclr v'' hfull
      wp_branch
      · intro hbr2
        simp only [VDec.IR.evalCond, VDec.IR.Val.asFlags,
          AtomSep.conditionHolds_NE_logicalPState] at hbr2
        have hne0 : (mask64 - 1#64) &&& mask64 ≠ 0#64 := bne_iff_ne.mp hbr2
        rw [hclear_eq]
        have hm8'_ne : m8' ≠ 0#8 := fun h0 =>
          hne0 (by rw [hclear_eq, show m8 &&& ~~~(1#8 <<< lane) = 0#8 from h0]; decide)
        have hlt' : m8'.toNat < m8.toNat := clear_bit8_lt hlane_lt hlane_set
        ipm goal apply by hb_insert_inner_loop mapPtr ctrl key val candFlag candIdxBv step8 w128 h2v
          k pos entries₁ mapM hk30 hlen hpos href hret1 hblock5 cnt m8' (by omega) hm8'_ne
          (fun l hl hset => by
            rw [clear_bit8_getLsbD m8 hlane_lt hl, Bool.and_eq_true] at hset
            exact hsub l hl hset.1)
          hchecked'
        ipm frame
      · intro hbr2
        simp only [VDec.IR.evalCond, VDec.IR.Val.asFlags,
          AtomSep.conditionHolds_NE_logicalPState] at hbr2
        have heq0 : (mask64 - 1#64) &&& mask64 = 0#64 := bne_eq_false_iff_eq.mp hbr2
        have hm8'_zero : m8' = 0#8 :=
          (expandByteMask_and_msb_eq_zero_iff m8').mp (by rw [← hclear_eq]; exact heq0)
        ipm goal apply by hblock5 fun l hl hgl' => hchecked' l hl hgl' (by rw [hm8'_zero]; simp)
        ipm frame

/-- Block 8 (`TAG_EMPTY` check): if the current group contains `TAG_EMPTY`, dispatches to
    `hb_insert_blk13` (`Blk 13`) with `(candIdx, s₀, l₀)`; otherwise advances via `Blk 9 → Blk 11`. -/
private theorem hb_insert_blk8 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp}
    (mapPtr ctrl key val h₁_gl h₁_items : BitVec 64) (h2v : BitVec 128)
    (k step candIdx s₀ l₀ : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries₁.length = 2 ^ k)
    (hstep : step < 2 ^ k)
    (hcand_lt : candIdx < 2 ^ k) (hs₀_le : s₀ ≤ step) (hl₀_lt : l₀ < 8)
    (hcand_eq : (probeGroupPos (fxHash key) (2 ^ k) s₀ + l₀) % (2 ^ k) = candIdx)
    (hl₀_spec : (groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s₀) l₀).getLsbD 7 = true)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (href : RefinesAssocMap entries₁ mapM)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match_prev : ∀ s < step, noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key)
    (hno_match_cur : noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) step) key)
    (hcommit : ∀ (idx : Nat) (hidx : idx < 2 ^ k) (oldByte64 ret1 : BitVec 64),
      cliMapLookup key mapM = none →
      (entries₁[idx]'(by omega)).isSpecial = true →
      (oldByte64 &&& 1#64 = if entries₁[idx]'(by omega) = .empty then 1#64 else 0#64) →
      (entries₁.length = 4 ∨
        ∃ s l : Nat,
          s < entries₁.length ∧ l < 8 ∧
          (probeGroupPos (fxHash key) entries₁.length s + l) % entries₁.length = idx ∧
          (∀ s' l' : Nat, s' < s → l' < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s') l' ≠ TAG_EMPTY)) →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 (h₁_gl - (oldByte64 &&& 1#64))) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 (h₁_items + 1#64)) ∗
       TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries₁.set idx (.full key val))) ∗ Frame) ⊢
        post [.i64 0#64, .i64 ret1])
    (hnext :
      (∀ s l : Nat, s < step + 1 → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s < step + 1, noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key) →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 h₁_items) ∗
       TableBucketsOwn ctrl entries₁ ∗
       ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
        wpBlock onExit cfg InsertDecomp.hbInsertIR allocaBase post 2
          [.i64 (BitVec.ofNat 64 ((step + 1) * 8) +
              BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step)),
           .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 ctrl, .v128 h2v,
           .i64 1#64, .i64 key, .v128 0xffffffffffffffffffffffffffffffff#128,
           .i64 val, .i64 (BitVec.ofNat 64 candIdx), .i64 ((h2Tag key).zeroExtend 64),
           .i64 mapPtr, .i64 (BitVec.ofNat 64 ((step + 1) * 8))] tailPost) :
    let pos := probeGroupPos (fxHash key) (2 ^ k) step
    let w := leWord64 (ctrlBytesOf k entries₁) pos
    (ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl) ∗
     ptsTo (mapPtr + 24#64) .full (leBytes64 h₁_items) ∗
     TableBucketsOwn ctrl entries₁ ∗
     ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
      wpBlock onExit cfg InsertDecomp.hbInsertIR allocaBase post 8
        [.v128 (w.zeroExtend 128), .v128 0xffffffffffffffffffffffffffffffff#128,
         .i64 ctrl, .i64 (BitVec.ofNat 64 candIdx), .i64 ((h2Tag key).zeroExtend 64),
         .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 mapPtr, .i64 key, .i64 val,
         .i64 (BitVec.ofNat 64 (step * 8)), .i64 (BitVec.ofNat 64 pos), .v128 h2v] tailPost := by
  intro pos w
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hlane_eq : ∀ l < 8, VDec.IR.byteLane64 w l = groupLaneByte entries₁ pos l := fun l hl => by
    have h := byteLane64_leWord64_mirrorCtrlBytes
      (entries := entries₁) (pos := pos) (by rw [hlen]; exact pow2_shape hk2)
      (by omega) hl
    rwa [hlen] at h
  let emptyMask8 := VDec.IR.packMask8 (fun i => VDec.IR.byteLane64 w i == 0xff#8)
  ipm enter
  wp_steps
  rw [evalCmeq8b_allFF_eq w]
  wp_branch
  · intro hbr
    simp only [VDec.IR.evalCond, VDec.IR.Val.as64] at hbr
    rw [evalUmaxv8b_expandByteMask_zext64_bit0 emptyMask8] at hbr
    have hempty_ne : emptyMask8 ≠ 0#8 := bne_iff_ne.mp hbr
    have ⟨emptyLane, hempty_lt, hempty_eq⟩ : ∃ l < 8, groupLaneByte entries₁ pos l = TAG_EMPTY :=
      Classical.byContradiction fun hnone_l => hempty_ne <|
        (VDec.IR.packMask8_eq_zero_iff _).mpr fun l hl => by
          rw [hlane_eq l hl]
          exact beq_eq_false_iff_ne.mpr fun heq => hnone_l ⟨l, hl, heq⟩
    have hmiss : cliMapLookup key mapM = none :=
      cliMapLookup_none_of_probe_empty key hlen hinv href hempty_lt hempty_eq hno_empty
        (fun s l hs hl hgl val' =>
          if hlt : s < step then hno_match_prev s hlt l hl hgl val'
          else by
            have hse : s = step := by omega
            subst hse
            exact hno_match_cur l hl hgl val')
    ipm goal apply by hb_insert_blk13 mapPtr ctrl key val h₁_gl h₁_items k candIdx s₀ l₀ entries₁
      hk2 hk30 hlen hcand_lt (by omega) hl₀_lt hcand_eq hl₀_spec
      (fun s l hs hl => hno_empty s l (by omega) hl) hinv
      (fun idx hidx oldB ret1 => hcommit idx hidx oldB ret1 hmiss)
    ipm frame
  · intro hbr
    simp only [VDec.IR.evalCond, VDec.IR.Val.as64] at hbr
    rw [evalUmaxv8b_expandByteMask_zext64_bit0 emptyMask8] at hbr
    have hempty_zero : emptyMask8 = 0#8 := bne_eq_false_iff_eq.mp hbr
    have hno_empty_cur : ∀ l < 8, groupLaneByte entries₁ pos l ≠ TAG_EMPTY := fun l hl heq => by
      have hf0 := (VDec.IR.packMask8_eq_zero_iff _).mp hempty_zero l hl
      rw [hlane_eq l hl, heq] at hf0
      exact absurd hf0 (by decide)
    have hno_empty' : ∀ s l : Nat, s < step + 1 → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY :=
      fun s l hs hl =>
        if hlt : s < step then hno_empty s l hlt hl
        else by
          have hse : s = step := by omega
          subst hse
          exact hno_empty_cur l hl
    have hno_match' : ∀ s < step + 1,
        noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key := fun s hs =>
      if hlt : s < step then hno_match_prev s hlt
      else by
        have hse : s = step := by omega
        subst hse
        exact hno_match_cur
    wp_steps
    wp_jump
    wp_steps
    wp_jump
    have hstep8 : BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) :=
      BitVec.eq_of_toNat_eq (by
        have c8 : (8#64 : BitVec 64).toNat = 8 := rfl
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, c8]; omega)
    have hpos_add : BitVec.ofNat 64 (step * 8) + BitVec.ofNat 64 (8 + pos) =
        BitVec.ofNat 64 ((step + 1) * 8) + BitVec.ofNat 64 pos := by
      have h1 : BitVec.ofNat 64 (8 + pos) = 8#64 + BitVec.ofNat 64 pos := by
        rw [BitVec.ofNat_add]
      rw [h1, ← BitVec.add_assoc, hstep8]
    rw [hstep8, hpos_add, show (0x1#32 : BitVec 32).zeroExtend 64 = 1#64 from rfl]
    ipm goal apply by hnext hno_empty' hno_match'
    ipm frame

/-- Special-slot tracker & empty check after inner key-match loop (`Blk 5..11`). -/
private theorem hb_insert_blk5 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp}
    (mapPtr ctrl key val h₁_gl h₁_items candFlag candIdxBv : BitVec 64)
    (k step : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries₁.length = 2 ^ k)
    (hstep : step < 2 ^ k)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (href : RefinesAssocMap entries₁ mapM)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match : ∀ s < step, noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key)
    (hno_match_cur : noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) step) key)
    (hcand : InsertCandInv entries₁ key k step candFlag candIdxBv)
    (hcommit : ∀ (idx : Nat) (hidx : idx < 2 ^ k) (oldByte64 ret1 : BitVec 64),
      cliMapLookup key mapM = none →
      (entries₁[idx]'(by omega)).isSpecial = true →
      (oldByte64 &&& 1#64 = if entries₁[idx]'(by omega) = .empty then 1#64 else 0#64) →
      (entries₁.length = 4 ∨
        ∃ s l : Nat,
          s < entries₁.length ∧ l < 8 ∧
          (probeGroupPos (fxHash key) entries₁.length s + l) % entries₁.length = idx ∧
          (∀ s' l' : Nat, s' < s → l' < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s') l' ≠ TAG_EMPTY)) →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 (h₁_gl - (oldByte64 &&& 1#64))) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 (h₁_items + 1#64)) ∗
       TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries₁.set idx (.full key val))) ∗ Frame) ⊢
        post [.i64 0#64, .i64 ret1])
    (hnext : ∀ (cf' ci' : BitVec 64),
      (∀ s l : Nat, s < step + 1 → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s < step + 1, noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key) →
      InsertCandInv entries₁ key k (step + 1) cf' ci' →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 h₁_items) ∗
       TableBucketsOwn ctrl entries₁ ∗
       ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
        wpBlock onExit cfg InsertDecomp.hbInsertIR allocaBase post 2
          [.i64 (BitVec.ofNat 64 ((step + 1) * 8) +
              BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step)),
           .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 ctrl,
           .v128 (evalDup8b (((h2Tag key).zeroExtend 64).truncate 32)),
           .i64 cf', .i64 key, .v128 0xffffffffffffffffffffffffffffffff#128,
           .i64 val, .i64 ci', .i64 ((h2Tag key).zeroExtend 64),
           .i64 mapPtr, .i64 (BitVec.ofNat 64 ((step + 1) * 8))] tailPost) :
    let pos := probeGroupPos (fxHash key) (2 ^ k) step
    let w := leWord64 (ctrlBytesOf k entries₁) pos
    (TableBucketsOwn ctrl entries₁ ∗
      (ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 h₁_items) ∗
       ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame)) ⊢
      wpBlock onExit cfg InsertDecomp.hbInsertIR allocaBase post 5
        [.i64 candFlag, .v128 (w.zeroExtend 128),
         .v128 0xffffffffffffffffffffffffffffffff#128, .i64 ctrl, .i64 candIdxBv,
         .i64 (BitVec.ofNat 64 pos), .i64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .i64 ((h2Tag key).zeroExtend 64), .i64 mapPtr, .i64 key, .i64 val,
         .i64 (BitVec.ofNat 64 (step * 8)),
         .v128 (evalDup8b (((h2Tag key).zeroExtend 64).truncate 32))] tailPost := by
  intro pos w
  let h2v := evalDup8b (((h2Tag key).zeroExtend 64).truncate 32)
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hlane_eq : ∀ l < 8, VDec.IR.byteLane64 w l = groupLaneByte entries₁ pos l := fun l hl => by
    have h := byteLane64_leWord64_mirrorCtrlBytes
      (entries := entries₁) (pos := pos) (by rw [hlen]; exact pow2_shape hk2) (by omega) hl
    rwa [hlen] at h
  have hstep8 : BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) :=
    BitVec.eq_of_toNat_eq (by
      have c8 : (8#64 : BitVec 64).toNat = 8 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, c8]; omega)
  ipm enter as [hBkt, [hGl, hItems, hCtrl, hFrame]]
  wp_steps
  wp_branch
  · -- `candFlag == 1`: already have special-slot candidate, jump to `Blk 8`
    intro hbr
    simp only [VDec.IR.evalCond, VDec.IR.Val.asFlags, AtomSep.conditionHolds_EQ_subPState] at hbr
    have hcf1 : candFlag = 1#64 := beq_iff_eq.mp hbr
    rcases hcand with hcf0 | ⟨_, candIdx, s₀, l₀, hcand_lt, hcand_bv, hs₀_lt, hl₀_lt, hcand_eq, hl₀_spec⟩
    · rw [hcf0] at hcf1; cases hcf1
    · subst hcand_bv
      ipm goal apply by hb_insert_blk8 mapPtr ctrl key val h₁_gl h₁_items h2v k step candIdx s₀ l₀
        entries₁ mapM hk2 hk30 hlen hstep hcand_lt (by omega) hl₀_lt hcand_eq hl₀_spec
        hinv href hno_empty hno_match hno_match_cur hcommit
        (fun hne' hnm' => hnext 1#64 (BitVec.ofNat 64 candIdx) hne' hnm'
          (Or.inr ⟨rfl, candIdx, s₀, l₀, hcand_lt, rfl, by omega, hl₀_lt, hcand_eq, hl₀_spec⟩))
      ipm frame
  · -- `candFlag ≠ 1`: inspect `cmltZero8b w128` (`Blk 6`)
    intro _
    let m8 := specialMaskOf entries₁ pos
    have hcmlt_eq :
        (VDec.IR.evalCmltZero8b (w.zeroExtend 128)).truncate 64 = Pure.expandByteMask m8 := by
      rw [VDec.IR.evalCmltZero8b_eq, Pure.truncate64_zeroExtend128,
          VDec.IR.packMask8_congr (q := fun i => (groupLaneByte entries₁ pos i).getLsbD 7)
            (fun i hi => by rw [hlane_eq i hi]),
          irPackMask8_eq_pure, irExpandByteMask_eq_pure]
      rfl
    wp_steps
    wp_branch
    · -- `expandByteMask m8 == 0`: no special lane (hence no `TAG_EMPTY`), `Blk 10 → Blk 11 → Blk 2`
      intro hbr
      simp only [VDec.IR.evalCond, VDec.IR.Val.as64] at hbr
      rw [hcmlt_eq] at hbr
      have hexp0 : Pure.expandByteMask m8 = 0#64 := beq_iff_eq.mp hbr
      have hm8_0 : m8 = 0#8 :=
        (Pure.expandByteMask_eq_zero_iff m8).mp hexp0
      have hno_empty_cur : ∀ l < 8, groupLaneByte entries₁ pos l ≠ TAG_EMPTY :=
        fun l hl hbad => by
          have hf0 := (Pure.packMask8_eq_zero_iff _).mp hm8_0 l hl
          rw [hbad] at hf0; exact absurd hf0 (by decide)
      have hno_empty' : ∀ s l : Nat, s < step + 1 → l < 8 →
          groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY :=
        fun s l hs hl =>
          if hlt : s < step then hno_empty s l hlt hl
          else by
            have hse : s = step := by omega
            subst hse
            exact hno_empty_cur l hl
      have hno_match' : ∀ s < step + 1,
          noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key := fun s hs =>
        if hlt : s < step then hno_match s hlt
        else by
          have hse : s = step := by omega
          subst hse
          exact hno_match_cur
      wp_steps
      wp_jump
      wp_steps
      wp_jump
      have hpos_add : BitVec.ofNat 64 (step * 8) + BitVec.ofNat 64 (8 + pos) =
          BitVec.ofNat 64 ((step + 1) * 8) + BitVec.ofNat 64 pos := by
        have h1 : BitVec.ofNat 64 (8 + pos) = 8#64 + BitVec.ofNat 64 pos := by
          rw [BitVec.ofNat_add]
        rw [h1, ← BitVec.add_assoc, hstep8]
      rw [hstep8, hpos_add, hcmlt_eq, hexp0]
      ipm goal apply by hnext 0#64 0#64 hno_empty' hno_match' (Or.inl rfl)
      ipm frame
    · -- `expandByteMask m8 ≠ 0`: compute first special slot (`Blk 7`) → `Blk 8`
      intro hbr
      simp only [VDec.IR.evalCond, VDec.IR.Val.as64] at hbr
      rw [hcmlt_eq] at hbr
      have hexp_ne : Pure.expandByteMask m8 ≠ 0#64 := beq_eq_false_iff_ne.mp hbr
      have hm8_ne : m8 ≠ 0#8 := fun h0 => hexp_ne (by rw [h0]; rfl)
      obtain ⟨hl₀_lt, hl₀_bit, _⟩ := lowestSetBit8_spec hm8_ne
      let l₀ := lowestSetBit8 m8
      let candIdx := (pos + l₀) % (2 ^ k)
      have hcand_lt : candIdx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hl₀_spec : (groupLaneByte entries₁ pos l₀).getLsbD 7 = true :=
        (Pure.packMask8_getLsbD (fun l => (groupLaneByte entries₁ pos l).getLsbD 7) hl₀_lt).symm.trans hl₀_bit
      have hsum_lt : pos + l₀ < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.lt_of_lt_of_le hpos_lt hpow_le) hl₀_lt) (by decide)
      have hcand_bv :
          ((BitVec.ofNat 64 pos +
            (BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits
              ((VDec.IR.evalCmltZero8b (w.zeroExtend 128)).truncate 64))) >>> 3)) &&&
            BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 candIdx := by
        rw [hcmlt_eq, reverseBits64_eq_rbit64_ins, countLeadingZeros64_eq_clz64_ins,
            clz64_rbit64_expandByteMask_shr3, and_two_pow_sub_one_eq _ hk30,
            bv64_add_ofNat_toNat hsum_lt]
      wp_steps
      wp_jump
      rw [hcand_bv]
      ipm goal apply by hb_insert_blk8 mapPtr ctrl key val h₁_gl h₁_items h2v k step candIdx step l₀
        entries₁ mapM hk2 hk30 hlen hstep hcand_lt (Nat.le_refl step) hl₀_lt rfl hl₀_spec
        hinv href hno_empty hno_match hno_match_cur hcommit
        (fun hne' hnm' => hnext 1#64 (BitVec.ofNat 64 candIdx) hne' hnm'
          (Or.inr ⟨rfl, candIdx, step, l₀, hcand_lt, rfl, by omega, hl₀_lt, rfl, hl₀_spec⟩))
      ipm frame

/-- Outer triangular NEON probe loop (`Blk 2`), terminating in at most `2 ^ k` groups via
    `SwissTableInv_first_empty_group`. -/
private theorem hb_insert_outer_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp}
    (mapPtr ctrl key val h₁_gl h₁_items : BitVec 64)
    (k : Nat) (entries₁ : List BucketEntry) (mapM : CliMap)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries₁.length = 2 ^ k)
    (hinv : SwissTableInv entries₁ h₁_gl.toNat h₁_items.toNat)
    (href : RefinesAssocMap entries₁ mapM)
    (hret1 : ∀ (idx : Nat) (oldV : BitVec 64),
      idx < 2 ^ k → entries₁[idx]? = some (.full key oldV) →
      cliMapLookup key mapM = some oldV →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 h₁_items) ∗
       TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
        post [.i64 1#64, .i64 oldV])
    (hcommit : ∀ (idx : Nat) (hidx : idx < 2 ^ k) (oldByte64 ret1 : BitVec 64),
      cliMapLookup key mapM = none →
      (entries₁[idx]'(by omega)).isSpecial = true →
      (oldByte64 &&& 1#64 = if entries₁[idx]'(by omega) = .empty then 1#64 else 0#64) →
      (entries₁.length = 4 ∨
        ∃ s l : Nat,
          s < entries₁.length ∧ l < 8 ∧
          (probeGroupPos (fxHash key) entries₁.length s + l) % entries₁.length = idx ∧
          (∀ s' l' : Nat, s' < s → l' < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s') l' ≠ TAG_EMPTY)) →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 (h₁_gl - (oldByte64 &&& 1#64))) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 (h₁_items + 1#64)) ∗
       TableBucketsOwn ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo ctrl .full (ctrlBytesOf k (entries₁.set idx (.full key val))) ∗ Frame) ⊢
        post [.i64 0#64, .i64 ret1]) :
    ∀ (rem step : Nat) (posRaw candFlag candIdxBv : BitVec 64),
      step + rem = 2 ^ k →
      (∀ s l : Nat, s < step → l < 8 →
        groupLaneByte entries₁ (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s < step, noKeyInGroup entries₁ k (probeGroupPos (fxHash key) (2 ^ k) s) key) →
      InsertCandInv entries₁ key k step candFlag candIdxBv →
      posRaw &&& BitVec.ofNat 64 (2 ^ k - 1) =
        BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step) →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 h₁_items) ∗
       TableBucketsOwn ctrl entries₁ ∗
       ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame) ⊢
        wpBlock onExit cfg InsertDecomp.hbInsertIR allocaBase post 2
          [.i64 posRaw, .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 ctrl,
           .v128 (evalDup8b (((h2Tag key).zeroExtend 64).truncate 32)),
           .i64 candFlag, .i64 key,
           .v128 0xffffffffffffffffffffffffffffffff#128,
           .i64 val, .i64 candIdxBv, .i64 ((h2Tag key).zeroExtend 64),
           .i64 mapPtr, .i64 (BitVec.ofNat 64 (step * 8))] tailPost := by
  intro rem
  induction rem with
  | zero =>
    intro step _ _ _ hrem hno_empty _ _ _
    exfalso
    have hne : entries₁ ≠ [] := by
      intro hnil; rw [hnil] at hlen; simp at hlen
      have := Nat.two_pow_pos k; omega
    obtain ⟨s, _, hs_lt, ⟨l, hl_lt, hem⟩, _⟩ :=
      SwissTableInv_first_empty_group hinv hne (fxHash key)
    rw [hlen] at hs_lt hem
    exact hno_empty s l (by omega) hl_lt hem
  | succ rem ih =>
    intro step posRaw candFlag candIdxBv hrem hno_empty hno_match hcand hpos_mask
    let pos := probeGroupPos (fxHash key) (2 ^ k) step
    let w := leWord64 (ctrlBytesOf k entries₁) pos
    let h2v := evalDup8b (((h2Tag key).zeroExtend 64).truncate 32)
    have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hclen : (ctrlBytesOf k entries₁).length = 2 ^ k + 8 :=
      mirrorCtrlBytes_length (by rw [List.length_map, hlen]) (pow2_shape hk2)
    have hlane_eq : ∀ l < 8, VDec.IR.byteLane64 w l = groupLaneByte entries₁ pos l := fun l hl => by
      have h := byteLane64_leWord64_mirrorCtrlBytes
        (entries := entries₁) (pos := pos) (by rw [hlen]; exact pow2_shape hk2) (by omega) hl
      rwa [hlen] at h
    let matchMask8 := VDec.IR.packMask8 (fun i => VDec.IR.byteLane64 w i == h2Tag key)
    have hblock5 : noKeyInGroup entries₁ k pos key →
        (TableBucketsOwn ctrl entries₁ ∗
          (ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl) ∗
           ptsTo (mapPtr + 24#64) .full (leBytes64 h₁_items) ∗
           ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame)) ⊢
          wpBlock onExit cfg InsertDecomp.hbInsertIR allocaBase post 5
            [.i64 candFlag, .v128 (w.zeroExtend 128),
             .v128 0xffffffffffffffffffffffffffffffff#128, .i64 ctrl, .i64 candIdxBv,
             .i64 (BitVec.ofNat 64 pos), .i64 (BitVec.ofNat 64 (2 ^ k - 1)),
             .i64 ((h2Tag key).zeroExtend 64), .i64 mapPtr, .i64 key, .i64 val,
             .i64 (BitVec.ofNat 64 (step * 8)), .v128 h2v] tailPost := fun hno_match_cur =>
      hb_insert_blk5 mapPtr ctrl key val h₁_gl h₁_items candFlag candIdxBv k step entries₁ mapM
        hk2 hk30 hlen (by omega) hinv href hno_empty hno_match hno_match_cur hcand hcommit
        (fun cf' ci' hne' hnm' hcand' =>
          ih (step + 1) (BitVec.ofNat 64 ((step + 1) * 8) + BitVec.ofNat 64 pos) cf' ci'
            (by omega) hne' hnm' hcand' (probeGroupPos_step_succ (fxHash key) hk30 (by omega)))
    have hw_eq : Arm64.word64OfBytesLE (((ctrlBytesOf k entries₁).drop pos).take 8) 0 = w :=
      word64OfBytesLE_take_drop (by rw [hclen]; omega)
    ipm enter as [hGl, hItems, hBkt, hCtrl, hFrame]
    wp_steps
    rw [hpos_mask]
    ipm have [hSlice, hCtrlBack] consuming hCtrl by ptsTo_slice_ro pos 8
    wp_step
    ipm have hCtrl from hyp hCtrlBack with [hyp hSlice]
    wp_steps
    rw [hw_eq, evalCmeq8b_dup8b_eq w (((h2Tag key).zeroExtend 64).truncate 32), dup8b_h2Tag_trunc32 key,
        show ((VDec.IR.expandByteMask matchMask8).zeroExtend 128).truncate 64 =
          VDec.IR.expandByteMask matchMask8 from
          BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi]]
    wp_branch
    · intro hbr
      simp only [VDec.IR.evalCond, VDec.IR.Val.asFlags, AtomSep.conditionHolds_EQ_logicalPState] at hbr
      have hzero : VDec.IR.expandByteMask matchMask8 &&& 0x8080808080808080#64 = 0#64 :=
        beq_iff_eq.mp hbr
      have hmask_zero := (expandByteMask_and_msb_eq_zero_iff matchMask8).mp hzero
      ipm goal apply by hblock5 fun l hl hgl => by
        exfalso
        have hf0 := (VDec.IR.packMask8_eq_zero_iff _).mp hmask_zero l hl
        rw [hlane_eq l hl, hgl] at hf0
        simp at hf0
      ipm frame
    · intro hbr
      simp only [VDec.IR.evalCond, VDec.IR.Val.asFlags, AtomSep.conditionHolds_EQ_logicalPState] at hbr
      have hnz : VDec.IR.expandByteMask matchMask8 &&& 0x8080808080808080#64 ≠ 0#64 :=
        beq_eq_false_iff_ne.mp hbr
      have hmask_ne : matchMask8 ≠ 0#8 := fun h0 => hnz (by rw [h0]; decide)
      ipm goal apply by hb_insert_inner_loop
        (Frame := ptsTo (mapPtr + 16#64) .full (leBytes64 h₁_gl) ∗
                  ptsTo (mapPtr + 24#64) .full (leBytes64 h₁_items) ∗
                  ptsTo ctrl .full (ctrlBytesOf k entries₁) ∗ Frame)
        mapPtr ctrl key val candFlag candIdxBv (BitVec.ofNat 64 (step * 8)) (w.zeroExtend 128) h2v
        k pos entries₁ mapM hk30 hlen hpos_lt href
        (fun idx oldV hidx_lt hfull hlook => by
          ipm enter as [hBkt', [hGl, hItems, hCtrl, hFrame]]
          ipm goal apply by hret1 idx oldV hidx_lt hfull hlook
          ipm frame)
        hblock5 255 matchMask8 (by have := matchMask8.isLt; omega) hmask_ne
        (fun l hl hset => by
          rw [VDec.IR.packMask8_getLsbD _ hl, hlane_eq l hl, beq_iff_eq] at hset
          exact hset)
        (fun l hl hgl hclr => by
          exfalso
          rw [VDec.IR.packMask8_getLsbD _ hl, hlane_eq l hl, hgl] at hclr
          simp at hclr)
      ipm frame

/-! ## 5. Shared Non-Empty Body (`Blk 1`) & Entry Proof (`Blk 0`, `Blk 16`) -/

/-- Shared non-empty body (`Blk 1`): entered from `Blk 0` when `growthLeft > 0` or from `Blk 16`
    after `reserve_rehash`. -/
private theorem hb_insert_blk1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (pool : Nat → Nat → Nat → Bool → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mapPtr key val : BitVec 64) (entries entries₁ : List BucketEntry) (h₁ : RawMapHdr)
    (mapM : CliMap) (netBudget liveUsed : Nat) (sc : Bool)
    (mallocStackNeed freeStackNeed : Nat)
    (hmap_ne : mapPtr ≠ 0#64) (hmap_al : mapPtr.toNat % 8 = 0)
    (hmap_bnd : mapPtr.toNat + 32 ≤ 2 ^ 64)
    (hent₁_ne : entries₁ ≠ [])
    (hgrow₁ : 0 < h₁.growthLeft.toNat)
    (hdel₁_le : entries₁.countP BucketEntry.isDeleted ≤ entries.countP BucketEntry.isDeleted)
    (hbud₁ : liveUsed - liveTableCost entries + liveTableCost entries₁ ≤ netBudget)
    (hinv₁ : SwissTableInv entries₁ h₁.growthLeft.toNat h₁.items.toNat)
    (href₁ : RefinesAssocMap entries₁ mapM) :
    let post : List Val → SepProp := fun retVals =>
      (hbInsertCallSpec pool block mapPtr key val entries mapM netBudget liveUsed sc
        mallocStackNeed freeStackNeed).post
        [AbiVal.gpr mapPtr, AbiVal.gpr key, AbiVal.gpr val] (List.map abiValOfVal retVals) ∗ emp
    (ptsTo mapPtr .full (leBytes64 h₁.ctrl) ∗
     ptsTo (mapPtr + 8#64) .full (leBytes64 h₁.bucketMask) ∗
     ptsTo (mapPtr + 16#64) .full (leBytes64 h₁.growthLeft) ∗
     ptsTo (mapPtr + 24#64) .full (leBytes64 h₁.items) ∗
     TableBackingOwn block h₁ entries₁ ∗
     pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
       (liveTableCount entries₁) sc) ⊢
      wpBlock onExit cfg InsertDecomp.hbInsertIR allocaBase post 1
        [.i64 (fxState key), .i64 mapPtr, .i64 (fxHash key), .i64 key, .i64 val] tailPost := by
  intro post
  obtain ⟨k, hk2, hk30, hlen⟩ : ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ entries₁.length = 2 ^ k := by
    rcases hinv₁ with ⟨hnil, _, _⟩ | ⟨k, hk2, hk30, hlen, _⟩
    · exact absurd hnil hent₁_ne
    · exact ⟨k, hk2, hk30, hlen⟩
  have hitems_ub : h₁.items.toNat < 2 ^ 30 := by
    rcases hinv₁ with ⟨hnil, _⟩ | ⟨k', hk2', hk30', _, hitems_eq, hcap_eq, _⟩
    · exact absurd hnil hent₁_ne
    · have hp : 2 ^ k' ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide : 0 < 2) hk30'
      have hfc := fullCapacity_lt_pow2 hk2'
      omega
  ipm enter as [hCtrlPtr, hMaskPtr, hGl, hItems, hBack, hPool]
  ipm have [pure hbp, hBlk, hBkt, hCtrl] consuming hBack by
    tableBackingOwn_allocated block h₁ entries₁ hlen
  rcases hbp with ⟨hbmask, hgl_bv, hitems_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
  wp_steps
  wp_jump
  simp only [hbmask, fxState_ushiftRight_57_eq_zeroExtend]
  let OuterFrame : SepProp :=
    ptsTo mapPtr .full (leBytes64 h₁.ctrl) ∗
    ptsTo (mapPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (2 ^ k - 1))) ∗
    block (h₁.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k)) ∗
    pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries₁)
      (liveTableCount entries₁) sc
  have hret1 : ∀ (idx : Nat) (oldV : BitVec 64),
      idx < 2 ^ k → entries₁[idx]? = some (.full key oldV) →
      cliMapLookup key mapM = some oldV →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 h₁.growthLeft) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 h₁.items) ∗
       TableBucketsOwn h₁.ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo h₁.ctrl .full (ctrlBytesOf k entries₁) ∗ OuterFrame) ⊢
        post [.i64 1#64, .i64 oldV] := fun idx oldV _hidx hfull hlook => by
    obtain ⟨_, hinv', href_ass, hlen', hdel_eq, hctrl_map⟩ :=
      SwissTableInv_insert_overwrite hinv₁ href₁ hfull
    have href' : RefinesAssocMap (entries₁.set idx (.full key val)) (cliMapInsert key val mapM) :=
      assocInsert_eq_cliMapInsert key val mapM ▸ href_ass
    have hcost_eq : liveTableCost (entries₁.set idx (.full key val)) = liveTableCost entries₁ :=
      liveTableCost_of_length_eq hlen'
    have hcnt_eq : liveTableCount (entries₁.set idx (.full key val)) = liveTableCount entries₁ := by
      unfold liveTableCount
      cases entries₁ with
      | nil => exact absurd rfl hent₁_ne
      | cons _ _ => cases idx <;> rfl
    dsimp only [post, hbInsertCallSpec, CallSpec.fn3_pair, CallSpec.a64, CallSpec.listGetD,
      AbiVal.as64, List.map, abiValOfVal, OuterFrame]
    rw [hlook]
    ipm enter as [hGl, hItems, hBkt', hCtrl, [hCtrlPtr, hMaskPtr, hBlk, hPool]]
    ipm goal split right []
    · ipm goal exists (entries₁.set idx (.full key val))
      ipm goal split left []
      · ipm goal pure
        exact ⟨by omega, by rw [hcost_eq]; exact hbud₁, ⟨rfl, rfl⟩⟩
      · rw [hcost_eq, hcnt_eq]
        ipm goal split right [hPool]
        · rw [show ctrlBytesOf k entries₁ = ctrlBytesOf k (entries₁.set idx (.full key val)) by
                dsimp only [ctrlBytesOf]; rw [hctrl_map]]
          ipm have hBack' consuming [hBlk, hBkt', hCtrl] by
            tableBackingOwn_close block h₁ (entries₁.set idx (.full key val))
              (hlen'.trans hlen)
              ⟨hbmask, hgl_bv, hitems_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
          rw [← hbmask]
          ipm goal apply by u64MapOwn_close block mapPtr (entries₁.set idx (.full key val))
            (cliMapInsert key val mapM) h₁ ⟨hmap_ne, hmap_al, hmap_bnd, hinv', href'⟩
          ipm frame
        · ipm goal exact hPool
    · ipm frame
  have hcommit : ∀ (idx : Nat) (hidx : idx < 2 ^ k) (oldByte64 ret1 : BitVec 64),
      cliMapLookup key mapM = none →
      (entries₁[idx]'(by omega)).isSpecial = true →
      (oldByte64 &&& 1#64 = if entries₁[idx]'(by omega) = .empty then 1#64 else 0#64) →
      (entries₁.length = 4 ∨
        ∃ s l : Nat,
          s < entries₁.length ∧ l < 8 ∧
          (probeGroupPos (fxHash key) entries₁.length s + l) % entries₁.length = idx ∧
          (∀ s' l' : Nat, s' < s → l' < 8 →
            groupLaneByte entries₁ (probeGroupPos (fxHash key) entries₁.length s') l' ≠ TAG_EMPTY)) →
      (ptsTo (mapPtr + 16#64) .full (leBytes64 (h₁.growthLeft - (oldByte64 &&& 1#64))) ∗
       ptsTo (mapPtr + 24#64) .full (leBytes64 (h₁.items + 1#64)) ∗
       TableBucketsOwn h₁.ctrl (entries₁.set idx (.full key val)) ∗
       ptsTo h₁.ctrl .full (ctrlBytesOf k (entries₁.set idx (.full key val))) ∗ OuterFrame) ⊢
        post [.i64 0#64, .i64 ret1] := fun idx hidx oldByte64 ret1 hmiss hspec hold_and hreach => by
    have hass_miss : assocLookup key mapM = none :=
      (assocLookup_eq_cliMapLookup key mapM).trans hmiss
    obtain ⟨hinv', href_ass, hlen', hdel_eq, _⟩ :=
      SwissTableInv_insert_vacant hinv₁ href₁ hgrow₁ hass_miss (by omega) hspec hreach
    have href' : RefinesAssocMap (entries₁.set idx (.full key val)) (cliMapInsert key val mapM) :=
      assocInsert_eq_cliMapInsert key val mapM ▸ href_ass
    let gl' := h₁.growthLeft - (oldByte64 &&& 1#64)
    let items' := h₁.items + 1#64
    let h' : RawMapHdr :=
      { ctrl := h₁.ctrl, bucketMask := h₁.bucketMask, growthLeft := gl', items := items' }
    have hgl'_nat : gl'.toNat =
        h₁.growthLeft.toNat - (if entries₁[idx]'(by omega) = .empty then 1 else 0) := by
      dsimp only [gl']
      rw [hold_and]
      by_cases he : entries₁[idx]'(by omega) = .empty
      · simp only [he, ↓reduceIte]
        have hle1 : (1#64 : BitVec 64) ≤ h₁.growthLeft := by
          rw [BitVec.le_def]; change 1 ≤ h₁.growthLeft.toNat; omega
        rw [BitVec.toNat_sub_of_le hle1]; rfl
      · simp [he]
    have hitems'_nat : items'.toNat = h₁.items.toNat + 1 := by
      dsimp only [items']
      rw [BitVec.toNat_add]
      have c1 : (1#64 : BitVec 64).toNat = 1 := rfl
      rw [c1, Nat.mod_eq_of_lt (by omega)]
    have hgl'_bv : gl' = BitVec.ofNat 64 gl'.toNat := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt gl'.isLt]
    have hitems'_bv : items' = BitVec.ofNat 64 items'.toNat := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt items'.isLt]
    have hinv'_bv : SwissTableInv (entries₁.set idx (.full key val)) h'.growthLeft.toNat h'.items.toNat := by
      dsimp only [h']; rw [hgl'_nat, hitems'_nat]; exact hinv'
    have hcost_eq : liveTableCost (entries₁.set idx (.full key val)) = liveTableCost entries₁ :=
      liveTableCost_of_length_eq hlen'
    have hcnt_eq : liveTableCount (entries₁.set idx (.full key val)) = liveTableCount entries₁ := by
      unfold liveTableCount
      cases entries₁ with
      | nil => exact absurd rfl hent₁_ne
      | cons _ _ => cases idx <;> rfl
    dsimp only [post, hbInsertCallSpec, CallSpec.fn3_pair, CallSpec.a64, CallSpec.listGetD,
      AbiVal.as64, List.map, abiValOfVal, OuterFrame]
    rw [hmiss]
    ipm enter as [hGl', hItems', hBkt', hCtrl', [hCtrlPtr, hMaskPtr, hBlk, hPool]]
    ipm goal split right []
    · ipm goal exists (entries₁.set idx (.full key val))
      ipm goal split left []
      · ipm goal pure
        exact ⟨by omega, by rw [hcost_eq]; exact hbud₁, rfl⟩
      · rw [hcost_eq, hcnt_eq]
        ipm goal split right [hPool]
        · ipm have hBack' consuming [hBlk, hBkt', hCtrl'] by
            tableBackingOwn_close block h' (entries₁.set idx (.full key val))
              (hlen'.trans hlen)
              ⟨hbmask, hgl'_bv, hitems'_bv, halloc_ne, halloc_al, hctrl_nat, halloc_uva, halloc_u64⟩
          rw [← hbmask]
          ipm goal apply by u64MapOwn_close block mapPtr (entries₁.set idx (.full key val))
            (cliMapInsert key val mapM) h' ⟨hmap_ne, hmap_al, hmap_bnd, hinv'_bv, href'⟩
          ipm frame
        · ipm goal exact hPool
    · ipm frame
  ipm goal apply by hb_insert_outer_loop (post := post) (Frame := OuterFrame)
    mapPtr h₁.ctrl key val h₁.growthLeft h₁.items k entries₁ mapM
    hk2 hk30 hlen hinv₁ href₁ hret1 hcommit
    (2 ^ k) 0 (fxHash key) 0#64 _ (by omega)
    (fun _ _ hs => by omega) (fun _ hs => by omega) (Or.inl rfl)
    (by rw [and_two_pow_sub_one_eq _ hk30]; unfold probeGroupPos; simp)
  dsimp only [OuterFrame]
  ipm frame

/-- Atom-level proof of `hbInsertAtom` (`hashbrown_insert`), parameterized by `hreserve`. -/
theorem hb_insert_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr k v : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hreserve : AbiCallOk onExit (pl.symAddr reserveRehashSym) ctx
      (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr hbInsertAtom.id) ctx
      (hbInsertSpec ta.Pool m.Block mapPtr k v entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed) := by
  have hvenLoaded : ctx ⊢ AtomVeneersLoaded hbInsertAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr _ => by
        rw [InsertDecomp.hbInsert_relocs_eq] at hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact hpl_app.ven_hb_insert_rehash
  let mcs := 192 + Nat.max m.mallocStackNeed m.freeStackNeed
  refine VDec.V2.liftFn_abiCallOk_decompiled_withMaxCalleeStack
    hbInsertAtom InsertDecomp.hbInsertMachCFG InsertDecomp.hbInsertHints InsertDecomp.hbInsertIR
    (hbInsertCallSpec ta.Pool m.Block mapPtr k v entries mapM netBudget liveUsed sc
      m.mallocStackNeed m.freeStackNeed)
    mcs hcode hvenLoaded InsertDecomp.hbInsert_decompiled ?_
    (hstack := by dsimp only [hbInsertCallSpec, CallSpec.fn3_pair, CallSig.c,
      InsertDecomp.hbInsertHints, mcs]; omega)
    (hnonnull := by
      simp [VDec.Lift.FrameLayout.allAllocasNonNull, InsertDecomp.hbInsertHints])
    (hchkShape := by
      dsimp only [hbInsertCallSpec, CallSpec.fn3_pair, CallSig.c]
      decide)
  v2_start as [#hctx [%hpre hMap hPool]]
  rcases hpre with ⟨ha0, ha1, ha2, hbud⟩
  subst a0 a1 a2
  ipm have exists h, [pure hmap_pure, hCtrlPtr, hMaskPtr, hGl, hItems, hBack] consuming hMap by
    u64MapOwn_open m.Block mapPtr entries mapM
  rcases hmap_pure with ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩
  have hseed : (((0xa95#64 &&& 0xffffffff0000ffff#64 ||| 0x27220000#64) &&&
      0xffff0000ffffffff#64 ||| 0xc1b700000000#64) &&& 0xffffffffffff#64 |||
      0x517c000000000000#64) = FX_SEED := by decide
  wp_steps
  rw [show mapPtr + 0x10#64 = mapPtr + 16#64 from rfl]
  wp_steps
  simp only [hseed]
  wp_branch
  · -- Slow path (`h.growthLeft == 0`, `Blk 16`): call `reserve_rehash`, then `hb_insert_blk1`
    intro hbr
    simp only [VDec.IR.evalCond, VDec.IR.Val.as64] at hbr
    have hgl0 : h.growthLeft = 0#64 := beq_iff_eq.mp hbr
    have hgl_nat0 : h.growthLeft.toNat = 0 := by rw [hgl0]; rfl
    have hfull_or_nil :
        entries = [] ∨
          entries.countP BucketEntry.isFull + entries.countP BucketEntry.isDeleted =
            fullCapacity entries.length := by
      rcases hinv with ⟨hnil, _⟩ | ⟨k₀, _, _, hlen₀, hitems₀, hcap₀, _⟩
      · exact Or.inl hnil
      · right; rw [← hlen₀] at hcap₀; omega
    have hreserveV2 :
        ctx ⊢ FnSpecAt onExit (pl.symAddr reserveRehashSym)
          (reserveRehashCallSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
            m.mallocStackNeed m.freeStackNeed) :=
      fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _) (fun _ => Entails.rfl)
        (fun _ _ _ => Entails.rfl) hreserve
    have hsym0 :
        VDec.V2.symAddrOfSigs pl InsertDecomp.hbInsertMachCFG.symSigs 0 =
            pl.symAddr reserveRehashSym := by
      simp [VDec.V2.symAddrOfSigs, InsertDecomp.hbInsertMachCFG, LinkPlacement.targetBase]
    ipm have pers hreserveSpec consuming hctx by hreserveV2
    ipm have hMap consuming [hCtrlPtr, hMaskPtr, hGl, hItems, hBack] by
      u64MapOwn_close m.Block mapPtr entries mapM h
        ⟨hmap_ne, hmap_al, hmap_bnd, hinv, href⟩
    wp_steps
    refine EnvsEntails.conseq_goal
      (VDec.V2.wpOps_call_1
        (reserveRehashCallSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
          m.mallocStackNeed m.freeStackNeed)
        (by
          simp only [VDec.V2.CallCfg.checkCall, VDec.V2.symSigOfSigs,
            VDec.V2.symSigMatches, CallSig.fitsCall, reserveRehashCallSpec, CallSpec.fn4,
            CallSig.c, InsertDecomp.hbInsertMachCFG,
            RegLoc.gprs, RegLoc.simds, mcs, Nat.le_refl, decide_true, Bool.and_true]
          rfl)) ?_
    ipm goal split left []
    · dsimp only [VDec.V2.CallCfg.ofFn]
      rw [hsym0]
      ipm goal exact hreserveSpec
    · dsimp only [reserveRehashCallSpec, CallSpec.fn4, CallSpec.a64, CallSpec.listGetD,
        AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
        VDec.IR.envGetList, VDec.IR.envGet, VDec.IR.Val.as64]
      ipm goal split left [hMap, hPool]
      · ipm goal split left []
        · ipm goal pure
          exact ⟨rfl, rfl, rfl, hfull_or_nil, hbud⟩
        · ipm frame
      · ipm intro _r0, hCallPost
        ipm have exists entries₁, exists h₁, [pure hp₁, hHdr₁, hBack₁, hPool₁] from hyp hCallPost
        rcases hp₁ with ⟨hent₁_ne, hgrow₁, hdel₁_0, hbud₁, _, _, _, hinv₁, href₁⟩
        ipm have [hC₁, hM₁, hG₁, hI₁] consuming hHdr₁ by rawMapHdrOwn_open mapPtr h₁
        wp_steps
        wp_jump
        ipm goal apply by hb_insert_blk1 ta.Pool m.Block mapPtr k v entries entries₁ h₁ mapM
          netBudget liveUsed sc m.mallocStackNeed m.freeStackNeed
          hmap_ne hmap_al hmap_bnd hent₁_ne hgrow₁ (by rw [hdel₁_0]; exact Nat.zero_le _)
          hbud₁ hinv₁ href₁
        ipm frame
  · -- Fast path (`h.growthLeft ≠ 0`): directly into `hb_insert_blk1`
    intro hbr
    simp only [VDec.IR.evalCond, VDec.IR.Val.as64] at hbr
    have hgl_ne0 : h.growthLeft ≠ 0#64 := beq_eq_false_iff_ne.mp hbr
    have hgrow : 0 < h.growthLeft.toNat := by
      by_cases hz : h.growthLeft.toNat = 0
      · exact absurd (BitVec.eq_of_toNat_eq hz) hgl_ne0
      · omega
    have hent_ne : entries ≠ [] := by
      intro hnil; subst hnil
      have ⟨hz, _⟩ := SwissTableInv_of_nil hinv
      omega
    have hcost_cancel : liveUsed - liveTableCost entries + liveTableCost entries = liveUsed :=
      Nat.sub_add_cancel hbud.1
    rw [show ta.Pool netBudget liveUsed (liveTableCount entries) sc =
          ta.Pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries)
            (liveTableCount entries) sc by rw [hcost_cancel]]
    ipm goal apply by hb_insert_blk1 ta.Pool m.Block mapPtr k v entries entries h mapM
      netBudget liveUsed sc m.mallocStackNeed m.freeStackNeed
      hmap_ne hmap_al hmap_bnd hent_ne hgrow (Nat.le_refl _)
      (by rw [hcost_cancel]; exact hbud.2.1) hinv href
    ipm frame

/-- Public symbol-level contract for `hashbrown_insert`, parameterized by `hreserve` so
    `Insert.lean` compiles independently in parallel with `ReserveRehash.lean`. -/
theorem hb_insert_with_reserve_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (mapPtr k v : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool)
    (hpl_app : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hreserve : AbiCallOk onExit (pl.symAddr reserveRehashSym) ctx
      (reserveRehashOneSpec ta.Pool m.Block mapPtr k entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed)) :
    AbiCallOk onExit (pl.symAddr "hashbrown_insert") ctx
      (hbInsertSpec ta.Pool m.Block mapPtr k v entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed) := by
  rw [hpl_app.sym_hb_insert]
  exact hb_insert_atom_ok m ta mapPtr k v entries mapM netBudget liveUsed sc
    hpl_app hcode hreserve

end CaseStudies.Hashbrown.Proofs.V2

end

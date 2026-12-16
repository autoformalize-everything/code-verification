/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b

/-!
# Sub-Slice Byte-Peek, Split & Empty-`Vec` Helpers (`Protocol.SessionMerge3e`)

Proves `ptsTo_sub_cons_u8`, `ptsTo_sub_last_u8`, `pack_empty_vec_u8`, `ptsTo_pair64_split`,
and shared cursor-advance helpers reused across `Chain::merge`, `SessionStructure::merge_field`,
and `SessionRecord::deserialize`, for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3e

open Arm64 (leBytes64)
open AtomSep (
  SepProp Dfrac Entails ptsTo ptsToU8 ptsToU64
  ptsTo_append sepExists_intro pure_sepConj_intro_left
)
open CryptoVerification.LibsignalProtoCodec (decodeVarint decodeKey)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (drop_chain)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ptsTo_cons_u8 ptsTo_last_u8)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (decodeVarint_len_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64 sub_ptr_bound)

theorem signExtend64_lsb63_eq (b : BitVec 8) :
    (b.signExtend 64).getLsbD 63 = b[7] := by revert b; decide

/-! ## 1. Reusable Sub-Slice Byte-Peek, Split & Empty-`Vec` Helpers -/

theorem ptsTo_split_at_drop {dataPtr : BitVec 64} {dq : Dfrac} {bs cur : List (BitVec 8)}
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length)) :
    ptsTo dataPtr dq bs =
      (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - cur.length)) dq cur) := by
  have htd := (List.take_append_drop (bs.length - cur.length) bs).symm; rw [← hdrop] at htd
  have htl : (bs.take (bs.length - cur.length)).length = bs.length - cur.length :=
    List.length_take_of_le (Nat.sub_le _ _)
  have h := ptsTo_append (addr := dataPtr) (dq := dq)
    (bs1 := bs.take (bs.length - cur.length)) (bs2 := cur) (by rw [htl]; omega)
  rwa [← htd, htl] at h

theorem ptsTo_sub_cons_u8 {dataPtr : BitVec 64} {dq : Dfrac} {bs rest : List (BitVec 8)}
    {b0 : BitVec 8} (hbs_cap : bs.length ≤ PROTO_LEN_CAP)
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ bs.length)
    (hdrop : b0 :: rest = bs.drop (bs.length - (b0 :: rest).length)) :
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - (b0 :: rest).length)
    ptsTo dataPtr dq bs =
      (ptsTo dataPtr dq (bs.take (bs.length - (b0 :: rest).length)) ∗
       ptsToU8 curPtr dq b0 ∗ ptsTo (curPtr + 1#64) dq rest) := by
  have hcur_bd := sub_ptr_bound (proto_cap_lt64 hbs_cap) hbnd hcur_le
  dsimp only; rw [ptsTo_split_at_drop hbnd hcur_le hdrop, ptsTo_cons_u8 hcur_bd]

theorem ptsTo_sub_last_u8 {dataPtr : BitVec 64} {dq : Dfrac} {bs cur : List (BitVec 8)}
    (hne : cur ≠ []) (hbs_cap : bs.length ≤ PROTO_LEN_CAP)
    (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : cur.length ≤ bs.length)
    (hdrop : cur = bs.drop (bs.length - cur.length)) :
    let curPtr := dataPtr + BitVec.ofNat 64 (bs.length - cur.length)
    ptsTo dataPtr dq bs =
      (ptsTo dataPtr dq (bs.take (bs.length - cur.length)) ∗
       ptsTo curPtr dq (cur.take (cur.length - 1)) ∗
       ptsToU8 (dataPtr + BitVec.ofNat 64
         (bs.length - cur.length + cur.length + 18446744073709551615)) dq (cur.getLast hne)) := by
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  have hcur_pos : 1 ≤ cur.length := List.length_pos_iff.mpr hne
  have hcur_lt64 : cur.length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hbs_lt64
  dsimp only; rw [ptsTo_split_at_drop hbnd hcur_le hdrop, ptsTo_last_u8 hne hcur_lt64]
  have haddr : dataPtr + BitVec.ofNat 64 (bs.length - cur.length) + BitVec.ofNat 64 cur.length - 1#64 =
      dataPtr + BitVec.ofNat 64 (bs.length - cur.length + cur.length + 18446744073709551615) := by
    have hsum : BitVec.ofNat 64 (bs.length - cur.length) + BitVec.ofNat 64 cur.length - 1#64 =
        BitVec.ofNat 64 (bs.length - cur.length + cur.length + 18446744073709551615) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega),
          BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hsub : ∀ a b c : BitVec 64, a + b - c = a + (b - c) := fun _ _ _ => by bv_omega
    rw [BitVec.add_assoc, hsub dataPtr, hsum]
  rw [haddr]

theorem fast1_cursor_advance_u64 {bufPtrPtr slicePtr dataPtr : BitVec 64}
    {bs rest : List (BitVec 8)} {b0 : BitVec 8}
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64)
    (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ bs.length)
    (hdrop : b0 :: rest = bs.drop (bs.length - (b0 :: rest).length)) :
    rest.length ≤ bs.length ∧ rest = bs.drop (bs.length - rest.length) ∧
    (ptsToU64 bufPtrPtr .full slicePtr ∗
     ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (rest.length + 1) + 1)) ∗
     ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1) - 1#64)) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest := by
  obtain ⟨hr_le, hr_drop⟩ := drop_chain (next := rest) hcur_le hdrop (by simp) (by simp)
  have hbs_lt64 := proto_cap_lt64 hbs_cap; have hr_bd := sub_ptr_bound hbs_lt64 hbnd hr_le
  simp only [List.length_cons] at hcur_le
  have hl : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega
  refine ⟨hr_le, hr_drop, ?_⟩
  rw [show bs.length - (rest.length + 1) + 1 = bs.length - rest.length by omega, hl]
  exact pure_sepConj_intro_left ⟨hbp8, hsl16, hr_bd⟩ (by sep_frame)

theorem slice_varint_cursor_advance_u64 {bufPtrPtr slicePtr dataPtr key : BitVec 64}
    {bs rest bs1 : List (BitVec 8)} {b0 : BitVec 8}
    (hbs_cap : bs.length ≤ PROTO_LEN_CAP) (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64)
    (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64) (hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ bs.length)
    (hdrop : b0 :: rest = bs.drop (bs.length - (b0 :: rest).length))
    (hdv : decodeVarint (b0 :: rest) = some (key, bs1)) :
    ¬ (BitVec.ofNat 64 (rest.length + 1) < BitVec.ofNat 64 (rest.length + 1 - bs1.length)) ∧
    bs1.length ≤ bs.length ∧ bs1 = bs.drop (bs.length - bs1.length) ∧
    (ptsToU64 bufPtrPtr .full slicePtr ∗
     ptsToU64 slicePtr .full
       (dataPtr + BitVec.ofNat 64 (bs.length - (rest.length + 1) + (rest.length + 1 - bs1.length))) ∗
     ptsToU64 (slicePtr + 8#64) .full
       (BitVec.ofNat 64 (rest.length + 1) - BitVec.ofNat 64 (rest.length + 1 - bs1.length))) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - bs1.length)) bs1 := by
  have hbs_lt64 := proto_cap_lt64 hbs_cap
  obtain ⟨_, hbs1_lt, hbs1_drop0⟩ := decodeVarint_len_drop hdv
  obtain ⟨hbs1_le, hbs1_drop⟩ := drop_chain hcur_le hdrop (Nat.le_of_lt hbs1_lt) hbs1_drop0
  have hbs1_bd := sub_ptr_bound hbs_lt64 hbnd hbs1_le
  simp only [List.length_cons] at hbs1_lt hcur_le
  have hnlt : ¬ (BitVec.ofNat 64 (rest.length + 1) < BitVec.ofNat 64 (rest.length + 1 - bs1.length)) := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hl : BitVec.ofNat 64 (rest.length + 1) - BitVec.ofNat 64 (rest.length + 1 - bs1.length) =
      BitVec.ofNat 64 bs1.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]; omega
  refine ⟨hnlt, hbs1_le, hbs1_drop, ?_⟩
  rw [show bs.length - (rest.length + 1) + (rest.length + 1 - bs1.length) = bs.length - bs1.length by omega, hl]
  exact pure_sepConj_intro_left ⟨hbp8, hsl16, hbs1_bd⟩ (by sep_frame)

theorem pack_empty_vec_u8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hbd : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
      RustVecU8Own block p .full [] := by
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  simp only [↓reduceIte, List.length_nil, AtomSep.sepConj_emp]
  exact pure_sepConj_intro_left ⟨hbd, Nat.le_refl _, by decide, by decide, by decide⟩ (by sep_frame)

theorem ptsTo_pair64_split (p : BitVec 64) (v1 v2 : BitVec 64) (_hbd : p.toNat + 16 ≤ 2 ^ 64) :
    ptsTo p .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 p .full v1 ∗ ptsToU64 (p + 8#64) .full v2) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 v1) (bs2 := leBytes64 v2)
    (by simp [leBytes64])
  rwa [show (leBytes64 v1).length = 8 by simp] at h

theorem ptsTo_join_wt_tail38 (p : BitVec 64) (kw : BitVec 64) (b0 b1 : BitVec 8)
    (tail38 : List (BitVec 8)) (ht38 : tail38.length = 38) :
    (ptsTo p .full (leBytes64 kw) ∗ ptsTo (p + 8#64) .full [b0] ∗
     ptsTo (p + 9#64) .full [b1] ∗ ptsTo (p + 10#64) .full tail38) =
    ptsTo p .full (leBytes64 kw ++ ([b0, b1] ++ tail38)) := by
  have h1 := (ptsTo_append (addr := p + 9#64) (dq := .full) (bs1 := [b1]) (bs2 := tail38) (by simp [ht38])).symm
  have h2 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := b1 :: tail38) (by simp [ht38])).symm
  have h3 := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 kw) (bs2 := [b0, b1] ++ tail38) (by simp [leBytes64, ht38])).symm
  simp only [List.singleton_append, List.length_singleton] at h1 h2
  rw [show (p + 9#64) + 1#64 = p + 10#64 by bv_omega] at h1
  rw [show (p + 8#64) + 1#64 = p + 9#64 by bv_omega] at h2
  rw [show (leBytes64 kw).length = 8 by simp] at h3
  rw [h1, h2]; exact h3

theorem pack_cursor_u64 {bufPtrPtr slicePtr dPtr : BitVec 64} {cur : List (BitVec 8)}
    (hbp8 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hbd : dPtr.toNat + cur.length ≤ 2 ^ 64) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full dPtr ∗
     ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ⊢
    ProstBufCursorOwn bufPtrPtr slicePtr dPtr cur :=
  pure_sepConj_intro_left ⟨hbp8, hsl16, hbd⟩ (by sep_frame)

theorem decodeKey_none_of_varint_none {cur : List (BitVec 8)} (h : decodeVarint cur = none) :
    decodeKey cur = none := by simp [decodeKey, h]

end LibsignalBinary.Proofs.Protocol.SessionMerge3e

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import Mathlib.Algebra.Group.Nat.Defs
public import Symbolic.Proofs.Swarm.SHARED.SpqrX.Prost.MessageMerge.AppendX -- proof-setup: allow-public-import

/-!
# SPQR V1 `PqRatchetState` Parameter-Preservation Roundtrip

Proves that `VersionNegotiationPB` roundtrips under `Proto.mergeFieldsLoop` and that decoding
`PqRatchetState.encodeRaw m` (when under `2^64` bytes) preserves `versionNegotiation` and all
`chain` parameters, yielding the unfolded `SpqrOooBounded` consequence `ooo_of_decodeState`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.TRREF.GrowthOoo

open CryptoVerification CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1.Prost.MessageMerge
open CryptoVerification.SpqrV1.Prost.MessageMerge.SymP3

/-! ## Varint and Key Roundtrips -/

private theorem toNat_and_mask {n : Nat} (x m : BitVec n) (k : Nat)
    (hm : m.toNat = 2 ^ k - 1) : (x &&& m).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, hm]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat k

private theorem or_80_not_lt_80 (b : BitVec 8) : ¬ ((b ||| 0x80#8) < 0x80#8) := by
  revert b; decide

private theorem or_80_and_7f (b : BitVec 8) :
    (b ||| 0x80#8) &&& 0x7f#8 = b &&& 0x7f#8 := by revert b; decide

private theorem truncate8_and7f_zeroExtend64 (w : BitVec 64) :
    (w.truncate 8 &&& 0x7f#8).zeroExtend 64 = w &&& 0x7f#64 := by
  apply BitVec.eq_of_toNat_eq
  change ((w.setWidth 8 &&& 0x7f#8).setWidth 64).toNat = (w &&& 0x7f#64).toNat
  rw [BitVec.toNat_setWidth, toNat_and_mask _ 0x7f#8 7 rfl, BitVec.toNat_setWidth,
    toNat_and_mask _ 0x7f#64 7 rfl]
  omega

private theorem low_or_high (w : BitVec 64) :
    (w &&& 0x7f#64) ||| (w >>> 7) <<< 7 = w := by
  apply BitVec.eq_of_toNat_eq
  have hor := Nat.two_pow_add_eq_or_of_lt (i := 7) (b := w.toNat % 128) (by omega) (w.toNat / 128)
  have hlt := w.isLt
  rw [BitVec.toNat_or, toNat_and_mask _ 0x7f#64 7 rfl, BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow] at hor hlt ⊢
  rw [show w.toNat / 128 * 128 % 18446744073709551616 = 128 * (w.toNat / 128) by omega,
    Nat.or_comm, ← hor]
  omega

theorem decodeVarintAux_encodeVarintAux (k : Nat) :
    ∀ (i : Nat) (acc w : BitVec 64) (rest : Bytes),
      i + k = 10 → 0 < k → w.toNat < 2 ^ (7 * k - 6) →
      Proto.decodeVarintAux k i acc (Proto.encodeVarintAux k w ++ rest) =
        .ok (acc ||| (w <<< (i * 7)), rest) := by
  induction k with
  | zero => intro _ _ _ _ _ hk; omega
  | succ k ih =>
    intro i acc w rest hik _ hw
    by_cases hlt : w < 0x80#64
    · simp only [Proto.encodeVarintAux, hlt, ↓reduceIte, List.cons_append, List.nil_append]
      have hlt_n : w.toNat < 128 := hlt
      have hbyte : (w.truncate 8 &&& 0x7f#8).zeroExtend 64 = w := by
        rw [truncate8_and7f_zeroExtend64]
        apply BitVec.eq_of_toNat_eq
        rw [toNat_and_mask _ 0x7f#64 7 rfl]
        omega
      by_cases hi9 : i = 9
      · subst hi9
        have hk0 : k = 0 := by omega
        subst hk0
        have hw2 : w.toNat < 2 := by simpa using hw
        have hng2 : ¬ (w.truncate 8 ≥ 0x02#8) := by
          change ¬ (2 ≤ (w.setWidth 8).toNat)
          rw [BitVec.toNat_setWidth]
          omega
        simp [Proto.decodeVarintAux, hng2, hbyte]
      · have hb80 : w.truncate 8 < 0x80#8 := by
          change (w.setWidth 8).toNat < 128
          rw [BitVec.toNat_setWidth]
          omega
        simp [Proto.decodeVarintAux, beq_false_of_ne hi9, hb80, hbyte]
    · simp only [Proto.encodeVarintAux, hlt, ↓reduceIte, List.cons_append]
      have hw_ge : 128 ≤ w.toNat := by change ¬ (w.toNat < 128) at hlt; omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · simp at hw; omega
        · exact h
      have hbyte : ((w.truncate 8 ||| 0x80#8) &&& 0x7f#8).zeroExtend 64 = w &&& 0x7f#64 := by
        rw [or_80_and_7f, truncate8_and7f_zeroExtend64]
      have hw' : (w >>> 7).toNat < 2 ^ (7 * k - 6) := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        have he : 7 * (k + 1) - 6 = 7 + (7 * k - 6) := by omega
        rw [he, Nat.pow_add] at hw
        exact hw
      have hsplit : ((w &&& 0x7f#64) <<< (i * 7)) ||| ((w >>> 7) <<< ((i + 1) * 7)) =
          w <<< (i * 7) := by
        rw [show (i + 1) * 7 = 7 + i * 7 by omega, BitVec.shiftLeft_add,
          ← BitVec.shiftLeft_or_distrib, low_or_high]
      simp only [Proto.decodeVarintAux, beq_false_of_ne (show i ≠ 9 by omega),
        Bool.false_eq_true, ↓reduceIte, or_80_not_lt_80, hbyte]
      rw [ih (i + 1) _ (w >>> 7) rest (by omega) hk hw', BitVec.or_assoc, hsplit]

theorem decodeVarint_encodeVarint_append (v : BitVec 64) (rest : Bytes) :
    Proto.decodeVarint (Proto.encodeVarint v ++ rest) = .ok (v, rest) := by
  simpa [Proto.decodeVarint, Proto.encodeVarint] using
    decodeVarintAux_encodeVarintAux 10 0 0#64 v rest rfl (by decide) (by simpa using v.isLt)

theorem encodeVarint_ne_nil (v : BitVec 64) : Proto.encodeVarint v ≠ [] := by
  unfold Proto.encodeVarint Proto.encodeVarintAux; split <;> simp

theorem encodeKey_ne_nil (tag : BitVec 32) (wt : Proto.WireType) :
    Proto.encodeKey tag wt ≠ [] := encodeVarint_ne_nil _

theorem decodeKey_encodeKey_append (tag : BitVec 32) (wt : Proto.WireType) (rest : Bytes)
    (h1 : 1#32 ≤ tag) (h2 : tag ≤ 0x1fffffff#32) :
    Proto.decodeKey (Proto.encodeKey tag wt ++ rest) = .ok ((tag, wt), rest) := by
  unfold Proto.decodeKey Proto.encodeKey
  rw [decodeVarint_encodeVarint_append]
  dsimp only [Bind.bind, Except.bind]
  have htag_le : tag.toNat ≤ 0x1fffffff := h2
  have hwt_lt : wt.toU32.toNat < 8 := by cases wt <;> decide
  have hsh : (tag <<< 3).toNat = 8 * tag.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; simp only [Nat.reducePow]; omega
  have hkey_nat : (((tag <<< 3) ||| wt.toU32).zeroExtend 64).toNat =
      8 * tag.toNat + wt.toU32.toNat := by
    have hor := Nat.two_pow_add_eq_or_of_lt (i := 3) (b := wt.toU32.toNat) hwt_lt tag.toNat
    simp only [Nat.reducePow] at hor
    change (((tag <<< 3) ||| wt.toU32).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_or, hsh, ← hor]
    omega
  have hnot_gt : ¬ ((((tag <<< 3) ||| wt.toU32).zeroExtend 64) > 0xffffffff#64) := by
    change ¬ (0xffffffff < (((tag <<< 3) ||| wt.toU32).zeroExtend 64).toNat); rw [hkey_nat]; omega
  have hand : (((tag <<< 3) ||| wt.toU32).zeroExtend 64) &&& 0x7#64 = wt.toU32.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_and_mask _ 0x7#64 3 rfl, hkey_nat]
    change _ = (wt.toU32.setWidth 64).toNat
    rw [BitVec.toNat_setWidth]
    omega
  have hwt_of : Proto.WireType.ofU64? (wt.toU32.zeroExtend 64) = some wt := by cases wt <;> rfl
  have hshr : (((((tag <<< 3) ||| wt.toU32).zeroExtend 64) >>> 3).truncate 32) = tag := by
    apply BitVec.eq_of_toNat_eq
    change (((((tag <<< 3) ||| wt.toU32).zeroExtend 64) >>> 3).setWidth 32).toNat = tag.toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hkey_nat, Nat.shiftRight_eq_div_pow]
    simp only [Nat.reducePow]
    omega
  have hnot_lt_min : ¬ (tag < Proto.MIN_TAG) := Nat.not_lt.mpr h1
  simp only [hnot_gt, ↓reduceIte, hand, hwt_of, hshr, hnot_lt_min]

/-! ## Scalar, Bytes, and Submessage Mergers -/

theorem takeExact_append (v rest : Bytes) :
    Proto.takeExact v.length (v ++ rest) = .ok (v, rest) := by
  rw [takeExact_eq_take_drop]; simp

theorem mergeUint32_encodeVarint_append (v : BitVec 32) (rest : Bytes) :
    Proto.mergeUint32 .varint (Proto.encodeVarint (v.zeroExtend 64) ++ rest) = .ok (v, rest) := by
  simp [Proto.mergeUint32, Proto.checkWireType, decodeVarint_encodeVarint_append,
    Bind.bind, Except.bind]

theorem mergeUint64_encodeVarint_append (v : BitVec 64) (rest : Bytes) :
    Proto.mergeUint64 .varint (Proto.encodeVarint v ++ rest) = .ok (v, rest) := by
  simp [Proto.mergeUint64, Proto.checkWireType, decodeVarint_encodeVarint_append,
    Bind.bind, Except.bind]

theorem mergeInt32_encodeVarint_append (v : BitVec 32) (rest : Bytes) :
    Proto.mergeInt32 .varint (Proto.encodeVarint (v.signExtend 64) ++ rest) = .ok (v, rest) := by
  unfold Proto.mergeInt32 Proto.checkWireType
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
    decodeVarint_encodeVarint_append, Except.ok.injEq, Prod.mk.injEq, and_true]
  ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega

theorem mergeBytes_encode_append (v rest : Bytes) (hv : v.length < 2 ^ 64) :
    Proto.mergeBytes .lengthDelimited
      (Proto.encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) = .ok (v, rest) := by
  have hl : (BitVec.ofNat 64 v.length).toNat = v.length := by rw [BitVec.toNat_ofNat]; omega
  simp [Proto.mergeBytes, Proto.checkWireType, decodeVarint_encodeVarint_append, hl,
    takeExact_append, Bind.bind, Except.bind]

theorem mergeMessage_encodeMessage_append {M : Type}
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat →
      Except Proto.DecodeErr (M × Bytes))
    (encodeRaw : M → Bytes) (m0 sub : M) (rest : Bytes) (depth' : Nat)
    (hsub : (encodeRaw sub).length < 2 ^ 64) :
    Proto.mergeMessage mergeField .lengthDelimited m0
      (Proto.encodeVarint (BitVec.ofNat 64 (encodeRaw sub).length) ++ (encodeRaw sub ++ rest))
      (depth' + 1) =
    (do let m' ← Proto.mergeFieldsLoop mergeField (encodeRaw sub).length m0 (encodeRaw sub) depth'
        .ok (m', rest)) := by
  have hl : (BitVec.ofNat 64 (encodeRaw sub).length).toNat = (encodeRaw sub).length := by
    rw [BitVec.toNat_ofNat]; omega
  simp [Proto.mergeMessage, Proto.checkWireType, decodeVarint_encodeVarint_append, hl,
    takeExact_append, Bind.bind, Except.bind]

theorem mergeOptMessage_encodeMessage_append {M : Type} [Inhabited M]
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat →
      Except Proto.DecodeErr (M × Bytes))
    (encodeRaw : M → Bytes) (opt : Option M) (sub : M) (rest : Bytes) (depth' : Nat)
    (hsub : (encodeRaw sub).length < 2 ^ 64) :
    Proto.mergeOptMessage mergeField .lengthDelimited opt
      (Proto.encodeVarint (BitVec.ofNat 64 (encodeRaw sub).length) ++ (encodeRaw sub ++ rest))
      (depth' + 1) =
    (do let m' ← Proto.mergeFieldsLoop mergeField (encodeRaw sub).length
          (opt.getD default) (encodeRaw sub) depth'
        .ok (some m', rest)) := by
  unfold Proto.mergeOptMessage
  rw [mergeMessage_encodeMessage_append mergeField encodeRaw (opt.getD default) sub rest depth' hsub]
  rcases Proto.mergeFieldsLoop mergeField (encodeRaw sub).length (opt.getD default)
    (encodeRaw sub) depth' <;> rfl

/-! ## `mergeFieldsLoop` Field-Peeling Steps -/

theorem mergeFieldsLoop_nil {M : Type}
    (mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat →
      Except Proto.DecodeErr (M × Bytes))
    (fuel : Nat) (m : M) (depth : Nat) :
    Proto.mergeFieldsLoop mergeField fuel m [] depth = .ok m := by cases fuel <;> rfl

theorem mergeFieldsLoop_encodeKey_step {M : Type}
    {mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat →
      Except Proto.DecodeErr (M × Bytes)}
    (hmf : ∀ m tag wt depth', ProtoPrefixStep (fun bs => mergeField m tag wt bs depth'))
    (m : M) (tag : BitVec 32) (wt : Proto.WireType) (rest : Bytes) (depth : Nat)
    (h1 : 1#32 ≤ tag) (h2 : tag ≤ 0x1fffffff#32) :
    Proto.mergeFieldsLoop mergeField (Proto.encodeKey tag wt ++ rest).length
      m (Proto.encodeKey tag wt ++ rest) depth =
    (do let (m', rest') ← mergeField m tag wt rest depth
        Proto.mergeFieldsLoop mergeField rest'.length m' rest' depth) := by
  have hdk := decodeKey_encodeKey_append tag wt rest h1 h2
  rcases hmf_res : mergeField m tag wt rest depth with e | ⟨m', rest'⟩
  · obtain ⟨b, tl, hcons⟩ := List.exists_cons_of_ne_nil
      (List.append_ne_nil_of_left_ne_nil (encodeKey_ne_nil tag wt) rest)
    rw [hcons] at hdk ⊢
    simp [Proto.mergeFieldsLoop, hdk, hmf_res, Bind.bind, Except.bind]
  · exact (mergeFieldsLoop_step_of_ok hmf m m' depth hdk hmf_res).2

private theorem mergeFieldsLoop_encodeVarintField {M α : Type}
    {mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes)}
    (hmf : ∀ m tag wt depth', ProtoPrefixStep (fun bs => mergeField m tag wt bs depth'))
    {mergeVal : Proto.WireType → Bytes → Except Proto.DecodeErr (α × Bytes)}
    {toU64 : α → BitVec 64} (hmerge : ∀ v rest, mergeVal .varint (Proto.encodeVarint (toU64 v) ++ rest) = .ok (v, rest))
    (upd : M → α → M) (m : M) (tag : BitVec 32) (v zero : α) [Decidable (v = zero)] [BEq α]
    (hbeq : (v == zero) = decide (v = zero)) (rest : Bytes) (depth : Nat)
    (h1 : 1#32 ≤ tag) (h2 : tag ≤ 0x1fffffff#32) (hupd0 : v = zero → upd m zero = m)
    (hfield : ∀ bs, mergeField m tag .varint bs depth =
      (do let (x, bs') ← mergeVal .varint bs; .ok (upd m x, bs'))) :
    Proto.mergeFieldsLoop mergeField
      ((if v == zero then [] else Proto.encodeKey tag .varint ++ Proto.encodeVarint (toU64 v)) ++ rest).length
      m ((if v == zero then [] else Proto.encodeKey tag .varint ++ Proto.encodeVarint (toU64 v)) ++ rest) depth =
    Proto.mergeFieldsLoop mergeField rest.length (upd m v) rest depth := by
  by_cases hv : v = zero
  · subst hv; simp [hbeq, hupd0 rfl]
  · simp only [hbeq, decide_eq_false hv, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rw [mergeFieldsLoop_encodeKey_step hmf m tag .varint (Proto.encodeVarint (toU64 v) ++ rest) depth h1 h2,
      hfield, hmerge]; rfl

theorem mergeFieldsLoop_encodeUint32Field {M : Type}
    {mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes)}
    (hmf : ∀ m tag wt depth', ProtoPrefixStep (fun bs => mergeField m tag wt bs depth'))
    (upd : M → BitVec 32 → M) (m : M) (tag : BitVec 32) (v : BitVec 32) (rest : Bytes) (depth : Nat)
    (h1 : 1#32 ≤ tag) (h2 : tag ≤ 0x1fffffff#32) (hupd0 : v = 0#32 → upd m 0#32 = m)
    (hfield : ∀ bs, mergeField m tag .varint bs depth =
      (do let (x, bs') ← Proto.mergeUint32 .varint bs; .ok (upd m x, bs'))) :
    Proto.mergeFieldsLoop mergeField (Proto.encodeUint32Field tag v ++ rest).length
      m (Proto.encodeUint32Field tag v ++ rest) depth =
    Proto.mergeFieldsLoop mergeField rest.length (upd m v) rest depth :=
  mergeFieldsLoop_encodeVarintField hmf mergeUint32_encodeVarint_append upd m tag v 0#32
    rfl rest depth h1 h2 hupd0 hfield

theorem mergeFieldsLoop_encodeUint64Field {M : Type}
    {mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes)}
    (hmf : ∀ m tag wt depth', ProtoPrefixStep (fun bs => mergeField m tag wt bs depth'))
    (upd : M → BitVec 64 → M) (m : M) (tag : BitVec 32) (v : BitVec 64) (rest : Bytes) (depth : Nat)
    (h1 : 1#32 ≤ tag) (h2 : tag ≤ 0x1fffffff#32) (hupd0 : v = 0#64 → upd m 0#64 = m)
    (hfield : ∀ bs, mergeField m tag .varint bs depth =
      (do let (x, bs') ← Proto.mergeUint64 .varint bs; .ok (upd m x, bs'))) :
    Proto.mergeFieldsLoop mergeField (Proto.encodeUint64Field tag v ++ rest).length
      m (Proto.encodeUint64Field tag v ++ rest) depth =
    Proto.mergeFieldsLoop mergeField rest.length (upd m v) rest depth :=
  mergeFieldsLoop_encodeVarintField hmf mergeUint64_encodeVarint_append upd m tag v 0#64
    rfl rest depth h1 h2 hupd0 hfield

theorem mergeFieldsLoop_encodeInt32Field {M : Type}
    {mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes)}
    (hmf : ∀ m tag wt depth', ProtoPrefixStep (fun bs => mergeField m tag wt bs depth'))
    (upd : M → BitVec 32 → M) (m : M) (tag : BitVec 32) (v : BitVec 32) (rest : Bytes) (depth : Nat)
    (h1 : 1#32 ≤ tag) (h2 : tag ≤ 0x1fffffff#32) (hupd0 : v = 0#32 → upd m 0#32 = m)
    (hfield : ∀ bs, mergeField m tag .varint bs depth =
      (do let (x, bs') ← Proto.mergeInt32 .varint bs; .ok (upd m x, bs'))) :
    Proto.mergeFieldsLoop mergeField (Proto.encodeInt32Field tag v ++ rest).length
      m (Proto.encodeInt32Field tag v ++ rest) depth =
    Proto.mergeFieldsLoop mergeField rest.length (upd m v) rest depth :=
  mergeFieldsLoop_encodeVarintField hmf mergeInt32_encodeVarint_append upd m tag v 0#32
    rfl rest depth h1 h2 hupd0 hfield

theorem mergeFieldsLoop_encodeBytesField {M : Type}
    {mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat →
      Except Proto.DecodeErr (M × Bytes)}
    (hmf : ∀ m tag wt depth', ProtoPrefixStep (fun bs => mergeField m tag wt bs depth'))
    (upd : M → Bytes → M) (m : M) (tag : BitVec 32) (v rest : Bytes) (depth : Nat)
    (h1 : 1#32 ≤ tag) (h2 : tag ≤ 0x1fffffff#32) (hv_len : v.length < 2 ^ 64)
    (hupd0 : v = [] → upd m [] = m)
    (hfield : ∀ bs, mergeField m tag .lengthDelimited bs depth =
      (do let (x, bs') ← Proto.mergeBytes .lengthDelimited bs; .ok (upd m x, bs'))) :
    Proto.mergeFieldsLoop mergeField (Proto.encodeBytesField tag v ++ rest).length
      m (Proto.encodeBytesField tag v ++ rest) depth =
    Proto.mergeFieldsLoop mergeField rest.length (upd m v) rest depth := by
  unfold Proto.encodeBytesField Proto.encodeBytesUncond
  cases hv : v.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc]
    rw [mergeFieldsLoop_encodeKey_step hmf m tag .lengthDelimited
          (Proto.encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) depth h1 h2,
      hfield, mergeBytes_encode_append v rest hv_len]
    rfl
  · have hv_nil : v = [] := List.isEmpty_iff.mp hv
    subst hv_nil; simp [hupd0 rfl]

theorem mergeFieldsLoop_encodeMessage {M S : Type}
    {mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat →
      Except Proto.DecodeErr (M × Bytes)}
    (hmf : ∀ m tag wt depth', ProtoPrefixStep (fun bs => mergeField m tag wt bs depth'))
    (subMergeField : S → BitVec 32 → Proto.WireType → Bytes → Nat →
      Except Proto.DecodeErr (S × Bytes))
    (encodeRaw : S → Bytes) (upd : M → S → M) (m : M) (s0 sub : S) (tag : BitVec 32)
    (rest : Bytes) (depth' : Nat) (h1 : 1#32 ≤ tag) (h2 : tag ≤ 0x1fffffff#32)
    (hsub : (encodeRaw sub).length < 2 ^ 64)
    (hfield : ∀ bs, mergeField m tag .lengthDelimited bs (depth' + 1) =
      (do let (s', bs') ← Proto.mergeMessage subMergeField .lengthDelimited s0 bs (depth' + 1)
          .ok (upd m s', bs'))) :
    Proto.mergeFieldsLoop mergeField (Proto.encodeMessage encodeRaw tag sub ++ rest).length
      m (Proto.encodeMessage encodeRaw tag sub ++ rest) (depth' + 1) =
    (do let s' ← Proto.mergeFieldsLoop subMergeField (encodeRaw sub).length s0
          (encodeRaw sub) depth'
        Proto.mergeFieldsLoop mergeField rest.length (upd m s') rest (depth' + 1)) := by
  unfold Proto.encodeMessage; simp only [List.append_assoc]
  rw [mergeFieldsLoop_encodeKey_step hmf m tag .lengthDelimited
        (Proto.encodeVarint (BitVec.ofNat 64 (encodeRaw sub).length) ++
          (encodeRaw sub ++ rest)) (depth' + 1) h1 h2,
    hfield, mergeMessage_encodeMessage_append subMergeField encodeRaw s0 sub rest depth' hsub]
  rcases Proto.mergeFieldsLoop subMergeField (encodeRaw sub).length s0 (encodeRaw sub) depth' <;>
    rfl

theorem mergeFieldsLoop_encodeOptMessage {M S : Type} [Inhabited S]
    {mergeField : M → BitVec 32 → Proto.WireType → Bytes → Nat →
      Except Proto.DecodeErr (M × Bytes)}
    (hmf : ∀ m tag wt depth', ProtoPrefixStep (fun bs => mergeField m tag wt bs depth'))
    (subMergeField : S → BitVec 32 → Proto.WireType → Bytes → Nat →
      Except Proto.DecodeErr (S × Bytes))
    (encodeRaw : S → Bytes) (getOpt : M → Option S) (upd : M → Option S → M)
    (m : M) (opt : Option S) (tag : BitVec 32) (rest : Bytes) (depth' : Nat)
    (h1 : 1#32 ≤ tag) (h2 : tag ≤ 0x1fffffff#32)
    (hsub : ∀ sub, opt = some sub → (encodeRaw sub).length < 2 ^ 64)
    (hfield : ∀ bs, mergeField m tag .lengthDelimited bs (depth' + 1) =
      (do let (s', bs') ← Proto.mergeOptMessage subMergeField .lengthDelimited
            (getOpt m) bs (depth' + 1)
          .ok (upd m s', bs'))) :
    Proto.mergeFieldsLoop mergeField (Proto.encodeOptMessage encodeRaw tag opt ++ rest).length
      m (Proto.encodeOptMessage encodeRaw tag opt ++ rest) (depth' + 1) =
    match opt with
    | none => Proto.mergeFieldsLoop mergeField rest.length m rest (depth' + 1)
    | some sub =>
      (do let s' ← Proto.mergeFieldsLoop subMergeField (encodeRaw sub).length
            ((getOpt m).getD default) (encodeRaw sub) depth'
          Proto.mergeFieldsLoop mergeField rest.length (upd m (some s')) rest (depth' + 1)) := by
  cases opt with
  | none => simp [Proto.encodeOptMessage]
  | some sub =>
    unfold Proto.encodeOptMessage Proto.encodeMessage; simp only [List.append_assoc]
    rw [mergeFieldsLoop_encodeKey_step hmf m tag .lengthDelimited
          (Proto.encodeVarint (BitVec.ofNat 64 (encodeRaw sub).length) ++
            (encodeRaw sub ++ rest)) (depth' + 1) h1 h2,
      hfield, mergeOptMessage_encodeMessage_append subMergeField encodeRaw
        (getOpt m) sub rest depth' (hsub sub rfl)]
    rcases Proto.mergeFieldsLoop subMergeField (encodeRaw sub).length
      ((getOpt m).getD default) (encodeRaw sub) depth' <;> rfl

private theorem encodeBytesField_val_len_le (tag : BitVec 32) (v : Bytes) :
    v.length ≤ (Proto.encodeBytesField tag v).length := by
  unfold Proto.encodeBytesField Proto.encodeBytesUncond
  cases hv : v.isEmpty
  · simp [List.length_append]; omega
  · rw [List.isEmpty_iff.mp hv]; simp

private theorem encodeOptMessage_sub_len_le {S : Type} (encodeRaw : S → Bytes)
    (tag : BitVec 32) (opt : Option S) (sub : S) (h : opt = some sub) :
    (encodeRaw sub).length ≤ (Proto.encodeOptMessage encodeRaw tag opt).length := by
  subst h; unfold Proto.encodeOptMessage Proto.encodeMessage; simp [List.length_append]; omega

private theorem chainParamsPB_mergeFieldsLoop_encodeRaw (p : ChainParamsPB)
    (depth' : Nat) :
    Proto.mergeFieldsLoop ChainParamsPB.mergeField
      (ChainParamsPB.encodeRaw p).length default (ChainParamsPB.encodeRaw p)
      depth' = .ok p := by
  unfold ChainParamsPB.encodeRaw
  rw [← List.append_nil (Proto.encodeUint32Field 2#32 p.maxOooKeys),
    mergeFieldsLoop_encodeUint32Field protoPrefixStep_chainParamsPB_mergeField
      (fun m v => { m with maxJump := v }) default 1#32 p.maxJump _ depth'
      (by decide) (by decide) (fun _ => rfl) (fun _ => rfl),
    mergeFieldsLoop_encodeUint32Field protoPrefixStep_chainParamsPB_mergeField
      (fun m v => { m with maxOooKeys := v }) _ 2#32 p.maxOooKeys [] depth'
      (by decide) (by decide) (fun _ => rfl) (fun _ => rfl),
    mergeFieldsLoop_nil]

private theorem chainPB_step_tag3_list :
    ∀ (links : List ChainEpochPB) (m ch' : ChainPB) (rest : Bytes) (depth' : Nat),
      (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 links ++ rest).length <
        2 ^ 64 →
      1 ≤ depth' →
      Proto.mergeFieldsLoop ChainPB.mergeField
        (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 links ++ rest).length
        m (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 links ++ rest)
        depth' = .ok ch' →
      ∃ m' : ChainPB, m'.params = m.params ∧ m'.nextRoot = m.nextRoot ∧
        m'.sendEpoch = m.sendEpoch ∧
        Proto.mergeFieldsLoop ChainPB.mergeField rest.length m' rest depth' = .ok ch'
  | [], m, _, _, _, _, _, hloop => ⟨m, rfl, rfl, rfl, hloop⟩
  | ep :: eps, m, ch', rest, depth', hlen, hdepth, hloop => by
    obtain ⟨d, rfl⟩ : ∃ d, depth' = d + 1 := ⟨depth' - 1, by omega⟩
    have hcons : Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32
          (ep :: eps) ++ rest =
        Proto.encodeMessage ChainEpochPB.encodeRaw 3#32 ep ++
          (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 eps ++ rest) := by
      simp [Proto.encodeRepeatedMessage, List.append_assoc]
    rw [hcons] at hlen hloop
    have hraw_len : (ChainEpochPB.encodeRaw ep).length < 2 ^ 64 := by
      simp only [Proto.encodeMessage, List.length_append] at hlen; omega
    rw [mergeFieldsLoop_encodeMessage protoPrefixStep_chainPB_mergeField
          ChainEpochPB.mergeField ChainEpochPB.encodeRaw
          (fun m ep' => { m with links := m.links ++ [ep'] }) m default ep
          3#32 _ d (by decide) (by decide) hraw_len
          (fun bs => by
            simp only [ChainPB.mergeField, Proto.mergeRepeatedMessage]
            cases Proto.mergeMessage ChainEpochPB.mergeField .lengthDelimited
              default bs (d + 1) <;> rfl)] at hloop
    rcases hsub : Proto.mergeFieldsLoop ChainEpochPB.mergeField
        (ChainEpochPB.encodeRaw ep).length default (ChainEpochPB.encodeRaw ep) d with
      e | ep'
    · rw [hsub] at hloop; nomatch hloop
    · rw [hsub] at hloop; dsimp only [Bind.bind, Except.bind] at hloop
      have hlen' : (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 eps ++
          rest).length < 2 ^ 64 := by
        simp only [List.length_append] at hlen ⊢; omega
      exact chainPB_step_tag3_list eps { m with links := m.links ++ [ep'] } ch'
        rest (d + 1) hlen' hdepth hloop

private theorem chainPB_mergeFieldsLoop_encodeRaw_params
    {ch ch' : ChainPB} {depth' : Nat} (hlen : (ChainPB.encodeRaw ch).length < 2 ^ 64)
    (hdepth : 1 ≤ depth')
    (hloop : Proto.mergeFieldsLoop ChainPB.mergeField
      (ChainPB.encodeRaw ch).length default (ChainPB.encodeRaw ch) depth' = .ok ch') :
    ch'.params = ch.params := by
  obtain ⟨d, rfl⟩ : ∃ d, depth' = d + 1 := ⟨depth' - 1, by omega⟩
  unfold ChainPB.encodeRaw at hlen hloop
  simp only [List.append_assoc] at hlen hloop
  rw [mergeFieldsLoop_encodeInt32Field protoPrefixStep_chainPB_mergeField
        (fun m v => { m with direction := v }) default 1#32 ch.direction _ (d + 1)
        (by decide) (by decide) (fun _ => rfl) (fun _ => rfl),
      mergeFieldsLoop_encodeUint64Field protoPrefixStep_chainPB_mergeField
        (fun m v => { m with currentEpoch := v }) _ 2#32 ch.currentEpoch _ (d + 1)
        (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)] at hloop
  have hlen3 : (Proto.encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
      (Proto.encodeBytesField 4#32 ch.nextRoot ++
        (Proto.encodeUint64Field 5#32 ch.sendEpoch ++
          Proto.encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params))).length <
      2 ^ 64 := by simp only [List.length_append] at hlen ⊢; omega
  obtain ⟨m3, hm3p, hm3n, hm3s, hloop⟩ :=
    chainPB_step_tag3_list ch.links _ ch' _ (d + 1) hlen3 hdepth hloop
  have hnr_len : ch.nextRoot.length < 2 ^ 64 := by
    have := encodeBytesField_val_len_le 4#32 ch.nextRoot
    simp only [List.length_append] at hlen; omega
  rw [mergeFieldsLoop_encodeBytesField protoPrefixStep_chainPB_mergeField
        (fun m v => { m with nextRoot := v }) m3 4#32 ch.nextRoot _ (d + 1)
        (by decide) (by decide) hnr_len
        (fun _ => by cases m3; simp only at hm3n; subst hm3n; rfl) (fun _ => rfl),
      mergeFieldsLoop_encodeUint64Field protoPrefixStep_chainPB_mergeField
        (fun m v => { m with sendEpoch := v }) _ 5#32 ch.sendEpoch _ (d + 1)
        (by decide) (by decide)
        (fun _ => by cases m3; simp only at hm3s; subst hm3s; rfl) (fun _ => rfl),
      ← List.append_nil
        (Proto.encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params)] at hloop
  cases hp : ch.params with
  | none =>
    rw [hp] at hloop; simp only [Proto.encodeOptMessage, List.nil_append] at hloop
    rw [mergeFieldsLoop_nil] at hloop; cases hloop; exact hm3p
  | some p =>
    rw [hp] at hlen hloop
    have hsub6 : ∀ sub, (some p : Option ChainParamsPB) = some sub →
        (ChainParamsPB.encodeRaw sub).length < 2 ^ 64 := fun sub hs => by
      have := encodeOptMessage_sub_len_le ChainParamsPB.encodeRaw 6#32 (some p) sub hs
      simp only [List.length_append] at hlen; omega
    rw [mergeFieldsLoop_encodeOptMessage protoPrefixStep_chainPB_mergeField
          ChainParamsPB.mergeField ChainParamsPB.encodeRaw ChainPB.params
          (fun m p => { m with params := p }) _ (some p) 6#32 [] d
          (by decide) (by decide) hsub6 (fun _ => rfl)] at hloop
    dsimp only at hloop
    have hm3p' : m3.params = none := hm3p
    rw [hm3p'] at hloop
    dsimp only [Option.getD] at hloop
    rw [chainParamsPB_mergeFieldsLoop_encodeRaw p d] at hloop
    dsimp only [Bind.bind, Except.bind] at hloop
    rw [mergeFieldsLoop_nil] at hloop; cases hloop; rfl

/-- `Proto.mergeFieldsLoop` on `VersionNegotiationPB.encodeRaw vn` (with byte length `< 2^64` and
`1 ≤ depth'`) from `default` returns `.ok vn`. -/
theorem versionNegotiationPB_mergeFieldsLoop_encodeRaw (vn : VersionNegotiationPB) {depth' : Nat}
    (hlen : (VersionNegotiationPB.encodeRaw vn).length < 2 ^ 64) (hdepth : 1 ≤ depth') :
    Proto.mergeFieldsLoop VersionNegotiationPB.mergeField
      (VersionNegotiationPB.encodeRaw vn).length default
      (VersionNegotiationPB.encodeRaw vn) depth' = .ok vn := by
  obtain ⟨d, rfl⟩ : ∃ d, depth' = d + 1 := ⟨depth' - 1, by omega⟩
  have hauth_len : vn.authKey.length < 2 ^ 64 := by
    have := encodeBytesField_val_len_le 1#32 vn.authKey
    unfold VersionNegotiationPB.encodeRaw at hlen; simp only [List.length_append] at hlen; omega
  have hcp_len : ∀ sub, vn.chainParams = some sub → (ChainParamsPB.encodeRaw sub).length < 2 ^ 64 := by
    intro sub hsub
    have := encodeOptMessage_sub_len_le ChainParamsPB.encodeRaw 4#32 vn.chainParams sub hsub
    unfold VersionNegotiationPB.encodeRaw at hlen; simp only [List.length_append] at hlen; omega
  unfold VersionNegotiationPB.encodeRaw
  rw [← List.append_nil (Proto.encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams)]
  simp only [List.append_assoc]
  rw [mergeFieldsLoop_encodeBytesField protoPrefixStep_versionNegotiationPB_mergeField
        (fun m v => { m with authKey := v }) default 1#32 vn.authKey _ (d + 1)
        (by decide) (by decide) hauth_len (fun _ => rfl) (fun _ => rfl),
      mergeFieldsLoop_encodeInt32Field protoPrefixStep_versionNegotiationPB_mergeField
        (fun m v => { m with direction := v }) _ 2#32 vn.direction _ (d + 1)
        (by decide) (by decide) (fun _ => rfl) (fun _ => rfl),
      mergeFieldsLoop_encodeInt32Field protoPrefixStep_versionNegotiationPB_mergeField
        (fun m v => { m with minVersion := v }) _ 3#32 vn.minVersion _ (d + 1)
        (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)]
  cases hcp : vn.chainParams with
  | none =>
    simp only [Proto.encodeOptMessage, List.nil_append]
    rw [mergeFieldsLoop_nil]; cases vn; simp at hcp; subst hcp; rfl
  | some sub =>
    rw [mergeFieldsLoop_encodeOptMessage protoPrefixStep_versionNegotiationPB_mergeField
          ChainParamsPB.mergeField ChainParamsPB.encodeRaw VersionNegotiationPB.chainParams
          (fun m v => { m with chainParams := v }) _ (some sub) 4#32 [] d
          (by decide) (by decide) (fun _ hs => by cases hs; exact hcp_len sub hcp) (fun _ => rfl)]
    dsimp only
    change (do
      let s' ← Proto.mergeFieldsLoop ChainParamsPB.mergeField
        (ChainParamsPB.encodeRaw sub).length default (ChainParamsPB.encodeRaw sub) d
      Proto.mergeFieldsLoop VersionNegotiationPB.mergeField 0
        { authKey := vn.authKey, direction := vn.direction, minVersion := vn.minVersion,
          chainParams := some s' } [] (d + 1)) = .ok vn
    rw [chainParamsPB_mergeFieldsLoop_encodeRaw sub d]
    dsimp only [Bind.bind, Except.bind]
    rw [mergeFieldsLoop_nil]; cases vn; simp at hcp; subst hcp; rfl

theorem pqRatchetState_step_tag1 (m0 : PqRatchetState) (opt : Option VersionNegotiationPB)
    (rest : Bytes) (d : Nat) (hm0 : m0.versionNegotiation = none)
    (hlen : (Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 opt ++ rest).length < 2 ^ 64)
    (hd : 1 ≤ d) :
    Proto.mergeFieldsLoop PqRatchetState.mergeField
      (Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 opt ++ rest).length
      m0 (Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 opt ++ rest) (d + 1) =
    Proto.mergeFieldsLoop PqRatchetState.mergeField
      rest.length { m0 with versionNegotiation := opt } rest (d + 1) := by
  have hsub : ∀ vn, opt = some vn → (VersionNegotiationPB.encodeRaw vn).length < 2 ^ 64 := by
    intro vn hvn
    have := encodeOptMessage_sub_len_le VersionNegotiationPB.encodeRaw 1#32 opt vn hvn
    simp only [List.length_append] at hlen; omega
  rw [mergeFieldsLoop_encodeOptMessage protoPrefixStep_pqRatchetState_mergeField
        VersionNegotiationPB.mergeField VersionNegotiationPB.encodeRaw
        PqRatchetState.versionNegotiation (fun m v => { m with versionNegotiation := v })
        m0 opt 1#32 rest d (by decide) (by decide) hsub (fun _ => rfl)]
  cases opt with
  | none => cases m0; simp at hm0; subst hm0; rfl
  | some vn =>
    rw [hm0]; dsimp only [Option.getD]
    rw [versionNegotiationPB_mergeFieldsLoop_encodeRaw vn (hsub vn rfl) hd]; rfl

theorem pqRatchetState_step_tag2 (m0 st : PqRatchetState) (opt : Option ChainPB)
    (rest : Bytes) (d : Nat) (hm0 : m0.chain = none)
    (hlen : (Proto.encodeOptMessage ChainPB.encodeRaw 2#32 opt ++ rest).length < 2 ^ 64)
    (hd : 1 ≤ d)
    (hloop : Proto.mergeFieldsLoop PqRatchetState.mergeField
      (Proto.encodeOptMessage ChainPB.encodeRaw 2#32 opt ++ rest).length
      m0 (Proto.encodeOptMessage ChainPB.encodeRaw 2#32 opt ++ rest) (d + 1) = .ok st) :
    ∃ m1 : PqRatchetState, m1.versionNegotiation = m0.versionNegotiation ∧
      (∀ c ∈ m1.chain, ∃ c₀ ∈ opt, c.params = c₀.params) ∧
      Proto.mergeFieldsLoop PqRatchetState.mergeField rest.length m1 rest (d + 1) = .ok st := by
  have hsub : ∀ ch, opt = some ch → (ChainPB.encodeRaw ch).length < 2 ^ 64 := by
    intro ch hch
    have := encodeOptMessage_sub_len_le ChainPB.encodeRaw 2#32 opt ch hch
    simp only [List.length_append] at hlen; omega
  rw [mergeFieldsLoop_encodeOptMessage protoPrefixStep_pqRatchetState_mergeField
        ChainPB.mergeField ChainPB.encodeRaw PqRatchetState.chain
        (fun m v => { m with chain := v }) m0 opt 2#32 rest d
        (by decide) (by decide) hsub (fun _ => rfl)] at hloop
  cases opt with
  | none => exact ⟨m0, rfl, (fun c hc => by rw [hm0] at hc; cases hc), hloop⟩
  | some ch =>
    rw [hm0] at hloop; dsimp only [Option.getD] at hloop
    rcases hch : Proto.mergeFieldsLoop ChainPB.mergeField
        (ChainPB.encodeRaw ch).length default (ChainPB.encodeRaw ch) d with e | ch'
    · rw [hch] at hloop; nomatch hloop
    · rw [hch] at hloop; dsimp only [Bind.bind, Except.bind] at hloop
      have hp := chainPB_mergeFieldsLoop_encodeRaw_params (hsub ch rfl) hd hch
      exact ⟨{ m0 with chain := some ch' }, rfl, fun c hc => by cases hc; exact ⟨ch, rfl, hp⟩, hloop⟩

def encodeOptInner : Option PqRatchetState.Inner → Bytes
  | none => []
  | some i => PqRatchetState.Inner.encode i

theorem pqRatchetState_step_tag3 (m1 st : PqRatchetState) (optInner : Option PqRatchetState.Inner)
    (d : Nat) (hlen : (encodeOptInner optInner).length < 2 ^ 64)
    (hloop : Proto.mergeFieldsLoop PqRatchetState.mergeField
      (encodeOptInner optInner).length m1 (encodeOptInner optInner) (d + 1) = .ok st) :
    st.versionNegotiation = m1.versionNegotiation ∧ st.chain = m1.chain := by
  cases optInner with
  | none =>
    dsimp only [encodeOptInner] at hloop; rw [mergeFieldsLoop_nil] at hloop
    cases hloop; exact ⟨rfl, rfl⟩
  | some inner =>
    cases inner with
    | v1 v =>
      dsimp only [encodeOptInner, PqRatchetState.Inner.encode] at hlen hloop
      have hv_len : (V1State.encodeRaw v).length < 2 ^ 64 := by
        unfold Proto.encodeMessage at hlen; simp only [List.length_append] at hlen; omega
      rw [← List.append_nil (Proto.encodeMessage V1State.encodeRaw 3#32 v)] at hloop
      rw [mergeFieldsLoop_encodeMessage protoPrefixStep_pqRatchetState_mergeField
            V1State.mergeField V1State.encodeRaw (fun m v' => { m with inner := some (.v1 v') })
            m1 (match m1.inner with | some (.v1 v0) => v0 | none => default) v 3#32 [] d
            (by decide) (by decide) hv_len
            (fun bs => by
              simp only [PqRatchetState.mergeField, PqRatchetState.Inner.merge]
              rcases m1.inner with _ | ⟨v0⟩ <;>
                cases Proto.mergeMessage V1State.mergeField .lengthDelimited _ bs (d + 1) <;>
                  rfl)] at hloop
      rcases hv : Proto.mergeFieldsLoop V1State.mergeField (V1State.encodeRaw v).length _
          (V1State.encodeRaw v) d with e | v'
      · rw [hv] at hloop; nomatch hloop
      · rw [hv] at hloop; dsimp only [Bind.bind, Except.bind] at hloop
        rw [mergeFieldsLoop_nil] at hloop; cases hloop; exact ⟨rfl, rfl⟩

/-- Decoding `PqRatchetState.encodeRaw m` (when `< 2^64` bytes) preserves `versionNegotiation` and
all `chain` parameters. -/
theorem pqRatchetState_decode_encodeRaw_params
    {m st : PqRatchetState} (hlen : (PqRatchetState.encodeRaw m).length < 2 ^ 64)
    (hdec : PqRatchetState.decode (PqRatchetState.encodeRaw m) = .ok st) :
    (∀ c ∈ st.chain, ∃ c₀ ∈ m.chain, c.params = c₀.params) ∧
    st.versionNegotiation = m.versionNegotiation := by
  have henc : PqRatchetState.encodeRaw m =
      Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 m.versionNegotiation ++
      (Proto.encodeOptMessage ChainPB.encodeRaw 2#32 m.chain ++ encodeOptInner m.inner) := by
    unfold PqRatchetState.encodeRaw encodeOptInner; cases m.inner <;> simp [List.append_assoc]
  change Proto.mergeFieldsLoop PqRatchetState.mergeField
    (PqRatchetState.encodeRaw m).length default (PqRatchetState.encodeRaw m) (99 + 1) = .ok st
    at hdec
  rw [henc] at hlen hdec
  rw [pqRatchetState_step_tag1 default m.versionNegotiation _ 99 rfl hlen (by decide)] at hdec
  have hlen2 : (Proto.encodeOptMessage ChainPB.encodeRaw 2#32 m.chain ++
      encodeOptInner m.inner).length < 2 ^ 64 := by simp only [List.length_append] at hlen ⊢; omega
  obtain ⟨m1, hvn1, hch1, hdec2⟩ := pqRatchetState_step_tag2
    { (default : PqRatchetState) with versionNegotiation := m.versionNegotiation }
    st m.chain _ 99 rfl hlen2 (by decide) hdec
  have hlen3 : (encodeOptInner m.inner).length < 2 ^ 64 := by
    simp only [List.length_append] at hlen2; omega
  obtain ⟨hvn2, hch2⟩ := pqRatchetState_step_tag3 m1 st m.inner 99 hlen3 hdec2
  exact ⟨fun c hc => hch1 c (hch2 ▸ hc), hvn2.trans hvn1⟩

/-- Unfolded `SpqrOooBounded` consequence for `PqRatchetState.encodeRaw m`. -/
theorem ooo_of_decodeState
    {m : PqRatchetState} (hlen : (PqRatchetState.encodeRaw m).length < 2 ^ 64)
    (hch : ∀ c ∈ m.chain, ∀ p ∈ c.params, p.maxOooKeysOrDefault.toNat ≤ 2000)
    (hvn : ∀ v ∈ m.versionNegotiation, ∀ p ∈ v.chainParams, p.maxOooKeysOrDefault.toNat ≤ 2000) :
    ∀ st, PqRatchetState.decode (PqRatchetState.encodeRaw m) = .ok st →
      (∀ c ∈ st.chain, ∀ p ∈ c.params, p.maxOooKeysOrDefault.toNat ≤ 2000) ∧
      (∀ v ∈ st.versionNegotiation, ∀ p ∈ v.chainParams, p.maxOooKeysOrDefault.toNat ≤ 2000) := by
  intro st hdec
  obtain ⟨hc_eq, hvn_eq⟩ := pqRatchetState_decode_encodeRaw_params hlen hdec
  refine ⟨fun c hc p hp => ?_, fun v hv p hp => hvn v (hvn_eq ▸ hv) p hp⟩
  obtain ⟨c₀, hc₀, hparams⟩ := hc_eq c hc
  exact hch c₀ hc₀ p (hparams ▸ hp)

end Symbolic.Swarm.TRREF.GrowthOoo

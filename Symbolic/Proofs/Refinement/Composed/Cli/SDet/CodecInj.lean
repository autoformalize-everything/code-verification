/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.SDet.Defs
import LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec
import LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs
public import LibsignalBinary.UntrustedSpecs.E2E.PqxdhDefs

/-!
# Store and Session Record Codec Injectivity

Proves injectivity of fixed-width key encodings, pre-key wire messages, and protobuf store
records, and establishes `encodeRecordUnderExtras` round-trip decoding up to `PqSessionEquiv`.
-/

public section

set_option autoImplicit false

namespace CodecInjAux

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli.SDet (PqSessionEquiv)
open LibsignalBinary.UntrustedSpecs.Wire.ProtoCodec
  (decodeKey_encodeKey decodeVarint_encodeVarint encodeVarint_ne_nil)
open LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs (decodeIdentityKey_serialize)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.RecordCodecs
open CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E
open CryptoVerification.SignalSession (le32 PqSignedKey PqKyberKey signedRecordBytes
  kyberRecordBytes oneTimeRecordBytes baseKeysBytes)

/-! ## Fixed-width byte encodings -/

theorem le32_length (v : BitVec 32) : (le32 v).length = 4 := rfl

theorem le32_inj {a b : BitVec 32} (h : le32 a = le32 b) : a = b := by
  unfold le32 at h
  injection h with h0 h; injection h with h1 h; injection h with h2 h; injection h with h3 _
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hbyte : ∀ s, a.extractLsb' s 8 = b.extractLsb' s 8 →
      ∀ k < 8, a.getLsbD (s + k) = b.getLsbD (s + k) := fun s hs k hk => by
    simpa [BitVec.getLsbD_extractLsb', hk] using congrArg (fun x : BitVec 8 => x.getLsbD k) hs
  rcases (by omega : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3) with hd | hd | hd | hd <;>
    simpa [Nat.div_add_mod] using hbyte (8 * (i / 8)) (by simp [hd, h0, h1, h2, h3]) (i % 8) (by omega)

theorem djbKey_length (k : List.Vector (BitVec 8) 32) : (djbKey k).length = 33 := by simp [djbKey]

theorem djbKey_inj {a b : List.Vector (BitVec 8) 32} (h : djbKey a = djbKey b) : a = b := by
  unfold djbKey at h; injection h with _ ht; exact Subtype.ext ht

theorem kyberKey_length (k : List.Vector (BitVec 8) 1568) : (kyberKey k).length = 1569 := by
  simp [kyberKey]

theorem kyberKey_inj {a b : List.Vector (BitVec 8) 1568} (h : kyberKey a = kyberKey b) : a = b := by
  unfold kyberKey at h; injection h with _ ht; exact Subtype.ext ht

private theorem extractLsb'_bytesToKey32 :
    ∀ (bs : List (BitVec 8)) (j : Nat) (hj : j < bs.length), j < 32 →
      (HKDF.bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j]
  | [], _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | b :: rest, 0, _, _ => by
    change ((HKDF.bytesToKey32 rest <<< 8) ||| b.zeroExtend 256).extractLsb' 0 8 = b
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 256 by omega]
  | b :: rest, j + 1, hj, h32 => by
    change ((HKDF.bytesToKey32 rest <<< 8) ||| b.zeroExtend 256).extractLsb' (8 * (j + 1)) 8 = _
    rw [List.getElem_cons_succ, ← extractLsb'_bytesToKey32 rest j (by simpa using hj) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb : b.getLsbD (8 * (j + 1) + i) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hi, hb, show ¬ (8 * (j + 1) + i < 8) by omega, show 8 * (j + 1) + i < 256 by omega,
      show 8 * j + i < 256 by omega, show 8 * (j + 1) + i - 8 = 8 * j + i by omega]

theorem bytesToKey32_keyToBytes32 (k : BitVec 256) :
    HKDF.bytesToKey32 (HMAC.keyToBytes32 k) = k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hj : i / 8 < 32 := by omega
  have hr : i % 8 < 8 := by omega
  have hbyte := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8))
    (extractLsb'_bytesToKey32 (HMAC.keyToBytes32 k) (i / 8) (by simp [HMAC.keyToBytes32, hj]) hj)
  simp only [HMAC.keyToBytes32, List.getElem_ofFn, BitVec.getLsbD_extractLsb', hr, decide_true,
    Bool.true_and, Nat.div_add_mod] at hbyte
  exact hbyte

theorem keyToBytes32_inj {a b : BitVec 256} (h : HMAC.keyToBytes32 a = HMAC.keyToBytes32 b) :
    a = b := by simpa [bytesToKey32_keyToBytes32] using congrArg HKDF.bytesToKey32 h

theorem baseKeysBytes_inj {s₀ s₁ : List (BitVec 32 × List.Vector (BitVec 8) 32)}
    (h : baseKeysBytes s₀ = baseKeysBytes s₁) : s₀ = s₁ := by
  unfold baseKeysBytes at h
  induction s₀ generalizing s₁ with
  | nil =>
    rcases s₁ with _ | ⟨⟨id, bk⟩, ys⟩
    · rfl
    · have hl := congrArg List.length h; simp [le32_length, djbKey_length] at hl; omega
  | cons x xs ih =>
    rcases x with ⟨id₀, bk₀⟩
    rcases s₁ with _ | ⟨⟨id₁, bk₁⟩, ys⟩
    · have hl := congrArg List.length h; simp [le32_length, djbKey_length] at hl
    · simp only [List.map_cons, List.flatten_cons] at h
      obtain ⟨hhead, htail⟩ := List.append_inj h (by simp [le32_length, djbKey_length])
      obtain ⟨hid, hbk⟩ := List.append_inj hhead (by simp [le32_length])
      rw [le32_inj hid, djbKey_inj hbk, ih htail]

/-! ## `PreKeyMessageFields.bytes` injectivity -/

private def decProstVarint : List (BitVec 8) → Option (Nat × List (BitVec 8))
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else (decProstVarint rest).map fun (hi, r) => (b.toNat % 128 + 128 * hi, r)

private theorem decProstVarint_varint (n : Nat) (rest : List (BitVec 8)) :
    decProstVarint (Prost.varint n ++ rest) = some (n, rest) := by
  induction n using Nat.strongRecOn generalizing rest with
  | ind n ih =>
    rw [Prost.varint]; split_ifs with h
    · simp [decProstVarint, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 256), h]
    · rw [List.cons_append, decProstVarint]; split_ifs with hlt
      · rw [BitVec.toNat_ofNat] at hlt; omega
      · rw [ih (n / 128) (by omega) rest, Option.map_some, Option.some.injEq, Prod.mk.injEq]
        exact ⟨by rw [BitVec.toNat_ofNat]; omega, rfl⟩

private def decOptTag1 (bs : List (BitVec 8)) : Option (Option (BitVec 32) × List (BitVec 8)) :=
  (decProstVarint bs).bind fun (k, r1) =>
    if k = 8 then (decProstVarint r1).map fun (val, r2) => (some (BitVec.ofNat 32 val), r2)
    else some (none, bs)

private def decProstBytes (bs : List (BitVec 8)) : Option (List (BitVec 8) × List (BitVec 8)) :=
  (decProstVarint bs).bind fun (_, r1) =>
    (decProstVarint r1).map fun (len, r2) => (r2.take len, r2.drop len)

private def decProstUint32 (bs : List (BitVec 8)) : Option (BitVec 32 × List (BitVec 8)) :=
  (decProstVarint bs).bind fun (_, r1) =>
    (decProstVarint r1).map fun (val, r2) => (BitVec.ofNat 32 val, r2)

private theorem decProstBytes_some (tag : Nat) (v rest : List (BitVec 8)) :
    decProstBytes (Prost.bytesField tag (some v) ++ rest) = some (v, rest) := by
  simp only [Prost.bytesField, Prost.key, List.append_assoc, decProstBytes,
    decProstVarint_varint, Option.bind_some, Option.map_some, List.take_left, List.drop_left]

private theorem decProstUint32_some (tag : Nat) (v : BitVec 32) (rest : List (BitVec 8)) :
    decProstUint32 (Prost.uint32Field tag (some v) ++ rest) = some (v, rest) := by
  simp only [Prost.uint32Field, Prost.key, List.append_assoc, decProstUint32,
    decProstVarint_varint, Option.bind_some, Option.map_some, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem decOptTag1_encode (opk : Option (BitVec 32)) (b rest : List (BitVec 8)) :
    decOptTag1 (Prost.uint32Field 1 opk ++ (Prost.bytesField 2 (some b) ++ rest)) =
      some (opk, Prost.bytesField 2 (some b) ++ rest) := by
  cases opk with
  | none =>
    simp only [Prost.uint32Field, List.nil_append, Prost.bytesField, Prost.key, List.append_assoc,
      decOptTag1, decProstVarint_varint, Option.bind_some]; rfl
  | some _ =>
    simp only [Prost.uint32Field, Prost.key, List.append_assoc, decOptTag1, decProstVarint_varint,
      Option.bind_some, Option.map_some, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private def decProtoPreKey (bs : List (BitVec 8)) :
    Option (Option (BitVec 32) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      BitVec 32 × BitVec 32 × BitVec 32 × List (BitVec 8)) := do
  let (opk, r1) ← decOptTag1 bs
  let (bk, r2) ← decProstBytes r1
  let (ik, r3) ← decProstBytes r2
  let (msg, r4) ← decProstBytes r3
  let (reg, r5) ← decProstUint32 r4
  let (spk, r6) ← decProstUint32 r5
  let (kpk, r7) ← decProstUint32 r6
  let (kct, _) ← decProstBytes r7
  pure (opk, bk, ik, msg, reg, spk, kpk, kct)

private theorem decProtoPreKey_bytes_tail (m : PreKeyMessageFields) :
    decProtoPreKey (ProtoPreKeySignalMessage.encode
      { registrationId := some m.regId, preKeyId := m.opkId, signedPreKeyId := some m.spkId,
        kyberPreKeyId := some m.kpkId, kyberCiphertext := some (kyberKey m.kyberCt),
        baseKey := some (djbKey m.baseKey), identityKey := some (djbKey m.idPub),
        message := some m.inner }) =
      some (m.opkId, djbKey m.baseKey, djbKey m.idPub, m.inner,
        m.regId, m.spkId, m.kpkId, kyberKey m.kyberCt) := by
  unfold ProtoPreKeySignalMessage.encode
  rw [show Prost.bytesField 8 (some (kyberKey m.kyberCt)) =
    Prost.bytesField 8 (some (kyberKey m.kyberCt)) ++ [] by simp]
  simp only [List.append_assoc, decProtoPreKey, bind, Option.bind,
    decOptTag1_encode, decProstBytes_some, decProstUint32_some, pure]

theorem preKeyMsgE_bytes_inj {m₀ m₁ : PreKeyMessageFields} (h : m₀.bytes = m₁.bytes) : m₀ = m₁ := by
  unfold PreKeyMessageFields.bytes at h; injection h with _ hpb
  have hdec := (decProtoPreKey_bytes_tail m₀).symm.trans (hpb ▸ decProtoPreKey_bytes_tail m₁)
  simp only [Option.some.injEq, Prod.mk.injEq] at hdec
  rcases hdec with ⟨hopk, hbk, hik, hmsg, hreg, hspk, hkpk, hkct⟩
  cases m₀; cases m₁; dsimp only at hopk hbk hik hmsg hreg hspk hkpk hkct
  rw [hopk, djbKey_inj hbk, djbKey_inj hik, hmsg, hreg, hspk, hkpk, kyberKey_inj hkct]

/-! ## Store record codecs -/

private theorem proto3BytesField_len_pos {t : Nat} {v : HwBytes} (hv : v ≠ []) :
    (encodeProto3BytesField t v).length > 0 := by
  simp [encodeProto3BytesField, hv, encodeBytesField,
    List.length_pos_iff.mpr (encodeVarint_ne_nil _)]

private theorem inj_of_leftInv {α β : Type} {enc : α → β} {dec : β → Option α} {a b : α}
    (h : enc a = enc b) (ha : dec (enc a) = some a) (hb : dec (enc b) = some b) : a = b :=
  Option.some.inj ((h ▸ ha).symm.trans hb)

theorem identityKeyPair_encode_inj (C : Crypto) {a b : List.Vector (BitVec 8) 32}
    (h : IdentityKeyPairStructure.encode ⟨djbKey (keyPairOf C a).publicKey.bytes, a.toList⟩ =
         IdentityKeyPairStructure.encode ⟨djbKey (keyPairOf C b).publicKey.bytes, b.toList⟩) :
    a = b := by
  have heq := inj_of_leftInv h
    (LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs.IdentityKeyPairStructure.decode_encode
      ⟨djbKey (keyPairOf C a).publicKey.bytes, a.toList⟩ (by simp [djbKey]) (by simp))
    (LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs.IdentityKeyPairStructure.decode_encode
      ⟨djbKey (keyPairOf C b).publicKey.bytes, b.toList⟩ (by simp [djbKey]) (by simp))
  injection heq with _ hpriv; exact Subtype.ext hpriv

theorem identityKey_serialize_inj {a b : IdentityKey} (h : a.serialize = b.serialize) : a = b :=
  Except.ok.inj ((h ▸ decodeIdentityKey_serialize a).symm.trans (decodeIdentityKey_serialize b))

theorem signedRecordBytes_inj (C : Crypto) (id : BitVec 32) {k₀ k₁ : PqSignedKey}
    (h : signedRecordBytes C id k₀ = signedRecordBytes C id k₁) : k₀ = k₁ := by
  unfold signedRecordBytes at h
  have heq := inj_of_leftInv h
    (LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs.SignedPreKeyRecordStructure.decode_encode
      ⟨id, djbKey (keyPairOf C k₀.priv).publicKey.bytes, k₀.priv.toList, k₀.sig.toList, k₀.timestamp⟩
      (by simp [djbKey]) (by simp) (by simp))
    (LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs.SignedPreKeyRecordStructure.decode_encode
      ⟨id, djbKey (keyPairOf C k₁.priv).publicKey.bytes, k₁.priv.toList, k₁.sig.toList, k₁.timestamp⟩
      (by simp [djbKey]) (by simp) (by simp))
  injection heq with _ _ hpriv hsig hts
  cases k₀; cases k₁; dsimp only at hpriv hsig hts
  rw [Subtype.ext hpriv, Subtype.ext hsig, hts]

theorem kyberRecordBytes_inj (id : BitVec 32) {k₀ k₁ : PqKyberKey}
    (h : kyberRecordBytes id k₀ = kyberRecordBytes id k₁) : k₀ = k₁ := by
  unfold kyberRecordBytes at h
  have heq := inj_of_leftInv h
    (LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs.SignedPreKeyRecordStructure.decode_encode
      ⟨id, kyberKey k₀.pub, 0x08#8 :: k₀.sec.toList, k₀.sig.toList, k₀.timestamp⟩
      (by simp [kyberKey]) (by simp) (by simp))
    (LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs.SignedPreKeyRecordStructure.decode_encode
      ⟨id, kyberKey k₁.pub, 0x08#8 :: k₁.sec.toList, k₁.sig.toList, k₁.timestamp⟩
      (by simp [kyberKey]) (by simp) (by simp))
  injection heq with _ hpub hsec hsig hts; injection hsec with _ hsec'
  cases k₀; cases k₁; dsimp only at hpub hsec' hsig hts
  rw [kyberKey_inj hpub, Subtype.ext hsec', Subtype.ext hsig, hts]

theorem kyberRecordBytes_ne_nil (id : BitVec 32) (k : PqKyberKey) :
    kyberRecordBytes id k ≠ [] := fun h => by
  have hlen := congrArg List.length h
  have := proto3BytesField_len_pos (t := 2) (by simp [kyberKey] : kyberKey k.pub ≠ [])
  simp only [kyberRecordBytes, SignedPreKeyRecordStructure.encode, List.length_append, List.length_nil] at hlen; omega

theorem oneTimeRecordBytes_inj (C : Crypto) (id : BitVec 32)
    {sk₀ sk₁ : List.Vector (BitVec 8) 32}
    (h : oneTimeRecordBytes C id sk₀ = oneTimeRecordBytes C id sk₁) : sk₀ = sk₁ := by
  unfold oneTimeRecordBytes at h
  have heq := inj_of_leftInv h
    (LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs.PreKeyRecordStructure.decode_encode
      ⟨id, djbKey (keyPairOf C sk₀).publicKey.bytes, sk₀.toList⟩ (by simp [djbKey]) (by simp))
    (LibsignalBinary.UntrustedSpecs.Wire.RecordCodecs.PreKeyRecordStructure.decode_encode
      ⟨id, djbKey (keyPairOf C sk₁).publicKey.bytes, sk₁.toList⟩ (by simp [djbKey]) (by simp))
  injection heq with _ _ hpriv; exact Subtype.ext hpriv

theorem oneTimeRecordBytes_ne_nil (C : Crypto) (id : BitVec 32)
    (sk : List.Vector (BitVec 8) 32) : oneTimeRecordBytes C id sk ≠ [] := fun h => by
  have hlen := congrArg List.length h
  have := proto3BytesField_len_pos (t := 2) (by simp [djbKey] : djbKey (keyPairOf C sk).publicKey.bytes ≠ [])
  simp only [oneTimeRecordBytes, PreKeyRecordStructure.encode, List.length_append, List.length_nil] at hlen; omega

/-! ## Tag-ordered field peeling and `encodeRecordUnderExtras` injectivity -/

private def TaggedFrom (t : Nat) (bs : HwBytes) : Prop :=
  bs = [] ∨ ∃ t' wt rest, t ≤ t' ∧ 1 ≤ t' ∧ t' < 2 ^ 28 ∧ bs = encodeKey t' wt ++ rest

private theorem taggedFrom_append {t : Nat} {a b : HwBytes}
    (ha : TaggedFrom t a) (hb : TaggedFrom t b) : TaggedFrom t (a ++ b) :=
  ha.elim (fun h => h ▸ by simpa using hb) fun ⟨t', wt, rest, h1, h2, h3, he⟩ =>
    Or.inr ⟨t', wt, rest ++ b, h1, h2, h3, by rw [he, List.append_assoc]⟩

private theorem taggedFrom_lenField {t t' : Nat} (v : HwBytes)
    (ht : t ≤ t' := by decide) (h1 : 1 ≤ t' := by decide) (h2 : t' < 2 ^ 28 := by decide) :
    TaggedFrom t (lenField t' v) :=
  Or.inr ⟨t', .lengthDelimited, encodeVarint (BitVec.ofNat 64 v.length) ++ v, ht, h1, h2, by
    simp [lenField, List.append_assoc]⟩

private theorem taggedFrom_bytesField {t t' : Nat} (v : HwBytes)
    (ht : t ≤ t' := by decide) (h1 : 1 ≤ t' := by decide) (h2 : t' < 2 ^ 28 := by decide) :
    TaggedFrom t (bytesField t' v) := by
  unfold bytesField; split_ifs; exact Or.inl rfl; exact taggedFrom_lenField v ht h1 h2

private theorem taggedFrom_msgField {t t' : Nat} (ov : Option HwBytes)
    (ht : t ≤ t' := by decide) (h1 : 1 ≤ t' := by decide) (h2 : t' < 2 ^ 28 := by decide) :
    TaggedFrom t (msgField t' ov) := by
  rcases ov with _ | v; exact Or.inl rfl; exact taggedFrom_lenField v ht h1 h2

private theorem taggedFrom_uint32Field {t t' : Nat} (x : BitVec 32)
    (ht : t ≤ t' := by decide) (h1 : 1 ≤ t' := by decide) (h2 : t' < 2 ^ 28 := by decide) :
    TaggedFrom t (uint32Field t' x) := by
  unfold uint32Field; split_ifs; exact Or.inl rfl; exact Or.inr ⟨t', .varint, _, ht, h1, h2, rfl⟩

private theorem taggedFrom_int32FieldX {t t' : Nat} (x : BitVec 32)
    (ht : t ≤ t' := by decide) (h1 : 1 ≤ t' := by decide) (h2 : t' < 2 ^ 28 := by decide) :
    TaggedFrom t (int32FieldX t' x) := by
  unfold int32FieldX; split_ifs; exact Or.inl rfl; exact Or.inr ⟨t', .varint, _, ht, h1, h2, rfl⟩

private theorem taggedFrom_uint64FieldX {t t' : Nat} (x : BitVec 64)
    (ht : t ≤ t' := by decide) (h1 : 1 ≤ t' := by decide) (h2 : t' < 2 ^ 28 := by decide) :
    TaggedFrom t (uint64FieldX t' x) := by
  unfold uint64FieldX; split_ifs; exact Or.inl rfl; exact Or.inr ⟨t', .varint, _, ht, h1, h2, rfl⟩

private theorem taggedFrom_list_lenField {α : Type} {t t' : Nat} (f : α → HwBytes) (xs : List α)
    (ht : t ≤ t' := by decide) (h1 : 1 ≤ t' := by decide) (h2 : t' < 2 ^ 28 := by decide) :
    TaggedFrom t ((xs.map fun a => lenField t' (f a)).flatten) := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons x xs =>
    simp only [List.map_cons, List.flatten_cons]
    exact taggedFrom_append (taggedFrom_lenField _ ht h1 h2) (taggedFrom_list_lenField f xs ht h1 h2)

local macro "tagged_from" : tactic =>
  `(tactic| repeat (first
    | exact Or.inl rfl
    | exact taggedFrom_bytesField _
    | exact taggedFrom_msgField _
    | exact taggedFrom_uint32Field _
    | exact taggedFrom_int32FieldX _
    | exact taggedFrom_uint64FieldX _
    | exact taggedFrom_list_lenField _ _
    | exact taggedFrom_lenField _
    | apply taggedFrom_append))

private theorem taggedFrom_ne_key {t : Nat} {wt : WireType} (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    {body r : HwBytes} (hr : TaggedFrom (t + 1) r) (heq : r = encodeKey t wt ++ body) : False := by
  rcases hr with rfl | ⟨t', wt', rest', hge, h1', h2', hr'⟩
  · exact encodeVarint_ne_nil _ (List.append_eq_nil_iff.mp heq.symm).1
  · have hd := congrArg decodeKey (hr'.symm.trans heq)
    rw [decodeKey_encodeKey t' wt' rest' h1' h2', decodeKey_encodeKey t wt body h1 h2] at hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hd; omega

private theorem peel_varint {t : Nat} {v₁ v₂ : BitVec 64} {r₁ r₂ : HwBytes}
    (h : encodeKey t .varint ++ encodeVarint v₁ ++ r₁ =
      encodeKey t .varint ++ encodeVarint v₂ ++ r₂) : v₁ = v₂ ∧ r₁ = r₂ := by
  simp only [List.append_assoc] at h
  have hd := congrArg decodeVarint (List.append_cancel_left h)
  rw [decodeVarint_encodeVarint, decodeVarint_encodeVarint] at hd
  simpa using hd

private theorem peel_lenField {t : Nat} {v₁ v₂ r₁ r₂ : HwBytes}
    (hl₁ : v₁.length < 2 ^ 64) (hl₂ : v₂.length < 2 ^ 64)
    (h : lenField t v₁ ++ r₁ = lenField t v₂ ++ r₂) : v₁ = v₂ ∧ r₁ = r₂ := by
  simp only [lenField, List.append_assoc] at h
  have hd := congrArg decodeVarint (List.append_cancel_left h)
  rw [decodeVarint_encodeVarint, decodeVarint_encodeVarint] at hd
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  have hlen : v₁.length = v₂.length := by
    have := congrArg BitVec.toNat hd.1
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl₁, Nat.mod_eq_of_lt hl₂] at this
    exact this
  exact List.append_inj hd.2 hlen

private theorem lenField_le_len {t : Nat} {v r : HwBytes} (h : (lenField t v ++ r).length < 2 ^ 64) :
    v.length < 2 ^ 64 ∧ r.length < 2 ^ 64 := by
  simp only [lenField, List.length_append] at h; omega

private theorem peel_bytesField {t : Nat} {v₁ v₂ r₁ r₂ : HwBytes}
    (hl₁ : (bytesField t v₁ ++ r₁).length < 2 ^ 64) (hl₂ : (bytesField t v₂ ++ r₂).length < 2 ^ 64)
    (h : bytesField t v₁ ++ r₁ = bytesField t v₂ ++ r₂)
    (hr₁ : TaggedFrom (t + 1) r₁ := by tagged_from) (hr₂ : TaggedFrom (t + 1) r₂ := by tagged_from)
    (h1 : 1 ≤ t := by decide) (h2 : t < 2 ^ 28 := by decide) :
    v₁ = v₂ ∧ r₁ = r₂ ∧ v₁.length < 2 ^ 64 ∧ r₁.length < 2 ^ 64 ∧ r₂.length < 2 ^ 64 := by
  unfold bytesField at hl₁ hl₂ h; split_ifs at hl₁ hl₂ h with hv₁ hv₂
  · subst hv₁ hv₂; simp only [List.nil_append] at hl₁ hl₂ h; exact ⟨rfl, h, by decide, hl₁, hl₂⟩
  · simp only [List.nil_append, lenField, List.append_assoc] at h; exact (taggedFrom_ne_key h1 h2 hr₁ h).elim
  · simp only [List.nil_append, lenField, List.append_assoc] at h; exact (taggedFrom_ne_key h1 h2 hr₂ h.symm).elim
  · obtain ⟨hv1l, hr1l⟩ := lenField_le_len hl₁; obtain ⟨hv2l, hr2l⟩ := lenField_le_len hl₂
    obtain ⟨hv, hr⟩ := peel_lenField hv1l hv2l h; exact ⟨hv, hr, hv1l, hr1l, hr2l⟩

private theorem peel_msgField {t : Nat} {ov₁ ov₂ : Option HwBytes} {r₁ r₂ : HwBytes}
    (hl₁ : (msgField t ov₁ ++ r₁).length < 2 ^ 64) (hl₂ : (msgField t ov₂ ++ r₂).length < 2 ^ 64)
    (h : msgField t ov₁ ++ r₁ = msgField t ov₂ ++ r₂)
    (hr₁ : TaggedFrom (t + 1) r₁ := by tagged_from) (hr₂ : TaggedFrom (t + 1) r₂ := by tagged_from)
    (h1 : 1 ≤ t := by decide) (h2 : t < 2 ^ 28 := by decide) :
    ov₁ = ov₂ ∧ r₁ = r₂ ∧ (∀ v, ov₁ = some v → v.length < 2 ^ 64) ∧
      r₁.length < 2 ^ 64 ∧ r₂.length < 2 ^ 64 := by
  rcases ov₁ with _ | v₁ <;> rcases ov₂ with _ | v₂ <;>
    simp only [msgField, List.nil_append] at hl₁ hl₂ h
  · exact ⟨rfl, h, (fun _ hc => nomatch hc), hl₁, hl₂⟩
  · simp only [lenField, List.append_assoc] at h; exact (taggedFrom_ne_key h1 h2 hr₁ h).elim
  · simp only [lenField, List.append_assoc] at h; exact (taggedFrom_ne_key h1 h2 hr₂ h.symm).elim
  · obtain ⟨hv1l, hr1l⟩ := lenField_le_len hl₁; obtain ⟨hv2l, hr2l⟩ := lenField_le_len hl₂
    obtain ⟨hv, hr⟩ := peel_lenField hv1l hv2l h
    exact ⟨congrArg some hv, hr, (fun _ hc => Option.some.inj hc ▸ hv1l), hr1l, hr2l⟩

private theorem setWidth64_inj {a b : BitVec 32} (h : a.setWidth 64 = b.setWidth 64) : a = b := by
  apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at this; have := a.isLt; have := b.isLt; omega

private theorem signExtend64_inj {a b : BitVec 32} (h : a.signExtend 64 = b.signExtend 64) :
    a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun x : BitVec 64 => x.getLsbD i) h
  simp only [BitVec.getLsbD_signExtend, hi, show i < 64 by omega, decide_true, Bool.true_and, ↓reduceIte] at this
  exact this

private theorem peel_varintOpt_nol {α : Type} {t : Nat} (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    {zero : α} {toBV : α → BitVec 64} (hinj : ∀ a b, toBV a = toBV b → a = b)
    {x₁ x₂ : α} [Decidable (x₁ = zero)] [Decidable (x₂ = zero)] {r₁ r₂ : HwBytes}
    (hr₁ : TaggedFrom (t + 1) r₁) (hr₂ : TaggedFrom (t + 1) r₂)
    (h : (if x₁ = zero then [] else encodeKey t .varint ++ encodeVarint (toBV x₁)) ++ r₁ =
         (if x₂ = zero then [] else encodeKey t .varint ++ encodeVarint (toBV x₂)) ++ r₂) :
    x₁ = x₂ ∧ r₁ = r₂ := by
  split_ifs at h with hx₁ hx₂
  · subst hx₁ hx₂; simp only [List.nil_append] at h; exact ⟨rfl, h⟩
  · simp only [List.nil_append, List.append_assoc] at h; exact (taggedFrom_ne_key h1 h2 hr₁ h).elim
  · simp only [List.nil_append, List.append_assoc] at h; exact (taggedFrom_ne_key h1 h2 hr₂ h.symm).elim
  · obtain ⟨hv, hr⟩ := peel_varint h; exact ⟨hinj _ _ hv, hr⟩

private theorem peel_varintOpt {α : Type} {t : Nat} (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    {zero : α} {toBV : α → BitVec 64} (hinj : ∀ a b, toBV a = toBV b → a = b)
    {x₁ x₂ : α} [Decidable (x₁ = zero)] [Decidable (x₂ = zero)] {r₁ r₂ : HwBytes}
    (hr₁ : TaggedFrom (t + 1) r₁) (hr₂ : TaggedFrom (t + 1) r₂)
    (hl₁ : ((if x₁ = zero then [] else encodeKey t .varint ++ encodeVarint (toBV x₁)) ++ r₁).length < 2 ^ 64)
    (hl₂ : ((if x₂ = zero then [] else encodeKey t .varint ++ encodeVarint (toBV x₂)) ++ r₂).length < 2 ^ 64)
    (h : (if x₁ = zero then [] else encodeKey t .varint ++ encodeVarint (toBV x₁)) ++ r₁ =
         (if x₂ = zero then [] else encodeKey t .varint ++ encodeVarint (toBV x₂)) ++ r₂) :
    x₁ = x₂ ∧ r₁ = r₂ ∧ r₁.length < 2 ^ 64 ∧ r₂.length < 2 ^ 64 := by
  obtain ⟨hx, hr⟩ := peel_varintOpt_nol h1 h2 hinj hr₁ hr₂ h
  simp only [List.length_append] at hl₁ hl₂; exact ⟨hx, hr, by omega, by omega⟩

private theorem peel_uint32Field {t : Nat} {x₁ x₂ : BitVec 32} {r₁ r₂ : HwBytes}
    (hl₁ : (uint32Field t x₁ ++ r₁).length < 2 ^ 64) (hl₂ : (uint32Field t x₂ ++ r₂).length < 2 ^ 64)
    (h : uint32Field t x₁ ++ r₁ = uint32Field t x₂ ++ r₂)
    (hr₁ : TaggedFrom (t + 1) r₁ := by tagged_from) (hr₂ : TaggedFrom (t + 1) r₂ := by tagged_from)
    (h1 : 1 ≤ t := by decide) (h2 : t < 2 ^ 28 := by decide) :
    x₁ = x₂ ∧ r₁ = r₂ ∧ r₁.length < 2 ^ 64 ∧ r₂.length < 2 ^ 64 :=
  peel_varintOpt h1 h2 (zero := (0 : BitVec 32)) (toBV := (·.setWidth 64))
    (fun _ _ => setWidth64_inj) hr₁ hr₂ hl₁ hl₂ h

private theorem peel_int32FieldX {t : Nat} {x₁ x₂ : BitVec 32} {r₁ r₂ : HwBytes}
    (h : int32FieldX t x₁ ++ r₁ = int32FieldX t x₂ ++ r₂)
    (hr₁ : TaggedFrom (t + 1) r₁ := by tagged_from) (hr₂ : TaggedFrom (t + 1) r₂ := by tagged_from)
    (h1 : 1 ≤ t := by decide) (h2 : t < 2 ^ 28 := by decide) : x₁ = x₂ ∧ r₁ = r₂ :=
  peel_varintOpt_nol h1 h2 (zero := (0 : BitVec 32)) (toBV := (·.signExtend 64))
    (fun _ _ => signExtend64_inj) hr₁ hr₂ h

private theorem peel_uint64FieldX {t : Nat} {x₁ x₂ : BitVec 64} {r₁ r₂ : HwBytes}
    (h : uint64FieldX t x₁ ++ r₁ = uint64FieldX t x₂ ++ r₂)
    (hr₁ : TaggedFrom (t + 1) r₁ := by tagged_from) (hr₂ : TaggedFrom (t + 1) r₂ := by tagged_from)
    (h1 : 1 ≤ t := by decide) (h2 : t < 2 ^ 28 := by decide) : x₁ = x₂ ∧ r₁ = r₂ :=
  peel_varintOpt_nol h1 h2 (zero := (0 : BitVec 64)) (toBV := id) (fun _ _ h => h) hr₁ hr₂ h

private theorem peel_optUint32FieldX {t : Nat} {ox₁ ox₂ : Option (BitVec 32)} {r₁ r₂ : HwBytes}
    (h : optUint32FieldX t ox₁ ++ r₁ = optUint32FieldX t ox₂ ++ r₂)
    (hr₁ : TaggedFrom (t + 1) r₁ := by tagged_from) (hr₂ : TaggedFrom (t + 1) r₂ := by tagged_from)
    (h1 : 1 ≤ t := by decide) (h2 : t < 2 ^ 28 := by decide) : ox₁ = ox₂ ∧ r₁ = r₂ := by
  rcases ox₁ with _ | x₁ <;> rcases ox₂ with _ | x₂ <;> simp only [optUint32FieldX, List.nil_append] at h
  · exact ⟨rfl, h⟩
  · simp only [List.append_assoc] at h; exact (taggedFrom_ne_key h1 h2 hr₁ h).elim
  · simp only [List.append_assoc] at h; exact (taggedFrom_ne_key h1 h2 hr₂ h.symm).elim
  · obtain ⟨hv, hr⟩ := peel_varint h; exact ⟨congrArg some (setWidth64_inj hv), hr⟩

private theorem peel_list_lenField {α : Type} {t : Nat}
    (f : α → HwBytes) (hf : ∀ a b, (f a).length < 2 ^ 64 → (f b).length < 2 ^ 64 → f a = f b → a = b)
    {xs ys : List α} {r₁ r₂ : HwBytes}
    (hl₁ : ((xs.map fun a => lenField t (f a)).flatten ++ r₁).length < 2 ^ 64)
    (hl₂ : ((ys.map fun a => lenField t (f a)).flatten ++ r₂).length < 2 ^ 64)
    (h : (xs.map fun a => lenField t (f a)).flatten ++ r₁ =
         (ys.map fun a => lenField t (f a)).flatten ++ r₂)
    (hr₁ : TaggedFrom (t + 1) r₁ := by tagged_from) (hr₂ : TaggedFrom (t + 1) r₂ := by tagged_from)
    (h1 : 1 ≤ t := by decide) (h2 : t < 2 ^ 28 := by decide) :
    xs = ys ∧ r₁ = r₂ ∧ r₁.length < 2 ^ 64 ∧ r₂.length < 2 ^ 64 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp only [List.map_nil, List.flatten_nil, List.nil_append] at hl₁ hl₂ h; exact ⟨rfl, h, hl₁, hl₂⟩
    | cons y ys =>
      simp only [List.map_nil, List.flatten_nil, List.nil_append, List.map_cons,
        List.flatten_cons, lenField, List.append_assoc] at h
      exact (taggedFrom_ne_key h1 h2 hr₁ h).elim
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [List.map_nil, List.flatten_nil, List.nil_append, List.map_cons,
        List.flatten_cons, lenField, List.append_assoc] at h
      exact (taggedFrom_ne_key h1 h2 hr₂ h.symm).elim
    | cons y ys =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc] at hl₁ hl₂ h
      obtain ⟨hx1, ht1⟩ := lenField_le_len hl₁; obtain ⟨hy1, ht2⟩ := lenField_le_len hl₂
      obtain ⟨hxy, htail⟩ := peel_lenField hx1 hy1 h
      obtain ⟨hxs, hr, hr1l, hr2l⟩ := ih ht1 ht2 htail
      exact ⟨congrArg₂ List.cons (hf x y hx1 hy1 hxy) hxs, hr, hr1l, hr2l⟩

private theorem bytesField_inj {t : Nat} {a b : HwBytes} (h : bytesField t a = bytesField t b) : a = b := by
  unfold bytesField lenField at h; split_ifs at h with ha hb
  · exact ha.trans hb.symm
  · exact absurd (List.append_eq_nil_iff.mp h.symm).1 fun h0 => encodeVarint_ne_nil _ (List.append_eq_nil_iff.mp h0).1
  · exact absurd (List.append_eq_nil_iff.mp h).1 fun h0 => encodeVarint_ne_nil _ (List.append_eq_nil_iff.mp h0).1
  · simp only [List.append_assoc] at h
    have hd := congrArg decodeVarint (List.append_cancel_left h)
    rw [decodeVarint_encodeVarint, decodeVarint_encodeVarint] at hd
    exact (Prod.mk.inj (Option.some.inj hd)).2

private theorem pk_serialize_inj {a b : PublicKey} (h : a.serialize = b.serialize) : a = b := by
  rcases a with ⟨⟨la, hla⟩⟩; rcases b with ⟨⟨lb, hlb⟩⟩
  unfold PublicKey.serialize at h; injection h with _ h; cases h; rfl

private theorem option_map_inj {α β : Type} {f : α → β} {oa ob : Option α}
    (h : oa.map f = ob.map f) (hinj : ∀ a b, oa = some a → ob = some b → f a = f b → a = b) :
    oa = ob := by
  rcases oa with _ | a <;> rcases ob with _ | b <;> simp only [Option.map_none, Option.map_some] at h
  · rfl
  · cases h
  · cases h
  · exact congrArg some (hinj a b rfl rfl (Option.some.inj h))

private theorem encChainKey_inj {a b : ChainKey}
    (ha : (encChainKey a).length < 2 ^ 64) (hb : (encChainKey b).length < 2 ^ 64)
    (h : encChainKey a = encChainKey b) : a = b := by
  unfold encChainKey at ha hb h
  obtain ⟨hi, h2, -, -⟩ := peel_uint32Field ha hb h
  cases a; cases b; dsimp only at hi h2; rw [hi, keyToBytes32_inj (bytesField_inj h2)]

private theorem encMessageKey_inj {a b : MessageKeyGenerator}
    (ha : (encMessageKey a).length < 2 ^ 64) (hb : (encMessageKey b).length < 2 ^ 64)
    (h : encMessageKey a = encMessageKey b) : a = b := by
  unfold encMessageKey at ha hb h
  obtain ⟨hc, h2, -, -⟩ := peel_uint32Field ha hb h
  cases a; cases b; dsimp only at hc h2; rw [hc, bytesField_inj h2]

theorem encPendingPreKeyX_inj {a b : PendingPreKey}
    (h : encPendingPreKeyX a = encPendingPreKeyX b) : a = b := by
  simp only [encPendingPreKeyX, List.append_assoc] at h
  obtain ⟨h1, h⟩ := peel_optUint32FieldX h
  have hne : ∀ k : PublicKey, k.serialize ≠ [] := fun _ hk => by
    have := congrArg List.length hk; simp [PublicKey.serialize] at this
  simp only [bytesField, hne, ↓reduceIte] at h
  obtain ⟨h2, h⟩ := peel_lenField (by simp [PublicKey.serialize]) (by simp [PublicKey.serialize]) h
  obtain ⟨h3, h⟩ := peel_int32FieldX h
  obtain ⟨h4, -⟩ := peel_uint64FieldX (r₁ := []) (r₂ := []) (by simpa using h)
  cases a; cases b; dsimp only at h1 h2 h3 h4; rw [h1, pk_serialize_inj h2, h3, h4]

theorem encPendingKyberX_inj {a b : PendingKyberPreKey}
    (h : encPendingKyberX a = encPendingKyberX b) : a = b := by
  unfold encPendingKyberX at h
  obtain ⟨h1, h2⟩ := peel_varintOpt_nol (t := 1) (by decide) (by decide)
    (zero := (0 : BitVec 32)) (toBV := (·.setWidth 64)) (fun _ _ => setWidth64_inj)
    (taggedFrom_bytesField _) (taggedFrom_bytesField _) h
  cases a; cases b; dsimp only at h1 h2; rw [h1, bytesField_inj h2]

private theorem encSenderChain_inj {a b : SenderChain}
    (ha : (encSenderChain a).length < 2 ^ 64) (hb : (encSenderChain b).length < 2 ^ 64)
    (h : encSenderChain a = encSenderChain b) : a = b := by
  simp only [encSenderChain, List.append_assoc] at ha hb h
  obtain ⟨h1, h, -, hl1, hl2⟩ := peel_bytesField ha hb h
  obtain ⟨h2, h, -, hl1, hl2⟩ := peel_bytesField hl1 hl2 h
  obtain ⟨h3, -, h3l, -, -⟩ := peel_msgField (r₁ := []) (r₂ := []) (by simpa using hl1) (by simpa using hl2) (by simpa using h)
  have hck := Option.some.inj h3
  have hck_eq := encChainKey_inj (h3l _ rfl) (hck ▸ h3l _ rfl) hck
  rcases a with ⟨⟨pa, ⟨pra⟩⟩, cka⟩; rcases b with ⟨⟨pb, ⟨prb⟩⟩, ckb⟩
  dsimp only at h1 h2 hck_eq; rw [pk_serialize_inj h1, Subtype.ext h2, hck_eq]

private theorem encReceiverChain_inj {a b : ReceiverChain}
    (ha : (encReceiverChain a).length < 2 ^ 64) (hb : (encReceiverChain b).length < 2 ^ 64)
    (h : encReceiverChain a = encReceiverChain b) : a = b := by
  simp only [encReceiverChain, List.append_assoc] at ha hb h
  obtain ⟨h1, h, -, hl1, hl2⟩ := peel_bytesField ha hb h
  obtain ⟨h3, h, h3l, hl1, hl2⟩ := peel_msgField hl1 hl2 h
  obtain ⟨h4, -, -, -⟩ := peel_list_lenField encMessageKey (fun _ _ => encMessageKey_inj) (r₁ := []) (r₂ := [])
    (by simpa using hl1) (by simpa using hl2) (by simpa using h)
  have hck : a.chainKey = b.chainKey := option_map_inj h3 fun ca cb hca _ heq =>
    encChainKey_inj (h3l _ (by simp [hca])) (heq ▸ h3l _ (by simp [hca])) heq
  cases a; cases b; dsimp only at h1 hck h4; rw [pk_serialize_inj h1, hck, h4]

theorem pqSessionEquiv_of_encodeRecordX_eq {x x' : RecordExtras} {g g' : GhostState HwBytes}
    (hparty : g.party = g'.party)
    (hlen : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31)
    (hlen' : (encodeRecordUnderExtras (fun _ => x') g').length < 2 ^ 31)
    (henc : encodeRecordUnderExtras (fun _ => x) g = encodeRecordUnderExtras (fun _ => x') g') :
    PqSessionEquiv x g x' g' := by
  rcases g with ⟨gp, st, gep, gchs⟩; rcases g' with ⟨gp', st', gep', gchs'⟩
  obtain ⟨hst_opt, -, hstl, -, -⟩ := peel_msgField (r₁ := []) (r₂ := [])
    (by simpa [encodeRecordUnderExtras] using Nat.lt_trans hlen (by decide))
    (by simpa [encodeRecordUnderExtras] using Nat.lt_trans hlen' (by decide))
    (by simpa [encodeRecordUnderExtras] using henc)
  have h : encStateUnderExtras x st = encStateUnderExtras x' st' := Option.some.inj hst_opt
  have hl1 : (encStateUnderExtras x st).length < 2 ^ 64 := hstl _ rfl
  have hl2 : (encStateUnderExtras x' st').length < 2 ^ 64 := h ▸ hl1
  simp only [encStateUnderExtras, List.append_assoc] at hl1 hl2 h
  obtain ⟨h1, h, hl1, hl2⟩ := peel_uint32Field hl1 hl2 h
  obtain ⟨h2, h, -, hl1, hl2⟩ := peel_bytesField hl1 hl2 h
  obtain ⟨h3, h, -, hl1, hl2⟩ := peel_bytesField hl1 hl2 h
  obtain ⟨h4, h, -, hl1, hl2⟩ := peel_bytesField hl1 hl2 h
  obtain ⟨h5, h, hl1, hl2⟩ := peel_uint32Field hl1 hl2 h
  obtain ⟨h6, h, h6l, hl1, hl2⟩ := peel_msgField hl1 hl2 h
  obtain ⟨h7, h, hl1, hl2⟩ := peel_list_lenField encReceiverChain (fun _ _ => encReceiverChain_inj) hl1 hl2 h
  obtain ⟨h9, h, h9l, hl1, hl2⟩ := peel_msgField hl1 hl2 h
  obtain ⟨h10, h, hl1, hl2⟩ := peel_uint32Field hl1 hl2 h
  obtain ⟨h11, h, hl1, hl2⟩ := peel_uint32Field hl1 hl2 h
  obtain ⟨h13, h, -, hl1, hl2⟩ := peel_bytesField hl1 hl2 h
  obtain ⟨h14, h, -, -, -⟩ := peel_msgField hl1 hl2 h
  have h15 : st.pqRatchetState = st'.pqRatchetState := bytesField_inj h
  have hrem : st.remoteIdentity = st'.remoteIdentity := by
    rcases hr1 : st.remoteIdentity with _ | a <;> rcases hr2 : st'.remoteIdentity with _ | b <;>
      simp only [hr1, hr2, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some] at h3
    · rfl
    · have hl := congrArg List.length h3; simp [IdentityKey.serialize, PublicKey.serialize, b.publicKey.bytes.toList_length] at hl
    · have hl := congrArg List.length h3; simp [IdentityKey.serialize, PublicKey.serialize, a.publicKey.bytes.toList_length] at hl
    · exact congrArg some (identityKey_serialize_inj h3)
  have hsc : st.senderChain = st'.senderChain := option_map_inj h6 fun a b ha _ heq =>
    encSenderChain_inj (h6l _ (by simp [ha])) (heq ▸ h6l _ (by simp [ha])) heq
  have hppk : st.pendingPreKey = st'.pendingPreKey := by
    cases hp : st.pendingPreKey <;> cases hp' : st'.pendingPreKey <;> simp [hp, hp'] at h9 ⊢
  have hsess : st = st' := by
    cases st; cases st'; dsimp only at h1 h2 hrem h4 h5 hsc h7 hppk h15
    rw [h1, identityKey_serialize_inj h2, hrem, keyToBytes32_inj h4, h5, hsc, h7, hppk, h15]
  refine ⟨hparty, hsess, h10, h11, h13, fun hp => ?_⟩
  dsimp only at hp
  have hp' : st'.pendingPreKey = true := hsess ▸ hp
  simp only [hp, hp', ↓reduceIte] at h9 h14
  have hpend : x.pending = x'.pending := encPendingPreKeyX_inj (Option.some.inj h9)
  have hkyb : x.kyber = x'.kyber := option_map_inj h14 fun _ _ _ _ => encPendingKyberX_inj
  cases x; cases x'; dsimp only at h10 h11 h13 hpend hkyb
  rw [h10, h11, h13, hpend, hkyb]

end CodecInjAux

namespace DY.Libsignal.Composed.Refinement.Cli.SDet
export CodecInjAux (le32_length le32_inj djbKey_length djbKey_inj kyberKey_length kyberKey_inj
  bytesToKey32_keyToBytes32 keyToBytes32_inj baseKeysBytes_inj preKeyMsgE_bytes_inj
  identityKeyPair_encode_inj identityKey_serialize_inj signedRecordBytes_inj kyberRecordBytes_inj
  kyberRecordBytes_ne_nil oneTimeRecordBytes_inj oneTimeRecordBytes_ne_nil
  encPendingPreKeyX_inj encPendingKyberX_inj pqSessionEquiv_of_encodeRecordX_eq)
end DY.Libsignal.Composed.Refinement.Cli.SDet

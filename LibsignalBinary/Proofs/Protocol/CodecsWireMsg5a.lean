/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import

/-!
# `SignalMessage::new` Specification, Pure Codec Bridges, & `VecU8CapOwn` Helpers (`Protocol.CodecsWireMsg5a`)

Defines `signalMessageNewSym`, concrete heap/stack budgets, and `signalMessageNewCallSpec`
(`rfl`-identical to `Cli.SpqrSendExtDeps.signalMessageNewCallSpec`), proves the three-way
`encodeVarint` equivalence (`SpqrV1.Proto.encodeVarint` = `LibsignalProtoCodec.encodeVarint` =
`LibsignalSessionApi.Prost.varint`) and `encoded_len` bridges for both `SignalMessage` and
`PreKeySignalMessage`, and provides reusable `VecU8CapOwn` step helpers for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails AbiSpec emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add sepExists
  emp_sepConj pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey IdentityKey SignalMessage ProtoSignalMessage
  currentVersion versionByte serializeContent
)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoGames.LibsignalSessionApi.Prost (varint key uint32Field bytesField)
open CryptoVerification.LibsignalProtoCodec (
  protoSignalCodec encodeBytesField encodeUint32Field encodeKey
)
open CryptoVerification.LibsignalSpqrV1 (MAX_VARINT_BYTES_LEN encodeVarintLoop)
open LibsignalBinary.Generated.Protocol (
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  PublicKeyAt IdentityKeyAt SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn bytesMergeStepPhys
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds varintLen_eq_encodeVarint_length
  optU32FieldLen optBytesFieldLen
  WireVecSlot ProtoWireSignalMessageHdr protoWireSignalMessageEncodedLen
  ProtoWirePreKeySignalMessageHdr protoWirePreKeySignalMessageEncodedLen
)

abbrev signalMessageNewAtom :=
  rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom

@[expose] def signalMessageNewSym : String :=
  "_RNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3new"

/-! ## 1. Three-Way `encodeVarint` & `encoded_len` Bridges -/

private theorem encodeVarintAux_eq_gen (g : Nat → BitVec 64 → List (BitVec 8))
    (hbase : ∀ f v, 1 ≤ f → v < 0x80#64 → g f v = [v.truncate 8])
    (hstep : ∀ f v, ¬ v < 0x80#64 →
      g (f + 2) v = (v.truncate 8 ||| 0x80#8) :: g (f + 1) (v >>> 7)) :
    ∀ (fuel : Nat) (v : BitVec 64), 1 ≤ fuel → v.toNat < 2 ^ (7 * fuel) →
      CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux fuel v = g fuel v
  | 0, _, h1, _ => by omega
  | 1, v, _, hv => by
    have hlt : v < 0x80#64 := by rw [BitVec.lt_def]; simpa using hv
    rw [hbase 1 v (by decide) hlt]
    simp [CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux, hlt]
  | fuel + 2, v, _, hv => by
    unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux
    by_cases hlt : v < 0x80#64
    · rw [hbase (fuel + 2) v (by omega) hlt]; simp [hlt]
    · simp only [hlt, ↓reduceIte, hstep fuel v hlt]
      congr 1
      refine encodeVarintAux_eq_gen g hbase hstep (fuel + 1) (v >>> 7) (by omega) ?_
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
        have hpow : 2 ^ (7 * (fuel + 2)) = 2 ^ (7 * (fuel + 1)) * 2 ^ 7 := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        omega)

theorem proto_encodeVarint_eq_wire (v : BitVec 64) :
    CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v =
      CryptoVerification.LibsignalSpqrV1.encodeVarint v [] := by
  unfold CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint
    CryptoVerification.LibsignalSpqrV1.encodeVarint
    CryptoVerification.LibsignalSpqrV1.encode_varint MAX_VARINT_BYTES_LEN
  rw [List.nil_append]
  refine encodeVarintAux_eq_gen encodeVarintLoop (fun f v hf hlt => ?_) (fun f v hlt => ?_)
    10 v (by decide) (by have := v.isLt; omega)
  · cases f with
    | zero => omega
    | succ n =>
      simp only [encodeVarintLoop, hlt, ↓reduceIte]
      congr 1; clear *- hlt; bv_solve
  · simp only [encodeVarintLoop, hlt, ↓reduceIte]
    congr 1; bv_solve

theorem spqrProto_encodeVarint_length (v : BitVec 64) :
    (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v).length = varintLen v := by
  rw [proto_encodeVarint_eq_wire, ← varintLen_eq_encodeVarint_length]

theorem spqrProto_encodeVarint_eq_protoCodec (v : BitVec 64) :
    CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v =
      CryptoVerification.LibsignalProtoCodec.encodeVarint v := by
  refine encodeVarintAux_eq_gen CryptoVerification.LibsignalProtoCodec.encodeVarintAux
    (fun f v hf hlt => ?_) (fun f v hlt => ?_) 10 v (by decide) (by have := v.isLt; omega)
  · cases f with
    | zero => omega
    | succ n =>
      have hltN : v.toNat < 0x80 := BitVec.lt_def.mp hlt
      simp [CryptoVerification.LibsignalProtoCodec.encodeVarintAux, hltN]
  · have hltN : ¬ v.toNat < 0x80 := fun h => hlt (BitVec.lt_def.mpr h)
    simp only [CryptoVerification.LibsignalProtoCodec.encodeVarintAux, hltN, ↓reduceIte]
    congr 1; bv_solve

private theorem trunc8_or_80_eq_ofNat_mod (v : BitVec 64) :
    (v.truncate 8 ||| 0x80#8) = BitVec.ofNat 8 (v.toNat % 128 + 128) := by
  have h1 : BitVec.ofNat 8 (v.toNat % 128 + 128) = (v.truncate 8 &&& 0x7f#8) + 0x80#8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    rw [show 127 % 2 ^ 8 = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [h1]; bv_solve

theorem spqrProto_encodeVarint_eq_sessionApi (v : BitVec 64) :
    CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint v = varint v.toNat := by
  refine encodeVarintAux_eq_gen (fun _ x => varint x.toNat)
    (fun _ x _ hlt => ?_) (fun _ x hlt => ?_) 10 v (by decide) (by have := v.isLt; omega)
  · rw [varint]; have hltN : x.toNat < 128 := BitVec.lt_def.mp hlt
    simp only [hltN, ↓reduceDIte]; rfl
  · rw [varint]; have hltN : ¬ x.toNat < 128 := fun h => hlt (BitVec.lt_def.mpr h)
    have hdiv : (x >>> 7).toNat = x.toNat / 128 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [hltN, ↓reduceDIte, ← trunc8_or_80_eq_ofNat_mod, ← hdiv]

theorem encodeBytesField_eq_spqr {tag : Nat} {tagByte : BitVec 8}
    (htag : encodeKey tag .lengthDelimited = [tagByte]) (v : List (BitVec 8)) :
    encodeBytesField tag (some v) =
      [tagByte] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 v.length) ++ v := by
  simp [encodeBytesField, htag, spqrProto_encodeVarint_eq_protoCodec]

theorem encodeUint32Field_eq_spqr {tag : Nat} {tagByte : BitVec 8}
    (htag : encodeKey tag .varint = [tagByte]) (v : BitVec 32) :
    encodeUint32Field tag (some v) =
      [tagByte] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (v.zeroExtend 64) := by
  simp [encodeUint32Field, htag, spqrProto_encodeVarint_eq_protoCodec]

theorem prostBytesField_eq_spqr {tag : Nat} {tagByte : BitVec 8}
    (htag : key tag 2 = [tagByte]) {v : List (BitVec 8)} (hlen : v.length < 2 ^ 64) :
    bytesField tag (some v) =
      [tagByte] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 v.length) ++ v := by
  have htn : (BitVec.ofNat 64 v.length).toNat = v.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  simp [bytesField, htag, spqrProto_encodeVarint_eq_sessionApi, htn]

theorem prostUint32Field_eq_spqr {tag : Nat} {tagByte : BitVec 8}
    (htag : key tag 0 = [tagByte]) (v : BitVec 32) :
    uint32Field tag (some v) =
      [tagByte] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (v.zeroExtend 64) := by
  have htn : (v.zeroExtend 64).toNat = v.toNat := by bv_omega
  simp [uint32Field, htag, spqrProto_encodeVarint_eq_sessionApi, htn]

private theorem encodeKey_len1 {tag : Nat} {wt : CryptoVerification.LibsignalProtoCodec.WireType}
    (hlt : tag * 8 + wt.toNat < 128) : (encodeKey tag wt).length = 1 := by
  unfold encodeKey; rw [← spqrProto_encodeVarint_eq_protoCodec]
  have hbv : BitVec.ofNat 64 (tag * 8 + wt.toNat) < 0x80#64 := by bv_omega
  simp [CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint,
    CryptoVerification.LibsignalSpqrV1.Proto.encodeVarintAux, hbv]

private theorem optBytesField_protoCodec_len {tag : Nat} (htag : tag * 8 + 2 < 128)
    (opt : Option (List (BitVec 8))) :
    (encodeBytesField tag opt).length = optBytesFieldLen (opt.map List.length) := by
  cases opt with
  | none => rfl
  | some v =>
    unfold encodeBytesField optBytesFieldLen
    rw [List.length_append, List.length_append, encodeKey_len1 htag,
      ← spqrProto_encodeVarint_eq_protoCodec, spqrProto_encodeVarint_length]; rfl

private theorem optU32Field_protoCodec_len {tag : Nat} (htag : tag * 8 < 128)
    (opt : Option (BitVec 32)) :
    (encodeUint32Field tag opt).length = optU32FieldLen opt := by
  cases opt with
  | none => rfl
  | some v =>
    unfold encodeUint32Field optU32FieldLen
    rw [List.length_append, encodeKey_len1 (by simpa [CryptoVerification.LibsignalProtoCodec.WireType.toNat] using htag),
      ← spqrProto_encodeVarint_eq_protoCodec, spqrProto_encodeVarint_length]

/-- Exact length equality between `CodecsEncodedLen1.protoWireSignalMessageEncodedLen` and
`protoSignalCodec.encode`. -/
theorem protoWireSignalMessageEncodedLen_eq (hdr : ProtoWireSignalMessageHdr)
    (m : ProtoSignalMessage)
    (hrk : hdr.ratchetKey.map WireVecSlot.len = m.ratchetKey.map List.length)
    (hctr : hdr.counter = m.counter)
    (hprev : hdr.previousCounter = m.previousCounter)
    (hct : hdr.ciphertext.map WireVecSlot.len = m.ciphertext.map List.length)
    (hpq : hdr.pqRatchet.map WireVecSlot.len = m.pqRatchet.map List.length)
    (haddr : hdr.addresses.map WireVecSlot.len = m.addresses.map List.length) :
    protoWireSignalMessageEncodedLen hdr = (protoSignalCodec.encode m).length := by
  unfold protoWireSignalMessageEncodedLen protoSignalCodec
    CryptoVerification.LibsignalProtoCodec.encode
  dsimp only
  simp only [List.length_append, hrk, hctr, hprev, hct, hpq, haddr,
    optBytesField_protoCodec_len (by decide : 1 * 8 + 2 < 128),
    optU32Field_protoCodec_len (by decide : 2 * 8 < 128),
    optU32Field_protoCodec_len (by decide : 3 * 8 < 128),
    optBytesField_protoCodec_len (by decide : 4 * 8 + 2 < 128),
    optBytesField_protoCodec_len (by decide : 5 * 8 + 2 < 128),
    optBytesField_protoCodec_len (by decide : 6 * 8 + 2 < 128), Nat.add_assoc]

private theorem prostKey_len1 {tag wt : Nat} (hlt : 8 * tag + wt < 128) :
    (key tag wt).length = 1 := by
  unfold key; rw [varint]; simp [hlt]

theorem prostBytesField_len {tag : Nat} (htag : 8 * tag + 2 < 128)
    (opt : Option (List (BitVec 8))) (hbnd : ∀ v, opt = some v → v.length < 2 ^ 64) :
    (bytesField tag opt).length = optBytesFieldLen (opt.map List.length) := by
  cases opt with
  | none => rfl
  | some v =>
    have htn : (BitVec.ofNat 64 v.length).toNat = v.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hbnd v rfl)]
    unfold bytesField optBytesFieldLen
    rw [List.length_append, List.length_append, prostKey_len1 htag,
      ← htn, ← spqrProto_encodeVarint_eq_sessionApi, spqrProto_encodeVarint_length, htn]; rfl

theorem prostU32Field_len {tag : Nat} (htag : 8 * tag < 128) (opt : Option (BitVec 32)) :
    (uint32Field tag opt).length = optU32FieldLen opt := by
  cases opt with
  | none => rfl
  | some v =>
    have htn : (v.zeroExtend 64).toNat = v.toNat := by bv_omega
    unfold uint32Field optU32FieldLen
    rw [List.length_append, prostKey_len1 htag,
      ← htn, ← spqrProto_encodeVarint_eq_sessionApi, spqrProto_encodeVarint_length]

/-- Exact length equality between `CodecsEncodedLen1.protoWirePreKeySignalMessageEncodedLen` and
`ProtoPreKeySignalMessage.encode`. -/
theorem protoWirePreKeySignalMessageEncodedLen_eq (hdr : ProtoWirePreKeySignalMessageHdr)
    (m : ProtoPreKeySignalMessage)
    (hpk : hdr.preKeyId = m.preKeyId)
    (hbk : hdr.baseKey.map WireVecSlot.len = m.baseKey.map List.length)
    (hik : hdr.identityKey.map WireVecSlot.len = m.identityKey.map List.length)
    (hmsg : hdr.message.map WireVecSlot.len = m.message.map List.length)
    (hreg : hdr.registrationId = m.registrationId)
    (hspk : hdr.signedPreKeyId = m.signedPreKeyId)
    (hkpk : hdr.kyberPreKeyId = m.kyberPreKeyId)
    (hkct : hdr.kyberCiphertext.map WireVecSlot.len = m.kyberCiphertext.map List.length)
    (hbkB : ∀ v, m.baseKey = some v → v.length < 2 ^ 64)
    (hikB : ∀ v, m.identityKey = some v → v.length < 2 ^ 64)
    (hmsgB : ∀ v, m.message = some v → v.length < 2 ^ 64)
    (hkctB : ∀ v, m.kyberCiphertext = some v → v.length < 2 ^ 64) :
    protoWirePreKeySignalMessageEncodedLen hdr = m.encode.length := by
  unfold protoWirePreKeySignalMessageEncodedLen ProtoPreKeySignalMessage.encode
  simp only [List.length_append, hpk, hbk, hik, hmsg, hreg, hspk, hkpk, hkct,
    prostU32Field_len (by decide : 8 * 1 < 128),
    prostBytesField_len (by decide : 8 * 2 + 2 < 128) m.baseKey hbkB,
    prostBytesField_len (by decide : 8 * 3 + 2 < 128) m.identityKey hikB,
    prostBytesField_len (by decide : 8 * 4 + 2 < 128) m.message hmsgB,
    prostU32Field_len (by decide : 8 * 5 < 128),
    prostU32Field_len (by decide : 8 * 6 < 128),
    prostU32Field_len (by decide : 8 * 7 < 128),
    prostBytesField_len (by decide : 8 * 8 + 2 < 128) m.kyberCiphertext hkctB,
    Nat.add_assoc]

/-! ## 2. Version Byte, Budget Monotonicity, & Pre-Reserved `VecU8CapOwn` Helpers -/

theorem hw_versionByte_eq {w : BitVec 64} {ver : BitVec 8} (hver : w.truncate 8 = ver) :
    (4#64 ||| ((w.truncate 32 <<< 4).zeroExtend 64)).truncate 8 = versionByte ver := by
  subst hver; unfold versionByte currentVersion; bv_solve

theorem mallocPhysCost_le_stepPhys (req : Nat) :
    mallocPhysCost req ≤ bytesMergeStepPhys req := by
  unfold mallocPhysCost bytesMergeStepPhys
  split
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)
  · exact Nat.le_max_right _ _

theorem bytesMergeStepPhys_mono {a b : Nat} (hle : a ≤ b) :
    bytesMergeStepPhys a ≤ bytesMergeStepPhys b := by
  unfold bytesMergeStepPhys Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (by omega) (Nat.le_max_right _ _)⟩

theorem mallocSlotsCost_le_32 (req : Nat) : mallocSlotsCost req ≤ 32 := by
  unfold mallocSlotsCost; split <;> omega

theorem uninit_split_at (base : BitVec 64) (a b cap : Nat)
    (hle : a + b ≤ cap) (hb : base.toNat + cap ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 a) (cap - a) =
      (ptsToUninit (base + BitVec.ofNat 64 a) b ∗
       ptsToUninit (base + BitVec.ofNat 64 (a + b)) (cap - (a + b))) := by
  have h1 : cap - a = b + (cap - (a + b)) := by omega
  have h2 : (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by bv_omega
  rw [h1, ptsToUninit_add (by omega), h2]

theorem bv64_eq_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]
  refine ⟨fun h heq => h (heq ▸ rfl), fun hne heq => hne ?_⟩
  have ht := congrArg BitVec.toNat heq
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht

theorem cap_ne_len_of_lt {len cap : Nat} (hle : len + 1 ≤ cap) (hc : cap < 2 ^ 64) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 len) = false :=
  (bv64_eq_iff_nat hc (by omega)).mpr (by omega)

theorem n_le_cap_sub_len {used n cap : Nat} (hle : used + n ≤ cap) (hc : cap < 2 ^ 64) :
    BitVec.ofNat 64 n ≤ BitVec.ofNat 64 cap - BitVec.ofNat 64 used := by
  bv_omega

theorem cap_sub_len_not_lt {used n cap : Nat} (hle : used + n ≤ cap) (hc : cap < 2 ^ 64) :
    ¬ (BitVec.ofNat 64 cap - BitVec.ofNat 64 used < BitVec.ofNat 64 n) :=
  BitVec.not_lt.mpr (n_le_cap_sub_len hle hc)

private theorem pure_eq_emp {P : Prop} (h : P) : (⌜P⌝ : SepProp) = emp := by
  simp [h]

theorem vecU8CapOwn_pure (vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      VecU8CapOwn vecPtr bufPtr cap bs := by
  unfold VecU8CapOwn
  exact pure_sepConj_elim_left fun hp =>
    pure_sepConj_intro_left hp (pure_sepConj_intro_left hp Entails.rfl)

theorem vecU8CapOwn_open_copy (vecPtr bufPtr : BitVec 64) (cap n : Nat)
    (bs : List (BitVec 8)) (hle : bs.length + n ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) n ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + n)) (cap - (bs.length + n)) := by
  unfold VecU8CapOwn
  refine pure_sepConj_elim_left fun ⟨hv, _, _, h63, hne, hb⟩ => ?_
  rw [uninit_split_at bufPtr bs.length n cap hle hb]
  refine pure_sepConj_intro_left ⟨hv, h63, hne, hb⟩ ?_
  sep_perm

theorem vecU8CapOwn_close_copy (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs src : List (BitVec 8))
    (hv : vecPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length + src.length ≤ cap)
    (hpos : 0 < cap) (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hb : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + src.length)) ∗
     ptsTo bufPtr .full bs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full src ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + src.length)) (cap - (bs.length + src.length))) ⊢
    VecU8CapOwn vecPtr bufPtr cap (bs ++ src) := by
  unfold VecU8CapOwn
  have happ : (ptsTo bufPtr .full bs ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full src) =
      ptsTo bufPtr .full (bs ++ src) :=
    (ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := bs) (bs2 := src) (by simp; omega)).symm
  have hlen : (bs ++ src).length = bs.length + src.length := by simp
  rw [hlen, pure_eq_emp ⟨hv, hle, hpos, h63, hne, hb⟩, emp_sepConj, ← happ]
  sep_perm

theorem vecU8CapOwn_open_push1 (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) (hle : bs.length + 1 ≤ cap) :
    VecU8CapOwn vecPtr bufPtr cap bs ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) :=
  vecU8CapOwn_open_copy vecPtr bufPtr cap 1 bs hle

theorem vecU8CapOwn_close_push1 (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (bs : List (BitVec 8)) (b : BitVec 8)
    (hv : vecPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length + 1 ≤ cap)
    (h63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hb : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
     ptsTo bufPtr .full bs ∗
     ptsTo (bufPtr + BitVec.ofNat 64 bs.length) .full [b] ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1))) ⊢
    VecU8CapOwn vecPtr bufPtr cap (bs ++ [b]) :=
  vecU8CapOwn_close_copy vecPtr bufPtr cap bs [b] hv hle (by omega) h63 hne hb

/-! ## 3. `SignalMessage::new` (`P032`) Budgets & `rfl`-Identical `AbiSpec` -/

/-- Concrete physical-memory budget for `SignalMessage::new` (`P032`), parameterized solely by
`ctLen` and `pqLen` (`rfl`-compatible with `SpqrSendExtDeps.signalMsgNewPhys`). -/
@[expose] def signalMessageNewPhysNeed (ctLen pqLen : Nat) : Nat :=
  4 * 1081344 + 2 * bytesMergeStepPhys ctLen + 2 * bytesMergeStepPhys pqLen +
    bytesMergeStepPhys (ctLen + pqLen + 256)

/-- Concrete VA-slot budget for `SignalMessage::new` (`P032`). -/
@[expose] def signalMessageNewSlotsNeed : Nat := 256

/-- Concrete stack budget for `SignalMessage::new` (`P032`). -/
@[expose] def signalMessageNewStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  5120 + Nat.max m.mallocStackNeed m.freeStackNeed

/-- `SignalMessage::new` (`signalMessageNewSym`), `rfl`-identical to
`Cli.SpqrSendExtDeps.signalMessageNewCallSpec`. -/
@[expose] def signalMessageNewCallSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (macKeyPtr localAddrOptPtr remoteAddrPtr srkPtr ctPtr localIkPtr remoteIkPtr pqMsgPtr
      sretPtr : BitVec 64)
    (dqMac dqSrk dqCt dqLik dqRik dqPq : Dfrac)
    (ver : BitVec 8) (macKey : BitVec 256)
    (addrOwn : SepProp) (serializedAddrs : Option (List (BitVec 8)))
    (srk : PublicKey) (counter prevCounter : BitVec 32)
    (ct pqMsg : List (BitVec 8)) (localIk remoteIk : IdentityKey)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let stackArgsBytes :=
      leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
      leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
      leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)
    ⌜rb.x0 = ver.zeroExtend 64 ∧
      rb.x1 = macKeyPtr ∧ rb.x2 = 32#64 ∧
      rb.x3 = localAddrOptPtr ∧ rb.x4 = remoteAddrPtr ∧
      rb.x5 = srkPtr ∧
      rb.x6.truncate 32 = counter ∧ rb.x7.truncate 32 = prevCounter ∧
      rb.x8 = sretPtr ∧
      rb.sp.toNat + 0x30 ≤ 2 ^ 64 ∧
      macKeyPtr.toNat + 32 ≤ 2 ^ 64 ∧
      ctPtr.toNat + ct.length ≤ 2 ^ 64 ∧
      pqMsgPtr.toNat + pqMsg.length ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      ct.length + pqMsg.length + 256 ≤ MAX_MALLOC_REQ ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗
    ptsTo rb.sp .full stackArgsBytes ∗
    ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
    PublicKeyAt srkPtr dqSrk srk ∗
    ptsTo ctPtr dqCt ct ∗
    IdentityKeyAt localIkPtr dqLik localIk ∗
    IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
    ptsTo pqMsgPtr dqPq pqMsg ∗
    addrOwn ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let stackArgsBytes :=
      leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 ct.length) ++
      leBytes64 localIkPtr ++ leBytes64 remoteIkPtr ++
      leBytes64 pqMsgPtr ++ leBytes64 (BitVec.ofNat 64 pqMsg.length)
    let sm := SignalMessage.new F protoSignalCodec ver macKey serializedAddrs srk
      counter prevCounter ct localIk remoteIk pqMsg
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      SignalMessageResultOwn block sretPtr .full (.ok (sm, serializedAddrs)) ∗
      ptsTo rb.sp .full stackArgsBytes ∗
      ptsTo macKeyPtr dqMac (keyToBytes32 macKey) ∗
      PublicKeyAt srkPtr dqSrk srk ∗
      ptsTo ctPtr dqCt ct ∗
      IdentityKeyAt localIkPtr dqLik localIk ∗
      IdentityKeyAt remoteIkPtr dqRik remoteIk ∗
      ptsTo pqMsgPtr dqPq pqMsg ∗
      addrOwn ∗
      heap physAfter slotsAfter

#derive_abi_frames signalMessageNewCallSpec

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a

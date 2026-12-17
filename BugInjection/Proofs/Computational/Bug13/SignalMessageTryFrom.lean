/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.Tier1b.Bug13Witness
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Protocol.SessionClone0
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto

/-!
# Mutated `SignalMessage::try_from` & `proto::wire::SignalMessage::encode` for `Synthetic/Bug13`

Proves the layout-generic `0-sorry`, `0-maxHeartbeats` `AbiCallOk` contracts for the two mutated
code atoms compiled under `synthetic-signal-msg-canonical-mac`:
1. `bug13_proto_sm_encode_ok`: fast-path pre-reserved `Vec<u8>` contract for
   `proto::wire::SignalMessage::encode::<Vec<u8>>` (`bug13ProtoSmEncodeAtom`) on 6 populated fields.
2. `bug13_signal_message_try_from_ok`: straight-line canonical-input contract for
   `SignalMessage::try_from` (`bug13SmTryFromAtom`) on `Bug13CanonicalInput bs`, factored into
   CPS-framed sub-stages (`stage1b`, `stage2a`, `stage2b`, `stage3a`, `stage3b`) using
   `ProofLib.Solvers` (`list_solve`, `bound_solve`) and `UninitSegments`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Bug13.SignalMessageTryFrom

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded RODataAtomLoaded StackBelow regsOwn emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  emp_sepConj sepConj_emp sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_mono
  pure_sepConj_intro_left pure_sepConj_elim_left bupd_intro bupd_mono bupd_frame_l bupd_frame_r
)
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.MuslRust (
  memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustAllocSym rustDeallocSym
  rustNoAllocShimSpec rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.LibsignalSession (
  PublicKey ProtoSignalMessage SignalMessage
  currentVersion preKyberVersion macLength computeMac
)
open CryptoVerification.LibsignalProtoCodec (
  protoSignalCodec encodeBytesField encodeUint32Field mergeBytes
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  UninitSegments listNatSum ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord SignalProtocolErrorValOwn RustVecU8Own RustBoxSliceOwn OptBoxSliceOwn
  PublicKeyAt SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn VecU8CapOwn bytesMergeStepPhys prostBytesMergeSubStack
  prostInt32MergeSpec prostInt32MergeSpec_frameX16 prostInt32MergeSpec_frameX30
  prostBytesMergeVecSpec prostBytesMergeVecSpec_frameX16 prostBytesMergeVecSpec_frameX30
  prostEncodeVarintCapSpec prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_eq_encodeVarint_length optU32FieldLen optBytesFieldLen
  OptWireVecSlotAt OptU32WordAt ProtoWireSignalMessageHdr ProtoWireSignalMessageAt
  protoWireSignalMessageEncodedLen wireSignalMessageEncodedLenSpec
  wireSignalMessageEncodedLenSpec_frameX16 wireSignalMessageEncodedLenSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  spqrProto_encodeVarint_length encodeBytesField_eq_spqr encodeUint32Field_eq_spqr
  cap_ne_len_of_lt cap_sub_len_not_lt vecU8CapOwn_open_push1 vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_close_copy
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  vecIntoBoxedPhysCost vecIntoBoxedSlotsCost freeBlockNoRefundSpec
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  vecIntoBoxedSliceBudgetSpec vecIntoBoxedSliceBudgetSpec_frameX16
  vecIntoBoxedSliceBudgetSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  smSubStackNeed smTryFromStackNeed reallocPhysCost_le_stepPhys reallocSlotsCost_le_36
  mallocPhysCost_le_stepPhys mallocSlotsCost_le_32
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurvePubKeyResultOwn publicKeyDeserializeSym
  publicKeyDeserializeSpec publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSpeValSpec dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  SimdCsEq simdCsEq_refl simdCsEq_v8_15 simdCsEq_step reaches_forget_ptsTo reaches_mat_uninit
)
open BugInjection.Proofs.Computational.Tier1b.Bug13Witness (
  bug13SignalMessageTryFrom bug13WireBody bug13SpkPubFast bug13Ctext bug13PqMsg
  bug13Addrs bug13AddrsLit bug13IdAPubFast bug13IdBPubFast bug13Mk
)

abbrev bug13SmTryFromAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom

abbrev bug13ProtoSmEncodeAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvYNtNtNtCsaH01afIOROt_18libsignal_protocol5proto4wire13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message6encodeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEEB9Atom

abbrev mutEncLenWireSmAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId

abbrev mutEncodeVarintAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId

abbrev mutBytesMergeAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECsaH01afIOROt_18libsignal_protocolAtomId

abbrev mutInt32MergeAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding5int325mergeQRShECsaH01afIOROt_18libsignal_protocolAtomId

abbrev mutDropGlueSpeAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorEBEAtomId

abbrev mutIntoBoxedSliceAtomId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCshlmZ2E5RoO1_5alloc3vecINtB4_3VechE16into_boxed_sliceCsaH01afIOROt_18libsignal_protocolAtomId

abbrev mutCst8Offa8Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst8_offa8Atom

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  wireSignalMessageEncodedLenSpec_frameX16 wireSignalMessageEncodedLenSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  prostBytesMergeVecSpec_frameX16 prostBytesMergeVecSpec_frameX30
  prostInt32MergeSpec_frameX16 prostInt32MergeSpec_frameX30
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  vecIntoBoxedSliceBudgetSpec_frameX16 vecIntoBoxedSliceBudgetSpec_frameX30

local macro "uninit_split" base:term "," segs:term : tactic =>
  `(tactic| (have h := ptsToUninit_eq_segments $segs $base (by decide)
             dsimp only [listNatSum, UninitSegments] at h
             simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
             rw [h]; clear h))

local macro "uninit_join" base:term "," segs:term : tactic =>
  `(tactic| (have h := (ptsToUninit_eq_segments $segs $base (by decide)).symm
             dsimp only [listNatSum, UninitSegments] at h
             simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
             sep_rw [Entails.of_eq h]; clear h))

local macro "forget_slot" p:term "," n:term : tactic =>
  `(tactic| refine reaches_forget_ptsTo $p $n (by sep_cancel; exact Entails.rfl) (by simp [*]) ?_)

/-! ## 1. `Bug13CanonicalInput` & Pure Codec Facts -/

/-- Canonical 6-field `SignalMessage` wire body with single-byte lengths and counters (`< 128`),
valid version byte (`0x30 ≤ b0 ≤ 0x4f`), valid `PublicKey`, and 8-byte MAC suffix. -/
@[expose] def Bug13CanonicalInput (bs : List (BitVec 8)) : Prop :=
  ∃ (verByte cByte pByte : BitVec 8) (rkBs ctBs pqBs adBs mac8 : List (BitVec 8))
    (pk : PublicKey),
    0x30 ≤ verByte.toNat ∧ verByte.toNat ≤ 0x4f ∧
    cByte.toNat < 128 ∧ pByte.toNat < 128 ∧
    0 < rkBs.length ∧ rkBs.length < 128 ∧
    0 < ctBs.length ∧ ctBs.length < 128 ∧
    0 < pqBs.length ∧ pqBs.length < 128 ∧
    0 < adBs.length ∧ adBs.length < 128 ∧
    PublicKey.deserialize rkBs = .ok pk ∧
    mac8.length = 8 ∧
    bs = verByte :: (
      [0x0a#8, BitVec.ofNat 8 rkBs.length] ++ rkBs ++
      [0x10#8, cByte, 0x18#8, pByte] ++
      [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
      [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
      [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs ++
      mac8)

private theorem encodeVarint_lt128 {n : Nat} (hn : n < 128) :
    CryptoVerification.LibsignalProtoCodec.encodeVarint (BitVec.ofNat 64 n) =
      [BitVec.ofNat 8 n] := by
  have hlt : (BitVec.ofNat 64 n).toNat < 128 := by rw [BitVec.toNat_ofNat]; omega
  unfold CryptoVerification.LibsignalProtoCodec.encodeVarint
    CryptoVerification.LibsignalProtoCodec.encodeVarintAux
  simp only [hlt, ↓reduceIte, List.cons.injEq, and_true]
  exact BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ofNat])

private theorem encodeVarint_u8_lt128 {b : BitVec 8} (hb : b.toNat < 128) :
    CryptoVerification.LibsignalProtoCodec.encodeVarint (b.zeroExtend 64) = [b] := by
  rw [show b.zeroExtend 64 = BitVec.ofNat 64 b.toNat by bv_omega,
      encodeVarint_lt128 hb, show BitVec.ofNat 8 b.toNat = b by bv_omega]

private theorem encodeBytesField_lt128 (tag : Nat) (tagByte : BitVec 8)
    (htag : CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited = [tagByte])
    {bs : List (BitVec 8)} (hbs : bs.length < 128) :
    encodeBytesField tag (some bs) = [tagByte, BitVec.ofNat 8 bs.length] ++ bs := by
  unfold encodeBytesField; dsimp only; rw [htag, encodeVarint_lt128 hbs]; rfl

private theorem encodeUint32Field_lt128 (tag : Nat) (tagByte : BitVec 8)
    (htag : CryptoVerification.LibsignalProtoCodec.encodeKey tag .varint = [tagByte])
    {b : BitVec 8} (hb : b.toNat < 128) :
    encodeUint32Field tag (some (b.zeroExtend 32)) = [tagByte, b] := by
  unfold encodeUint32Field; dsimp only
  rw [htag, show (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 by bv_omega,
      encodeVarint_u8_lt128 hb]
  rfl

private theorem protoSignalCodec_encode_canon
    {cByte pByte : BitVec 8} {rkBs ctBs pqBs adBs : List (BitVec 8)}
    (hc : cByte.toNat < 128) (hp : pByte.toNat < 128)
    (hrk : rkBs.length < 128) (hct : ctBs.length < 128)
    (hpq : pqBs.length < 128) (had : adBs.length < 128) :
    protoSignalCodec.encode
      { ratchetKey := some rkBs, counter := some (cByte.zeroExtend 32),
        previousCounter := some (pByte.zeroExtend 32), ciphertext := some ctBs,
        pqRatchet := some pqBs, addresses := some adBs } =
      [0x0a#8, BitVec.ofNat 8 rkBs.length] ++ rkBs ++
      [0x10#8, cByte, 0x18#8, pByte] ++
      [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
      [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
      [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs := by
  unfold protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode; dsimp only
  rw [encodeBytesField_lt128 1 0x0a#8 rfl hrk, encodeUint32Field_lt128 2 0x10#8 rfl hc,
      encodeUint32Field_lt128 3 0x18#8 rfl hp, encodeBytesField_lt128 4 0x22#8 rfl hct,
      encodeBytesField_lt128 5 0x2a#8 rfl hpq, encodeBytesField_lt128 6 0x32#8 rfl had]
  list_solve

theorem bug13WireBody_canonical : Bug13CanonicalInput bug13WireBody := by
  have hrk_len : (⟨bug13SpkPubFast⟩ : PublicKey).serialize.length = 33 := by
    simp [PublicKey.serialize]
  have hrk_des : PublicKey.deserialize (⟨bug13SpkPubFast⟩ : PublicKey).serialize =
      .ok ⟨bug13SpkPubFast⟩ := by
    unfold PublicKey.serialize PublicKey.deserialize
    simp only [CryptoGames.LibsignalSession.djbType, ne_eq, not_true_eq_false, ↓reduceIte]; rfl
  have hct_len : bug13Ctext.length = 16 := by
    dsimp only [bug13Ctext, CryptoGames.LibsignalSession.aesCbcEncrypt,
      BugInjection.Proofs.Computational.Tier1b.Bug13Witness.bug13Plaintext]
    have h2 := ((CryptoGames.CBC.cbcPkcs7EncryptOnly CryptoVerification.SignalSession.realCrypto.E 1).enc
      (bug13Mk.cipherKey, bug13Mk.iv) ⟨[0x42#8], rfl⟩).toList_length
    rw [List.length_flatMap]
    cases hxs : ((CryptoGames.CBC.cbcPkcs7EncryptOnly CryptoVerification.SignalSession.realCrypto.E 1).enc
        (bug13Mk.cipherKey, bug13Mk.iv) ⟨[0x42#8], rfl⟩).toList with
    | nil => rw [hxs] at h2; cases h2
    | cons a tl =>
      rw [hxs] at h2
      cases tl with
      | nil => simp [CryptoGames.CBC.blockToBytesLE]
      | cons _ _ => simp [CryptoGames.CBC.nBlocks] at h2
  have haddrs : bug13Addrs = some bug13AddrsLit := by
    unfold bug13Addrs CryptoVerification.E2E.serializedPartyAddresses
    have hA : CryptoVerification.LibsignalTripleRatchetRepr.utf8
        (CryptoVerification.E2E.partyAddressName .A) =
        Arm64.Process.bytesOfString (CryptoVerification.SignalSession.partyAddress .A).name :=
      LibsignalBinary.Proofs.Cli.AddressParamDefs.utf8_validCliName
        (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair
          LibsignalBinary.Proofs.Cli.AddressParamDefs.validAddressPair_partyAddress .A)
    have hB : CryptoVerification.LibsignalTripleRatchetRepr.utf8
        (CryptoVerification.E2E.partyAddressName .B) =
        Arm64.Process.bytesOfString (CryptoVerification.SignalSession.partyAddress .B).name :=
      LibsignalBinary.Proofs.Cli.AddressParamDefs.utf8_validCliName
        (LibsignalBinary.Proofs.Cli.MainBridge2.validCliAddress_of_pair
          LibsignalBinary.Proofs.Cli.AddressParamDefs.validAddressPair_partyAddress .B)
    rw [hA, hB]
    unfold CryptoVerification.LibsignalTripleRatchetRepr.serviceIdParse
    rw [CryptoVerification.LibsignalTripleRatchetRepr.pniPrefix_word]; decide
  set macBs := computeMac CryptoVerification.SignalSession.realCrypto.F
    ⟨⟨bug13IdBPubFast⟩⟩ ⟨⟨bug13IdAPubFast⟩⟩ bug13Mk.macKey
    (0x44#8 :: protoSignalCodec.encode
      { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize,
        counter := some 0#32, previousCounter := some 0#32,
        ciphertext := some bug13Ctext, pqRatchet := some bug13PqMsg, addresses := bug13Addrs })
  refine ⟨0x4f#8, 0#8, 0#8, (⟨bug13SpkPubFast⟩ : PublicKey).serialize,
    bug13Ctext, bug13PqMsg, bug13AddrsLit, macBs, ⟨bug13SpkPubFast⟩,
    by decide, by decide, by decide, by decide, by omega, by omega,
    by rw [hct_len]; decide, by rw [hct_len]; decide,
    by decide, by decide, by decide, by decide,
    hrk_des, CryptoGames.LibsignalSM.Proofs.Correctness.computeMac_length _ _ _ _ _, ?_⟩
  change 0x4f#8 :: (protoSignalCodec.encode
    { ratchetKey := some (⟨bug13SpkPubFast⟩ : PublicKey).serialize,
      counter := some ((0#8 : BitVec 8).zeroExtend 32),
      previousCounter := some ((0#8 : BitVec 8).zeroExtend 32),
      ciphertext := some bug13Ctext, pqRatchet := some bug13PqMsg,
      addresses := bug13Addrs } ++ macBs) = _
  rw [haddrs, protoSignalCodec_encode_canon (by decide) (by decide) (by omega)
    (by rw [hct_len]; decide) (by decide) (by decide)]

/-! ## 2. Shared Arithmetic, Register, & Spatial Combinators -/

private theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by bv_omega

@[local simp] private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b :=
  AtomSep.readSlice_zero_full (by simp)

private theorem bv64_add_bound {p : BitVec 64} {off n cap : Nat}
    (hp : p.toNat + cap ≤ 2 ^ 64) (hcap : cap < 2 ^ 64) (h : off + n ≤ cap) :
    (p + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  have := Nat.mod_le (p.toNat + off) (2 ^ 64); omega

private theorem cap_cmn1_ne_true {c : Nat} (hc : c < 2 ^ 63) :
    (BitVec.ofNat 64 c + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; bv_omega

private theorem cap_cmn2_ne_true {c : Nat} (hc : c < 2 ^ 63) :
    (BitVec.ofNat 64 c + 2#64 == 0#64) = false := by
  rw [Bool.eq_false_iff, ne_eq, beq_iff_eq]; bv_omega

private theorem ofNat64_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by bv_omega

private theorem nat_xor_pow_sub_one : ∀ (k n : Nat), n < 2 ^ k → n ^^^ (2 ^ k - 1) = 2 ^ k - 1 - n
  | 0, n, hn => by
    have h0 : n = 0 := by omega
    subst h0; rfl
  | k + 1, n, hn => by
    have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
    have hdiv : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at hn; omega
    have ih := nat_xor_pow_sub_one k (n / 2) hdiv
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero,
          show (2 ^ (k + 1) - 1) % 2 = 1 by rw [hpow]; omega]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · simp [hm, show (2 ^ (k + 1) - 1 - n) % 2 = 1 by rw [hpow]; omega]
      · simp [hm, show (2 ^ (k + 1) - 1 - n) % 2 = 0 by rw [hpow]; omega]
    | succ j =>
      rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
          show (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 by rw [hpow]; omega,
          show (2 ^ (k + 1) - 1 - n) / 2 = 2 ^ k - 1 - n / 2 by rw [hpow]; omega,
          ← Nat.testBit_xor, ih]

private theorem xor_max_isize_ge {initLen encLen cap : Nat}
    (hfit : initLen + encLen ≤ cap) (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 encLen ≤ BitVec.ofNat 64 initLen ^^^ 0x7fffffffffffffff#64 := by
  have h1 : (BitVec.ofNat 64 initLen ^^^ 0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 - initLen := by
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide]
    exact nat_xor_pow_sub_one 63 initLen (by omega)
  rw [BitVec.le_def, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

private theorem zeroExtend64_trunc32_zeroExtend64 (x : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 x)) =
      BitVec.zeroExtend 64 x := by bv_omega

private theorem simdCsEq_step' {r0 r1 r1' r2 : MachineRegs}
    (h1 : SimdCsEq r0 r1) (h2 : CalleeSavedPreserved r1' r2)
    (h8 : r1'.simd.v8 = r1.simd.v8 := by rfl) (h9 : r1'.simd.v9 = r1.simd.v9 := by rfl)
    (h10 : r1'.simd.v10 = r1.simd.v10 := by rfl) (h11 : r1'.simd.v11 = r1.simd.v11 := by rfl)
    (h12 : r1'.simd.v12 = r1.simd.v12 := by rfl) (h13 : r1'.simd.v13 = r1.simd.v13 := by rfl)
    (h14 : r1'.simd.v14 = r1.simd.v14 := by rfl) (h15 : r1'.simd.v15 = r1.simd.v15 := by rfl) :
    SimdCsEq r0 r2 := by
  obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, d9, d10, d11, d12, d13, d14, d15⟩ := h2
  exact ⟨by rw [d8, h8, e8], by rw [d9, h9, e9], by rw [d10, h10, e10], by rw [d11, h11, e11],
         by rw [d12, h12, e12], by rw [d13, h13, e13], by rw [d14, h14, e14], by rw [d15, h15, e15]⟩

private theorem simd9To15_refl (rb : MachineRegs) :
    LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem simd9To15_step {r0 r1 r1' r2 : MachineRegs}
    (h1 : LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq r0 r1)
    (h2 : CalleeSavedPreserved r1' r2)
    (h9 : r1'.simd.v9 = r1.simd.v9 := by rfl) (h10 : r1'.simd.v10 = r1.simd.v10 := by rfl)
    (h11 : r1'.simd.v11 = r1.simd.v11 := by rfl) (h12 : r1'.simd.v12 = r1.simd.v12 := by rfl)
    (h13 : r1'.simd.v13 = r1.simd.v13 := by rfl) (h14 : r1'.simd.v14 = r1.simd.v14 := by rfl)
    (h15 : r1'.simd.v15 = r1.simd.v15 := by rfl) :
    LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq r0 r2 := by
  obtain ⟨e9, e10, e11, e12, e13, e14, e15⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, d9, d10, d11, d12, d13, d14, d15⟩ := h2
  exact ⟨by rw [d9, h9, e9], by rw [d10, h10, e10], by rw [d11, h11, e11],
         by rw [d12, h12, e12], by rw [d13, h13, e13], by rw [d14, h14, e14],
         by rw [d15, h15, e15]⟩

private theorem simd_v8_trunc64_of_cs {r1 r2 : MachineRegs}
    (hcs : CalleeSavedPreserved r1 r2) (hv8 : r1.simd.v8.truncate 64 = 1#64) :
    r2.simd.v8.truncate 64 = 1#64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, _⟩ := hcs; rw [d8, hv8]

private theorem simd_v8_trunc64_step {r1 r1' r2 : MachineRegs}
    (hv8 : r1.simd.v8.truncate 64 = 1#64) (hcs : CalleeSavedPreserved r1' r2)
    (heq : r1'.simd.v8 = r1.simd.v8 := by rfl) :
    r2.simd.v8.truncate 64 = 1#64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d8, _⟩ := hcs; rw [d8, heq, hv8]

private theorem elim_pure6 {P1 P2 P3 P4 P5 P6 : Prop} {A1 A2 A3 A4 A5 A6 R : SepProp}
    (h : P1 → P2 → P3 → P4 → P5 → P6 → (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6) ⊢ R) :
    ((⌜P1⌝ ∗ A1) ∗ (⌜P2⌝ ∗ A2) ∗ (⌜P3⌝ ∗ A3) ∗ (⌜P4⌝ ∗ A4) ∗ (⌜P5⌝ ∗ A5) ∗ (⌜P6⌝ ∗ A6)) ⊢ R := by
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜P1⌝ ∗ ⌜P2⌝ ∗ ⌜P3⌝ ∗ ⌜P4⌝ ∗ ⌜P5⌝ ∗ ⌜P6⌝ ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6)) ?_
  exact pure_sepConj_elim_left fun h1 => pure_sepConj_elim_left fun h2 =>
    pure_sepConj_elim_left fun h3 => pure_sepConj_elim_left fun h4 =>
    pure_sepConj_elim_left fun h5 => pure_sepConj_elim_left fun h6 => h h1 h2 h3 h4 h5 h6

private theorem ptsToU64_pair_split (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  unfold ptsToU64; rw [ptsTo_append (by simp)]; simp only [AtomSep.Pure.leBytes64_length]

private theorem ptsToU32_pair_split (p : BitVec 64) (a b : BitVec 32) :
    ptsTo p .full (leBytes32 a ++ leBytes32 b) =
      (ptsToU32 p .full a ∗ ptsToU32 (p + 4#64) .full b) := by
  unfold ptsToU32; rw [ptsTo_append (by simp)]; simp only [AtomSep.Pure.leBytes32_length]

private theorem peel_byte {p : BitVec 64} {dq : Dfrac} {b : BitVec 8} {rest : List (BitVec 8)}
    (hlen : 1 + rest.length < 2 ^ 64) :
    ptsTo p dq (b :: rest) = (ptsToU8 p dq b ∗ ptsTo (p + 1#64) dq rest) := by
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := [b]) (bs2 := rest) (Nat.le_of_lt hlen)
  unfold ptsToU8
  simpa only [List.singleton_append, List.length_singleton] using h

private theorem peel_prefix {p : BitVec 64} {dq : Dfrac} {xs rest : List (BitVec 8)}
    (hlen : xs.length + rest.length < 2 ^ 64) :
    ptsTo p dq (xs ++ rest) = (ptsTo p dq xs ∗ ptsTo (p + BitVec.ofNat 64 xs.length) dq rest) :=
  ptsTo_append (Nat.le_of_lt hlen)

private theorem bupd_u64_uninit16 (p v : BitVec 64) :
    (ptsToU64 p .full v ∗ ptsToUninit (p + 8#64) 8) ⊢ |==> ptsToUninit p 16 := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full p (leBytes64 v)))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  simp only [AtomSep.Pure.leBytes64_length]
  rw [show (16 : Nat) = 8 + 8 by decide, ptsToUninit_add (by decide)]; exact Entails.rfl

private theorem bupd_u32_uninit8 (p : BitVec 64) (v : BitVec 32) :
    (ptsToU32 p .full v ∗ ptsToUninit (p + 4#64) 4) ⊢ |==> ptsToUninit p 8 := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full p (leBytes32 v)))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  simp only [AtomSep.Pure.leBytes32_length]
  rw [show (8 : Nat) = 4 + 4 by decide, ptsToUninit_add (by decide)]; exact Entails.rfl

private theorem hd8_u32_pair (p : BitVec 64) {w : BitVec 64} (hw : w = 1#64) :
    ptsToU64 p .full w = (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  rw [hw]; unfold ptsToU64
  rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 from rfl]
  exact ptsToU32_pair_split p 1#32 0#32

private theorem leBytes128_word128_len16 {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by list_solve

private theorem leBytes64_word64_len8 {bs : List (BitVec 8)} (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by list_solve

private theorem leBytes32_word32_len4 {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by list_solve

private theorem leBytes16_word16_len2 {bs : List (BitVec 8)} (h : bs.length = 2) :
    leBytes16 (word16OfBytesLE bs 0) = bs := by list_solve

private theorem leBytes64_word64_len16_0 {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes64 (word64OfBytesLE bs 0) = bs.take 8 := by list_solve

private theorem leBytes64_word64_len16_8 {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes64 (word64OfBytesLE bs 8) = bs.drop 8 := by list_solve

private theorem readSlice_eq_drop_take (bs : List (BitVec 8)) (off len : Nat)
    (_ : off + len ≤ bs.length) :
    AtomSep.Pure.readSlice bs off len = (bs.drop off).take len := by
  unfold AtomSep.Pure.readSlice
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp [List.getElem_drop, List.getElem_take]

private theorem pk_getD_eq_drop_take1 {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    [bs.getD i 0#8] = (bs.drop i).take 1 := by
  apply List.ext_getElem (by simp; omega)
  intro j hj1 hj2
  have hj0 : j = 0 := by simp at hj1; omega
  subst hj0; simp [List.getD, hi]

private theorem drop_take_take_eq {bs : List (BitVec 8)} {a b k : Nat} (h : a + b ≤ k) :
    ((bs.take k).drop a).take b = (bs.drop a).take b := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem readSlice_pk40 {pkBs pkPad7 spePad8 : List (BitVec 8)}
    (hpk32 : pkBs.length = 32) {off len : Nat} (h : off + len ≤ 25) :
    AtomSep.Pure.readSlice (pkBs.drop 7 ++ pkPad7 ++ spePad8) off len =
      (pkBs.drop (7 + off)).take len := by
  rw [List.append_assoc, AtomSep.readSlice_append_left_of_le (by simp [hpk32]) h,
      readSlice_eq_drop_take _ _ _ (by simp [hpk32]; omega), List.drop_drop]

private theorem varintLen_lt128 {n : Nat} (hn : n < 128) :
    varintLen (BitVec.ofNat 64 n) = 1 := by
  rw [varintLen_eq_encodeVarint_length]
  have hlt : BitVec.ofNat 64 n < 0x80#64 := by bv_omega
  unfold CryptoVerification.LibsignalSpqrV1.encodeVarint
    CryptoVerification.LibsignalSpqrV1.encode_varint
    CryptoVerification.LibsignalSpqrV1.MAX_VARINT_BYTES_LEN
    CryptoVerification.LibsignalSpqrV1.encodeVarintLoop
  simp [hlt]

private theorem varintLen_u8_lt128 {b : BitVec 8} (hb : b.toNat < 128) :
    varintLen ((b.zeroExtend 32).zeroExtend 64) = 1 := by
  rw [show (b.zeroExtend 32).zeroExtend 64 = BitVec.ofNat 64 b.toNat by bv_omega]
  exact varintLen_lt128 hb

private theorem pack_rustVec (block : BitVec 64 → Nat → SepProp) (p buf : BitVec 64)
    (cap : Nat) (bs : List (BitVec 8))
    (hp : p.toNat + 24 ≤ 2 ^ 64) (hpos : 0 < bs.length) (hle : bs.length ≤ cap)
    (hc63 : cap < 2 ^ 63) (hnz : buf ≠ 0#64) (hbnd : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
     ptsTo (p + 8#64) .full (leBytes64 buf ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗
     ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
     block buf cap) ⊢ RustVecU8Own block p .full bs := by
  rw [ptsToU64_pair_split]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  refine pure_sepConj_intro_left ⟨hp, hle, hc63, hnz, hbnd⟩ ?_
  simp only [show cap ≠ 0 by omega, ↓reduceIte]; sep_perm

private theorem optVec_empty_pack (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hp : p.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 0#64 ++ leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
     ptsToU64 (p + 16#64) .full 0#64) ⊢ RustVecU8Own block p .full [] := by
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, ptsToU64_pair_split]
  unfold RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  refine pure_sepConj_intro_left ⟨hp, by decide, by decide, by decide, by decide⟩ ?_
  simp only [List.length_nil, ↓reduceIte, sepConj_emp]; sep_perm

private theorem rustVec_unpack (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (bs : List (BitVec 8)) (hpos : 0 < bs.length) :
    RustVecU8Own block p .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
        block bufPtr cap := by
  unfold RustVecU8Own
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr =>
    pure_sepConj_elim_left fun ⟨hp, hle, hc63, hnz, hbnd⟩ => ?_
  simp only [show cap ≠ 0 by omega, ↓reduceIte]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hp, hle, by omega, hc63, hnz, hbnd, by omega⟩ (by sep_perm)

private theorem spe_copy2_pack (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hp48 : p.toNat + 48 ≤ 2 ^ 64) (payload40 : List (BitVec 8)) (hpl : payload40.length = 40) :
    (ptsToU64 p .full (speTagBaseWord + 2#64) ∗ ptsTo (p + 8#64) .full payload40) ⊢
      SignalProtocolErrorValOwn block p .full (.copy 2 payload40) :=
  pure_sepConj_intro_left ⟨hp48, by decide, hpl⟩ Entails.rfl

private theorem vecU8CapOwn_to_rustVec {block : BitVec 64 → Nat → SepProp}
    {vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)} :
    (VecU8CapOwn vecPtr bufPtr cap bs ∗ block bufPtr cap) ⊢
      RustVecU8Own block vecPtr .full bs := by
  unfold VecU8CapOwn RustVecU8Own; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hv, hle, hpos, hc63, hnz, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hv, hle, hc63, hnz, hbnd⟩ ?_
  simp only [show cap ≠ 0 by omega, ↓reduceIte]; sep_perm

private theorem cur_unpack (bpPtr slPtr dataPtr : BitVec 64) {rem tail v : List (BitVec 8)}
    (h : rem = v ++ tail) :
    ProstBufCursorOwn bpPtr slPtr (dataPtr + BitVec.ofNat 64 (rem.length - tail.length)) tail ⊢
      ptsToU64 bpPtr .full slPtr ∗
      ptsToU64 slPtr .full (dataPtr + BitVec.ofNat 64 v.length) ∗
      ptsToU64 (slPtr + 8#64) .full (BitVec.ofNat 64 tail.length) := by
  unfold ProstBufCursorOwn; refine pure_sepConj_elim_left fun _ => ?_
  rw [show rem.length - tail.length = v.length by rw [h, List.length_append]; omega]; sep_perm

private theorem cur_pack (bpPtr slPtr dataPtr : BitVec 64) (rem : List (BitVec 8))
    (hbp : bpPtr.toNat + 8 ≤ 2 ^ 64) (hsl : slPtr.toNat + 16 ≤ 2 ^ 64)
    (hd : dataPtr.toNat + rem.length ≤ 2 ^ 64) :
    (ptsToU64 bpPtr .full slPtr ∗ ptsToU64 slPtr .full dataPtr ∗
     ptsToU64 (slPtr + 8#64) .full (BitVec.ofNat 64 rem.length)) ⊢
      ProstBufCursorOwn bpPtr slPtr dataPtr rem :=
  pure_sepConj_intro_left ⟨hbp, hsl, hd⟩ (by sep_perm)

private theorem peel_val_tag {p : BitVec 64} {dq : Dfrac} {rem v tail rest : List (BitVec 8)}
    {tag : BitVec 8} (h1 : rem = v ++ tail) (h2 : tail = tag :: rest)
    (hlen : rem.length < 2 ^ 64) :
    ptsTo p dq rem =
      (ptsTo p dq v ∗ ptsToU8 (p + BitVec.ofNat 64 v.length) dq tag ∗
       ptsTo (p + BitVec.ofNat 64 (v.length + 1)) dq rest) := by
  have htl : tail.length = 1 + rest.length := by rw [h2, List.length_cons]; omega
  have hl : v.length + tail.length < 2 ^ 64 := by
    rw [h1, List.length_append] at hlen; omega
  rw [h1, peel_prefix hl, h2, peel_byte (by omega),
      show p + BitVec.ofNat 64 v.length + 1#64 = p + BitVec.ofNat 64 (v.length + 1) by bv_omega]

/-! ## 3. Fast-Path Pre-Reserved Contract for `bug13ProtoSmEncodeAtom` -/

/-- Wire header with all 6 fields populated (`some`, non-empty byte slices). -/
@[expose] def bug13WireHdr (rkCap : Nat) (rkBuf : BitVec 64) (rkLen : Nat)
    (ctCap : Nat) (ctBuf : BitVec 64) (ctLen : Nat)
    (pqCap : Nat) (pqBuf : BitVec 64) (pqLen : Nat)
    (adCap : Nat) (adBuf : BitVec 64) (adLen : Nat)
    (ctr prevCtr : BitVec 32) : ProtoWireSignalMessageHdr where
  ratchetKey := some ⟨rkCap, rkBuf, rkLen⟩
  ciphertext := some ⟨ctCap, ctBuf, ctLen⟩
  pqRatchet := some ⟨pqCap, pqBuf, pqLen⟩
  addresses := some ⟨adCap, adBuf, adLen⟩
  counter := some ctr
  previousCounter := some prevCtr

/-- Straight-line pre-reserved `proto::wire::SignalMessage::encode::<Vec<u8>>` specification
when all 6 fields are `some` with non-empty byte slices and `initBs.length + encLen ≤ cap`. -/
@[expose] def bug13ProtoSmEncodeSpec
    (sretPtr msgPtr vecPtr bufPtr : BitVec 64) (dqMsg : Dfrac)
    (rkCap ctCap pqCap adCap : Nat) (rkBuf ctBuf pqBuf adBuf : BitVec 64)
    (dqRk dqCt dqPq dqAd : Dfrac) (rkBs ctBs pqBs adBs : List (BitVec 8))
    (ctr prevCtr : BitVec 32) (cap : Nat) (initBs : List (BitVec 8)) : AbiSpec :=
  let hdr := bug13WireHdr rkCap rkBuf rkBs.length ctCap ctBuf ctBs.length
    pqCap pqBuf pqBs.length adCap adBuf adBs.length ctr prevCtr
  let pm : ProtoSignalMessage :=
    { ratchetKey := some rkBs, counter := some ctr, previousCounter := some prevCtr,
      ciphertext := some ctBs, pqRatchet := some pqBs, addresses := some adBs }
  { stackNeed := 128
    pre := fun rb =>
      ⌜rb.x0 = sretPtr ∧ rb.x1 = msgPtr ∧ rb.x2 = vecPtr ∧
        sretPtr.toNat + 8 ≤ 2 ^ 64 ∧
        0 < rkBs.length ∧ rkBs.length < 2 ^ 63 ∧ rkBuf.toNat + rkBs.length ≤ 2 ^ 64 ∧
        0 < ctBs.length ∧ ctBs.length < 2 ^ 63 ∧ ctBuf.toNat + ctBs.length ≤ 2 ^ 64 ∧
        0 < pqBs.length ∧ pqBs.length < 2 ^ 63 ∧ pqBuf.toNat + pqBs.length ≤ 2 ^ 64 ∧
        0 < adBs.length ∧ adBs.length < 2 ^ 63 ∧ adBuf.toNat + adBs.length ≤ 2 ^ 64 ∧
        initBs.length + protoWireSignalMessageEncodedLen hdr ≤ cap⌝ ∗
      ptsToUninit sretPtr 8 ∗ ProtoWireSignalMessageAt msgPtr dqMsg hdr ∗
      ptsTo rkBuf dqRk rkBs ∗ ptsTo ctBuf dqCt ctBs ∗
      ptsTo pqBuf dqPq pqBs ∗ ptsTo adBuf dqAd adBs ∗
      VecU8CapOwn vecPtr bufPtr cap initBs
    post := fun _ _ =>
      ptsToU64 sretPtr .full 0#64 ∗ ProtoWireSignalMessageAt msgPtr dqMsg hdr ∗
      ptsTo rkBuf dqRk rkBs ∗ ptsTo ctBuf dqCt ctBs ∗
      ptsTo pqBuf dqPq pqBs ∗ ptsTo adBuf dqAd adBs ∗
      VecU8CapOwn vecPtr bufPtr cap (initBs ++ protoSignalCodec.encode pm) }

#derive_abi_frames bug13ProtoSmEncodeSpec

attribute [local simp] bug13ProtoSmEncodeSpec_frameX16 bug13ProtoSmEncodeSpec_frameX30

private theorem protoSignalCodec_encode_6fields
    (rkBs ctBs pqBs adBs : List (BitVec 8)) (ctr prevCtr : BitVec 32) :
    protoSignalCodec.encode
      { ratchetKey := some rkBs, counter := some ctr, previousCounter := some prevCtr,
        ciphertext := some ctBs, pqRatchet := some pqBs, addresses := some adBs } =
      ([0x0a#8] ++ encodeVarint (BitVec.ofNat 64 rkBs.length) ++ rkBs) ++
      ([0x10#8] ++ encodeVarint (ctr.zeroExtend 64)) ++
      ([0x18#8] ++ encodeVarint (prevCtr.zeroExtend 64)) ++
      ([0x22#8] ++ encodeVarint (BitVec.ofNat 64 ctBs.length) ++ ctBs) ++
      ([0x2a#8] ++ encodeVarint (BitVec.ofNat 64 pqBs.length) ++ pqBs) ++
      ([0x32#8] ++ encodeVarint (BitVec.ofNat 64 adBs.length) ++ adBs) := by
  unfold protoSignalCodec CryptoVerification.LibsignalProtoCodec.encode; dsimp only
  rw [encodeBytesField_eq_spqr (tag := 1) (tagByte := 0x0a#8) rfl rkBs,
      encodeUint32Field_eq_spqr (tag := 2) (tagByte := 0x10#8) rfl ctr,
      encodeUint32Field_eq_spqr (tag := 3) (tagByte := 0x18#8) rfl prevCtr,
      encodeBytesField_eq_spqr (tag := 4) (tagByte := 0x22#8) rfl ctBs,
      encodeBytesField_eq_spqr (tag := 5) (tagByte := 0x2a#8) rfl pqBs,
      encodeBytesField_eq_spqr (tag := 6) (tagByte := 0x32#8) rfl adBs]

private theorem msgHdr_open (msgPtr : BitVec 64) (dqMsg : Dfrac)
    (rkCap ctCap pqCap adCap : Nat) (rkBuf ctBuf pqBuf adBuf : BitVec 64)
    (rkLen ctLen pqLen adLen : Nat) (ctr prevCtr : BitVec 32) :
    ProtoWireSignalMessageAt msgPtr dqMsg
      (bug13WireHdr rkCap rkBuf rkLen ctCap ctBuf ctLen pqCap pqBuf pqLen adCap adBuf adLen
        ctr prevCtr) ⊢
      ptsToU64 msgPtr dqMsg (BitVec.ofNat 64 rkCap) ∗
      ptsToU64 (msgPtr + 8#64) dqMsg rkBuf ∗
      ptsToU64 (msgPtr + 16#64) dqMsg (BitVec.ofNat 64 rkLen) ∗
      ptsToU64 (msgPtr + 0x18#64) dqMsg (BitVec.ofNat 64 ctCap) ∗
      ptsToU64 (msgPtr + 0x20#64) dqMsg ctBuf ∗
      ptsToU64 (msgPtr + 0x28#64) dqMsg (BitVec.ofNat 64 ctLen) ∗
      ptsToU64 (msgPtr + 0x30#64) dqMsg (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (msgPtr + 0x38#64) dqMsg pqBuf ∗
      ptsToU64 (msgPtr + 0x40#64) dqMsg (BitVec.ofNat 64 pqLen) ∗
      ptsToU64 (msgPtr + 0x48#64) dqMsg (BitVec.ofNat 64 adCap) ∗
      ptsToU64 (msgPtr + 0x50#64) dqMsg adBuf ∗
      ptsToU64 (msgPtr + 0x58#64) dqMsg (BitVec.ofNat 64 adLen) ∗
      ptsToU32 (msgPtr + 0x60#64) dqMsg 1#32 ∗ ptsToU32 (msgPtr + 0x64#64) dqMsg ctr ∗
      ptsToU32 (msgPtr + 0x68#64) dqMsg 1#32 ∗ ptsToU32 (msgPtr + 0x6c#64) dqMsg prevCtr := by
  unfold ProtoWireSignalMessageAt OptWireVecSlotAt OptU32WordAt bug13WireHdr
  dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact pure_sepConj_elim_left fun _ => elim_pure6 fun _ _ _ _ _ _ => by sep_perm

private theorem msgHdr_close (msgPtr : BitVec 64) (dqMsg : Dfrac)
    (rkCap ctCap pqCap adCap : Nat) (rkBuf ctBuf pqBuf adBuf : BitVec 64)
    (rkLen ctLen pqLen adLen : Nat) (ctr prevCtr : BitVec 32)
    (hmsgBnd : msgPtr.toNat + 0x70 ≤ 2 ^ 64)
    (hrkC : rkCap < 2 ^ 63) (hrkL : rkLen < 2 ^ 63)
    (hctC : ctCap < 2 ^ 63) (hctL : ctLen < 2 ^ 63)
    (hpqC : pqCap < 2 ^ 63) (hpqL : pqLen < 2 ^ 63)
    (hadC : adCap < 2 ^ 63) (hadL : adLen < 2 ^ 63) :
    (ptsToU64 msgPtr dqMsg (BitVec.ofNat 64 rkCap) ∗
     ptsToU64 (msgPtr + 8#64) dqMsg rkBuf ∗
     ptsToU64 (msgPtr + 16#64) dqMsg (BitVec.ofNat 64 rkLen) ∗
     ptsToU64 (msgPtr + 0x18#64) dqMsg (BitVec.ofNat 64 ctCap) ∗
     ptsToU64 (msgPtr + 0x20#64) dqMsg ctBuf ∗
     ptsToU64 (msgPtr + 0x28#64) dqMsg (BitVec.ofNat 64 ctLen) ∗
     ptsToU64 (msgPtr + 0x30#64) dqMsg (BitVec.ofNat 64 pqCap) ∗
     ptsToU64 (msgPtr + 0x38#64) dqMsg pqBuf ∗
     ptsToU64 (msgPtr + 0x40#64) dqMsg (BitVec.ofNat 64 pqLen) ∗
     ptsToU64 (msgPtr + 0x48#64) dqMsg (BitVec.ofNat 64 adCap) ∗
     ptsToU64 (msgPtr + 0x50#64) dqMsg adBuf ∗
     ptsToU64 (msgPtr + 0x58#64) dqMsg (BitVec.ofNat 64 adLen) ∗
     ptsToU32 (msgPtr + 0x60#64) dqMsg 1#32 ∗ ptsToU32 (msgPtr + 0x64#64) dqMsg ctr ∗
     ptsToU32 (msgPtr + 0x68#64) dqMsg 1#32 ∗ ptsToU32 (msgPtr + 0x6c#64) dqMsg prevCtr) ⊢
      ProtoWireSignalMessageAt msgPtr dqMsg
        (bug13WireHdr rkCap rkBuf rkLen ctCap ctBuf ctLen pqCap pqBuf pqLen adCap adBuf adLen
          ctr prevCtr) := by
  unfold ProtoWireSignalMessageAt OptWireVecSlotAt OptU32WordAt bug13WireHdr
  dsimp only; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine pure_sepConj_intro_left hmsgBnd ?_
  refine Entails.trans (by sep_perm)
    (sepConj_mono (pure_sepConj_intro_left ⟨by omega, hrkC, hrkL⟩ Entails.rfl)
      (sepConj_mono (pure_sepConj_intro_left ⟨by bv_omega, hctC, hctL⟩ Entails.rfl)
        (sepConj_mono (pure_sepConj_intro_left ⟨by bv_omega, hpqC, hpqL⟩ Entails.rfl)
          (sepConj_mono (pure_sepConj_intro_left ⟨by bv_omega, hadC, hadL⟩ Entails.rfl)
            (sepConj_mono (pure_sepConj_intro_left (by bv_omega) Entails.rfl)
              (pure_sepConj_intro_left (by bv_omega) Entails.rfl))))))

local macro "step_enc_u32"
    vecP:term "," bufP:term "," cap:term "," cur:term "," val:term ","
    tagLit:term "," tagByte:term "," hvarint:term "," hsimd:ident ","
    hvecBnd:term "," hcap63:term "," hcap64:term "," hbufNe:term "," hbufBnd:term ","
    nextId:ident : tactic => do
  let hcsId := Lean.mkIdent `hcs
  `(tactic| (
    sep_rw [vecU8CapOwn_open_push1 $vecP $bufP $cap $cur (by omega)]
    sym_open_inv as ⟨_, _, _, _⟩
    sym_steps
    sym_branch h_eq
    · exfalso; have := cap_ne_len_of_lt (len := ($cur).length) (cap := $cap) (by omega) $hcap64
      simp [h_eq] at this
    sym_steps
    rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 ($tagLit : BitVec 64))) =
          $tagByte from rfl, bv64_add_ofNat ($cur).length 1]
    try rw [zeroExtend64_trunc32_zeroExtend64]
    sep_rw [vecU8CapOwn_close_push1 $vecP $bufP $cap $cur $tagByte $hvecBnd (by omega)
      $hcap63 $hbufNe $hbufBnd]
    have _ : ($cur).length + 1 + (encodeVarint (($val).zeroExtend 64)).length ≤ $cap := by
      have := spqrProto_encodeVarint_length (($val).zeroExtend 64); omega
    sym_call ($hvarint (($val).zeroExtend 64) $vecP $bufP $cap ($cur ++ [$tagByte]))
    have $hsimd := simdCsEq_step' $hsimd $hcsId
    let $nextId := ($cur ++ [$tagByte]) ++ encodeVarint (($val).zeroExtend 64)))

local macro "step_enc_bytes"
    vecP:term "," bufP:term "," cap:term "," cur:term "," fBs:term "," fBuf:term ","
    dqF:term "," tagLit:term "," tagByte:term "," hC63:term "," hFPos:term ","
    hFBnd:term "," hvarint:term "," hmemcpy:term "," hsimd:ident ","
    hvecBnd:term "," hcap63:term "," hcap64:term ","
    hbufNe:term "," hbufBnd:term "," hremFit:term "," midId:ident "," nextId:ident : tactic => do
  let hcsId := Lean.mkIdent `hcs
  `(tactic| (
    sep_rw [vecU8CapOwn_open_push1 $vecP $bufP $cap $cur (by omega)]
    sym_open_inv as ⟨_, _, _, _⟩
    sym_steps
    sym_branch h_none
    · exfalso; rw [cap_cmn1_ne_true $hC63] at h_none; cases h_none
    sym_steps
    sym_branch h_eq
    · exfalso
      have := cap_ne_len_of_lt (len := ($cur).length) (cap := $cap) (by omega) $hcap64
      simp [h_eq] at this
    sym_steps
    rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 ($tagLit : BitVec 64))) =
          $tagByte from rfl, bv64_add_ofNat ($cur).length 1]
    sep_rw [vecU8CapOwn_close_push1 $vecP $bufP $cap $cur $tagByte $hvecBnd (by omega)
      $hcap63 $hbufNe $hbufBnd]
    have h_vfit : ($cur).length + 1 + (encodeVarint (BitVec.ofNat 64 ($fBs).length)).length ≤ $cap := by
      have := spqrProto_encodeVarint_length (BitVec.ofNat 64 ($fBs).length); omega
    sym_call ($hvarint (BitVec.ofNat 64 ($fBs).length) $vecP $bufP $cap ($cur ++ [$tagByte]))
    have $hsimd := simdCsEq_step' $hsimd $hcsId
    let $midId := ($cur ++ [$tagByte]) ++ encodeVarint (BitVec.ofNat 64 ($fBs).length)
    have h_mid : ($midId).length + ($fBs).length ≤ $cap := by
      simp only [$midId:term, List.length_append, List.length_singleton]; omega
    sep_rw [vecU8CapOwn_open_copy $vecP $bufP $cap ($fBs).length $midId h_mid]
    sym_open_inv as ⟨_, _, _, _⟩
    sym_steps
    try simp only [readSlice_zero_leBytes64_pair, AtomSep.word64OfBytesLE_append_leBytes64_zero,
      AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.Pure.word64OfBytesLE_leBytes64]
    sym_branch h_hi
    · exfalso
      try simp only [decide_eq_true_eq] at h_hi
      exact cap_sub_len_not_lt (used := ($midId).length) (n := ($fBs).length) (cap := $cap)
        h_mid $hcap64 (by simpa [$midId:term] using h_hi)
    sym_branch h_z
    · exfalso; exact ofNat64_ne_zero $hFPos (by omega) (beq_iff_eq.mp h_z)
    sym_steps
    have h_dst : ($bufP + BitVec.ofNat 64 ($midId).length).toNat +
        (BitVec.ofNat 64 ($fBs).length).toNat ≤ 2 ^ 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact bv64_add_bound $hbufBnd (by omega) h_mid
    have h_src : ($fBuf).toNat + (BitVec.ofNat 64 ($fBs).length).toNat ≤ 2 ^ 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact $hFBnd
    sym_call ($hmemcpy $dqF $fBs)
    sym_open_inv as ⟨_⟩
    have $hsimd := simdCsEq_step' $hsimd $hcsId
    let $nextId := $midId ++ $fBs
    have _ := $hremFit))

private theorem bug13_proto_sm_encode_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr msgPtr vecPtr bufPtr : BitVec 64) (dqMsg : Dfrac)
    (rkCap ctCap pqCap adCap : Nat) (rkBuf ctBuf pqBuf adBuf : BitVec 64)
    (dqRk dqCt dqPq dqAd : Dfrac) (rkBs ctBs pqBs adBs curBs : List (BitVec 8))
    (ctr prevCtr : BitVec 32) (cap : Nat) (rb0 rb3 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded bug13ProtoSmEncodeAtom pl)
    (hno_ven : ∀ off, pl.veneerAt bug13ProtoSmEncodeAtom.id off = none)
    (hvarint : ∀ val vPtr bPtr c bs,
      AbiCallOk onExit (pl.atomAddr mutEncodeVarintAtomId) ctx
        (prostEncodeVarintCapSpec val vPtr bPtr c bs))
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ 128 ≤ rb0.sp.toNat)
    (hsp3 : rb3.sp = rb0.sp - 64#64)
    (hx19 : rb3.x19 = sretPtr) (hx20 : rb3.x20 = vecPtr) (hx21 : rb3.x21 = msgPtr)
    (hx25 : rb3.x25 = rb0.x25) (hx26 : rb3.x26 = rb0.x26)
    (hx27 : rb3.x27 = rb0.x27) (hx28 : rb3.x28 = rb0.x28)
    (hsimd : SimdCsEq rb0 rb3)
    (hmsgBnd : msgPtr.toNat + 0x70 ≤ 2 ^ 64) (hvecBnd : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hcapPos : 0 < cap) (hcap63 : cap < 2 ^ 63) (hbufNe : bufPtr ≠ 0#64)
    (hbufBnd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hrkC63 : rkCap < 2 ^ 63) (hrk63 : rkBs.length < 2 ^ 63)
    (hctPos : 0 < ctBs.length) (hctC63 : ctCap < 2 ^ 63) (hct63 : ctBs.length < 2 ^ 63)
    (hctBnd : ctBuf.toNat + ctBs.length ≤ 2 ^ 64)
    (hpqPos : 0 < pqBs.length) (hpqC63 : pqCap < 2 ^ 63) (hpq63 : pqBs.length < 2 ^ 63)
    (hpqBnd : pqBuf.toNat + pqBs.length ≤ 2 ^ 64)
    (hadPos : 0 < adBs.length) (hadC63 : adCap < 2 ^ 63) (had63 : adBs.length < 2 ^ 63)
    (hadBnd : adBuf.toNat + adBs.length ≤ 2 ^ 64)
    (htailFit : curBs.length +
      (1 + varintLen (BitVec.ofNat 64 ctBs.length) + ctBs.length) +
      (1 + varintLen (BitVec.ofNat 64 pqBs.length) + pqBs.length) +
      (1 + varintLen (BitVec.ofNat 64 adBs.length) + adBs.length) ≤ cap) :
    let hdr := bug13WireHdr rkCap rkBuf rkBs.length ctCap ctBuf ctBs.length
      pqCap pqBuf pqBs.length adCap adBuf adBs.length ctr prevCtr
    let tailBs :=
      ([0x22#8] ++ encodeVarint (BitVec.ofNat 64 ctBs.length) ++ ctBs) ++
      ([0x2a#8] ++ encodeVarint (BitVec.ofNat 64 pqBs.length) ++ pqBs) ++
      ([0x32#8] ++ encodeVarint (BitVec.ofNat 64 adBs.length) ++ adBs)
    Reaches onExit (pl.atomAddr bug13ProtoSmEncodeAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow (rb0.sp - 64#64) 64 ∗
       ptsTo (rb0.sp - 64#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       ptsToUninit sretPtr 8 ∗
       ptsToU64 msgPtr dqMsg (BitVec.ofNat 64 rkCap) ∗
       ptsToU64 (msgPtr + 8#64) dqMsg rkBuf ∗
       ptsToU64 (msgPtr + 16#64) dqMsg (BitVec.ofNat 64 rkBs.length) ∗
       ptsToU64 (msgPtr + 0x18#64) dqMsg (BitVec.ofNat 64 ctCap) ∗
       ptsToU64 (msgPtr + 0x20#64) dqMsg ctBuf ∗
       ptsToU64 (msgPtr + 0x28#64) dqMsg (BitVec.ofNat 64 ctBs.length) ∗
       ptsToU64 (msgPtr + 0x30#64) dqMsg (BitVec.ofNat 64 pqCap) ∗
       ptsToU64 (msgPtr + 0x38#64) dqMsg pqBuf ∗
       ptsToU64 (msgPtr + 0x40#64) dqMsg (BitVec.ofNat 64 pqBs.length) ∗
       ptsToU64 (msgPtr + 0x48#64) dqMsg (BitVec.ofNat 64 adCap) ∗
       ptsToU64 (msgPtr + 0x50#64) dqMsg adBuf ∗
       ptsToU64 (msgPtr + 0x58#64) dqMsg (BitVec.ofNat 64 adBs.length) ∗
       ptsToU32 (msgPtr + 0x60#64) dqMsg 1#32 ∗ ptsToU32 (msgPtr + 0x64#64) dqMsg ctr ∗
       ptsToU32 (msgPtr + 0x68#64) dqMsg 1#32 ∗ ptsToU32 (msgPtr + 0x6c#64) dqMsg prevCtr ∗
       ptsTo rkBuf dqRk rkBs ∗ ptsTo ctBuf dqCt ctBs ∗
       ptsTo pqBuf dqPq pqBs ∗ ptsTo adBuf dqAd adBs ∗
       VecU8CapOwn vecPtr bufPtr cap curBs)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 128 ∗
        ptsToU64 sretPtr .full 0#64 ∗ ProtoWireSignalMessageAt msgPtr dqMsg hdr ∗
        ptsTo rkBuf dqRk rkBs ∗ ptsTo ctBuf dqCt ctBs ∗
        ptsTo pqBuf dqPq pqBs ∗ ptsTo adBuf dqAd adBs ∗
        VecU8CapOwn vecPtr bufPtr cap (curBs ++ tailBs)) := by
  intro hdr tailBs
  have hsp64 : 64 ≤ rb0.sp.toNat := by omega
  have hcap64 : cap < 2 ^ 64 := by omega
  have hrb3 : rb3 = { rb3 with
      x19 := sretPtr, x20 := vecPtr, x21 := msgPtr,
      x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
      sp := rb0.sp - 64#64 } := by
    cases rb3; dsimp only at hx19 hx20 hx21 hx25 hx26 hx27 hx28 hsp3
    rw [hx19, hx20, hx21, hx25, hx26, hx27, hx28, hsp3]
  rw [hrb3] at hsimd ⊢
  have hv4 := spqrProto_encodeVarint_length (BitVec.ofNat 64 ctBs.length)
  have hv5 := spqrProto_encodeVarint_length (BitVec.ofNat 64 pqBs.length)
  have hv6 := spqrProto_encodeVarint_length (BitVec.ofNat 64 adBs.length)
  have hven194 := hno_ven 0x194; have hven1C0 := hno_ven 0x1c0
  have hven208 := hno_ven 0x208; have hven234 := hno_ven 0x234
  have hven27C := hno_ven 0x27c; have hven2A8 := hno_ven 0x2a8
  -- Field 4 (`0x158..0x1cc`, `0x22`), Field 5 (`0x1cc..0x240`, `0x2a`), Field 6 (`0x240..ret`, `0x32`).
  step_enc_bytes vecPtr, bufPtr, cap, curBs, ctBs, ctBuf, dqCt, 34#64, 0x22#8,
    hctC63, hctPos, hctBnd, hvarint, hmemcpy, hsimd,
    hvecBnd, hcap63, hcap64, hbufNe, hbufBnd, htailFit, b4a, b4
  sym_steps to 0x1cc
  rw [bv64_add_ofNat]
  sep_rw [vecU8CapOwn_close_copy vecPtr bufPtr cap b4a ctBs hvecBnd (by simp [b4a]; omega) hcapPos hcap63 hbufNe hbufBnd]
  have hb4_len : b4.length = curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 ctBs.length)).length + ctBs.length := by
    simp [b4, b4a]; omega
  step_enc_bytes vecPtr, bufPtr, cap, b4, pqBs, pqBuf, dqPq, 42#64, 0x2a#8,
    hpqC63, hpqPos, hpqBnd, hvarint, hmemcpy, hsimd,
    hvecBnd, hcap63, hcap64, hbufNe, hbufBnd, htailFit, b5a, b5
  sym_steps to 0x240
  rw [bv64_add_ofNat]
  sep_rw [vecU8CapOwn_close_copy vecPtr bufPtr cap b5a pqBs hvecBnd (by simp [b5a]; omega) hcapPos hcap63 hbufNe hbufBnd]
  have hb5_len : b5.length = b4.length + 1 + (encodeVarint (BitVec.ofNat 64 pqBs.length)).length + pqBs.length := by
    simp [b5, b5a]; omega
  step_enc_bytes vecPtr, bufPtr, cap, b5, adBs, adBuf, dqAd, 50#64, 0x32#8,
    hadC63, hadPos, hadBnd, hvarint, hmemcpy, hsimd,
    hvecBnd, hcap63, hcap64, hbufNe, hbufBnd, htailFit, b6a, b6
  sym_steps
  rw [bv64_add_ofNat]
  sep_rw [vecU8CapOwn_close_copy vecPtr bufPtr cap b6a adBs hvecBnd (by simp [b6a]; omega) hcapPos hcap63 hbufNe hbufBnd]
  sep_rw [msgHdr_close msgPtr dqMsg rkCap ctCap pqCap adCap rkBuf ctBuf pqBuf adBuf
    rkBs.length ctBs.length pqBs.length adBs.length ctr prevCtr hmsgBnd
    hrkC63 hrk63 hctC63 hct63 hpqC63 hpq63 hadC63 had63]
  have hfr : (ptsToUninit (rb0.sp - 64#64) 16 ∗ ptsToUninit (rb0.sp - 48#64) 16 ∗
      ptsToUninit (rb0.sp - 32#64) 16 ∗ ptsToUninit (rb0.sp - 16#64) 16) =
      ptsToUninit (rb0.sp - 64#64) 64 := by
    have h := (ptsToUninit_eq_segments [16, 16, 16, 16] (rb0.sp - 64#64) (by decide)).symm
    dsimp only [listNatSum, UninitSegments] at h
    have h1 : rb0.sp - 64#64 + 16#64 = rb0.sp - 48#64 := by bv_omega
    have h2 : rb0.sp - 48#64 + 16#64 = rb0.sp - 32#64 := by bv_omega
    have h3 : rb0.sp - 32#64 + 16#64 = rb0.sp - 16#64 := by bv_omega
    rw [h1, h2, h3] at h; exact h
  forget_slot (rb0.sp - 64#64), 16; forget_slot (rb0.sp - 48#64), 16
  forget_slot (rb0.sp - 32#64), 16; forget_slot (rb0.sp - 16#64), 16
  sep_rw [Entails.of_eq hfr]
  sym_stack_free
  rcases simdCsEq_v8_15 hsimd with ⟨dv8, dv9, dv10, dv11, dv12, dv13, dv14, dv15⟩
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  rw [show b6a ++ adBs = curBs ++ tailBs by
    simp only [b6a, b5, b5a, b4, b4a, tailBs, List.append_assoc]]
  exact AtomSep.sepConj_elim_left _ _

/-- `0-sorry`, `0-maxHeartbeats` straight-line contract for `bug13ProtoSmEncodeAtom`. -/
theorem bug13_proto_sm_encode_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr msgPtr vecPtr bufPtr : BitVec 64) (dqMsg : Dfrac)
    (rkCap ctCap pqCap adCap : Nat) (rkBuf ctBuf pqBuf adBuf : BitVec 64)
    (dqRk dqCt dqPq dqAd : Dfrac) (rkBs ctBs pqBs adBs : List (BitVec 8))
    (ctr prevCtr : BitVec 32) (cap : Nat) (initBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded bug13ProtoSmEncodeAtom pl)
    (hno_ven : ∀ off, pl.veneerAt bug13ProtoSmEncodeAtom.id off = none)
    (henclen : ∀ ptr dq msg,
      AbiCallOk onExit (pl.atomAddr mutEncLenWireSmAtomId) ctx
        (wireSignalMessageEncodedLenSpec ptr dq msg))
    (hvarint : ∀ val vPtr bPtr c bs,
      AbiCallOk onExit (pl.atomAddr mutEncodeVarintAtomId) ctx
        (prostEncodeVarintCapSpec val vPtr bPtr c bs))
    (hmemcpy : ∀ dq srcBs,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    AbiCallOk onExit (pl.atomAddr bug13ProtoSmEncodeAtom.id) ctx
      (bug13ProtoSmEncodeSpec sretPtr msgPtr vecPtr bufPtr dqMsg
        rkCap ctCap pqCap adCap rkBuf ctBuf pqBuf adBuf dqRk dqCt dqPq dqAd
        rkBs ctBs pqBs adBs ctr prevCtr cap initBs) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [bug13ProtoSmEncodeSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hsret8, hrkPos, hrk63, hrkBnd,
    hctPos, hct63, hctBnd, hpqPos, hpq63, hpqBnd, hadPos, had63, hadBnd, hfit⟩
  let hdr := bug13WireHdr rkCap rkBuf rkBs.length ctCap ctBuf ctBs.length
    pqCap pqBuf pqBs.length adCap adBuf adBs.length ctr prevCtr
  change initBs.length + protoWireSignalMessageEncodedLen hdr ≤ cap at hfit
  let v1 := encodeVarint (BitVec.ofNat 64 rkBs.length)
  let v2 := encodeVarint (ctr.zeroExtend 64)
  let v3 := encodeVarint (prevCtr.zeroExtend 64)
  have hv1 : v1.length = varintLen (BitVec.ofNat 64 rkBs.length) := spqrProto_encodeVarint_length _
  have hv2 : v2.length = varintLen (ctr.zeroExtend 64) := spqrProto_encodeVarint_length _
  have hv3 : v3.length = varintLen (prevCtr.zeroExtend 64) := spqrProto_encodeVarint_length _
  have henc_sum : protoWireSignalMessageEncodedLen hdr =
      (1 + v1.length + rkBs.length) + (1 + v2.length) + (1 + v3.length) +
      (1 + varintLen (BitVec.ofNat 64 ctBs.length) + ctBs.length) +
      (1 + varintLen (BitVec.ofNat 64 pqBs.length) + pqBs.length) +
      (1 + varintLen (BitVec.ofNat 64 adBs.length) + adBs.length) := by
    dsimp only [hdr, bug13WireHdr, protoWireSignalMessageEncodedLen,
      optBytesFieldLen, optU32FieldLen, Option.map]
    rw [hv1, hv2, hv3]
  have hvec_peek : VecU8CapOwn vecPtr bufPtr cap initBs ⊢
      ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ initBs.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 63 ∧
        bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ VecU8CapOwn vecPtr bufPtr cap initBs := by
    unfold VecU8CapOwn
    exact pure_sepConj_elim_left fun hp => pure_sepConj_intro_left hp (pure_sepConj_intro_left hp Entails.rfl)
  sep_rw [hvec_peek]
  sym_open_inv as ⟨hvecBnd, hinitLe, hcapPos, hcap63, hbufNe, hbufBnd⟩
  have hcap64 : cap < 2 ^ 64 := by omega
  have hmsg_peek : ProtoWireSignalMessageAt msgPtr dqMsg hdr ⊢
      ⌜msgPtr.toNat + 0x70 ≤ 2 ^ 64 ∧ rkCap < 2 ^ 63 ∧ ctCap < 2 ^ 63 ∧
        pqCap < 2 ^ 63 ∧ adCap < 2 ^ 63⌝ ∗ ProtoWireSignalMessageAt msgPtr dqMsg hdr := by
    unfold ProtoWireSignalMessageAt OptWireVecSlotAt OptU32WordAt; dsimp only [hdr, bug13WireHdr]
    refine pure_sepConj_elim_left fun hmp => elim_pure6 fun h1 h2 h3 h4 h5 h6 =>
      pure_sepConj_intro_left ⟨hmp, h1.2.1, h2.2.1, h3.2.1, h4.2.1⟩
        (pure_sepConj_intro_left hmp
          (sepConj_mono (pure_sepConj_intro_left h1 Entails.rfl)
            (sepConj_mono (pure_sepConj_intro_left h2 Entails.rfl)
              (sepConj_mono (pure_sepConj_intro_left h3 Entails.rfl)
                (sepConj_mono (pure_sepConj_intro_left h4 Entails.rfl)
                  (sepConj_mono (pure_sepConj_intro_left h5 Entails.rfl)
                    (pure_sepConj_intro_left h6 Entails.rfl)))))))
  sep_rw [hmsg_peek]
  sym_open_inv as ⟨hmsgBnd, hrkC63, hctC63, hpqC63, hadC63⟩
  have hven24 := hno_ven 0x24; have hven90 := hno_ven 0x90; have hvenBC := hno_ven 0xbc
  have hvenFC := hno_ven 0xfc; have hven154 := hno_ven 0x154
  have hsp_peek : StackBelow rb0.sp 128 ⊢ ⌜128 ≤ rb0.sp.toNat⌝ ∗ StackBelow rb0.sp 128 := by
    unfold StackBelow
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  sep_rw [hsp_peek]; sym_open_inv as ⟨hsp128⟩
  sym_stack_alloc 64
  stack_frame split (rb0.sp - 64#64) [16, 16, 16, 16]
  sym_steps
  have henc_lt64 : protoWireSignalMessageEncodedLen hdr < 2 ^ 64 := by omega
  sym_call (henclen msgPtr dqMsg hdr)
  have hsimd := simdCsEq_step (simdCsEq_refl rb0) hcs
  sym_open_inv as ⟨hx0_enc⟩; rw [hx0_enc]
  sep_rw [msgHdr_open msgPtr dqMsg rkCap ctCap pqCap adCap rkBuf ctBuf pqBuf adBuf
    rkBs.length ctBs.length pqBs.length adBs.length ctr prevCtr]
  -- Field 1 (`0x28..0xc8`): `b.ls 0x58` + push `0x0a` + varint + memcpy.
  sep_rw [vecU8CapOwn_open_push1 vecPtr bufPtr cap initBs (by omega)]
  sym_open_inv as ⟨_, _, _, _⟩
  sym_steps
  sym_branch hls
  swap
  · exfalso; try simp only [decide_eq_false_iff_not] at hls
    exact hls (xor_max_isize_ge hfit hcap63)
  sym_steps
  sym_branch hrk_none
  · exfalso; rw [cap_cmn1_ne_true hrkC63] at hrk_none; cases hrk_none
  sym_steps
  sym_branch h1_eq
  · exfalso; have := cap_ne_len_of_lt (len := initBs.length) (cap := cap) (by omega) hcap64
    simp [h1_eq] at this
  sym_steps
  rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 10#64)) = 0x0a#8 from rfl,
      bv64_add_ofNat initBs.length 1]
  sep_rw [vecU8CapOwn_close_push1 vecPtr bufPtr cap initBs 0x0a#8 hvecBnd (by omega)
    hcap63 hbufNe hbufBnd]
  have hv1_fit : initBs.length + 1 + v1.length ≤ cap := by omega
  sym_call (hvarint (BitVec.ofNat 64 rkBs.length) vecPtr bufPtr cap (initBs ++ [0x0a#8]))
  have hsimd := simdCsEq_step' hsimd hcs
  let b1a := (initBs ++ [0x0a#8]) ++ v1
  have hb1a_fit : b1a.length + rkBs.length ≤ cap := by simp [b1a]; omega
  sep_rw [vecU8CapOwn_open_copy vecPtr bufPtr cap rkBs.length b1a hb1a_fit]
  sym_open_inv as ⟨_, _, _, _⟩
  sym_steps
  simp only [readSlice_zero_leBytes64_pair, AtomSep.word64OfBytesLE_append_leBytes64_zero,
    AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.Pure.word64OfBytesLE_leBytes64]
  sym_branch h1_hi
  · exfalso; try simp only [decide_eq_true_eq] at h1_hi
    exact cap_sub_len_not_lt hb1a_fit hcap64 (by simpa [b1a] using h1_hi)
  sym_branch h1_z
  · exfalso; exact ofNat64_ne_zero hrkPos (by omega) (beq_iff_eq.mp h1_z)
  sym_steps
  have hdst1 : (bufPtr + BitVec.ofNat 64 b1a.length).toNat +
      (BitVec.ofNat 64 rkBs.length).toNat ≤ 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact bv64_add_bound hbufBnd (by omega) hb1a_fit
  have hsrc1 : rkBuf.toNat + (BitVec.ofNat 64 rkBs.length).toNat ≤ 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hrkBnd
  sym_call (hmemcpy dqRk rkBs)
  sym_open_inv as ⟨_⟩
  have hsimd := simdCsEq_step' hsimd hcs
  sym_steps to 0xc8
  rw [bv64_add_ofNat b1a.length rkBs.length]
  sep_rw [vecU8CapOwn_close_copy vecPtr bufPtr cap b1a rkBs hvecBnd hb1a_fit hcapPos hcap63 hbufNe hbufBnd]
  let b1 := b1a ++ rkBs
  rw [show b1a.length + rkBs.length = b1.length by simp [b1]]
  -- Field 2 (`0xc8..0x100`, `0x10`) & Field 3 (`0x100..0x158`, `0x18`).
  have hb1_len : b1.length = initBs.length + 1 + v1.length + rkBs.length := by simp [b1, b1a]; omega
  step_enc_u32 vecPtr, bufPtr, cap, b1, ctr, 16#64, 0x10#8, hvarint, hsimd,
    hvecBnd, hcap63, hcap64, hbufNe, hbufBnd, b2
  have hb2_len : b2.length = b1.length + 1 + v2.length := by simp [b2, v2]; omega
  step_enc_u32 vecPtr, bufPtr, cap, b2, prevCtr, 24#64, 0x18#8, hvarint, hsimd,
    hvecBnd, hcap63, hcap64, hbufNe, hbufBnd, b3
  have hb3_len : b3.length = b2.length + 1 + v3.length := by simp [b3, v3]; omega
  sym_bind_regs r158
  have htail := bug13_proto_sm_encode_tail sretPtr msgPtr vecPtr bufPtr dqMsg
    rkCap ctCap pqCap adCap rkBuf ctBuf pqBuf adBuf dqRk dqCt dqPq dqAd
    rkBs ctBs pqBs adBs b3 ctr prevCtr cap rb0 r158
    hcode hno_ven hvarint hmemcpy ⟨hsp0, hsp128⟩ rfl
    (by dsimp only [r158]; first | rfl | exact hx0)
    (by dsimp only [r158]; first | rfl | exact hx2)
    (by dsimp only [r158]; first | rfl | exact hx1) rfl rfl rfl rfl hsimd
    hmsgBnd hvecBnd hcapPos hcap63 hbufNe hbufBnd hrkC63 hrk63
    hctPos hctC63 hct63 hctBnd hpqPos hpqC63 hpq63 hpqBnd hadPos hadC63 had63 hadBnd (by omega)
  refine Reaches.conseq ?_ (fun _ => ?_) htail
  · have hfr1 : rb0.sp - 64#64 + 16#64 = rb0.sp - 48#64 := by bv_omega
    have hfr2 : rb0.sp - 64#64 + 32#64 = rb0.sp - 32#64 := by bv_omega
    have hfr3 : rb0.sp - 64#64 + 48#64 = rb0.sp - 16#64 := by bv_omega
    rw [hfr1, hfr2, hfr3]; sep_perm
  · refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))))))))
    have heq : b3 ++ (([0x22#8] ++ encodeVarint (BitVec.ofNat 64 ctBs.length) ++ ctBs) ++
        ([0x2a#8] ++ encodeVarint (BitVec.ofNat 64 pqBs.length) ++ pqBs) ++
        ([0x32#8] ++ encodeVarint (BitVec.ofNat 64 adBs.length) ++ adBs)) =
        initBs ++ protoSignalCodec.encode
          { ratchetKey := some rkBs, counter := some ctr, previousCounter := some prevCtr,
            ciphertext := some ctBs, pqRatchet := some pqBs, addresses := some adBs } := by
      rw [protoSignalCodec_encode_6fields]
      simp only [b3, b2, b1, b1a, v1, List.append_assoc]
    rw [heq]; exact Entails.rfl

/-! ## 4. `Bug13TryFromEnv`, Pure Decode Lemmas, & Budget Bounds -/

/-- Bundled external callee contracts for `bug13SmTryFromAtom` (layout-generic). -/
structure Bug13TryFromEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) : Prop where
  hcode : ctx ⊢ CodeAtomLoaded bug13SmTryFromAtom pl
  hcodeEnc : ctx ⊢ CodeAtomLoaded bug13ProtoSmEncodeAtom pl
  hroA8 : ctx ⊢ RODataAtomLoaded mutCst8Offa8Atom pl
  hno_ven : ∀ off, pl.veneerAt bug13SmTryFromAtom.id off = none
  hno_venEnc : ∀ off, pl.veneerAt bug13ProtoSmEncodeAtom.id off = none
  henclen : ∀ ptr dq msg,
    AbiCallOk onExit (pl.atomAddr mutEncLenWireSmAtomId) ctx
      (wireSignalMessageEncodedLenSpec ptr dq msg)
  hvarint : ∀ val vPtr bPtr c bs,
    AbiCallOk onExit (pl.atomAddr mutEncodeVarintAtomId) ctx
      (prostEncodeVarintCapSpec val vPtr bPtr c bs)
  hmemcpy : ∀ dq srcBs,
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)
  hbytesMerge : ∀ wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa,
    AbiCallOk onExit (pl.atomAddr mutBytesMergeAtomId) ctx
      (prostBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa)
  hint32Merge : ∀ wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs pa sa,
    AbiCallOk onExit (pl.atomAddr mutInt32MergeAtomId) ctx
      (prostInt32MergeSpec m.Heap m.Block wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs
        pa sa m.mallocStackNeed)
  hnoAllocShim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  halloc : ∀ pa sa,
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)
  hdropSpe : ∀ selfPtr rv pa sa,
    AbiCallOk onExit (pl.atomAddr mutDropGlueSpeAtomId) ctx
      (dropGlueSpeValSpec m.Heap m.Block selfPtr rv pa sa m.freeStackNeed)
  hpkDeser : ∀ sretPtr slicePtr dq bs,
    AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
      (publicKeyDeserializeSpec sretPtr slicePtr dq bs)
  hintoBoxed : ∀ selfPtr bs pa sa,
    AbiCallOk onExit (pl.atomAddr mutIntoBoxedSliceAtomId) ctx
      (vecIntoBoxedSliceBudgetSpec m.Heap m.Block selfPtr bs pa sa
        (Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed)))
  hdealloc : ∀ ptr req pa sa,
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)

private theorem mergeBytes_lt128 {xs rest : List (BitVec 8)} (hxs : xs.length < 128) :
    mergeBytes .lengthDelimited (BitVec.ofNat 8 xs.length :: (xs ++ rest)) = some (xs, rest) := by
  have hb7 : (BitVec.ofNat 8 xs.length).getLsbD 7 = false := by
    rw [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.testBit_lt_two_pow (by omega)]
  have hdv := LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.decodeVarint_cons_bit7_false
    (xs ++ rest) hb7
  have hse : (BitVec.ofNat 8 xs.length).signExtend 64 = BitVec.ofNat 64 xs.length := by
    rw [LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.signExtend64_of_bit7_false hb7,
        LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.bytePayload_eq_mod,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : xs.length < 2 ^ 8),
        Nat.mod_eq_of_lt hxs]
  unfold mergeBytes
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hdv, hse,
    show (BitVec.ofNat 64 xs.length).toNat = xs.length by bv_omega,
    List.length_append, show ¬ (xs.length + rest.length < xs.length) by omega,
    List.take_left, List.drop_left]

private theorem mergeVarintField_lt128 {b : BitVec 8} {rest : List (BitVec 8)} (hb : b.toNat < 128) :
    LibsignalBinary.Proofs.Protocol.CodecsProstSpecs.mergeVarintField .varint (b :: rest) =
      some (b.zeroExtend 64, rest) := by
  have hb7 : b.getLsbD 7 = false := by rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (by omega)]
  have hdv := LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.decodeVarint_cons_bit7_false rest hb7
  have hse : b.signExtend 64 = b.zeroExtend 64 := by
    rw [LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.signExtend64_of_bit7_false hb7,
        LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.bytePayload_eq_mod, Nat.mod_eq_of_lt hb]
    bv_omega
  unfold LibsignalBinary.Proofs.Protocol.CodecsProstSpecs.mergeVarintField
  simp only [beq_self_eq_true, ↓reduceIte, hdv, hse]

private theorem bug13Canonical_tryFrom_ok
    {verByte cByte pByte : BitVec 8} {rkBs ctBs pqBs adBs mac8 : List (BitVec 8)}
    {pk : PublicKey}
    (hvLo : 0x30 ≤ verByte.toNat) (hvHi : verByte.toNat ≤ 0x4f)
    (hc : cByte.toNat < 128) (hp : pByte.toNat < 128)
    (hrk : rkBs.length < 128) (hct : ctBs.length < 128)
    (hpq : pqBs.length < 128) (had : adBs.length < 128)
    (hpk : PublicKey.deserialize rkBs = .ok pk) (hmac : mac8.length = 8) :
    let protoBs :=
      [0x0a#8, BitVec.ofNat 8 rkBs.length] ++ rkBs ++ [0x10#8, cByte, 0x18#8, pByte] ++
      [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
      [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
      [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs
    let bs := verByte :: (protoBs ++ mac8)
    let canonVer := (((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion)
    bug13SignalMessageTryFrom bs = .ok
      { messageVersion := verByte >>> 4, senderRatchetKey := pk,
        counter := cByte.zeroExtend 32, previousCounter := pByte.zeroExtend 32,
        ciphertext := ctBs, pqRatchet := pqBs, addresses := some adBs,
        serialized := canonVer :: (protoBs ++ mac8) } := by
  intro protoBs bs canonVer
  let pm : ProtoSignalMessage :=
    { ratchetKey := some rkBs, counter := some (cByte.zeroExtend 32),
      previousCounter := some (pByte.zeroExtend 32), ciphertext := some ctBs,
      pqRatchet := some pqBs, addresses := some adBs }
  have henc : protoSignalCodec.encode pm = protoBs :=
    protoSignalCodec_encode_canon hc hp hrk hct hpq had
  have hdec : protoSignalCodec.decode protoBs = some pm := by
    rw [← henc]
    exact CryptoVerification.LibsignalProtoCodec.protoSignalCodec_roundTrip pm fun v hv => by
      rcases hv with h | h | h | h <;> dsimp [pm] at h <;> injection h with h <;> subst h <;> omega
  have hv_ge : ¬ (verByte >>> 4 < preKyberVersion) := by
    change ¬ ((verByte >>> 4).toNat < 3); rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have hv_le : ¬ (currentVersion < verByte >>> 4) := by
    change ¬ (4 < (verByte >>> 4).toNat); rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have htake : (bs.take (bs.length - macLength)).drop 1 = protoBs := by
    simp only [bs, macLength, List.length_cons, List.length_append, hmac]
    rw [show protoBs.length + 8 + 1 - 8 = protoBs.length + 1 by omega,
        List.take_succ_cons, List.drop_succ_cons, List.drop_zero,
        List.take_left' rfl]
  have hdrop : bs.drop (bs.length - macLength) = mac8 := by
    simp only [bs, macLength, List.length_cons, List.length_append, hmac]
    rw [show protoBs.length + 8 + 1 - 8 = protoBs.length + 1 by omega,
        List.drop_succ_cons, List.drop_left' rfl]
  unfold bug13SignalMessageTryFrom
  simp only [show ¬ (bs.length < macLength + 1) by simp [bs, hmac, macLength], ↓reduceIte,
    show (bs.headD 0) >>> 4 = verByte >>> 4 from rfl, hv_ge, hv_le, htake, hdec, henc, hdrop,
    pm, hpk, List.cons_append, Option.getD_some, bind, Except.bind, pure, Except.pure]
  rfl

private theorem canonVer_hw_eq {verByte : BitVec 8} (hvHi : verByte.toNat ≤ 0x4f) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 verByte &&& 481036337264#64)) |||
        17179869188#64))) = (((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion) := by
  unfold currentVersion; revert verByte hvHi; decide

private theorem smTryFromStackNeed_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    592 ≤ smTryFromStackNeed m ∧ 128 ≤ smTryFromStackNeed m - 592 ∧
    m.mallocStackNeed ≤ smTryFromStackNeed m - 592 ∧ m.freeStackNeed ≤ smTryFromStackNeed m - 592 ∧
    32 + m.freeStackNeed ≤ smTryFromStackNeed m - 592 ∧
    32 + Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed) ≤ smTryFromStackNeed m - 592 ∧
    192 + m.mallocStackNeed ≤ smTryFromStackNeed m - 592 ∧
    224 + prostBytesMergeSubStack m ≤ smTryFromStackNeed m - 592 := by
  unfold smTryFromStackNeed smSubStackNeed prostBytesMergeSubStack
  simp only [Nat.max_def]
  refine ⟨by omega, by omega, by omega, by omega,
    by omega, by repeat (split <;> try omega), by omega, by repeat (split <;> try omega)⟩

private theorem bytesMergeStepPhys_mono {a b : Nat} (h : a ≤ b) :
    bytesMergeStepPhys a ≤ bytesMergeStepPhys b := by
  unfold bytesMergeStepPhys Arm64.Process.pageAlignUp
  have hps : Arm64.Obj.pageSize = 4096 := rfl
  rw [hps]; simp only [Nat.max_def]; split <;> split <;> omega

/-- Tight heap-page budget for canonical 6-field `Bug13` `SignalMessage::try_from`. -/
@[expose] def bug13TryFromPhysNeed (bsLen : Nat) : Nat :=
  12 * bytesMergeStepPhys (Nat.max 72 (2 * bsLen))

/-- Tight VMA-slot budget for canonical 6-field `Bug13` `SignalMessage::try_from` (`428 ≤ 512`). -/
@[expose] def bug13TryFromSlotsNeed : Nat := 512

theorem bug13TryFromPhysNeed_le_of_canonical {bs : List (BitVec 8)}
    (h : Bug13CanonicalInput bs) : bug13TryFromPhysNeed bs.length ≤ 67108864 := by
  obtain ⟨_, _, _, rkBs, ctBs, pqBs, adBs, mac8, _, _, _, _, _,
    _, hrk, _, hct, _, hpq, _, had, _, hmac, hbs⟩ := h
  have hlen : bs.length ≤ 600 := by
    rw [hbs]; simp only [List.length_cons, List.length_append, List.length_nil, hmac]; omega
  have hm := bytesMergeStepPhys_mono (Nat.max_le.mpr ⟨by omega, by omega⟩ : Nat.max 72 (2 * bs.length) ≤ 1200)
  have h1200 : 12 * bytesMergeStepPhys 1200 ≤ 67108864 := by decide
  unfold bug13TryFromPhysNeed
  exact Nat.le_trans (Nat.mul_le_mul_left 12 hm) h1200

private theorem bug13_phys_slots_budget {bsLen k1 k2 k3 k4 ctLen adLen : Nat}
    (hk1 : k1 ≤ bsLen) (hk2 : k2 ≤ bsLen) (hk3 : k3 ≤ bsLen) (hk4 : k4 ≤ bsLen)
    (hct : ctLen ≤ bsLen) (had : adLen ≤ bsLen) :
    2 * bytesMergeStepPhys (Nat.max 72 (2 * k1)) + 2 * bytesMergeStepPhys (Nat.max 72 (2 * k2)) +
    2 * bytesMergeStepPhys (Nat.max 72 (2 * k3)) + 2 * bytesMergeStepPhys (Nat.max 72 (2 * k4)) +
    mallocPhysCost bsLen + reallocPhysCost ctLen + reallocPhysCost adLen + reallocPhysCost bsLen ≤
      bug13TryFromPhysNeed bsLen ∧
    72 + 72 + 72 + 72 + mallocSlotsCost bsLen +
    reallocSlotsCost ctLen + reallocSlotsCost adLen + reallocSlotsCost bsLen ≤
      bug13TryFromSlotsNeed := by
  have hm (k : Nat) (hk : k ≤ bsLen) := bytesMergeStepPhys_mono
    (by simp only [Nat.max_def]; split <;> split <;> omega : Nat.max 72 (2 * k) ≤ Nat.max 72 (2 * bsLen))
  have hm1 := hm k1 hk1; have hm2 := hm k2 hk2; have hm3 := hm k3 hk3; have hm4 := hm k4 hk4
  have hmalP := mallocPhysCost_le_stepPhys (Nat.le_refl bsLen)
  have hreCt := reallocPhysCost_le_stepPhys hct
  have hreAd := reallocPhysCost_le_stepPhys had
  have hreBs := reallocPhysCost_le_stepPhys (Nat.le_refl bsLen)
  have hbm_le := bytesMergeStepPhys_mono (by simp only [Nat.max_def]; split <;> omega : bsLen ≤ Nat.max 72 (2 * bsLen))
  have hmalS := mallocSlotsCost_le_32 bsLen
  have hsCt := reallocSlotsCost_le_36 ctLen; have hsAd := reallocSlotsCost_le_36 adLen
  have hsBs := reallocSlotsCost_le_36 bsLen
  unfold bug13TryFromPhysNeed bug13TryFromSlotsNeed; constructor <;> omega

/-- `Bug13` `SignalMessage::try_from` `AbiSpec` on `Bug13CanonicalInput bs`. -/
@[expose] def bug13SignalMessageTryFromSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length ≤ 2097152 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match bug13SignalMessageTryFrom bs with
       | .ok sm => SignalMessageOwn block sretPtr .full sm sm.addresses
       | .error err => SignalMessageResultOwn block sretPtr .full (.error err)) ∗
      ptsTo slicePtr dqSlice bs ∗ heap pa sa

#derive_abi_frames bug13SignalMessageTryFromSpec

/-! ## 5. Struct Packing Helpers (`pack_bug13_wireHdr`, `pack_bug13_sret`, `bug13_reclaim_frame`) -/

private theorem pack_bug13_wireHdr (p : BitVec 64) (hp : p.toNat + 0x70 ≤ 2 ^ 64)
    (rkCap ctCap pqCap adCap : Nat) (rkBuf ctBuf pqBuf adBuf : BitVec 64)
    (rkLen ctLen pqLen adLen : Nat) (ctr prevCtr : BitVec 32)
    (hrkC : rkCap < 2 ^ 63) (hrkL : rkLen < 2 ^ 63)
    (hctC : ctCap < 2 ^ 63) (hctL : ctLen < 2 ^ 63)
    (hpqC : pqCap < 2 ^ 63) (hpqL : pqLen < 2 ^ 63)
    (hadC : adCap < 2 ^ 63) (hadL : adLen < 2 ^ 63) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkBuf) ∗
     ptsTo (p + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 rkLen) ++ leBytes64 (BitVec.ofNat 64 ctCap)) ∗
     ptsTo (p + 0x20#64) .full (leBytes64 ctBuf ++ leBytes64 (BitVec.ofNat 64 ctLen)) ∗
     ptsTo (p + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
     ptsTo (p + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 pqLen) ++ leBytes64 (BitVec.ofNat 64 adCap)) ∗
     ptsToU64 (p + 0x50#64) .full adBuf ∗
     ptsTo (p + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 adLen) ++ leBytes32 1#32 ++ leBytes32 ctr) ∗
     ptsTo (p + 0x68#64) .full (leBytes32 1#32 ++ leBytes32 prevCtr)) ⊢
    ProtoWireSignalMessageAt p .full
      (bug13WireHdr rkCap rkBuf rkLen ctCap ctBuf ctLen pqCap pqBuf pqLen adCap adBuf adLen
        ctr prevCtr) := by
  have h58 : ptsTo (p + 0x58#64) .full
      (leBytes64 (BitVec.ofNat 64 adLen) ++ leBytes32 1#32 ++ leBytes32 ctr) =
      (ptsToU64 (p + 0x58#64) .full (BitVec.ofNat 64 adLen) ∗
       ptsToU32 (p + 0x60#64) .full 1#32 ∗ ptsToU32 (p + 0x64#64) .full ctr) := by
    rw [List.append_assoc, ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes32_length,
      BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [h58]; simp only [ptsToU64_pair_split, ptsToU32_pair_split, BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.trans (by sep_perm)
    (msgHdr_close p .full rkCap ctCap pqCap adCap rkBuf ctBuf pqBuf adBuf
      rkLen ctLen pqLen adLen ctr prevCtr hp hrkC hrkL hctC hctL hpqC hpqL hadC hadL)

private theorem pack_bug13_sret (block : BitVec 64 → Nat → SepProp)
    (sretPtr pqBuf ctBoxPtr canBoxPtr adBoxPtr : BitVec 64)
    (pqCap : Nat) (pqBs ctBs adBs canonBs pad7 : List (BitVec 8))
    (pk : PublicKey) (ctr prevCtr : BitVec 32) (ver : BitVec 8)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hpqPos : 0 < pqBs.length) (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (ctLenW canLenW adLenW : BitVec 64) (sm : SignalMessage)
    (hsm_ver : sm.messageVersion = ver) (hsm_pk : sm.senderRatchetKey = pk)
    (hsm_ctr : sm.counter = ctr) (hsm_prev : sm.previousCounter = prevCtr)
    (hsm_ct : sm.ciphertext = ctBs) (hsm_pq : sm.pqRatchet = pqBs)
    (hsm_ser : sm.serialized = canonBs) (hsm_ad : sm.addresses = some adBs) :
    (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 pqCap) ++ leBytes64 pqBuf) ∗
     ptsTo (sretPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length) ++ leBytes64 ctBoxPtr) ∗
     ptsTo (sretPtr + 0x20#64) .full (leBytes64 ctLenW ++ leBytes64 canBoxPtr) ∗
     ptsTo (sretPtr + 0x30#64) .full (leBytes64 canLenW) ∗
     ptsTo (sretPtr + 0x38#64) .full pk.bytes.toList ∗
     ptsTo (sretPtr + 0x58#64) .full (leBytes64 adBoxPtr ++ leBytes64 adLenW) ∗
     ptsTo (sretPtr + 0x68#64) .full (leBytes32 ctr ++ leBytes32 prevCtr) ∗
     ptsTo (sretPtr + 0x70#64) .full [ver] ∗ ptsTo (sretPtr + 0x71#64) .full pad7 ∗
     ptsTo pqBuf .full pqBs ∗ ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
     block pqBuf pqCap ∗
     LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn block ctBoxPtr ctLenW ctBs ∗
     LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn block canBoxPtr canLenW canonBs ∗
     LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn block adBoxPtr adLenW adBs) ⊢
    SignalMessageOwn block sretPtr .full sm sm.addresses := by
  simp only [ptsToU64_pair_split, ptsToU32_pair_split, BitVec.add_assoc, BitVec.reduceAdd]
  unfold SignalMessageOwn
  rw [hsm_ver, hsm_pk, hsm_ctr, hsm_prev, hsm_ct, hsm_pq, hsm_ser, hsm_ad]
  refine Entails.trans ?_ (sepExists_intro _ pad7)
  refine pure_sepConj_intro_left ⟨hsret120, hpad7⟩ ?_
  have hbox := fun (off : BitVec 64) (rP rL : BitVec 64) (xs : List (BitVec 8))
      (h : (sretPtr + off).toNat + 16 ≤ 2 ^ 64) => by
    have hb := LibsignalBinary.Proofs.Protocol.AllocGrow.rustBoxSliceOwn_of_ret
      (block := block) (hdrPtr := sretPtr + off) (retPtr := rP) (retLen := rL) (bs := xs) h
    rw [BitVec.add_assoc] at hb; exact hb
  have hvec_pq : (ptsToU64 sretPtr .full (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (sretPtr + 8#64) .full pqBuf ∗
      ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 pqBs.length) ∗
      ptsTo pqBuf .full pqBs ∗
      ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
      block pqBuf pqCap) ⊢ RustVecU8Own block sretPtr .full pqBs := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ pqCap)
    refine Entails.trans ?_ (sepExists_intro _ pqBuf)
    refine pure_sepConj_intro_left ⟨by omega, hpqLe, hpq63, hpqNe, hpqBnd⟩ ?_
    simp only [show pqCap ≠ 0 by omega, ↓reduceIte]; sep_perm
  have hct := hbox 0x18#64 ctBoxPtr ctLenW ctBs (by bv_omega)
  have hser := hbox 0x28#64 canBoxPtr canLenW canonBs (by bv_omega)
  have had := hbox 0x58#64 adBoxPtr adLenW adBs (by bv_omega)
  simp only [BitVec.reduceAdd] at hct hser had
  have hpk : ptsTo (sretPtr + 0x38#64) .full pk.bytes.toList ⊢
      PublicKeyAt (sretPtr + 0x38#64) .full pk :=
    pure_sepConj_intro_left (by bv_omega) Entails.rfl
  sep_rw [hvec_pq, hct, hser, hpk, had]
  unfold OptBoxSliceOwn ptsToU8; dsimp only; sep_perm

private theorem bug13_reclaim_frame {rb0 : MachineRegs} {reqStack : Nat}
    (fb : BitVec 64) (hfb : fb = rb0.sp - 0x250#64)
    (h592 : 592 ≤ reqStack) (hreq : reqStack ≤ rb0.sp.toNat) :
    (StackBelow fb (reqStack - 592) ∗
     ptsToUninit fb 0x40 ∗ ptsToUninit (fb + 0x40#64) 0x70 ∗
     ptsToUninit (fb + 0xb0#64) 0x18 ∗ ptsToUninit (fb + 0xc8#64) 0x18 ∗
     ptsToUninit (fb + 0xe0#64) 0x20 ∗ ptsToUninit (fb + 0x100#64) 0x18 ∗
     ptsToUninit (fb + 0x118#64) 0x10 ∗ ptsToUninit (fb + 0x128#64) 0x70 ∗
     ptsToUninit (fb + 0x198#64) 0x08 ∗ ptsToUninit (fb + 0x1a0#64) 0x40 ∗
     ptsToUninit (fb + 0x1e0#64) 8 ∗ ptsToUninit (fb + 0x1e8#64) 8 ∗
     ptsToUninit (fb + 0x1f0#64) 16 ∗ ptsToUninit (fb + 0x200#64) 16 ∗
     ptsToUninit (fb + 0x210#64) 16 ∗ ptsToUninit (fb + 0x220#64) 16 ∗
     ptsToUninit (fb + 0x230#64) 16 ∗ ptsToUninit (fb + 0x240#64) 16) ⊢
    StackBelow rb0.sp reqStack := by
  subst hfb
  have hjoin := (ptsToUninit_eq_segments
    [0x40, 0x70, 0x18, 0x18, 0x20, 0x18, 0x10, 0x70, 8, 0x40, 8, 8, 16, 16, 16, 16, 16, 16]
    (rb0.sp - 0x250#64) (by decide)).symm
  dsimp only [listNatSum, UninitSegments] at hjoin
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin
  rw [hjoin]
  have hsb := AtomSep.stackBelow_free_uninit (sp := rb0.sp) (rem := reqStack - 592) (frame := 592)
    (by omega)
  rw [show (reqStack - 592) + 592 = reqStack by omega] at hsb
  rw [← hsb]; exact Entails.rfl

private theorem pk_join9 (p : BitVec 64) (pkBs : List (BitVec 8)) (h32 : pkBs.length = 32) :
    (ptsTo p .full (pkBs.take 3) ∗
     ptsTo (p + 3#64) .full ((pkBs.drop 3).take 4) ∗
     ptsTo (p + 7#64) .full ((pkBs.drop 7).take 1) ∗
     ptsTo (p + 8#64) .full ((pkBs.drop 8).take 1) ∗
     ptsTo (p + 9#64) .full ((pkBs.drop 9).take 4) ∗
     ptsTo (p + 13#64) .full ((pkBs.drop 13).take 2) ∗
     ptsTo (p + 15#64) .full ((pkBs.drop 15).take 8) ∗
     ptsTo (p + 23#64) .full ((pkBs.drop 23).take 8) ∗
     ptsTo (p + 31#64) .full ((pkBs.drop 31).take 1)) ⊢
    ptsTo p .full pkBs := by
  have hcat (a b : Nat) (ha : a + b ≤ 32) :
      (ptsTo (p + BitVec.ofNat 64 a) .full ((pkBs.drop a).take b) ∗
       ptsTo (p + BitVec.ofNat 64 (a + b)) .full (pkBs.drop (a + b))) =
      ptsTo (p + BitVec.ofNat 64 a) .full (pkBs.drop a) := by
    have h := (ptsTo_append (addr := p + BitVec.ofNat 64 a) (dq := .full)
      (bs1 := (pkBs.drop a).take b) (bs2 := pkBs.drop (a + b)) (by simp; omega)).symm
    have hlen : ((pkBs.drop a).take b).length = b := by simp; omega
    rw [hlen, show p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) by bv_omega,
        show (pkBs.drop a).take b ++ pkBs.drop (a + b) = pkBs.drop a by list_solve] at h
    exact h
  have h31 : (pkBs.drop 31).take 1 = pkBs.drop 31 := by list_solve
  rw [h31]
  have s8 := hcat 23 8 (by decide); have s7 := hcat 15 8 (by decide)
  have s6 := hcat 13 2 (by decide); have s5 := hcat 9 4 (by decide)
  have s4 := hcat 8 1 (by decide); have s3 := hcat 7 1 (by decide)
  have s2 := hcat 3 4 (by decide); have s1 := hcat 0 3 (by decide)
  simp only [Nat.reduceAdd, BitVec.add_zero, List.drop_zero] at s1 s2 s3 s4 s5 s6 s7 s8
  rw [s8, s7, s6, s5, s4, s3, s2, s1]; exact Entails.rfl

private theorem pk_lo_split4 (p : BitVec 64) (pkBs : List (BitVec 8)) (h32 : pkBs.length = 32) :
    ptsTo p .full (pkBs.take 4) ⊢
      |==> (ptsTo p .full (pkBs.take 3) ∗ ptsToUninit (p + 3#64) 1) := by
  have h1 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := pkBs.take 3) (bs2 := (pkBs.drop 3).take 1) (by simp; omega)
  have hl3 : (pkBs.take 3).length = 3 := by simp; omega
  have hl1 : ((pkBs.drop 3).take 1).length = 1 := by simp; omega
  rw [hl3, show pkBs.take 3 ++ (pkBs.drop 3).take 1 = pkBs.take 4 by list_solve] at h1
  rw [h1]
  have hf := ptsTo_uninit_of_full (p + 3#64) ((pkBs.drop 3).take 1)
  rw [hl1] at hf
  exact Entails.trans (sepConj_mono_right _ hf) (bupd_frame_l _ _)

/-! ## 6. Stage 3: Boxed-Slice Conversion, `sretPtr` Packing, & Frame Reclaim -/

private theorem stage3b_pack_sret_and_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (env : Bug13TryFromEnv (ctx := ctx) m)
    (rb0 rb4 : MachineRegs) (reqStack : Nat)
    (sretPtr slicePtr rkBuf pqBuf ctBoxPtr adBoxPtr : BitVec 64)
    (ctBoxLen adBoxLen : BitVec 64) (dqSlice : Dfrac) (verByte : BitVec 8)
    (rkCap pqCap : Nat) (rkBs ctBs pqBs adBs bs canonBs : List (BitVec 8))
    (pk : PublicKey) (ctr prevCtr : BitVec 32)
    (pa5 sa5 physAvail slotsAvail : Nat) (sm : SignalMessage)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ smTryFromStackNeed m ≤ reqStack ∧ reqStack ≤ rb0.sp.toNat)
    (hsp4 : rb4.sp = rb0.sp - 0x250#64) (hx29 : rb4.x29 = (rb0.sp - 0x250#64) + 0x1f0#64)
    (hx19 : rb4.x19 = sretPtr) (hx20 : rb4.x20 = BitVec.ofNat 64 pqCap)
    (hx21 : rb4.x21 = BitVec.ofNat 64 pqBs.length) (hx22 : rb4.x22 = adBoxLen)
    (hx23 : rb4.x23 = ctBoxLen) (hx24 : rb4.x24 = verByte.zeroExtend 64)
    (hx25 : rb4.x25 = adBoxPtr) (hx26 : rb4.x26 = BitVec.ofNat 64 rkCap)
    (hx27 : rb4.x27 = (pk.bytes.toList.getD 7 0#8).zeroExtend 64)
    (hx28 : rb4.x28 = pqBuf)
    (hsimd4 : LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 rb4)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbs_len : canonBs.length = bs.length) (hbs_max : bs.length ≤ 2097152)
    (hrkPos : 0 < rkBs.length) (hrkLe : rkBs.length ≤ rkCap) (hrk63 : rkCap < 2 ^ 63)
    (hrkNe : rkBuf ≠ 0#64)
    (hpqPos : 0 < pqBs.length) (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63)
    (hpqNe : pqBuf ≠ 0#64) (hpqBnd : pqBuf.toNat + pqCap ≤ 2 ^ 64)
    (hpa_bud : vecIntoBoxedPhysCost canonBs ≤ pa5)
    (hsa_bud : vecIntoBoxedSlotsCost canonBs ≤ sa5)
    (hpa_fin : physAvail - bug13TryFromPhysNeed bs.length ≤ pa5 - vecIntoBoxedPhysCost canonBs)
    (hsa_fin : slotsAvail - bug13TryFromSlotsNeed ≤ sa5 - vecIntoBoxedSlotsCost canonBs)
    (hsm_ver : sm.messageVersion = verByte >>> 4) (hsm_pk : sm.senderRatchetKey = pk)
    (hsm_ctr : sm.counter = ctr) (hsm_prev : sm.previousCounter = prevCtr)
    (hsm_ct : sm.ciphertext = ctBs) (hsm_pq : sm.pqRatchet = pqBs)
    (hsm_ser : sm.serialized = canonBs) (hsm_ad : sm.addresses = some adBs) :
    let fb := rb0.sp - 0x250#64
    let pkBs := pk.bytes.toList
    Reaches onExit (pl.atomAddr bug13SmTryFromAtom.id + 0x798#64)
      (ctx ∗ regsOwn rb4 ∗ StackBelow fb (reqStack - 592) ∗
       ptsToUninit fb 8 ∗ ptsToU64 (fb + 8#64) .full ctBoxPtr ∗
       ptsToUninit (fb + 0x10#64) 4 ∗
       ptsToU32 (fb + 0x14#64) .full ((pkBs.getD 8 0#8).zeroExtend 32) ∗
       ptsTo (fb + 0x18#64) .full ((pkBs.drop 15).take 8) ∗
       ptsToUninit (fb + 0x20#64) 4 ∗ ptsToU32 (fb + 0x24#64) .full ctr ∗
       ptsToU64 (fb + 0x28#64) .full (BitVec.ofNat 64 pqBs.length) ∗
       ptsToU64 (fb + 0x30#64) .full rkBuf ∗
       ptsToU32 (fb + 0x38#64) .full prevCtr ∗ ptsToUninit (fb + 0x3c#64) 4 ∗
       ptsToUninit (fb + 0x40#64) 0x70 ∗ ptsToUninit (fb + 0xb0#64) 0x18 ∗
       RustVecU8Own m.Block (fb + 0xc8#64) .full canonBs ∗
       ptsTo (fb + 0xe0#64) .full ((pkBs.drop 23).take 8) ∗
       ptsTo (fb + 0xe8#64) .full ((pkBs.drop 31).take 1) ∗
       ptsToUninit (fb + 0xe9#64) 7 ∗
       ptsTo (fb + 0xf0#64) .full ((pkBs.drop 9).take 4) ∗
       ptsTo (fb + 0xf4#64) .full ((pkBs.drop 13).take 2) ∗
       ptsToUninit (fb + 0xf6#64) 2 ∗
       ptsTo (fb + 0xf8#64) .full (pkBs.take 7) ∗ ptsToUninit (fb + 0xff#64) 1 ∗
       ptsToUninit (fb + 0x100#64) 0x18 ∗ ptsToUninit (fb + 0x118#64) 0x10 ∗
       ptsToUninit (fb + 0x128#64) 0x70 ∗ ptsToUninit (fb + 0x198#64) 8 ∗
       ptsToUninit (fb + 0x1a0#64) 0x40 ∗
       ptsToU64 (fb + 0x1e0#64) .full (rb0.simd.v8.truncate 64) ∗
       ptsToU64 (fb + 0x1e8#64) .full pqBuf ∗
       ptsTo (fb + 0x1f0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (fb + 0x200#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo (fb + 0x210#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo (fb + 0x220#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo (fb + 0x230#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo (fb + 0x240#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗
       ptsTo rkBuf .full rkBs ∗ ptsToUninit (rkBuf + BitVec.ofNat 64 rkBs.length) (rkCap - rkBs.length) ∗
       m.Block rkBuf rkCap ∗
       ptsTo pqBuf .full pqBs ∗ ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
       m.Block pqBuf pqCap ∗
       LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn m.Block ctBoxPtr ctBoxLen ctBs ∗
       LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn m.Block adBoxPtr adBoxLen adBs ∗
       m.Heap pa5 sa5)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        ∃ₛ pa sa : Nat,
          ⌜physAvail - bug13TryFromPhysNeed bs.length ≤ pa ∧
            slotsAvail - bug13TryFromSlotsNeed ≤ sa⌝ ∗
          SignalMessageOwn m.Block sretPtr .full sm sm.addresses ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) := by
  intro fb pkBs
  have hcode := env.hcode; have hst := smTryFromStackNeed_bounds m
  have hfb_bnd : fb.toNat + 592 ≤ 2 ^ 64 := by dsimp [fb]; bv_omega
  have hfb_align : fb.toNat % 16 = 0 := by dsimp [fb]; bv_omega
  have hpk32 : pkBs.length = 32 := pk.bytes.toList_length
  have hrb4 : rb4 = { rb4 with
      x19 := sretPtr, x20 := BitVec.ofNat 64 pqCap,
      x21 := BitVec.ofNat 64 pqBs.length, x22 := adBoxLen, x23 := ctBoxLen,
      x24 := verByte.zeroExtend 64, x25 := adBoxPtr, x26 := BitVec.ofNat 64 rkCap,
      x27 := (pkBs.getD 7 0#8).zeroExtend 64, x28 := pqBuf,
      x29 := fb + 0x1f0#64, sp := fb } := by
    cases rb4
    dsimp only at hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hsp4
    rw [hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp4]
  rw [hrb4] at hsimd4 ⊢
  have hven7A0 := env.hno_ven 0x7a0; have hven75C := env.hno_ven 0x75c
  have hcan_max : canonBs.length ≤ MAX_MALLOC_REQ := by rw [hbs_len]; unfold MAX_MALLOC_REQ; omega
  sym_steps
  sym_call (env.hintoBoxed (fb + 0xc8#64) canonBs pa5 sa5)
  have hsimd4 := simd9To15_step hsimd4 hcs
  sym_open_inv as ⟨pa6, sa6, hpa6, hsa6⟩
  set canBoxPtr := rb_ret.x0; set canBoxLen := rb_ret.x1
  uninit_split sretPtr, [16, 16, 16, 8, 4, 3, 1, 1, 4, 2, 8, 8, 1, 16, 8, 1, 7]
  refine reaches_mat_uninit (sretPtr + 0x71#64) 7 (by sep_cancel; exact Entails.rfl) fun pad7 hpad7 => ?_
  sym_steps to 0x7c0
  have hf8_val : leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice (pkBs.take 7) 0 4) 0) =
      pkBs.take 4 := by
    rw [readSlice_eq_drop_take _ _ _ (by simp [hpk32]), List.drop_zero, List.take_take,
        Nat.min_eq_left (by decide), leBytes32_word32_len4 (by simp [hpk32])]
  rw [hf8_val]
  refine Reaches.bupd_left
    (Entails.trans (by sep_perm : _ ⊢ ptsTo (sretPtr + 0x38#64) .full (pkBs.take 4) ∗ _)
      (Entails.trans (sepConj_mono_left _ (pk_lo_split4 (sretPtr + 0x38#64) pkBs hpk32))
        (bupd_frame_r _ _))) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  uninit_join (sretPtr + 0x3b#64), [1, 3]
  sym_steps to 0x814
  -- Normalize all 9 written `PublicKey` slices and join via `pk_join9`.
  have hsl_3b : leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice (pkBs.take 7) 3 4) 0) =
      (pkBs.drop 3).take 4 := by
    rw [readSlice_eq_drop_take _ _ _ (by simp [hpk32]), drop_take_take_eq (by decide),
        leBytes32_word32_len4 (by simp [hpk32])]
  have hsl_41 : leBytes32 (word32OfBytesLE ((pkBs.drop 9).take 4) 0) = (pkBs.drop 9).take 4 :=
    leBytes32_word32_len4 (by simp [hpk32])
  have hsl_45 : leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64
      (word16OfBytesLE ((pkBs.drop 13).take 2) 0))) = (pkBs.drop 13).take 2 := by
    rw [show ∀ x : BitVec 16, BitVec.truncate 16 (BitVec.zeroExtend 64 x) = x from fun _ => by bv_omega]
    exact leBytes16_word16_len2 (by simp [hpk32])
  have hsl_47 : leBytes64 (word64OfBytesLE ((pkBs.drop 15).take 8) 0) = (pkBs.drop 15).take 8 :=
    leBytes64_word64_len8 (by simp [hpk32])
  have hsl_4f : leBytes64 (word64OfBytesLE ((pkBs.drop 23).take 8) 0) = (pkBs.drop 23).take 8 :=
    leBytes64_word64_len8 (by simp [hpk32])
  have hsl_57 : [((pkBs.drop 31).take 1).getD 0 0#8] = (pkBs.drop 31).take 1 := by
    rw [show ((pkBs.drop 31).take 1).getD 0 0#8 = pkBs.getD 31 0#8 by simp [List.getD, hpk32]]
    exact pk_getD_eq_drop_take1 (by omega)
  have hver_tr : BitVec.truncate 8 (BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 verByte >>> 4))) = verByte >>> 4 := by bv_omega
  have htr8_64 : ∀ x : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 64 x) = x := fun _ => by bv_omega
  simp only [htr8_64]
  rw [hsl_3b, pk_getD_eq_drop_take1 (bs := pkBs) (i := 7) (by omega),
      pk_getD_eq_drop_take1 (bs := pkBs) (i := 8) (by omega),
      hsl_41, hsl_45, hsl_47, hsl_4f, hsl_57]
  rw [hver_tr]
  sep_rw [pk_join9 (sretPtr + 0x38#64) pkBs hpk32]
  sep_rw [pack_bug13_sret m.Block sretPtr pqBuf ctBoxPtr canBoxPtr adBoxPtr pqCap
    pqBs ctBs adBs canonBs pad7 pk ctr prevCtr (verByte >>> 4)
    hsret120 hpad7 hpqPos hpqLe hpq63 hpqNe hpqBnd ctBoxLen canBoxLen adBoxLen
    sm hsm_ver hsm_pk hsm_ctr hsm_prev hsm_ct hsm_pq hsm_ser hsm_ad]
  sym_branch hrk_z
  · exfalso; exact ofNat64_ne_zero (by omega) (by omega) (beq_iff_eq.mp hrk_z)
  sym_steps
  have hrk_uninit : (ptsTo rkBuf .full rkBs ∗
      ptsToUninit (rkBuf + BitVec.ofNat 64 rkBs.length) (rkCap - rkBs.length)) ⊢
      |==> ptsToUninit rkBuf rkCap := by
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full rkBuf rkBs))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    conv_rhs => rw [show rkCap = rkBs.length + (rkCap - rkBs.length) by omega,
                    ptsToUninit_add (by omega)]
    exact Entails.rfl
  refine Reaches.bupd_left
    (Entails.trans (by sep_perm : _ ⊢ (ptsTo rkBuf .full rkBs ∗
        ptsToUninit (rkBuf + BitVec.ofNat 64 rkBs.length) (rkCap - rkBs.length)) ∗ _)
      (Entails.trans (sepConj_mono_left _ hrk_uninit) (bupd_frame_r _ _))) ?_
  sym_call (env.hdealloc rkBuf rkCap pa6 sa6)
  have hsimd4 := simd9To15_step hsimd4 hcs
  sym_steps to 0x494
  forget_slot (fb + 8#64), 8; forget_slot (fb + 0x14#64), 4; forget_slot (fb + 0x18#64), 8
  forget_slot (fb + 0x24#64), 4; forget_slot (fb + 0x28#64), 8; forget_slot (fb + 0x30#64), 8
  forget_slot (fb + 0x38#64), 4; forget_slot (fb + 0xe0#64), 8; forget_slot (fb + 0xe8#64), 1
  forget_slot (fb + 0xf0#64), 4; forget_slot (fb + 0xf4#64), 2; forget_slot (fb + 0xf8#64), 7
  forget_slot (fb + 0x1e0#64), 8; forget_slot (fb + 0x1e8#64), 8
  forget_slot (fb + 0x1f0#64), 16; forget_slot (fb + 0x200#64), 16
  forget_slot (fb + 0x210#64), 16; forget_slot (fb + 0x220#64), 16
  forget_slot (fb + 0x230#64), 16; forget_slot (fb + 0x240#64), 16
  uninit_join fb, [8, 8, 4, 4, 8, 4, 4, 8, 8, 4, 4]
  uninit_join (fb + 0xe0#64), [8, 1, 7, 4, 2, 2, 7, 1]
  simp only [Nat.reduceAdd]
  sep_rw [bug13_reclaim_frame fb rfl (by omega) hsp0.2.2]
  have hsp_back : fb + 592#64 = rb0.sp := by dsimp [fb]; bv_omega
  rcases hsimd4 with ⟨dv9, dv10, dv11, dv12, dv13, dv14, dv15⟩
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ pa6)
  refine Entails.trans ?_ (sepExists_intro _ sa6)
  exact pure_sepConj_intro_left ⟨by omega, by omega⟩ (by sep_perm)

private theorem stage3a_drop_and_box {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (env : Bug13TryFromEnv (ctx := ctx) m)
    (rb0 rb3 : MachineRegs) (reqStack : Nat)
    (sretPtr rkBuf ctBuf pqBuf adBuf : BitVec 64) (verByte : BitVec 8)
    (rkCap ctCap pqCap adCap rkLen : Nat) (ctBs pqBs adBs : List (BitVec 8))
    (pk : PublicKey) (ctr prevCtr : BitVec 32) (pa3 sa3 : Nat)
    (rest : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ smTryFromStackNeed m ≤ reqStack ∧ reqStack ≤ rb0.sp.toNat)
    (hsp3 : rb3.sp = rb0.sp - 0x250#64) (hx29 : rb3.x29 = (rb0.sp - 0x250#64) + 0x1f0#64)
    (hx19 : rb3.x19 = sretPtr) (hx21 : rb3.x21 = speTagBaseWord + 2#64)
    (hx22 : rb3.x22 = BitVec.ofNat 64 adCap) (hx23 : rb3.x23 = BitVec.ofNat 64 pqCap)
    (hx24 : rb3.x24 = verByte.zeroExtend 64) (hx26 : rb3.x26 = BitVec.ofNat 64 rkCap)
    (hx28 : rb3.x28 = BitVec.ofNat 64 ctCap)
    (hsimd3 : LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 rb3)
    (hctPos : 0 < ctBs.length) (hctLe : ctBs.length ≤ ctCap) (hct63 : ctCap < 2 ^ 63)
    (hctNe : ctBuf ≠ 0#64) (hctBnd : ctBuf.toNat + ctCap ≤ 2 ^ 64) (hctMax : ctBs.length ≤ MAX_MALLOC_REQ)
    (hpq63 : pqCap < 2 ^ 63)
    (hadPos : 0 < adBs.length) (hadLe : adBs.length ≤ adCap) (had63 : adCap < 2 ^ 63)
    (hadNe : adBuf ≠ 0#64) (hadBnd : adBuf.toNat + adCap ≤ 2 ^ 64) (hadMax : adBs.length ≤ MAX_MALLOC_REQ)
    (hpa_bud : vecIntoBoxedPhysCost ctBs + vecIntoBoxedPhysCost adBs ≤ pa3)
    (hsa_bud : vecIntoBoxedSlotsCost ctBs + vecIntoBoxedSlotsCost adBs ≤ sa3)
    (hcont : ∀ (rb4 : MachineRegs) (ctBoxPtr ctBoxLen adBoxPtr adBoxLen : BitVec 64)
      (pa5 sa5 : Nat),
      let fb := rb0.sp - 0x250#64
      let pkBs := pk.bytes.toList
      rb4.sp = fb → rb4.x29 = fb + 0x1f0#64 → rb4.x19 = sretPtr →
      rb4.x20 = BitVec.ofNat 64 pqCap → rb4.x21 = BitVec.ofNat 64 pqBs.length →
      rb4.x22 = adBoxLen → rb4.x23 = ctBoxLen → rb4.x24 = verByte.zeroExtend 64 →
      rb4.x25 = adBoxPtr → rb4.x26 = BitVec.ofNat 64 rkCap →
      rb4.x27 = (pkBs.getD 7 0#8).zeroExtend 64 → rb4.x28 = pqBuf →
      LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 rb4 →
      pa3 - vecIntoBoxedPhysCost ctBs - vecIntoBoxedPhysCost adBs ≤ pa5 →
      sa3 - vecIntoBoxedSlotsCost ctBs - vecIntoBoxedSlotsCost adBs ≤ sa5 →
      Reaches onExit (pl.atomAddr bug13SmTryFromAtom.id + 0x798#64)
        (ctx ∗ regsOwn rb4 ∗ StackBelow fb (reqStack - 592) ∗
         ptsToUninit fb 8 ∗ ptsToU64 (fb + 8#64) .full ctBoxPtr ∗
         ptsToUninit (fb + 0x10#64) 4 ∗
         ptsToU32 (fb + 0x14#64) .full ((pkBs.getD 8 0#8).zeroExtend 32) ∗
         ptsTo (fb + 0x18#64) .full ((pkBs.drop 15).take 8) ∗
         ptsToUninit (fb + 0x20#64) 4 ∗ ptsToU32 (fb + 0x24#64) .full ctr ∗
         ptsToU64 (fb + 0x28#64) .full (BitVec.ofNat 64 pqBs.length) ∗
         ptsToU64 (fb + 0x30#64) .full rkBuf ∗
         ptsToU32 (fb + 0x38#64) .full prevCtr ∗ ptsToUninit (fb + 0x3c#64) 4 ∗
         ptsToUninit (fb + 0x40#64) 0x70 ∗
         ptsTo (fb + 0xe0#64) .full ((pkBs.drop 23).take 8) ∗
         ptsTo (fb + 0xe8#64) .full ((pkBs.drop 31).take 1) ∗
         ptsToUninit (fb + 0xe9#64) 7 ∗
         ptsTo (fb + 0xf0#64) .full ((pkBs.drop 9).take 4) ∗
         ptsTo (fb + 0xf4#64) .full ((pkBs.drop 13).take 2) ∗
         ptsToUninit (fb + 0xf6#64) 2 ∗
         ptsTo (fb + 0xf8#64) .full (pkBs.take 7) ∗ ptsToUninit (fb + 0xff#64) 1 ∗
         ptsToUninit (fb + 0x100#64) 0x18 ∗ ptsToUninit (fb + 0x128#64) 0x70 ∗
         ptsToU64 (fb + 0x1e8#64) .full pqBuf ∗
         LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn m.Block ctBoxPtr ctBoxLen ctBs ∗
         LibsignalBinary.Proofs.Protocol.AllocGrow.BoxSliceRetOwn m.Block adBoxPtr adBoxLen adBs ∗
         m.Heap pa5 sa5 ∗ rest) post) :
    let fb := rb0.sp - 0x250#64
    Reaches onExit (pl.atomAddr bug13SmTryFromAtom.id + 0x5a0#64)
      (ctx ∗ regsOwn rb3 ∗ StackBelow fb (reqStack - 592) ∗
       ptsToUninit fb 0x28 ∗
       ptsTo (fb + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length) ++ leBytes64 rkBuf) ∗
       ptsToU64 (fb + 0x38#64) .full adBuf ∗
       ProtoWireSignalMessageAt (fb + 0x40#64) .full
         (bug13WireHdr rkCap rkBuf rkLen ctCap ctBuf ctBs.length
           pqCap pqBuf pqBs.length adCap adBuf adBs.length ctr prevCtr) ∗
       ptsToUninit (fb + 0xe0#64) 0x20 ∗ ptsToUninit (fb + 0x100#64) 0x18 ∗
       CurvePubKeyResultOwn (fb + 0x128#64) .full (.ok pk) ∗
       ptsToUninit (fb + 0x150#64) 0x48 ∗
       ptsToU64 (fb + 0x1e8#64) .full pqBuf ∗
       ptsTo ctBuf .full ctBs ∗ ptsToUninit (ctBuf + BitVec.ofNat 64 ctBs.length) (ctCap - ctBs.length) ∗
       m.Block ctBuf ctCap ∗
       ptsTo adBuf .full adBs ∗ ptsToUninit (adBuf + BitVec.ofNat 64 adBs.length) (adCap - adBs.length) ∗
       m.Block adBuf adCap ∗
       m.Heap pa3 sa3 ∗ rest) post := by
  intro fb
  have hcode := env.hcode; have hst := smTryFromStackNeed_bounds m
  have hfb_bnd : fb.toNat + 592 ≤ 2 ^ 64 := by dsimp [fb]; bv_omega
  have hfb_align : fb.toNat % 16 = 0 := by dsimp [fb]; bv_omega
  have hrb3 : rb3 = { rb3 with
      x19 := sretPtr, x21 := speTagBaseWord + 2#64,
      x22 := BitVec.ofNat 64 adCap, x23 := BitVec.ofNat 64 pqCap, x24 := verByte.zeroExtend 64,
      x26 := BitVec.ofNat 64 rkCap, x28 := BitVec.ofNat 64 ctCap,
      x29 := fb + 0x1f0#64, sp := fb } := by
    cases rb3
    dsimp only at hx19 hx21 hx22 hx23 hx24 hx26 hx28 hx29 hsp3
    rw [hx19, hx21, hx22, hx23, hx24, hx26, hx28, hx29, hsp3]
  rw [hrb3] at hsimd3 ⊢
  have hven5FC := env.hno_ven 0x5fc; have hven624 := env.hno_ven 0x624
  have hven63C := env.hno_ven 0x63c; have hven67C := env.hno_ven 0x67c
  dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
  sym_open_inv as ⟨pkPad7, _, hpkPad7, _⟩
  let pkBs := pk.bytes.toList
  have hpk32 : pkBs.length = 32 := pk.bytes.toList_length
  uninit_split (fb + 0x150#64), [8, 0x40]
  refine reaches_mat_uninit (fb + 0x150#64) 8 (by sep_cancel; exact Entails.rfl) fun spePad8 hspePad8 => ?_
  let pl40_2 := pkBs.drop 7 ++ pkPad7 ++ spePad8
  have hpl40_2 : pl40_2.length = 40 := by simp [pl40_2, hpk32, hpkPad7, hspePad8]
  have hpk_repack :
      (ptsToU8 (fb + 0x128#64) .full 0#8 ∗ ptsTo (fb + 0x128#64 + 1#64) .full pkBs ∗
       ptsTo (fb + 0x128#64 + 33#64) .full pkPad7 ∗ ptsTo (fb + 0x150#64) .full spePad8) ⊢
      ptsTo (fb + 0x128#64) .full (0#8 :: pkBs.take 7) ∗ ptsTo (fb + 0x130#64) .full pl40_2 := by
    have hsplit : ptsTo (fb + 0x128#64 + 1#64) .full pkBs =
        (ptsTo (fb + 0x129#64) .full (pkBs.take 7) ∗ ptsTo (fb + 0x130#64) .full (pkBs.drop 7)) := by
      have h := ptsTo_append (addr := fb + 0x129#64) (dq := .full)
        (bs1 := pkBs.take 7) (bs2 := pkBs.drop 7) (by simp; omega)
      rw [show (pkBs.take 7).length = 7 by simp; omega, List.take_append_drop] at h
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
    have h8 : (ptsToU8 (fb + 0x128#64) .full 0#8 ∗ ptsTo (fb + 0x129#64) .full (pkBs.take 7)) =
        ptsTo (fb + 0x128#64) .full (0#8 :: pkBs.take 7) := by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        (peel_byte (p := fb + 0x128#64) (dq := .full) (b := 0#8) (rest := pkBs.take 7) (by simp; omega)).symm
    have h40 : (ptsTo (fb + 0x130#64) .full (pkBs.drop 7) ∗
        ptsTo (fb + 0x128#64 + 33#64) .full pkPad7 ∗ ptsTo (fb + 0x150#64) .full spePad8) =
        ptsTo (fb + 0x130#64) .full pl40_2 := by
      have h1 := ptsTo_append (addr := fb + 0x130#64) (dq := .full)
        (bs1 := pkBs.drop 7) (bs2 := pkPad7) (by simp [hpk32, hpkPad7])
      have h2 := ptsTo_append (addr := fb + 0x130#64) (dq := .full)
        (bs1 := pkBs.drop 7 ++ pkPad7) (bs2 := spePad8) (by simp [hpk32, hpkPad7, hspePad8])
      simp only [List.length_append, List.length_drop, hpk32, hpkPad7, Nat.reduceSub, Nat.reduceAdd,
        BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
      rw [show fb + 0x128#64 + 33#64 = fb + 329#64 by bv_omega, ← sepConj_assoc, ← h1, ← h2]
    rw [hsplit]; exact Entails.trans (by sep_perm) (sepConj_mono (Entails.of_eq h8) (Entails.of_eq h40))
  sep_rw [hpk_repack]
  uninit_split fb, [8, 8, 4, 4, 8, 4, 4]
  uninit_split (fb + 0xe0#64), [8, 1, 7, 4, 2, 2, 4, 3, 1]
  have hhdr_open : ProtoWireSignalMessageAt (fb + 0x40#64) .full
      (bug13WireHdr rkCap rkBuf rkLen ctCap ctBuf ctBs.length
        pqCap pqBuf pqBs.length adCap adBuf adBs.length ctr prevCtr) ⊢
      ptsToU64 (fb + 0x40#64) .full (BitVec.ofNat 64 rkCap) ∗
      ptsToU64 (fb + 0x48#64) .full rkBuf ∗
      ptsToU64 (fb + 0x50#64) .full (BitVec.ofNat 64 rkLen) ∗
      ptsToU64 (fb + 0x58#64) .full (BitVec.ofNat 64 ctCap) ∗
      ptsTo (fb + 0x60#64) .full (leBytes64 ctBuf ++ leBytes64 (BitVec.ofNat 64 ctBs.length)) ∗
      ptsToU64 (fb + 0x70#64) .full (BitVec.ofNat 64 pqCap) ∗
      ptsToU64 (fb + 0x78#64) .full pqBuf ∗
      ptsToU64 (fb + 0x80#64) .full (BitVec.ofNat 64 pqBs.length) ∗
      ptsToU64 (fb + 0x88#64) .full (BitVec.ofNat 64 adCap) ∗
      ptsTo (fb + 0x90#64) .full (leBytes64 adBuf ++ leBytes64 (BitVec.ofNat 64 adBs.length)) ∗
      ptsTo (fb + 0xa0#64) .full (leBytes32 1#32 ++ leBytes32 ctr) ∗
      ptsTo (fb + 0xa8#64) .full (leBytes32 1#32 ++ leBytes32 prevCtr) := by
    refine Entails.trans (msgHdr_open (fb + 0x40#64) .full _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
    simp only [ptsToU64_pair_split, ptsToU32_pair_split, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [hhdr_open]
  sym_steps to 0x5c0
  have hf8_v : leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice (pkBs.take 7) 0 4) 0) =
      pkBs.take 4 := by
    rw [readSlice_eq_drop_take _ _ _ (by simp [hpk32]), List.drop_zero,
        List.take_take, Nat.min_eq_left (by decide), leBytes32_word32_len4 (by simp [hpk32])]
  rw [hf8_v]
  refine Reaches.bupd_left
    (Entails.trans (by sep_perm : _ ⊢ ptsTo (fb + 0xf8#64) .full (pkBs.take 4) ∗ _)
      (Entails.trans (sepConj_mono_left _ (pk_lo_split4 (fb + 0xf8#64) pkBs hpk32))
        (bupd_frame_r _ _))) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  uninit_join (fb + 0xfb#64), [1, 3]
  sym_steps to 0x5fc
  have hfb_v : leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice (pkBs.take 7) 3 4) 0) =
      (pkBs.drop 3).take 4 := by
    rw [readSlice_eq_drop_take _ _ _ (by simp [hpk32]),
        drop_take_take_eq (by decide), leBytes32_word32_len4 (by simp [hpk32])]
  rw [hfb_v]
  have hf8_join : (ptsTo (fb + 0xf8#64) .full (pkBs.take 3) ∗
      ptsTo (fb + 0xfb#64) .full ((pkBs.drop 3).take 4)) =
      ptsTo (fb + 0xf8#64) .full (pkBs.take 7) := by
    have h := (ptsTo_append (addr := fb + 0xf8#64) (dq := .full)
      (bs1 := pkBs.take 3) (bs2 := (pkBs.drop 3).take 4) (by simp; omega)).symm
    rw [show (pkBs.take 3).length = 3 by simp; omega,
        show pkBs.take 3 ++ (pkBs.drop 3).take 4 = pkBs.take 7 by
          rw [← List.take_append_drop 3 (pkBs.take 7), List.take_take, Nat.min_eq_left (by decide),
              List.drop_take]] at h
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  sep_rw [Entails.of_eq hf8_join]
  sep_rw [spe_copy2_pack m.Block (fb + 0x128#64) (by dsimp [fb]; bv_omega) pl40_2 hpl40_2]
  sym_call (env.hdropSpe (fb + 0x128#64) (.copy 2 pl40_2) pa3 sa3)
  have hsimd3 := simd9To15_step hsimd3 hcs
  uninit_split (fb + 0x128#64), [8, 40]
  refine reaches_mat_uninit (fb + 0x130#64) 40 (by sep_cancel; exact Entails.rfl) fun pl40_3 hpl40_3 => ?_
  have h38_u : ptsToU64 (fb + 0x38#64) .full adBuf ⊢
      |==> (ptsToUninit (fb + 0x38#64) 4 ∗ ptsToUninit (fb + 0x3c#64) 4) := by
    refine Entails.trans (ptsTo_uninit_of_full (fb + 0x38#64) (leBytes64 adBuf)) (bupd_mono ?_)
    simp only [AtomSep.Pure.leBytes64_length]
    rw [show (8 : Nat) = 4 + 4 by decide, ptsToUninit_add (by decide), BitVec.add_assoc]; exact Entails.rfl
  refine Reaches.bupd_left
    (Entails.trans (by sep_perm : _ ⊢ ptsToU64 (fb + 0x38#64) .full adBuf ∗ _)
      (Entails.trans (sepConj_mono_left _ h38_u) (bupd_frame_r _ _))) ?_
  sym_steps
  sym_branch hct_m1
  · exfalso; rw [cap_cmn1_ne_true hct63] at hct_m1; cases hct_m1
  sym_steps
  sep_rw [spe_copy2_pack m.Block (fb + 0x128#64) (by dsimp [fb]; bv_omega) pl40_3 hpl40_3]
  sym_call (env.hdropSpe (fb + 0x128#64) (.copy 2 pl40_3) pa3 sa3)
  have hsimd3 := simd9To15_step hsimd3 hcs
  uninit_split (fb + 0x100#64), [8, 16]
  sym_steps
  rw [AtomSep.Pure.leBytes128_append]
  sep_rw [pack_rustVec m.Block (fb + 0x100#64) ctBuf ctCap ctBs (by dsimp [fb]; bv_omega)
    hctPos hctLe hct63 hctNe hctBnd]
  sym_call (env.hintoBoxed (fb + 0x100#64) ctBs pa3 sa3)
  have hsimd3 := simd9To15_step hsimd3 hcs
  sym_open_inv as ⟨pa4, sa4, hpa4, hsa4⟩
  set ctBoxPtr := rb_ret.x0; set ctBoxLen := rb_ret.x1
  uninit_split (fb + 0x128#64), [8, 16, 24]
  rw [ptsToU64_pair_split]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps
  sym_branch had_m1
  · exfalso; rw [cap_cmn1_ne_true had63] at had_m1; cases had_m1
  sym_steps
  rw [AtomSep.Pure.leBytes128_append]
  sep_rw [pack_rustVec m.Block (fb + 0x128#64) adBuf adCap adBs (by dsimp [fb]; bv_omega)
    hadPos hadLe had63 hadNe hadBnd]
  sym_call (env.hintoBoxed (fb + 0x128#64) adBs pa4 sa4)
  have hsimd3 := simd9To15_step hsimd3 hcs
  sym_open_inv as ⟨pa5, sa5, hpa5, hsa5⟩
  set adBoxPtr := rb_ret.x0; set adBoxLen := rb_ret.x1
  sym_steps to 0x798
  -- Forget the `fb + 0x40..0xb0` header copy and normalize all spilled `pkBs` slices with `list_solve`.
  forget_slot (fb + 0x40#64), 8; forget_slot (fb + 0x48#64), 8; forget_slot (fb + 0x50#64), 8
  forget_slot (fb + 0x58#64), 8; forget_slot (fb + 0x60#64), 8; forget_slot (fb + 0x68#64), 8
  forget_slot (fb + 0x70#64), 8; forget_slot (fb + 0x78#64), 8; forget_slot (fb + 0x80#64), 8
  forget_slot (fb + 0x88#64), 8; forget_slot (fb + 0x90#64), 16; forget_slot (fb + 0xa0#64), 8
  forget_slot (fb + 0xa8#64), 8
  uninit_join (fb + 0x40#64), [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 8, 8]
  uninit_join (fb + 0x128#64), [24, 24, 0x40]
  simp only [Nat.reduceAdd]
  have hpq_ne : (BitVec.ofNat 64 pqCap + 1#64 != 0#64) = true := by
    have h : BitVec.ofNat 64 pqCap + 1#64 ≠ 0#64 := by bv_omega
    simp [h]
  have hpq_eq : (BitVec.ofNat 64 pqCap + 1#64 == 0#64) = false := cap_cmn1_ne_true hpq63
  have hprev_c : (BitVec.truncate 32 (1#64 : BitVec 64) != BitVec.truncate 32 (0#64 : BitVec 64)) = true := rfl
  have hprev_t : BitVec.truncate 32 (BitVec.zeroExtend 64 prevCtr) = prevCtr := by bv_omega
  have hs18 : leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice pl40_2 8 16) 0) =
      (pkBs.drop 15).take 8 := by
    dsimp [pl40_2]
    rw [readSlice_pk40 hpk32 (by decide), leBytes64_word64_len16_0 (by simp [hpk32]),
        List.take_take, Nat.min_eq_left (by decide)]
  have hse0 : leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice pl40_2 8 16) 8) =
      (pkBs.drop 23).take 8 := by
    dsimp [pl40_2]
    rw [readSlice_pk40 hpk32 (by decide), leBytes64_word64_len16_8 (by simp [hpk32]),
        List.drop_take, List.drop_drop]
  have hse8 : [BitVec.truncate 8 (BitVec.zeroExtend 64
      ((AtomSep.Pure.readSlice pl40_2 24 1).getD 0 0#8))] = (pkBs.drop 31).take 1 := by
    rw [show ∀ x : BitVec 8, BitVec.truncate 8 (BitVec.zeroExtend 64 x) = x from fun _ => by bv_omega]
    dsimp [pl40_2]; rw [readSlice_pk40 hpk32 (by decide)]
    rw [show ((pkBs.drop 31).take 1).getD 0 0#8 = pkBs.getD 31 0#8 by simp [List.getD, hpk32]]
    exact pk_getD_eq_drop_take1 (by omega)
  have hsf0 : leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice pl40_2 2 4) 0) =
      (pkBs.drop 9).take 4 := by
    dsimp [pl40_2]; rw [readSlice_pk40 hpk32 (by decide), leBytes32_word32_len4 (by simp [hpk32])]
  have hsf4 : leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64
      (word16OfBytesLE (AtomSep.Pure.readSlice pl40_2 6 2) 0))) = (pkBs.drop 13).take 2 := by
    rw [show ∀ x : BitVec 16, BitVec.truncate 16 (BitVec.zeroExtend 64 x) = x from fun _ => by bv_omega]
    dsimp [pl40_2]; rw [readSlice_pk40 hpk32 (by decide), leBytes16_word16_len2 (by simp [hpk32])]
  have hs14_raw : (AtomSep.Pure.readSlice pl40_2 1 1).getD 0 0#8 = pkBs.getD 8 0#8 := by
    dsimp [pl40_2]; rw [readSlice_pk40 hpk32 (by decide)]; simp [List.getD, hpk32]
  have hx27_eq : BitVec.zeroExtend 64 ((AtomSep.Pure.readSlice pl40_2 0 1).getD 0 0#8) =
      (pkBs.getD 7 0#8).zeroExtend 64 := by
    have h1 : (AtomSep.Pure.readSlice pl40_2 0 1).getD 0 0#8 = pkBs.getD 7 0#8 := by
      dsimp [pl40_2]; rw [readSlice_pk40 hpk32 (by decide)]; simp [List.getD, hpk32]
    rw [h1]
  simp only [hpq_ne, hpq_eq, Bool.false_eq_true, hprev_c, ↓reduceIte, hprev_t]
  rw [hs18, hse0, hse8, hsf0, hsf4, hs14_raw]
  sym_bind_regs r798
  refine Reaches.mono_pre ?_ (hcont r798 ctBoxPtr ctBoxLen adBoxPtr adBoxLen pa5 sa5
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [r798]; exact hx27_eq)
    (by simp [r798]) hsimd3 (by omega) (by omega))
  rw [ptsToU64_pair_split (fb + 0x28#64)]
  dsimp only [ptsToU64, ptsToU32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

/-! ## 7. Stage 2: Canonicalization, Re-Encode, MAC Append, & `PublicKey::deserialize` -/

private theorem stage2b_mac_and_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (env : Bug13TryFromEnv (ctx := ctx) m)
    (rb0 r508 : MachineRegs) (reqStack : Nat)
    (sretPtr slicePtr canBuf rkBuf : BitVec 64) (dqSlice : Dfrac)
    (verByte : BitVec 8) (rkCap ctCap pqCap adCap pqLen : Nat)
    (rkBs letProto mac8 : List (BitVec 8)) (pk : PublicKey) (pa3 sa3 : Nat)
    (rest : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ smTryFromStackNeed m ≤ reqStack ∧ reqStack ≤ rb0.sp.toNat)
    (hsp : r508.sp = rb0.sp - 0x250#64) (hx29 : r508.x29 = (rb0.sp - 0x250#64) + 0x1f0#64)
    (hx19 : r508.x19 = sretPtr)
    (hx20 : r508.x20 = BitVec.ofNat 64 (verByte :: (letProto ++ mac8)).length)
    (hx21 : r508.x21 = slicePtr) (hx22 : r508.x22 = BitVec.ofNat 64 adCap)
    (hx23 : r508.x23 = BitVec.ofNat 64 pqCap) (hx24 : r508.x24 = verByte.zeroExtend 64)
    (hx26 : r508.x26 = BitVec.ofNat 64 rkCap) (hx27 : r508.x27 = BitVec.ofNat 64 rkBs.length)
    (hx28 : r508.x28 = BitVec.ofNat 64 ctCap)
    (hsimd : LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 r508)
    (hcanNe : canBuf ≠ 0#64) (hcanBnd : canBuf.toNat + (verByte :: (letProto ++ mac8)).length ≤ USER_VA_LIMIT)
    (hrkLe : rkBs.length ≤ rkCap) (hrk63 : rkCap < 2 ^ 63) (hrkLenBnd : rkBuf.toNat + rkBs.length ≤ 2 ^ 64)
    (hpkDes : PublicKey.deserialize rkBs = .ok pk) (hmac8 : mac8.length = 8)
    (hletLen : letProto.length < 2 ^ 62)
    (hcont : ∀ r5a0 : MachineRegs,
      let fb := rb0.sp - 0x250#64
      let canonVer := (((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion)
      r5a0.sp = fb → r5a0.x29 = fb + 0x1f0#64 → r5a0.x19 = sretPtr →
      r5a0.x21 = speTagBaseWord + 2#64 → r5a0.x22 = BitVec.ofNat 64 adCap →
      r5a0.x23 = BitVec.ofNat 64 pqCap → r5a0.x24 = verByte.zeroExtend 64 →
      r5a0.x26 = BitVec.ofNat 64 rkCap → r5a0.x28 = BitVec.ofNat 64 ctCap →
      LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 r5a0 →
      Reaches onExit (pl.atomAddr bug13SmTryFromAtom.id + 0x5a0#64)
        (ctx ∗ regsOwn r5a0 ∗ StackBelow fb (reqStack - 592) ∗
         ptsTo (fb + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 pqLen) ++ leBytes64 rkBuf) ∗
         VecU8CapOwn (fb + 0xc8#64) canBuf (verByte :: (letProto ++ mac8)).length
           (canonVer :: (letProto ++ mac8)) ∗
         CurvePubKeyResultOwn (fb + 0x128#64) .full (.ok pk) ∗
         ptsToUninit (fb + 0x150#64) 0x48 ∗
         ptsTo slicePtr dqSlice (verByte :: (letProto ++ mac8)) ∗
         ptsTo rkBuf .full rkBs ∗ m.Heap pa3 sa3 ∗ rest) post) :
    let fb := rb0.sp - 0x250#64
    let bs := verByte :: (letProto ++ mac8)
    let canonVer := (((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion)
    Reaches onExit (pl.atomAddr bug13SmTryFromAtom.id + 0x508#64)
      (ctx ∗ regsOwn r508 ∗ StackBelow fb (reqStack - 592) ∗
       ptsTo (fb + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 pqLen) ++ leBytes64 rkBuf) ∗
       VecU8CapOwn (fb + 0xc8#64) canBuf bs.length ([canonVer] ++ letProto) ∗
       ptsToU64 (fb + 0x128#64) .full 0#64 ∗
       ptsToUninit (fb + 0x130#64) 40 ∗ ptsToUninit (fb + 0x158#64) 0x40 ∗
       ptsTo slicePtr dqSlice bs ∗ ptsTo rkBuf .full rkBs ∗ m.Heap pa3 sa3 ∗ rest) post := by
  intro fb bs canonVer
  have hcode := env.hcode; have hst := smTryFromStackNeed_bounds m
  have hfb_bnd : fb.toNat + 592 ≤ 2 ^ 64 := by dsimp [fb]; bv_omega
  have hfb_align : fb.toNat % 16 = 0 := by dsimp [fb]; bv_omega
  have hbs_len : bs.length = 1 + letProto.length + 8 := by simp [bs, hmac8]; omega
  have hrb : r508 = { r508 with
      x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length,
      x21 := slicePtr, x22 := BitVec.ofNat 64 adCap, x23 := BitVec.ofNat 64 pqCap,
      x24 := verByte.zeroExtend 64, x26 := BitVec.ofNat 64 rkCap,
      x27 := BitVec.ofNat 64 rkBs.length, x28 := BitVec.ofNat 64 ctCap,
      x29 := fb + 0x1f0#64, sp := fb } := by
    cases r508
    dsimp only at hx19 hx20 hx21 hx22 hx23 hx24 hx26 hx27 hx28 hx29 hsp
    rw [hx19, hx20, hx21, hx22, hx23, hx24, hx26, hx27, hx28, hx29, hsp]
  rw [hrb] at hsimd ⊢
  have hven558 := env.hno_ven 0x558; have hven568 := env.hno_ven 0x568
  have hcan_unp : VecU8CapOwn (fb + 0xc8#64) canBuf bs.length ([canonVer] ++ letProto) ⊢
      ptsToU64 (fb + 0xc8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (fb + 0xd0#64) .full canBuf ∗
      ptsToU64 (fb + 0xd8#64) .full (BitVec.ofNat 64 (1 + letProto.length)) ∗
      ptsTo canBuf .full (canonVer :: letProto) ∗
      ptsToUninit (canBuf + BitVec.ofNat 64 (1 + letProto.length)) 8 := by
    unfold VecU8CapOwn; refine pure_sepConj_elim_left fun _ => ?_
    simp only [List.cons_append, List.nil_append, List.length_cons,
      show 1 + letProto.length = letProto.length + 1 by omega,
      show bs.length - (letProto.length + 1) = 8 by omega, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  have hslice_sp : ptsTo slicePtr dqSlice bs =
      (ptsTo slicePtr dqSlice (verByte :: letProto) ∗
       ptsToU64 (slicePtr + BitVec.ofNat 64 (bs.length + 18446744073709551608)) dqSlice
         (word64OfBytesLE mac8 0)) := by
    rw [show slicePtr + BitVec.ofNat 64 (bs.length + 18446744073709551608) =
          slicePtr + BitVec.ofNat 64 (letProto.length + 1) by rw [hbs_len]; bv_omega]
    dsimp only [ptsToU64]; rw [leBytes64_word64_len8 hmac8]
    simpa only [List.cons_append, List.length_cons] using
      ptsTo_append (addr := slicePtr) (dq := dqSlice) (bs1 := verByte :: letProto) (bs2 := mac8)
        (by simp; omega)
  sep_rw [hcan_unp, Entails.of_eq hslice_sp]
  sym_steps
  sym_branch hmac_fit
  · exfalso
    have hsub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 (1 + letProto.length) = 8#64 := by
      rw [hbs_len]; bv_omega
    rw [hsub] at hmac_fit; simp at hmac_fit
  refine reaches_mat_uninit (fb + 0x130#64) 40 (by sep_cancel; exact Entails.rfl) fun pl40_1 hpl40_1 => ?_
  sym_steps to 0x530; sym_step; sym_steps
  sym_branch hrk_cmn1
  · exfalso; rw [cap_cmn1_ne_true hrk63] at hrk_cmn1; cases hrk_cmn1
  sym_steps
  rw [leBytes64_word64_len8 hmac8]
  have hcan_join :
      (ptsToU64 (fb + 0xc8#64) .full (BitVec.ofNat 64 bs.length) ∗
       ptsToU64 (fb + 0xd0#64) .full canBuf ∗
       ptsToU64 (fb + 0xd8#64) .full (BitVec.ofNat 64 (1 + letProto.length) + 8#64) ∗
       ptsTo canBuf .full (canonVer :: letProto) ∗
       ptsTo (canBuf + BitVec.ofNat 64 (1 + letProto.length)) .full mac8) ⊢
      VecU8CapOwn (fb + 0xc8#64) canBuf bs.length (canonVer :: (letProto ++ mac8)) := by
    have hbytes := (ptsTo_append (addr := canBuf) (dq := .full)
      (bs1 := canonVer :: letProto) (bs2 := mac8) (by simp; omega)).symm
    simp only [List.cons_append, List.length_cons] at hbytes
    rw [show BitVec.ofNat 64 (1 + letProto.length) + 8#64 =
          BitVec.ofNat 64 (canonVer :: (letProto ++ mac8)).length by simp [hmac8]; bv_omega]
    unfold VecU8CapOwn
    refine pure_sepConj_intro_left ⟨by dsimp [fb]; bv_omega, by simp [bs, hmac8],
      by omega, by omega, hcanNe, Nat.le_trans hcanBnd (by unfold USER_VA_LIMIT; omega)⟩ ?_
    rw [show bs.length - (canonVer :: (letProto ++ mac8)).length = 0 by simp [bs, hmac8],
        ptsToUninit_zero, sepConj_emp, ← hbytes]
    simp only [show 1 + letProto.length = letProto.length + 1 by omega,
      BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [hcan_join, Entails.of_eq hslice_sp.symm]
  have hx21_spe : (2#64 &&& 0xffffffffffff#64 ||| 0x8000#64 <<< 48) = speTagBaseWord + 2#64 := by decide
  try rw [hx21_spe]
  sep_rw [spe_copy2_pack m.Block (fb + 0x128#64) (by dsimp [fb]; bv_omega) pl40_1 hpl40_1]
  sym_call (env.hdropSpe (fb + 0x128#64) (.copy 2 pl40_1) pa3 sa3)
  have hsimd := simd9To15_step hsimd hcs
  have h128_40 : (ptsToUninit (fb + 0x128#64) 48 ∗ ptsToUninit (fb + 0x158#64) 0x40) =
      (ptsToUninit (fb + 0x128#64) 40 ∗ ptsToUninit (fb + 0x150#64) 0x48) := by
    rw [show (48 : Nat) = 40 + 8 by decide, ptsToUninit_add (by decide),
        show (0x48 : Nat) = 8 + 0x40 by decide, ptsToUninit_add (by decide),
        BitVec.add_assoc, BitVec.add_assoc, sepConj_assoc]; rfl
  sep_rw [Entails.of_eq h128_40]
  sym_steps
  sym_call (env.hpkDeser (fb + 0x128#64) rkBuf .full rkBs)
  have hsimd := simd9To15_step hsimd hcs
  rw [hpkDes]
  dsimp only [CurvePubKeyResultOwn]
  sym_open_inv as ⟨pad7, hpad7_bnd, hpad7_len⟩
  sym_steps to 0x5a0
  sym_bind_regs r5a0
  have hpk_re : (ptsToU8 (fb + 0x128#64) .full 0#8 ∗ PublicKeyAt (fb + 0x128#64 + 1#64) .full pk ∗
      ptsTo (fb + 0x128#64 + 33#64) .full pad7) ⊢ CurvePubKeyResultOwn (fb + 0x128#64) .full (.ok pk) := by
    unfold CurvePubKeyResultOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7)
    exact pure_sepConj_intro_left ⟨hpad7_bnd, hpad7_len⟩ Entails.rfl
  refine Reaches.mono_pre ?_ (hcont r5a0 rfl rfl rfl hx21_spe rfl rfl rfl rfl rfl hsimd)
  sep_rw [hpk_re]; sep_perm

private theorem stage2a_pack_and_encode {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (env : Bug13TryFromEnv (ctx := ctx) m)
    (rb0 rb2 : MachineRegs) (reqStack : Nat)
    (sretPtr slicePtr : BitVec 64) (verByte cByte pByte : BitVec 8)
    (rkBs ctBs pqBs adBs mac8 letProto : List (BitVec 8)) (pa2 sa2 : Nat)
    (rest : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ smTryFromStackNeed m ≤ reqStack ∧ reqStack ≤ rb0.sp.toNat)
    (hsp2 : rb2.sp = rb0.sp - 0x250#64) (hx29 : rb2.x29 = (rb0.sp - 0x250#64) + 0x1f0#64)
    (hx19 : rb2.x19 = sretPtr)
    (hx20 : rb2.x20 = BitVec.ofNat 64 (verByte :: (letProto ++ mac8)).length)
    (hx21 : rb2.x21 = slicePtr) (hx24 : rb2.x24 = verByte.zeroExtend 64) (hx27 : rb2.x27 = 0#64)
    (hsimd2 : LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 rb2)
    (hvHi : verByte.toNat ≤ 0x4f) (hc : cByte.toNat < 128) (hp : pByte.toNat < 128)
    (hrkPos : 0 < rkBs.length) (hrk128 : rkBs.length < 128)
    (hctPos : 0 < ctBs.length) (hct128 : ctBs.length < 128)
    (hpqPos : 0 < pqBs.length) (hpq128 : pqBs.length < 128)
    (hadPos : 0 < adBs.length) (had128 : adBs.length < 128) (hmac8 : mac8.length = 8)
    (hproto_eq : letProto =
      [0x0a#8, BitVec.ofNat 8 rkBs.length] ++ rkBs ++ [0x10#8, cByte, 0x18#8, pByte] ++
      [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
      [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
      [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs)
    (hpa_al : mallocPhysCost (verByte :: (letProto ++ mac8)).length ≤ pa2)
    (hsa_al : mallocSlotsCost (verByte :: (letProto ++ mac8)).length ≤ sa2)
    (hcont : ∀ (r508 : MachineRegs) (canBuf rkBuf ctBuf pqBuf adBuf : BitVec 64)
      (rkCap ctCap pqCap adCap : Nat),
      let fb := rb0.sp - 0x250#64
      let bs := verByte :: (letProto ++ mac8)
      let canonVer := (((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion)
      r508.sp = fb → r508.x29 = fb + 0x1f0#64 → r508.x19 = sretPtr →
      r508.x20 = BitVec.ofNat 64 bs.length → r508.x21 = slicePtr →
      r508.x22 = BitVec.ofNat 64 adCap → r508.x23 = BitVec.ofNat 64 pqCap →
      r508.x24 = verByte.zeroExtend 64 → r508.x26 = BitVec.ofNat 64 rkCap →
      r508.x27 = BitVec.ofNat 64 rkBs.length → r508.x28 = BitVec.ofNat 64 ctCap →
      LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 r508 →
      canBuf ≠ 0#64 → canBuf.toNat + bs.length ≤ USER_VA_LIMIT →
      rkBs.length ≤ rkCap → rkCap < 2 ^ 63 → rkBuf ≠ 0#64 → rkBuf.toNat + rkCap ≤ 2 ^ 64 →
      ctBs.length ≤ ctCap → ctCap < 2 ^ 63 → ctBuf ≠ 0#64 → ctBuf.toNat + ctCap ≤ 2 ^ 64 →
      pqBs.length ≤ pqCap → pqCap < 2 ^ 63 → pqBuf ≠ 0#64 → pqBuf.toNat + pqCap ≤ 2 ^ 64 →
      adBs.length ≤ adCap → adCap < 2 ^ 63 → adBuf ≠ 0#64 → adBuf.toNat + adCap ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr bug13SmTryFromAtom.id + 0x508#64)
        (ctx ∗ regsOwn r508 ∗ StackBelow fb (reqStack - 592) ∗
         ptsToUninit fb 0x28 ∗
         ptsTo (fb + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 pqBs.length) ++ leBytes64 rkBuf) ∗
         ptsToU64 (fb + 0x38#64) .full adBuf ∗
         ProtoWireSignalMessageAt (fb + 0x40#64) .full
           (bug13WireHdr rkCap rkBuf rkBs.length ctCap ctBuf ctBs.length
             pqCap pqBuf pqBs.length adCap adBuf adBs.length
             (cByte.zeroExtend 32) (pByte.zeroExtend 32)) ∗
         ptsToUninit (fb + 0xb0#64) 0x18 ∗
         VecU8CapOwn (fb + 0xc8#64) canBuf bs.length ([canonVer] ++ letProto) ∗
         m.Block canBuf bs.length ∗
         ptsToU64 (fb + 0x128#64) .full 0#64 ∗
         ptsToUninit (fb + 0x130#64) 40 ∗ ptsToUninit (fb + 0x158#64) 0x40 ∗
         ptsToU64 (fb + 0x1e8#64) .full pqBuf ∗
         ptsTo rkBuf .full rkBs ∗ ptsToUninit (rkBuf + BitVec.ofNat 64 rkBs.length) (rkCap - rkBs.length) ∗ m.Block rkBuf rkCap ∗
         ptsTo ctBuf .full ctBs ∗ ptsToUninit (ctBuf + BitVec.ofNat 64 ctBs.length) (ctCap - ctBs.length) ∗ m.Block ctBuf ctCap ∗
         ptsTo pqBuf .full pqBs ∗ ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗ m.Block pqBuf pqCap ∗
         ptsTo adBuf .full adBs ∗ ptsToUninit (adBuf + BitVec.ofNat 64 adBs.length) (adCap - adBs.length) ∗ m.Block adBuf adCap ∗
         m.Heap (pa2 - mallocPhysCost bs.length) (sa2 - mallocSlotsCost bs.length) ∗ rest) post) :
    let fb := rb0.sp - 0x250#64
    Reaches onExit (pl.atomAddr bug13SmTryFromAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn rb2 ∗ StackBelow fb (reqStack - 592) ∗
       ptsToUninit fb 0x40 ∗ ptsToUninit (fb + 0x40#64) 0x70 ∗
       ptsToUninit (fb + 0xb0#64) 0x18 ∗ ptsToUninit (fb + 0xc8#64) 0x18 ∗
       RustVecU8Own m.Block (fb + 0x128#64) .full rkBs ∗
       RustVecU8Own m.Block (fb + 0x140#64) .full ctBs ∗
       RustVecU8Own m.Block (fb + 0x158#64) .full pqBs ∗
       RustVecU8Own m.Block (fb + 0x170#64) .full adBs ∗
       ptsToU32 (fb + 0x188#64) .full 1#32 ∗ ptsToU32 (fb + 0x18c#64) .full (cByte.zeroExtend 32) ∗
       ptsToU32 (fb + 0x190#64) .full 1#32 ∗ ptsToU32 (fb + 0x194#64) .full (pByte.zeroExtend 32) ∗
       ptsToUninit (fb + 0x1e8#64) 8 ∗ m.Heap pa2 sa2 ∗ rest) post := by
  intro fb
  let bs := verByte :: (letProto ++ mac8)
  let canonVer := (((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion)
  have hcode := env.hcode; have hst := smTryFromStackNeed_bounds m
  have hfb_bnd : fb.toNat + 592 ≤ 2 ^ 64 := by dsimp [fb]; bv_omega
  have hfb_align : fb.toNat % 16 = 0 := by dsimp [fb]; bv_omega
  have hproto_len : letProto.length = 12 + rkBs.length + ctBs.length + pqBs.length + adBs.length := by
    rw [hproto_eq]; simp; omega
  have hbs_len : bs.length = 1 + letProto.length + 8 := by simp [bs, hmac8]; omega
  have hrb2 : rb2 = { rb2 with
      x19 := sretPtr, x20 := BitVec.ofNat 64 bs.length,
      x21 := slicePtr, x24 := verByte.zeroExtend 64, x27 := 0#64,
      x29 := fb + 0x1f0#64, sp := fb } := by
    cases rb2; dsimp only at hx19 hx20 hx21 hx24 hx27 hx29 hsp2
    rw [hx19, hx20, hx21, hx24, hx27, hx29, hsp2]
  rw [hrb2] at hsimd2 ⊢
  have hven4CC := env.hno_ven 0x4cc; have hven4D8 := env.hno_ven 0x4d8
  have hven504 := env.hno_ven 0x504
  sep_rw [rustVec_unpack m.Block (fb + 0x128#64) rkBs hrkPos]
  sym_open_inv as ⟨rkCap, rkBuf, _, hrkLe, _, hrk63, hrkNe, hrkBnd, hrkLenBnd⟩
  sep_rw [rustVec_unpack m.Block (fb + 0x140#64) ctBs hctPos]
  sym_open_inv as ⟨ctCap, ctBuf, _, hctLe, _, hct63, hctNe, hctBnd, hctLenBnd⟩
  sep_rw [rustVec_unpack m.Block (fb + 0x158#64) pqBs hpqPos]
  sym_open_inv as ⟨pqCap, pqBuf, _, hpqLe, _, hpq63, hpqNe, hpqBnd, hpqLenBnd⟩
  sep_rw [rustVec_unpack m.Block (fb + 0x170#64) adBs hadPos]
  sym_open_inv as ⟨adCap, adBuf, _, hadLe, _, had63, hadNe, hadBnd, hadLenBnd⟩
  let q0Bytes := leBytes64 (BitVec.ofNat 64 adBs.length) ++ leBytes32 1#32 ++ leBytes32 (cByte.zeroExtend 32)
  let x9Bytes := leBytes32 1#32 ++ leBytes32 (pByte.zeroExtend 32)
  have h180_q0 : (ptsToU64 (fb + 0x170#64 + 16#64) .full (BitVec.ofNat 64 adBs.length) ∗
      ptsToU32 (fb + 0x188#64) .full 1#32 ∗ ptsToU32 (fb + 0x18c#64) .full (cByte.zeroExtend 32)) ⊢
      ptsTo (fb + 0x180#64) .full q0Bytes := by
    have h := ptsTo_append (addr := fb + 0x180#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 adBs.length))
      (bs2 := leBytes32 1#32 ++ leBytes32 (cByte.zeroExtend 32)) (by simp)
    rw [ptsToU32_pair_split] at h
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd] at h
    dsimp only [q0Bytes, ptsToU64]; rw [List.append_assoc, h]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  sep_rw [Entails.of_eq (ptsToU64_pair_split (fb + 0x128#64) (BitVec.ofNat 64 rkCap) rkBuf).symm,
    Entails.of_eq (ptsToU64_pair_split (fb + 0x140#64) (BitVec.ofNat 64 ctCap) ctBuf).symm,
    Entails.of_eq (ptsToU64_pair_split (fb + 0x158#64) (BitVec.ofNat 64 pqCap) pqBuf).symm,
    Entails.of_eq (ptsToU64_pair_split (fb + 0x170#64) (BitVec.ofNat 64 adCap) adBuf).symm,
    h180_q0, Entails.of_eq (ptsToU32_pair_split (fb + 0x190#64) 1#32 (pByte.zeroExtend 32)).symm]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  uninit_split fb, [0x28, 16, 8]
  uninit_split (fb + 0x40#64), [16, 16, 16, 16, 16, 8, 16, 8]
  uninit_split (fb + 0xb0#64), [16, 8]
  uninit_split (fb + 0xc8#64), [16, 8]
  sym_steps
  sym_branch hcmn2
  swap
  · exfalso; simp only [bne_eq_false_iff_eq] at hcmn2
    have := cap_cmn2_ne_true hrk63; simp [hcmn2] at this
  sym_steps
  rw [leBytes128_word128_len16 (by simp [q0Bytes]), leBytes64_word64_len8 (by simp)]
  have hq0_len : q0Bytes.length = 16 := by simp [q0Bytes]
  refine reaches_forget_ptsTo (fb + 0xb0#64) 16 (by sep_cancel; exact Entails.rfl) hq0_len ?_
  forget_slot (fb + 0xc0#64), 8
  forget_slot (fb + 0x128#64), 16; forget_slot (fb + 0x138#64), 8
  forget_slot (fb + 0x140#64), 16; forget_slot (fb + 0x150#64), 8
  forget_slot (fb + 0x158#64), 16; forget_slot (fb + 0x168#64), 8
  forget_slot (fb + 0x170#64), 16
  refine reaches_forget_ptsTo (fb + 0x180#64) 16 (by sep_cancel; exact Entails.rfl) hq0_len ?_
  forget_slot (fb + 0x190#64), 8
  uninit_join (fb + 0xb0#64), [16, 8]
  uninit_join (fb + 0x128#64), [16, 8, 16, 8, 16, 8, 16, 16, 8]
  uninit_split (fb + 0x128#64), [8, 40, 0x40]
  sep_rw [pack_bug13_wireHdr (fb + 0x40#64) (by dsimp [fb]; bv_omega)
    rkCap ctCap pqCap adCap rkBuf ctBuf pqBuf adBuf
    rkBs.length ctBs.length pqBs.length adBs.length
    (cByte.zeroExtend 32) (pByte.zeroExtend 32)
    hrk63 (by omega) hct63 (by omega) hpq63 (by omega) had63 (by omega)]
  sym_call env.hnoAllocShim
  have hsimd2 := simd9To15_step hsimd2 hcs
  sym_steps
  have hbs_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by bv_omega
  have hbs_mreq' : (BitVec.ofNat 64 bs.length).toNat ≤ MAX_MALLOC_REQ := by
    rw [hbs_tn]; unfold MAX_MALLOC_REQ; omega
  have hbs_pos' : 0 < (BitVec.ofNat 64 bs.length).toNat := by rw [hbs_tn]; omega
  have hpa_a : mallocPhysCost (BitVec.ofNat 64 bs.length).toNat ≤ pa2 := by rw [hbs_tn]; exact hpa_al
  have hsa_a : mallocSlotsCost (BitVec.ofNat 64 bs.length).toNat ≤ sa2 := by rw [hbs_tn]; exact hsa_al
  sym_call (env.halloc pa2 sa2)
  have hsimd2 := simd9To15_step hsimd2 hcs
  rw [hbs_tn]; sym_open_inv as ⟨hcanNe, _, hcanBnd⟩
  set canBuf := rb_ret.x0
  have hcan_sp : ptsToUninit canBuf bs.length =
      (ptsToUninit canBuf 1 ∗ ptsToUninit (canBuf + 1#64) (bs.length - 1)) := by
    conv_lhs => rw [show bs.length = 1 + (bs.length - 1) by omega]
    rw [ptsToUninit_add (by omega)]
  rw [hcan_sp]
  sym_branch hcan_z
  · exfalso; exact hcanNe (beq_iff_eq.mp hcan_z)
  sym_steps
  rw [canonVer_hw_eq hvHi]
  have hcan_vec1 : (ptsTo (fb + 0xc8#64) .full (leBytes64 (BitVec.ofNat 64 bs.length) ++ leBytes64 canBuf) ∗
      ptsTo (fb + 0xd8#64) .full (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64))) ∗
      ptsTo canBuf .full [canonVer] ∗ ptsToUninit (canBuf + 1#64) (bs.length - 1)) ⊢
      VecU8CapOwn (fb + 0xc8#64) canBuf bs.length [canonVer] := by
    rw [ptsToU64_pair_split, show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    unfold VecU8CapOwn
    refine pure_sepConj_intro_left ⟨by dsimp [fb]; bv_omega, by simp; omega, by omega, by omega,
      hcanNe, Nat.le_trans hcanBnd (by unfold USER_VA_LIMIT; omega)⟩ ?_
    simp only [List.length_singleton]; sep_perm
  sep_rw [hcan_vec1]
  have henc_len_eq : protoWireSignalMessageEncodedLen
      (bug13WireHdr rkCap rkBuf rkBs.length ctCap ctBuf ctBs.length
        pqCap pqBuf pqBs.length adCap adBuf adBs.length
        (cByte.zeroExtend 32) (pByte.zeroExtend 32)) = letProto.length := by
    unfold bug13WireHdr protoWireSignalMessageEncodedLen optBytesFieldLen optU32FieldLen Option.map
    dsimp only
    rw [varintLen_lt128 hrk128, varintLen_u8_lt128 hc, varintLen_u8_lt128 hp,
        varintLen_lt128 hct128, varintLen_lt128 hpq128, varintLen_lt128 had128, hproto_len]
    omega
  sym_call (bug13_proto_sm_encode_ok (ctx := ctx) (pl := pl) (onExit := onExit)
    (fb + 0x128#64) (fb + 0x40#64) (fb + 0xc8#64) canBuf .full
    rkCap ctCap pqCap adCap rkBuf ctBuf pqBuf adBuf .full .full .full .full
    rkBs ctBs pqBs adBs (cByte.zeroExtend 32) (pByte.zeroExtend 32) bs.length [canonVer]
    env.hcodeEnc env.hno_venEnc env.henclen env.hvarint env.hmemcpy)
  have hsimd2 := simd9To15_step hsimd2 hcs
  have hpm_enc : CryptoVerification.LibsignalProtoCodec.encode
      { ratchetKey := some rkBs, counter := some (cByte.zeroExtend 32),
        previousCounter := some (pByte.zeroExtend 32), ciphertext := some ctBs,
        pqRatchet := some pqBs, addresses := some adBs } = letProto := by
    rw [hproto_eq]; exact protoSignalCodec_encode_canon hc hp hrk128 hct128 hpq128 had128
  rw [hpm_enc]
  sym_bind_regs r508
  refine Reaches.mono_pre ?_ (hcont r508 canBuf rkBuf ctBuf pqBuf adBuf rkCap ctCap pqCap adCap
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsimd2 hcanNe hcanBnd
    hrkLe hrk63 hrkNe hrkBnd hctLe hct63 hctNe hctBnd hpqLe hpq63 hpqNe hpqBnd
    hadLe had63 hadNe hadBnd)
  sep_perm

/-! ## 8. Stage 1: Canonical Decode Loop & Top-Level `bug13_signal_message_try_from_ok` -/

private theorem ro_cst8_offa8_pts {pl : LinkPlacement} {ctx : SepProp}
    (hro : ctx ⊢ RODataAtomLoaded mutCst8Offa8Atom pl) :
    ctx ⊢ ptsTo (pl.atomAddr mutCst8Offa8Atom.id) .discarded (leBytes64 1#64) := by
  have hb : AtomSep.ObjLink.realizeRODataBytes mutCst8Offa8Atom pl = leBytes64 1#64 := by
    change mutCst8Offa8Atom.bytes = _; decide
  exact hb ▸ Entails.trans hro (AtomSep.ObjLink.roDataAtomLoaded_realizes_bytes mutCst8Offa8Atom pl)

private theorem stage1b_decode_456 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (env : Bug13TryFromEnv (ctx := ctx) m)
    (rb0 r0e0 : MachineRegs) (reqStack : Nat)
    (sretPtr slicePtr p6 : BitVec 64) (dqSlice : Dfrac)
    (verByte : BitVec 8) (ctBs pqBs adBs : List (BitVec 8))
    (bsLen pa1 sa1 : Nat) (rest : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ smTryFromStackNeed m ≤ reqStack ∧ reqStack ≤ rb0.sp.toNat)
    (hsp : r0e0.sp = rb0.sp - 0x250#64) (hx29 : r0e0.x29 = (rb0.sp - 0x250#64) + 0x1f0#64)
    (hx19 : r0e0.x19 = sretPtr) (hx20 : r0e0.x20 = BitVec.ofNat 64 bsLen)
    (hx21 : r0e0.x21 = slicePtr) (hx22 : r0e0.x22 = (rb0.sp - 0x250#64) + 0x128#64)
    (hx23 : r0e0.x23 = 1#64) (hx24 : r0e0.x24 = verByte.zeroExtend 64)
    (hsimd : LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 r0e0)
    (hct128 : ctBs.length < 128) (hpq128 : pqBs.length < 128) (had128 : adBs.length < 128)
    (hp6Bnd : p6.toNat +
      (([0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
        [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
        [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs).length) ≤ 2 ^ 64)
    (hpa_bud :
      2 * bytesMergeStepPhys (Nat.max 72 (2 * (1 + ctBs.length + 1 + 1 + pqBs.length + 1 + 1 + adBs.length))) +
      2 * bytesMergeStepPhys (Nat.max 72 (2 * (1 + pqBs.length + 1 + 1 + adBs.length))) +
      2 * bytesMergeStepPhys (Nat.max 72 (2 * (1 + adBs.length))) ≤ pa1)
    (hsa_bud : 216 ≤ sa1)
    (hcont : ∀ (r3b8 : MachineRegs) (pa4 sa4 : Nat),
      let fb := rb0.sp - 0x250#64
      let rem6 := [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
        [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
        [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs
      r3b8.sp = fb → r3b8.x29 = fb + 0x1f0#64 → r3b8.x19 = sretPtr →
      r3b8.x20 = BitVec.ofNat 64 bsLen → r3b8.x21 = slicePtr →
      r3b8.x24 = verByte.zeroExtend 64 → r3b8.x27 = 0#64 →
      LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 r3b8 →
      pa1 - 2 * bytesMergeStepPhys (Nat.max 72 (2 * (1 + ctBs.length + 1 + 1 + pqBs.length + 1 + 1 + adBs.length))) -
        2 * bytesMergeStepPhys (Nat.max 72 (2 * (1 + pqBs.length + 1 + 1 + adBs.length))) -
        2 * bytesMergeStepPhys (Nat.max 72 (2 * (1 + adBs.length))) ≤ pa4 →
      sa1 - 216 ≤ sa4 →
      Reaches onExit (pl.atomAddr bug13SmTryFromAtom.id + 0x3b8#64)
        (ctx ∗ regsOwn r3b8 ∗ StackBelow fb (reqStack - 592) ∗
         ptsToUninit (fb + 0x118#64) 0x10 ∗
         RustVecU8Own m.Block (fb + 0x140#64) .full ctBs ∗
         RustVecU8Own m.Block (fb + 0x158#64) .full pqBs ∗
         RustVecU8Own m.Block (fb + 0x170#64) .full adBs ∗
         ptsToUninit (fb + 0x198#64) 8 ∗ ptsTo p6 dqSlice rem6 ∗ m.Heap pa4 sa4 ∗ rest) post) :
    let fb := rb0.sp - 0x250#64
    let rem6 := [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
      [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
      [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs
    Reaches onExit (pl.atomAddr bug13SmTryFromAtom.id + 0x0e0#64)
      (ctx ∗ regsOwn r0e0 ∗ StackBelow fb (reqStack - 592) ∗
       ptsToU64 (fb + 0x198#64) .full (fb + 0x118#64) ∗
       ptsToU64 (fb + 0x118#64) .full p6 ∗
       ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 rem6.length) ∗
       ptsToU64 (fb + 0x140#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (fb + 0x148#64) 8 ∗ ptsToUninit (fb + 0x150#64) 8 ∗
       ptsToU64 (fb + 0x158#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (fb + 0x160#64) 8 ∗ ptsToUninit (fb + 0x168#64) 8 ∗
       ptsToU64 (fb + 0x170#64) .full 0xffffffffffffffff#64 ∗ ptsToUninit (fb + 0x178#64) 8 ∗ ptsToUninit (fb + 0x180#64) 8 ∗
       ptsTo p6 dqSlice rem6 ∗ m.Heap pa1 sa1 ∗ rest) post := by
  intro fb rem6
  change p6.toNat + rem6.length ≤ 2 ^ 64 at hp6Bnd
  have hcode := env.hcode; have hst := smTryFromStackNeed_bounds m
  have hfb_bnd : fb.toNat + 592 ≤ 2 ^ 64 := by dsimp [fb]; bv_omega
  have hfb_align : fb.toNat % 16 = 0 := by dsimp [fb]; bv_omega
  have hrb : r0e0 = { r0e0 with
      x19 := sretPtr, x20 := BitVec.ofNat 64 bsLen, x21 := slicePtr,
      x22 := fb + 0x128#64, x23 := 1#64, x24 := verByte.zeroExtend 64,
      x29 := fb + 0x1f0#64, sp := fb } := by
    cases r0e0; dsimp only at hx19 hx20 hx21 hx22 hx23 hx24 hx29 hsp
    rw [hx19, hx20, hx21, hx22, hx23, hx24, hx29, hsp]
  rw [hrb] at hsimd ⊢
  have hven230 := env.hno_ven 0x230; have hven278 := env.hno_ven 0x278; have hven1E0 := env.hno_ven 0x1e0
  let v4 := BitVec.ofNat 8 ctBs.length :: ctBs
  let v5 := BitVec.ofNat 8 pqBs.length :: pqBs
  let v6 := BitVec.ofNat 8 adBs.length :: adBs
  let rem7 := v4 ++ [0x2a#8] ++ v5 ++ [0x32#8] ++ v6
  let rem8 := [0x2a#8] ++ v5 ++ [0x32#8] ++ v6
  let rem9 := v5 ++ [0x32#8] ++ v6
  let rem10 := [0x32#8] ++ v6
  have h6 : rem6 = 0x22#8 :: rem7 := by
    simp only [rem6, rem7, v4, v5, v6, List.cons_append, List.nil_append, List.append_assoc]
  have h7 : rem7 = v4 ++ rem8 := by simp only [rem7, rem8, List.append_assoc]
  have h8 : rem8 = 0x2a#8 :: rem9 := by simp only [rem8, rem9, List.cons_append, List.nil_append, List.append_assoc]
  have h9 : rem9 = v5 ++ rem10 := by simp only [rem9, rem10, List.append_assoc]
  have h10 : rem10 = 0x32#8 :: v6 := by simp only [rem10, List.cons_append, List.nil_append]
  have hr7L : rem7.length = 1 + ctBs.length + 1 + 1 + pqBs.length + 1 + 1 + adBs.length := by
    simp [rem7, v4, v5, v6]; omega
  have hr9L : rem9.length = 1 + pqBs.length + 1 + 1 + adBs.length := by simp [rem9, v5, v6]; omega
  have hv6L : v6.length = 1 + adBs.length := by simp [v6]; omega
  rw [← hr7L, ← hr9L, ← hv6L] at hpa_bud
  have hpeel6 : ptsTo p6 dqSlice rem6 = (ptsToU8 p6 dqSlice 0x22#8 ∗ ptsTo (p6 + 1#64) dqSlice rem7) := by
    rw [h6, peel_byte (by simp [hr7L]; omega)]
  set p7 := p6 + 1#64
  have hpeel7 := peel_val_tag (p := p7) (dq := dqSlice) h7 h8 (by omega)
  set p9 := p7 + BitVec.ofNat 64 (v4.length + 1)
  have hpeel9 := peel_val_tag (p := p9) (dq := dqSlice) h9 h10 (by omega)
  set p11 := p9 + BitVec.ofNat 64 (v5.length + 1)
  have hmreq (k : Nat) (hk : k < 500) : Nat.max 72 (2 * k) ≤ MAX_MALLOC_REQ :=
    Nat.max_le.mpr ⟨by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; omega⟩
  have hmp72 (k : Nat) : mallocPhysCost 72 ≤ bytesMergeStepPhys (Nat.max 72 (2 * k)) :=
    Nat.le_trans (by decide) (bytesMergeStepPhys_mono (Nat.le_max_left 72 _))
  have hms72 : mallocSlotsCost 72 ≤ 72 := by decide
  -- Field 4 (`0x22`, `ciphertext`, `bl bytes::merge` at `0x230`).
  sep_rw [Entails.of_eq hpeel6]
  sym_steps to 0xec
  sym_branch hz6
  · exfalso; exact ofNat64_ne_zero (by rw [h6]; simp) (by rw [h6]; simp; omega) (beq_iff_eq.mp hz6)
  sym_steps to 0x220
  refine Reaches.bupd_left (Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (Entails.trans (sepConj_mono_left _ (bupd_u64_uninit16 (fb + 0x140#64) 0xffffffffffffffff#64)) (bupd_frame_r _ _))) ?_
  sym_steps
  sep_rw [optVec_empty_pack m.Block (fb + 0x140#64) (by dsimp [fb]; bv_omega)]
  rw [show BitVec.ofNat 64 rem6.length - 1#64 = BitVec.ofNat 64 rem7.length by rw [h6]; simp; bv_omega]
  sep_rw [cur_pack (fb + 0x198#64) (fb + 0x118#64) p7 rem7 (by dsimp [fb]; bv_omega) (by dsimp [fb]; bv_omega)
    (by rw [h6] at hp6Bnd; simp at hp6Bnd; dsimp [p7]; bv_omega)]
  have hrem7_lt62 : rem7.length < 2 ^ 62 := by omega
  have hmr7 := hmreq rem7.length (by omega); have hmp7 := hmp72 rem7.length
  sym_call (env.hbytesMerge .lengthDelimited (fb + 0x140#64) (fb + 0x198#64) (fb + 0x118#64)
    p7 dqSlice [] rem7 pa1 sa1)
  have hsimd := simd9To15_step hsimd hcs
  rw [show mergeBytes .lengthDelimited rem7 = some (ctBs, rem8) by rw [h7]; exact mergeBytes_lt128 hct128]
  dsimp only; sym_open_inv as ⟨pa2, sa2, hx0_4, hpa2, hsa2⟩; rw [hx0_4]
  sep_rw [cur_unpack (fb + 0x198#64) (fb + 0x118#64) p7 h7, Entails.of_eq hpeel7]
  -- Field 5 (`0x2a`, `pqRatchet`, `bl bytes::merge` at `0x278`).
  sym_steps to 0xec
  sym_branch hz8
  · exfalso; exact ofNat64_ne_zero (by rw [h8]; simp) (by rw [h8]; simp; omega) (beq_iff_eq.mp hz8)
  sym_steps to 0x268
  refine Reaches.bupd_left (Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (Entails.trans (sepConj_mono_left _ (bupd_u64_uninit16 (fb + 0x158#64) 0xffffffffffffffff#64)) (bupd_frame_r _ _))) ?_
  sym_steps
  sep_rw [optVec_empty_pack m.Block (fb + 0x158#64) (by dsimp [fb]; bv_omega)]
  rw [show BitVec.ofNat 64 rem8.length - 1#64 = BitVec.ofNat 64 rem9.length by rw [h8]; simp; bv_omega]
  sep_rw [cur_pack (fb + 0x198#64) (fb + 0x118#64) p9 rem9 (by dsimp [fb]; bv_omega) (by dsimp [fb]; bv_omega)
    (by rw [h6, h7, h8] at hp6Bnd; simp at hp6Bnd; dsimp [p9, p7]; bv_omega)]
  have hrem9_lt62 : rem9.length < 2 ^ 62 := by omega
  have hmr9 := hmreq rem9.length (by omega); have hmp9 := hmp72 rem9.length
  sym_call (env.hbytesMerge .lengthDelimited (fb + 0x158#64) (fb + 0x198#64) (fb + 0x118#64)
    p9 dqSlice [] rem9 pa2 sa2)
  have hsimd := simd9To15_step hsimd hcs
  rw [show mergeBytes .lengthDelimited rem9 = some (pqBs, rem10) by rw [h9]; exact mergeBytes_lt128 hpq128]
  dsimp only; sym_open_inv as ⟨pa3, sa3, hx0_5, hpa3, hsa3⟩; rw [hx0_5]
  sep_rw [cur_unpack (fb + 0x198#64) (fb + 0x118#64) p9 h9, Entails.of_eq hpeel9]
  -- Field 6 (`0x32`, `addresses`, `bl bytes::merge` at `0x1e0`).
  sym_steps to 0xec
  sym_branch hz10
  · exfalso; exact ofNat64_ne_zero (by rw [h10]; simp) (by rw [h10]; simp; omega) (beq_iff_eq.mp hz10)
  sym_steps to 0x1d0
  refine Reaches.bupd_left (Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (Entails.trans (sepConj_mono_left _ (bupd_u64_uninit16 (fb + 0x170#64) 0xffffffffffffffff#64)) (bupd_frame_r _ _))) ?_
  sym_steps
  sep_rw [optVec_empty_pack m.Block (fb + 0x170#64) (by dsimp [fb]; bv_omega)]
  rw [show BitVec.ofNat 64 rem10.length - 1#64 = BitVec.ofNat 64 v6.length by rw [h10]; simp; bv_omega]
  sep_rw [cur_pack (fb + 0x198#64) (fb + 0x118#64) p11 v6 (by dsimp [fb]; bv_omega) (by dsimp [fb]; bv_omega)
    (by rw [h6, h7, h8, h9, h10] at hp6Bnd; simp at hp6Bnd; dsimp [p11, p9, p7]; bv_omega)]
  have hv6_lt62 : v6.length < 2 ^ 62 := by omega
  have hmr6 := hmreq v6.length (by omega); have hmp6 := hmp72 v6.length
  sym_call (env.hbytesMerge .lengthDelimited (fb + 0x170#64) (fb + 0x198#64) (fb + 0x118#64)
    p11 dqSlice [] v6 pa3 sa3)
  have hsimd := simd9To15_step hsimd hcs
  rw [show mergeBytes .lengthDelimited v6 = some (adBs, []) by
    simpa only [v6, List.append_nil] using mergeBytes_lt128 (xs := adBs) (rest := []) had128]
  dsimp only; sym_open_inv as ⟨pa4, sa4, hx0_6, hpa4, hsa4⟩; rw [hx0_6]
  sep_rw [cur_unpack (fb + 0x198#64) (fb + 0x118#64) p11 (List.append_nil v6).symm]
  sym_steps to 0x3b8
  forget_slot (fb + 0x118#64), 8; forget_slot (fb + 0x120#64), 8; forget_slot (fb + 0x198#64), 8
  uninit_join (fb + 0x118#64), [8, 8]
  simp only [Nat.reduceAdd]
  sym_bind_regs r3b8
  refine Reaches.mono_pre ?_ (hcont r3b8 pa4 sa4 rfl rfl rfl rfl rfl rfl rfl hsimd
    (by rw [hr7L] at hpa2; rw [hr9L] at hpa3; rw [hv6L] at hpa4; omega) (by omega))
  rw [hpeel6, hpeel7, hpeel9]; sep_perm

private theorem stage2a_to_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (env : Bug13TryFromEnv (ctx := ctx) m)
    (rb0 r3b8 : MachineRegs) (reqStack : Nat)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (verByte cByte pByte : BitVec 8)
    (rkBs ctBs pqBs adBs mac8 letProto : List (BitVec 8))
    (pk : PublicKey) (pa4 sa4 physAvail slotsAvail : Nat) (sm : SignalMessage)
    (hsp0 : rb0.sp.toNat % 16 = 0 ∧ smTryFromStackNeed m ≤ reqStack ∧ reqStack ≤ rb0.sp.toNat)
    (hsp3b8 : r3b8.sp = rb0.sp - 0x250#64) (hx29_3b8 : r3b8.x29 = (rb0.sp - 0x250#64) + 0x1f0#64)
    (hx19_3b8 : r3b8.x19 = sretPtr)
    (hx20_3b8 : r3b8.x20 = BitVec.ofNat 64 (verByte :: (letProto ++ mac8)).length)
    (hx21_3b8 : r3b8.x21 = slicePtr) (hx24_3b8 : r3b8.x24 = verByte.zeroExtend 64)
    (hx27_3b8 : r3b8.x27 = 0#64)
    (hsimd2 : LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b.Simd9To15Eq rb0 r3b8)
    (hsret120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbsMax : (verByte :: (letProto ++ mac8)).length ≤ 2097152)
    (hvHi : verByte.toNat ≤ 0x4f) (hc : cByte.toNat < 128) (hp : pByte.toNat < 128)
    (hrkPos : 0 < rkBs.length) (hrk128 : rkBs.length < 128)
    (hctPos : 0 < ctBs.length) (hct128 : ctBs.length < 128)
    (hpqPos : 0 < pqBs.length) (hpq128 : pqBs.length < 128)
    (hadPos : 0 < adBs.length) (had128 : adBs.length < 128)
    (hpkDes : PublicKey.deserialize rkBs = .ok pk) (hmac8 : mac8.length = 8)
    (hproto_eq : letProto =
      [0x0a#8, BitVec.ofNat 8 rkBs.length] ++ rkBs ++ [0x10#8, cByte, 0x18#8, pByte] ++
      [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
      [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
      [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs)
    (hpa_tail : mallocPhysCost (verByte :: (letProto ++ mac8)).length +
      reallocPhysCost ctBs.length + reallocPhysCost adBs.length +
      reallocPhysCost (verByte :: (letProto ++ mac8)).length ≤ pa4)
    (hsa_tail : mallocSlotsCost (verByte :: (letProto ++ mac8)).length +
      reallocSlotsCost ctBs.length + reallocSlotsCost adBs.length +
      reallocSlotsCost (verByte :: (letProto ++ mac8)).length ≤ sa4)
    (hpa_fin : physAvail - bug13TryFromPhysNeed (verByte :: (letProto ++ mac8)).length ≤
      pa4 - mallocPhysCost (verByte :: (letProto ++ mac8)).length -
      reallocPhysCost ctBs.length - reallocPhysCost adBs.length -
      reallocPhysCost (verByte :: (letProto ++ mac8)).length)
    (hsa_fin : slotsAvail - bug13TryFromSlotsNeed ≤
      sa4 - mallocSlotsCost (verByte :: (letProto ++ mac8)).length -
      reallocSlotsCost ctBs.length - reallocSlotsCost adBs.length -
      reallocSlotsCost (verByte :: (letProto ++ mac8)).length)
    (hsm_ver : sm.messageVersion = verByte >>> 4) (hsm_pk : sm.senderRatchetKey = pk)
    (hsm_ctr : sm.counter = cByte.zeroExtend 32) (hsm_prev : sm.previousCounter = pByte.zeroExtend 32)
    (hsm_ct : sm.ciphertext = ctBs) (hsm_pq : sm.pqRatchet = pqBs)
    (hsm_ser : sm.serialized = (((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion) :: (letProto ++ mac8))
    (hsm_ad : sm.addresses = some adBs) :
    let fb := rb0.sp - 0x250#64
    let bs := verByte :: (letProto ++ mac8)
    Reaches onExit (pl.atomAddr bug13SmTryFromAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn r3b8 ∗ StackBelow fb (reqStack - 592) ∗
       ptsToUninit fb 0x40 ∗ ptsToUninit (fb + 0x40#64) 0x70 ∗
       ptsToUninit (fb + 0xb0#64) 0x18 ∗ ptsToUninit (fb + 0xc8#64) 0x18 ∗
       ptsToUninit (fb + 0xe0#64) 0x20 ∗ ptsToUninit (fb + 0x100#64) 0x18 ∗
       ptsToUninit (fb + 0x118#64) 0x10 ∗
       RustVecU8Own m.Block (fb + 0x128#64) .full rkBs ∗
       RustVecU8Own m.Block (fb + 0x140#64) .full ctBs ∗
       RustVecU8Own m.Block (fb + 0x158#64) .full pqBs ∗
       RustVecU8Own m.Block (fb + 0x170#64) .full adBs ∗
       ptsToU32 (fb + 0x188#64) .full 1#32 ∗ ptsToU32 (fb + 0x18c#64) .full (cByte.zeroExtend 32) ∗
       ptsToU32 (fb + 0x190#64) .full 1#32 ∗ ptsToU32 (fb + 0x194#64) .full (pByte.zeroExtend 32) ∗
       ptsToUninit (fb + 0x198#64) 8 ∗ ptsToUninit (fb + 0x1a0#64) 0x40 ∗
       ptsToU64 (fb + 0x1e0#64) .full (rb0.simd.v8.truncate 64) ∗
       ptsToUninit (fb + 0x1e8#64) 8 ∗
       ptsTo (fb + 0x1f0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (fb + 0x200#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
       ptsTo (fb + 0x210#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
       ptsTo (fb + 0x220#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
       ptsTo (fb + 0x230#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo (fb + 0x240#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
       ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa4 sa4)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        ∃ₛ pa sa : Nat,
          ⌜physAvail - bug13TryFromPhysNeed bs.length ≤ pa ∧
            slotsAvail - bug13TryFromSlotsNeed ≤ sa⌝ ∗
          SignalMessageOwn m.Block sretPtr .full sm sm.addresses ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) := by
  intro fb bs
  change mallocPhysCost bs.length + reallocPhysCost ctBs.length +
    reallocPhysCost adBs.length + reallocPhysCost bs.length ≤ pa4 at hpa_tail
  change mallocSlotsCost bs.length + reallocSlotsCost ctBs.length +
    reallocSlotsCost adBs.length + reallocSlotsCost bs.length ≤ sa4 at hsa_tail
  change physAvail - bug13TryFromPhysNeed bs.length ≤
    pa4 - mallocPhysCost bs.length - reallocPhysCost ctBs.length -
    reallocPhysCost adBs.length - reallocPhysCost bs.length at hpa_fin
  change slotsAvail - bug13TryFromSlotsNeed ≤
    sa4 - mallocSlotsCost bs.length - reallocSlotsCost ctBs.length -
    reallocSlotsCost adBs.length - reallocSlotsCost bs.length at hsa_fin
  let canonVer := (((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion)
  have hproto_len : letProto.length = 12 + rkBs.length + ctBs.length + pqBs.length + adBs.length := by
    rw [hproto_eq]; simp; omega
  refine Reaches.mono_pre (by sep_perm)
    (stage2a_pack_and_encode m env rb0 r3b8 reqStack sretPtr slicePtr verByte cByte pByte
      rkBs ctBs pqBs adBs mac8 letProto pa4 sa4 _ _ hsp0
      hsp3b8 hx29_3b8 hx19_3b8 hx20_3b8 hx21_3b8 hx24_3b8 hx27_3b8
      hsimd2 hvHi hc hp hrkPos hrk128 hctPos hct128 hpqPos hpq128 hadPos had128 hmac8 hproto_eq
      (by dsimp only [bs] at hpa_tail; omega) (by dsimp only [bs] at hsa_tail; omega)
      fun r508 canBuf rkBuf ctBuf pqBuf adBuf rkCap ctCap pqCap adCap
        hsp508 hx29_508 hx19_508 hx20_508 hx21_508 hx22_508 hx23_508 hx24_508 hx26_508 hx27_508 hx28_508
        hsimd3 hcanNe hcanBnd hrkLe hrk63 hrkNe hrkBnd hctLe hct63 hctNe hctBnd
        hpqLe hpq63 hpqNe hpqBnd hadLe had63 hadNe hadBnd => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (stage2b_mac_and_deser m env rb0 r508 reqStack sretPtr slicePtr canBuf rkBuf dqSlice
      verByte rkCap ctCap pqCap adCap pqBs.length rkBs letProto mac8 pk
      (pa4 - mallocPhysCost bs.length) (sa4 - mallocSlotsCost bs.length) _ _
      hsp0 hsp508 hx29_508 hx19_508 hx20_508 hx21_508 hx22_508 hx23_508
      hx24_508 hx26_508 hx27_508 hx28_508 hsimd3 hcanNe hcanBnd hrkLe hrk63 (by omega) hpkDes hmac8 (by omega)
      fun r5a0 hsp5a0 hx29_5a0 hx19_5a0 hx21_5a0 hx22_5a0 hx23_5a0 hx24_5a0 hx26_5a0 hx28_5a0 hsimd4 => ?_)
  have hboxP_ct : vecIntoBoxedPhysCost ctBs = reallocPhysCost ctBs.length := by
    unfold vecIntoBoxedPhysCost; simp [Nat.ne_of_gt hctPos]
  have hboxP_ad : vecIntoBoxedPhysCost adBs = reallocPhysCost adBs.length := by
    unfold vecIntoBoxedPhysCost; simp [Nat.ne_of_gt hadPos]
  have hboxP_can : vecIntoBoxedPhysCost (canonVer :: (letProto ++ mac8)) =
      reallocPhysCost bs.length := by
    unfold vecIntoBoxedPhysCost; simp [bs]
  have hboxS_ct : vecIntoBoxedSlotsCost ctBs = reallocSlotsCost ctBs.length := by
    unfold vecIntoBoxedSlotsCost; simp [Nat.ne_of_gt hctPos]
  have hboxS_ad : vecIntoBoxedSlotsCost adBs = reallocSlotsCost adBs.length := by
    unfold vecIntoBoxedSlotsCost; simp [Nat.ne_of_gt hadPos]
  have hboxS_can : vecIntoBoxedSlotsCost (canonVer :: (letProto ++ mac8)) =
      reallocSlotsCost bs.length := by
    unfold vecIntoBoxedSlotsCost; simp [bs]
  refine Reaches.mono_pre (by sep_perm)
    (stage3a_drop_and_box m env rb0 r5a0 reqStack sretPtr rkBuf ctBuf pqBuf adBuf verByte
      rkCap ctCap pqCap adCap rkBs.length ctBs pqBs adBs pk (cByte.zeroExtend 32) (pByte.zeroExtend 32)
      (pa4 - mallocPhysCost bs.length) (sa4 - mallocSlotsCost bs.length) _ _
      hsp0 hsp5a0 hx29_5a0 hx19_5a0 hx21_5a0 hx22_5a0 hx23_5a0 hx24_5a0
      hx26_5a0 hx28_5a0 hsimd4 hctPos hctLe hct63 hctNe hctBnd (by unfold MAX_MALLOC_REQ; omega) hpq63
      hadPos hadLe had63 hadNe hadBnd (by unfold MAX_MALLOC_REQ; omega)
      (by rw [hboxP_ct, hboxP_ad]; omega) (by rw [hboxS_ct, hboxS_ad]; omega)
      fun r798 ctBoxPtr ctBoxLen adBoxPtr adBoxLen pa5 sa5
        hsp798 hx29_798 hx19_798 hx20_798 hx21_798 hx22_798 hx23_798 hx24_798 hx25_798 hx26_798
        hx27_798 hx28_798 hsimd5 hpa5 hsa5 => ?_)
  refine Reaches.mono_pre
      (by sep_rw [vecU8CapOwn_to_rustVec (block := m.Block) (vecPtr := fb + 0xc8#64)
            (bufPtr := canBuf) (cap := bs.length) (bs := canonVer :: (letProto ++ mac8))]; sep_perm)
    (stage3b_pack_sret_and_ret m env rb0 r798 reqStack sretPtr slicePtr rkBuf pqBuf
      ctBoxPtr adBoxPtr ctBoxLen adBoxLen dqSlice verByte rkCap pqCap rkBs ctBs pqBs adBs
      bs (canonVer :: (letProto ++ mac8)) pk (cByte.zeroExtend 32) (pByte.zeroExtend 32)
      pa5 sa5 physAvail slotsAvail sm
      hsp0 hsp798 hx29_798 hx19_798 hx20_798 hx21_798 hx22_798 hx23_798
      hx24_798 hx25_798 hx26_798 hx27_798 hx28_798 hsimd5 hsret120 (by simp [bs]) hbsMax
      hrkPos hrkLe hrk63 hrkNe hpqPos hpqLe hpq63 hpqNe hpqBnd
      (by rw [hboxP_can]; rw [hboxP_ct, hboxP_ad] at hpa5; omega)
      (by rw [hboxS_can]; rw [hboxS_ct, hboxS_ad] at hsa5; omega)
      (by rw [hboxP_can]; rw [hboxP_ct, hboxP_ad] at hpa5; omega)
      (by rw [hboxS_can]; rw [hboxS_ct, hboxS_ad] at hsa5; omega)
      hsm_ver hsm_pk hsm_ctr hsm_prev hsm_ct hsm_pq hsm_ser hsm_ad)

/-- Top-level layout-generic `0-sorry`, `0-maxHeartbeats` `AbiCallOk` contract for the
`Bug13`-mutated `SignalMessage::try_from` (`bug13SmTryFromAtom`) on `Bug13CanonicalInput bs`. -/
theorem bug13_signal_message_try_from_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (env : Bug13TryFromEnv (ctx := ctx) m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (hcanon : Bug13CanonicalInput bs) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr bug13SmTryFromAtom.id) ctx
      (bug13SignalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail (bug13TryFromPhysNeed bs.length) bug13TryFromSlotsNeed
        (smTryFromStackNeed m)) := by
  obtain ⟨verByte, cByte, pByte, rkBs, ctBs, pqBs, adBs, mac8, pk,
    hvLo, hvHi, hc, hp, hrkPos, hrk128, hctPos, hct128, hpqPos, hpq128, hadPos, had128,
    hpkDes, hmac8, hbs_eq⟩ := hcanon
  let letProto :=
    [0x0a#8, BitVec.ofNat 8 rkBs.length] ++ rkBs ++ [0x10#8, cByte, 0x18#8, pByte] ++
    [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
    [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
    [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs
  have hbs_def : bs = verByte :: (letProto ++ mac8) := hbs_eq
  subst hbs_def
  let canonVer := (((verByte >>> 4 &&& 0x0f#8) <<< 4) ||| currentVersion)
  let sm : SignalMessage :=
    { messageVersion := verByte >>> 4, senderRatchetKey := pk,
      counter := cByte.zeroExtend 32, previousCounter := pByte.zeroExtend 32,
      ciphertext := ctBs, pqRatchet := pqBs, addresses := some adBs,
      serialized := canonVer :: (letProto ++ mac8) }
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0_align
  dsimp only [bug13SignalMessageTryFromSpec]
  rw [bug13Canonical_tryFrom_ok hvLo hvHi hc hp hrk128 hct128 hpq128 had128 hpkDes hmac8]
  sym_open_inv as ⟨hx8, hx0, hx1, hbsMax, hsretAlign, hsret120, hsliceBnd, hpaAvail, hsaAvail⟩
  have hsb_peek : StackBelow rb0.sp (smTryFromStackNeed m) ⊢
      ⌜smTryFromStackNeed m ≤ rb0.sp.toNat⌝ ∗ StackBelow rb0.sp (smTryFromStackNeed m) := by
    unfold StackBelow; exact pure_sepConj_elim_left fun h =>
      pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
  sep_rw [hsb_peek]; sym_open_inv as ⟨hsp0_ge⟩
  have hcode := env.hcode; have hst := smTryFromStackNeed_bounds m
  have hcst8 := ro_cst8_offa8_pts env.hroA8
  have hproto_len : letProto.length = 12 + rkBs.length + ctBs.length + pqBs.length + adBs.length := by
    simp [letProto]; omega
  have hbs_len : (verByte :: (letProto ++ mac8)).length = 1 + letProto.length + 8 := by
    simp [hmac8]; omega
  have hven1A0 := env.hno_ven 0x1a0; have hven208 := env.hno_ven 0x208; have hven250 := env.hno_ven 0x250
  let fb := rb0.sp - 0x250#64
  have hfb_bnd : fb.toNat + 592 ≤ 2 ^ 64 := by dsimp [fb]; bv_omega
  have hfb_align : fb.toNat % 16 = 0 := by dsimp [fb]; bv_omega
  sym_stack_alloc 592
  have hframe_top : ptsToUninit fb 592 =
      (ptsToUninit fb 0x1e0 ∗ ptsToUninit (rb0.sp - 0x70#64) 8 ∗
       ptsToUninit (rb0.sp - 0x70#64 + 8#64) 8 ∗ ptsToUninit (rb0.sp - 0x70#64 + 0x10#64) 16 ∗
       ptsToUninit (rb0.sp - 0x70#64 + 0x20#64) 16 ∗ ptsToUninit (rb0.sp - 0x70#64 + 0x30#64) 16 ∗
       ptsToUninit (rb0.sp - 0x70#64 + 0x40#64) 16 ∗ ptsToUninit (rb0.sp - 0x70#64 + 0x50#64) 16 ∗
       ptsToUninit (rb0.sp - 0x70#64 + 0x60#64) 16) := by
    have h := ptsToUninit_eq_segments [0x1e0, 8, 8, 16, 16, 16, 16, 16, 16] fb (by decide)
    dsimp only [listNatSum, UninitSegments] at h
    have h70 : fb + 0x1e0#64 = rb0.sp - 0x70#64 := by dsimp [fb]; bv_omega
    simpa only [BitVec.add_assoc, BitVec.reduceAdd, ← h70] using h
  rw [show rb0.sp - 592#64 = fb from rfl, hframe_top]
  -- Peel fields 1..3 and keep `rem6` intact for `stage1b_decode_456`.
  let v1 := BitVec.ofNat 8 rkBs.length :: rkBs
  let v2 := [cByte]; let v3 := [pByte]
  let rem6 := [0x22#8, BitVec.ofNat 8 ctBs.length] ++ ctBs ++
    [0x2a#8, BitVec.ofNat 8 pqBs.length] ++ pqBs ++
    [0x32#8, BitVec.ofNat 8 adBs.length] ++ adBs
  let rem5 := v3 ++ rem6; let rem4 := 0x18#8 :: rem5
  let rem3 := v2 ++ rem4; let rem2 := 0x10#8 :: rem3; let rem1 := v1 ++ rem2
  have hproto_rem : letProto = 0x0a#8 :: rem1 := by
    simp only [letProto, rem1, rem2, rem3, rem4, rem5, rem6, v1, v2, v3,
      List.cons_append, List.nil_append, List.append_assoc]
  have hpeel_outer : ptsTo slicePtr dqSlice (verByte :: (letProto ++ mac8)) =
      (ptsToU8 slicePtr dqSlice verByte ∗ ptsToU8 (slicePtr + 1#64) dqSlice 0x0a#8 ∗
       ptsTo (slicePtr + 2#64) dqSlice rem1 ∗
       ptsTo (slicePtr + (1#64 + BitVec.ofNat 64 letProto.length)) dqSlice mac8) := by
    rw [peel_byte (by simp [hmac8]; omega), peel_prefix (by simp [hmac8]; omega),
        hproto_rem, peel_byte (by simp [rem1, rem2, rem3, rem4, rem5, rem6, v1, v2, v3]; omega),
        show slicePtr + 1#64 + 1#64 = slicePtr + 2#64 by bv_omega, BitVec.add_assoc]
    simp only [sepConj_assoc]
  sep_rw [Entails.of_eq hpeel_outer]
  set p2 := slicePtr + 2#64
  have hpeel1 := peel_val_tag (p := p2) (dq := dqSlice) (rfl : rem1 = v1 ++ rem2) rfl
    (by simp [rem1, rem2, rem3, rem4, rem5, rem6, v1, v2, v3]; omega)
  set p3 := p2 + BitVec.ofNat 64 (v1.length + 1)
  have hpeel3 := peel_val_tag (p := p3) (dq := dqSlice) (rfl : rem3 = v2 ++ rem4) rfl
    (by simp [rem3, rem4, rem5, rem6, v2, v3]; omega)
  set p5 := p3 + BitVec.ofNat 64 (v2.length + 1)
  have hpeel5 : ptsTo p5 dqSlice rem5 =
      (ptsTo p5 dqSlice v3 ∗ ptsTo (p5 + BitVec.ofNat 64 v3.length) dqSlice rem6) :=
    peel_prefix (by simp [rem6, v3]; omega)
  set p6 := p5 + BitVec.ofNat 64 v3.length
  obtain ⟨hbudP, hbudS⟩ := bug13_phys_slots_budget (bsLen := (verByte :: (letProto ++ mac8)).length)
    (k1 := rem1.length) (k2 := 1 + ctBs.length + 1 + 1 + pqBs.length + 1 + 1 + adBs.length)
    (k3 := 1 + pqBs.length + 1 + 1 + adBs.length) (k4 := 1 + adBs.length)
    (ctLen := ctBs.length) (adLen := adBs.length)
    (by simp [rem1, rem2, rem3, rem4, rem5, rem6, v1, v2, v3, hbs_len, hproto_len]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmal72P : mallocPhysCost 72 ≤ bytesMergeStepPhys (Nat.max 72 (2 * rem1.length)) :=
    (mallocPhysCost_le_stepPhys (Nat.le_refl 72)).trans (bytesMergeStepPhys_mono (Nat.le_max_left 72 _))
  have hmal72P2 : mallocPhysCost 72 ≤
      bytesMergeStepPhys (Nat.max 72 (2 * (1 + ctBs.length + 1 + 1 + pqBs.length + 1 + 1 + adBs.length))) :=
    (mallocPhysCost_le_stepPhys (Nat.le_refl 72)).trans (bytesMergeStepPhys_mono (Nat.le_max_left 72 _))
  have hmal72S : mallocSlotsCost 72 ≤ 32 := mallocSlotsCost_le_32 72
  have hrem1_mreq : Nat.max 72 (2 * rem1.length) ≤ MAX_MALLOC_REQ :=
    Nat.max_le.mpr ⟨by unfold MAX_MALLOC_REQ; omega, by
      simp only [rem1, rem2, rem3, rem4, rem5, rem6, v1, v2, v3,
        List.length_append, List.length_cons, List.length_nil]
      unfold MAX_MALLOC_REQ; omega⟩
  -- Step prologue (`0x00..0xc4`) & bounds checks.
  sym_steps to 0x28
  rw [hx0, hx1, hx8, show rb0.sp - 0x70#64 = fb + 0x1e0#64 by dsimp [fb]; bv_omega,
      show (fb + 0x1e0#64) - 0x1e0#64 = fb by bv_omega]
  uninit_split fb, [0x40, 0x70, 0x18, 0x18, 0x20, 0x18, 16,
    8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 8, 0x40]
  sym_steps
  sym_branch hgt8
  swap; · exfalso; simp only [decide_eq_false_iff_not] at hgt8; rw [hmac8] at hgt8; bv_omega
  sym_steps
  sym_branch hverLo
  swap; · exfalso; simp only [decide_eq_false_iff_not] at hverLo; bv_omega
  sym_steps
  sym_branch hverHi
  swap; · exfalso; simp only [decide_eq_false_iff_not] at hverHi; bv_omega
  sym_steps
  sym_branch hbody0
  · exfalso; exact (show BitVec.ofNat 64 (letProto.length + mac8.length + 1) ≠ 9#64 by
      rw [hmac8]; bv_omega) (beq_iff_eq.mp hbody0)
  apply AtomSep.Reaches.with_ctx_ptsTo_discarded hcst8
  sym_steps to 0xc4
  apply AtomSep.Reaches.drop_discarded_after_regs
  have hcur1_sp : ptsTo (fb + 0x118#64) .full
      (leBytes64 (slicePtr + 1#64) ++ leBytes64 (BitVec.ofNat 64 (letProto.length + mac8.length + 1) - 9#64)) =
      (ptsToU64 (fb + 0x118#64) .full (slicePtr + 1#64) ∗
       ptsToU64 (fb + 0x120#64) .full (BitVec.ofNat 64 letProto.length)) := by
    rw [ptsToU64_pair_split, show BitVec.ofNat 64 (letProto.length + mac8.length + 1) - 9#64 =
      BitVec.ofNat 64 letProto.length by rw [hmac8]; bv_omega,
      show fb + 0x118#64 + 8#64 = fb + 0x120#64 by bv_omega]
  sep_rw [Entails.of_eq hcur1_sp]
  -- Field 1 (`0x0a`, `ratchetKey`, `bl bytes::merge` at `0x208`).
  sym_steps to 0x1f8
  refine Reaches.bupd_left (Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (Entails.trans (sepConj_mono_left _ (bupd_u64_uninit16 (fb + 0x128#64) 0xffffffffffffffff#64)) (bupd_frame_r _ _))) ?_
  sym_steps
  sep_rw [optVec_empty_pack m.Block (fb + 0x128#64) (by dsimp [fb]; bv_omega)]
  rw [show fb + 496#64 - 216#64 = fb + 0x118#64 by bv_omega,
      show fb + 496#64 - 200#64 = fb + 0x128#64 by bv_omega,
      show fb + 496#64 - 88#64 = fb + 0x198#64 by bv_omega,
      show BitVec.ofNat 64 (letProto.length + mac8.length + 1) - 9#64 - 1#64 =
        BitVec.ofNat 64 rem1.length by rw [hproto_rem, hmac8]; simp; bv_omega]
  sep_rw [cur_pack (fb + 0x198#64) (fb + 0x118#64) p2 rem1 (by dsimp [fb]; bv_omega) (by dsimp [fb]; bv_omega)
    (by rw [hbs_len, hproto_rem] at hsliceBnd; simp at hsliceBnd; dsimp [p2]; bv_omega)]
  have hrem1_lt62 : rem1.length < 2 ^ 62 := by
    simp [rem1, rem2, rem3, rem4, rem5, rem6, v1, v2, v3]; omega
  sym_call (env.hbytesMerge .lengthDelimited (fb + 0x128#64) (fb + 0x198#64) (fb + 0x118#64)
    p2 dqSlice [] rem1 physAvail slotsAvail)
  have hsimd := simd9To15_step (simd9To15_refl rb0) hcs
  have hv8 : rb_ret.simd.v8.truncate 64 = 1#64 := simd_v8_trunc64_of_cs hcs (by dsimp only; decide)
  rw [show mergeBytes .lengthDelimited rem1 = some (rkBs, rem2) from mergeBytes_lt128 hrk128]
  dsimp only; sym_open_inv as ⟨pa_1, sa_1, hx0_1, hpa_1, hsa_1⟩; rw [hx0_1]
  sep_rw [cur_unpack (fb + 0x198#64) (fb + 0x118#64) p2 (rfl : rem1 = v1 ++ rem2), Entails.of_eq hpeel1]
  -- Field 2 (`0x10`, `counter`, `bl int32::merge` at `0x250`).
  sym_steps to 0xec
  sym_branch hz2
  · exfalso; exact ofNat64_ne_zero (by simp [rem2]) (by simp [rem2, rem3, rem4, rem5, rem6, v2, v3]; omega)
      (beq_iff_eq.mp hz2)
  sym_steps to 0x244
  refine Reaches.bupd_left (Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (Entails.trans (sepConj_mono_left _ (bupd_u32_uninit8 (fb + 0x188#64) 0#32)) (bupd_frame_r _ _))) ?_
  sym_steps
  sep_rw [Entails.of_eq (hd8_u32_pair (fb + 0x188#64) hv8)]
  rw [show fb + 0x188#64 + 4#64 = fb + 0x18c#64 by bv_omega,
      show BitVec.ofNat 64 rem2.length - 1#64 = BitVec.ofNat 64 rem3.length by simp [rem2]; bv_omega]
  sep_rw [cur_pack (fb + 0x198#64) (fb + 0x118#64) p3 rem3 (by dsimp [fb]; bv_omega) (by dsimp [fb]; bv_omega)
    (by rw [hbs_len, hproto_rem] at hsliceBnd; simp [rem1, rem2] at hsliceBnd; dsimp [p3, p2]; bv_omega)]
  have hrem3_lt62 : rem3.length < 2 ^ 62 := by simp [rem3, rem4, rem5, rem6, v2, v3]; omega
  sym_call (env.hint32Merge .varint (fb + 0x18c#64) (fb + 0x198#64) (fb + 0x118#64)
    p3 dqSlice 0#32 rem3 pa_1 sa_1)
  have hsimd := simd9To15_step hsimd hcs
  have hv8 : rb_ret.simd.v8.truncate 64 = 1#64 := simd_v8_trunc64_step hv8 hcs
  rw [show LibsignalBinary.Proofs.Protocol.CodecsProstSpecs.mergeVarintField .varint rem3 =
        some (cByte.zeroExtend 64, rem4) from mergeVarintField_lt128 hc]
  dsimp only; sym_open_inv as ⟨hx0_2⟩
  rw [hx0_2, show (cByte.zeroExtend 64).truncate 32 = cByte.zeroExtend 32 by bv_omega]
  sep_rw [cur_unpack (fb + 0x198#64) (fb + 0x118#64) p3 (rfl : rem3 = v2 ++ rem4), Entails.of_eq hpeel3]
  -- Field 3 (`0x18`, `previousCounter`, `bl int32::merge` at `0x1a0`).
  sym_steps to 0xec
  sym_branch hz4
  · exfalso; exact ofNat64_ne_zero (by simp [rem4]) (by simp [rem4, rem5, rem6, v3]; omega)
      (beq_iff_eq.mp hz4)
  sym_steps to 0x194
  refine Reaches.bupd_left (Entails.trans (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (Entails.trans (sepConj_mono_left _ (bupd_u32_uninit8 (fb + 0x190#64) 0#32)) (bupd_frame_r _ _))) ?_
  sym_steps
  sep_rw [Entails.of_eq (hd8_u32_pair (fb + 0x190#64) hv8)]
  rw [show fb + 0x190#64 + 4#64 = fb + 0x194#64 by bv_omega,
      show BitVec.ofNat 64 rem4.length - 1#64 = BitVec.ofNat 64 rem5.length by simp [rem4]; bv_omega]
  sep_rw [cur_pack (fb + 0x198#64) (fb + 0x118#64) p5 rem5 (by dsimp [fb]; bv_omega) (by dsimp [fb]; bv_omega)
    (by rw [hbs_len, hproto_rem] at hsliceBnd; simp [rem1, rem2, rem3, rem4] at hsliceBnd; dsimp [p5, p3, p2]; bv_omega)]
  have hrem5_lt62 : rem5.length < 2 ^ 62 := by simp [rem5, rem6, v3]; omega
  sym_call (env.hint32Merge .varint (fb + 0x194#64) (fb + 0x198#64) (fb + 0x118#64)
    p5 dqSlice 0#32 rem5 pa_1 sa_1)
  have hsimd := simd9To15_step hsimd hcs
  rw [show LibsignalBinary.Proofs.Protocol.CodecsProstSpecs.mergeVarintField .varint rem5 =
        some (pByte.zeroExtend 64, rem6) from mergeVarintField_lt128 hp]
  dsimp only; sym_open_inv as ⟨hx0_3⟩
  rw [hx0_3, show (pByte.zeroExtend 64).truncate 32 = pByte.zeroExtend 32 by bv_omega]
  sep_rw [cur_unpack (fb + 0x198#64) (fb + 0x118#64) p5 (rfl : rem5 = v3 ++ rem6), Entails.of_eq hpeel5]
  sym_steps to 0x0e0
  sym_bind_regs r0e0
  -- Chain `stage1b_decode_456` → `stage2a_pack_and_encode` → `stage2b_mac_and_deser` → `stage3a` → `stage3b`!
  have hp6Bnd : p6.toNat + rem6.length ≤ 2 ^ 64 := by
    rw [hbs_len, hproto_rem] at hsliceBnd
    simp [rem1, rem2, rem3, rem4, rem5] at hsliceBnd; dsimp [p6, p5, p3, p2]; bv_omega
  refine Reaches.mono_pre (by sep_perm)
    (stage1b_decode_456 m env rb0 r0e0 (smTryFromStackNeed m) sretPtr slicePtr p6 dqSlice verByte
      ctBs pqBs adBs (verByte :: (letProto ++ mac8)).length pa_1 sa_1 _ _
      ⟨hsp0_align, Nat.le_refl _, hsp0_ge⟩ rfl rfl rfl (by simp [r0e0]) rfl rfl rfl rfl hsimd
      hct128 hpq128 had128 hp6Bnd (by omega) (by omega)
      fun r3b8 pa4 sa4 hsp3b8 hx29_3b8 hx19_3b8 hx20_3b8 hx21_3b8 hx24_3b8 hx27_3b8 hsimd2 hpa4 hsa4 => ?_)
  have hrejoin_slice : (ptsToU8 slicePtr dqSlice verByte ∗ ptsToU8 (slicePtr + 1#64) dqSlice 0x0a#8 ∗
      ptsTo p2 dqSlice v1 ∗ ptsToU8 (p2 + BitVec.ofNat 64 v1.length) dqSlice 0x10#8 ∗
      ptsTo p3 dqSlice v2 ∗ ptsToU8 (p3 + BitVec.ofNat 64 v2.length) dqSlice 0x18#8 ∗
      ptsTo p5 dqSlice v3 ∗ ptsTo p6 dqSlice rem6 ∗
      ptsTo (slicePtr + (1#64 + BitVec.ofNat 64 letProto.length)) dqSlice mac8) ⊢
      ptsTo slicePtr dqSlice (verByte :: (letProto ++ mac8)) := by
    rw [hpeel_outer, hpeel1, hpeel3, hpeel5]; sep_perm
  refine Reaches.mono_pre ?_
    (stage2a_to_ret m env rb0 r3b8 (smTryFromStackNeed m) sretPtr slicePtr dqSlice
      verByte cByte pByte rkBs ctBs pqBs adBs mac8 letProto pk pa4 sa4 physAvail slotsAvail sm
      ⟨hsp0_align, Nat.le_refl _, hsp0_ge⟩ hsp3b8 hx29_3b8 hx19_3b8 hx20_3b8 hx21_3b8 hx24_3b8 hx27_3b8
      hsimd2 hsret120 hbsMax hvHi hc hp hrkPos hrk128 hctPos hct128 hpqPos hpq128 hadPos had128
      hpkDes hmac8 rfl (by omega) (by omega) (by omega) (by omega)
      rfl rfl rfl rfl rfl rfl rfl rfl)
  sep_rw [hrejoin_slice]; sep_perm

end BugInjection.Proofs.Computational.Bug13.SignalMessageTryFrom

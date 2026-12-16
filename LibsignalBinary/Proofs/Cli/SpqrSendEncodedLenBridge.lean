/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import ProofLib.ABI.FrameAuto

/-!
# SPQR `prost::Message::encoded_len` `AbiSpec`, `CLZ` Helpers, & Pure `Proto` Bridges (`Cli.SpqrSendEncodedLenBridge`)

Defines `prostEncodedLenSpec`, delegates shared hardware `CLZ`/varint and overflow helpers from
`Spqr.ProtoEncodedLenLeaf`, and proves pure `encodedLen` equalities and non-overflow bounds for
`PqRatchetState` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge

open Arm64
open AtomSep (AbiSpec SepProp)
open CryptoVerification.LibsignalSpqrV1 (
  PolynomialEncoder PolynomialDecoder ProtoPolynomialEncoder ProtoPolynomialDecoder
  ChainPB VersionNegotiationPB V1State PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeMessage encodeOptMessage encodeState
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen varintLen_bounds u32VarintFieldEncodedLen i32VarintFieldEncodedLen
  bytesFieldEncodedLen chainPBEncodedLen versionNegotiationPBEncodedLen
  chainPBEncodedLen_eq_proto versionNegotiationPBEncodedLen_eq_proto
)

/-! ## 1. Generic `prost::Message::encoded_len` `AbiSpec` & Hardware `CLZ`/Varint Helpers -/

/-- Generic `prost::Message::encoded_len(&self @ x0) -> usize @ x0` contract. -/
@[expose] def prostEncodedLenSpec (selfPtr : BitVec 64) (ownPred : SepProp)
    (encLen stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr ∧ encLen < 2 ^ 63⌝ ∗ ownPred
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 encLen⌝ ∗ ownPred

#derive_abi_frames prostEncodedLenSpec

theorem hw_clz_lsr6_eq_varintLen (v : BitVec 64) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 =
      BitVec.ofNat 64 (varintLen v) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.hw_clz_lsr6_eq_varintLen v

theorem u32_field_nonzero {v : BitVec 32} (h : (v == 0#32) = false) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.u32_field_nonzero h

theorem u32_maxjump_nonzero {v : BitVec 32} (h : (v == 0#32) = false) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 3#64 =
      BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen v) := by
  have hv : v ≠ 0#32 := by simpa using h
  have := (varintLen_bounds (v.zeroExtend 64)).2; rw [hw_clz_lsr6_eq_varintLen]
  simp only [u32VarintFieldEncodedLen, hv, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem trunc32_sext64 (v : BitVec 32) : BitVec.truncate 32 (BitVec.signExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_signExtend, hi]; omega

theorem i32_field_zero {v : BitVec 32}
    (h : (BitVec.truncate 32 (BitVec.signExtend 64 v) == 0#32) = true) :
    BitVec.ofNat 64 (i32VarintFieldEncodedLen v) = 0#64 := by
  rw [trunc32_sext64] at h; have hv : v = 0#32 := by simpa using h
  subst hv; rfl

theorem i32_field_nonzero {v : BitVec 32}
    (h : (BitVec.truncate 32 (BitVec.signExtend 64 v) == 0#32) = false) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.signExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v.signExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (i32VarintFieldEncodedLen v) := by
  rw [trunc32_sext64] at h; have hv : v ≠ 0#32 := by simpa using h
  have := (varintLen_bounds (v.signExtend 64)).2; rw [hw_clz_lsr6_eq_varintLen]
  simp only [i32VarintFieldEncodedLen, hv, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem bytes_field_zero {bs : List (BitVec 8)} (hlen : bs.length < 2 ^ 63)
    (h : (BitVec.ofNat 64 bs.length == 0#64) = true) :
    BitVec.ofNat 64 bs.length = BitVec.ofNat 64 (bytesFieldEncodedLen bs) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.bytes_field_zero hlen h

theorem bytes_field_nonzero {bs : List (BitVec 8)} (h : (BitVec.ofNat 64 bs.length == 0#64) = false) :
    BitVec.ofNat 64 bs.length +
      ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 +
      1#64 = BitVec.ofNat 64 (bytesFieldEncodedLen bs) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.bytes_field_nonzero h

theorem ofNat_add_comm_eq (a b : Nat) : BitVec.ofNat 64 b + BitVec.ofNat 64 a = BitVec.ofNat 64 (a + b) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.ofNat_add_comm_eq a b

theorem msg_wrap_eq (inner : Nat) :
    BitVec.ofNat 64 inner + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 inner)) + 1#64 =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 inner) + inner) :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.msg_wrap_eq inner

theorem cmn_one_ofNat_false {cap : Nat} (hcap : cap < 2 ^ 63)
    (h : (BitVec.ofNat 64 cap + 1#64 == 0#64) = true) : False :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.cmn_one_ofNat_false hcap h

theorem adds_ofNat_hs_false {a b : Nat} (hfit : a + b < 2 ^ 64)
    (h : decide (18446744073709551616 ≤ (BitVec.ofNat 64 a).toNat + (BitVec.ofNat 64 b).toNat) = true) : False :=
  LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf.adds_ofNat_hs_false hfit h

/-! ## 2. Pure `encodedLen` Models & `LibsignalSpqrV1.Proto` Bridge Theorems -/

@[expose] def repeatedBytesFieldEncodedLen (vss : List (List (BitVec 8))) : Nat :=
  vss.foldl (fun acc v => acc + (varintLen (BitVec.ofNat 64 v.length) + v.length)) 0 + vss.length

@[expose] def boolFieldEncodedLen (b : Bool) : Nat := if b then 2 else 0

theorem encodeMessage_length {M : Type} (encRaw : M → List (BitVec 8))
    (tag : BitVec 32) (m : M) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeMessage encRaw tag m).length =
      1 + varintLen (BitVec.ofNat 64 (encRaw m).length) + (encRaw m).length :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encodeMessage_length encRaw tag m htag

@[expose] def protoPolyEncoderEncodedLen (pb : ProtoPolynomialEncoder) : Nat :=
  u32VarintFieldEncodedLen pb.idx + repeatedBytesFieldEncodedLen pb.pts +
    repeatedBytesFieldEncodedLen pb.polys

@[expose] def protoPolyDecoderEncodedLen (pb : ProtoPolynomialDecoder) : Nat :=
  u32VarintFieldEncodedLen pb.ptsNeeded + u32VarintFieldEncodedLen pb.polys +
    repeatedBytesFieldEncodedLen pb.pts + boolFieldEncodedLen pb.isComplete

theorem polyEncoder_encodedLen_eq (m : PolynomialEncoder) :
    PolynomialEncoder.encodedLen m =
      u32VarintFieldEncodedLen m.idx + repeatedBytesFieldEncodedLen m.pts +
        repeatedBytesFieldEncodedLen m.polys :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.polyEncoder_encodedLen_eq m

theorem polyDecoder_encodedLen_eq (m : PolynomialDecoder) :
    PolynomialDecoder.encodedLen m =
      u32VarintFieldEncodedLen m.ptsNeeded + u32VarintFieldEncodedLen m.polys +
        repeatedBytesFieldEncodedLen m.pts + boolFieldEncodedLen m.isComplete :=
  LibsignalBinary.Proofs.Spqr.ProtoVarintBase.polyDecoder_encodedLen_eq m

@[expose] def optMsgFieldLen (innerLen : Nat) : Nat :=
  1 + varintLen (BitVec.ofNat 64 innerLen) + innerLen

@[expose] def optVersionNegotiationPBFieldEncodedLen : Option VersionNegotiationPB → Nat
  | none => 0
  | some vn => optMsgFieldLen (versionNegotiationPBEncodedLen vn)

theorem optVersionNegotiationPBFieldEncodedLen_eq_proto (tag : BitVec 32)
    (opt : Option VersionNegotiationPB) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeOptMessage VersionNegotiationPB.encodeRaw tag opt).length =
      optVersionNegotiationPBFieldEncodedLen opt := by
  rw [LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encodeOptMessage_length _ tag opt htag]
  cases opt with
  | none => rfl
  | some vn =>
    have hvn : (VersionNegotiationPB.encodeRaw vn).length = versionNegotiationPBEncodedLen vn :=
      versionNegotiationPBEncodedLen_eq_proto vn
    simp [optVersionNegotiationPBFieldEncodedLen, optMsgFieldLen, hvn]

@[expose] def optChainPBFieldEncodedLen : Option ChainPB → Nat
  | none => 0
  | some ch => optMsgFieldLen (chainPBEncodedLen ch)

theorem optChainPBFieldEncodedLen_eq_proto (tag : BitVec 32)
    (opt : Option ChainPB) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    (encodeOptMessage ChainPB.encodeRaw tag opt).length = optChainPBFieldEncodedLen opt := by
  rw [LibsignalBinary.Proofs.Spqr.ProtoVarintBase.encodeOptMessage_length _ tag opt htag]
  cases opt with
  | none => rfl
  | some ch =>
    have hch : (ChainPB.encodeRaw ch).length = chainPBEncodedLen ch := chainPBEncodedLen_eq_proto ch
    simp [optChainPBFieldEncodedLen, optMsgFieldLen, hch]

theorem chainPB_encodedLen_eq_encode_length (ch : ChainPB) :
    chainPBEncodedLen ch = (ChainPB.encode ch).length ∧
      ChainPB.encodedLen ch = (ChainPB.encode ch).length ∧
      ChainPB.encodedLen ch = (ChainPB.encodeRaw ch).length :=
  ⟨(chainPBEncodedLen_eq_proto ch).symm, rfl, rfl⟩

@[expose] def optPqRatchetInnerFieldEncodedLen : Option PqRatchetState.Inner → Nat
  | none => 0
  | some (.v1 pb) => optMsgFieldLen (V1State.encodedLen pb)

theorem optPqRatchetInnerFieldEncodedLen_eq_proto (opt : Option PqRatchetState.Inner) :
    (match opt with | none => ([] : List (BitVec 8)) | some i => PqRatchetState.Inner.encode i).length =
      optPqRatchetInnerFieldEncodedLen opt := by
  cases opt with
  | none => rfl
  | some i =>
    cases i with
    | v1 pb =>
      dsimp only [PqRatchetState.Inner.encode, optPqRatchetInnerFieldEncodedLen, optMsgFieldLen]
      exact encodeMessage_length V1State.encodeRaw 3#32 pb ⟨by decide, by decide⟩

/-- Total pre-reserved buffer capacity computed by `PqRatchetState::encoded_len`. -/
@[expose] def pqRatchetStateEncodedLen (st : PqRatchetState) : Nat :=
  optVersionNegotiationPBFieldEncodedLen st.versionNegotiation +
    optChainPBFieldEncodedLen st.chain + optPqRatchetInnerFieldEncodedLen st.inner

theorem pqRatchetStateEncodedLen_eq_encodeState_length (st : PqRatchetState) :
    pqRatchetStateEncodedLen st = (encodeState st).length ∧
      PqRatchetState.encodedLen st = (encodeState st).length := by
  refine ⟨?_, rfl⟩
  unfold pqRatchetStateEncodedLen encodeState PqRatchetState.encode PqRatchetState.encodeRaw
  simp only [List.length_append,
    optVersionNegotiationPBFieldEncodedLen_eq_proto 1#32 st.versionNegotiation ⟨by decide, by decide⟩,
    optChainPBFieldEncodedLen_eq_proto 2#32 st.chain ⟨by decide, by decide⟩]
  congr 1; exact (optPqRatchetInnerFieldEncodedLen_eq_proto st.inner).symm

/-- Non-overflow sub-message bounds inherited from `(Proto.encodeState st).length < B`. -/
theorem pqRatchetState_subbounds_of_lt {st : PqRatchetState} {B : Nat}
    (hfit : (encodeState st).length < B) :
    pqRatchetStateEncodedLen st < B ∧
      (∀ vn, st.versionNegotiation = some vn →
        versionNegotiationPBEncodedLen vn < B ∧ VersionNegotiationPB.encodedLen vn < B) ∧
      (∀ ch, st.chain = some ch →
        chainPBEncodedLen ch < B ∧ ChainPB.encodedLen ch < B) ∧
      (∀ pb, st.inner = some (.v1 pb) →
        V1State.encodedLen pb < B ∧ V1State.encodedLen pb < B) := by
  rw [← (pqRatchetStateEncodedLen_eq_encodeState_length st).1] at hfit
  refine ⟨hfit, ?_, ?_, ?_⟩
  · intro vn hvn; unfold pqRatchetStateEncodedLen at hfit; rw [hvn] at hfit
    dsimp only [optVersionNegotiationPBFieldEncodedLen, optMsgFieldLen] at hfit
    rw [versionNegotiationPBEncodedLen_eq_proto vn]; omega
  · intro ch hch; unfold pqRatchetStateEncodedLen at hfit; rw [hch] at hfit
    dsimp only [optChainPBFieldEncodedLen, optMsgFieldLen] at hfit
    rw [chainPBEncodedLen_eq_proto ch]; omega
  · intro pb hpb; unfold pqRatchetStateEncodedLen at hfit; rw [hpb] at hfit
    dsimp only [optPqRatchetInnerFieldEncodedLen, optMsgFieldLen] at hfit; omega

end LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge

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
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a -- proof-setup: allow-public-import

/-!
# `PreKeySignalMessage` Layouts, Specifications, & Pure Codec Bridges (`Protocol.CodecsPksm1`)

Defines the `248`-byte `PreKeySignalMessage` layouts (`OptPreKeyIdAt`, `OptKyberPayloadOwn`,
`PreKeySignalMessageOwn`, `PreKeySignalMessageResultOwn`, `PreKeySignalMessageOptOwn`),
the `rfl`-identical `AbiSpec` contracts (`signalMessageTryFromSpec`, `pksmTryFromSpec`,
`pksmNewSpec`), the infallible pure constructor `pksmBuild` (`pksmBuild_eq_ok_new`), and re-exports
the shared `encodeVarint` / `encoded_len` / `VecU8CapOwn` bridges from `CodecsWireMsg5a` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm1

open Arm64
open AtomSep (
  SepProp Dfrac AbiSpec ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit sepExists
)
open CryptoGames.LibsignalSession (
  PublicKey IdentityKey SignalMessage SignalProtocolError
)
open CryptoGames.LibsignalSessionApi (
  KyberPayload PreKeySignalMessage
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Generated.Protocol (
  rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom
  rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustBoxSliceOwn PublicKeyAt IdentityKeyAt
  SignalProtocolErrorOwn SignalProtocolErrorAnyOwn
  SignalMessageOwn SignalMessageResultOwn
)

/-! ## 1. Atoms, Symbol Names, & `248`-Byte `PreKeySignalMessage` Layouts -/

abbrev pksmTryFromAtom :=
  rNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_fromAtom

abbrev pksmNewAtom :=
  rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom

@[expose] def signalMessageTryFromSym : String :=
  "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"

@[expose] def pksmTryFromSym : String :=
  "_RNvXs5_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"

@[expose] def pksmNewSym : String :=
  "_RNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3new"

/-- `8`-byte `Option<PreKeyId>` (`rfl`-identical to `Cli.ExtDepsTypes.OptPreKeyIdAt`). -/
@[expose] def OptPreKeyIdAt (ptr : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail4 : List (BitVec 8),
      ⌜ptr.toNat + 8 ≤ 2 ^ 64 ∧ tail4.length = 4⌝ ∗
      ptsToU32 ptr dq 0#32 ∗
      ptsTo (ptr + 4#64) dq tail4
  | some id =>
    ⌜ptr.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToU32 ptr dq 1#32 ∗
    ptsToU32 (ptr + 4#64) dq id

/-- `24`-byte `Option<KyberPayload>` (`rfl`-identical to `Cli.ExtDepsTypes.OptKyberPayloadOwn`). -/
@[expose] def OptKyberPayloadOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (opt : Option KyberPayload) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail16 : List (BitVec 8),
      ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ tail16.length = 16⌝ ∗
      ptsToU64 ptr dq 0#64 ∗
      ptsTo (ptr + 8#64) dq tail16
  | some kp =>
    ∃ₛ pad4 : List (BitVec 8),
      ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
      RustBoxSliceOwn block ptr dq kp.ciphertext ∗
      ptsToU32 (ptr + 16#64) dq kp.preKeyId ∗
      ptsTo (ptr + 20#64) dq pad4

/-- `248 = 0xf8`-byte `PreKeySignalMessage` (`rfl`-identical to
`Cli.ExtDepsTypes.PreKeySignalMessageOwn`). -/
@[expose] def PreKeySignalMessageOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8))) : SepProp :=
  ∃ₛ pad7 : List (BitVec 8),
    ⌜ptr.toNat + 248 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
    SignalMessageOwn block ptr dq pm.message innerAddrs ∗
    OptPreKeyIdAt (ptr + 0x78#64) dq pm.preKeyId ∗
    RustBoxSliceOwn block (ptr + 0x80#64) dq pm.serialized ∗
    OptKyberPayloadOwn block (ptr + 0x90#64) dq pm.kyberPayload ∗
    PublicKeyAt (ptr + 0xa8#64) dq pm.baseKey ∗
    IdentityKeyAt (ptr + 0xc8#64) dq pm.identityKey ∗
    ptsToU32 (ptr + 0xe8#64) dq pm.registrationId ∗
    ptsToU32 (ptr + 0xec#64) dq pm.signedPreKeyId ∗
    ptsToU8 (ptr + 0xf0#64) dq pm.messageVersion ∗
    ptsTo (ptr + 0xf1#64) dq pad7

/-- `248`-byte `Result<PreKeySignalMessage, SignalProtocolError>` (`rfl`-identical to
`Cli.ExtDepsTypes.PreKeySignalMessageResultOwn`). -/
@[expose] def PreKeySignalMessageResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError (PreKeySignalMessage × Option (List (BitVec 8)))) : SepProp :=
  match res with
  | .ok (pm, innerAddrs) => PreKeySignalMessageOwn block sretPtr dq pm innerAddrs
  | .error err =>
    ∃ₛ tail192 : List (BitVec 8),
      ⌜sretPtr.toNat + 248 ≤ 2 ^ 64 ∧ tail192.length = 192⌝ ∗
      ptsToU64 sretPtr dq vecNoneNicheWord ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail192

/-- `248`-byte `PreKeySignalMessage::try_from` output (`rfl`-identical to
`Cli.ExtDepsTypes.PreKeySignalMessageOptOwn`). -/
@[expose] def PreKeySignalMessageOptOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (opt : Option PreKeySignalMessage) : SepProp :=
  match opt with
  | some pm => PreKeySignalMessageOwn block sretPtr .full pm pm.message.addresses
  | none =>
    ∃ₛ tail192 : List (BitVec 8),
      ⌜sretPtr.toNat + 248 ≤ 2 ^ 64 ∧ tail192.length = 192⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 0x38#64) .full tail192

/-! ## 2. `rfl`-Identical `AbiSpec`s (`signalMessageTryFromSpec`, `pksmTryFromSpec`, `pksmNewSpec`) -/

/-- `SignalMessage::try_from(slice @ x0/x1, sret @ x8 : 120 B)` (`rfl`-identical to
`Cli.ExtDepsProtocol1.signalMessageTryFromSpec`). -/
@[expose] def signalMessageTryFromSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match SignalMessage.tryFrom protoSignalCodec bs with
       | .ok sm => SignalMessageOwn block sretPtr .full sm sm.addresses
       | .error err => SignalMessageResultOwn block sretPtr .full (.error err)) ∗
      ptsTo slicePtr dqSlice bs ∗ heap pa sa

#derive_abi_frames signalMessageTryFromSpec

/-- `PreKeySignalMessage::try_from(slice @ x0/x1, sret @ x8 : 248 B)` (`rfl`-identical to
`Cli.ExtDepsProtocol1.pksmTryFromSpec`). -/
@[expose] def pksmTryFromSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 248 ∗ ptsTo slicePtr dqSlice bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PreKeySignalMessageOptOwn block sretPtr (pksmParse bs) ∗
      ptsTo slicePtr dqSlice bs ∗ heap pa sa

#derive_abi_frames pksmTryFromSpec

/-- Concrete `PreKeySignalMessage::new` model (`protocol.rs:341-379`, infallible `Ok`). -/
@[expose] def pksmBuild (ver : BitVec 8) (regId : BitVec 32) (opkId : Option (BitVec 32))
    (spkId : BitVec 32) (kyberOpt : Option KyberPayload) (baseKey : PublicKey)
    (ik : IdentityKey) (sm : SignalMessage) :
    Except SignalProtocolError PreKeySignalMessage :=
  .ok (PreKeySignalMessage.new ver regId opkId spkId kyberOpt baseKey ik sm)

/-- Pure soundness bridge connecting `pksmBuild` directly to
`CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new`. -/
@[simp] theorem pksmBuild_eq_ok_new (ver : BitVec 8) (regId : BitVec 32)
    (opkId : Option (BitVec 32)) (spkId : BitVec 32) (kyberOpt : Option KyberPayload)
    (baseKey : PublicKey) (ik : IdentityKey) (sm : SignalMessage) :
    pksmBuild ver regId opkId spkId kyberOpt baseKey ik sm =
      .ok (PreKeySignalMessage.new ver regId opkId spkId kyberOpt baseKey ik sm) :=
  rfl

/-- `PreKeySignalMessage::new(ver @ w0, regId @ w1, opkTag @ w2, opkId @ w3, spkId @ w4,
kyberOptPtr @ x5, baseKeyPtr @ x6, ikPtr @ x7, [sp] = smPtr, sret @ x8 : 248 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol1.pksmNewSpec`). -/
@[expose] def pksmNewSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (pksmBuildFn : BitVec 8 → BitVec 32 → Option (BitVec 32) → BitVec 32 →
      Option KyberPayload → PublicKey → IdentityKey → SignalMessage →
      Except SignalProtocolError PreKeySignalMessage)
    (sretPtr kyberOptPtr baseKeyPtr ikPtr smPtr : BitVec 64) (dqBk dqIk : Dfrac)
    (ver : BitVec 8) (regId : BitVec 32) (opkId : Option (BitVec 32)) (spkId : BitVec 32)
    (kyberOpt : Option KyberPayload) (baseKey : PublicKey) (ik : IdentityKey)
    (sm : SignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧
      rb.x0.truncate 8 = ver ∧ rb.x1.truncate 32 = regId ∧
      (match opkId with
       | none => rb.x2.truncate 32 = 0#32
       | some id => rb.x2.truncate 32 = 1#32 ∧ rb.x3.truncate 32 = id) ∧
      rb.x4.truncate 32 = spkId ∧
      rb.x5 = kyberOptPtr ∧ rb.x6 = baseKeyPtr ∧ rb.x7 = ikPtr ∧
      rb.sp.toNat + 8 ≤ 2 ^ 64 ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 248 ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 248 ∗
    ptsToU64 rb.sp .full smPtr ∗
    OptKyberPayloadOwn block kyberOptPtr .full kyberOpt ∗
    PublicKeyAt baseKeyPtr dqBk baseKey ∗
    IdentityKeyAt ikPtr dqIk ik ∗
    SignalMessageOwn block smPtr .full sm innerAddrs ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      PreKeySignalMessageResultOwn block sretPtr .full
        ((pksmBuildFn ver regId opkId spkId kyberOpt baseKey ik sm).map (·, innerAddrs)) ∗
      ptsToU64 rb.sp .full smPtr ∗
      ptsToUninit kyberOptPtr 24 ∗
      PublicKeyAt baseKeyPtr dqBk baseKey ∗
      IdentityKeyAt ikPtr dqIk ik ∗
      ptsToUninit smPtr 120 ∗
      heap pa sa

#derive_abi_frames pksmNewSpec

/-! ## 3. Re-exported Pure `encodeVarint`, `encoded_len`, & `VecU8CapOwn` Helpers -/

export LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  spqrProto_encodeVarint_length spqrProto_encodeVarint_eq_sessionApi
  prostBytesField_eq_spqr prostUint32Field_eq_spqr prostBytesField_len
)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  prostU32Field_len protoWirePreKeySignalMessageEncodedLen_eq hw_versionByte_eq
  uninit_split_at cap_ne_len_of_lt
)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  cap_sub_len_not_lt vecU8CapOwn_open_push1 vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_close_copy
)

end LibsignalBinary.Proofs.Protocol.CodecsPksm1

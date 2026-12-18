/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `ProtocolAtoms` `keygen` Record Constructors & Serializers Specifications (`Protocol.KeygenCodecsDefs`)

Defines the `0-sorry` placement invariants (`ProtocolKeygenPlacement`, including the verified
ICF alias `kemSecretKeySerdeSym` = `Xs4` → `Xs3`), persistent loaded-code context
(`ProtocolKeygenLoadedCtx`), exact `DeserHeap0` `AbiSpec`s with `.FrameX16`/`.FrameX30` lemmas,
and `ProtocolKeygenContracts` for the 7 non-crypto `ProtocolAtoms` required by `keygen`
(plus pooled `curve::PublicKey::serialize` and `curve::PrivateKey::serialize`):
1. `IdentityKeyPair::serialize` (returns `Box<[u8]>` in `(x0, x1)`),
2. `PreKeyRecord::serialize` (`P041`, returns `Result<Vec<u8>, SPE>` via `x8` `48` B),
3. `PreKeyRecord::new` (returns `PreKeyRecord` via `x8` `56` B),
4. `PreKeyRecord::public_key` (returns `Result<PublicKey, SPE>` via `x8` `48` B, zero allocs),
5. `<curve::PublicKey as KeySerde>::serialize` (`Xs1`, returns `Vec<u8>` via `x8` `24` B),
6. `<curve::PrivateKey as KeySerde>::serialize` (`Xs2`, tail-calls `PrivateKey::serialize`, `x8` `24` B),
7. `<kem::Key<Public> as KeySerde>::serialize` (`Xs3`) and ICF-aliased
   `<kem::Key<Secret> as KeySerde>::serialize` (`Xs4`, returns `Vec<u8>` via `x8` `24` B).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName AbiSpec AbiCallOk
  CodeAtomLoaded ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngBlock)
open CryptoGames.LibsignalSession (PublicKey PrivateKey IdentityKey KeyPair)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure PreKeyRecordStructure
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn RustVecU8Own ResultNeg2Own
  PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyPairAt PreKeyRecordOwn
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  BoxSliceRegsOwn publicKeySerializeSym privateKeySerializeSym
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Generated.Protocol (
  rNvMs0_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPair9serializeAtom
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord9serializeAtom
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord3newAtom
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord10public_keyAtom
  rNvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve9PublicKeyNtB5_8KeySerde9serializeAtom
  rNvXs2_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve10PrivateKeyNtB5_8KeySerde9serializeAtom
  rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyINtNtB9_3kem3KeyNtB15_6PublicENtB5_8KeySerde9serializeAtom
)

/-! ## 1. Mangled Symbols, ICF Alias (`Xs4` = `Xs3`), Placement, & Loaded Context -/

/-- Mangled symbol for `libsignal_protocol::identity_key::IdentityKeyPair::serialize`. -/
@[expose] def identityKeyPairSerializeSym : String :=
  "_RNvMs0_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPair9serialize"

/-- Mangled symbol for `libsignal_protocol::state::prekey::PreKeyRecord::serialize` (`P041`). -/
@[expose] def preKeyRecordSerializeSym : String :=
  "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord9serialize"

/-- Mangled symbol for `libsignal_protocol::state::prekey::PreKeyRecord::new`. -/
@[expose] def preKeyRecordNewSym : String :=
  "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord3new"

/-- Mangled symbol for `libsignal_protocol::state::prekey::PreKeyRecord::public_key`. -/
@[expose] def preKeyRecordPublicKeySym : String :=
  "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord10public_key"

/-- Mangled symbol for `<curve::PublicKey as KeySerde>::serialize` (`Xs1`). -/
@[expose] def curvePubKeySerdeSym : String :=
  "_RNvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve9PublicKeyNtB5_8KeySerde9serialize"

/-- Mangled symbol for `<curve::PrivateKey as KeySerde>::serialize` (`Xs2`). -/
@[expose] def curvePrivKeySerdeSym : String :=
  "_RNvXs2_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve10PrivateKeyNtB5_8KeySerde9serialize"

/-- Mangled symbol for `<kem::Key<Public> as KeySerde>::serialize` (`Xs3`). -/
@[expose] def kemPubKeySerdeSym : String :=
  "_RNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyINtNtB9_3kem3KeyNtB15_6PublicENtB5_8KeySerde9serialize"

/-- Mangled symbol for `<kem::Key<Secret> as KeySerde>::serialize` (`Xs4`, ICF-merged with `Xs3`). -/
@[expose] def kemSecretKeySerdeSym : String :=
  "_RNvXs4_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyINtNtB9_3kem3KeyNtB15_6SecretENtB5_8KeySerde9serialize"

abbrev identityKeyPairSerializeAtom :=
  rNvMs0_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPair9serializeAtom
abbrev preKeyRecordSerializeAtom :=
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord9serializeAtom
#derive_code_word_tree preKeyRecordSerializeAtom
abbrev preKeyRecordNewAtom :=
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord3newAtom
abbrev preKeyRecordPublicKeyAtom :=
  rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord10public_keyAtom
abbrev curvePubKeySerdeAtom :=
  rNvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve9PublicKeyNtB5_8KeySerde9serializeAtom
abbrev curvePrivKeySerdeAtom :=
  rNvXs2_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyNtNtCsam87zzszM7h_14libsignal_core5curve10PrivateKeyNtB5_8KeySerde9serializeAtom
abbrev kemPubKeySerdeAtom :=
  rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5state13signed_prekeyINtNtB9_3kem3KeyNtB15_6PublicENtB5_8KeySerde9serializeAtom

/-- Static symbol-to-atom and ICF-alias invariants for the 7 `keygen` `ProtocolAtoms` (including
`Xs4` = `kemSecretKeySerdeSym` aliasing `Xs3` = `kemPubKeySerdeAtom`). -/
structure ProtocolKeygenPlacement (pl : LinkPlacement) : Prop where
  no_veneers : ∀ id off, pl.veneerAt id off = none := by intro _ _; rfl
  sym_id_kp_serialize :
    pl.symAddr identityKeyPairSerializeSym = pl.atomAddr identityKeyPairSerializeAtom.id := by decide
  sym_pk_rec_serialize :
    pl.symAddr preKeyRecordSerializeSym = pl.atomAddr preKeyRecordSerializeAtom.id := by decide
  sym_pk_rec_new :
    pl.symAddr preKeyRecordNewSym = pl.atomAddr preKeyRecordNewAtom.id := by decide
  sym_pk_rec_public_key :
    pl.symAddr preKeyRecordPublicKeySym = pl.atomAddr preKeyRecordPublicKeyAtom.id := by decide
  sym_curve_pub_serde :
    pl.symAddr curvePubKeySerdeSym = pl.atomAddr curvePubKeySerdeAtom.id := by decide
  sym_curve_priv_serde :
    pl.symAddr curvePrivKeySerdeSym = pl.atomAddr curvePrivKeySerdeAtom.id := by decide
  sym_kem_pub_serde :
    pl.symAddr kemPubKeySerdeSym = pl.atomAddr kemPubKeySerdeAtom.id := by decide
  sym_kem_secret_serde :
    pl.symAddr kemSecretKeySerdeSym = pl.atomAddr kemPubKeySerdeAtom.id := by decide

/-- Persistent code-atom bundle for the 7 non-crypto `keygen` `ProtocolAtoms`. -/
@[expose] def ProtocolKeygenLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded identityKeyPairSerializeAtom pl ∗
  CodeAtomLoaded preKeyRecordSerializeAtom pl ∗
  CodeAtomLoaded preKeyRecordNewAtom pl ∗
  CodeAtomLoaded preKeyRecordPublicKeyAtom pl ∗
  CodeAtomLoaded curvePubKeySerdeAtom pl ∗
  CodeAtomLoaded curvePrivKeySerdeAtom pl ∗
  CodeAtomLoaded kemPubKeySerdeAtom pl

instance instSepPersistentProtocolKeygenLoadedCtx (pl : LinkPlacement) :
    SepPersistent (ProtocolKeygenLoadedCtx pl) := by
  unfold ProtocolKeygenLoadedCtx; infer_instance

/-! ## 2. Amortized `DeserHeap0` Cost Constants & `AbiSpec`s (`C03`–`C06`) -/

/-- Amortized physical-byte charge of `IdentityKeyPair::serialize` (`33`B + `32`B + `69`B). -/
@[expose] def ID_KP_SER_POOL_PHYS : Nat := 2048

/-- Amortized `1/6400`-slot charge of `IdentityKeyPair::serialize`. -/
@[expose] def ID_KP_SER_POOL_SLOTS6400 : Nat := 2048

/-- Amortized physical-byte charge of `PreKeyRecord::serialize` (`P041`) for `pubBytes` + `privBytes`. -/
@[expose] def preKeySerPoolPhys (pubLen privLen : Nat) : Nat :=
  poolAllocPhys (pubLen + privLen + 32) + 1024

/-- Amortized `1/6400`-slot charge of `PreKeyRecord::serialize` (`P041`). -/
@[expose] def preKeySerPoolSlots6400 (pubLen privLen : Nat) : Nat :=
  poolAllocSlots6400 (pubLen + privLen + 32) + 1024

/-- Amortized physical-byte charge of `PreKeyRecord::new` (up to `5` small allocs: `PublicKey::serialize`,
`PrivateKey::serialize`, and `Vec` copies without dealloc refund). -/
@[expose] def PREKEY_NEW_POOL_PHYS : Nat := 2048

/-- Amortized `1/6400`-slot charge of `PreKeyRecord::new` (up to `5` small allocs without dealloc
refund). -/
@[expose] def PREKEY_NEW_POOL_SLOTS6400 : Nat := 2048

/-- `IdentityKeyPair::serialize(&self @ x0) -> Box<[u8]>` in `(x0, x1)` on `DeserHeap0` (`C03`). -/
@[expose] def identityKeyPairSerializeDeserSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (ik : IdentityKey) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 128 + 4960
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      ID_KP_SER_POOL_PHYS ≤ remPhys ∧ ID_KP_SER_POOL_SLOTS6400 ≤ remSlots6400⌝ ∗
    IdentityKeyPairAt selfPtr dqSelf ik sk ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ rb' =>
    IdentityKeyPairAt selfPtr dqSelf ik sk ∗
    BoxSliceRegsOwn (MallocngBlock γ) rb'.x0 rb'.x1
      (IdentityKeyPairStructure.encode ⟨ik.publicKey.serialize, sk.bytes.toList⟩) ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - ID_KP_SER_POOL_PHYS) (remSlots6400 - ID_KP_SER_POOL_SLOTS6400)

#derive_abi_frames identityKeyPairSerializeDeserSpec

/-- `PreKeyRecord::serialize(&self @ x0) -> Result<Vec<u8>, SignalProtocolError>` (`P041`, `48` B
via `x8`) on `DeserHeap0` (`C04`). -/
@[expose] def preKeyRecordSerializeDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 128 + 4960
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      pubBytes.length + privBytes.length + 32 ≤ 2 ^ 30 ∧
      preKeySerPoolPhys pubBytes.length privBytes.length ≤ remPhys ∧
      preKeySerPoolSlots6400 pubBytes.length privBytes.length ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 48 ∗
    PreKeyRecordOwn (MallocngBlock γ) selfPtr dqSelf pubBytes privBytes preKeyId ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ResultNeg2Own (MallocngBlock γ) 24 (RustVecU8Own (MallocngBlock γ)) sretPtr .full
      (.ok (PreKeyRecordStructure.encode ⟨preKeyId, pubBytes, privBytes⟩)) ∗
    PreKeyRecordOwn (MallocngBlock γ) selfPtr dqSelf pubBytes privBytes preKeyId ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - preKeySerPoolPhys pubBytes.length privBytes.length)
      (remSlots6400 - preKeySerPoolSlots6400 pubBytes.length privBytes.length)

#derive_abi_frames preKeyRecordSerializeDeserSpec

/-- `PreKeyRecord::new(id @ w0, kpPtr @ x1) -> PreKeyRecord` (`56` B via `x8`) on `DeserHeap0`
(`C05`). -/
@[expose] def preKeyRecordNewDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr kpPtr : BitVec 64) (dqKp : Dfrac) (preKeyId : BitVec 32) (kp : KeyPair)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 128 + 4880
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0.truncate 32 = preKeyId ∧ rb.x1 = kpPtr ∧
      sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      PREKEY_NEW_POOL_PHYS ≤ remPhys ∧ PREKEY_NEW_POOL_SLOTS6400 ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 56 ∗ KeyPairAt kpPtr dqKp kp ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    PreKeyRecordOwn (MallocngBlock γ) sretPtr .full
      kp.publicKey.serialize kp.privateKey.bytes.toList preKeyId ∗
    KeyPairAt kpPtr dqKp kp ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - PREKEY_NEW_POOL_PHYS) (remSlots6400 - PREKEY_NEW_POOL_SLOTS6400)

#derive_abi_frames preKeyRecordNewDeserSpec

/-- `PreKeyRecord::public_key(&self @ x0) -> Result<PublicKey, SignalProtocolError>` (`48` B via
`x8`, zero heap allocations) (`C05`). -/
@[expose] def preKeyRecordPublicKeySpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = selfPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      pubBytes.length < 2 ^ 63⌝ ∗
    ptsToUninit sretPtr 48 ∗
    PreKeyRecordOwn block selfPtr dqSelf pubBytes privBytes preKeyId
  post := fun _ _ =>
    ResultNeg2Own block 32 PublicKeyAt sretPtr .full (PublicKey.deserialize pubBytes) ∗
    PreKeyRecordOwn block selfPtr dqSelf pubBytes privBytes preKeyId

#derive_abi_frames preKeyRecordPublicKeySpec

/-- Pooled `curve::PublicKey::serialize(&self @ x0) -> Box<[u8]>` in `(x0, x1)` on `DeserHeap0`
(`C06`). -/
@[expose] def publicKeySerializeDeserSpec (γ : GName) (pl : LinkPlacement)
    (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 32 + 4880
  pre := fun rb =>
    ⌜rb.x0 = pkPtr ∧
      poolAllocPhys 33 ≤ remPhys ∧ poolAllocSlots6400 33 ≤ remSlots6400⌝ ∗
    PublicKeyAt pkPtr dqPk pk ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ rb' =>
    PublicKeyAt pkPtr dqPk pk ∗
    BoxSliceRegsOwn (MallocngBlock γ) rb'.x0 rb'.x1 pk.serialize ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 33) (remSlots6400 - poolAllocSlots6400 33)

#derive_abi_frames publicKeySerializeDeserSpec

/-- Pooled `curve::PrivateKey::serialize(&self @ x0) -> Vec<u8>` (`24` B via `x8`) on `DeserHeap0`
(`C06`, also discharges `Xs2`). -/
@[expose] def privateKeySerializeDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : PrivateKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 32 + 4880
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = skPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      poolAllocPhys 32 ≤ remPhys ∧ poolAllocSlots6400 32 ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 24 ∗ PrivateKeyAt skPtr dqSk sk ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    PrivateKeyAt skPtr dqSk sk ∗
    RustVecU8Own (MallocngBlock γ) sretPtr .full sk.bytes.toList ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys 32) (remSlots6400 - poolAllocSlots6400 32)

#derive_abi_frames privateKeySerializeDeserSpec

/-- `<curve::PublicKey as KeySerde>::serialize(&self @ x0) -> Vec<u8>` (`Xs1`, `24` B via `x8`)
on `DeserHeap0` (`C06`). -/
@[expose] def curvePubKeySerdeDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 48 + 32 + 4880
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pkPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      2 * poolAllocPhys 33 ≤ remPhys ∧ 2 * poolAllocSlots6400 33 ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 24 ∗ PublicKeyAt pkPtr dqPk pk ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    PublicKeyAt pkPtr dqPk pk ∗
    RustVecU8Own (MallocngBlock γ) sretPtr .full pk.serialize ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - 2 * poolAllocPhys 33) (remSlots6400 - 2 * poolAllocSlots6400 33)

#derive_abi_frames curvePubKeySerdeDeserSpec

/-- `<kem::Key<Public/Secret> as KeySerde>::serialize(&self @ x0) -> Vec<u8>` (`Xs3` and
ICF-aliased `Xs4`, `24` B via `x8`, prepends `0x08`) on `DeserHeap0` (`C06`). -/
@[expose] def kemKeySerdeDeserSpec (γ : GName) (pl : LinkPlacement)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (keyBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 64 + 4880
  pre := fun rb =>
    let outLen := 1 + keyBytes.length
    ⌜rb.x8 = sretPtr ∧ rb.x0 = keyPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      outLen ≤ 2 ^ 30 ∧
      2 * poolAllocPhys outLen ≤ remPhys ∧ 2 * poolAllocSlots6400 outLen ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 24 ∗ RustBoxSliceOwn (MallocngBlock γ) keyPtr dqKey keyBytes ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let outLen := 1 + keyBytes.length
    RustBoxSliceOwn (MallocngBlock γ) keyPtr dqKey keyBytes ∗
    RustVecU8Own (MallocngBlock γ) sretPtr .full (8#8 :: keyBytes) ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - 2 * poolAllocPhys outLen) (remSlots6400 - 2 * poolAllocSlots6400 outLen)

#derive_abi_frames kemKeySerdeDeserSpec

/-- Named-field contract bundle for all `ProtocolAtoms` record constructors and serializers
invoked by `keygen` (`C03`–`C06`, including the `Xs4` ICF alias and pooled curve key serializers). -/
structure ProtocolKeygenContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (γ : GName) : Prop where
  identity_key_pair_serialize_ok :
    ∀ selfPtr dqSelf ik sk gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr identityKeyPairSerializeSym) ctx
        (identityKeyPairSerializeDeserSpec γ pl selfPtr dqSelf ik sk gid0 ma0 m0 paF saF rp rs)
  pre_key_record_serialize_ok :
    ∀ sretPtr selfPtr dqSelf pubB privB id gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr preKeyRecordSerializeSym) ctx
        (preKeyRecordSerializeDeserSpec γ pl sretPtr selfPtr dqSelf pubB privB id
          gid0 ma0 m0 paF saF rp rs)
  pre_key_record_new_ok :
    ∀ sretPtr kpPtr dqKp id kp gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr preKeyRecordNewSym) ctx
        (preKeyRecordNewDeserSpec γ pl sretPtr kpPtr dqKp id kp gid0 ma0 m0 paF saF rp rs)
  pre_key_record_public_key_ok :
    ∀ sretPtr selfPtr dqSelf pubB privB id,
      AbiCallOk onExit (pl.symAddr preKeyRecordPublicKeySym) ctx
        (preKeyRecordPublicKeySpec (MallocngBlock γ) sretPtr selfPtr dqSelf pubB privB id)
  public_key_serialize_ok :
    ∀ pkPtr dqPk pk gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
        (publicKeySerializeDeserSpec γ pl pkPtr dqPk pk gid0 ma0 m0 paF saF rp rs)
  private_key_serialize_ok :
    ∀ sretPtr skPtr dqSk sk gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr privateKeySerializeSym) ctx
        (privateKeySerializeDeserSpec γ pl sretPtr skPtr dqSk sk gid0 ma0 m0 paF saF rp rs)
  curve_pub_key_serde_ok :
    ∀ sretPtr pkPtr dqPk pk gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr curvePubKeySerdeSym) ctx
        (curvePubKeySerdeDeserSpec γ pl sretPtr pkPtr dqPk pk gid0 ma0 m0 paF saF rp rs)
  curve_priv_key_serde_ok :
    ∀ sretPtr skPtr dqSk sk gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr curvePrivKeySerdeSym) ctx
        (privateKeySerializeDeserSpec γ pl sretPtr skPtr dqSk sk gid0 ma0 m0 paF saF rp rs)
  kem_pub_key_serde_ok :
    ∀ sretPtr keyPtr dqKey kb gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr kemPubKeySerdeSym) ctx
        (kemKeySerdeDeserSpec γ pl sretPtr keyPtr dqKey kb gid0 ma0 m0 paF saF rp rs)
  kem_secret_key_serde_ok :
    ∀ sretPtr keyPtr dqKey kb gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr kemSecretKeySerdeSym) ctx
        (kemKeySerdeDeserSpec γ pl sretPtr keyPtr dqKey kb gid0 ma0 m0 paF saF rp rs)

end LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs

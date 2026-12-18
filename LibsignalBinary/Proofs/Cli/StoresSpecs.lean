/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseConcat2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import

/-!
# `libsignal_cli::stores` External `Protocol` Specs, Placement, & Deps (`Cli.StoresSpecs`)

Defines the external `Protocol` callee `AbiSpec`s
(`identityKeyDecodeSpec`, `publicKeyEqSpec`, `publicKeySerializeSpec`,
`identityKeyPairTryFromSpec`, `sessionRecordDeserializeSpec`, `sessionRecordSerializeSpec`,
`preKeyRecordDeserializeSpec`), static placement (`CliStoresPlacement`), persistent carved
code/`.rodata` context (`CliStoresLoadedCtx`), and dependency bundles (`CliStoresExtDeps`,
`CliStoresIntraDeps`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresSpecs

open LibsignalBinary.Proofs.Cli.StoresDefs (
  decodeIdentityKey deserializePrivateKey tryFromIdentityKeyPair
  dirLookup dirUpsert dirUpsert_length_le dirLookup_dirUpsert_self dirLookup_dirUpsert_ne
  dirEffectivePath DirValidRead dirGetOpt hasChunk37
  regIdFileBytes idKeyPairFileBytes baseKeysSuffixBytes
  identitiesDirBytes sessionsDirBytes signedPreKeysDirBytes
  oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes
  DECIMAL_PHYS DECIMAL_SLOTS PATH_PHYS PATH_SLOTS ADDR_TEXT_PHYS ADDR_TEXT_SLOTS
  DIR_GET_PHYS DIR_GET_SLOTS DECODE_SPK_PHYS DECODE_SPK_SLOTS
  BoxSliceRegsOwn OptIdentityKeyAt IdentityKeyPairResultOwn PollReadyIdentityKeyPairResultOwn
  PreKeyRecordResultOwn PollReadyPreKeyResultOwn PollReadySignedPreKeyResultOwn
  SessionRecordDeserResultOwn LoadSessionPollResultOwn
  PollReadyUnitResultOwn PollReadyBoolResultOwn PollReadyU32ResultOwn PollReadyOptIkResultOwn
  BoxedFuture16SelfOwn BoxedFuture16IdOwn BoxedFuture24AddrOwn
  BoxedFuture32Ptr3Own BoxedFuture32TrustOwn BoxedFuture32MarkKyberOwn
  decimalSpec decimalSpec_frameX16 decimalSpec_frameX30
  pathSpec pathSpec_frameX16 pathSpec_frameX30
  addressTextSpec addressTextSpec_frameX16 addressTextSpec_frameX30
  decodeKyberPreKeySpec decodeKyberPreKeySpec_frameX16 decodeKyberPreKeySpec_frameX30
  dirGetHitSpec dirGetHitSpec_frameX16 dirGetHitSpec_frameX30
  dirGetSpec dirGetSpec_frameX16 dirGetSpec_frameX30
  dirPutStringSpec dirPutStringSpec_frameX16 dirPutStringSpec_frameX30
  dirPutStrSpec dirPutStrSpec_frameX16 dirPutStrSpec_frameX30
)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  CodeAtomLoaded RODataAtomLoaded ptsTo ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoVerification.RecordCodecs (PreKeyRecord)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimePlacement RuntimeSatisfiesModule RuntimeLoadedCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PublicKeyAt IdentityKeyAt ProtoSessionData SessionRecordRawOwn
  ResultNeg2AnyErrOwn ResultNeg2Own
)
open LibsignalBinary.Proofs.Cli.IoBase (readFileSym)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_CALL_PHYS IO_CALL_SLOTS readFileMissingSpec readFileExistingSpec
)
open LibsignalBinary.Proofs.Cli.ParseDefs (growOneDirEntrySym)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  cliDoReserveAtom cliFinishGrowAtom growOneDirEntryAtom
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (cliSliceConcatAtom)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  cliDropGlueGetIdentityClosureAtom cliDropGlueSpeAtom cliDropGlueSpeJtAtom
)
open LibsignalBinary.Generated.Cli (
  cst4_offcAtom cst8Atom cst16_off0Atom cst16_off10Atom
  lanon_003f00a79e91920624d59726495b7b90_13Atom
  lanon_003f00a79e91920624d59726495b7b90_17Atom
  lanon_003f00a79e91920624d59726495b7b90_29Atom
  lanon_003f00a79e91920624d59726495b7b90_32Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  lanon_003f00a79e91920624d59726495b7b90_65Atom
  lanon_003f00a79e91920624d59726495b7b90_67Atom
  lanon_003f00a79e91920624d59726495b7b90_80Atom
  lanon_003f00a79e91920624d59726495b7b90_81Atom
  lanon_003f00a79e91920624d59726495b7b90_82Atom
  lanon_003f00a79e91920624d59726495b7b90_83Atom
  lanon_003f00a79e91920624d59726495b7b90_84Atom
  lanon_003f00a79e91920624d59726495b7b90_85Atom
  lanon_003f00a79e91920624d59726495b7b90_86Atom
  lanon_003f00a79e91920624d59726495b7b90_87Atom
  lanon_003f00a79e91920624d59726495b7b90_89Atom
  lanon_003f00a79e91920624d59726495b7b90_91Atom
  lanon_003f00a79e91920624d59726495b7b90_92Atom
  lanon_003f00a79e91920624d59726495b7b90_94Atom
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom
  rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom
  rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0B9Atom
  rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identity0B9Atom
  rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identity0B9Atom
  rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pair0B9Atom
  rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_id0B9Atom
  rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_session0B9Atom
  rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_session0B9Atom
  rNCNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_key0B9Atom
  rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_key0B9Atom
  rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_key0B9Atom
  rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_key0B9Atom
  rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_used0B9Atom
  rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identityAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identityAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identityAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pairAtom
  rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_idAtom
  rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_sessionAtom
  rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_sessionAtom
  rNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_keyAtom
  rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_keyAtom
  rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_keyAtom
  rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_keyAtom
  rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_usedAtom
)

/-! ## 1. External `Protocol` Callee Symbols & `AbiSpec`s -/

@[expose] def identityKeyDecodeSym : String :=
  "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decode"
@[expose] def publicKeyEqSym : String :=
  "_RNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eq"
@[expose] def publicKeySerializeSym : String :=
  "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
@[expose] def identityKeyPairTryFromSym : String :=
  "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPairINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"
@[expose] def sessionRecordDeserializeSym : String :=
  "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord11deserialize"
@[expose] def sessionRecordSerializeSym : String :=
  "_RNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serialize"
@[expose] def preKeyRecordDeserializeSym : String :=
  "_RNvMs_NtNtCsaH01afIOROt_18libsignal_protocol5state6prekeyNtB4_12PreKeyRecord11deserialize"

/-- `IdentityKey::decode` (`rfl`-aligned with `Protocol.CoreKeysAddr.identityKeyDecodeSpec`). -/
@[expose] def identityKeyDecodeSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo slicePtr dqSlice bs
  post := fun _ _ =>
    ptsTo slicePtr dqSlice bs ∗
    ResultNeg2Own block 32 IdentityKeyAt sretPtr .full (decodeIdentityKey bs)

#derive_abi_frames identityKeyDecodeSpec

/-- `PublicKey::eq` (`rfl`-aligned with `Protocol.CoreCurve.publicKeyEqSpec`). -/
@[expose] def publicKeyEqSpec (ptrA ptrB : BitVec 64) (dqA dqB : Dfrac)
    (pkA pkB : PublicKey) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = ptrA ∧ rb.x1 = ptrB⌝ ∗ PublicKeyAt ptrA dqA pkA ∗ PublicKeyAt ptrB dqB pkB
  post := fun _ rb' =>
    ⌜rb'.x0 = if pkA == pkB then 1#64 else 0#64⌝ ∗
    PublicKeyAt ptrA dqA pkA ∗ PublicKeyAt ptrB dqB pkB

#derive_abi_frames publicKeyEqSpec

/-- `PublicKey::serialize` (`rfl`-aligned with `Protocol.CoreCurve.publicKeySerializeSpec`). -/
@[expose] def publicKeySerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pkPtr : BitVec 64) (dqPk : Dfrac) (pk : PublicKey)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 32 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = pkPtr ∧ mallocPhysCost 33 ≤ physAvail ∧ mallocSlotsCost 33 ≤ slotsAvail⌝ ∗
    PublicKeyAt pkPtr dqPk pk ∗ m.Heap physAvail slotsAvail
  post := fun _ rb' =>
    PublicKeyAt pkPtr dqPk pk ∗
    BoxSliceRegsOwn m.Block rb'.x0 rb'.x1 pk.serialize ∗
    m.Heap (physAvail - mallocPhysCost 33) (slotsAvail - mallocSlotsCost 33)

#derive_abi_frames publicKeySerializeSpec

/-- `IdentityKeyPair::try_from(sretPtr @ x8 : 72 B, slicePtr @ x0, sliceLen @ x1)`. -/
@[expose] def identityKeyPairTryFromSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - codecPhys ≤ pa ∧ slotsAvail - codecSlots ≤ sa⌝ ∗
      IdentityKeyPairResultOwn m.Block sretPtr (tryFromIdentityKeyPair bs) ∗
      ptsTo slicePtr dqSlice bs ∗
      m.Heap pa sa

#derive_abi_frames identityKeyPairTryFromSpec

/-- `SessionRecord::deserialize(sretPtr @ x8 : 368 B, slicePtr @ x0, sliceLen @ x1)`. -/
@[expose] def sessionRecordDeserializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (dec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (sessDeserBounded : List (BitVec 8) → Prop)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ sessDeserBounded bs ∧
      codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - codecPhys ≤ pa ∧ slotsAvail - codecSlots ≤ sa⌝ ∗
      SessionRecordDeserResultOwn m.Block sretPtr (dec bs) ∗
      ptsTo slicePtr dqSlice bs ∗
      m.Heap pa sa

#derive_abi_frames sessionRecordDeserializeSpec

/-- `SessionRecord::serialize(sretPtr @ x8 : 48 B, recPtr @ x0)`. -/
@[expose] def sessionRecordSerializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (enc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = recPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      sessSerBounded prev curr ∧ codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - codecPhys ≤ pa ∧ slotsAvail - codecSlots ≤ sa⌝ ∗
      ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (enc prev curr) ∗
      SessionRecordRawOwn m.Block recPtr dqRec prev curr ∗
      m.Heap pa sa

#derive_abi_frames sessionRecordSerializeSpec

/-- `PreKeyRecord::deserialize(sretPtr @ x8 : 56 B, slicePtr @ x0, sliceLen @ x1)`. -/
@[expose] def preKeyRecordDeserializeSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 56 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 56 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - codecPhys ≤ pa ∧ slotsAvail - codecSlots ≤ sa⌝ ∗
      PreKeyRecordResultOwn m.Block sretPtr (PreKeyRecord.deserialize bs) ∗
      ptsTo slicePtr dqSlice bs ∗
      m.Heap pa sa

#derive_abi_frames preKeyRecordDeserializeSpec

/-! ## 2. Placement (`CliStoresPlacement`), Loaded Context (`CliStoresLoadedCtx`), & Deps -/

/-- Static symbol-to-atom, veneer-absence, and `SHF_MERGE` invariants for `Cli/Stores*.lean`. -/
structure CliStoresPlacement (pl : LinkPlacement) : Prop where
  runtime : RuntimePlacement pl := by exact {}
  no_veneers : ∀ id off, pl.veneerAt id off = none := by intro _ _; rfl
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  sym_grow_one_dir_entry :
    pl.symAddr growOneDirEntrySym = pl.atomAddr growOneDirEntryAtom.id := by decide
  sym_read_file :
    pl.symAddr readFileSym =
      pl.atomAddr LibsignalBinary.Generated.Cli.rNvCs4gLz47EVBAN_16libsignal_cli_io9read_fileAtom.id := by decide
  shf_cst16_off10 :
    pl.atomAddr cst16_off10Atom.id = pl.atomAddr cst16_off0Atom.id := by decide

@[expose] def CliStoresCodeCtxPart1 (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded cliFinishGrowAtom pl ∗
  CodeAtomLoaded cliDoReserveAtom pl ∗
  CodeAtomLoaded growOneDirEntryAtom pl ∗
  CodeAtomLoaded cliSliceConcatAtom pl ∗
  CodeAtomLoaded cliDropGlueGetIdentityClosureAtom pl ∗
  CodeAtomLoaded cliDropGlueSpeAtom pl ∗
  CodeAtomLoaded rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom pl ∗
  CodeAtomLoaded rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom pl ∗
  CodeAtomLoaded rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom pl ∗
  CodeAtomLoaded rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom pl ∗
  CodeAtomLoaded rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom pl

instance instSepPersistentCliStoresCodeCtxPart1 (pl : LinkPlacement) :
    SepPersistent (CliStoresCodeCtxPart1 pl) := by
  unfold CliStoresCodeCtxPart1; infer_instance

/-- Persistent carved code context for the 2 `Dir::put` monomorphizations (`Dir::put::<String>`
and `Dir::put::<&str>`), factored out of `CliStoresLoadedCtx` for mutants that patch `Dir::put`. -/
@[expose] def CliStoresDirPutCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom pl ∗
  CodeAtomLoaded rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom pl

instance instSepPersistentCliStoresDirPutCtx (pl : LinkPlacement) :
    SepPersistent (CliStoresDirPutCtx pl) := by
  unfold CliStoresDirPutCtx; infer_instance

@[expose] def CliStoresCodeCtxPart2 (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identityAtom pl ∗
  CodeAtomLoaded rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identityAtom pl ∗
  CodeAtomLoaded rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identityAtom pl ∗
  CodeAtomLoaded rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pairAtom pl ∗
  CodeAtomLoaded rNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_idAtom pl ∗
  CodeAtomLoaded rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_sessionAtom pl ∗
  CodeAtomLoaded rNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_sessionAtom pl ∗
  CodeAtomLoaded rNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_keyAtom pl ∗
  CodeAtomLoaded rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_keyAtom pl ∗
  CodeAtomLoaded rNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_keyAtom pl ∗
  CodeAtomLoaded rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_keyAtom pl ∗
  CodeAtomLoaded rNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_usedAtom pl

instance instSepPersistentCliStoresCodeCtxPart2 (pl : LinkPlacement) :
    SepPersistent (CliStoresCodeCtxPart2 pl) := by
  unfold CliStoresCodeCtxPart2; infer_instance

@[expose] def CliStoresCodeCtxPart3 (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore12get_identity0B9Atom pl ∗
  CodeAtomLoaded rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore13save_identity0B9Atom pl ∗
  CodeAtomLoaded rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore19is_trusted_identity0B9Atom pl ∗
  CodeAtomLoaded rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore21get_identity_key_pair0B9Atom pl ∗
  CodeAtomLoaded rNCNvXs4_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_13IdentityFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16IdentityKeyStore25get_local_registration_id0B9Atom pl ∗
  CodeAtomLoaded rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_session0B9Atom pl ∗
  CodeAtomLoaded rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore13store_session0B9Atom pl ∗
  CodeAtomLoaded rNCNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_key0B9Atom pl ∗
  CodeAtomLoaded rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_key0B9Atom pl ∗
  CodeAtomLoaded rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_key0B9Atom pl ∗
  CodeAtomLoaded rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_key0B9Atom pl ∗
  CodeAtomLoaded rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_used0B9Atom pl

instance instSepPersistentCliStoresCodeCtxPart3 (pl : LinkPlacement) :
    SepPersistent (CliStoresCodeCtxPart3 pl) := by
  unfold CliStoresCodeCtxPart3; infer_instance

@[expose] def CliStoresDataCtxPart1 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded cliDropGlueSpeJtAtom pl ∗
  RODataAtomLoaded cst16_off0Atom pl ∗
  RODataAtomLoaded cst4_offcAtom pl ∗
  RODataAtomLoaded cst8Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_13Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_17Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_29Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_32Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_46Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_47Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_48Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_49Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_51Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_53Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_65Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_67Atom pl

instance instSepPersistentCliStoresDataCtxPart1 (pl : LinkPlacement) :
    SepPersistent (CliStoresDataCtxPart1 pl) := by
  unfold CliStoresDataCtxPart1; infer_instance

@[expose] def CliStoresDataCtxPart2 (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_80Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_81Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_82Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_83Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_84Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_85Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_86Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_87Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_89Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_91Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_92Atom pl ∗
  RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_94Atom pl

instance instSepPersistentCliStoresDataCtxPart2 (pl : LinkPlacement) :
    SepPersistent (CliStoresDataCtxPart2 pl) := by
  unfold CliStoresDataCtxPart2; infer_instance

/-- Persistent carved code and `.rodata` bundle for `Cli/Stores*.lean` (100% primary carved atoms). -/
@[expose] def CliStoresLoadedCtx (pl : LinkPlacement) : SepProp :=
  CliStoresCodeCtxPart1 pl ∗
  CliStoresCodeCtxPart2 pl ∗
  CliStoresCodeCtxPart3 pl ∗
  CliStoresDataCtxPart1 pl ∗
  CliStoresDataCtxPart2 pl

instance instSepPersistentCliStoresLoadedCtx (pl : LinkPlacement) :
    SepPersistent (CliStoresLoadedCtx pl) := by
  unfold CliStoresLoadedCtx; infer_instance

/-- External `Runtime`, `Io`, and `Protocol` callee bundle for `Cli/Stores*.lean`. -/
structure CliStoresExtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8)))
    (sessDeserBounded : List (BitVec 8) → Prop)
    (sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop)
    (sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat) : Prop where
  runtime : RuntimeSatisfiesModule pl
  runtimeCtx : ctx ⊢ RuntimeLoadedCtx pl
  mallocCtx : ctx ⊢ m.Ctx
  read_file_missing_ok : ∀ sretPtr pathPtr dqFs dqPath entries pathBytes,
    AbiCallOk onExit (pl.symAddr readFileSym) ctx
      (readFileMissingSpec sretPtr pathPtr dqFs dqPath entries pathBytes)
  read_file_existing_ok : ∀ sretPtr pathPtr dqFs dqPath entries pathBytes content pa sa,
    AbiCallOk onExit (pl.symAddr readFileSym) ctx
      (readFileExistingSpec m sretPtr pathPtr dqFs dqPath entries pathBytes content pa sa)
  identity_key_decode_ok : ∀ sretPtr slicePtr dq bs,
    AbiCallOk onExit (pl.symAddr identityKeyDecodeSym) ctx
      (identityKeyDecodeSpec m.Block sretPtr slicePtr dq bs)
  public_key_eq_ok : ∀ ptrA ptrB dqA dqB pkA pkB,
    AbiCallOk onExit (pl.symAddr publicKeyEqSym) ctx
      (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB)
  public_key_serialize_ok : ∀ pkPtr dqPk pk pa sa,
    AbiCallOk onExit (pl.symAddr publicKeySerializeSym) ctx
      (publicKeySerializeSpec m pkPtr dqPk pk pa sa)
  identity_key_pair_try_from_ok : ∀ sretPtr slicePtr dq bs pa sa,
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dq bs pa sa keyCodecPhys keyCodecSlots)
  session_record_deserialize_ok : ∀ sretPtr slicePtr dq bs pa sa,
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) ctx
      (sessionRecordDeserializeSpec m sessDec sessDeserBounded sretPtr slicePtr dq bs pa sa
        sessCodecPhys sessCodecSlots)
  session_record_serialize_ok : ∀ sretPtr recPtr dq prev curr pa sa,
    AbiCallOk onExit (pl.symAddr sessionRecordSerializeSym) ctx
      (sessionRecordSerializeSpec m sessEnc sessSerBounded sretPtr recPtr dq prev curr pa sa
        sessCodecPhys sessCodecSlots)
  pre_key_record_deserialize_ok : ∀ sretPtr slicePtr dq bs pa sa,
    AbiCallOk onExit (pl.symAddr preKeyRecordDeserializeSym) ctx
      (preKeyRecordDeserializeSpec m sretPtr slicePtr dq bs pa sa keyCodecPhys keyCodecSlots)

/-- Intra-crate `Parse` & `Dir` contracts consumed by `Stores` `{closure#0}` poll proofs (discharged
unconditionally in `Cli/Stores.lean` once all leaf proofs merge!). -/
structure CliStoresIntraDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (allowDirPut : Prop := True) : Prop where
  decimal_ok : ∀ sretPtr id pa sa,
    AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id) ctx
      (decimalSpec m sretPtr id pa sa)
  path_ok : ∀ sretPtr dirPtr namePtr dqD dqN d n pa sa,
    AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id) ctx
      (pathSpec m sretPtr dirPtr namePtr dqD dqN d n pa sa)
  address_text_ok : ∀ sretPtr addrPtr dq nm dev pa sa,
    AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom.id) ctx
      (addressTextSpec m sretPtr addrPtr dq nm dev pa sa)
  decode_kyber_pre_key_ok : ∀ sretPtr slicePtr dq bs pa sa, bs ≠ [] →
    AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom.id) ctx
      (decodeKyberPreKeySpec m sretPtr slicePtr dq bs pa sa)
  dir_get_ok : ∀ sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF ent db ch nm pa sa,
    AbiCallOk onExit (pl.atomAddr rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id) ctx
      (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF ent db ch nm pa sa)
  dir_put_string_ok : allowDirPut → ∀ dirPtr pathPtr kPtr vPtr pl_len ch nm v pa sa,
    AbiCallOk onExit
      (pl.atomAddr rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom.id)
      ctx (dirPutStringSpec m dirPtr pathPtr kPtr vPtr pl_len ch nm v pa sa)
  dir_put_str_ok : allowDirPut → ∀ dirPtr pathPtr kPtr vPtr pl_len dqK ch nm v pa sa,
    AbiCallOk onExit
      (pl.atomAddr rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom.id)
      ctx (dirPutStrSpec m dirPtr pathPtr kPtr vPtr pl_len dqK ch nm v pa sa)

/-- Discharge `allowDirPut` in `CliStoresIntraDeps` given `hput : allowDirPut`. -/
theorem CliStoresIntraDeps.toTrue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {allowDirPut : Prop}
    (h : CliStoresIntraDeps onExit pl ctx m allowDirPut) (hput : allowDirPut) :
    CliStoresIntraDeps onExit pl ctx m True :=
  { h with
    dir_put_string_ok := fun _ => h.dir_put_string_ok hput
    dir_put_str_ok := fun _ => h.dir_put_str_ok hput }

#derive_code_word_tree
  rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore23mark_kyber_pre_key_used0B9Atom
  rNCNvXs8_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_16KyberPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits16KyberPreKeyStore17get_kyber_pre_key0B9Atom
  rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom

end LibsignalBinary.Proofs.Cli.StoresSpecs

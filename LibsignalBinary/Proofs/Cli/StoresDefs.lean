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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseConcat2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import

/-!
# `libsignal_cli::stores` Pure Models, Future Layouts, & Intra-Crate `AbiSpec`s (`Cli.StoresDefs`)

Defines the pure `Dir` and `.base-keys` models (`dirLookup`, `dirUpsert`, `dirEffectivePath`,
`dirGetOpt`, `hasChunk37`), boxed future & `Poll::Ready` return layouts, and shared intra-crate
`AbiSpec`s (`decimalSpec`, `pathSpec`, `addressTextSpec`, `decodeKyberPreKeySpec`, `dirGetHitSpec`,
`dirGetSpec`, `dirPutStringSpec`, `dirPutStrSpec`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp Dfrac AbiSpec emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  fdCredit fsEntries ValidRelFilePath cStringOfBytes
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoGames.LibsignalSession (SignalProtocolError PublicKey PrivateKey IdentityKey)
open CryptoVerification.LibsignalProtoCodec (decodeKey)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure SignedPreKeyRecordStructure PreKeyRecord KyberPreKeyRecord
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word
  RustVecU8Own IdentityKeyAt IdentityKeyPairAt
  PreKeyRecordOwn ProtoSessionData SessionRecordRawOwn
  SignalProtocolErrorAnyOwn SignalProtocolErrorOwn ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  decimalBytes pathBytes addressTextBytes
  CliAddressRef SignedPreKeyRecordStructureOwn KyberPreKeyResultOwn
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn)

/-! ## 1. Pure `Dir` & `.base-keys` Models & Budgets -/

/-- `rfl`-aligned with `RecordCodecs.decodeIdentityKey`. -/
@[expose] def decodeIdentityKey (bs : List (BitVec 8)) : Except SignalProtocolError IdentityKey :=
  (PublicKey.deserialize bs).map IdentityKey.mk

/-- `rfl`-aligned with `RecordCodecs.deserializePrivateKey`. -/
@[expose] def deserializePrivateKey (bs : List (BitVec 8)) : Except SignalProtocolError PrivateKey :=
  if h : bs.length = 32 then .ok ⟨CryptoGames.Ratchet.clampScalar ⟨bs, h⟩⟩
  else .error (.badKeyLength bs.length)

/-- `rfl`-aligned with `RecordCodecs.IdentityKeyPair.tryFrom`. -/
@[expose] def tryFromIdentityKeyPair (bs : List (BitVec 8)) :
    Except SignalProtocolError (IdentityKey × PrivateKey) :=
  match IdentityKeyPairStructure.decode bs with
  | none => .error .invalidProtobufEncoding
  | some s => do
    let ik ← decodeIdentityKey s.publicKey
    let sk ← deserializePrivateKey s.privateKey
    pure (ik, sk)

/-- Forward scan `self.changed.iter().find(|(changed, _)| changed == name)` (`Dir::get`). -/
@[expose] def dirLookup :
    List (List (BitVec 8) × List (BitVec 8)) → List (BitVec 8) → Option (List (BitVec 8))
  | [], _ => none
  | (k, v) :: rest, name => if k = name then some v else dirLookup rest name

/-- Forward scan `Dir::put`: replaces the first matching entry's value in-place, or appends
`(name, val)` at the end. -/
@[expose] def dirUpsert :
    List (List (BitVec 8) × List (BitVec 8)) → List (BitVec 8) → List (BitVec 8) →
    List (List (BitVec 8) × List (BitVec 8))
  | [], name, val => [(name, val)]
  | (k, v) :: rest, name, val =>
    if k = name then (k, val) :: rest else (k, v) :: dirUpsert rest name val

theorem dirUpsert_length_le (changed : List (List (BitVec 8) × List (BitVec 8)))
    (name val : List (BitVec 8)) :
    (dirUpsert changed name val).length ≤ changed.length + 1 := by
  induction changed with
  | nil => simp [dirUpsert]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [dirUpsert]
    by_cases hk : k = name
    · simp [hk]
    · simp [hk]; omega

theorem dirLookup_dirUpsert_self (changed : List (List (BitVec 8) × List (BitVec 8)))
    (name val : List (BitVec 8)) :
    dirLookup (dirUpsert changed name val) name = some val := by
  induction changed with
  | nil => simp [dirUpsert, dirLookup]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [dirUpsert]
    by_cases hk : k = name
    · simp [hk, dirLookup]
    · simp [hk, dirLookup, ih]

theorem dirLookup_dirUpsert_ne (changed : List (List (BitVec 8) × List (BitVec 8)))
    {name other : List (BitVec 8)} (val : List (BitVec 8)) (hne : other ≠ name) :
    dirLookup (dirUpsert changed name val) other = dirLookup changed other := by
  induction changed with
  | nil => simp [dirUpsert, dirLookup, hne.symm]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [dirUpsert]
    by_cases hk : k = name
    · subst hk; simp [dirLookup, hne.symm]
    · simp only [hk, ↓reduceIte, dirLookup]
      by_cases ho : k = other
      · simp [ho]
      · simp [ho, ih]

/-- Effective relative path `Dir::path_of`: `name` if `dirBytes.isEmpty`, else `dir ++ "/" ++ name`. -/
@[expose] def dirEffectivePath (dirBytes nameBytes : List (BitVec 8)) : List (BitVec 8) :=
  if dirBytes.isEmpty then nameBytes else pathBytes dirBytes nameBytes

/-- Preconditions ensuring `Dir::get` hits either a bounded in-memory `changed` entry or a valid
non-directory relative file path in `entries`. -/
@[expose] def DirValidRead (entries : FsPath → Option FsEntry)
    (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) : Prop :=
  match dirLookup changed nameBytes with
  | some v => v.length ≤ FILE_CAP
  | none =>
    let eff := dirEffectivePath dirBytes nameBytes
    dirBytes.length + 1 + nameBytes.length ≤ 8192 ∧
    eff.length < 4096 ∧
    0#8 ∉ eff ∧
    ValidRelFilePath (cStringOfBytes eff) ∧
    entries (normalizePath (cStringOfBytes eff)) ≠ some .dir ∧
    ancestorWalkErrno? { entries := entries } (cStringOfBytes eff) = none

/-- Effective `Option (List (BitVec 8))` returned by `Dir::get` (`none` when an on-disk file
exceeds `FILE_CAP`). -/
@[expose] def dirGetOpt (entries : FsPath → Option FsEntry)
    (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) : Option (List (BitVec 8)) :=
  match dirLookup changed nameBytes with
  | some v => some v
  | none =>
    match entries (normalizePath (cStringOfBytes (dirEffectivePath dirBytes nameBytes))) with
    | none => some []
    | some (.file content) => if content.length ≤ FILE_CAP then some content else none
    | some .dir => none

/-- `seen.chunks(37).any(|entry| entry == used)` (`mark_kyber_pre_key_used`). -/
@[expose] def hasChunk37 : List (BitVec 8) → List (BitVec 8) → Bool
  | [], _ => false
  | seen, used =>
    if _h : seen.length < 37 then false
    else if seen.take 37 == used then true
    else hasChunk37 (seen.drop 37) used
termination_by seen _ => seen.length
decreasing_by
  have hpos : 0 < seen.length := by cases seen <;> simp_all
  simp; omega

/-- Static `.rodata` string literal bytes used by `Stores`. -/
@[expose] def regIdFileBytes : List (BitVec 8) :=
  [0x72#8, 0x65#8, 0x67#8, 0x69#8, 0x73#8, 0x74#8, 0x72#8, 0x61#8,
   0x74#8, 0x69#8, 0x6f#8, 0x6e#8, 0x2d#8, 0x69#8, 0x64#8]

@[expose] def idKeyPairFileBytes : List (BitVec 8) :=
  [0x69#8, 0x64#8, 0x65#8, 0x6e#8, 0x74#8, 0x69#8, 0x74#8, 0x79#8,
   0x2d#8, 0x6b#8, 0x65#8, 0x79#8, 0x2d#8, 0x70#8, 0x61#8, 0x69#8, 0x72#8]

@[expose] def baseKeysSuffixBytes : List (BitVec 8) :=
  [0x2e#8, 0x62#8, 0x61#8, 0x73#8, 0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8, 0x73#8]

@[expose] def identitiesDirBytes : List (BitVec 8) :=
  [0x69#8, 0x64#8, 0x65#8, 0x6e#8, 0x74#8, 0x69#8, 0x74#8, 0x69#8, 0x65#8, 0x73#8]

@[expose] def sessionsDirBytes : List (BitVec 8) :=
  [0x73#8, 0x65#8, 0x73#8, 0x73#8, 0x69#8, 0x6f#8, 0x6e#8, 0x73#8]

@[expose] def signedPreKeysDirBytes : List (BitVec 8) :=
  [0x73#8, 0x69#8, 0x67#8, 0x6e#8, 0x65#8, 0x64#8, 0x2d#8, 0x70#8,
   0x72#8, 0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8, 0x73#8]

@[expose] def oneTimePreKeysDirBytes : List (BitVec 8) :=
  [0x6f#8, 0x6e#8, 0x65#8, 0x2d#8, 0x74#8, 0x69#8, 0x6d#8, 0x65#8,
   0x2d#8, 0x70#8, 0x72#8, 0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8, 0x73#8]

@[expose] def oneTimeKyberDirBytes : List (BitVec 8) :=
  [0x6f#8, 0x6e#8, 0x65#8, 0x2d#8, 0x74#8, 0x69#8, 0x6d#8, 0x65#8,
   0x2d#8, 0x6b#8, 0x79#8, 0x62#8, 0x65#8, 0x72#8, 0x2d#8, 0x70#8,
   0x72#8, 0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8, 0x73#8]

@[expose] def lastResortKyberDirBytes : List (BitVec 8) :=
  [0x6c#8, 0x61#8, 0x73#8, 0x74#8, 0x2d#8, 0x72#8, 0x65#8, 0x73#8,
   0x6f#8, 0x72#8, 0x74#8, 0x2d#8, 0x6b#8, 0x79#8, 0x62#8, 0x65#8,
   0x72#8, 0x2d#8, 0x70#8, 0x72#8, 0x65#8, 0x2d#8, 0x6b#8, 0x65#8, 0x79#8, 0x73#8]

/-- Exact protobuf field-step count for `SignedPreKeyRecordStructure::decode` (`≤ 5` on every
5-field `SignedPreKeyRecord` / `KyberPreKeyRecord` in `PqxdhPartyInSpecDomain`). -/
@[expose] def spkDecodeSteps : Nat → SignedPreKeyRecordStructure → List (BitVec 8) → Nat
  | 0, _, _ => 0
  | _ + 1, _, [] => 0
  | fuel + 1, rec, bs =>
    match decodeKey bs with
    | none => 1
    | some ((tag, wt), rest) =>
      match SignedPreKeyRecordStructure.mergeField rec tag wt rest with
      | none => 1
      | some (rec', nextBs) => 1 + spkDecodeSteps fuel rec' nextBs

/-- Directory-entry protobuf field-step bound for `SignedPreKeyFiles` and `KyberPreKeyFiles`. -/
@[expose] def SpkFileBounded (entries : FsPath → Option FsEntry)
    (dirBytes : List (BitVec 8)) (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) : Prop :=
  ∀ bs, dirGetOpt entries dirBytes changed nameBytes = some bs →
    spkDecodeSteps bs.length .empty bs ≤ 5

/-- Generous constant heap budgets (`spec-simplicity` Rule 6). -/
@[expose] def DECIMAL_PHYS : Nat := IO_STEP_PHYS
@[expose] def DECIMAL_SLOTS : Nat := 2 * IO_STEP_SLOTS
@[expose] def PATH_PHYS : Nat := 3 * IO_STEP_PHYS
@[expose] def PATH_SLOTS : Nat := 3 * IO_STEP_SLOTS
@[expose] def ADDR_TEXT_PHYS : Nat := 4 * IO_STEP_PHYS
@[expose] def ADDR_TEXT_SLOTS : Nat := 5 * IO_STEP_SLOTS
@[expose] def DIR_GET_PHYS : Nat := IO_CALL_PHYS + 1250000
@[expose] def DIR_GET_SLOTS : Nat := IO_CALL_SLOTS + 4 * IO_STEP_SLOTS
@[expose] def DECODE_SPK_PHYS : Nat := 24 * IO_STEP_PHYS
@[expose] def DECODE_SPK_SLOTS : Nat := 24 * IO_STEP_SLOTS

/-! ## 2. Boxed Future & `Poll::Ready` Return Layouts -/

/-- Register-returned `Box<[u8]>` (`ptr @ r0`, `len @ r1`, `rfl`-aligned with `Protocol.CoreCurve`). -/
@[expose] def BoxSliceRegsOwn (block : BitVec 64 → Nat → SepProp)
    (ptrReg lenReg : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length < 2 ^ 63 ∧ ptrReg ≠ 0#64 ∧ ptrReg.toNat + bs.length ≤ 2 ^ 64 ∧
    lenReg = BitVec.ofNat 64 bs.length⌝ ∗
  (if bs.length = 0 then emp else ptsTo ptrReg .full bs ∗ block ptrReg bs.length)

/-- `33`-byte `Option<IdentityKey>` (`0#8` + `32` B tail when `none`; `1#8` + `IdentityKeyAt (p+1)`). -/
@[expose] def OptIdentityKeyAt (ptr : BitVec 64) (dq : Dfrac)
    (opt : Option IdentityKey) : SepProp :=
  match opt with
  | none =>
    ∃ₛ tail32 : List (BitVec 8),
      ⌜ptr.toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
      ptsToU8 ptr dq 0#8 ∗ ptsTo (ptr + 1#64) dq tail32
  | some ik =>
    ⌜ptr.toNat + 33 ≤ 2 ^ 64⌝ ∗
    ptsToU8 ptr dq 1#8 ∗ IdentityKeyAt (ptr + 1#64) dq ik

/-- `72`-byte `Result<IdentityKeyPair, SPE>` (`IdentityKeyPair::try_from` & `get_identity_key_pair`
`Poll::Ready`): `0#8` at `+0` + `IdentityKeyPairAt (+1)` + `7` B pad on `Ok`; `1#8` at `+0` + `7` B
pad + `SPE` at `+8..+56` + `16` B tail on `Err`. -/
@[expose] def IdentityKeyPairResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (res : Except SignalProtocolError (IdentityKey × PrivateKey)) : SepProp :=
  match res with
  | .ok (ik, sk) =>
    ∃ₛ pad7 : List (BitVec 8),
      ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
      ptsToU8 sretPtr .full 0#8 ∗
      IdentityKeyPairAt (sretPtr + 1#64) .full ik sk ∗
      ptsTo (sretPtr + 65#64) .full pad7
  | .error err =>
    ∃ₛ pad7 tail16 : List (BitVec 8),
      ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
      ptsToU8 sretPtr .full 1#8 ∗
      ptsTo (sretPtr + 1#64) .full pad7 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) .full err ∗
      ptsTo (sretPtr + 56#64) .full tail16

/-- `72`-byte `Poll::Ready(Result<IdentityKeyPair, SPE>)` with existential `SignalProtocolErrorAnyOwn`. -/
@[expose] def PollReadyIdentityKeyPairResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (optKp : Option (IdentityKey × PrivateKey)) : SepProp :=
  match optKp with
  | some (ik, sk) =>
    ∃ₛ pad7 : List (BitVec 8),
      ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
      ptsToU8 sretPtr .full 0#8 ∗
      IdentityKeyPairAt (sretPtr + 1#64) .full ik sk ∗
      ptsTo (sretPtr + 65#64) .full pad7
  | none =>
    ∃ₛ pad7 tail16 : List (BitVec 8),
      ⌜sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
      ptsToU8 sretPtr .full 1#8 ∗
      ptsTo (sretPtr + 1#64) .full pad7 ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 56#64) .full tail16

/-- `56`-byte `Result<PreKeyRecord, SPE>` returned by `PreKeyRecord::deserialize`. -/
@[expose] def PreKeyRecordResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (res : Except SignalProtocolError PreKeyRecord) : SepProp :=
  match res with
  | .ok rec =>
    PreKeyRecordOwn block sretPtr .full rec.preKey.publicKey rec.preKey.privateKey rec.preKey.id
  | .error err =>
    ⌜sretPtr.toNat + 56 ≤ 2 ^ 64⌝ ∗
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    SignalProtocolErrorOwn block (sretPtr + 8#64) .full err

/-- `56`-byte `Poll::Ready(Result<PreKeyRecord, SPE>)` (`get_pre_key::{closure#0}`). -/
@[expose] def PollReadyPreKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (optRec : Option PreKeyRecord) : SepProp :=
  match optRec with
  | some rec =>
    PreKeyRecordOwn block sretPtr .full rec.preKey.publicKey rec.preKey.privateKey rec.preKey.id
  | none =>
    ⌜sretPtr.toNat + 56 ≤ 2 ^ 64⌝ ∗
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full

/-- `88`-byte `Poll::Ready(Result<SignedPreKeyRecord / KyberPreKeyRecord, SPE>)`. -/
@[expose] def PollReadySignedPreKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (optRec : Option SignedPreKeyRecordStructure) : SepProp :=
  match optRec with
  | some rec => SignedPreKeyRecordStructureOwn block sretPtr .full rec
  | none =>
    ∃ₛ tail32 : List (BitVec 8),
      ⌜sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 56#64) .full tail32

/-- `368`-byte `Result<SessionRecord, SPE>` returned by `SessionRecord::deserialize`. -/
@[expose] def SessionRecordDeserResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64)
    (opt : Option (List (List (BitVec 8)) × Option ProtoSessionData)) : SepProp :=
  match opt with
  | some (prev, curr) => SessionRecordRawOwn block sretPtr .full prev curr
  | none =>
    ∃ₛ tail312 : List (BitVec 8),
      ⌜sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ tail312.length = 312⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 56#64) .full tail312

/-- `368`-byte `Poll::Ready(Result<Option<SessionRecord>, SPE>)` (`load_session::{closure#0}`). -/
@[expose] def LoadSessionPollResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64)
    (res : Option (Option (List (List (BitVec 8)) × Option ProtoSessionData))) : SepProp :=
  match res with
  | some (some (prev, curr)) => SessionRecordRawOwn block sretPtr .full prev curr
  | some none =>
    ∃ₛ tail360 : List (BitVec 8),
      ⌜sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ tail360.length = 360⌝ ∗
      ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsTo (sretPtr + 8#64) .full tail360
  | none =>
    ∃ₛ tail312 : List (BitVec 8),
      ⌜sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ tail312.length = 312⌝ ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      SignalProtocolErrorAnyOwn block (sretPtr + 8#64) .full ∗
      ptsTo (sretPtr + 56#64) .full tail312

/-- `48`-byte `Poll::Ready(Result<(), SPE>)` (`rfl`-aligned with `Cli.ExtDepsTypes`). -/
@[expose] def PollReadyUnitResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (ok : Bool) : SepProp :=
  if ok then
    ∃ₛ tail40 : List (BitVec 8),
      ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsTo (sretPtr + 8#64) .full tail40
  else
    SignalProtocolErrorAnyOwn block sretPtr .full

/-- `48`-byte `Poll::Ready(Result<bool / IdentityChange, SPE>)` (`save_identity`, `is_trusted_identity`). -/
@[expose] def PollReadyBoolResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (opt : Option Bool) : SepProp :=
  match opt with
  | some b =>
    ∃ₛ tail39 : List (BitVec 8),
      ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ tail39.length = 39⌝ ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsToU8 (sretPtr + 8#64) .full (if b then 1#8 else 0#8) ∗
      ptsTo (sretPtr + 9#64) .full tail39
  | none =>
    SignalProtocolErrorAnyOwn block sretPtr .full

/-- `48`-byte `Poll::Ready(Result<u32, SPE>)` (`get_local_registration_id`). -/
@[expose] def PollReadyU32ResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (opt : Option (BitVec 32)) : SepProp :=
  match opt with
  | some id =>
    ∃ₛ tail36 : List (BitVec 8),
      ⌜sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ tail36.length = 36⌝ ∗
      ptsToU64 sretPtr .full resultOkNeg2Word ∗
      ptsToU32 (sretPtr + 8#64) .full id ∗
      ptsTo (sretPtr + 12#64) .full tail36
  | none =>
    SignalProtocolErrorAnyOwn block sretPtr .full

/-- `48`-byte `Poll::Ready(Result<Option<IdentityKey>, SPE>)` (`get_identity`). -/
@[expose] def PollReadyOptIkResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (opt : Option (Option IdentityKey)) : SepProp :=
  ResultNeg2AnyErrOwn block 33 OptIdentityKeyAt sretPtr .full opt

/-- Boxed `16`-byte future `(self @ +0, state @ +8, uninit 7 @ +9..+16)`. -/
@[expose] def BoxedFuture16SelfOwn (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr : BitVec 64) (state : BitVec 8) : SepProp :=
  ⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 futPtr .full selfPtr ∗
  ptsToU8 (futPtr + 8#64) .full state ∗
  ptsToUninit (futPtr + 9#64) 7 ∗
  block futPtr 16

/-- Boxed `16`-byte future `(self @ +0, id: u32 @ +8, state @ +12, uninit 3 @ +13..+16)`. -/
@[expose] def BoxedFuture16IdOwn (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr : BitVec 64) (id : BitVec 32) (state : BitVec 8) : SepProp :=
  ⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 futPtr .full selfPtr ∗
  ptsToU32 (futPtr + 8#64) .full id ∗
  ptsToU8 (futPtr + 12#64) .full state ∗
  ptsToUninit (futPtr + 13#64) 3 ∗
  block futPtr 16

/-- Boxed `24`-byte future `(self @ +0, addr @ +8, state @ +16, uninit 7 @ +17..+24)`. -/
@[expose] def BoxedFuture24AddrOwn (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr addrPtr : BitVec 64) (state : BitVec 8) : SepProp :=
  ⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
  ptsToU64 futPtr .full selfPtr ∗
  ptsToU64 (futPtr + 8#64) .full addrPtr ∗
  ptsToU8 (futPtr + 16#64) .full state ∗
  ptsToUninit (futPtr + 17#64) 7 ∗
  block futPtr 24

/-- Boxed `32`-byte future `(self @ +0, addr @ +8, arg2 @ +16, state @ +24, uninit 7 @ +25..+32)`. -/
@[expose] def BoxedFuture32Ptr3Own (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr addrPtr arg2Ptr : BitVec 64) (state : BitVec 8) : SepProp :=
  ⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsToU64 futPtr .full selfPtr ∗
  ptsToU64 (futPtr + 8#64) .full addrPtr ∗
  ptsToU64 (futPtr + 16#64) .full arg2Ptr ∗
  ptsToU8 (futPtr + 24#64) .full state ∗
  ptsToUninit (futPtr + 25#64) 7 ∗
  block futPtr 32

/-- Boxed `32`-byte future `(self @ +0, addr @ +8, key @ +16, state @ +24, dir @ +25, uninit 6)`. -/
@[expose] def BoxedFuture32TrustOwn (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr addrPtr keyPtr : BitVec 64) (dir state : BitVec 8) : SepProp :=
  ⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsToU64 futPtr .full selfPtr ∗
  ptsToU64 (futPtr + 8#64) .full addrPtr ∗
  ptsToU64 (futPtr + 16#64) .full keyPtr ∗
  ptsToU8 (futPtr + 24#64) .full state ∗
  ptsToU8 (futPtr + 25#64) .full dir ∗
  ptsToUninit (futPtr + 26#64) 6 ∗
  block futPtr 32

/-- Boxed `32`-byte future `(self @ +0, baseKey @ +8, id @ +16, signedId @ +20, state @ +24, uninit 7)`. -/
@[expose] def BoxedFuture32MarkKyberOwn (block : BitVec 64 → Nat → SepProp)
    (futPtr selfPtr baseKeyPtr : BitVec 64) (id signedId : BitVec 32) (state : BitVec 8) : SepProp :=
  ⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsToU64 futPtr .full selfPtr ∗
  ptsToU64 (futPtr + 8#64) .full baseKeyPtr ∗
  ptsToU32 (futPtr + 16#64) .full id ∗
  ptsToU32 (futPtr + 20#64) .full signedId ∗
  ptsToU8 (futPtr + 24#64) .full state ∗
  ptsToUninit (futPtr + 25#64) 7 ∗
  block futPtr 32

/-! ## 3. Shared Intra-Crate `AbiSpec`s (`decimal`, `path`, `address_text`, `decode_kyber_pre_key`, `Dir`) -/

/-- `libsignal_cli::stores::decimal(sretPtr @ x0, id @ w1) -> String`. -/
@[expose] def decimalSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64) (id : BitVec 32)
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 960 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1.truncate 32 = id ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      DECIMAL_PHYS ≤ physAvail ∧ DECIMAL_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own m.Block sretPtr .full (decimalBytes id.toNat) ∗
    m.Heap (physAvail - DECIMAL_PHYS) (slotsAvail - DECIMAL_SLOTS)

#derive_abi_frames decimalSpec

/-- `libsignal_cli::stores::path(sretPtr @ x0, dirPtr @ x1, dirLen @ x2, namePtr @ x3, nameLen @ x4)`. -/
@[expose] def pathSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = BitVec.ofNat 64 dirBytes.length ∧
      rb.x3 = namePtr ∧ rb.x4 = BitVec.ofNat 64 nameBytes.length ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      dirPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      dirBytes.length + 1 + nameBytes.length ≤ 8192 ∧
      PATH_PHYS ≤ physAvail ∧ PATH_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own m.Block sretPtr .full (pathBytes dirBytes nameBytes) ∗
    ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    m.Heap (physAvail - PATH_PHYS) (slotsAvail - PATH_SLOTS)

#derive_abi_frames pathSpec

/-- `libsignal_cli::stores::address_text(sretPtr @ x0, addrPtr @ x1) -> String`. -/
@[expose] def addressTextSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 1088 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = addrPtr ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      nameBytes.length ≤ 8180 ∧ ADDR_TEXT_PHYS ≤ physAvail ∧ ADDR_TEXT_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own m.Block sretPtr .full (addressTextBytes nameBytes devId) ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    m.Heap (physAvail - ADDR_TEXT_PHYS) (slotsAvail - ADDR_TEXT_SLOTS)

#derive_abi_frames addressTextSpec

/-- `libsignal_cli::stores::decode_kyber_pre_key(sretPtr @ x0, slicePtr @ x1, sliceLen @ x2)` (`88` B). -/
@[expose] def decodeKyberPreKeySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 12288 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length ≤ FILE_CAP ∧ spkDecodeSteps bs.length .empty bs ≤ 5 ∧
      DECODE_SPK_PHYS ≤ physAvail ∧ DECODE_SPK_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    KyberPreKeyResultOwn m.Block sretPtr .full (KyberPreKeyRecord.deserialize bs) ∗
    ptsTo slicePtr dqSlice bs ∗
    m.Heap (physAvail - DECODE_SPK_PHYS) (slotsAvail - DECODE_SPK_SLOTS)

#derive_abi_frames decodeKyberPreKeySpec

/-- Pure in-memory hit contract for `Dir::get` (requires zero FS / `fdCredit` / `ErrnoOwn`). -/
@[expose] def dirGetHitSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr dirPtr pathPtr namePtr : BitVec 64) (pathLen : Nat) (dqDir dqName : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 160 + m.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = namePtr ∧
      rb.x3 = BitVec.ofNat 64 nameBytes.length ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      dirLookup changed nameBytes = some valBytes ∧ valBytes.length ≤ MAX_MALLOC_REQ ∧
      optAllocPhysCost valBytes.length ≤ physAvail ∧ optAllocSlotsCost valBytes.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ DirOwn m.Block dirPtr pathPtr pathLen dqDir changed ∗
    ptsTo namePtr dqName nameBytes ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full (some valBytes) ∗
    DirOwn m.Block dirPtr pathPtr pathLen dqDir changed ∗
    ptsTo namePtr dqName nameBytes ∗
    m.Heap (physAvail - optAllocPhysCost valBytes.length) (slotsAvail - optAllocSlotsCost valBytes.length)

#derive_abi_frames dirGetHitSpec

/-- Unified `Dir::get` contract across in-memory hits, missing disk files, existing disk files
(`≤ FILE_CAP`), and over-cap disk files (`> FILE_CAP` -> `Err(SPE)`). -/
@[expose] def dirGetSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr dirPtr pathPtr namePtr : BitVec 64) (dqDir dqPath dqName dqFs : Dfrac)
    (entries : FsPath → Option FsEntry)
    (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = namePtr ∧
      rb.x3 = BitVec.ofNat 64 nameBytes.length ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      DirValidRead entries dirBytes changed nameBytes ∧
      DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗
    DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
    ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full
      (dirGetOpt entries dirBytes changed nameBytes) ∗
    DirOwn m.Block dirPtr pathPtr dirBytes.length dqDir changed ∗
    ptsTo pathPtr dqPath dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - DIR_GET_PHYS) (slotsAvail - DIR_GET_SLOTS)

#derive_abi_frames dirGetSpec

/-- `Dir::put::<String>(dirPtr @ x0, keyStringPtr @ x1, valVecPtr @ x2)`. -/
@[expose] def dirPutStringSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (dirPtr pathPtr keyStringPtr valVecPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 240 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    ⌜rb.x0 = dirPtr ∧ rb.x1 = keyStringPtr ∧ rb.x2 = valVecPtr ∧
      growReq ≤ MAX_MALLOC_REQ ∧
      Nat.max (mallocPhysCost 192) (reallocPhysCost growReq) ≤ physAvail ∧
      Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq) ≤ slotsAvail⌝ ∗
    DirOwn m.Block dirPtr pathPtr pathLen .full changed ∗
    RustVecU8Own m.Block keyStringPtr .full nameBytes ∗
    RustVecU8Own m.Block valVecPtr .full valBytes ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    DirOwn m.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗
    ptsToUninit keyStringPtr 24 ∗ ptsToUninit valVecPtr 24 ∗
    m.Heap (physAvail - Nat.max (mallocPhysCost 192) (reallocPhysCost growReq))
      (slotsAvail - Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq))

#derive_abi_frames dirPutStringSpec

/-- `Dir::put::<&str>(dirPtr @ x0, keyPtr @ x1, keyLen @ x2, valVecPtr @ x3)`. -/
@[expose] def dirPutStrSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (dirPtr pathPtr keyPtr valVecPtr : BitVec 64) (pathLen : Nat) (dqKey : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 224 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    let keyCost := optAllocPhysCost nameBytes.length
    let keySlots := optAllocSlotsCost nameBytes.length
    ⌜rb.x0 = dirPtr ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 nameBytes.length ∧
      rb.x3 = valVecPtr ∧ keyPtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      nameBytes.length ≤ MAX_MALLOC_REQ ∧ growReq ≤ MAX_MALLOC_REQ ∧
      keyCost + Nat.max (mallocPhysCost 192) (reallocPhysCost growReq) ≤ physAvail ∧
      keySlots + Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq) ≤ slotsAvail⌝ ∗
    DirOwn m.Block dirPtr pathPtr pathLen .full changed ∗
    ptsTo keyPtr dqKey nameBytes ∗
    RustVecU8Own m.Block valVecPtr .full valBytes ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    let keyCost := optAllocPhysCost nameBytes.length
    let keySlots := optAllocSlotsCost nameBytes.length
    DirOwn m.Block dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗
    ptsTo keyPtr dqKey nameBytes ∗
    ptsToUninit valVecPtr 24 ∗
    m.Heap (physAvail - (keyCost + Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)))
      (slotsAvail - (keySlots + Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)))

#derive_abi_frames dirPutStrSpec

end LibsignalBinary.Proofs.Cli.StoresDefs

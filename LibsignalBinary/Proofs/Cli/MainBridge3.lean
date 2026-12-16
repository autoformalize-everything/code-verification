/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
import LibsignalBinary.Proofs.Cli.ParseFmt1

/-! # CLI `DirValidRead`/`dirGetOpt`/`SpkFileBounded`, Bundle Parsing, & Session-Data Bounds (`Cli.MainBridge3`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainBridge3

open Arm64
open Arm64.Process (ProcessInputs bytesOfString initFsState)
open AtomSep (cStringOfBytes)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (messageKeySeed)
open CryptoGames.LibsignalSession (
  ShaCompress SignalProtocolError PublicKey IdentityKey KeyPair ChainKey MessageKeyGenerator
  ReceiverChain RatchetState MessageType SignalMessage OutgoingTripleRatchet TripleRatchet
  GhostState Mut liftE maxMessageKeys initializeRecipientSession
)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrDeps spqrHkdfWith spqrV1 toSpqrModel recv recvKeyToSalt? length_hmacWith)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeKey encodeKey encodeVarint encodeBytesField encodeUint32Field
  encodeVarint_ne_nil decodeKey_encodeKey mergeBytes_encode mergeUint32_encode
)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure SignedPreKeyRecordStructure
  encodeProto3BytesField encodeProto3Uint32Field encodeProto3Fixed64Field
  le64 le64Bytes mergeFixed64
)
open CryptoVerification.E2E (
  PEParams PreKeyBundleFields LocalIdentity RecordExtras PreKeyMessageFields
  djbKey kyberKey keyPairOf encodeRecordUnderExtras responderRecordExtras pqxdhSpqrSession
)
open CryptoVerification.SignalSession (
  Address Cmd PublicBundle PqParty
  stdioPaths partyDirs bundleDir fileCapBytes cliProcessInputs coinsFile
  addressFile identityKeyPairFile registrationIdFile identityFile sessionFile
  signedPreKeyFile oneTimePreKeyFile oneTimeKyberPreKeyFile lastResortKyberPreKeyFile baseKeysFile
  textBytes le32 signedRecordBytes oneTimeRecordBytes kyberRecordBytes baseKeysBytes
  publicBundleOf filesOf filesFold dirsFold
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_length_le topStateTight_init topStateTight_recv
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap (
  idKeyPair_encode_length_le_fileCapBytes le32_length_le_fileCapBytes
  identityKey_serialize_length_le_fileCapBytes signedRecordBytes_length_le_fileCapBytes
  kyberRecordBytes_length_le_fileCapBytes oneTimeRecordBytes_length_le_fileCapBytes
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  ProtoMessageKeyData ProtoChainKeyData ProtoChainData
  ProtoPendingPreKeyData ProtoPendingKyberData ProtoSessionData
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes addressTextBytes PreKeyBundleData)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrChain applyOtrProto applyTrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes readU32LE splitId splitSigned)
open LibsignalBinary.Proofs.Cli.ParseFmt1 (kemPublicKeyDecode_spec_normKyberKey)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  dirLookup dirEffectivePath DirValidRead dirGetOpt spkDecodeSteps SpkFileBounded
  regIdFileBytes idKeyPairFileBytes baseKeysSuffixBytes
  identitiesDirBytes sessionsDirBytes signedPreKeysDirBytes
  oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  addressFileBytes idKeyFileBytes spkFileBytes kpkFileBytes opkFileBytes
  BundleFileValidRead BundleAllValidRead bundleReadFileOpt readBundleData?
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (initBuildSessionState)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  mallocPhysCost_le_linear mallocSlotsCost_le_const
  vecU8ClonePhysCost vecU8CloneSlotsCost optChainKeyClonePhysCost optChainKeyCloneSlotsCost
  optPendingPreKeyClonePhysCost optPendingPreKeyCloneSlotsCost
  optPendingKyberClonePhysCost optPendingKyberCloneSlotsCost
  amortizedVecClonePhys amortizedVecCloneSlots amortizedMkClonePhys amortizedMkCloneSlots
  amortizedMkSliceClonePhys amortizedMkSliceCloneSlots amortizedVecMkClonePhys amortizedVecMkCloneSlots
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots
  amortizedOptChainClonePhys amortizedOptChainCloneSlots
  amortizedChainSliceClonePhys amortizedChainSliceCloneSlots
  amortizedVecChainClonePhys amortizedVecChainCloneSlots
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  ProtoMessageKeyCloneBounded ProtoChainCloneBounded SessionStructureCloneBounded
)
open LibsignalBinary.Proofs.Cli.Spec (
  BundleFilesFlatRaw BundleReadWithinCap bundleReadNames normDjbKey normKyberKey parseBundleDir pqSessionOf
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ValidCliAddress ValidAddressPair addrOfParty ReachablePqxdhSessionFor
  encodeDirFor pqInputsFor PqxdhPartyInSpecDomainFor
  textBytes_validCliAddress validCliAddress_text_length
  cStringOfBytes_validCliName cStringOfBytes_validCliAddress
)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  file_cap_eq cStringOfBytes_pathBytes cStringOfBytes_decimalBytes cStringOfBytes_static ValidComp
  normalizePath_single normalizePath_pair validRelFilePath_pair ancestorWalkErrno_pair
  validComp_toString_u32 validComp_baseKeys_u32 validComp_storeDirs
  FlatTwoTierFiles revLookup revLookup_append IsFileQueryPath isFileQueryPathB isFileQueryPathB_iff
  filesFold_entries_of_flat dirsFold_partyDirs_entries filesOf_eq_of_flat
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  u32_toString_inj validComp_rootFiles validComp_bundleFiles
  dirValidRead_root_of_flat dirValidRead_sec_of_flat
  revLookup_eq_none_of_forall revLookup_sec_root revLookup_sec_ne
  revLookup_map_nodup revLookup_klr_nodup baseKeysBytes_length
  validCliAddress_of_pair validComp_validCliName_mb validComp_validCliAddressText_mb
  addressTextBytes_validCliAddress validStoreKey_validCliName validStoreKey_validCliAddr
  validStoreKey_decimal_u32 validStoreKey_baseKeys_u32
  normalizePath_encodeDirFor_paths flatTwoTierFiles_encodeDirFor flatTwoTierFiles_pqInputsFor
  flatTwoTierFiles_bundleFilesFlat bundle_file_paths bundleFilesFlat_publicBundle
  reachPqFor_invCli reachPqFor_pqLength_le_286196 reachPqFor_encodeRecordX_length_le_1209331
)

/-! ## 1. `DirValidRead`, `dirGetOpt`, & `SpkFileBounded` on `pqInputsFor` -/

private theorem dirGetOpt_eq_or (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8)) (ch : DirChanges) (nameBytes : List (BitVec 8)) :
    dirGetOpt entries dirBytes ch nameBytes = match dirLookup ch nameBytes with | some v => some v | none => dirGetOpt entries dirBytes [] nameBytes := by
  unfold dirGetOpt; cases dirLookup ch nameBytes <;> rfl

private theorem dirGetOpt_eval_at {i : ProcessInputs} {extraDirs : List String}
    (hdirs : i.dirs = partyDirs ++ extraDirs) (hextra_d : ∀ d ∈ extraDirs, d = bundleDir) (hflat : FlatTwoTierFiles i.files)
    {dirBytes nameBytes : List (BitVec 8)} {q : FsPath} (hq : normalizePath (cStringOfBytes (dirEffectivePath dirBytes nameBytes)) = q) (hfq : IsFileQueryPath q) :
    dirGetOpt (initFsState i).entries dirBytes [] nameBytes =
      match revLookup i.files q with | none => some [] | some bs => if bs.length ≤ fileCapBytes then some bs else none := by
  unfold dirGetOpt dirLookup
  obtain ⟨_, _, hnfq_base⟩ := dirsFold_partyDirs_entries extraDirs hextra_d
  obtain ⟨_, hfq_ent, _, _⟩ := filesFold_entries_of_flat hflat (dirsFold i.dirs {})
  rw [hq, show (initFsState i).entries = (filesFold i.files (dirsFold i.dirs {})).entries from rfl, hfq_ent q hfq, hdirs, hnfq_base q hfq, file_cap_eq]
  cases revLookup i.files q <;> rfl

private def StepsLe (k : Nat) (m : SignedPreKeyRecordStructure) (bs : List (BitVec 8)) : Prop :=
  ∀ n, bs.length ≤ n → spkDecodeSteps n m bs ≤ k

private theorem stepsLe_field (k t : Nat) (wt : WireType) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28)
    (m m' : SignedPreKeyRecordStructure) (body rest : List (BitVec 8))
    (hmerge : SignedPreKeyRecordStructure.mergeField m t wt (body ++ rest) = some (m', rest))
    (h : StepsLe k m' rest) : StepsLe (k + 1) m (encodeKey t wt ++ (body ++ rest)) := by
  intro n hn
  have hpos : 1 ≤ (encodeKey t wt).length := List.length_pos_iff.mpr (encodeVarint_ne_nil _)
  have hlen : 1 + rest.length ≤ (encodeKey t wt ++ (body ++ rest)).length := by simp only [List.length_append]; omega
  cases n with
  | zero => omega
  | succ fuel =>
    cases h_bs : encodeKey t wt ++ (body ++ rest) with
    | nil => rw [h_bs] at hlen; simp at hlen
    | cons _ _ =>
      unfold spkDecodeSteps; rw [← h_bs, decodeKey_encodeKey t wt (body ++ rest) h1 h2]
      dsimp only; rw [hmerge]; dsimp only; have := h fuel (by omega); omega

private theorem spkDecodeSteps_encode_le_five (m : SignedPreKeyRecordStructure)
    (hpub : m.publicKey.length < 2 ^ 64) (hpriv : m.privateKey.length < 2 ^ 64) (hsig : m.signature.length < 2 ^ 64) :
    spkDecodeSteps m.encode.length .empty m.encode ≤ 5 := by
  suffices hloop : StepsLe 5 .empty m.encode from hloop m.encode.length (le_refl _)
  have hsucc : ∀ {k m bs}, StepsLe k m bs → StepsLe (k + 1) m bs := fun h n hn => Nat.le_succ_of_le (h n hn)
  have hmf64 (v : BitVec 64) (rest : List (BitVec 8)) : mergeFixed64 .sixtyFourBit (le64Bytes v ++ rest) = some (v, rest) := by
    unfold mergeFixed64 le64Bytes; simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.cons_append, List.nil_append]
    congr 2; apply BitVec.eq_of_toNat_eq; unfold le64; rw [BitVec.toNat_ofNat]
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; have := v.isLt; omega
  have hu32 (k t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28) (v : BitVec 32) (m m' : SignedPreKeyRecordStructure) (rest : List (BitVec 8))
      (hz : v = 0 → m = m') (hm : SignedPreKeyRecordStructure.mergeField m t .varint (encodeVarint (v.zeroExtend 64) ++ rest) = some (m', rest))
      (h : StepsLe k m' rest) : StepsLe (k + 1) m (encodeProto3Uint32Field t v ++ rest) := by
    unfold encodeProto3Uint32Field; by_cases hv : v = 0
    · have hm := hz hv; subst hm; simpa [hv] using hsucc h
    · simp only [hv, ↓reduceIte]; simpa only [encodeUint32Field, List.append_assoc] using stepsLe_field k t .varint h1 h2 m m' _ rest hm h
  have hby (k t : Nat) (h1 : 1 ≤ t) (h2 : t < 2 ^ 28) (v : List (BitVec 8)) (m m' : SignedPreKeyRecordStructure) (rest : List (BitVec 8))
      (he : v = [] → m = m') (hm : SignedPreKeyRecordStructure.mergeField m t .lengthDelimited (encodeVarint (BitVec.ofNat 64 v.length) ++ (v ++ rest)) = some (m', rest))
      (h : StepsLe k m' rest) : StepsLe (k + 1) m (encodeProto3BytesField t v ++ rest) := by
    unfold encodeProto3BytesField; by_cases hv : v = []
    · have hm := he hv; subst hm; simpa [hv] using hsucc h
    · simp only [hv, ↓reduceIte]; simpa only [encodeBytesField, List.append_assoc] using
        stepsLe_field k t .lengthDelimited h1 h2 m m' (encodeVarint (BitVec.ofNat 64 v.length) ++ v) rest (by simpa only [List.append_assoc] using hm) h
  unfold SignedPreKeyRecordStructure.encode; simp only [List.append_assoc]
  let s0 := SignedPreKeyRecordStructure.empty
  let s1 : SignedPreKeyRecordStructure := { s0 with id := m.id }
  let s2 : SignedPreKeyRecordStructure := { s1 with publicKey := m.publicKey }
  let s3 : SignedPreKeyRecordStructure := { s2 with privateKey := m.privateKey }
  let s4 : SignedPreKeyRecordStructure := { s3 with signature := m.signature }
  have hs5 : ({ s4 with timestamp := m.timestamp } : SignedPreKeyRecordStructure) = m := by cases m; rfl
  rw [← List.append_nil (encodeProto3Fixed64Field 5 m.timestamp)]
  refine hu32 4 1 (by omega) (by omega) m.id s0 s1 _ (fun hz => by simp [s0, s1, SignedPreKeyRecordStructure.empty, hz])
    (by unfold SignedPreKeyRecordStructure.mergeField; rw [mergeUint32_encode]; rfl) ?_
  refine hby 3 2 (by omega) (by omega) m.publicKey s1 s2 _ (fun he => by simp [s0, s1, s2, SignedPreKeyRecordStructure.empty, he])
    (by unfold SignedPreKeyRecordStructure.mergeField; rw [mergeBytes_encode m.publicKey _ hpub]; rfl) ?_
  refine hby 2 3 (by omega) (by omega) m.privateKey s2 s3 _ (fun he => by simp [s0, s1, s2, s3, SignedPreKeyRecordStructure.empty, he])
    (by unfold SignedPreKeyRecordStructure.mergeField; rw [mergeBytes_encode m.privateKey _ hpriv]; rfl) ?_
  refine hby 1 4 (by omega) (by omega) m.signature s3 s4 _ (fun he => by simp [s0, s1, s2, s3, s4, SignedPreKeyRecordStructure.empty, he])
    (by unfold SignedPreKeyRecordStructure.mergeField; rw [mergeBytes_encode m.signature _ hsig]; rfl) ?_
  unfold encodeProto3Fixed64Field; by_cases hv : m.timestamp = 0
  · have h45 : s4 = m := by rw [← hs5]; simp [s0, s1, s2, s3, s4, SignedPreKeyRecordStructure.empty, hv]
    simpa [hv] using hsucc (h45 ▸ fun n _ => by cases n <;> rfl)
  · simp only [hv, ↓reduceIte, List.append_assoc]
    exact stepsLe_field 0 5 .sixtyFourBit (by omega) (by omega) s4 { s4 with timestamp := m.timestamp } (le64Bytes m.timestamp) []
      (by unfold SignedPreKeyRecordStructure.mergeField; rw [hmf64]; rfl) (hs5 ▸ fun n _ => by cases n <;> rfl)

theorem dirValidRead_pqInputsFor {W : PEParams} {aA aB : Address} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let pi := cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin)
    (∀ ch : DirChanges, (∀ v, dirLookup ch addressFileBytes = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries [] ch addressFileBytes) ∧
    (∀ ch : DirChanges, (∀ v, dirLookup ch idKeyPairFileBytes = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries [] ch idKeyPairFileBytes) ∧
    (∀ ch : DirChanges, (∀ v, dirLookup ch regIdFileBytes = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries [] ch regIdFileBytes) ∧
    (∀ (a : Address), ValidCliAddress a → ∀ (ch : DirChanges),
      (∀ v, dirLookup ch (bytesOfString a.name) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries identitiesDirBytes ch (bytesOfString a.name)) ∧
    (∀ (a : Address), ValidCliAddress a → ∀ (ch : DirChanges),
      (∀ v, dirLookup ch (addressTextBytes (bytesOfString a.name) (BitVec.ofNat 8 a.device)) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries sessionsDirBytes ch (addressTextBytes (bytesOfString a.name) (BitVec.ofNat 8 a.device))) ∧
    (∀ (id : BitVec 32) (ch : DirChanges), (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries signedPreKeysDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges), (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries oneTimePreKeysDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges), (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries oneTimeKyberDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges), (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries lastResortKyberDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges), (∀ v, dirLookup ch (decimalBytes id.toNat ++ baseKeysSuffixBytes) = some v → v.length ≤ FILE_CAP) →
      DirValidRead (initFsState pi).entries lastResortKyberDirBytes ch (decimalBytes id.toNat ++ baseKeysSuffixBytes)) := by
  dsimp only; have hflat := flatTwoTierFiles_pqInputsFor W hpair st cmd hextra_f coins stdin
  obtain ⟨vr_a, vr_i, vr_r, _⟩ := validComp_rootFiles; obtain ⟨vd_id, vd_se, vd_sp, vd_op, vd_ko, vd_kl, _⟩ := validComp_storeDirs
  have hs := cStringOfBytes_static
  exact ⟨
    fun ch hch => dirValidRead_root_of_flat rfl hextra_d hflat (by decide) (by decide) hs.1 vr_a (by decide) ch hch,
    fun ch hch => dirValidRead_root_of_flat rfl hextra_d hflat (by decide) (by decide) hs.2.1 vr_i (by decide) ch hch,
    fun ch hch => dirValidRead_root_of_flat rfl hextra_d hflat (by decide) (by decide) hs.2.2.1 vr_r (by decide) ch hch,
    fun a ha ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide) (by decide) hs.2.2.2.2.1 vd_id (by decide) (validStoreKey_validCliName ha) ch hch,
    fun a ha ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide) (by decide) hs.2.2.2.2.2.1 vd_se (by decide) (validStoreKey_validCliAddr ha) ch hch,
    fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.1 vd_sp (by decide) (validStoreKey_decimal_u32 id) ch hch,
    fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.1 vd_op (by decide) (validStoreKey_decimal_u32 id) ch hch,
    fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.2.1 vd_ko (by decide) (validStoreKey_decimal_u32 id) ch hch,
    fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.1 vd_kl (by decide) (validStoreKey_decimal_u32 id) ch hch,
    fun id ch hch => dirValidRead_sec_of_flat rfl hextra_d hflat (by decide) (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.1 vd_kl (by decide) (validStoreKey_baseKeys_u32 id) ch hch⟩

theorem dirGetOpt_pqInputsFor {W : PEParams} {aA aB : Address} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB) (hdom : PqxdhPartyInSpecDomainFor W aA aB st)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let pi := cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin)
    let myAddr := addrOfParty aA aB st.party
    let peerAddr := addrOfParty aA aB st.party.other
    dirGetOpt (initFsState pi).entries [] [] addressFileBytes = some (bytesOfString myAddr.text) ∧
    dirGetOpt (initFsState pi).entries [] [] idKeyPairFileBytes =
      some (IdentityKeyPairStructure.encode ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩) ∧
    dirGetOpt (initFsState pi).entries [] [] regIdFileBytes = some (le32 st.me.regId) ∧
    dirGetOpt (initFsState pi).entries identitiesDirBytes [] (bytesOfString peerAddr.name) =
      some (match st.peerId with | some k => k.serialize | none => []) ∧
    dirGetOpt (initFsState pi).entries sessionsDirBytes [] (addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)) =
      some (match st.session with | some (x, g) => encodeRecordUnderExtras (fun _ => x) g | none => []) ∧
    (∀ id : BitVec 32, dirGetOpt (initFsState pi).entries signedPreKeysDirBytes [] (decimalBytes id.toNat) =
      some (match List.lookup id st.signed with | some k => signedRecordBytes W.C id k | none => [])) ∧
    (∀ id : BitVec 32, dirGetOpt (initFsState pi).entries oneTimePreKeysDirBytes [] (decimalBytes id.toNat) =
      some (match List.lookup id st.oneTime with | some (some sk) => oneTimeRecordBytes W.C id sk | _ => [])) ∧
    (∀ id : BitVec 32, dirGetOpt (initFsState pi).entries oneTimeKyberDirBytes [] (decimalBytes id.toNat) =
      some (match List.lookup id st.kyberOneTime with | some (some k) => kyberRecordBytes id k | _ => [])) ∧
    (∀ id : BitVec 32, dirGetOpt (initFsState pi).entries lastResortKyberDirBytes [] (decimalBytes id.toNat) =
      some (match List.lookup id st.kyberLastResort with | some (k, _) => kyberRecordBytes id k | none => [])) ∧
    (∀ id : BitVec 32, dirGetOpt (initFsState pi).entries lastResortKyberDirBytes [] (decimalBytes id.toNat ++ baseKeysSuffixBytes) =
      match List.lookup id st.kyberLastResort with
      | none => some [] | some (_, seen) => if 37 * seen.length ≤ fileCapBytes then some (baseKeysBytes seen) else none) := by
  dsimp only
  set pi := cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin)
  set myAddr := addrOfParty aA aB st.party; set peerAddr := addrOfParty aA aB st.party.other
  have hme : ValidCliAddress myAddr := validCliAddress_of_pair hpair st.party
  have hpeer : ValidCliAddress peerAddr := validCliAddress_of_pair hpair st.party.other
  have hflat : FlatTwoTierFiles pi.files := flatTwoTierFiles_pqInputsFor W hpair st cmd hextra_f coins stdin
  obtain ⟨vr_a, vr_i, vr_r, _⟩ := validComp_rootFiles; obtain ⟨vd_id, vd_se, vd_sp, vd_op, vd_ko, vd_kl, _⟩ := validComp_storeDirs
  have hs := cStringOfBytes_static; have hp0 := normalizePath_encodeDirFor_paths hpeer 0#32
  let lHdr : List (String × List (BitVec 8)) :=
    [(addressFile, textBytes myAddr.text),
     (identityKeyPairFile, IdentityKeyPairStructure.encode ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
     (registrationIdFile, le32 st.me.regId)]
  let lPeer := match st.peerId with | some k => [(identityFile peerAddr.name, k.serialize)] | none => []
  let lSess := match st.session with | some (x, g) => [(sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x) g)] | none => []
  let lSig := st.signed.map fun (i, k) => (signedPreKeyFile i, signedRecordBytes W.C i k)
  let lOt := st.oneTime.map fun (i, k) => (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes W.C i sk | none => [])
  let lKot := st.kyberOneTime.map fun (i, k) => (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])
  let lKlr := (st.kyberLastResort.map fun (i, k, seen) => [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten
  let lCoins : List (String × List (BitVec 8)) := [(coinsFile, coins)]
  have hfiles_eq : pi.files = (((((((lHdr ++ lPeer) ++ lSess) ++ lSig) ++ lOt) ++ lKot) ++ lKlr) ++ extra) ++ lCoins := rfl
  have hs_peer : ∀ f ∈ lPeer, ∃ s, normalizePath f.1 = ["identities", s] := fun f hf => by
    dsimp only [lPeer] at hf; cases hp : st.peerId <;> simp [hp] at hf; subst hf; exact ⟨_, hp0.2.2.2.2.1⟩
  have hs_sess : ∀ f ∈ lSess, ∃ s, normalizePath f.1 = ["sessions", s] := fun f hf => by
    dsimp only [lSess] at hf; rcases hse : st.session with _ | ⟨x, g⟩ <;> simp [hse] at hf; subst hf; exact ⟨_, hp0.2.2.2.2.2.1⟩
  have hs_sig : ∀ f ∈ lSig, ∃ s, normalizePath f.1 = ["signed-pre-keys", s] := fun f hf => by
    rcases List.mem_map.mp hf with ⟨⟨i, _⟩, -, rfl⟩; exact ⟨_, (normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.1⟩
  have hs_ot : ∀ f ∈ lOt, ∃ s, normalizePath f.1 = ["one-time-pre-keys", s] := fun f hf => by
    rcases List.mem_map.mp hf with ⟨⟨i, _⟩, -, rfl⟩; exact ⟨_, (normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.2.1⟩
  have hs_kot : ∀ f ∈ lKot, ∃ s, normalizePath f.1 = ["one-time-kyber-pre-keys", s] := fun f hf => by
    rcases List.mem_map.mp hf with ⟨⟨i, _⟩, -, rfl⟩; exact ⟨_, (normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.2.2.1⟩
  have hs_klr : ∀ f ∈ lKlr, ∃ s, normalizePath f.1 = ["last-resort-kyber-pre-keys", s] := fun f hf => by
    rcases List.mem_flatten.mp hf with ⟨sub, hsub, hfin⟩; rcases List.mem_map.mp hsub with ⟨⟨i, _, _⟩, -, rfl⟩
    have hpi := normalizePath_encodeDirFor_paths hpeer i
    rcases List.mem_cons.mp hfin with rfl | hfin2
    · exact ⟨_, hpi.2.2.2.2.2.2.2.2.2.1⟩
    · rw [List.mem_singleton] at hfin2; subst hfin2; exact ⟨_, hpi.2.2.2.2.2.2.2.2.2.2⟩
  have hs_ext : ∀ f ∈ extra, ∃ s, normalizePath f.1 = ["bundle", s] := fun f hf => (hextra_f f hf).1
  have hr_hdr_sec (sec sub : String) : revLookup lHdr [sec, sub] = none :=
    revLookup_eq_none_of_forall fun f hf => by
      dsimp only [lHdr] at hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> [rw [hp0.1]; rw [hp0.2.1]; rw [hp0.2.2.1]] <;> simp
  have hr_coins_sec (sec sub : String) : revLookup lCoins [sec, sub] = none :=
    revLookup_eq_none_of_forall fun f hf => by dsimp only [lCoins] at hf; rw [List.mem_singleton] at hf; subst hf; rw [hp0.2.2.2.1]; simp
  have hr_root_tail (r : String) (hrc : r ≠ "coins") : revLookup pi.files [r] = revLookup lHdr [r] := by
    rw [hfiles_eq]
    have hc : revLookup lCoins [r] = none := revLookup_eq_none_of_forall fun f hf => by
      dsimp only [lCoins] at hf; rw [List.mem_singleton] at hf; subst hf; rw [hp0.2.2.2.1]; simp [Ne.symm hrc]
    simp only [revLookup_append, hc, revLookup_sec_root hs_ext, revLookup_sec_root hs_klr, revLookup_sec_root hs_kot,
      revLookup_sec_root hs_ot, revLookup_sec_root hs_sig, revLookup_sec_root hs_sess, revLookup_sec_root hs_peer, Option.none_or]
  have hfq_root (r : String) (hr : r ∈ ["address", "identity-key-pair", "registration-id"]) : IsFileQueryPath [r] :=
    ⟨by simp, fun d hd he => by rw [List.singleton_inj] at he; subst he; revert r hr hd; decide, fun _ he => by simp at he⟩
  have hfq_sec (sec : String) (hsec : sec ∈ ["identities", "sessions", "signed-pre-keys", "one-time-pre-keys",
      "one-time-kyber-pre-keys", "last-resort-kyber-pre-keys"]) (sub : String) : IsFileQueryPath [sec, sub] :=
    ⟨by simp, fun d _ he => by simp at he, fun _ he => by injection he with h1 _; subst h1; revert hsec; decide⟩
  have hdec_q (dirB : List (BitVec 8)) (hne : dirB.isEmpty = false) (dirS : String) (hd : cStringOfBytes dirB = dirS) (hvd : ValidComp dirS) (id : BitVec 32) :
      normalizePath (cStringOfBytes (dirEffectivePath dirB (decimalBytes id.toNat))) = [dirS, toString id.toNat] := by
    unfold dirEffectivePath; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [cStringOfBytes_pathBytes, hd, cStringOfBytes_decimalBytes]; exact normalizePath_pair hvd (validComp_toString_u32 id)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dirGetOpt_eval_at (q := ["address"]) rfl hextra_d hflat (by show normalizePath (cStringOfBytes addressFileBytes) = _; rw [hs.1]; exact normalizePath_single vr_a) (hfq_root "address" (by decide)), hr_root_tail "address" (by decide)]
    dsimp only [lHdr, revLookup]
    simp only [hp0.1, hp0.2.1, hp0.2.2.1, List.cons.injEq, eq_self, and_true, (by decide : "registration-id" ≠ "address"),
      (by decide : "identity-key-pair" ≠ "address"), ↓reduceIte, textBytes_validCliAddress hme]
    have hlen : (bytesOfString myAddr.text).length ≤ fileCapBytes := by
      rw [bytesOfString, List.length_map, String.length_toList]; have := (validCliAddress_text_length hme).2; unfold fileCapBytes; omega
    simp [hlen]
  · rw [dirGetOpt_eval_at (q := ["identity-key-pair"]) rfl hextra_d hflat (by show normalizePath (cStringOfBytes idKeyPairFileBytes) = _; rw [hs.2.1]; exact normalizePath_single vr_i) (hfq_root "identity-key-pair" (by decide)), hr_root_tail "identity-key-pair" (by decide)]
    dsimp only [lHdr, revLookup]
    simp only [hp0.2.1, hp0.2.2.1, List.cons.injEq, eq_self, and_true, (by decide : "registration-id" ≠ "identity-key-pair"), ↓reduceIte, idKeyPair_encode_length_le_fileCapBytes]
  · rw [dirGetOpt_eval_at (q := ["registration-id"]) rfl hextra_d hflat (by show normalizePath (cStringOfBytes regIdFileBytes) = _; rw [hs.2.2.1]; exact normalizePath_single vr_r) (hfq_root "registration-id" (by decide)), hr_root_tail "registration-id" (by decide)]
    dsimp only [lHdr, revLookup]; simp only [hp0.2.2.1, ↓reduceIte, le32_length_le_fileCapBytes]
  · have hq : normalizePath (cStringOfBytes (dirEffectivePath identitiesDirBytes (bytesOfString peerAddr.name))) = ["identities", peerAddr.name] := by
      show normalizePath (cStringOfBytes (pathBytes identitiesDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, hs.2.2.2.2.1, cStringOfBytes_validCliName hpeer]; exact normalizePath_pair vd_id (validComp_validCliName_mb hpeer)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq (hfq_sec "identities" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec, revLookup_sec_ne "identities" hs_ext (by decide), revLookup_sec_ne "identities" hs_klr (by decide),
      revLookup_sec_ne "identities" hs_kot (by decide), revLookup_sec_ne "identities" hs_ot (by decide), revLookup_sec_ne "identities" hs_sig (by decide),
      revLookup_sec_ne "identities" hs_sess (by decide), hr_hdr_sec, Option.none_or, Option.or_none]
    dsimp only [lPeer]; cases st.peerId with | none => rfl | some k => simp only [revLookup, hp0.2.2.2.2.1, ↓reduceIte, identityKey_serialize_length_le_fileCapBytes]
  · have hq : normalizePath (cStringOfBytes (dirEffectivePath sessionsDirBytes (addressTextBytes (bytesOfString peerAddr.name) (BitVec.ofNat 8 peerAddr.device)))) = ["sessions", peerAddr.text] := by
      show normalizePath (cStringOfBytes (pathBytes sessionsDirBytes _)) = _
      rw [addressTextBytes_validCliAddress hpeer, cStringOfBytes_pathBytes, hs.2.2.2.2.2.1, cStringOfBytes_validCliAddress hpeer]
      exact normalizePath_pair vd_se (validComp_validCliAddressText_mb hpeer)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq (hfq_sec "sessions" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec, revLookup_sec_ne "sessions" hs_ext (by decide), revLookup_sec_ne "sessions" hs_klr (by decide),
      revLookup_sec_ne "sessions" hs_kot (by decide), revLookup_sec_ne "sessions" hs_ot (by decide), revLookup_sec_ne "sessions" hs_sig (by decide),
      revLookup_sec_ne "sessions" hs_peer (by decide), hr_hdr_sec, Option.none_or, Option.or_none]
    dsimp only [lSess]; rcases hse : st.session with _ | ⟨x, g⟩
    · rfl
    · have hmem : (sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x) g) ∈ encodeDirFor W aA aB st := by
        unfold encodeDirFor; simp only [hse, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_singleton.mpr rfl)))))
      have hcap : (encodeRecordUnderExtras (fun _ => x) g).length ≤ fileCapBytes := (hdom.2.1 _ hmem).2 fun i he => by
        have hn := congrArg normalizePath he; rw [hp0.2.2.2.2.2.1, (normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.2.2.2.2] at hn
        injection hn with h1 _; revert h1; decide
      simp only [revLookup, hp0.2.2.2.2.2.1, ↓reduceIte, hcap]
  · intro id; have hpi := normalizePath_encodeDirFor_paths hpeer id
    rw [dirGetOpt_eval_at rfl hextra_d hflat (hdec_q signedPreKeysDirBytes rfl "signed-pre-keys" hs.2.2.2.2.2.2.1 vd_sp id) (hfq_sec "signed-pre-keys" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec, revLookup_sec_ne "signed-pre-keys" hs_ext (by decide), revLookup_sec_ne "signed-pre-keys" hs_klr (by decide),
      revLookup_sec_ne "signed-pre-keys" hs_kot (by decide), revLookup_sec_ne "signed-pre-keys" hs_ot (by decide), revLookup_sec_ne "signed-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "signed-pre-keys" hs_peer (by decide), hr_hdr_sec, Option.none_or, Option.or_none]
    have hmap := revLookup_map_nodup signedPreKeyFile (signedRecordBytes W.C) (fun a b he => by
      rw [(normalizePath_encodeDirFor_paths hpeer a).2.2.2.2.2.2.1, (normalizePath_encodeDirFor_paths hpeer b).2.2.2.2.2.2.1] at he
      injection he with _ h2; injection h2 with h3; exact u32_toString_inj h3) st.signed id hdom.2.2.1
    rw [← hpi.2.2.2.2.2.2.1, hmap]; cases List.lookup id st.signed with | none => rfl | some k => simp only [Option.map, signedRecordBytes_length_le_fileCapBytes, ↓reduceIte]
  · intro id; have hpi := normalizePath_encodeDirFor_paths hpeer id
    rw [dirGetOpt_eval_at rfl hextra_d hflat (hdec_q oneTimePreKeysDirBytes rfl "one-time-pre-keys" hs.2.2.2.2.2.2.2.1 vd_op id) (hfq_sec "one-time-pre-keys" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec, revLookup_sec_ne "one-time-pre-keys" hs_ext (by decide), revLookup_sec_ne "one-time-pre-keys" hs_klr (by decide),
      revLookup_sec_ne "one-time-pre-keys" hs_kot (by decide), revLookup_sec_ne "one-time-pre-keys" hs_sig (by decide), revLookup_sec_ne "one-time-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "one-time-pre-keys" hs_peer (by decide), hr_hdr_sec, Option.none_or, Option.or_none]
    have hmap := revLookup_map_nodup oneTimePreKeyFile (fun i (k : Option (List.Vector (BitVec 8) 32)) => match k with | some sk => oneTimeRecordBytes W.C i sk | none => [])
      (fun a b he => by rw [(normalizePath_encodeDirFor_paths hpeer a).2.2.2.2.2.2.2.1, (normalizePath_encodeDirFor_paths hpeer b).2.2.2.2.2.2.2.1] at he; injection he with _ h2; injection h2 with h3; exact u32_toString_inj h3)
      st.oneTime id hdom.2.2.2.1
    rw [← hpi.2.2.2.2.2.2.2.1, hmap]; rcases List.lookup id st.oneTime with _ | _ | sk <;> [rfl; simp [fileCapBytes]; simp only [Option.map, oneTimeRecordBytes_length_le_fileCapBytes, ↓reduceIte]]
  · intro id; have hpi := normalizePath_encodeDirFor_paths hpeer id
    rw [dirGetOpt_eval_at rfl hextra_d hflat (hdec_q oneTimeKyberDirBytes rfl "one-time-kyber-pre-keys" hs.2.2.2.2.2.2.2.2.1 vd_ko id) (hfq_sec "one-time-kyber-pre-keys" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec, revLookup_sec_ne "one-time-kyber-pre-keys" hs_ext (by decide), revLookup_sec_ne "one-time-kyber-pre-keys" hs_klr (by decide),
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_ot (by decide), revLookup_sec_ne "one-time-kyber-pre-keys" hs_sig (by decide), revLookup_sec_ne "one-time-kyber-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "one-time-kyber-pre-keys" hs_peer (by decide), hr_hdr_sec, Option.none_or, Option.or_none]
    have hmap := revLookup_map_nodup oneTimeKyberPreKeyFile (fun i (k : Option CryptoVerification.SignalSession.PqKyberKey) => match k with | some k => kyberRecordBytes i k | none => [])
      (fun a b he => by rw [(normalizePath_encodeDirFor_paths hpeer a).2.2.2.2.2.2.2.2.1, (normalizePath_encodeDirFor_paths hpeer b).2.2.2.2.2.2.2.2.1] at he; injection he with _ h2; injection h2 with h3; exact u32_toString_inj h3)
      st.kyberOneTime id hdom.2.2.2.2.1
    rw [← hpi.2.2.2.2.2.2.2.2.1, hmap]; rcases List.lookup id st.kyberOneTime with _ | _ | k <;> [rfl; simp [fileCapBytes]; simp only [Option.map, kyberRecordBytes_length_le_fileCapBytes, ↓reduceIte]]
  · intro id
    rw [dirGetOpt_eval_at rfl hextra_d hflat (hdec_q lastResortKyberDirBytes rfl "last-resort-kyber-pre-keys" hs.2.2.2.2.2.2.2.2.2.1 vd_kl id) (hfq_sec "last-resort-kyber-pre-keys" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec, revLookup_sec_ne "last-resort-kyber-pre-keys" hs_ext (by decide), revLookup_sec_ne "last-resort-kyber-pre-keys" hs_kot (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_ot (by decide), revLookup_sec_ne "last-resort-kyber-pre-keys" hs_sig (by decide), revLookup_sec_ne "last-resort-kyber-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_peer (by decide), hr_hdr_sec, Option.none_or, Option.or_none]
    rw [(revLookup_klr_nodup id st.kyberLastResort hdom.2.2.2.2.2).1]
    rcases List.lookup id st.kyberLastResort with _ | ⟨k, _⟩ <;> [rfl; simp only [Option.map, kyberRecordBytes_length_le_fileCapBytes, ↓reduceIte]]
  · intro id
    have hq : normalizePath (cStringOfBytes (dirEffectivePath lastResortKyberDirBytes (decimalBytes id.toNat ++ baseKeysSuffixBytes))) = ["last-resort-kyber-pre-keys", toString id.toNat ++ ".base-keys"] := by
      show normalizePath (cStringOfBytes (pathBytes lastResortKyberDirBytes _)) = _
      rw [cStringOfBytes_pathBytes, MainBridge1.cStringOfBytes_append, hs.2.2.2.2.2.2.2.2.2.1, cStringOfBytes_decimalBytes, hs.2.2.2.2.2.2.2.2.2.2.2.1]
      exact normalizePath_pair vd_kl (validComp_baseKeys_u32 id)
    rw [dirGetOpt_eval_at rfl hextra_d hflat hq (hfq_sec "last-resort-kyber-pre-keys" (by decide) _), hfiles_eq]
    simp only [revLookup_append, hr_coins_sec, revLookup_sec_ne "last-resort-kyber-pre-keys" hs_ext (by decide), revLookup_sec_ne "last-resort-kyber-pre-keys" hs_kot (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_ot (by decide), revLookup_sec_ne "last-resort-kyber-pre-keys" hs_sig (by decide), revLookup_sec_ne "last-resort-kyber-pre-keys" hs_sess (by decide),
      revLookup_sec_ne "last-resort-kyber-pre-keys" hs_peer (by decide), hr_hdr_sec, Option.none_or, Option.or_none]
    rw [(revLookup_klr_nodup id st.kyberLastResort hdom.2.2.2.2.2).2]
    rcases List.lookup id st.kyberLastResort with _ | ⟨_, seen⟩ <;> [rfl; (dsimp only [Option.map]; rw [baseKeysBytes_length])]

theorem spkFileBounded_pqInputsFor {W : PEParams} {aA aB : Address} {st : PqParty} {cmd : Cmd}
    {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB) (hdom : PqxdhPartyInSpecDomainFor W aA aB st)
    (hextra_d : ∀ d ∈ (match cmd with | .init _ dir => [dir] | _ => []), d = bundleDir)
    (hextra_f : BundleFilesFlatRaw extra) :
    let pi := cliProcessInputs (pqInputsFor W aA aB st cmd extra coins stdin)
    (∀ id : BitVec 32, SpkFileBounded (initFsState pi).entries signedPreKeysDirBytes [] (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges), (∀ v, dirLookup ch (decimalBytes id.toNat) = some v → v = []) →
      SpkFileBounded (initFsState pi).entries oneTimeKyberDirBytes ch (decimalBytes id.toNat)) ∧
    (∀ (id : BitVec 32) (ch : DirChanges), dirLookup ch (decimalBytes id.toNat) = none →
      SpkFileBounded (initFsState pi).entries lastResortKyberDirBytes ch (decimalBytes id.toNat)) := by
  dsimp only
  have hd := dirGetOpt_pqInputsFor (coins := coins) (stdin := stdin) hpair hdom hextra_d hextra_f
  have hdjb_lt (v : List.Vector (BitVec 8) 32) : (djbKey v).length < 2 ^ 64 := by unfold djbKey; rw [List.length_cons, List.Vector.toList_length]; omega
  have hkyb_lt (v : List.Vector (BitVec 8) 1568) : (kyberKey v).length < 2 ^ 64 := by unfold kyberKey; rw [List.length_cons, List.Vector.toList_length]; omega
  have hkyb_steps (id : BitVec 32) (k : CryptoVerification.SignalSession.PqKyberKey) :
      spkDecodeSteps (kyberRecordBytes id k).length .empty (kyberRecordBytes id k) ≤ 5 := by
    unfold kyberRecordBytes
    exact spkDecodeSteps_encode_le_five _ (hkyb_lt _) (by rw [List.length_cons, List.Vector.toList_length]; omega) (by rw [List.Vector.toList_length]; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro id bs hbs; rw [hd.2.2.2.2.2.1 id, Option.some.injEq] at hbs; subst hbs
    cases List.lookup id st.signed with
    | none => dsimp only; decide
    | some k => dsimp only; unfold signedRecordBytes; exact Nat.le_trans (spkDecodeSteps_encode_le_five _ (hdjb_lt _) (by rw [List.Vector.toList_length]; omega) (by rw [List.Vector.toList_length]; omega)) (by omega)
  · intro id ch hch bs hbs; rw [dirGetOpt_eq_or] at hbs
    cases hlk : dirLookup ch (decimalBytes id.toNat) with
    | some v => rw [hlk, Option.some.injEq] at hbs; subst hbs; rw [hch v hlk]; decide
    | none =>
      rw [hlk, hd.2.2.2.2.2.2.2.1 id, Option.some.injEq] at hbs; subst hbs
      rcases List.lookup id st.kyberOneTime with _ | _ | k <;> [(dsimp only; decide); (dsimp only; decide); (dsimp only; exact Nat.le_trans (hkyb_steps id k) (by omega))]
  · intro id ch hlk bs hbs; rw [dirGetOpt_eq_or, hlk, hd.2.2.2.2.2.2.2.2.1 id, Option.some.injEq] at hbs; subst hbs
    rcases List.lookup id st.kyberLastResort with _ | ⟨k, _⟩ <;> [(dsimp only; decide); (dsimp only; exact Nat.le_trans (hkyb_steps id k) (by omega))]

/-! ## 2. `BundleAllValidRead` & `readBundleData?` ↔ `parseBundleDir` & `BundleReadWithinCap` -/

@[expose] def bundleDataOfFields (b : PreKeyBundleFields) (rDev : BitVec 8) : PreKeyBundleData where
  registrationId := b.regId; deviceId := rDev; preKeyId := b.opk.map (·.1)
  preKeyPublic := b.opk.map fun (_, k) => ⟨k⟩; signedPreKeyId := b.spkId
  signedPreKeyPublic := ⟨b.spkPub⟩; signedPreKeySig := b.spkSig.toList
  kyberPreKeyId := b.kpkId; kyberPreKeyPublicRaw := b.kpkPub.toList
  kyberPreKeySig := b.kpkSig.toList; identityKey := ⟨⟨b.idPub⟩⟩

private def publicBundleOfData (bd : PreKeyBundleData) : PublicBundle where
  identityKey := bd.identityKey.serialize; registrationId := bd.registrationId
  signedId := bd.signedPreKeyId; signedKey := bd.signedPreKeyPublic.serialize
  signedSig := bd.signedPreKeySig; kyberId := bd.kyberPreKeyId
  kyberKey := 0x08#8 :: bd.kyberPreKeyPublicRaw; kyberSig := bd.kyberPreKeySig
  oneTime := match bd.preKeyId, bd.preKeyPublic with | some id, some pk => some (id, pk.serialize) | _, _ => none

private theorem bundleFileValidRead_at {i : Arm64.Process.ProcessInputs}
    (hdirs : i.dirs = partyDirs ++ [bundleDir]) (hflat : FlatTwoTierFiles i.files)
    {nmBytes : List (BitVec 8)} {nmStr : String} (hlen : nmBytes.length ≤ 32) (hnul : 0#8 ∉ nmBytes)
    (hstr : cStringOfBytes nmBytes = nmStr) (hcomp : ValidComp nmStr) :
    BundleFileValidRead (initFsState i).entries (bytesOfString bundleDir) nmBytes := by
  have vbd := validComp_storeDirs.2.2.2.2.2.2
  have hb_str : cStringOfBytes (bytesOfString bundleDir) = bundleDir :=
    MainBridge1.cStringOfBytes_bytesOfString (fun c hc => of_decide_eq_true ((List.all_eq_true (p := fun c : Char => decide (c.toNat < 256))).mp (by decide) c hc))
  have hb_len : (bytesOfString bundleDir).length = 6 := by decide
  have hb_nul : 0#8 ∉ bytesOfString bundleDir :=
    MainBridge1.bytesOfString_no_nul (fun c hc => of_decide_eq_true ((List.all_eq_true (p := fun c : Char => decide (0 < c.toNat ∧ c.toNat < 256))).mp (by decide) c hc))
  have hp_str : cStringOfBytes (pathBytes (bytesOfString bundleDir) nmBytes) = bundleDir ++ "/" ++ nmStr := by rw [cStringOfBytes_pathBytes, hb_str, hstr]
  have hnorm : normalizePath (cStringOfBytes (pathBytes (bytesOfString bundleDir) nmBytes)) = [bundleDir, nmStr] := by rw [hp_str]; exact normalizePath_pair vbd hcomp
  have hfq : IsFileQueryPath [bundleDir, nmStr] := ⟨by simp, fun _ _ he => by simp at he, fun _ he => by injection he with h1 _; revert h1; decide⟩
  obtain ⟨_, hbd_dir, hnfq_base⟩ := dirsFold_partyDirs_entries [bundleDir] fun _ hd => List.mem_singleton.mp hd
  obtain ⟨hf_dirs, _, hf_ndir, _⟩ := filesFold_entries_of_flat hflat (dirsFold i.dirs {})
  have he_init : (initFsState i).entries = (filesFold i.files (dirsFold i.dirs {})).entries := rfl
  have hdir_ent : (initFsState i).entries [bundleDir] = some .dir := by rw [he_init]; exact hf_dirs bundleDir (by decide) (hdirs ▸ hbd_dir (List.mem_singleton.mpr rfl))
  unfold BundleFileValidRead; dsimp only
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pathBytes; rw [List.length_append, List.length_append, hb_len, List.length_singleton]; omega
  · unfold pathBytes; simp only [List.mem_append, List.mem_singleton]; rintro ((h1 | h2) | h3) <;> [exact hb_nul h1; (revert h2; decide); exact hnul h3]
  · rw [hp_str]; exact validRelFilePath_pair vbd hcomp
  · rw [hnorm, he_init]; exact hf_ndir _ (fun _ _ he => by simp at he) (by rw [hdirs, hnfq_base _ hfq]; simp)
  · rw [hp_str]; exact ancestorWalkErrno_pair { entries := (initFsState i).entries } vbd hcomp hdir_ent

theorem bundleAllValidRead_pqInitFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {peer : Address} {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB) (hextra_f : BundleFilesFlatRaw extra) :
    BundleAllValidRead (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries (bytesOfString bundleDir) := by
  have hflat := flatTwoTierFiles_pqInputsFor W hpair st (.init peer bundleDir) hextra_f coins stdin
  obtain ⟨vb1, vb2, vb3, vb4, vb5⟩ := validComp_bundleFiles; have hs := cStringOfBytes_static
  exact ⟨bundleFileValidRead_at rfl hflat (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.2.2.2.1 vb1,
         bundleFileValidRead_at rfl hflat (by decide) (by decide) hs.2.2.1 vb2,
         bundleFileValidRead_at rfl hflat (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vb3,
         bundleFileValidRead_at rfl hflat (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vb4,
         bundleFileValidRead_at rfl hflat (by decide) (by decide) hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 vb5⟩

private theorem revLookup_encodeDirFor_bundle (W : PEParams) {aA aB : Address} (hpair : ValidAddressPair aA aB) (st : PqParty) (nmStr : String) :
    revLookup (encodeDirFor W aA aB st) [bundleDir, nmStr] = none := by
  apply revLookup_eq_none_of_forall; intro f hf
  rcases flatTwoTierFiles_encodeDirFor W hpair st f hf with ⟨_, _, hr⟩ | ⟨_, _, _, hs⟩
  · rw [hr]; simp
  · rw [hs]; intro he; injection he with h1 _
    unfold encodeDirFor at hf; dsimp only at hf; simp only [List.mem_append] at hf
    have hpeer := validCliAddress_of_pair hpair st.party.other; have hp0 := normalizePath_encodeDirFor_paths hpeer 0#32
    rcases hf with ((((((hf_h | hf_p) | hf_s) | hf_sg) | hf_ot) | hf_ko) | hf_kl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_h
      rcases hf_h with rfl | rfl | rfl <;> [rw [hp0.1] at hs; rw [hp0.2.1] at hs; rw [hp0.2.2.1] at hs] <;> simp at hs
    · cases hp : st.peerId <;> simp [hp] at hf_p; subst hf_p; rw [hp0.2.2.2.2.1] at hs; injection hs with h2 _; subst h1; revert h2; decide
    · rcases hse : st.session with _ | ⟨x, g⟩ <;> simp [hse] at hf_s; subst hf_s; rw [hp0.2.2.2.2.2.1] at hs; injection hs with h2 _; subst h1; revert h2; decide
    · rcases List.mem_map.mp hf_sg with ⟨⟨i, _⟩, -, rfl⟩; rw [(normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.1] at hs; injection hs with h2 _; subst h1; revert h2; decide
    · rcases List.mem_map.mp hf_ot with ⟨⟨i, _⟩, -, rfl⟩; rw [(normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.2.1] at hs; injection hs with h2 _; subst h1; revert h2; decide
    · rcases List.mem_map.mp hf_ko with ⟨⟨i, _⟩, -, rfl⟩; rw [(normalizePath_encodeDirFor_paths hpeer i).2.2.2.2.2.2.2.2.1] at hs; injection hs with h2 _; subst h1; revert h2; decide
    · rcases List.mem_flatten.mp hf_kl with ⟨subL, hsubL, hfin⟩; rcases List.mem_map.mp hsubL with ⟨⟨i, _, _⟩, -, rfl⟩
      have hpi := normalizePath_encodeDirFor_paths hpeer i
      rcases List.mem_cons.mp hfin with rfl | hfin2
      · rw [hpi.2.2.2.2.2.2.2.2.2.1] at hs; injection hs with h2 _; subst h1; revert h2; decide
      · rw [List.mem_singleton] at hfin2; subst hfin2; rw [hpi.2.2.2.2.2.2.2.2.2.2] at hs; injection hs with h2 _; subst h1; revert h2; decide

private theorem bundleReadFileOpt_atFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {extra : List (String × List (BitVec 8))} {coins : List (BitVec 8)} {i : Arm64.Process.ProcessInputs}
    (hdirs : i.dirs = partyDirs ++ [bundleDir]) (hfiles : i.files = encodeDirFor W aA aB st ++ extra ++ [(coinsFile, coins)])
    (hpair : ValidAddressPair aA aB) (hextra_f : BundleFilesFlatRaw extra)
    {nmBytes : List (BitVec 8)} {nmStr : String} (hstr : cStringOfBytes nmBytes = nmStr) (hcomp : ValidComp nmStr) :
    bundleReadFileOpt (initFsState i).entries (bytesOfString bundleDir) nmBytes =
      if ((filesOf extra (bundleDir ++ "/" ++ nmStr)).getD []).length ≤ fileCapBytes then
        some ((filesOf extra (bundleDir ++ "/" ++ nmStr)).getD []) else none := by
  have hflat : FlatTwoTierFiles i.files := by rw [hfiles]; exact flatTwoTierFiles_pqInputsFor W hpair st (.init aA bundleDir) hextra_f coins []
  have vbd := validComp_storeDirs.2.2.2.2.2.2
  have hb_str : cStringOfBytes (bytesOfString bundleDir) = bundleDir :=
    MainBridge1.cStringOfBytes_bytesOfString (fun c hc => of_decide_eq_true ((List.all_eq_true (p := fun c : Char => decide (c.toNat < 256))).mp (by decide) c hc))
  have hnorm_p : normalizePath (cStringOfBytes (pathBytes (bytesOfString bundleDir) nmBytes)) = [bundleDir, nmStr] := by
    rw [cStringOfBytes_pathBytes, hb_str, hstr]; exact normalizePath_pair vbd hcomp
  have hfq : IsFileQueryPath [bundleDir, nmStr] := ⟨by simp, fun _ _ he => by simp at he, fun _ he => by injection he with h1 _; revert h1; decide⟩
  have hnstd : [bundleDir, nmStr] ∉ stdioPaths.map normalizePath := fun hm => (by decide : ∀ q ∈ stdioPaths.map normalizePath, q.head? ≠ some bundleDir) _ hm rfl
  obtain ⟨_, _, hnfq_base⟩ := dirsFold_partyDirs_entries [bundleDir] fun _ hd => List.mem_singleton.mp hd
  obtain ⟨_, hfq_ent, _, _⟩ := filesFold_entries_of_flat hflat (dirsFold i.dirs {})
  have hrev_inp : revLookup i.files [bundleDir, nmStr] = revLookup extra [bundleDir, nmStr] := by
    rw [hfiles]
    have hc : revLookup [(coinsFile, coins)] [bundleDir, nmStr] = none := revLookup_eq_none_of_forall fun f hf => by
      rw [List.mem_singleton] at hf; subst hf; rw [(normalizePath_encodeDirFor_paths (validCliAddress_of_pair hpair .A) 0#32).2.2.2.1]; simp
    rw [revLookup_append, revLookup_append, hc, revLookup_encodeDirFor_bundle W hpair st nmStr, Option.none_or, Option.or_none]
  have hnorm_q : normalizePath (bundleDir ++ "/" ++ nmStr) = [bundleDir, nmStr] := normalizePath_pair vbd hcomp
  have hfof : filesOf extra (bundleDir ++ "/" ++ nmStr) = revLookup extra [bundleDir, nmStr] := by
    rw [filesOf_eq_of_flat (flatTwoTierFiles_bundleFilesFlat hextra_f) _, hnorm_q]; simp [hnstd, (isFileQueryPathB_iff _).mpr hfq]
  unfold bundleReadFileOpt
  rw [hnorm_p, show (initFsState i).entries = (filesFold i.files (dirsFold i.dirs {})).entries from rfl, hfq_ent _ hfq, hdirs, hnfq_base _ hfq, hrev_inp, hfof, file_cap_eq]
  cases revLookup extra [bundleDir, nmStr] <;> [simp [fileCapBytes]; rfl]

private theorem bundleReadFileOpt_pqInitFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {peer : Address} {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB) (hextra_f : BundleFilesFlatRaw extra)
    {nmBytes : List (BitVec 8)} {nmStr : String} (hstr : cStringOfBytes nmBytes = nmStr) (hcomp : ValidComp nmStr) :
    bundleReadFileOpt (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) nmBytes =
      if ((filesOf extra (bundleDir ++ "/" ++ nmStr)).getD []).length ≤ fileCapBytes then
        some ((filesOf extra (bundleDir ++ "/" ++ nmStr)).getD []) else none :=
  bundleReadFileOpt_atFor rfl rfl hpair hextra_f hstr hcomp

private theorem deserialize_pk_normDjbKey (bs : List (BitVec 8)) :
    ((PublicKey.deserialize bs).toOption.map PublicKey.serialize) = normDjbKey bs := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    unfold PublicKey.deserialize PublicKey.serialize CryptoGames.LibsignalSession.djbType normDjbKey
    by_cases hb : b = 5#8
    · subst hb; by_cases hlen : 32 ≤ rest.length <;> simp [hlen, Except.toOption]
    · simp [hb, Except.toOption]

theorem readBundleData?_eq_none_of_not_withinCapFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {peer : Address} {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB) (hextra_f : BundleFilesFlatRaw extra)
    (hcap : ¬ BundleReadWithinCap (filesOf extra) bundleDir) (rDev : BitVec 8) :
    readBundleData? (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) rDev = none := by
  cases hrd : readBundleData? _ (bytesOfString bundleDir) rDev with
  | none => rfl
  | some bd =>
    exfalso; obtain ⟨vb1, vb2, vb3, vb4, vb5⟩ := validComp_bundleFiles; have hs := cStringOfBytes_static
    unfold readBundleData? at hrd; dsimp only [bind] at hrd; simp only [Option.bind_eq_some_iff] at hrd
    rcases hrd with ⟨_, hid, _, _, _, hreg, _, _, _, hspk, _, _, _, hkpk, _, _, _, hopk, _⟩
    rw [bundleReadFileOpt_pqInitFor hpair hextra_f hs.2.2.2.2.2.2.2.2.2.2.2.2.1 vb1] at hid
    rw [bundleReadFileOpt_pqInitFor hpair hextra_f hs.2.2.1 vb2] at hreg
    rw [bundleReadFileOpt_pqInitFor hpair hextra_f hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vb3] at hspk
    rw [bundleReadFileOpt_pqInitFor hpair hextra_f hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vb4] at hkpk
    rw [bundleReadFileOpt_pqInitFor hpair hextra_f hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 vb5] at hopk
    apply hcap; intro nm hnm; simp only [bundleReadNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl <;> (by_contra hgt; simp only [hgt, ↓reduceIte] at *; contradiction)

private theorem readBundleData?_map_publicBundleFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {peer : Address} {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB) (hextra_f : BundleFilesFlatRaw extra)
    (hcap : BundleReadWithinCap (filesOf extra) bundleDir) (rDev : BitVec 8) :
    (readBundleData? (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) rDev).map publicBundleOfData = parseBundleDir (filesOf extra) bundleDir := by
  obtain ⟨vb1, vb2, vb3, vb4, vb5⟩ := validComp_bundleFiles; have hs := cStringOfBytes_static
  have hr (nmB : List (BitVec 8)) (nmS : String) (hstr : cStringOfBytes nmB = nmS) (hv : ValidComp nmS) (hm : nmS ∈ bundleReadNames) :
      bundleReadFileOpt (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
        (bytesOfString bundleDir) nmB = some ((filesOf extra (bundleDir ++ "/" ++ nmS)).getD []) := by
    rw [bundleReadFileOpt_pqInitFor hpair hextra_f hstr hv]; simp [hcap nmS hm]
  have hru (bs : List (BitVec 8)) : readU32LE bs = Spec.readU32LE bs := by rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl
  have hsi (bs : List (BitVec 8)) : splitId bs = Spec.splitId bs := by rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl
  have hss (bs : List (BitVec 8)) : splitSigned bs = Spec.splitSigned bs := by unfold splitSigned Spec.splitSigned; rw [hsi]; cases Spec.splitId bs <;> rfl
  have hdk (bs : List (BitVec 8)) : ((decodeIdentityKey bs).toOption.map IdentityKey.serialize) = normDjbKey bs := by
    unfold decodeIdentityKey IdentityKey.serialize; rw [← deserialize_pk_normDjbKey]; cases PublicKey.deserialize bs <;> rfl
  have hkm (bs : List (BitVec 8)) : ((ParseDefs.kemPublicKeyDecode bs).toOption.map fun raw => 0x08#8 :: raw) = normKyberKey bs := by
    rw [← kemPublicKeyDecode_spec_normKyberKey]; cases ParseDefs.kemPublicKeyDecode bs <;> rfl
  unfold readBundleData? parseBundleDir
  rw [hr idKeyFileBytes "identity-key" hs.2.2.2.2.2.2.2.2.2.2.2.2.1 vb1 (by decide),
      hr regIdFileBytes "registration-id" hs.2.2.1 vb2 (by decide),
      hr spkFileBytes "signed-pre-key" hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vb3 (by decide),
      hr kpkFileBytes "kyber-pre-key" hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 vb4 (by decide),
      hr opkFileBytes "one-time-pre-key" hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 vb5 (by decide)]
  dsimp only [bind, pure]; simp only [Option.bind_some, hru, hss, hsi]; rw [← hdk]
  cases (decodeIdentityKey _).toOption with
  | none => rfl
  | some ik =>
    dsimp only [Option.map, Option.bind_some]
    cases Spec.readU32LE _ with | none => rfl | some regId =>
      dsimp only [Option.bind_some]
      rcases Spec.splitSigned ((filesOf extra (bundleDir ++ "/" ++ "signed-pre-key")).getD []) with _ | ⟨spkId, spkKeyRaw, spkSig⟩
      · rfl
      · dsimp only [Option.bind_some]; rw [← deserialize_pk_normDjbKey spkKeyRaw]
        rcases Spec.splitSigned ((filesOf extra (bundleDir ++ "/" ++ "kyber-pre-key")).getD []) with _ | ⟨kpkId, kpkKeyRaw, kpkSig⟩
        · cases (PublicKey.deserialize spkKeyRaw).toOption <;> rfl
        · dsimp only [Option.bind_some]; rw [← hkm kpkKeyRaw]
          cases ((filesOf extra (bundleDir ++ "/" ++ "one-time-pre-key")).getD []).isEmpty with
          | true => simp only [↓reduceIte, Option.bind_some]; cases (PublicKey.deserialize spkKeyRaw).toOption <;> cases (ParseDefs.kemPublicKeyDecode kpkKeyRaw).toOption <;> rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rcases Spec.splitId _ with _ | ⟨opkId, opkKeyRaw⟩
            · cases (PublicKey.deserialize spkKeyRaw).toOption <;> cases (ParseDefs.kemPublicKeyDecode kpkKeyRaw).toOption <;> rfl
            · dsimp only [Option.bind_some]; rw [← deserialize_pk_normDjbKey opkKeyRaw]
              cases (PublicKey.deserialize opkKeyRaw).toOption <;> cases (PublicKey.deserialize spkKeyRaw).toOption <;> cases (ParseDefs.kemPublicKeyDecode kpkKeyRaw).toOption <;> rfl

theorem readBundleData?_eq_none_of_parse_noneFor {W : PEParams} {aA aB : Address} {st : PqParty}
    {peer : Address} {extra : List (String × List (BitVec 8))} {coins stdin : List (BitVec 8)}
    (hpair : ValidAddressPair aA aB) (hextra_f : BundleFilesFlatRaw extra)
    (hparse : parseBundleDir (filesOf extra) bundleDir = none) (rDev : BitVec 8) :
    readBundleData? (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) rDev = none := by
  by_cases hcap : BundleReadWithinCap (filesOf extra) bundleDir
  · have hm := readBundleData?_map_publicBundleFor (W := W) (aA := aA) (aB := aB) (st := st) (peer := peer) (coins := coins) (stdin := stdin) hpair hextra_f hcap rDev
    rw [hparse] at hm; exact Option.map_eq_none_iff.mp hm
  · exact readBundleData?_eq_none_of_not_withinCapFor hpair hextra_f hcap rDev

theorem readBundleData?_eq_some_of_parse_publicBundleFor {W : PEParams} {aA aB : Address}
    {st : PqParty} {peer : Address} {extra : List (String × List (BitVec 8))}
    {coins stdin : List (BitVec 8)} {b : PreKeyBundleFields}
    (hpair : ValidAddressPair aA aB) (hextra_f : BundleFilesFlatRaw extra)
    (hcap : BundleReadWithinCap (filesOf extra) bundleDir)
    (hparse : parseBundleDir (filesOf extra) bundleDir = some (publicBundleOf b)) (rDev : BitVec 8) :
    readBundleData? (initFsState (cliProcessInputs (pqInputsFor W aA aB st (.init peer bundleDir) extra coins stdin))).entries
      (bytesOfString bundleDir) rDev = some (bundleDataOfFields b rDev) := by
  have hser_inj {x y : PublicKey} (h : x.serialize = y.serialize) : x = y := by
    rcases x with ⟨vx⟩; rcases y with ⟨vy⟩; unfold PublicKey.serialize at h; injection h with _ htl; exact congrArg PublicKey.mk (Subtype.ext htl)
  have hm := readBundleData?_map_publicBundleFor (W := W) (aA := aA) (aB := aB) (st := st) (peer := peer) (coins := coins) (stdin := stdin) hpair hextra_f hcap rDev
  rw [hparse] at hm
  rcases hrd : readBundleData? _ _ rDev with _ | bd
  · rw [hrd] at hm; cases hm
  · rw [hrd, Option.map_some, Option.some.injEq] at hm
    have hshape : bd.deviceId = rDev ∧ ((bd.preKeyId = none ∧ bd.preKeyPublic = none) ∨ ∃ id pk, bd.preKeyId = some id ∧ bd.preKeyPublic = some pk) := by
      unfold readBundleData? at hrd; dsimp only [bind] at hrd; simp only [Option.bind_eq_some_iff] at hrd
      rcases hrd with ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _⟩, _, _, _, ⟨_, _, _⟩, _, opkF, _, hr⟩
      cases he : opkF.isEmpty with
      | true => rw [he] at hr; dsimp only [bind] at hr; simp only [↓reduceIte, Option.bind_some, Option.bind_eq_some_iff] at hr
                rcases hr with ⟨_, _, _, _, hbd⟩; injection hbd with h'; subst h'; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      | false => rw [he] at hr; dsimp only [bind] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
                 rcases hsp : splitId opkF with _ | ⟨oid, _⟩ <;> [simp [hsp] at hr;
                   (simp only [hsp, Option.bind_some, Option.bind_eq_some_iff] at hr; rcases hr with ⟨opkPk, _, _, _, _, _, hbd⟩; injection hbd with h'; subst h'; exact ⟨rfl, Or.inr ⟨oid, opkPk, rfl, rfl⟩⟩)]
    unfold publicBundleOfData publicBundleOf at hm; injection hm with hik hreg hsid hsk hssig hkid hkk hksig hot
    apply congrArg some; rcases bd with ⟨rId, dId, pkId, pkPub, sId, sPub, sSig, kId, kRaw, kSig, ⟨ikPk⟩⟩
    dsimp only [bundleDataOfFields] at *
    have hopk_eq : pkId = b.opk.map (·.1) ∧ pkPub = b.opk.map fun (_, k) => ⟨k⟩ := by
      rcases hshape.2 with ⟨rfl, rfl⟩ | ⟨oid, opk, rfl, rfl⟩
      · cases hb : b.opk <;> [exact ⟨rfl, rfl⟩; (rw [hb] at hot; simp at hot)]
      · rcases hb : b.opk with _ | ⟨bid, bk⟩
        · rw [hb] at hot; simp at hot
        · rw [hb] at hot; simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at hot
          exact ⟨congrArg some hot.1, congrArg some (hser_inj hot.2)⟩
    have hsPub : sPub = ⟨b.spkPub⟩ := hser_inj hsk
    have hikPk : ikPk = ⟨b.idPub⟩ := hser_inj hik
    have hkRaw : kRaw = b.kpkPub.toList := by unfold kyberKey at hkk; injection hkk
    rw [hreg, hshape.1, hopk_eq.1, hopk_eq.2, hsid, hsPub, hssig, hkid, hkRaw, hksig, hikPk]

theorem publicBundleOf_withinCap_and_parse (b : PreKeyBundleFields) :
    BundleReadWithinCap (filesOf ((publicBundleOf b).files bundleDir)) bundleDir ∧
    parseBundleDir (filesOf ((publicBundleOf b).files bundleDir)) bundleDir = some (publicBundleOf b) := by
  have hflat := flatTwoTierFiles_bundleFilesFlat (bundleFilesFlat_publicBundle b)
  obtain ⟨vb1, vb2, vb3, vb4, vb5⟩ := validComp_bundleFiles; obtain ⟨bp1, bp2, bp3, bp4, bp5⟩ := bundle_file_paths
  have vbd := validComp_storeDirs.2.2.2.2.2.2
  have hn1 : normalizePath (bundleDir ++ "/identity-key") = [bundleDir, "identity-key"] := by rw [bp1]; exact normalizePath_pair vbd vb1
  have hn2 : normalizePath (bundleDir ++ "/registration-id") = [bundleDir, "registration-id"] := by rw [bp2]; exact normalizePath_pair vbd vb2
  have hn3 : normalizePath (bundleDir ++ "/signed-pre-key") = [bundleDir, "signed-pre-key"] := by rw [bp3]; exact normalizePath_pair vbd vb3
  have hn4 : normalizePath (bundleDir ++ "/kyber-pre-key") = [bundleDir, "kyber-pre-key"] := by rw [bp4]; exact normalizePath_pair vbd vb4
  have hn5 : normalizePath (bundleDir ++ "/one-time-pre-key") = [bundleDir, "one-time-pre-key"] := by rw [bp5]; exact normalizePath_pair vbd vb5
  have hf_at (p nm : String) (hn : normalizePath p = [bundleDir, nm]) (hfq : isFileQueryPathB [bundleDir, nm] = true)
      (hst : [bundleDir, nm] ∉ stdioPaths.map normalizePath) :
      filesOf ((publicBundleOf b).files bundleDir) p = revLookup ((publicBundleOf b).files bundleDir) [bundleDir, nm] := by
    rw [filesOf_eq_of_flat hflat p, hn]; simp [hst, hfq]
  have hf1 : ((filesOf ((publicBundleOf b).files bundleDir)) (bundleDir ++ "/" ++ "identity-key")).getD [] = djbKey b.idPub := by
    rw [← bp1, hf_at _ _ hn1 (by decide) (by decide)]; unfold PublicBundle.files publicBundleOf; cases b.opk <;> simp [Option.map, revLookup, hn1, hn2, hn3, hn4, hn5]
  have hf2 : ((filesOf ((publicBundleOf b).files bundleDir)) (bundleDir ++ "/" ++ "registration-id")).getD [] = le32 b.regId := by
    rw [← bp2, hf_at _ _ hn2 (by decide) (by decide)]; unfold PublicBundle.files publicBundleOf; cases b.opk <;> simp [Option.map, revLookup, hn2, hn3, hn4, hn5]
  have hf3 : ((filesOf ((publicBundleOf b).files bundleDir)) (bundleDir ++ "/" ++ "signed-pre-key")).getD [] = le32 b.spkId ++ djbKey b.spkPub ++ b.spkSig.toList := by
    rw [← bp3, hf_at _ _ hn3 (by decide) (by decide)]; unfold PublicBundle.files publicBundleOf; cases b.opk <;> simp [Option.map, revLookup, hn3, hn4, hn5]
  have hf4 : ((filesOf ((publicBundleOf b).files bundleDir)) (bundleDir ++ "/" ++ "kyber-pre-key")).getD [] = le32 b.kpkId ++ kyberKey b.kpkPub ++ b.kpkSig.toList := by
    rw [← bp4, hf_at _ _ hn4 (by decide) (by decide)]; unfold PublicBundle.files publicBundleOf; cases b.opk <;> simp [Option.map, revLookup, hn4, hn5]
  have hf5 : ((filesOf ((publicBundleOf b).files bundleDir)) (bundleDir ++ "/" ++ "one-time-pre-key")).getD [] =
      match b.opk with | some (id, k) => le32 id ++ djbKey k | none => [] := by
    rw [← bp5, hf_at _ _ hn5 (by decide) (by decide)]; unfold PublicBundle.files publicBundleOf
    rcases b.opk with _ | ⟨_, _⟩ <;> [simp [Option.map, revLookup, hn1, hn2, hn3, hn4]; simp [Option.map, revLookup, hn5]]
  have hdjb_len (v : List.Vector (BitVec 8) 32) : (djbKey v).length = 33 := by simp [djbKey]
  have hkyb_len : (kyberKey b.kpkPub).length = 1569 := by simp [kyberKey]
  have hle_len (x : BitVec 32) : (le32 x).length = 4 := rfl
  constructor
  · intro nm hnm; simp only [bundleReadNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl
    · rw [hf1, hdjb_len]; unfold fileCapBytes; omega
    · rw [hf2, hle_len]; unfold fileCapBytes; omega
    · rw [hf3, List.length_append, List.length_append, hle_len, hdjb_len, List.Vector.toList_length]; unfold fileCapBytes; omega
    · rw [hf4, List.length_append, List.length_append, hle_len, hkyb_len, List.Vector.toList_length]; unfold fileCapBytes; omega
    · rw [hf5]; rcases b.opk with _ | ⟨_, _⟩ <;> [(unfold fileCapBytes; simp); (rw [List.length_append, hle_len, hdjb_len]; unfold fileCapBytes; omega)]
  · have hndjb (v : List.Vector (BitVec 8) 32) : normDjbKey (djbKey v) = some (djbKey v) := by
      unfold djbKey normDjbKey; have hl := v.toList_length; simp [hl, List.take_of_length_le (Nat.le_of_eq hl)]
    have hnkyb : normKyberKey (kyberKey b.kpkPub) = some (kyberKey b.kpkPub) := by unfold kyberKey normKyberKey; simp [b.kpkPub.toList_length]
    have hof_le (x : BitVec 32) : Spec.ofLe32 (x.extractLsb' 0 8) (x.extractLsb' 8 8) (x.extractLsb' 16 8) (x.extractLsb' 24 8) = x := AtomSep.Pure.word32OfBytesLE_leBytes32 x
    have hread_le32 (x : BitVec 32) : Spec.readU32LE (le32 x) = some x := congrArg some (hof_le x)
    have hsplit_id (x : BitVec 32) (rest : List (BitVec 8)) : Spec.splitId (le32 x ++ rest) = some (x, rest) := by
      unfold le32 Spec.splitId; simp only [List.cons_append, List.nil_append, hof_le x]
    have hsplit_sig (x : BitVec 32) (key : List (BitVec 8)) (sig : List.Vector (BitVec 8) 64) :
        Spec.splitSigned (le32 x ++ key ++ sig.toList) = some (x, key, sig.toList) := by
      rw [List.append_assoc]; unfold Spec.splitSigned; rw [hsplit_id]
      have hlen : (key ++ sig.toList).length = key.length + 64 := by rw [List.length_append, sig.toList_length]
      simp only [show 64 ≤ (key ++ sig.toList).length by omega, ↓reduceIte, show (key ++ sig.toList).length - 64 = key.length by omega, List.take_left', List.drop_left']
    unfold parseBundleDir; dsimp only [bind, pure]
    simp only [hf1, hf2, hf3, hf4, hf5, hndjb, hnkyb, hread_le32, hsplit_sig, Option.bind_some]; unfold publicBundleOf
    rcases b.opk with _ | ⟨id, k⟩
    · simp
    · simp only [show (le32 id ++ djbKey k).isEmpty = false from rfl, Bool.false_eq_true, ↓reduceIte, hsplit_id, hndjb, Option.bind_some, Option.map]

/-! ## 3. `SessionDataBounded`, `SessionDataParts`, `RcsSeedInv`, & Clone Bounds -/

@[expose] def SessionDataBounded (sd : ProtoSessionData) : Prop :=
  SessionStructureCloneBounded sd ∧ amortizedSessionClonePhysCost sd ≤ 33554432 ∧
  amortizedSessionCloneSlotsCost sd ≤ 16384 ∧ sd.pqRatchetState.length ≤ 286196 ∧
  sd.localIdentityPublic.length ≤ 64 ∧ sd.remoteIdentityPublic.length ≤ 64 ∧
  sd.rootKey.length ≤ 64 ∧ sd.aliceBaseKey.length ≤ 64 ∧ sd.receiverChains.length ≤ 5 ∧
  (∀ ch ∈ sd.receiverChains,
    ch.senderRatchetKey.length ≤ 64 ∧ ch.senderRatchetKeyPrivate.length ≤ 64 ∧
    (∀ ck, ch.chainKey = some ck → ck.key.length ≤ 64) ∧ ch.messageKeys.length ≤ 2000 ∧
    ∀ mk ∈ ch.messageKeys, mk.cipherKey = [] ∧ mk.macKey = [] ∧ mk.iv = [] ∧ mk.seed.length ≤ 64) ∧
  (∀ ch, sd.senderChain = some ch →
    ch.senderRatchetKey.length ≤ 64 ∧ ch.senderRatchetKeyPrivate.length ≤ 64 ∧
    (∀ ck, ch.chainKey = some ck → ck.key.length ≤ 64) ∧ ch.messageKeys = []) ∧
  (∀ p, sd.pendingPreKey = some p → p.baseKey.length ≤ 64) ∧
  (∀ k, sd.pendingKyberPreKey = some k → k.ciphertext.length ≤ 2048)

@[expose] def RcsSeedInv (cs : List ReceiverChain) : Prop :=
  cs.length ≤ 5 ∧ ∀ rc ∈ cs, rc.messageKeys.length ≤ 2000 ∧ ∀ mk ∈ rc.messageKeys, mk.seed.length = 32

theorem chainsOk_of_rcsSeedInv {rs : RatchetState} (h : RcsSeedInv rs.receiverChains) : ChainsOk rs :=
  fun rc hrc => ⟨(h.2 rc hrc).1, fun k hk hnil => by have h32 := (h.2 rc hrc).2 k hk; rw [hnil] at h32; simp at h32⟩

@[expose] def SessionDataParts (sd : ProtoSessionData) : Prop :=
  sd.localIdentityPublic.length = 33 ∧ sd.remoteIdentityPublic.length = 33 ∧
  sd.rootKey.length = 32 ∧ sd.aliceBaseKey.length = 33 ∧ sd.pqRatchetState.length ≤ 286196 ∧
  (∀ sc, sd.senderChain = some sc →
    (sc.senderRatchetKey.length = 0 ∨ sc.senderRatchetKey.length = 33) ∧
    (sc.senderRatchetKeyPrivate.length = 0 ∨ sc.senderRatchetKeyPrivate.length = 32) ∧
    (∀ ck, sc.chainKey = some ck → ck.key.length = 32) ∧ sc.messageKeys = []) ∧
  (∃ rcs : List ReceiverChain, sd.receiverChains = rcs.map ProtoChainData.ofReceiverChain ∧ RcsSeedInv rcs) ∧
  (∀ p, sd.pendingPreKey = some p → p.baseKey.length = 33) ∧
  (∀ k, sd.pendingKyberPreKey = some k → k.ciphertext.length = 1569)

private theorem mkSlice_clone_bounds :
    ∀ (mks : List MessageKeyGenerator), (∀ mk ∈ mks, mk.seed.length = 32) →
      (∀ pm ∈ mks.map ProtoMessageKeyData.ofGenerator, ProtoMessageKeyCloneBounded pm) ∧
      amortizedMkSliceClonePhys (mks.map ProtoMessageKeyData.ofGenerator) = 2048 * mks.length ∧
      amortizedMkSliceCloneSlots (mks.map ProtoMessageKeyData.ofGenerator) = mks.length
  | [], _ => ⟨(fun _ h => nomatch h), rfl, rfl⟩
  | mk :: rest, hlen => by
    have h32 := hlen mk (List.mem_cons_self ..)
    obtain ⟨ih_b, ih_p, ih_s⟩ := mkSlice_clone_bounds rest fun x hx => hlen x (List.mem_cons_of_mem _ hx)
    have h32_p : amortizedVecClonePhys mk.seed = 2048 := by unfold amortizedVecClonePhys; rw [h32]; decide
    have h32_s : amortizedVecCloneSlots mk.seed = 1 := by unfold amortizedVecCloneSlots; rw [h32]; decide
    exact ⟨fun pm hpm => by
        rw [List.map_cons, List.mem_cons] at hpm
        exact hpm.elim (fun e => by subst e; unfold ProtoMessageKeyCloneBounded ProtoMessageKeyData.ofGenerator MAX_MALLOC_REQ; dsimp only; rw [h32]; decide) (ih_b pm),
      by simp only [List.map_cons, amortizedMkSliceClonePhys, amortizedMkClonePhys, ProtoMessageKeyData.ofGenerator, show amortizedVecClonePhys [] = 0 from rfl, h32_p, ih_p, List.length_cons]; omega,
      by simp only [List.map_cons, amortizedMkSliceCloneSlots, amortizedMkCloneSlots, ProtoMessageKeyData.ofGenerator, show amortizedVecCloneSlots [] = 0 from rfl, h32_s, ih_s, List.length_cons]; omega⟩

private theorem recvChains_clone_bounds :
    ∀ (rcs : List ReceiverChain),
      (∀ rc ∈ rcs, rc.messageKeys.length ≤ 2000 ∧ ∀ mk ∈ rc.messageKeys, mk.seed.length = 32) →
      (∀ ch ∈ rcs.map ProtoChainData.ofReceiverChain, ProtoChainCloneBounded ch) ∧
      amortizedChainSliceClonePhys (rcs.map ProtoChainData.ofReceiverChain) ≤ 5650608 * rcs.length ∧
      amortizedChainSliceCloneSlots (rcs.map ProtoChainData.ofReceiverChain) ≤ 2192 * rcs.length
  | [], _ => ⟨(fun _ h => nomatch h), Nat.zero_le _, Nat.zero_le _⟩
  | rc :: rest, hinv => by
    obtain ⟨hmk_len, hmk_seed⟩ := hinv rc (List.mem_cons_self ..)
    obtain ⟨ih_b, ih_p, ih_s⟩ := recvChains_clone_bounds rest fun x hx => hinv x (List.mem_cons_of_mem _ hx)
    obtain ⟨hmb, hmp, hms⟩ := mkSlice_clone_bounds rc.messageKeys hmk_seed
    have hsrk_len : rc.senderRatchetKey.serialize.length = 33 := by simp [PublicKey.serialize]
    have hm32 : mallocPhysCost 32 = 132608 := by decide
    have hm33 : mallocPhysCost 33 = 132656 := by decide
    have hv_sl (bs : List (BitVec 8)) : vecU8CloneSlotsCost bs ≤ 64 := by unfold vecU8CloneSlotsCost; split <;> [exact Nat.zero_le _; exact mallocSlotsCost_le_const _]
    have hcb : ProtoChainCloneBounded (.ofReceiverChain rc) := by
      unfold ProtoChainCloneBounded ProtoChainData.ofReceiverChain; dsimp only
      refine ⟨by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; simp, ?_, by rw [List.length_map]; unfold MAX_MALLOC_REQ; omega, hmb⟩
      cases rc.chainKey with
      | none => trivial
      | some ck => dsimp only [Option.map, ProtoChainKeyData.ofChainKey]; rw [show (keyToBytes32 ck.key).length = 32 by simp [keyToBytes32]]; unfold MAX_MALLOC_REQ; decide
    have hcp : amortizedProtoChainClonePhys (.ofReceiverChain rc) ≤ 5650608 := by
      unfold amortizedProtoChainClonePhys ProtoChainData.ofReceiverChain; dsimp only
      have : vecU8ClonePhysCost rc.senderRatchetKey.serialize = 132656 := by unfold vecU8ClonePhysCost; rw [hsrk_len]; simp [hm33]
      have : vecU8ClonePhysCost [] = 0 := rfl
      have : optChainKeyClonePhysCost (rc.chainKey.map .ofChainKey) ≤ 132608 := by
        cases rc.chainKey with
        | none => exact Nat.zero_le _
        | some ck => dsimp only [Option.map, optChainKeyClonePhysCost, ProtoChainKeyData.ofChainKey]; unfold vecU8ClonePhysCost; rw [show (keyToBytes32 ck.key).length = 32 by simp [keyToBytes32]]; simp [hm32]
      have : amortizedVecMkClonePhys (rc.messageKeys.map .ofGenerator) ≤ 5385344 := by
        unfold amortizedVecMkClonePhys; rw [List.length_map, hmp]; split <;> [exact Nat.zero_le _; (have := mallocPhysCost_le_linear (104 * rc.messageKeys.length); omega)]
      omega
    have hcs : amortizedProtoChainCloneSlots (.ofReceiverChain rc) ≤ 2192 := by
      unfold amortizedProtoChainCloneSlots ProtoChainData.ofReceiverChain; dsimp only
      have : optChainKeyCloneSlotsCost (rc.chainKey.map .ofChainKey) ≤ 64 := by cases rc.chainKey <;> [exact Nat.zero_le _; exact hv_sl _]
      have : amortizedVecMkCloneSlots (rc.messageKeys.map .ofGenerator) ≤ 2064 := by
        unfold amortizedVecMkCloneSlots; rw [List.length_map, hms]; split <;> [exact Nat.zero_le _; (have := mallocSlotsCost_le_const (104 * rc.messageKeys.length); omega)]
      have := hv_sl rc.senderRatchetKey.serialize; have : vecU8CloneSlotsCost [] = 0 := rfl; omega
    exact ⟨fun ch hch => by rw [List.map_cons, List.mem_cons] at hch; exact hch.elim (· ▸ hcb) (ih_b ch),
      by simp only [List.map_cons, amortizedChainSliceClonePhys, List.length_cons]; omega,
      by simp only [List.map_cons, amortizedChainSliceCloneSlots, List.length_cons]; omega⟩

theorem sessionDataBounded_of_parts {sd : ProtoSessionData} (hp : SessionDataParts sd) : SessionDataBounded sd := by
  rcases hp with ⟨hloc, hrem, hrk, habk, hpq, hsc_p, ⟨rcs, hrcs_eq, hrcs_len, hrcs_inv⟩, hpp_p, hpk_p⟩
  have hm32 : mallocPhysCost 32 = 132608 := by decide
  have hm33 : mallocPhysCost 33 = 132656 := by decide
  have hm1569 : mallocPhysCost 1569 = 206384 := by decide
  have hv_sl (bs : List (BitVec 8)) : vecU8CloneSlotsCost bs ≤ 64 := by unfold vecU8CloneSlotsCost; split <;> [exact Nat.zero_le _; exact mallocSlotsCost_le_const _]
  obtain ⟨hrc_b, hrc_p, hrc_s⟩ := recvChains_clone_bounds rcs hrcs_inv
  have hsc : (match sd.senderChain with | none => True | some ch => ProtoChainCloneBounded ch) ∧
      amortizedOptChainClonePhys sd.senderChain ≤ 397872 ∧ amortizedOptChainCloneSlots sd.senderChain ≤ 192 := by
    cases hsc0 : sd.senderChain with
    | none => exact ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
    | some sc =>
      obtain ⟨hs1, hs2, hsck, hsmk⟩ := hsc_p sc hsc0
      have : vecU8ClonePhysCost sc.senderRatchetKey ≤ 132656 := by unfold vecU8ClonePhysCost; rcases hs1 with h0 | h33 <;> [(rw [h0]; decide); (rw [h33]; simp [hm33])]
      have : vecU8ClonePhysCost sc.senderRatchetKeyPrivate ≤ 132608 := by unfold vecU8ClonePhysCost; rcases hs2 with h0 | h32 <;> [(rw [h0]; decide); (rw [h32]; simp [hm32])]
      have hp3 : optChainKeyClonePhysCost sc.chainKey ≤ 132608 ∧ (match sc.chainKey with | none => True | some ck => ck.key.length ≤ MAX_MALLOC_REQ) ∧ optChainKeyCloneSlotsCost sc.chainKey ≤ 64 := by
        cases hck : sc.chainKey with
        | none => exact ⟨Nat.zero_le _, trivial, Nat.zero_le _⟩
        | some ck =>
          have hk32 := hsck ck hck
          exact ⟨by dsimp only [optChainKeyClonePhysCost]; unfold vecU8ClonePhysCost; rw [hk32]; simp [hm32], by dsimp only; rw [hk32]; unfold MAX_MALLOC_REQ; decide, hv_sl ck.key⟩
      have := hv_sl sc.senderRatchetKey; have := hv_sl sc.senderRatchetKeyPrivate
      refine ⟨⟨by unfold MAX_MALLOC_REQ; rcases hs1 with h | h <;> omega, by unfold MAX_MALLOC_REQ; rcases hs2 with h | h <;> omega,
        hp3.2.1, by rw [hsmk]; simp, (fun _ h => by rw [hsmk] at h; cases h)⟩,
        by dsimp only [amortizedOptChainClonePhys, amortizedProtoChainClonePhys, amortizedVecMkClonePhys]; rw [hsmk]; simp; omega,
        by dsimp only [amortizedOptChainCloneSlots, amortizedProtoChainCloneSlots, amortizedVecMkCloneSlots]; rw [hsmk]; simp; have := hp3.2.2; omega⟩
  have hppk : (match sd.pendingPreKey with | none => True | some p => p.baseKey.length ≤ MAX_MALLOC_REQ) ∧
      optPendingPreKeyClonePhysCost sd.pendingPreKey ≤ 132656 ∧ optPendingPreKeyCloneSlotsCost sd.pendingPreKey ≤ 64 := by
    cases hp0 : sd.pendingPreKey with
    | none => exact ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
    | some p => have hl := hpp_p p hp0; exact ⟨by unfold MAX_MALLOC_REQ; omega, by dsimp only [optPendingPreKeyClonePhysCost]; unfold vecU8ClonePhysCost; rw [hl]; simp [hm33], hv_sl _⟩
  have hpkpk : (match sd.pendingKyberPreKey with | none => True | some p => p.ciphertext.length ≤ MAX_MALLOC_REQ) ∧
      optPendingKyberClonePhysCost sd.pendingKyberPreKey ≤ 206384 ∧ optPendingKyberCloneSlotsCost sd.pendingKyberPreKey ≤ 64 := by
    cases hk0 : sd.pendingKyberPreKey with
    | none => exact ⟨trivial, Nat.zero_le _, Nat.zero_le _⟩
    | some k => have hl := hpk_p k hk0; exact ⟨by unfold MAX_MALLOC_REQ; omega, by dsimp only [optPendingKyberClonePhysCost]; unfold vecU8ClonePhysCost; rw [hl]; simp [hm1569], hv_sl _⟩
  refine ⟨⟨by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; omega,
    hsc.1, by rw [hrcs_eq, List.length_map]; unfold MAX_MALLOC_REQ; omega, by rw [hrcs_eq]; exact hrc_b, hppk.1, hpkpk.1,
    by unfold MAX_MALLOC_REQ; omega, by unfold MAX_MALLOC_REQ; omega⟩,
    ?_, ?_, hpq, by omega, by omega, by omega, by omega, by rw [hrcs_eq, List.length_map]; exact hrcs_len, ?_, ?_,
    fun p hp0 => by have := hpp_p p hp0; omega, fun k hk0 => by have := hpk_p k hk0; omega⟩
  · unfold amortizedSessionClonePhysCost
    have : vecU8ClonePhysCost sd.localIdentityPublic = 132656 := by unfold vecU8ClonePhysCost; rw [hloc]; simp [hm33]
    have : vecU8ClonePhysCost sd.remoteIdentityPublic = 132656 := by unfold vecU8ClonePhysCost; rw [hrem]; simp [hm33]
    have : vecU8ClonePhysCost sd.rootKey = 132608 := by unfold vecU8ClonePhysCost; rw [hrk]; simp [hm32]
    have : vecU8ClonePhysCost sd.aliceBaseKey = 132656 := by unfold vecU8ClonePhysCost; rw [habk]; simp [hm33]
    have : vecU8ClonePhysCost sd.pqRatchetState ≤ 1367540 := by unfold vecU8ClonePhysCost; split <;> [exact Nat.zero_le _; (have := mallocPhysCost_le_linear sd.pqRatchetState.length; omega)]
    have : amortizedVecChainClonePhys sd.receiverChains ≤ 29334904 := by rw [hrcs_eq]; unfold amortizedVecChainClonePhys; rw [List.length_map]; split <;> [exact Nat.zero_le _; (have := mallocPhysCost_le_linear (104 * rcs.length); omega)]
    have := hsc.2.1; have := hppk.2.1; have := hpkpk.2.1; omega
  · unfold amortizedSessionCloneSlotsCost
    have : amortizedVecChainCloneSlots sd.receiverChains ≤ 11024 := by rw [hrcs_eq]; unfold amortizedVecChainCloneSlots; rw [List.length_map]; split <;> [exact Nat.zero_le _; (have := mallocSlotsCost_le_const (104 * rcs.length); omega)]
    have := hv_sl sd.localIdentityPublic; have := hv_sl sd.remoteIdentityPublic; have := hv_sl sd.rootKey
    have := hv_sl sd.aliceBaseKey; have := hv_sl sd.pqRatchetState; have := hsc.2.2; have := hppk.2.2; have := hpkpk.2.2; omega
  · intro ch hch; rw [hrcs_eq, List.mem_map] at hch; rcases hch with ⟨rc, hrc, rfl⟩
    obtain ⟨hml, hms⟩ := hrcs_inv rc hrc; dsimp only [ProtoChainData.ofReceiverChain]
    have hsrk : rc.senderRatchetKey.serialize.length = 33 := by simp [PublicKey.serialize]
    refine ⟨by omega, by simp, fun ck hck => ?_, by rw [List.length_map]; exact hml, fun mk hmk => ?_⟩
    · cases hrc_ck : rc.chainKey with
      | none => simp [hrc_ck] at hck
      | some rck =>
        rw [hrc_ck] at hck; injection hck with hck'; subst hck'; dsimp only [ProtoChainKeyData.ofChainKey]
        have : (keyToBytes32 rck.key).length = 32 := by simp [keyToBytes32]
        omega
    · rw [List.mem_map] at hmk; rcases hmk with ⟨g, hg, rfl⟩; have := hms g hg; exact ⟨rfl, rfl, rfl, by dsimp only [ProtoMessageKeyData.ofGenerator]; omega⟩
  · intro ch hch; obtain ⟨hs1, hs2, hsck, hsmk⟩ := hsc_p ch hch
    exact ⟨by rcases hs1 with h | h <;> omega, by rcases hs2 with h | h <;> omega, fun ck hck => by have := hsck ck hck; omega, hsmk⟩

private theorem mem_drop_imp_mem {α : Type} : ∀ (n : Nat) (l : List α) (y : α), y ∈ l.drop n → y ∈ l
  | 0, _, _, h => h
  | _ + 1, [], _, h => by cases h
  | n + 1, _ :: xs, y, h => List.mem_cons_of_mem _ (mem_drop_imp_mem n xs y h)

private theorem evalDhRatchetStep_mem {pops : CliProtocolModelOps} {rs rs1 : RatchetState}
    {theirEk : PublicKey} {tape : List (BitVec 8)} {ck : ChainKey}
    (hstep : HandshakeTryDecrypt0.evalDhRatchetStep pops rs theirEk tape = some (rs1, ck))
    (hevict : pops.dhRatchetEvict = true := by rfl) :
    rs1.receiverChains.length ≤ 5 ∧ ∀ rc ∈ rs1.receiverChains, rc ∈ rs.receiverChains ∨ rc.messageKeys = [] := by
  unfold HandshakeTryDecrypt0.evalDhRatchetStep at hstep
  rw [hevict] at hstep; simp only [↓reduceIte] at hstep
  rcases hsc : rs.senderChain with _ | oldSc
  · rw [hsc] at hstep; cases hstep
  · rw [hsc] at hstep; dsimp only at hstep
    rcases hc1 : pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with _ | ⟨rk1Bs, recvCk⟩
    · rw [hc1] at hstep; cases hstep
    · rw [hc1] at hstep; dsimp only at hstep; rw [dite_eq_iff] at hstep
      rcases hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
      · rcases hc2 : pops.createChainEval rk1Bs theirEk _ with _ | ⟨rk2Bs, sendCk⟩
        · rw [hc2] at hstep; cases hstep
        · rw [hc2] at hstep; dsimp only at hstep; injection hstep with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; dsimp only
          refine ⟨by rw [List.length_drop]; omega, fun rc hrc => ?_⟩
          have hm := mem_drop_imp_mem _ _ rc hrc; rw [List.mem_append, List.mem_singleton] at hm
          exact hm.elim Or.inl fun he => Or.inr (by rw [he])
      · cases hstep

theorem chainsOk_of_hsEvalDhRatchetStep {pops : CliProtocolModelOps} {rs rs1 : RatchetState}
    {theirEk : PublicKey} {tape : List (BitVec 8)} {ck : ChainKey} (hok : ChainsOk rs)
    (hstep : HandshakeTryDecrypt0.evalDhRatchetStep pops rs theirEk tape = some (rs1, ck))
    (hevict : pops.dhRatchetEvict = true := by rfl) :
    rs1.receiverChains.length ≤ 5 ∧ ChainsOk rs1 := by
  obtain ⟨hl, hm⟩ := evalDhRatchetStep_mem hstep hevict
  exact ⟨hl, fun rc hrc => (hm rc hrc).elim (hok rc) fun he => ⟨by simp [he], (fun _ h => by rw [he] at h; cases h)⟩⟩

private theorem rcsSeedInv_of_evalDhRatchetStep {pops : CliProtocolModelOps} {rs rs1 : RatchetState}
    {theirEk : PublicKey} {tape : List (BitVec 8)} {ck : ChainKey} (hinv : RcsSeedInv rs.receiverChains)
    (hstep : HandshakeTryDecrypt0.evalDhRatchetStep pops rs theirEk tape = some (rs1, ck))
    (hevict : pops.dhRatchetEvict = true := by rfl) :
    RcsSeedInv rs1.receiverChains := by
  obtain ⟨hl, hm⟩ := evalDhRatchetStep_mem hstep hevict
  exact ⟨hl, fun rc hrc => (hm rc hrc).elim (hinv.2 rc) fun he => ⟨by simp [he], (fun _ h => by rw [he] at h; cases h)⟩⟩

theorem chainsOk_of_ratEvalDhRatchetStep {pops : CliProtocolModelOps} {rs rs1 : RatchetState}
    {theirEk : PublicKey} {tape : List (BitVec 8)} {ck : ChainKey} (hok : ChainsOk rs)
    (hstep : RatchetDefs.evalDhRatchetStep pops rs theirEk tape = some (rs1, ck))
    (hevict : pops.dhRatchetEvict = true := by rfl) :
    rs1.receiverChains.length ≤ 5 ∧ ChainsOk rs1 :=
  chainsOk_of_hsEvalDhRatchetStep hok hstep hevict

private theorem mem_set_or {α : Type} : ∀ (l : List α) (i : Nat) (v y : α), y ∈ l.set i v → y = v ∨ y ∈ l
  | [], _, _, _, h => by simp at h
  | _ :: xs, 0, v, y, h => (List.mem_cons.mp h).elim (Or.inl ·) fun hy => Or.inr (List.mem_cons_of_mem _ hy)
  | x :: xs, i + 1, v, y, h =>
    (List.mem_cons.mp h).elim (fun hy => Or.inr (hy ▸ List.mem_cons_self ..)) fun hy =>
      (mem_set_or xs i v y hy).elim Or.inl fun hm => Or.inr (List.mem_cons_of_mem x hm)

private theorem length_eraseIdx_le {α : Type} : ∀ (l : List α) (i : Nat), (l.eraseIdx i).length ≤ l.length
  | [], _ => le_refl 0
  | _ :: xs, 0 => Nat.le_succ xs.length
  | _ :: xs, i + 1 => Nat.succ_le_succ (length_eraseIdx_le xs i)

private theorem mem_of_mem_eraseIdx {α : Type} : ∀ (l : List α) (i : Nat) (y : α), y ∈ l.eraseIdx i → y ∈ l
  | [], _, _, h => h
  | _ :: _, 0, _, h => List.mem_cons_of_mem _ h
  | x :: xs, i + 1, y, h => (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self ..) fun hm => List.mem_cons_of_mem x (mem_of_mem_eraseIdx xs i y hm)

private theorem mem_of_mem_dropLast {α : Type} : ∀ (l : List α) (y : α), y ∈ l.dropLast → y ∈ l
  | [], _, h => h
  | [_], _, h => by simp at h
  | x :: _ :: xs, y, h => (List.mem_cons.mp h).elim (fun e => e ▸ List.mem_cons_self ..) fun hm => List.mem_cons_of_mem x (mem_of_mem_dropLast (_ :: xs) y hm)

private theorem mut_exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s = match Mut.exec m s with | (.ok a, s') => Mut.exec (f a) s' | (.error e, s') => (.error e, s') := by
  cases h : m s with
  | mk r s' =>
    cases r <;> simp [Mut.exec, h, bind, ExceptT.bind, ExceptT.mk, StateT.bind, ExceptT.bindCont, StateT.run, ExceptT.run]
    rfl

private theorem mut_exec_pure {σ α : Type} (a : α) (s : σ) : Mut.exec (pure a : Mut σ α) s = (.ok a, s) := rfl
private theorem mut_exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) : Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl
private theorem mut_exec_get {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
private theorem mut_exec_set {σ : Type} (s' s : σ) : Mut.exec (set s' : Mut σ Unit) s = (.ok (), s') := rfl
private theorem mut_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) : Mut.exec (liftE r : Mut σ α) s = (r, s) := by cases r <;> rfl

private theorem advanceChain_rcsInv (F : ShaCompress) (their : PublicKey) (counter : BitVec 32) :
    ∀ (fuel : Nat) (ck ck' : ChainKey) (r r' : RatchetState), RcsSeedInv r.receiverChains →
      Mut.exec (RatchetState.advanceChain F their counter fuel ck) r = (.ok ck', r') → RcsSeedInv r'.receiverChains
  | 0, _, _, _, _, hr, h => by unfold RatchetState.advanceChain at h; simp only [mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨-, rfl⟩; exact hr
  | fuel + 1, ck, ck', r, r', hr, h => by
    unfold RatchetState.advanceChain at h
    by_cases hlt : ck.index < counter
    · simp only [hlt, ↓reduceIte, mut_exec_bind] at h
      rcases hs : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r with ⟨_ | u, r1⟩
      · rw [hs] at h; cases h
      · rw [hs] at h; dsimp only at h
        have hr1 : RcsSeedInv r1.receiverChains := by
          unfold RatchetState.storeSkippedKey at hs; simp only [mut_exec_bind, mut_exec_get] at hs
          rcases hidx : r.findReceiverChainIndex their with _ | idx
          · simp [hidx, mut_exec_throw] at hs
          · simp only [hidx] at hs; rcases hc : r.receiverChains[idx]? with _ | c
            · simp [hc, mut_exec_throw] at hs
            · simp only [hc, mut_exec_set, Prod.mk.injEq] at hs; rcases hs with ⟨-, rfl⟩
              have hc_ok := hr.2 c (List.mem_of_getElem? hc)
              have hk_seed : (ck.messageKeys F).seed.length = 32 := length_hmacWith F (keyToBytes32 ck.key) [messageKeySeed]
              refine ⟨by rw [List.length_set]; exact hr.1, fun rc hmem => ?_⟩
              rcases mem_set_or r.receiverChains idx _ rc hmem with rfl | hmem0
              · dsimp only; set keys1 := ck.messageKeys F :: c.messageKeys
                have hk1_elem : ∀ mk ∈ keys1, mk.seed.length = 32 := fun mk hmk => (List.mem_cons.mp hmk).elim (fun e => e ▸ hk_seed) (hc_ok.2 mk)
                have hm_max : maxMessageKeys = 2000 := rfl
                by_cases hgt : maxMessageKeys < keys1.length
                · simp only [hgt, ↓reduceIte]; exact ⟨by rw [List.length_dropLast]; simp only [keys1, List.length_cons] at hgt ⊢; omega, fun mk hmk => hk1_elem mk (mem_of_mem_dropLast keys1 mk hmk)⟩
                · simp only [hgt, ↓reduceIte]; exact ⟨by omega, hk1_elem⟩
              · exact hr.2 rc hmem0
        rcases hn : ck.nextChainKey F with _ | ck1
        · simp [hn, mut_exec_liftE] at h
        · simp only [hn, mut_exec_liftE] at h; exact advanceChain_rcsInv F their counter fuel ck1 ck' r1 r' hr1 h
    · simp only [hlt, ↓reduceIte, mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨-, rfl⟩; exact hr

private theorem consumeMessageKey_preserves_rcsSeedInv {F : ShaCompress} {their : PublicKey}
    {ck : ChainKey} {counter : BitVec 32} {msgType : MessageType} {r r' : RatchetState} {mkg : MessageKeyGenerator}
    (hr : RcsSeedInv r.receiverChains)
    (h : RatchetState.consumeMessageKey F their ck counter msgType r = (.ok mkg, r')) :
    RcsSeedInv r'.receiverChains := by
  change Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r = (.ok mkg, r') at h
  unfold RatchetState.consumeMessageKey at h
  by_cases hlt : counter < ck.index
  · simp only [hlt, ↓reduceIte, mut_exec_bind] at h
    rcases htk : Mut.exec (RatchetState.takeSkippedKey their counter) r with ⟨_ | (_ | k), r1⟩
    · rw [htk] at h; cases h
    · rw [htk] at h; simp [mut_exec_throw] at h
    · rw [htk] at h; simp only [mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨-, rfl⟩
      unfold RatchetState.takeSkippedKey at htk; simp only [mut_exec_bind, mut_exec_get] at htk
      rcases hidx : r.findReceiverChainIndex their with _ | idx
      · simp only [hidx, mut_exec_pure, Prod.mk.injEq] at htk; rcases htk with ⟨-, rfl⟩; exact hr
      · simp only [hidx] at htk; rcases hc : r.receiverChains[idx]? with _ | c
        · simp [hc, mut_exec_throw] at htk
        · simp only [hc] at htk; rcases hpos : c.messageKeys.findIdx? (fun mk => mk.counter == counter) with _ | pos
          · simp only [hpos, mut_exec_pure, Prod.mk.injEq] at htk; rcases htk with ⟨-, rfl⟩; exact hr
          · simp only [hpos] at htk; rcases hk : c.messageKeys[pos]? with _ | key
            · simp [hk, mut_exec_throw] at htk
            · simp only [hk, mut_exec_bind, mut_exec_set, mut_exec_pure, Prod.mk.injEq] at htk
              rcases htk with ⟨-, rfl⟩; have hc_ok := hr.2 c (List.mem_of_getElem? hc)
              refine ⟨by rw [List.length_set]; exact hr.1, fun rc hmem => ?_⟩
              rcases mem_set_or r.receiverChains idx _ rc hmem with rfl | hmem0
              · exact ⟨Nat.le_trans (length_eraseIdx_le c.messageKeys pos) hc_ok.1, fun mk hmk => hc_ok.2 mk (mem_of_mem_eraseIdx c.messageKeys pos mk hmk)⟩
              · exact hr.2 rc hmem0
  · simp only [hlt, ↓reduceIte, mut_exec_bind, mut_exec_get] at h
    split_ifs at h with hjump
    · simp [mut_exec_throw] at h
    · simp only [mut_exec_bind] at h
      rcases hadv : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) r with ⟨_ | ck1, r1⟩
      · rw [hadv] at h; cases h
      · rw [hadv] at h; dsimp only at h
        have hr1 := advanceChain_rcsInv F their counter (counter - ck.index).toNat ck ck1 r r1 hr hadv
        rcases hn : ck1.nextChainKey F with _ | ck2
        · simp [hn, mut_exec_liftE] at h
        · simp only [hn, mut_exec_liftE] at h
          rcases hset : Mut.exec (RatchetState.setReceiverChainKey their ck2) r1 with ⟨_ | u, r2⟩
          · rw [hset] at h; cases h
          · rw [hset] at h; simp only [mut_exec_pure, Prod.mk.injEq] at h; rcases h with ⟨-, rfl⟩
            unfold RatchetState.setReceiverChainKey at hset; simp only [mut_exec_bind, mut_exec_get] at hset
            rcases hidx : r1.findReceiverChainIndex their with _ | idx
            · simp [hidx, mut_exec_throw] at hset
            · simp only [hidx] at hset; rcases hc : r1.receiverChains[idx]? with _ | c
              · simp [hc, mut_exec_throw] at hset
              · simp only [hc, mut_exec_set, Prod.mk.injEq] at hset; rcases hset with ⟨-, rfl⟩
                have hc_ok := hr1.2 c (List.mem_of_getElem? hc)
                exact ⟨by rw [List.length_set]; exact hr1.1, fun rc hmem => (mem_set_or r1.receiverChains idx _ rc hmem).elim (fun e => by rw [e]; exact hc_ok) (hr1.2 rc)⟩

theorem sessionDataParts_reachPqFor {W : PEParams} {aA aB : Address} {me : LocalIdentity}
    {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g₀) (hsess : g₀.session = g.session) :
    SessionDataParts (.ofSession (pqSessionOf x g)) := by
  rw [show ProtoSessionData.ofSession (pqSessionOf x g) = ProtoSessionData.ofSession (pqSessionOf x g₀) by unfold ProtoSessionData.ofSession pqSessionOf; rw [hsess]]
  have inv := reachPqFor_invCli hR; have hpq := reachPqFor_pqLength_le_286196 hR
  obtain ⟨rem, hrem⟩ := inv.remoteIdentity_some
  refine ⟨inv.localIdentity_len,
    by dsimp only [ProtoSessionData.ofSession, pqSessionOf]; rw [hrem]; exact inv.remoteIdentity_len rem hrem,
    inv.rootKey_len, inv.aliceBaseKey_len, hpq, fun sc hsc => ?_,
    ⟨g₀.session.receiverChains, rfl, ⟨inv.receiverChains_len, fun rc hrc => ⟨(inv.receiverChains_inv rc hrc).2.2.1, (inv.receiverChains_inv rc hrc).2.2.2⟩⟩⟩,
    fun p hp0 => ?_, fun k hk0 => ?_⟩
  · dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hsc
    cases hsc0 : g₀.session.senderChain with
    | none => simp [hsc0] at hsc
    | some msc =>
      rw [hsc0] at hsc; injection hsc with hsc'; subst hsc'
      obtain ⟨hl1, hl2, hl3⟩ := inv.senderChain_inv msc hsc0
      refine ⟨Or.inr hl1, Or.inr hl2, fun ck hck => ?_, rfl⟩; injection hck with hck'; subst hck'; exact hl3
  · dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hp0
    split_ifs at hp0
    · injection hp0 with hp0'; subst hp0'; exact inv.pending_baseKey_len
    · cases hp0
  · dsimp only [ProtoSessionData.ofSession, pqSessionOf] at hk0
    split_ifs at hk0
    · cases hky : x.kyber with
      | none => simp [hky] at hk0
      | some ky => rw [hky] at hk0; injection hk0 with hk0'; subst hk0'; exact inv.kyber_ciphertext_len ky hky
    · cases hk0

theorem reachPqFor_encodeRecord_le_1209331_of_eq {W : PEParams} {aA aB : Address}
    {me : LocalIdentity} {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g₀) (hsess : g₀.session = g.session) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ 1209331 := by
  rw [show encodeRecordUnderExtras (fun _ => x) g = encodeRecordUnderExtras (fun _ => x) g₀ by unfold encodeRecordUnderExtras; rw [hsess]]
  exact reachPqFor_encodeRecordX_length_le_1209331 hR

theorem reachPqFor_session_clone_bounds {W : PEParams} {aA aB : Address} {me : LocalIdentity}
    {x : RecordExtras} {g₀ g : GhostState (List (BitVec 8))}
    (hR : ReachablePqxdhSessionFor W aA aB me x g₀) (hsess : g₀.session = g.session) :
    let sd := ProtoSessionData.ofSession (pqSessionOf x g)
    SessionStructureCloneBounded sd ∧ amortizedSessionClonePhysCost sd ≤ 33554432 ∧
    amortizedSessionCloneSlotsCost sd ≤ 16384 ∧ sd.pqRatchetState.length ≤ 286196 ∧
    sd.localIdentityPublic.length = 33 ∧ sd.remoteIdentityPublic.length = 33 ∧
    ¬ sd.remoteIdentityPublic.isEmpty ∧ sd.receiverChains.length ≤ 5 ∧
    (∀ ch ∈ sd.receiverChains, ch.messageKeys.length ≤ 2000) ∧
    x.pending.timestamp = 0#64 ∧ x.localRegistrationId = me.regId ∧
    x.aliceBaseKey.length = 33 ∧ x.pending.baseKey.serialize = x.aliceBaseKey ∧
    (∀ k, x.kyber = some k → k.ciphertext.length = 1569) := by
  dsimp only
  have hp := sessionDataParts_reachPqFor hR hsess
  have hb := sessionDataBounded_of_parts hp
  have inv := reachPqFor_invCli hR
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hp.1, hp.2.1,
    fun he => by rw [List.isEmpty_iff] at he; have h33 := hp.2.1; rw [he] at h33; simp at h33,
    hb.2.2.2.2.2.2.2.2.1, fun ch hch => (hb.2.2.2.2.2.2.2.2.2.1 ch hch).2.2.2.1,
    inv.pending_timestamp_eq, inv.localRegistrationId_eq, inv.aliceBaseKey_len,
    inv.pending_baseKey_serialize, inv.kyber_ciphertext_len⟩

theorem sessionDataParts_bobInit (W : PEParams) (P : CryptoGames.Party) (me : LocalIdentity)
    (m : PreKeyMessageFields) (ourIk : IdentityKey) (ourSpk : KeyPair) (rk ck pqrKey : BitVec 256) :
    let st0 := initializeRecipientSession (pqxdhSpqrSession W) ourIk ⟨⟨m.idPub⟩⟩ ourSpk rk ck pqrKey
    let bobSd := ProtoSessionData.ofSession (pqSessionOf (responderRecordExtras me m) ⟨P, st0, 1, [1]⟩)
    SessionDataParts bobSd ∧ TopStateTight W.C.F W.Q.K bobSd.pqRatchetState := by
  intro st0 bobSd
  have htight : TopStateTight W.C.F W.Q.K st0.pqRatchetState := topStateTight_init W.C.F W.Q.K .b2a pqrKey
  refine ⟨⟨by simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0, initializeRecipientSession, CryptoGames.LibsignalSession.SessionState.new, CryptoGames.LibsignalSession.SessionState.setSenderChain, IdentityKey.serialize, PublicKey.serialize],
    by simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0, initializeRecipientSession, CryptoGames.LibsignalSession.SessionState.new, CryptoGames.LibsignalSession.SessionState.setSenderChain, IdentityKey.serialize, PublicKey.serialize],
    by simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0, initializeRecipientSession, CryptoGames.LibsignalSession.SessionState.new, CryptoGames.LibsignalSession.SessionState.setSenderChain, keyToBytes32],
    by change (PublicKey.serialize ⟨m.baseKey⟩).length = 33; simp [PublicKey.serialize],
    topStateTight_length_le W.C.F W.Q.K htight, fun sc hsc => ?_,
    ⟨[], rfl, ⟨Nat.zero_le 5, (fun _ h => nomatch h)⟩⟩,
    (fun _ hp0 => by simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0, initializeRecipientSession, CryptoGames.LibsignalSession.SessionState.new, CryptoGames.LibsignalSession.SessionState.setSenderChain] at hp0),
    (fun _ hk0 => by simp [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0, initializeRecipientSession, CryptoGames.LibsignalSession.SessionState.new, CryptoGames.LibsignalSession.SessionState.setSenderChain] at hk0)⟩, htight⟩
  dsimp only [bobSd, ProtoSessionData.ofSession, pqSessionOf, st0, initializeRecipientSession,
    CryptoGames.LibsignalSession.SessionState.new, CryptoGames.LibsignalSession.SessionState.setSenderChain, Option.map] at hsc
  injection hsc with hsc'; subst hsc'; dsimp only [ProtoChainData.ofSenderChain]
  refine ⟨Or.inr (by simp [PublicKey.serialize]), Or.inr ourSpk.privateKey.bytes.toList_length, fun ck' hck => ?_, rfl⟩
  injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32]

theorem sessionDataBounded_initBuildSessionState (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair) (sendRk : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (pqState ctBs : List (BitVec 8)) (localRegId : BitVec 32)
    (hrk : sendRk.length = 32) (hpq : pqState.length ≤ 286196) (hct : ctBs.length = 1568) :
    SessionDataBounded (initBuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk pqState ctBs localRegId) := by
  refine sessionDataBounded_of_parts ⟨by simp [initBuildSessionState, IdentityKey.serialize, PublicKey.serialize],
    by simp [initBuildSessionState, IdentityKey.serialize, PublicKey.serialize], hrk,
    by simp [initBuildSessionState, PublicKey.serialize], hpq, ?_, ?_, ?_, ?_⟩
  · intro sc hsc; dsimp only [initBuildSessionState] at hsc; injection hsc with hsc'; subst hsc'
    refine ⟨Or.inr (by simp [PublicKey.serialize]), Or.inr sendKp.privateKey.bytes.toList_length, fun ck hck => ?_, rfl⟩
    injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32]
  · refine ⟨[⟨bundle.signedPreKeyPublic, some recvCk, []⟩], rfl, ⟨by simp, fun rc hrc => ?_⟩⟩
    rw [List.mem_singleton] at hrc; subst hrc; exact ⟨Nat.zero_le _, (fun _ h => nomatch h)⟩
  · intro p hp0; dsimp only [initBuildSessionState] at hp0; injection hp0 with hp0'; subst hp0'; simp [PublicKey.serialize]
  · intro k hk0; dsimp only [initBuildSessionState] at hk0; injection hk0 with hk0'; subst hk0'; simp [hct]

theorem sessionDataParts_applyOtrProto {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))}
    (hp : SessionDataParts sd) (hpq : otr.pqrState.length ≤ 286196) : SessionDataParts (applyOtrProto otr sd) := by
  rcases hp with ⟨hloc, hrem, hrk, habk, _, hsc, hrcs, hpp, hpk⟩
  refine ⟨hloc, hrem, hrk, habk, hpq, fun sc hsc' => ?_, hrcs, hpp, hpk⟩
  dsimp only [applyOtrProto] at hsc'; injection hsc' with hsc''; subst hsc''
  cases h0 : sd.senderChain with
  | none =>
    dsimp only [applyOtrChain]
    refine ⟨Or.inl rfl, Or.inl rfl, fun ck hck => ?_, rfl⟩; injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32]
  | some oldCh =>
    obtain ⟨hs1, hs2, _, hmk⟩ := hsc oldCh h0; dsimp only [applyOtrChain]
    refine ⟨hs1, hs2, fun ck hck => ?_, hmk⟩; injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32]

private theorem applyTrProto_clear_parts {F : ShaCompress} {K : MlKem}
    {sd : ProtoSessionData} {tr : TripleRatchet (List (BitVec 8))} {rs1 rs2 : RatchetState}
    {ck : ChainKey} {sm : SignalMessage} {msgType : MessageType} {mkg : MessageKeyGenerator} {spqrOut salt}
    (hp : SessionDataParts sd) (hrs1_inv : RcsSeedInv rs1.receiverChains) (htight0 : TopStateTight F K tr.pqrState)
    (hmk : RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1 = (.ok mkg, rs2))
    (hrv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet = .ok spqrOut)
    (hsalt : recvKeyToSalt? spqrOut.key = some salt) :
    SessionDataParts { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd with pendingPreKey := none, pendingKyberPreKey := none } := by
  have hrs2_inv := consumeMessageKey_preserves_rcsSeedInv hrs1_inv hmk
  have hrv_m : (spqrV1 F K).recv tr.pqrState sm.pqRatchet = .ok (spqrOut.state, salt) := by
    unfold spqrV1 CryptoVerification.LibsignalSpqrV1.spqrV1Assembled toSpqrModel; dsimp only; rw [hrv]; dsimp only; rw [hsalt]
  have hpq2 := topStateTight_length_le F K (topStateTight_recv F K htight0 hrv_m)
  refine ⟨hp.1, hp.2.1, by simp [applyTrProto, keyToBytes32], hp.2.2.2.1, hpq2,
    fun sc hsc => ?_, ⟨rs2.receiverChains, rfl, hrs2_inv⟩, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  dsimp only [applyTrProto] at hsc
  cases hsc0 : rs2.senderChain with
  | none => simp [hsc0] at hsc
  | some msc =>
    rw [hsc0] at hsc; injection hsc with hsc'; subst hsc'; dsimp only [ProtoChainData.ofSenderChain]
    refine ⟨Or.inr (by simp [PublicKey.serialize]), Or.inr msc.ratchetKey.privateKey.bytes.toList_length, fun ck' hck => ?_, rfl⟩
    injection hck with hck'; subst hck'; simp [ProtoChainKeyData.ofChainKey, keyToBytes32]

private theorem evalTryDecrypt_tail_parts {α : Type} {F : ShaCompress} {K : MlKem}
    {verifyMacFn : ShaCompress → SignalMessage → Option (List (BitVec 8)) → IdentityKey → IdentityKey → BitVec 256 → Bool}
    {sd sd_base sd'' : ProtoSessionData} {tr : TripleRatchet (List (BitVec 8))} {rs1 : RatchetState}
    {ck : ChainKey} {sm : SignalMessage} {msgType : MessageType}
    {sName rName : List (BitVec 8)} {sDev32 rDev32 : BitVec 32} {res : α} {wrap : List (BitVec 8) → ProtoSessionData → α}
    (hp : SessionDataParts sd) (hrs1_inv : RcsSeedInv rs1.receiverChains) (htight0 : TopStateTight F K tr.pqrState)
    (hafter : ∀ tr', applyTrProto tr' sd_base = applyTrProto tr' sd) (hwrap : ∀ pt' s', wrap pt' s' = res → s' = sd'')
    (hev : (let (mkRes, rs2) := RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1
      match mkRes with
      | .error .panic => HrmSpecs.HrmEval.panic | .error _ => .err
      | .ok mkg =>
        match recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with
        | .error (.panic _) => .panic | .error (.err _) => .err
        | .ok spqrOut =>
          match recvKeyToSalt? spqrOut.key with
          | none => .panic | some salt =>
            let mks := ExtDepsProtocol3.evalMkgGenerateKeys F (.seed mkg) salt
            let serAddrs := ExtDepsProtocolLayout.serializeProtocolAddresses uuidTryParse sName sDev32 rName rDev32
            if !verifyMacFn F sm serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
            else match CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec
                (CryptoVerification.LibsignalAesCbc.bytesToKey (keyToBytes32 mks.cipherKey))
                (CryptoGames.CBC.bytesToBlock (CryptoGames.CBC.blockToBytesLE mks.iv)) sm.ciphertext with
              | none => .err
              | some pt' => .ok (wrap pt' { applyTrProto { tr with ratchet := rs2, pqrState := spqrOut.state } sd_base with
                  pendingPreKey := none, pendingKyberPreKey := none })) = .ok res) :
    SessionDataParts sd'' := by
  dsimp only at hev
  rcases hmk : RatchetState.consumeMessageKey F sm.senderRatchetKey ck sm.counter msgType rs1 with ⟨e_mk | mkg, rs2⟩
  · rw [hmk] at hev; cases e_mk <;> cases hev
  · rw [hmk] at hev; dsimp only at hev
    rcases hrv : recv (spqrDeps F K) (spqrHkdfWith F) tr.pqrState sm.pqRatchet with e_rv | spqrOut
    · rw [hrv] at hev; cases e_rv <;> cases hev
    · rw [hrv] at hev; dsimp only at hev
      rcases hsalt : recvKeyToSalt? spqrOut.key with _ | salt
      · rw [hsalt] at hev; cases hev
      · rw [hsalt] at hev; dsimp only at hev; split_ifs at hev
        rcases hdec : CryptoGames.LibsignalSession.aesCbcDecrypt CryptoGames.AES256.aes256Dec _ _ sm.ciphertext with _ | pt'
        · rw [hdec] at hev; cases hev
        · rw [hdec] at hev; injection hev with h'
          rw [← hwrap pt' _ h', hafter]; exact applyTrProto_clear_parts hp hrs1_inv htight0 hmk hrv hsalt

theorem sessionDataParts_hsTryDecrypt {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sd sd'' : ProtoSessionData} {sm : SignalMessage} {msgType : MessageType}
    {sName rName : List (BitVec 8)} {sDev32 rDev32 : BitVec 32} {tape pt : List (BitVec 8)}
    (hp : SessionDataParts sd)
    (htr_inv : ∀ selfS tr, pops.trExtract sd selfS = .ok tr → RcsSeedInv tr.ratchet.receiverChains ∧ TopStateTight F K tr.pqrState)
    (hafter : ∀ tr, applyTrProto tr (pops.trSessionAfter sd) = applyTrProto tr sd)
    (hcmk : pops.consumeMkEval = RatchetState.consumeMessageKey)
    (hev : HandshakeTryDecrypt0.evalTryDecryptWithState F K pops sd sm msgType sName sDev32 rName rDev32 tape = .ok (pt, sd''))
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    SessionDataParts sd'' := by
  unfold HandshakeTryDecrypt0.evalTryDecryptWithState at hev; rw [hcmk, hcommit] at hev; simp only [↓reduceIte] at hev
  rcases htr : pops.trExtract sd (HandshakeTryDecrypt0.evalIsSelfSend sd rName sName) with _ | tr
  · rw [htr] at hev; cases hev
  · rw [htr] at hev; dsimp only at hev; obtain ⟨hr_inv0, htight0⟩ := htr_inv _ tr htr
    rcases hf : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with _ | (_ | ck0)
    · rw [hf] at hev; cases hev
    · rw [hf] at hev; dsimp only at hev
      rcases hs : HandshakeTryDecrypt0.evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape with _ | ⟨rs1, ck⟩
      · rw [hs] at hev; cases hev
      · rw [hs] at hev; exact evalTryDecrypt_tail_parts (wrap := fun p s => (p, s)) hp (rcsSeedInv_of_evalDhRatchetStep hr_inv0 hs hevict) htight0 hafter (fun _ _ h => (Prod.mk.inj h).2) hev
    · rw [hf] at hev; exact evalTryDecrypt_tail_parts (wrap := fun p s => (p, s)) hp hr_inv0 htight0 hafter (fun _ _ h => (Prod.mk.inj h).2) hev

theorem sessionDataParts_ratTryDecrypt {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sd sd'' : ProtoSessionData} {sm : SignalMessage} {remIk : IdentityKey}
    {sName rName : List (BitVec 8)} {sDev rDev : BitVec 8} {tape pt : List (BitVec 8)}
    (hp : SessionDataParts sd)
    (htr_inv : ∀ selfS tr, pops.trExtract sd selfS = .ok tr → RcsSeedInv tr.ratchet.receiverChains ∧ TopStateTight F K tr.pqrState)
    (hcmk : pops.consumeMkEval = RatchetState.consumeMessageKey)
    (hev : RatchetDefs.evalTryDecryptWithState F K pops sd sm sName sDev rName rDev tape = .ok (pt, sd'', remIk))
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl) :
    SessionDataParts sd'' := by
  unfold RatchetDefs.evalTryDecryptWithState at hev; rw [hcmk, hcommit] at hev; simp only [↓reduceIte] at hev
  rcases htr : pops.trExtract sd _ with _ | tr
  · rw [htr] at hev; cases hev
  · rw [htr] at hev; dsimp only at hev; obtain ⟨hr_inv0, htight0⟩ := htr_inv _ tr htr
    rcases hf : (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with _ | (_ | ck0)
    · rw [hf] at hev; cases hev
    · rw [hf] at hev; dsimp only at hev
      rcases hs : RatchetDefs.evalDhRatchetStep pops tr.ratchet sm.senderRatchetKey tape with _ | ⟨rs1, ck⟩
      · rw [hs] at hev; cases hev
      · rw [hs] at hev; exact evalTryDecrypt_tail_parts (wrap := fun p s => (p, s, tr.remoteIdentityKey)) hp (rcsSeedInv_of_evalDhRatchetStep hr_inv0 hs hevict) htight0 (fun _ => rfl) (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1) hev
    · rw [hf] at hev; exact evalTryDecrypt_tail_parts (wrap := fun p s => (p, s, tr.remoteIdentityKey)) hp hr_inv0 htight0 (fun _ => rfl) (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).1) hev

end LibsignalBinary.Proofs.Cli.MainBridge3

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Computational.SynPqxdh.CommonWitness
public import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Defs
public import BugInjection.Proofs.Computational.SynPqxdh.Sha256Fast
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionRecord1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a1
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5

/-!
# Image-Free Computational Witness for `Natural/Bug01` (`natural-01-pqxdh-pqr-chain-key-alias`)

Proves that running `init` on `(synStA0, synBundleB, synTInit)` under `natBug01Hops` (which uses
`natBug01DeriveKeys` aliasing `pqrKey := ck` and sets `allowSampleNttExcuse := False`) satisfies
`cliExecPre` and produces a serialized `sessions/<peer>` file strictly distinct from the clean
`pqInitModel` outcome (separated via `sessDec_encodeRecordStructure` + `spqrV1Init_a2b_ak_slice`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Witness

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64 (FsState FS_SAFE_MAX_FILESIZE normalizePath)
open Arm64.Process (bytesOfString initFsState)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.HKDF (hkdf bytesToKey32)
open CryptoGames.RFC7748 (x25519Ref x25519PubFromSecretRef)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair MessageKeyGenerator PublicKey ReceiverChain
  SenderChain SessionState currentVersion initializeInitiatorSession rootCreateChain
)
open CryptoGames.LibsignalSessionApi (PendingKyberPreKey PendingPreKey)
open CryptoVerification.LibsignalProtoCodec (encodeKey)
open CryptoVerification.LibsignalSpqrV1 (
  Direction libsignalChainParams libsignalSpqrParams spqrV1Init spqrV1Init_eq
)
open CryptoVerification.E2E (
  bytesField encChainKey encMessageKey encPendingKyberX encPendingPreKeyX encReceiverChain
  encSenderChain encStateUnderExtras encodeRecordUnderExtras initiateInput initiateKemCoins
  initiateState initiatorRecordExtras int32FieldX keyPairOf lenField modelPrims msgField ofU8
  optUint32FieldX pqxdhSpqrSession toU8 u8Vec uint32Field uint64FieldX vecU8
)
open CryptoVerification.SignalSession (
  Cmd Inputs PqParty PublicBundle bundleDir cliProcessInputs filesOf fsView
  observe partyAddress pqInitInputs pqInitModel pqxdhExpectedOutcome publicBundleOf
  realCrypto realPEParams realPqxdhPrims sessionFile stdioPaths
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  topStateTight_init topStateTight_length_le
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen_bounds u32Proto3FieldLen i32Proto3FieldLen u64Proto3FieldLen bytesProto3FieldLen
  optU32FieldLen nestedMsgFieldLen
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen (
  protoChainKeyEncodedLen optChainKeyFieldLen protoMessageKeyListEncodedLen protoChainEncodedLen
  optChainFieldLen protoChainListEncodedLen protoPendingPreKeyEncodedLen
  optPendingPreKeyFieldLen protoPendingKyberEncodedLen optPendingKyberFieldLen
  sessionStructureEncodedLen
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeProto3U32 encodeProto3I32 encodeProto3U64 encodeProto3Bytes encodeOptU32 encodeDelimited
  encodeChainKey encodeOptChainKey encodeMessageKey encodeMessageKeyList encodeChainRaw
  encodeOptChain encodeChainList encodePendingPreKey encodeOptPendingPreKey encodePendingKyber
  encodeOptPendingKyber encodeSessionStructure encodePrevSessions encodeRecordStructure
  encodeDelimited_length
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (FILE_CAP encodeSessionStructure_length)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a1 (
  SessionDataDeserBounded sessDec_encodeRecordStructure
)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (pqxdhInfoBytes)
open LibsignalBinary.Proofs.Cli.Coins (coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PreKeyBundleData addressTextBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrInitialStateRes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (dirUpsert)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  handshakeInitDom handshakeInitEval initBuildSecrets initBuildSessionState
  initKemCoins initKeyPairFromRaw32 initSpqrParams
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (spqr_encodeVarint_eq)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  addrOfParty encodeDirFor pqInitInputsFRawFor pqInitInputsFor_partyAddress
  pqInitModelFor_eq pqInputsFor pqxdhExpectedOutcomeFor_partyAddress
  pqxdhPartyInSpecDomainFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.MainBridge1 (
  FlatTwoTierFiles filesOf_eq_of_flat flatTwoTierFiles_append isFileQueryPathB_iff
  revLookup revLookup_append
)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  bundleFilesFlat_publicBundle flatTwoTierFiles_encodeDirFor flatTwoTierFiles_pqInputsFor
  normalizePath_encodeDir_paths validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  bundleAllValidRead_pqInitFor bundleDataOfFields dirValidRead_pqInputsFor
  publicBundleOf_withinCap_and_parse readBundleData?_eq_some_of_parse_publicBundleFor
  sessionDataBounded_initBuildSessionState
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_peer_session_fsView_for evalLoadSession_pqInputsFor
  ext_dirValidRead_nil storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput cmdIsSend cmdToCallVal
  concreteHrmModelOps defaultHrmModelOps sessDeserBounded_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliProtocolOps cliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open BugInjection.Proofs.Computational.SynPqxdh.CommonWitness (
  synBundleB synBundleB_signaturesVerify synDh1Lit synDh1_eq synDh2Lit synDh2_eq
  synDh3Lit synDh3_eq synEkAPriv synKB synKyberCt0Vec synKyberE0Vec synKyberPkVec
  synKyberPk_encaps_terminates synKyberSs0Vec synKyber_encaps_eq synMeA synMeB
  synSecretsCleanLit synSpkPriv synStA0 synStA0_in_domain synTInit synTInit_coinsA
  synTInit_ekASk synTInit_kemCoins synX spqrV1Init_a2b_ak_slice
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Defs (
  natBug01DeriveKeys natBug01DeriveKeys_lengths
)
open BugInjection.Proofs.Computational.SynPqxdh.Sha256Fast (hkdfFast hkdfFast_eq)

/-! ## 1. Mutated Model Ops & Concrete `init` Witness Inputs -/

/-- `CliProtocolModelOps` for `Natural/Bug01`: replaces `deriveKeys` with `natBug01DeriveKeys`,
disables `SampleNTT` excuses, `verify_mac`, and `spqr::recv`. -/
@[expose] noncomputable def natBug01ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    deriveKeys := natBug01DeriveKeys realCrypto.F
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := False
    allowSetSessionState := False
    allowConsumeMk := False
    bobPre := fun _ _ _ _ _ _ _ => False
    spqrRecvTerminates := fun _ _ => False }

/-- Closed HRM stack bound for `Natural/Bug01` (`rfl`-equal to clean `hrmStackMax`). -/
@[expose] noncomputable def natBug01HrmStack : Nat :=
  hrmStackMax natBug01ProtocolOps cliStoresSpqrOps

/-- `CliHrmModelOps` for `Natural/Bug01`. -/
@[expose] noncomputable def natBug01Hops : CliHrmModelOps :=
  defaultHrmModelOps natBug01ProtocolOps cliStoresSpqrOps natBug01HrmStack

/-- Concrete `init` witness `Inputs` (`synStA0` initiating with `synBundleB` on tape `synTInit`). -/
@[expose] noncomputable def natBug01InitInp : Inputs :=
  pqInitInputs realPEParams synStA0 synBundleB synTInit

/-- Initial filesystem state for `natBug01InitInp`. -/
@[expose] noncomputable def natBug01InitFs0 : FsState :=
  initFsState (cliProcessInputs natBug01InitInp)

/-- Witness CLI command (`init <party B> bundle`). -/
@[expose] def natBug01InitCmd : Cmd :=
  Cmd.init (partyAddress .B) bundleDir

theorem natBug01InitInp_argv : natBug01InitInp.argv = natBug01InitCmd.argv := rfl

/-! ## 2. Ground Cryptographic Separation & Non-Zero DH Certificates -/

private theorem synDh1_ne_zero : (synDh1Lit == List.replicate 32 0#8) = false := by rfl_kernel
private theorem synDh2_ne_zero : (synDh2Lit == List.replicate 32 0#8) = false := by rfl_kernel
private theorem synDh3_ne_zero : (synDh3Lit == List.replicate 32 0#8) = false := by rfl_kernel

private theorem natBug01_pqr_ne_clean_fast :
    (((hkdfFast none synSecretsCleanLit pqxdhInfoBytes 64).drop 32).take 32 ==
      ((hkdfFast none synSecretsCleanLit pqxdhInfoBytes 96).drop 64).take 32) =
      false := by
  rfl_kernel

theorem natBug01_pqr_ne_clean :
    ((hkdf realCrypto.F none synSecretsCleanLit pqxdhInfoBytes 64).drop 32).take 32 ≠
      ((hkdf realCrypto.F none synSecretsCleanLit pqxdhInfoBytes 96).drop 64).take 32 := by
  rw [← hkdfFast_eq, ← hkdfFast_eq]
  exact ne_of_beq_false natBug01_pqr_ne_clean_fast

/-! ## 3. Canonical Record Encoding & Length Bounds for Fresh `init` Sessions -/

private theorem se_u32 (tag : Nat) (tb : BitVec 8) (ht : encodeKey tag .varint = [tb])
    (v : BitVec 32) : uint32Field tag v = encodeProto3U32 tb v := by
  unfold uint32Field encodeProto3U32; rw [ht, spqr_encodeVarint_eq]; rfl

private theorem se_i32 (tag : Nat) (tb : BitVec 8) (ht : encodeKey tag .varint = [tb])
    (v : BitVec 32) : int32FieldX tag v = encodeProto3I32 tb v := by
  unfold int32FieldX encodeProto3I32; rw [ht, spqr_encodeVarint_eq]; rfl

private theorem se_u64 (tag : Nat) (tb : BitVec 8) (ht : encodeKey tag .varint = [tb])
    (v : BitVec 64) : uint64FieldX tag v = encodeProto3U64 tb v := by
  unfold uint64FieldX encodeProto3U64; rw [ht, spqr_encodeVarint_eq]; rfl

private theorem se_optU32 (tag : Nat) (tb : BitVec 8) (ht : encodeKey tag .varint = [tb])
    (opt : Option (BitVec 32)) : optUint32FieldX tag opt = encodeOptU32 tb opt := by
  cases opt with
  | none => rfl
  | some v => dsimp only [optUint32FieldX, encodeOptU32]; rw [ht, spqr_encodeVarint_eq]

private theorem se_bytes (tag : Nat) (tb : BitVec 8)
    (ht : encodeKey tag .lengthDelimited = [tb]) (bs : List (BitVec 8)) :
    bytesField tag bs = encodeProto3Bytes tb bs := by
  cases bs <;> simp [bytesField, lenField, encodeProto3Bytes, ht, spqr_encodeVarint_eq]

private theorem se_delim (tag : Nat) (tb : BitVec 8)
    (ht : encodeKey tag .lengthDelimited = [tb]) (bs : List (BitVec 8)) :
    lenField tag bs = encodeDelimited tb bs := by
  simp [lenField, encodeDelimited, ht, spqr_encodeVarint_eq]

private theorem se_ck (ck : ChainKey) : encChainKey ck = encodeChainKey (.ofChainKey ck) := by
  unfold encChainKey encodeChainKey LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey
  rw [se_u32 1 0x08#8 rfl, se_bytes 2 0x12#8 rfl]

private theorem se_mk (mk : MessageKeyGenerator) :
    encMessageKey mk = encodeMessageKey (.ofGenerator mk) := by
  unfold encMessageKey encodeMessageKey
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoMessageKeyData.ofGenerator
  rw [se_u32 1 0x08#8 rfl, se_bytes 5 0x2a#8 rfl]; simp [encodeProto3Bytes]

private theorem se_mks : ∀ mks : List MessageKeyGenerator,
    (mks.map fun mk => lenField 4 (encMessageKey mk)).flatten =
      encodeMessageKeyList (mks.map .ofGenerator)
  | [] => rfl
  | mk :: mks => by
    dsimp only [List.map, List.flatten, encodeMessageKeyList]
    rw [se_mk, se_delim 4 0x22#8 rfl, se_mks mks]; rfl

private theorem se_sc (sc : Option SenderChain) :
    msgField 6 (sc.map encSenderChain) = encodeOptChain (sc.map .ofSenderChain) := by
  cases sc with
  | none => rfl
  | some c =>
    dsimp only [Option.map, msgField, encodeOptChain, encSenderChain, encodeChainRaw,
      LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData.ofSenderChain,
      encodeOptChainKey, encodeMessageKeyList]
    rw [se_delim 6 0x32#8 rfl, se_bytes 1 0x0a#8 rfl, se_bytes 2 0x12#8 rfl,
      se_delim 3 0x1a#8 rfl, se_ck]
    simp

private theorem se_rcs : ∀ rcs : List ReceiverChain,
    (rcs.map fun c => lenField 7 (encReceiverChain c)).flatten =
      encodeChainList (rcs.map .ofReceiverChain)
  | [] => rfl
  | c :: cs => by
    dsimp only [List.map, List.flatten, encodeChainList]
    rw [← se_rcs cs, se_delim 7 0x3a#8 rfl]; congr 2
    unfold encReceiverChain encodeChainRaw
      LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData.ofReceiverChain
    rw [se_bytes 1 0x0a#8 rfl, show encodeProto3Bytes 0x12#8 [] = [] from rfl,
      List.append_nil, ← se_mks]
    cases c.chainKey with
    | none => rfl
    | some ck =>
      dsimp only [Option.map, msgField, encodeOptChainKey]
      rw [se_delim 3 0x1a#8 rfl, se_ck]

private theorem se_ppk (p : PendingPreKey) :
    encPendingPreKeyX p = encodePendingPreKey (.ofModel p) := by
  unfold encPendingPreKeyX encodePendingPreKey
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingPreKeyData.ofModel
  rw [se_optU32 1 0x08#8 rfl, se_bytes 2 0x12#8 rfl, se_i32 3 0x18#8 rfl, se_u64 4 0x20#8 rfl]

private theorem se_pkb (p : PendingKyberPreKey) :
    encPendingKyberX p = encodePendingKyber (.ofModel p) := by
  unfold encPendingKyberX encodePendingKyber
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoPendingKyberData.ofModel
  rw [se_u32 1 0x08#8 rfl, se_bytes 2 0x12#8 rfl]

private theorem se_optPpk (b : Bool) (p : PendingPreKey) :
    msgField 9 (if b then some (encPendingPreKeyX p) else none) =
      encodeOptPendingPreKey ((if b then some p else none).map .ofModel) := by
  cases b with
  | false => rfl
  | true =>
    simp only [↓reduceIte, Option.map, msgField, encodeOptPendingPreKey]
    rw [se_delim 9 0x4a#8 rfl, se_ppk]

private theorem se_optPkb (b : Bool) (opt : Option PendingKyberPreKey) :
    msgField 14 (if b then opt.map encPendingKyberX else none) =
      encodeOptPendingKyber ((if b then opt else none).map .ofModel) := by
  cases b with
  | false => rfl
  | true =>
    cases opt with
    | none => rfl
    | some k =>
      simp only [↓reduceIte, Option.map, msgField, encodeOptPendingKyber]
      rw [se_delim 14 0x72#8 rfl, se_pkb]

private theorem encodeRecordStructure_nil_eq (x : CryptoVerification.E2E.RecordExtras)
    (g : GhostState (List (BitVec 8))) :
    encodeRecordStructure [] (some (.ofSession (pqSessionOf x g))) =
      encodeRecordUnderExtras (fun _ => x) g := by
  have hsess : encodeSessionStructure (.ofSession (pqSessionOf x g)) =
      encStateUnderExtras x g.session := by
    unfold encStateUnderExtras encodeSessionStructure ProtoSessionData.ofSession pqSessionOf
    dsimp only
    rw [se_u32 1 0x08#8 rfl, se_bytes 2 0x12#8 rfl, se_bytes 3 0x1a#8 rfl,
      se_bytes 4 0x22#8 rfl, se_u32 5 0x28#8 rfl, se_sc, se_rcs, se_optPpk,
      se_u32 10 0x50#8 rfl, se_u32 11 0x58#8 rfl, se_bytes 13 0x6a#8 rfl, se_optPkb,
      se_bytes 15 0x7a#8 rfl]
  unfold encodeRecordStructure encodePrevSessions encodeRecordUnderExtras msgField; dsimp only
  rw [List.append_nil, hsess, se_delim 1 0x0a#8 rfl]

private theorem initBuild_deser_and_len (ourIk : IdentityKey) (bundle : PreKeyBundleData)
    (basePub : PublicKey) (sendKp : KeyPair) (sendRk : List (BitVec 8))
    (recvCk sendCk : ChainKey) (pqState ctBs : List (BitVec 8)) (localRegId : BitVec 32)
    (hrk : sendRk.length = 32) (hpq : pqState.length ≤ 286196) (hct : ctBs.length = 1568) :
    let sd := initBuildSessionState ourIk bundle basePub sendKp sendRk recvCk sendCk pqState
      ctBs localRegId
    SessionDataDeserBounded sd ∧
    (encodeRecordStructure [] (some sd)).length ≤ FILE_CAP ∧
    (encodeRecordStructure [] (some sd)).length ≤ FS_SAFE_MAX_FILESIZE := by
  intro sd
  have hu : ∀ v : BitVec 32, u32Proto3FieldLen v ≤ 11 := fun v => by
    unfold u32Proto3FieldLen; have := (varintLen_bounds (v.zeroExtend 64)).2; split <;> omega
  have hi : ∀ v : BitVec 32, i32Proto3FieldLen v ≤ 11 := fun v => by
    unfold i32Proto3FieldLen; have := (varintLen_bounds (v.signExtend 64)).2; split <;> omega
  have hu64 : ∀ v : BitVec 64, u64Proto3FieldLen v ≤ 11 := fun v => by
    unfold u64Proto3FieldLen; have := (varintLen_bounds v).2; split <;> omega
  have ho : ∀ o : Option (BitVec 32), optU32FieldLen o ≤ 11 := fun o => by
    cases o with | none => exact Nat.zero_le _ | some v =>
      dsimp only [optU32FieldLen]; have := (varintLen_bounds (v.zeroExtend 64)).2; omega
  have hb : ∀ n : Nat, bytesProto3FieldLen n ≤ n + 11 := fun n => by
    unfold bytesProto3FieldLen; have := (varintLen_bounds (BitVec.ofNat 64 n)).2; split <;> omega
  have hn : ∀ n : Nat, nestedMsgFieldLen n ≤ n + 11 := fun n => by
    unfold nestedMsgFieldLen; have := (varintLen_bounds (BitVec.ofNat 64 n)).2; omega
  have hck : ∀ ck : ChainKey, optChainKeyFieldLen (some (.ofChainKey ck)) ≤ 70 := fun ck => by
    dsimp only [optChainKeyFieldLen, protoChainKeyEncodedLen,
      LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey]
    have := hn (u32Proto3FieldLen ck.index + bytesProto3FieldLen (keyToBytes32 ck.key).length)
    have := hu ck.index; have := hb (keyToBytes32 ck.key).length
    have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
    omega
  have hsc_len : optChainFieldLen sd.senderChain ≤ 170 := by
    dsimp only [sd, initBuildSessionState, optChainFieldLen, protoChainEncodedLen,
      protoMessageKeyListEncodedLen]
    have := hn (bytesProto3FieldLen sendKp.publicKey.serialize.length +
      bytesProto3FieldLen sendKp.privateKey.bytes.toList.length +
      optChainKeyFieldLen (some (.ofChainKey sendCk)) + 0)
    have := hb sendKp.publicKey.serialize.length
    have := hb sendKp.privateKey.bytes.toList.length
    have := hck sendCk
    have h1 : sendKp.publicKey.serialize.length = 33 := by simp [PublicKey.serialize]
    have h2 : sendKp.privateKey.bytes.toList.length = 32 := sendKp.privateKey.bytes.toList_length
    omega
  have hrc_len : protoChainListEncodedLen sd.receiverChains ≤ 140 := by
    dsimp only [sd, initBuildSessionState, protoChainListEncodedLen, protoChainEncodedLen,
      protoMessageKeyListEncodedLen]
    simp only [List.length_nil]
    have := hn (bytesProto3FieldLen bundle.signedPreKeyPublic.serialize.length +
      bytesProto3FieldLen 0 + optChainKeyFieldLen (some (.ofChainKey recvCk)) + 0)
    have := hb bundle.signedPreKeyPublic.serialize.length
    have := hb 0; have := hck recvCk
    have h1 : bundle.signedPreKeyPublic.serialize.length = 33 := by simp [PublicKey.serialize]
    omega
  have hpp_len : optPendingPreKeyFieldLen sd.pendingPreKey ≤ 100 := by
    dsimp only [sd, initBuildSessionState, optPendingPreKeyFieldLen, protoPendingPreKeyEncodedLen]
    have := hn (optU32FieldLen bundle.preKeyId + bytesProto3FieldLen basePub.serialize.length +
      i32Proto3FieldLen bundle.signedPreKeyId + u64Proto3FieldLen 0#64)
    have := ho bundle.preKeyId; have := hb basePub.serialize.length
    have := hi bundle.signedPreKeyId; have := hu64 0#64
    have h1 : basePub.serialize.length = 33 := by simp [PublicKey.serialize]
    omega
  have hpk_len : optPendingKyberFieldLen sd.pendingKyberPreKey ≤ 1620 := by
    dsimp only [sd, initBuildSessionState, optPendingKyberFieldLen, protoPendingKyberEncodedLen]
    have := hn (u32Proto3FieldLen bundle.kyberPreKeyId +
      bytesProto3FieldLen (8#8 :: ctBs).length)
    have := hu bundle.kyberPreKeyId; have := hb (8#8 :: ctBs).length
    simp only [List.length_cons, hct] at *; omega
  have hbody : (encodeSessionStructure sd).length ≤ 300000 := by
    rw [encodeSessionStructure_length]
    dsimp only [sessionStructureEncodedLen, sd, initBuildSessionState] at hsc_len hrc_len hpp_len hpk_len ⊢
    have := hu 4#32; have := hu bundle.registrationId; have := hu localRegId; have := hu 0#32
    have := hb ourIk.serialize.length; have := hb bundle.identityKey.serialize.length
    have := hb sendRk.length; have := hb basePub.serialize.length; have := hb pqState.length
    have h1 : ourIk.serialize.length = 33 := by simp [IdentityKey.serialize, PublicKey.serialize]
    have h2 : bundle.identityKey.serialize.length = 33 := by
      simp [IdentityKey.serialize, PublicKey.serialize]
    have h3 : basePub.serialize.length = 33 := by simp [PublicKey.serialize]
    omega
  have hrec : (encodeRecordStructure [] (some sd)).length ≤ 300020 := by
    unfold encodeRecordStructure encodePrevSessions
    rw [List.append_nil, encodeDelimited_length]
    have := hn (encodeSessionStructure sd).length
    omega
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by simp [sd, initBuildSessionState, IdentityKey.serialize, PublicKey.serialize],
      by simp [sd, initBuildSessionState, IdentityKey.serialize, PublicKey.serialize],
      by dsimp [sd, initBuildSessionState]; omega,
      by simp [sd, initBuildSessionState, PublicKey.serialize],
      by dsimp [sd, initBuildSessionState]; omega,
      fun p hp => by
        dsimp [sd, initBuildSessionState] at hp; injection hp with hp'; subst hp'
        simp [PublicKey.serialize],
      fun k hk => by
        dsimp [sd, initBuildSessionState] at hk; injection hk with hk'; subst hk'
        simp [hct],
      by simp [sd, initBuildSessionState], fun ch hch => ?_⟩
    rcases hch with hrc | hsc
    · dsimp [sd, initBuildSessionState] at hrc; rw [List.mem_singleton] at hrc; subst hrc
      refine ⟨by simp [PublicKey.serialize], by simp, fun ck hck => ?_, by simp, nofun⟩
      injection hck with hck'; subst hck'
      simp [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey, keyToBytes32]
    · dsimp [sd, initBuildSessionState] at hsc; injection hsc with hsc'; subst hsc'
      refine ⟨by simp [PublicKey.serialize], by simp [sendKp.privateKey.bytes.toList_length],
        fun ck hck => ?_, by simp, nofun⟩
      injection hck with hck'; subst hck'
      simp [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainKeyData.ofChainKey, keyToBytes32]
  · unfold FILE_CAP; omega
  · unfold FS_SAFE_MAX_FILESIZE; omega

/-! ## 4. Main `Natural/Bug01` Execution & Divergence Theorem -/

private theorem coinsDraw_take {tape : List (BitVec 8)} {len : Nat} (hle : len ≤ tape.length) :
    (coinsDraw tape len).1 = tape.take len := by
  unfold coinsDraw; dsimp only
  rw [Nat.min_eq_right hle, Nat.sub_self, List.replicate_zero, List.append_nil]

private theorem initKemCoins_synTInit :
    initKemCoins (synTInit.toList.drop 32) = (initiateKemCoins synTInit).toList := by
  rw [synTInit_kemCoins]; rfl_kernel

private theorem pqxdhSpqrInit_eq (k : BitVec 256) :
    (pqxdhSpqrSession realPEParams).init .a2b k =
      spqrV1Init realCrypto.F realPqxdhPrims.K .a2b k := rfl

private theorem spqrInit_a2b_false (pqrKey : List (BitVec 8)) (h32 : pqrKey.length = 32) :
    spqrInitialStateRes realCrypto.F realPqxdhPrims.K (initSpqrParams pqrKey false) =
      .ok ((pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 pqrKey)) := by
  have hpar : initSpqrParams pqrKey false = libsignalSpqrParams false .a2b (bytesToKey32 pqrKey) := by
    unfold initSpqrParams libsignalSpqrParams libsignalChainParams Direction.ofSpqrDirection
    simp [keyToBytes32_bytesToKey32 h32]
  rw [hpar]; unfold spqrInitialStateRes
  obtain ⟨st, hok, heq, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K .a2b (bytesToKey32 pqrKey)
  rw [hok]
  change Except.ok st = Except.ok (spqrV1Init realCrypto.F realPqxdhPrims.K .a2b (bytesToKey32 pqrKey))
  rw [heq]

private theorem filesOf_init_session (inp : Inputs)
    (hflat_inp : FlatTwoTierFiles inp.files)
    (idB : IdentityKey) (x : CryptoVerification.E2E.RecordExtras)
    (g : GhostState (List (BitVec 8))) :
    let st' : PqParty := { synStA0 with peerId := some idB, session := some (x, g) }
    filesOf (inp.files ++ encodeDirFor realPEParams (partyAddress .A) (partyAddress .B) st')
      (sessionFile (partyAddress .B)) = some (encodeRecordUnderExtras (fun _ => x) g) := by
  intro st'
  have hflat : FlatTwoTierFiles
      (inp.files ++ encodeDirFor realPEParams (partyAddress .A) (partyAddress .B) st') :=
    flatTwoTierFiles_append hflat_inp
      (flatTwoTierFiles_encodeDirFor realPEParams validAddressPair_partyAddress st')
  have hnorm_se : normalizePath (sessionFile (partyAddress .B)) =
      ["sessions", (partyAddress .B).text] :=
    (normalizePath_encodeDir_paths .B 0#32).2.2.2.2.2.1
  have hns : ["sessions", (partyAddress .B).text] ∉ stdioPaths.map normalizePath := fun hm =>
    (by decide : ∀ q ∈ stdioPaths.map normalizePath, q.head? ≠ some "sessions") _ hm rfl
  have hfq : LibsignalBinary.Proofs.Cli.MainBridge1.isFileQueryPathB
      ["sessions", (partyAddress .B).text] = true :=
    (isFileQueryPathB_iff _).mpr ⟨by simp, fun _ _ he => by simp at he,
      fun _ he => by injection he with h1 _; revert h1; decide⟩
  rw [filesOf_eq_of_flat hflat, hnorm_se]
  simp only [hns, ↓reduceIte, hfq, revLookup_append]
  have hrev : revLookup (encodeDirFor realPEParams (partyAddress .A) (partyAddress .B) st')
      ["sessions", (partyAddress .B).text] = some (encodeRecordUnderExtras (fun _ => x) g) := by
    dsimp only [encodeDirFor, st', synStA0, addrOfParty, CryptoGames.Party.other]
    simp only [List.map_nil, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
      revLookup, hnorm_se, ↓reduceIte]
  rw [hrev]; rfl

private theorem defaultHrmModelOps_initDom (pops : CliProtocolModelOps)
    (sops : LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.CliStoresSpqrOps) (h : Nat) :
    (defaultHrmModelOps pops sops h).initDom =
      handshakeInitDom realCrypto.F realPqxdhPrims.K pops sops := rfl

private theorem defaultHrmModelOps_initEval (pops : CliProtocolModelOps)
    (sops : LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr.CliStoresSpqrOps) (h : Nat) :
    (defaultHrmModelOps pops sops h).initEval =
      handshakeInitEval realCrypto.F realPqxdhPrims.K pops sops := rfl

private theorem cliRunDom_init_of (hops : CliHrmModelOps)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (dir : List (BitVec 8))
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (b : LibsignalBinary.Proofs.Cli.ExtDepsTypes.PreKeyBundleData)
    (inp tape : List (BitVec 8))
    (hdvr : LibsignalBinary.Proofs.Cli.StoresDefs.DirValidRead entries [] []
      LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes)
    (hown : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? entries [] = some (lName, lDev))
    (hball : LibsignalBinary.Proofs.Cli.MainRunDefs.BundleAllValidRead entries dir)
    (hbd : LibsignalBinary.Proofs.Cli.MainRunDefs.readBundleData? entries dir rDev = some b)
    (hdom : hops.initDom entries rName rDev lName lDev [] [] [] b tape) :
    cliRunDom hops entries (.init rName rDev dir) {} inp tape := by
  unfold cliRunDom
  refine ⟨hdvr, ?_⟩
  dsimp only
  rw [hown]
  exact ⟨hball, fun b' hb' => by rw [hbd] at hb'; exact Option.some.inj hb' ▸ hdom⟩

private theorem cliRunEval_init_eq (hops : CliHrmModelOps)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (dir : List (BitVec 8))
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (b : LibsignalBinary.Proofs.Cli.ExtDepsTypes.PreKeyBundleData)
    (inp tape : List (BitVec 8))
    (cOwn cPeers cSess : List (List (BitVec 8) × List (BitVec 8)))
    (hown : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? entries [] = some (lName, lDev))
    (hbd : LibsignalBinary.Proofs.Cli.MainRunDefs.readBundleData? entries dir rDev = some b)
    (hev : hops.initEval entries rName rDev lName lDev [] [] [] b tape = .ok (cOwn, cPeers, cSess)) :
    cliRunEval hops entries (.init rName rDev dir) {} inp tape =
      .ok ({ identityOwn := cOwn, identityPeers := cPeers, sessions := cSess }, []) := by
  unfold cliRunEval
  dsimp only
  rw [hown]; dsimp only
  rw [hbd]; dsimp only
  rw [hev]

private theorem initBuildSessionState_eq_ofSession
    (idA baseKp : KeyPair) (sendRk : List (BitVec 8)) (recvCk sendCk : ChainKey)
    (pq : List (BitVec 8)) (hsendRk32 : sendRk.length = 32) :
    let bd := bundleDataOfFields synBundleB (BitVec.ofNat 8 (partyAddress .B).device)
    let x_out := initiatorRecordExtras synMeA synBundleB baseKp.publicKey synKyberCt0Vec
    let s := (((SessionState.new currentVersion ⟨idA.publicKey⟩ ⟨⟨synBundleB.idPub⟩⟩
        (bytesToKey32 sendRk) pq).addReceiverChain ⟨synBundleB.spkPub⟩ recvCk).setSenderChain
        baseKp sendCk).setUnacknowledgedPreKeyMessage
    initBuildSessionState ⟨idA.publicKey⟩ bd baseKp.publicKey baseKp sendRk recvCk sendCk pq
        synKyberCt0Vec.toList synMeA.regId =
      .ofSession (pqSessionOf x_out ⟨.A, s, 0, [0]⟩) := by
  dsimp only [initBuildSessionState, ProtoSessionData.ofSession, pqSessionOf,
    initiatorRecordExtras, SessionState.new, SessionState.addReceiverChain,
    SessionState.setSenderChain, SessionState.setUnacknowledgedPreKeyMessage,
    bundleDataOfFields]
  rw [keyToBytes32_bytesToKey32 hsendRk32]; rfl

private theorem initiateKeys_of (P : SignalPqxdh.Primitives) (inp : SignalPqxdh.InitiateKeysInput)
    (ekAPk ss ct dh1 dh2 dh3 : List UInt8)
    (htr : inp.trustedPeer = true)
    (hsv1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB) inp.bundle.spkSig = true)
    (hsv2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB) inp.bundle.pqspkSig = true)
    (hkem : P.kemEncaps inp.bundle.pqspkB inp.kemCoins = some (ss, ct))
    (hdh1 : P.x25519 inp.ikASk inp.bundle.spkB = dh1)
    (hdh2 : P.x25519 inp.ekASk inp.bundle.ikB = dh2)
    (hdh3 : P.x25519 inp.ekASk inp.bundle.spkB = dh3)
    (hek : P.x25519Base inp.ekASk = ekAPk)
    (hopk : inp.bundle.opkB? = none)
    (hne1 : dh1 ≠ List.replicate 32 0)
    (hne2 : dh2 ≠ List.replicate 32 0)
    (hne3 : dh3 ≠ List.replicate 32 0) :
    SignalPqxdh.Model.initiateKeys P inp =
      some (P.hkdfDerive96 (SignalPqxdh.buildSecrets dh1 dh2 dh3 none ss),
        { ikAPk := inp.ikAPk, ekAPk := ekAPk, spkId := inp.bundle.spkId,
          opkId? := none, pqspkId := inp.bundle.pqspkId, kemCt := ct }) := by
  dsimp only [List.replicate] at hne1 hne2 hne3
  simp [SignalPqxdh.Model.initiateKeys, htr, hsv1, hsv2, hkem, hdh1, hdh2, hdh3, hek, hopk,
    hne1, hne2, hne3, SignalPqxdh.dhOptNonZero, guard, bind, pure]

private theorem initializeInitiatorSession_of (C : CryptoGames.LibsignalSession.Crypto)
    (spqr : CryptoGames.LibsignalSession.Spqr (List (BitVec 8)) (List (BitVec 8)))
    (ourIk theirIk : IdentityKey) (theirSpk : PublicKey)
    (rk ck pqr coins : BitVec 256) (sendKp : KeyPair) (sendRk : BitVec 256) (sendCk : ChainKey)
    (hgen : KeyPair.generate C coins = sendKp)
    (hcc : rootCreateChain C rk theirSpk sendKp.privateKey = .ok (sendRk, sendCk)) :
    initializeInitiatorSession C spqr ourIk theirIk theirSpk rk ck pqr coins =
      .ok (((SessionState.new currentVersion ourIk theirIk sendRk (spqr.init .a2b pqr)).addReceiverChain
        theirSpk ⟨ck, 0⟩).setSenderChain sendKp sendCk) := by
  unfold initializeInitiatorSession
  dsimp only [bind, Except.bind, Pure.pure, Except.pure]
  rw [hgen, hcc]

private theorem initiateState_of_keys {X W P me b t dk hdr st}
    (hK : SignalPqxdh.Model.initiateKeys (modelPrims X W) (initiateInput W me b t) = some (dk, hdr))
    (hS : initializeInitiatorSession W.C (pqxdhSpqrSession W)
        ⟨(keyPairOf W.C me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
        (bytesToKey32 (ofU8 dk.rootKey)) (bytesToKey32 (ofU8 dk.chainKey))
        (bytesToKey32 (ofU8 dk.pqrKey)) (bytesToKey32 ((t.toList.drop 160).take 32)) = .ok st) :
    initiateState X W P me b t =
      some (initiatorRecordExtras me b ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt),
        ⟨P, st.setUnacknowledgedPreKeyMessage, 0, [0]⟩) := by
  unfold initiateState; rw [hK]; dsimp only; rw [hS]

private theorem pqInitModel_of_init {X W st b t res}
    (htr : st.trusts ⟨⟨b.idPub⟩⟩ = true)
    (hinit : initiateState X W st.party st.me b t = some res) :
    pqInitModel X W st b t =
      some (some ({ st with peerId := some ⟨⟨b.idPub⟩⟩, session := some res }, [])) := by
  unfold pqInitModel; simp [htr, hinit]

private theorem synInitClean_eq
    (sendRkClean : List (BitVec 8)) (sendCkClean : ChainKey)
    (hclamp_idA : CryptoGames.Ratchet.clampScalar synMeA.idPriv = synMeA.idPriv)
    (hclamp_ek : CryptoGames.Ratchet.clampScalar synEkAPriv = synEkAPriv)
    (hcl_rep0 : CryptoGames.Ratchet.clampScalar (List.Vector.replicate 32 0#8) = synEkAPriv)
    (hspk_vec : synBundleB.spkPub = x25519PubFromSecretRef synSpkPriv)
    (hikB_vec : synBundleB.idPub = x25519PubFromSecretRef synMeB.idPriv)
    (hccClean_m : rootCreateChain realCrypto
      (bytesToKey32 (ofU8 ((modelPrims synX realPEParams).hkdfDerive96
        (toU8 synSecretsCleanLit)).rootKey))
      ⟨synBundleB.spkPub⟩ (keyPairOf realCrypto synEkAPriv).privateKey =
      .ok (bytesToKey32 sendRkClean, sendCkClean)) :
    initiateState synX realPEParams .A synMeA synBundleB synTInit =
      some (initiatorRecordExtras synMeA synBundleB
          (keyPairOf realCrypto synEkAPriv).publicKey synKyberCt0Vec,
        ⟨.A, (((SessionState.new currentVersion
            ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩ ⟨⟨synBundleB.idPub⟩⟩
            (bytesToKey32 sendRkClean)
            ((pqxdhSpqrSession realPEParams).init .a2b
              (bytesToKey32 (ofU8 ((modelPrims synX realPEParams).hkdfDerive96
                (toU8 synSecretsCleanLit)).pqrKey)))).addReceiverChain
          ⟨synBundleB.spkPub⟩
          ⟨bytesToKey32 (ofU8 ((modelPrims synX realPEParams).hkdfDerive96
            (toU8 synSecretsCleanLit)).chainKey), 0⟩).setSenderChain
          (keyPairOf realCrypto synEkAPriv) sendCkClean).setUnacknowledgedPreKeyMessage,
          0, [0]⟩) := by
  have hsv_both := synBundleB_signaturesVerify
  unfold CryptoVerification.E2E.PreKeyBundleFields.signaturesVerify at hsv_both
  dsimp only [initiateInput] at hsv_both
  rw [Bool.and_eq_true] at hsv_both
  have hidA_priv : (keyPairOf realCrypto synMeA.idPriv).privateKey.bytes = synMeA.idPriv :=
    hclamp_idA
  have hx_idA : (modelPrims synX realPEParams).x25519
      (vecU8 (keyPairOf realCrypto synMeA.idPriv).privateKey.bytes)
      (vecU8 synBundleB.spkPub) = toU8 synDh1Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]
    have hu : ∀ v : List.Vector (BitVec 8) 32, u8Vec 32 (vecU8 v) = v := fun v => by
      apply List.Vector.eq; simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8,
        List.map_map, Function.comp_def]
    rw [hu, hu, show realPEParams.C.X = x25519Ref from rfl, hidA_priv, hclamp_idA, hspk_vec]
    exact congrArg toU8 synDh1_eq
  have hx_base_ik : (modelPrims synX realPEParams).x25519 (toU8 (synTInit.toList.take 32))
      (vecU8 synBundleB.idPub) = toU8 synDh2Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]
    have hu1 : u8Vec 32 (toU8 (synTInit.toList.take 32)) = List.Vector.replicate 32 0#8 := by
      apply List.Vector.eq; rw [synTInit_ekASk]
      simp [u8Vec, CryptoVerification.E2E.fitVec, ofU8, toU8]
    have hu2 : u8Vec 32 (vecU8 synBundleB.idPub) = synBundleB.idPub := by
      apply List.Vector.eq; simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8,
        List.map_map, Function.comp_def]
    rw [hu1, hu2, show realPEParams.C.X = x25519Ref from rfl, hcl_rep0, hikB_vec]
    exact congrArg toU8 synDh2_eq
  have hx_base_spk : (modelPrims synX realPEParams).x25519 (toU8 (synTInit.toList.take 32))
      (vecU8 synBundleB.spkPub) = toU8 synDh3Lit := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]
    have hu1 : u8Vec 32 (toU8 (synTInit.toList.take 32)) = List.Vector.replicate 32 0#8 := by
      apply List.Vector.eq; rw [synTInit_ekASk]
      simp [u8Vec, CryptoVerification.E2E.fitVec, ofU8, toU8]
    have hu2 : u8Vec 32 (vecU8 synBundleB.spkPub) = synBundleB.spkPub := by
      apply List.Vector.eq; simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8,
        List.map_map, Function.comp_def]
    rw [hu1, hu2, show realPEParams.C.X = x25519Ref from rfl, hcl_rep0, hspk_vec]
    exact congrArg toU8 synDh3_eq
  have hx_base_pub : (modelPrims synX realPEParams).x25519Base (toU8 (synTInit.toList.take 32)) =
      vecU8 (keyPairOf realCrypto synEkAPriv).publicKey.bytes := by
    dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims, keyPairOf]
    have hu1 : u8Vec 32 (toU8 (synTInit.toList.take 32)) = List.Vector.replicate 32 0#8 := by
      apply List.Vector.eq; rw [synTInit_ekASk]
      simp [u8Vec, CryptoVerification.E2E.fitVec, ofU8, toU8]
    change vecU8 (x25519PubFromSecretRef (CryptoGames.Ratchet.clampScalar
        (u8Vec 32 (toU8 (synTInit.toList.take 32))))) =
      vecU8 (x25519PubFromSecretRef (CryptoGames.Ratchet.clampScalar synEkAPriv))
    rw [hu1, hcl_rep0, hclamp_ek]
  have hkem_m : (modelPrims synX realPEParams).kemEncaps (vecU8 synBundleB.kpkPub)
      (vecU8 (initiateKemCoins synTInit)) = some (vecU8 synKyberSs0Vec, vecU8 synKyberCt0Vec) := by
    have hlen_ok : ((vecU8 synBundleB.kpkPub).length == SignalPqxdh.kyberPkLen) = true := by
      simp [vecU8, synBundleB.kpkPub.toList_length, SignalPqxdh.kyberPkLen]
    have hu1 : u8Vec SignalPqxdh.kyberPkLen (vecU8 synBundleB.kpkPub) = synKyberPkVec := by
      apply List.Vector.eq
      dsimp only [synBundleB, CryptoVerification.E2E.honestBundle, synKB, SignalPqxdh.kyberPkLen]
      simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8,
        List.map_map, Function.comp_def]
    have hu2 : u8Vec 32 (vecU8 (initiateKemCoins synTInit)) = synKyberE0Vec := by
      rw [synTInit_kemCoins]; apply List.Vector.eq
      simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8, List.map_map, Function.comp_def]
    have hstep : ∀ (pk r : List UInt8), (pk.length == SignalPqxdh.kyberPkLen) = true →
        (modelPrims synX realPEParams).kemEncaps pk r =
        (let (ct, ss) := realPEParams.Q.encaps (u8Vec SignalPqxdh.kyberPkLen pk) (u8Vec 32 r)
         some (vecU8 ss, vecU8 ct)) := fun pk r h => by
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]; simp only [h, ↓reduceIte]
    rw [hstep _ _ hlen_ok, hu1, hu2, synKyber_encaps_eq]
  have hsec_m : SignalPqxdh.buildSecrets (toU8 synDh1Lit) (toU8 synDh2Lit) (toU8 synDh3Lit)
      none (vecU8 synKyberSs0Vec) = toU8 synSecretsCleanLit := by
    unfold SignalPqxdh.buildSecrets SignalPqxdh.F_X25519 synSecretsCleanLit
    simp [toU8, vecU8, synKyberSs0Vec]
  have hsend_m : KeyPair.generate realCrypto (bytesToKey32 ((synTInit.toList.drop 160).take 32)) =
      keyPairOf realCrypto synEkAPriv := by
    rw [synTInit_coinsA]
    have h0 : CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 (List.replicate 32 0#8)) =
        List.Vector.replicate 32 0#8 :=
      Subtype.ext (keyToBytes32_bytesToKey32 (by decide))
    dsimp only [KeyPair.generate, keyPairOf]
    change KeyPair.mk
        ⟨x25519PubFromSecretRef (CryptoGames.Ratchet.clampScalar
          (CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 (List.replicate 32 0#8))))⟩
        ⟨CryptoGames.Ratchet.clampScalar
          (CryptoGames.Ratchet.keyToBytesVec32 (bytesToKey32 (List.replicate 32 0#8)))⟩ =
      KeyPair.mk ⟨x25519PubFromSecretRef (CryptoGames.Ratchet.clampScalar synEkAPriv)⟩
        ⟨CryptoGames.Ratchet.clampScalar synEkAPriv⟩
    rw [h0, hcl_rep0, hclamp_ek]
  have hne_u8 : ∀ xs : List (BitVec 8), (xs == List.replicate 32 0#8) = false →
      toU8 xs ≠ List.replicate 32 (0 : UInt8) := fun xs h heq => by
    apply ne_of_beq_false h
    have := congrArg ofU8 heq
    simpa [ofU8, toU8, List.map_map, Function.comp_def] using this
  have hK : SignalPqxdh.Model.initiateKeys (modelPrims synX realPEParams)
      (initiateInput realPEParams synMeA synBundleB synTInit) =
      some ((modelPrims synX realPEParams).hkdfDerive96 (toU8 synSecretsCleanLit),
        { ikAPk := (initiateInput realPEParams synMeA synBundleB synTInit).ikAPk
          ekAPk := vecU8 (keyPairOf realCrypto synEkAPriv).publicKey.bytes
          spkId := (initiateInput realPEParams synMeA synBundleB synTInit).bundle.spkId
          opkId? := none
          pqspkId := (initiateInput realPEParams synMeA synBundleB synTInit).bundle.pqspkId
          kemCt := vecU8 synKyberCt0Vec }) := by
    have hK0 := initiateKeys_of (modelPrims synX realPEParams)
      (initiateInput realPEParams synMeA synBundleB synTInit)
      (vecU8 (keyPairOf realCrypto synEkAPriv).publicKey.bytes)
      (vecU8 synKyberSs0Vec) (vecU8 synKyberCt0Vec)
      (toU8 synDh1Lit) (toU8 synDh2Lit) (toU8 synDh3Lit)
      rfl hsv_both.1 hsv_both.2 hkem_m hx_idA hx_base_ik hx_base_spk hx_base_pub
      (by dsimp only [initiateInput]; rw [show synBundleB.opk = none from rfl]; rfl)
      (hne_u8 _ synDh1_ne_zero) (hne_u8 _ synDh2_ne_zero) (hne_u8 _ synDh3_ne_zero)
    rwa [hsec_m] at hK0
  have hS := initializeInitiatorSession_of realCrypto (pqxdhSpqrSession realPEParams)
    ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩ ⟨⟨synBundleB.idPub⟩⟩ ⟨synBundleB.spkPub⟩
    (bytesToKey32 (ofU8 ((modelPrims synX realPEParams).hkdfDerive96 (toU8 synSecretsCleanLit)).rootKey))
    (bytesToKey32 (ofU8 ((modelPrims synX realPEParams).hkdfDerive96 (toU8 synSecretsCleanLit)).chainKey))
    (bytesToKey32 (ofU8 ((modelPrims synX realPEParams).hkdfDerive96 (toU8 synSecretsCleanLit)).pqrKey))
    (bytesToKey32 ((synTInit.toList.drop 160).take 32))
    (keyPairOf realCrypto synEkAPriv) (bytesToKey32 sendRkClean) sendCkClean
    hsend_m hccClean_m
  have hRes := initiateState_of_keys (X := synX) (W := realPEParams) (P := .A)
    (me := synMeA) (b := synBundleB) (t := synTInit) hK hS
  have hu_ek : u8Vec 32 (vecU8 (keyPairOf realCrypto synEkAPriv).publicKey.bytes) =
      (keyPairOf realCrypto synEkAPriv).publicKey.bytes := by
    apply List.Vector.eq; simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8,
      List.map_map, Function.comp_def]
  have hu_ct : u8Vec 1568 (vecU8 synKyberCt0Vec) = synKyberCt0Vec := by
    apply List.Vector.eq; simp [u8Vec, vecU8, CryptoVerification.E2E.fitVec, ofU8, toU8,
      List.map_map, Function.comp_def]
  rw [hu_ek, hu_ct] at hRes
  exact hRes

/-- Headline image-free witness theorem for `Natural/Bug01`: `natBug01Hops` satisfies `cliExecPre`
on `natBug01InitInp` and yields a `sessions/` file strictly distinct from the clean `pqInitModel`
outcome. -/
theorem natBug01_init_exec :
    cliExecPre (cliRunDom natBug01Hops) (cliRunEval natBug01Hops)
      natBug01InitCmd natBug01InitFs0.entries synTInit.toList [] ∧
    cliExecEval (cliRunEval natBug01Hops) natBug01InitCmd natBug01InitFs0 synTInit.toList [] ≠
      pqxdhExpectedOutcome realPEParams natBug01InitInp
        (pqInitModel synX realPEParams synStA0 synBundleB synTInit) := by
  have hpair := validAddressPair_partyAddress
  have hdomF := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr synStA0_in_domain
  have hflat_b := bundleFilesFlat_publicBundle synBundleB
  obtain ⟨hcap_b, hparse_b⟩ := publicBundleOf_withinCap_and_parse synBundleB
  have hinp_eq : pqInitInputsFRawFor realPEParams (partyAddress .A) (partyAddress .B)
      synStA0 ((publicBundleOf synBundleB).files bundleDir) synTInit = natBug01InitInp :=
    pqInitInputsFor_partyAddress realPEParams synStA0 synBundleB synTInit
  set rName := bytesOfString (partyAddress .B).name
  set rDev := BitVec.ofNat 8 (partyAddress .B).device
  set lName := bytesOfString (partyAddress .A).name
  set lDev := BitVec.ofNat 8 (partyAddress .A).device
  set bd := bundleDataOfFields synBundleB rDev
  have hdvr := dirValidRead_pqInputsFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := synStA0)
    (cmd := natBug01InitCmd) (extra := (publicBundleOf synBundleB).files bundleDir)
    (coins := synTInit.toList) (stdin := []) hpair (by simp [natBug01InitCmd]) hflat_b
  have hst_ev := storesEval_pqInputsFor hpair hdomF (cmd := natBug01InitCmd)
    (extra := (publicBundleOf synBundleB).files bundleDir)
    (coins := synTInit.toList) (stdin := []) (by simp [natBug01InitCmd]) hflat_b
  have hload := evalLoadSession_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomF
    (cmd := natBug01InitCmd) (extra := (publicBundleOf synBundleB).files bundleDir)
    (coins := synTInit.toList) (stdin := []) (by simp [natBug01InitCmd]) hflat_b
  have hb_all := bundleAllValidRead_pqInitFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := synStA0)
    (peer := partyAddress .B) (extra := (publicBundleOf synBundleB).files bundleDir)
    (coins := synTInit.toList) (stdin := []) hpair hflat_b
  have hrd := readBundleData?_eq_some_of_parse_publicBundleFor (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := synStA0)
    (peer := partyAddress .B) (extra := (publicBundleOf synBundleB).files bundleDir)
    (coins := synTInit.toList) (stdin := []) hpair hflat_b hcap_b hparse_b rDev
  have hfs_eq : initFsState (cliProcessInputs (pqInputsFor realPEParams
      (partyAddress .A) (partyAddress .B) synStA0 (Cmd.init (partyAddress .B) bundleDir)
      ((publicBundleOf synBundleB).files bundleDir) synTInit.toList [])) = natBug01InitFs0 := by
    dsimp only [natBug01InitFs0]; rw [← hinp_eq]; rfl
  dsimp only [natBug01InitCmd] at hdvr hst_ev hload hb_all hrd
  rw [hfs_eq] at hdvr hst_ev hload hb_all hrd
  dsimp only [synStA0, addrOfParty, CryptoGames.Party.other] at hdvr hst_ev hload hb_all hrd
  have hload_none : LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.evalLoadSession
      cliStoresSpqrOps.sessDec natBug01InitFs0.entries [] rName rDev = some none := hload
  have hnat_sv : natBug01ProtocolOps.sigVerify = cliProtocolOps.sigVerify := rfl
  have hnat_ke : natBug01ProtocolOps.kyberEncaps = cliProtocolOps.kyberEncaps := rfl
  have hnat_dk : natBug01ProtocolOps.deriveKeys = natBug01DeriveKeys realCrypto.F := rfl
  have hnat_cc : natBug01ProtocolOps.createChainEval = cliProtocolOps.createChainEval := rfl
  have hnat_pp : natBug01ProtocolOps.promotePrev = cliProtocolOps.promotePrev := rfl
  -- Key derivations shared by clean and mutant `init`
  have ht192 : synTInit.toList.length = 192 := synTInit.toList_length
  have hclamp_ek : CryptoGames.Ratchet.clampScalar synEkAPriv = synEkAPriv := by
    apply List.Vector.eq; rfl_kernel
  have hcl_rep0 : CryptoGames.Ratchet.clampScalar (List.Vector.replicate 32 0#8) = synEkAPriv := by
    apply List.Vector.eq; rfl_kernel
  have hkp_rep0 : keyPairOf realCrypto (List.Vector.replicate 32 0#8) =
      keyPairOf realCrypto synEkAPriv := by
    unfold keyPairOf
    rw [hcl_rep0, hclamp_ek]
  have hbase_kp : initKeyPairFromRaw32 (coinsDraw synTInit.toList 32).1
      (coinsDraw_fst_length synTInit.toList 32) = keyPairOf realCrypto synEkAPriv := by
    have h1 : initKeyPairFromRaw32 (coinsDraw synTInit.toList 32).1
        (coinsDraw_fst_length synTInit.toList 32) =
        keyPairOf realCrypto (List.Vector.replicate 32 0#8) :=
      congrArg (keyPairOf realCrypto) (Subtype.ext (by
        change (coinsDraw synTInit.toList 32).1 = (List.Vector.replicate 32 0#8).toList
        rw [coinsDraw_take (by omega), synTInit_ekASk]; rfl))
    exact h1.trans hkp_rep0
  have hsend_kp : initKeyPairFromRaw32 (coinsDraw ((synTInit.toList.drop 32).drop 128) 32).1
      (coinsDraw_fst_length ((synTInit.toList.drop 32).drop 128) 32) =
      keyPairOf realCrypto synEkAPriv := by
    have h1 : initKeyPairFromRaw32 (coinsDraw ((synTInit.toList.drop 32).drop 128) 32).1
        (coinsDraw_fst_length ((synTInit.toList.drop 32).drop 128) 32) =
        keyPairOf realCrypto (List.Vector.replicate 32 0#8) :=
      congrArg (keyPairOf realCrypto) (Subtype.ext (by
        change (coinsDraw ((synTInit.toList.drop 32).drop 128) 32).1 =
          (List.Vector.replicate 32 0#8).toList
        rw [coinsDraw_take (by simp [ht192]), List.drop_drop, synTInit_coinsA]; rfl))
    exact h1.trans hkp_rep0
  have hclamp_idA : CryptoGames.Ratchet.clampScalar synMeA.idPriv = synMeA.idPriv := by
    apply List.Vector.eq; rfl_kernel
  have hclamp_spk : CryptoGames.Ratchet.clampScalar synSpkPriv = synSpkPriv := by
    apply List.Vector.eq; rfl_kernel
  set idA := keyPairOf realCrypto synMeA.idPriv
  set baseKp := keyPairOf realCrypto synEkAPriv
  have hidA_priv : idA.privateKey.bytes = synMeA.idPriv := hclamp_idA
  have hbase_priv : baseKp.privateKey.bytes = synEkAPriv := hclamp_ek
  have hspk_pub : bd.signedPreKeyPublic = ⟨x25519PubFromSecretRef synSpkPriv⟩ := by
    dsimp only [bd, bundleDataOfFields, synBundleB, CryptoVerification.E2E.honestBundle,
      synKB, keyPairOf]
    change PublicKey.mk (x25519PubFromSecretRef (CryptoGames.Ratchet.clampScalar synSpkPriv)) = _
    rw [hclamp_spk]
  have hikB_pub : bd.identityKey.publicKey = ⟨x25519PubFromSecretRef synMeB.idPriv⟩ := by
    have hclamp_idB : CryptoGames.Ratchet.clampScalar synMeB.idPriv = synMeB.idPriv := by
      apply List.Vector.eq; rfl_kernel
    dsimp only [bd, bundleDataOfFields, synBundleB, CryptoVerification.E2E.honestBundle, keyPairOf]
    change PublicKey.mk (x25519PubFromSecretRef (CryptoGames.Ratchet.clampScalar synMeB.idPriv)) = _
    rw [hclamp_idB]
  have hdh1 : (x25519Ref idA.privateKey.bytes bd.signedPreKeyPublic.bytes).toList = synDh1Lit := by
    rw [hidA_priv, hspk_pub]; exact synDh1_eq
  have hdh2 : (x25519Ref baseKp.privateKey.bytes bd.identityKey.publicKey.bytes).toList =
      synDh2Lit := by
    rw [hbase_priv, hikB_pub]; exact synDh2_eq
  have hdh3 : (x25519Ref baseKp.privateKey.bytes bd.signedPreKeyPublic.bytes).toList =
      synDh3Lit := by
    rw [hbase_priv, hspk_pub]; exact synDh3_eq
  have hcc_ok : ∀ rk : List (BitVec 8), rk.length = 32 →
      ∃ sendRk sendCk,
        cliProtocolOps.createChainEval rk bd.signedPreKeyPublic baseKp.privateKey =
          .ok (sendRk, sendCk) ∧ sendRk.length = 32 ∧
        rootCreateChain realCrypto (bytesToKey32 rk) bd.signedPreKeyPublic baseKp.privateKey =
          .ok (bytesToKey32 sendRk, sendCk) := by
    intro rk hrk
    have hcli := cliProtocolFullLawsFor_holds.createChainEval_eq (bytesToKey32 rk)
      bd.signedPreKeyPublic baseKp.privateKey
    rw [keyToBytes32_bytesToKey32 hrk] at hcli; rw [hcli]
    unfold rootCreateChain CryptoGames.Ratchet.createChain
    dsimp only [realCrypto]
    rw [hbase_priv, hclamp_ek, hspk_pub, synDh3_eq]
    have hne : synDh3Lit ≠ List.replicate 32 0#8 := ne_of_beq_false synDh3_ne_zero
    simp only [hne, ↓reduceIte, Except.map]
    refine ⟨keyToBytes32 (CryptoGames.Ratchet.rootKdf realCrypto.F (bytesToKey32 rk) synDh3Lit).1,
      ⟨(CryptoGames.Ratchet.rootKdf realCrypto.F (bytesToKey32 rk) synDh3Lit).2, 0⟩,
      rfl, by simp [keyToBytes32], ?_⟩
    rw [LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv.bytesToKey32_keyToBytes32]; rfl
  have hkem_eval : cliProtocolOps.kyberEncaps bd.kyberPreKeyPublicRaw
      (initKemCoins (synTInit.toList.drop 32)) = (synKyberCt0Vec.toList, synKyberSs0Vec.toList) := by
    have hpk1568 : bd.kyberPreKeyPublicRaw.length = 1568 := synBundleB.kpkPub.toList_length
    have hic32 : (initKemCoins (synTInit.toList.drop 32)).length = 32 := by simp [initKemCoins]
    rw [cliProtocolFullLawsFor_holds.kyberEncaps_eq _ _ hpk1568 hic32,
      show (⟨bd.kyberPreKeyPublicRaw, hpk1568⟩ : List.Vector _ 1568) = synKyberPkVec from
        Subtype.ext rfl,
      show (⟨initKemCoins (synTInit.toList.drop 32), hic32⟩ : List.Vector _ 32) =
        synKyberE0Vec from Subtype.ext (initKemCoins_synTInit.trans (congrArg List.Vector.toList synTInit_kemCoins))]
    change (let p := realPEParams.Q.encaps synKyberPkVec synKyberE0Vec; (p.1.toList, p.2.toList)) = _
    rw [synKyber_encaps_eq]
  have hsec_eq : initBuildSecrets synDh1Lit synDh2Lit synDh3Lit none synKyberSs0Vec.toList =
      synSecretsCleanLit := rfl
  set dkMut := natBug01DeriveKeys realCrypto.F synSecretsCleanLit
  have hdkMut_len := natBug01DeriveKeys_lengths realCrypto.F synSecretsCleanLit
  obtain ⟨sendRkMut, sendCkMut, hccMut, hsendRkMut32, hccMut_m⟩ := hcc_ok dkMut.1 hdkMut_len.1
  set pqMut := (pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 dkMut.2.2)
  have hspqrMut : spqrInitialStateRes realCrypto.F realPqxdhPrims.K
      (initSpqrParams dkMut.2.2 false) = .ok pqMut := spqrInit_a2b_false dkMut.2.2 hdkMut_len.2.2
  have hpqMut_le : pqMut.length ≤ 286196 := by
    dsimp only [pqMut]; rw [pqxdhSpqrInit_eq]
    exact topStateTight_length_le _ _ (topStateTight_init realCrypto.F realPqxdhPrims.K .a2b _)
  set sdMut := initBuildSessionState ⟨idA.publicKey⟩ bd baseKp.publicKey baseKp
    sendRkMut dkMut.2.1 sendCkMut pqMut synKyberCt0Vec.toList synMeA.regId
  have hbdMut : LibsignalBinary.Proofs.Cli.MainBridge3.SessionDataBounded sdMut :=
    sessionDataBounded_initBuildSessionState _ _ _ _ _ _ _ _ _ _ hsendRkMut32 hpqMut_le
      synKyberCt0Vec.toList_length
  obtain ⟨hdeserMut, hlenMut_cap, hlenMut_fs⟩ := initBuild_deser_and_len ⟨idA.publicKey⟩ bd
    baseKp.publicKey baseKp sendRkMut dkMut.2.1 sendCkMut pqMut synKyberCt0Vec.toList synMeA.regId
    hsendRkMut32 hpqMut_le synKyberCt0Vec.toList_length
  set x_out := initiatorRecordExtras synMeA synBundleB baseKp.publicKey synKyberCt0Vec
  set s_mut := (((SessionState.new currentVersion ⟨idA.publicKey⟩ ⟨⟨synBundleB.idPub⟩⟩
      (bytesToKey32 sendRkMut) pqMut).addReceiverChain ⟨synBundleB.spkPub⟩
      dkMut.2.1).setSenderChain baseKp sendCkMut).setUnacknowledgedPreKeyMessage
  set g_mut : GhostState (List (BitVec 8)) := ⟨.A, s_mut, 0, [0]⟩
  have hsdMut_eq : sdMut = .ofSession (pqSessionOf x_out g_mut) := by
    dsimp only [sdMut, initBuildSessionState, ProtoSessionData.ofSession, pqSessionOf, x_out, g_mut,
      s_mut, initiatorRecordExtras, SessionState.new, SessionState.addReceiverChain,
      SessionState.setSenderChain, SessionState.setUnacknowledgedPreKeyMessage,
      bd, bundleDataOfFields]
    rw [keyToBytes32_bytesToKey32 hsendRkMut32]
    rfl
  have hencMut_eq : encodeRecordStructure [] (some sdMut) =
      encodeRecordUnderExtras (fun _ => x_out) g_mut := by
    rw [hsdMut_eq]; exact encodeRecordStructure_nil_eq x_out g_mut
  -- 1. Prove `handshakeInitDom` under `natBug01ProtocolOps` (using `synKyberPk_encaps_terminates`)
  have hdom_init : handshakeInitDom realCrypto.F realPqxdhPrims.K natBug01ProtocolOps
      cliStoresSpqrOps natBug01InitFs0.entries rName rDev lName lDev [] [] [] bd synTInit.toList := by
    have hplen : ∀ Q : CryptoGames.Party, (bytesOfString (partyAddress Q).name).length ≤ 8180 := by
      intro Q; cases Q <;> decide
    refine ⟨hplen .B, hplen .A, by dsimp [bd, bundleDataOfFields]; simp,
      by dsimp [bd, bundleDataOfFields]; simp, synBundleB.kpkPub.toList_length,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.1 [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.1 [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.1 (partyAddress .B)
        (validCliAddress_of_pair hpair .B) [] nofun,
      ext_dirValidRead_nil _ _ _ ▸ hdvr.2.2.2.2.1 (partyAddress .B)
        (validCliAddress_of_pair hpair .B) [] nofun,
      by decide, by decide,
      fun bs hg hne => sessDeserBounded_pqInputsFor cliProtocolFullLawsFor_holds hpair hdomF
        (cmd := natBug01InitCmd) (extra := (publicBundleOf synBundleB).files bundleDir)
        (coins := synTInit.toList) (stdin := []) (by simp [natBug01InitCmd]) hflat_b
        (by dsimp only [natBug01InitCmd]
            rw [hfs_eq]
            dsimp only [synStA0, addrOfParty, CryptoGames.Party.other]
            exact hg) hne,
      (fun _ _ hls => by rw [hload_none] at hls; cases hls),
      ?_, Or.inr (by
        have hbd_kpk : bd.kyberPreKeyPublicRaw = synKyberPkVec.toList := rfl
        rw [hbd_kpk]; exact synKyberPk_encaps_terminates), ⟨trivial, trivial⟩⟩
    intro prev curr ourIk ourIdSk dh4Opt sendRk sendCk pqState localRegId hls _ _ baseKp' tape1
    rcases hls with hls | ⟨_, rfl, rfl⟩
    · rw [hload_none] at hls; cases hls
    · rw [hnat_ke, hnat_dk, hnat_cc, hnat_pp]
      have hic32 : (initKemCoins tape1).length = 32 := by simp [initKemCoins]
      have hbd_len : bd.kyberPreKeyPublicRaw.length = 1568 := synBundleB.kpkPub.toList_length
      rcases hkem_p : realPqxdhPrims.encaps
        ⟨bd.kyberPreKeyPublicRaw, hbd_len⟩ ⟨initKemCoins tape1, hic32⟩ with ⟨ct1, ss1⟩
      have hkem1 : cliProtocolOps.kyberEncaps bd.kyberPreKeyPublicRaw (initKemCoins tape1) =
          (ct1.toList, ss1.toList) := by
        rw [cliProtocolFullLawsFor_holds.kyberEncaps_eq bd.kyberPreKeyPublicRaw _ hbd_len hic32,
          hkem_p]
      rw [hkem1]; dsimp only
      set sec1 := initBuildSecrets (x25519Ref ourIdSk.bytes bd.signedPreKeyPublic.bytes).toList
        (x25519Ref baseKp'.privateKey.bytes bd.identityKey.publicKey.bytes).toList
        (x25519Ref baseKp'.privateKey.bytes bd.signedPreKeyPublic.bytes).toList dh4Opt ss1.toList
      have hdk1 := natBug01DeriveKeys_lengths realCrypto.F sec1
      intro hcc hspqr
      have hsendRk32 : sendRk.length = 32 := by
        have hc := cliProtocolFullLawsFor_holds.createChainEval_eq
          (bytesToKey32 (natBug01DeriveKeys realCrypto.F sec1).1) bd.signedPreKeyPublic
          (initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1
            (coinsDraw_fst_length (tape1.drop 128) 32)).privateKey
        rw [keyToBytes32_bytesToKey32 hdk1.1] at hc; rw [hc] at hcc
        cases hrc : rootCreateChain realCrypto
          (bytesToKey32 (natBug01DeriveKeys realCrypto.F sec1).1) bd.signedPreKeyPublic
          (initKeyPairFromRaw32 (coinsDraw (tape1.drop 128) 32).1
            (coinsDraw_fst_length (tape1.drop 128) 32)).privateKey with
        | error _ => rw [hrc] at hcc; cases hcc
        | ok p => rw [hrc] at hcc; injection hcc with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
                  simp [keyToBytes32]
      have hself_f : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool ourIk lName
          bd.identityKey rName = false :=
        LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair .A
          ourIk bd.identityKey
      rw [hself_f, spqrInit_a2b_false _ hdk1.2.2] at hspqr
      injection hspqr with hpq_eq; subst hpq_eq
      rw [cliProtocolFullLawsFor_holds.promotePrev_nil_none]
      exact cliProtocolFullLawsFor_holds.sessSerBounded_of_bounded [] _ (by simp) nofun
        (sessionDataBounded_initBuildSessionState _ _ _ _ _ _ _ _ _ _ hsendRk32
          (by rw [pqxdhSpqrInit_eq]
              exact topStateTight_length_le _ _ (topStateTight_init realCrypto.F realPqxdhPrims.K .a2b _))
          ct1.toList_length)
  -- 2. Evaluate `handshakeInitEval` under `natBug01ProtocolOps`
  have hev_mut : handshakeInitEval realCrypto.F realPqxdhPrims.K natBug01ProtocolOps
      cliStoresSpqrOps natBug01InitFs0.entries rName rDev lName lDev [] [] [] bd synTInit.toList =
      .ok ([], [(rName, bd.identityKey.publicKey.serialize)],
        [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x_out) g_mut)]) := by
    unfold handshakeInitEval
    rw [hnat_sv, hnat_ke, hnat_dk, hnat_cc, hnat_pp, hst_ev.2.2.2.1]
    have hsv_both := synBundleB_signaturesVerify
    unfold CryptoVerification.E2E.PreKeyBundleFields.signaturesVerify at hsv_both
    rw [Bool.and_eq_true] at hsv_both
    have hspk_sv := cliProtocolFullLawsFor_holds.sigVerify_eq synX ⟨synBundleB.idPub⟩
      (PublicKey.serialize ⟨synBundleB.spkPub⟩) synBundleB.spkSig.toList
      (by simp [PublicKey.serialize])
    have hkpk_sv := cliProtocolFullLawsFor_holds.sigVerify_eq synX ⟨synBundleB.idPub⟩
      (8#8 :: synBundleB.kpkPub.toList) synBundleB.kpkSig.toList (by simp)
    have hsv1 : cliProtocolOps.sigVerify bd.identityKey.publicKey
        bd.signedPreKeyPublic.serialize bd.signedPreKeySig = true := by
      dsimp only [bd, bundleDataOfFields]; rw [hspk_sv]; exact hsv_both.1
    have hsv2 : cliProtocolOps.sigVerify bd.identityKey.publicKey
        (8#8 :: bd.kyberPreKeyPublicRaw) bd.kyberPreKeySig = true := by
      dsimp only [bd, bundleDataOfFields]; rw [hkpk_sv]; exact hsv_both.2
    have hself_idA : LibsignalBinary.Proofs.Cli.ExtDepsProtocol1.isSameAccountBool
        ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩ lName bd.identityKey rName = false :=
      LibsignalBinary.Proofs.Cli.MainBridge2.isSameAccountBool_validPair hpair .A
        ⟨(keyPairOf realCrypto synMeA.idPriv).publicKey⟩ bd.identityKey
    have hdh1' : (x25519Ref (keyPairOf realCrypto synMeA.idPriv).privateKey.bytes
        bd.signedPreKeyPublic.bytes).toList = synDh1Lit := hdh1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsv1, hsv2, hload_none, hst_ev.2.1,
      show realPEParams.C = realCrypto from rfl, hbase_kp, hself_idA,
      hdh1', hdh2, hdh3, synDh1_ne_zero, synDh2_ne_zero, synDh3_ne_zero]
    have hopk_none : bd.preKeyPublic = none := rfl
    have hpk1568 : (bd.kyberPreKeyPublicRaw.length != 1568) = false := by
      simp [bd, bundleDataOfFields]
    simp only [hopk_none, hpk1568, Bool.false_eq_true, ↓reduceIte, hkem_eval, hsec_eq,
      hsend_kp, hst_ev.2.2.1, cliProtocolFullLawsFor_holds.promotePrev_nil_none]
    rw [show natBug01DeriveKeys realCrypto.F synSecretsCleanLit = dkMut from rfl, hccMut, hspqrMut]
    dsimp only [cliStoresSpqrOps, LibsignalBinary.Proofs.Cli.MainDeps.concreteStoresSpqrOps,
      LibsignalBinary.Proofs.Protocol.SessionEncode1.sessEnc, dirUpsert]
    rw [show initBuildSessionState _ _ _ _ _ _ _ _ _ _ = sdMut from rfl, hencMut_eq]
  -- 3. Lift `natBug01` to `cliExecPre` & `cliExecEval`
  have hcomMut := commit_peer_session_fsView_for (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := synStA0)
    (cmd := natBug01InitCmd) (extra := (publicBundleOf synBundleB).files bundleDir)
    (coins := synTInit.toList) (stdin := []) hpair (by simp [natBug01InitCmd]) hflat_b
    ⟨⟨synBundleB.idPub⟩⟩ x_out g_mut (by rw [← hencMut_eq]; exact hlenMut_fs)
  dsimp only [natBug01InitCmd] at hcomMut
  rw [hfs_eq] at hcomMut
  have hcomMut1 : LibsignalBinary.Proofs.Cli.MainExecDefs.CommitStoresValid natBug01InitFs0.entries
      { identityPeers := [(rName, bd.identityKey.publicKey.serialize)],
        sessions := [(addressTextBytes rName rDev,
          encodeRecordUnderExtras (fun _ => x_out) g_mut)] } := hcomMut.1
  have hcomMut2 : fsView { natBug01InitFs0 with
      entries := LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresEntries
        natBug01InitFs0.entries
        { identityPeers := [(rName, bd.identityKey.publicKey.serialize)],
          sessions := [(addressTextBytes rName rDev,
            encodeRecordUnderExtras (fun x => x_out) g_mut)] } } =
      filesOf (natBug01InitInp.files ++ encodeDirFor realPEParams (partyAddress .A) (partyAddress .B)
        { synStA0 with peerId := some ⟨⟨synBundleB.idPub⟩⟩, session := some (x_out, g_mut) }) := by
    rw [← hinp_eq]; exact hcomMut.2
  have hinit_dom_eq : natBug01Hops.initDom =
      handshakeInitDom realCrypto.F realPqxdhPrims.K natBug01ProtocolOps cliStoresSpqrOps :=
    defaultHrmModelOps_initDom natBug01ProtocolOps cliStoresSpqrOps natBug01HrmStack
  have hinit_eval_eq : natBug01Hops.initEval =
      handshakeInitEval realCrypto.F realPqxdhPrims.K natBug01ProtocolOps cliStoresSpqrOps :=
    defaultHrmModelOps_initEval natBug01ProtocolOps cliStoresSpqrOps natBug01HrmStack
  have hrun_eval : cliRunEval natBug01Hops natBug01InitFs0.entries
      (cmdToCallVal natBug01InitCmd rName rDev) {} (cmdEffInput natBug01InitCmd [])
      synTInit.toList =
      .ok ({ identityPeers := [(rName, bd.identityKey.publicKey.serialize)],
             sessions := [(addressTextBytes rName rDev,
               encodeRecordUnderExtras (fun _ => x_out) g_mut)] }, []) :=
    cliRunEval_init_eq natBug01Hops natBug01InitFs0.entries rName rDev (bytesOfString bundleDir)
      lName lDev bd [] synTInit.toList [] [(rName, bd.identityKey.publicKey.serialize)]
      [(addressTextBytes rName rDev, encodeRecordUnderExtras (fun _ => x_out) g_mut)]
      hst_ev.1 hrd (hinit_eval_eq.symm ▸ hev_mut)
  have hrun_dom : cliRunDom natBug01Hops natBug01InitFs0.entries
      (cmdToCallVal natBug01InitCmd rName rDev) {} (cmdEffInput natBug01InitCmd [])
      synTInit.toList :=
    cliRunDom_init_of natBug01Hops natBug01InitFs0.entries rName rDev (bytesOfString bundleDir)
      lName lDev bd [] synTInit.toList (hdvr.1 [] nofun) hst_ev.1 hb_all hrd
      (hinit_dom_eq.symm ▸ hdom_init)
  obtain ⟨hpre, hev⟩ := cliExec_valid_of_run
    (rd := cliRunDom natBug01Hops) (re := cliRunEval natBug01Hops)
    natBug01InitCmd (partyAddress .B) natBug01InitFs0 synTInit.toList []
    (validCliAddress_of_pair hpair .B) rfl (by rw [ht192]; decide) rfl
    (by simp [natBug01InitCmd, cmdIsSend]) hrun_dom
    (by
      intro st' out hok
      rw [hrun_eval] at hok
      injection hok with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩; exact hcomMut1)
  refine ⟨hpre, ?_⟩
  rw [hev, hrun_eval]; dsimp -zeta only
  rw [hcomMut2]
  -- 4. Evaluate clean `pqInitModel` and separate via `sessDec_encodeRecordStructure` + `spqrV1Init_a2b_ak_slice`
  set dkClean := (modelPrims synX realPEParams).hkdfDerive96 (toU8 synSecretsCleanLit)
  have hdkClean_eq : ofU8 dkClean.rootKey = (hkdf realCrypto.F none synSecretsCleanLit pqxdhInfoBytes 96).take 32 ∧
      ofU8 dkClean.pqrKey = ((hkdf realCrypto.F none synSecretsCleanLit pqxdhInfoBytes 96).drop 64).take 32 := by
    have h := LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhDeriveKeys_eq_modelPrims synX realPEParams
      (toU8 synSecretsCleanLit)
    have hof : ofU8 (toU8 synSecretsCleanLit) = synSecretsCleanLit := by
      simp [ofU8, toU8, List.map_map, Function.comp_def]
    rw [hof, show realPEParams.C.F = realCrypto.F from rfl] at h
    unfold LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhDeriveKeys at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg (fun p => p.2.2) h).symm⟩
  have hrkClean32 : (ofU8 dkClean.rootKey).length = 32 := by
    rw [hdkClean_eq.1]; simp [hkdf]
  have hpqrClean32 : (ofU8 dkClean.pqrKey).length = 32 := by
    rw [hdkClean_eq.2]; simp [hkdf]
  obtain ⟨sendRkClean, sendCkClean, _, hsendRkClean32, hccClean_m⟩ := hcc_ok (ofU8 dkClean.rootKey) hrkClean32
  set pqClean := (pqxdhSpqrSession realPEParams).init .a2b (bytesToKey32 (ofU8 dkClean.pqrKey))
  set s_clean := (((SessionState.new currentVersion ⟨idA.publicKey⟩ ⟨⟨synBundleB.idPub⟩⟩
      (bytesToKey32 sendRkClean) pqClean).addReceiverChain ⟨synBundleB.spkPub⟩
      ⟨bytesToKey32 (ofU8 dkClean.chainKey), 0⟩).setSenderChain baseKp sendCkClean).setUnacknowledgedPreKeyMessage
  set g_clean : GhostState (List (BitVec 8)) := ⟨.A, s_clean, 0, [0]⟩
  have hinit_clean : initiateState synX realPEParams .A synMeA synBundleB synTInit =
      some (x_out, g_clean) :=
    synInitClean_eq sendRkClean sendCkClean hclamp_idA hclamp_ek hcl_rep0
      (congrArg PublicKey.bytes hspk_pub) (congrArg PublicKey.bytes hikB_pub) hccClean_m
  set stClean : PqParty :=
    { synStA0 with peerId := some ⟨⟨synBundleB.idPub⟩⟩, session := some (x_out, g_clean) }
  have hmod_clean : pqInitModel synX realPEParams synStA0 synBundleB synTInit =
      some (some (stClean, [])) :=
    pqInitModel_of_init rfl hinit_clean
  rw [hmod_clean]; unfold pqxdhExpectedOutcome observe; dsimp -zeta only [Option.map]
  intro hEq
  have hFsEq : filesOf (natBug01InitInp.files ++ encodeDirFor realPEParams
      (partyAddress .A) (partyAddress .B)
      { synStA0 with peerId := some ⟨⟨synBundleB.idPub⟩⟩, session := some (x_out, g_mut) }) =
      filesOf (natBug01InitInp.files ++ encodeDirFor realPEParams
      (partyAddress .A) (partyAddress .B)
      { synStA0 with peerId := some ⟨⟨synBundleB.idPub⟩⟩, session := some (x_out, g_clean) }) :=
    congrArg (fun
      | CryptoVerification.SignalSession.Outcome.exited _ _ fs => fs
      | CryptoVerification.SignalSession.Outcome.aborted => fun _ => none) hEq
  have hflat_inp : FlatTwoTierFiles natBug01InitInp.files := by
    rw [← hinp_eq]
    exact flatTwoTierFiles_pqInputsFor realPEParams hpair synStA0 natBug01InitCmd hflat_b
      synTInit.toList []
  have hAt := congrFun hFsEq (sessionFile (partyAddress .B))
  rw [filesOf_init_session natBug01InitInp hflat_inp ⟨⟨synBundleB.idPub⟩⟩ x_out g_mut,
      filesOf_init_session natBug01InitInp hflat_inp ⟨⟨synBundleB.idPub⟩⟩ x_out g_clean] at hAt
  have hRecEq : encodeRecordUnderExtras (fun _ => x_out) g_mut =
      encodeRecordUnderExtras (fun _ => x_out) g_clean := Option.some.inj hAt
  set sdClean := initBuildSessionState ⟨idA.publicKey⟩ bd baseKp.publicKey baseKp
    sendRkClean ⟨bytesToKey32 (ofU8 dkClean.chainKey), 0#32⟩ sendCkClean pqClean
    synKyberCt0Vec.toList synMeA.regId
  have hsdClean_eq : sdClean = .ofSession (pqSessionOf x_out g_clean) :=
    initBuildSessionState_eq_ofSession idA baseKp sendRkClean
      ⟨bytesToKey32 (ofU8 dkClean.chainKey), 0#32⟩ sendCkClean pqClean hsendRkClean32
  have hpqClean_le : pqClean.length ≤ 286196 := by
    dsimp -zeta only [pqClean]; rw [pqxdhSpqrInit_eq]
    exact topStateTight_length_le _ _ (topStateTight_init realCrypto.F realPqxdhPrims.K .a2b _)
  obtain ⟨hdeserClean, hlenClean_cap, _⟩ := initBuild_deser_and_len ⟨idA.publicKey⟩ bd
    baseKp.publicKey baseKp sendRkClean ⟨bytesToKey32 (ofU8 dkClean.chainKey), 0#32⟩ sendCkClean
    pqClean synKyberCt0Vec.toList synMeA.regId hsendRkClean32 hpqClean_le synKyberCt0Vec.toList_length
  rw [← hencMut_eq, ← encodeRecordStructure_nil_eq x_out g_clean, ← hsdClean_eq] at hRecEq
  have hDec := congrArg LibsignalBinary.Proofs.Protocol.SessionRecord1.sessDec hRecEq
  rw [sessDec_encodeRecordStructure [] (some sdMut) (by decide) nofun hlenMut_cap
        (fun _ h => Option.some.inj h ▸ hdeserMut),
      sessDec_encodeRecordStructure [] (some sdClean) (by decide) nofun hlenClean_cap
        (fun _ h => Option.some.inj h ▸ hdeserClean)] at hDec
  have hSdEq : sdMut = sdClean := Option.some.inj (Prod.mk.inj (Option.some.inj hDec)).2
  have hPqEq : pqMut = pqClean := congrArg ProtoSessionData.pqRatchetState hSdEq
  have hAkEq := congrArg (fun bs => (bs.drop 4).take 32) hPqEq
  dsimp -zeta only [pqMut, pqClean] at hAkEq
  rw [pqxdhSpqrInit_eq, pqxdhSpqrInit_eq, spqrV1Init_a2b_ak_slice, spqrV1Init_a2b_ak_slice,
      keyToBytes32_bytesToKey32 hdkMut_len.2.2, keyToBytes32_bytesToKey32 hpqrClean32,
      hdkClean_eq.2] at hAkEq
  dsimp -zeta only [dkMut, natBug01DeriveKeys] at hAkEq
  exact natBug01_pqr_ne_clean hAkEq

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug01Witness

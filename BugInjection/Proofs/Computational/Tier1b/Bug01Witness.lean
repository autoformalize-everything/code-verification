/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Computational.Tier1b.RoundtripRefute
public import BugInjection.Proofs.Computational.Tier1b.WitnessCommon
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExec -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.PqFirstMessageSpqr
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs

/-!
# Image-Free Computational Witness for `Synthetic/Bug01` (`synthetic-addr-key-leak`)

Constructs a concrete valid post-`init` initiator `PqParty` (`bug01StA1`), 1-byte plaintext
`bug01Plaintext`, and 64-byte all-zero send seed `bug01SendSeed`, proving:
1. `bug01SendSeed_terminates`: `Mlkem768FromSeedTerminates bug01SendSeed` (3 SHAKE-128 blocks).
2. `bug01_stA1_in_domain`: `PqxdhPartyInSpecDomain realPEParams bug01StA1`.
3. `bug01_send_exec_and_ne`: `cliExecPre` holds for `bug01Hops` and the mutated `cliExecEval`
   outcome strictly differs from `pqxdhExpectedOutcome` (`32 < 36 < 128` wire payload bytes).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1b.Bug01Witness

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (bytesOfString initFsState)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.MLKEM (
  Mlkem768FromSeedTerminates Shake128MatrixTerminates Shake128SeedTerminates
  parseRej12Candidates shake128FirstBlocks
)
open CryptoGames.SHA3 (sha3_512List)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey KeyPair OutgoingTripleRatchet PublicKey SessionState
  ShaCompress SignalMessage currentVersion
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (spqrDeps spqrHkdfWith spqrV1)
open CryptoVerification.E2E (
  Bytes RecordExtras firstMessageBody keyPairOf pqxdhSpqrSession serializedPartyAddresses wirePrekey
)
open CryptoVerification.SignalSession (
  Cmd Inputs PqParty PqxdhPartyInSpecDomain cliProcessInputs observe partyAddress
  pqSendInputs pqSendModel pqxdhExpectedOutcome realCrypto realPEParams realPqxdhPrims
)
open CryptoVerification.SignalSession.FirstMessage (
  spqrPq_firstMessage_send_recv spqrPq_sendPanics_false_of_send_some
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  topStateTight_length_le topStateTight_send
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.PoolAlloc3 (PoolSerializeBounded)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (PoolDeserializeBounded)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (sessDec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps coinsTapePad)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (SignalMessageBuilder otrEncryptPureWith)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrSendSampleNttTerminates)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps)
open LibsignalBinary.Proofs.Cli.RatchetDefs (ratchetEncDom ratchetEncEval ratchetEncFinish)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt (ratchetEncFullDom)
open LibsignalBinary.Proofs.Cli.MainDeps (concreteStoresSpqrOps hrmStackMax)
open LibsignalBinary.Proofs.Cli.MainRunDefs (cliRunDom cliRunEval cmSerializedLen encodeSendWire)
open LibsignalBinary.Proofs.Cli.MainBridge2 (
  reachPqFor_topStateTight serviceIdParse_validCliName validCliAddress_of_pair
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  dirValidRead_pqInputsFor reachPqFor_encodeRecord_le_1209331_of_eq
  reachPqFor_session_clone_bounds sessionDataBounded_of_parts
  sessionDataParts_applyOtrProto sessionDataParts_reachPqFor
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  commit_peer_session_fsView_for evalLoadSession_pqInputsFor ext_dirValidRead_nil
  storesEval_pqInputsFor
)
open LibsignalBinary.Proofs.Cli.MainBridge8 (
  cliExecEval cliExecPre cliExec_valid_of_run cmdEffInput cmdToCallVal
  concreteHrmModelOps defaultHrmModelOps reachPqFor_senderChainClamped
  sessDeserBounded_pqInputsFor signalMessage_new_len_le
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  PqxdhPartyInSpecDomainFor ReachablePqxdhSessionFor addrOfParty
  pqSendInputsFor_partyAddress pqxdhPartyInSpecDomainFor_partyAddress_iff
  reachablePqxdhSessionFor_partyAddress_iff validAddressPair_partyAddress
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (
  cliAddEpochMaxPhys cliAddEpochMaxSlots cliCallocStack cliDecodeMaxPhys cliDecodeMaxSlots
  cliHookStack cliKeyCodecPhys cliKeyCodecSlots cliProtocolOps cliSessCodecPhys
  cliSessCodecSlots cliSpqrSendBudgets
)
open LibsignalBinary.Proofs.Cli.LinkPureLaws (cliProtocolFullLawsFor_holds)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (sha3_512Fast sha3_512Fast_eq)
open BugInjection.Proofs.Computational.Tier1b.RoundtripRefute (
  firstMessageBody_ne_of_serialized_len_lt signalMessage_serialized_len_lt_of_addr_len_lt
)
open BugInjection.Proofs.Computational.Tier1b.WitnessCommon (
  checkBlocksTerm checkBlocksTerm_sound ratchetEnc_send_reachable_ok session_encrypt_ok_local
  spqr_sendPanicsB_of_send_some spqr_send_terminates_initA spqr_send_to_pad64
  stdBundleB stdGA stdMeA stdStA1 stdTInit stdX stdXA std_init_spec std_stA1_in_domain
)

/-! ## 1. Mutated `SignalMessage::new` Builder & `Bug01` Model Ops -/

/-- Pure specification of `Synthetic/Bug01`'s mutated `SignalMessage::new`, which writes the
32-byte MAC key into the wire `addresses` field instead of `serializedAddrs`. -/
@[expose] def bug01SignalMessageNew (F : ShaCompress) : SignalMessageBuilder :=
  fun ver macKey _serializedAddrs srk counter prevCounter ct localIk remoteIk pqMsg =>
    SignalMessage.new F protoSignalCodec ver macKey (some (keyToBytes32 macKey))
      srk counter prevCounter ct localIk remoteIk pqMsg

/-- `CliProtocolModelOps` for `Bug01`. -/
@[expose] noncomputable def bug01ProtocolOps : CliProtocolModelOps :=
  { cliProtocolOps with
    allowSampleNttExcuse := False
    allowSignalMsgVerifyMac := False
    spqrRecvTerminates := fun _ _ => False }

/-- `CliStoresSpqrOps` for `Bug01` using `bug01SignalMessageNew`. -/
@[expose] noncomputable def bug01StoresSpqrOps : CliStoresSpqrOps :=
  concreteStoresSpqrOps sessDec sessEnc PoolDeserializeBounded PoolSerializeBounded
    cliSpqrSendBudgets cliSessCodecPhys cliSessCodecSlots cliKeyCodecPhys cliKeyCodecSlots
    cliDecodeMaxPhys cliDecodeMaxSlots cliAddEpochMaxPhys cliAddEpochMaxSlots
    cliCallocStack cliHookStack bug01SignalMessageNew

/-- Closed HRM stack bound for `Bug01`. -/
@[expose] noncomputable def bug01HrmStack : Nat :=
  hrmStackMax bug01ProtocolOps bug01StoresSpqrOps

/-- `CliHrmModelOps` for `Bug01`. -/
@[expose] noncomputable def bug01Hops : CliHrmModelOps :=
  defaultHrmModelOps bug01ProtocolOps bug01StoresSpqrOps bug01HrmStack

/-! ## 2. 3-Block `Mlkem768FromSeedTerminates` Certificate for the All-Zero 64-Byte Seed -/

/-- Concrete 64-byte send coin seed (`0x00^64`). -/
@[expose] def bug01SendSeed : List.Vector (BitVec 8) 64 :=
  ⟨List.replicate 64 0#8, by decide⟩

private def bug01RhoLit : List (BitVec 8) :=
  [0x6d#8, 0x3a#8, 0xe4#8, 0x06#8, 0x76#8, 0x3c#8, 0x50#8, 0x45#8,
   0x7d#8, 0x14#8, 0x81#8, 0x40#8, 0x2a#8, 0xaf#8, 0xc7#8, 0xe2#8,
   0x3f#8, 0x43#8, 0xf9#8, 0xd1#8, 0xd7#8, 0xc0#8, 0xaf#8, 0x70#8,
   0x60#8, 0xac#8, 0x1d#8, 0xaa#8, 0x9e#8, 0xcb#8, 0x0e#8, 0x67#8]

private theorem bug01_rho_fast_eq :
    (sha3_512Fast (bug01SendSeed.toList.take 32 ++ [3#8])).take 32 = bug01RhoLit := by rfl_kernel

private theorem bug01_mat_3blk_ok :
    (List.range 3).all (fun i =>
      (List.range 3).all (fun j =>
        checkBlocksTerm 3 (bug01RhoLit ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]))) = true := by
  rfl_kernel

/-- Certifies `Mlkem768FromSeedTerminates bug01SendSeed` in 3 SHAKE-128 blocks per entry. -/
theorem bug01SendSeed_terminates : Mlkem768FromSeedTerminates bug01SendSeed := by
  have hrho : (sha3_512List (bug01SendSeed.toList.take 32 ++ [3#8])).take 32 = bug01RhoLit := by
    rw [← sha3_512Fast_eq]; exact bug01_rho_fast_eq
  unfold Mlkem768FromSeedTerminates Shake128MatrixTerminates
  dsimp only; rw [hrho]; intro i j hi hj
  have hrow := List.all_eq_true.mp bug01_mat_3blk_ok i (List.mem_range.mpr hi)
  have hent := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  rw [show bug01RhoLit.take 32 = bug01RhoLit by decide]
  exact checkBlocksTerm_sound (by decide) hent

/-- `SpqrSendSampleNttTerminates` on any fresh `.a2b` `spqrV1Init` state with `bug01SendSeed`. -/
theorem bug01_spqr_send_terminates (pqr0 : BitVec 256) :
    SpqrSendSampleNttTerminates realCrypto.F
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)
      (coinsTapePad bug01SendSeed.toList) :=
  spqr_send_terminates_initA bug01SendSeed_terminates pqr0

/-! ## 3. Concrete Post-`init` `PqParty` Witness (`bug01StA1`) & `send` Separation -/

/-- Concrete `RecordExtras` for Alice's post-`init` session. -/
@[expose] noncomputable def bug01XA : RecordExtras := stdXA

/-- Concrete `GhostState` for Alice's post-`init` session. -/
@[expose] noncomputable def bug01GA : GhostState Bytes := stdGA

/-- Concrete post-`init` initiator `PqParty` for `Synthetic/Bug01`. -/
@[expose] noncomputable def bug01StA1 : PqParty := stdStA1

/-- Concrete 1-byte plaintext (`"A"`). -/
@[expose] def bug01Plaintext : List (BitVec 8) := [0x41#8]

/-- Concrete `send` CLI input for `Synthetic/Bug01`. -/
@[expose] noncomputable def bug01SendInp : Inputs :=
  pqSendInputs realPEParams bug01StA1 bug01Plaintext bug01SendSeed

/-- `bug01SendInp.argv` matches `Cmd.send (partyAddress .B)`. -/
theorem bug01SendInp_argv : bug01SendInp.argv = (Cmd.send (partyAddress .B)).argv := rfl

/-- `bug01StA1` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem bug01_stA1_in_domain : PqxdhPartyInSpecDomain realPEParams bug01StA1 := std_stA1_in_domain

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec
  CryptoVerification.LibsignalSpqrV1.spqrV1Init

/-- Main pure witness theorem for `Synthetic/Bug01`: `cliExecPre` holds for `bug01Hops` on
`bug01SendInp`, and `cliExecEval` strictly differs from `pqxdhExpectedOutcome`. -/
theorem bug01_send_exec_and_ne :
    let fs0 := initFsState (cliProcessInputs bug01SendInp)
    let cmd := Cmd.send (partyAddress .B)
    cliExecPre (cliRunDom bug01Hops) (cliRunEval bug01Hops) cmd fs0.entries
      bug01SendSeed.toList bug01Plaintext ∧
    cliExecEval (cliRunEval bug01Hops) cmd fs0 bug01SendSeed.toList bug01Plaintext ≠
      pqxdhExpectedOutcome realPEParams bug01SendInp
        (pqSendModel realPEParams bug01StA1 bug01Plaintext bug01SendSeed.toList) := by
  intro fs0 cmd
  have hpair := validAddressPair_partyAddress
  have hdom : PqxdhPartyInSpecDomainFor realPEParams (partyAddress .A) (partyAddress .B) bug01StA1 :=
    pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bug01_stA1_in_domain
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨pA, ck0, pqr0, ephA, hinit, hparty, hepoch, hsess⟩ := std_init_spec
  change bug01GA.party = .A at hparty
  change bug01GA.epoch = 0 at hepoch
  change bug01GA.session = _ at hsess
  obtain ⟨stA_pq1, salt1, pqMsg1, _, hSpqrSend, hpqLen, _⟩ :=
    spqrPq_firstMessage_send_recv realPEParams pqr0 bug01SendSeed
  have hSpqrSendPan := spqrPq_sendPanics_false_of_send_some realPEParams
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0) bug01SendSeed.toList hSpqrSend
  have h64 : 64 ≤ bug01SendSeed.toList.length := by decide
  have hpad : (spqrV1 realCrypto.F realPqxdhPrims.K).send
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) (coinsTapePad bug01SendSeed.toList) =
      some (stA_pq1, salt1, pqMsg1) :=
    spqr_send_to_pad64 realCrypto.F realPqxdhPrims.K _ _ h64 hSpqrSend
  have hpan_b : CryptoVerification.LibsignalSpqrV1.sendPanicsB
      (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) (coinsTapePad bug01SendSeed.toList) = false :=
    spqr_sendPanicsB_of_send_some realPEParams _ _ h64 hSpqrSend
  have hR : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      stdMeA bug01XA bug01GA :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr
      (.initiate stdX .A stdMeA stdBundleB stdTInit stdXA stdGA hinit)
  have hotr_extr := hlaws.otrExtract_ofSession bug01XA bug01GA (reachPqFor_senderChainClamped hR)
  set idA_key : IdentityKey := ⟨(keyPairOf realPEParams.C stdMeA.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨stdBundleB.idPub⟩⟩
  set otr0 : OutgoingTripleRatchet (List (BitVec 8)) :=
    ⟨ephA, ⟨pA.2, 0#32⟩, 0, (pqxdhSpqrSession realPEParams).init .a2b pqr0,
      currentVersion, idA_key, idB_key⟩
  have hotr_eq : bug01ProtocolOps.otrExtract (.ofSession (pqSessionOf bug01XA bug01GA)) =
      .ok otr0 := by dsimp only [bug01ProtocolOps]; rw [hotr_extr, hsess]; rfl
  set mk := ((⟨pA.2, 0#32⟩ : CryptoGames.LibsignalSession.ChainKey).messageKeys
    realCrypto.F).generateKeys realCrypto.F salt1
  set ctext := CryptoGames.LibsignalSession.aesCbcEncrypt realCrypto.E mk.cipherKey mk.iv
    bug01Plaintext
  set addrsClean := serializedPartyAddresses
    CryptoVerification.LibsignalTripleRatchetRepr.uuidTryParse .A .B
  set smClean := SignalMessage.new realCrypto.F protoSignalCodec currentVersion mk.macKey
    addrsClean ephA.publicKey 0#32 0#32 ctext idA_key idB_key pqMsg1
  set smBug := SignalMessage.new realCrypto.F protoSignalCodec currentVersion mk.macKey
    (some (keyToBytes32 mk.macKey)) ephA.publicKey 0#32 0#32 ctext idA_key idB_key pqMsg1
  set otr1 : OutgoingTripleRatchet (List (BitVec 8)) :=
    { otr0 with
      senderChainKey := ⟨CryptoGames.HKDF.bytesToKey32
        (CryptoGames.Ratchet.chainHmac realCrypto.F pA.2 CryptoGames.Ratchet.chainKeySeed), 1#32⟩
      pqrState := stA_pq1 }
  have hotr_eval_any : ∀ serAddrs,
      bug01StoresSpqrOps.otrEncryptEval realCrypto.F realPqxdhPrims.K otr0
        bug01Plaintext serAddrs (coinsTapePad bug01SendSeed.toList) = .ok (smBug, otr1) := by
    intro serAddrs; dsimp only [bug01StoresSpqrOps, concreteStoresSpqrOps]
    unfold otrEncryptPureWith bug01SignalMessageNew; dsimp only [otr0]; rw [hpad]; rfl
  have hnew_le : otr1.pqrState.length ≤ 286196 :=
    topStateTight_length_le _ _ (topStateTight_send _ _
      (by have ht := reachPqFor_topStateTight hR; rw [hsess] at ht; exact ht) hpad)
  have hsmBug_len : smBug.serialized.length ≤ bug01Plaintext.length + 512 :=
    signalMessage_new_len_le (by omega : pqMsg1.length ≤ 64)
      (by rintro _ ⟨rfl⟩; simp [keyToBytes32])
  have hsmBug_lt_clean : smBug.serialized.length < smClean.serialized.length := by
    have haEq : addrsClean = some (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
        (partyAddress .A) (partyAddress .B)) :=
      LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor_eq_serializeAddresses
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)
        (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .B)
    have haLen : (LibsignalBinary.Proofs.Cli.AddressParamDefs.serializeAddresses
        (partyAddress .A) (partyAddress .B)).length = 36 := by decide
    dsimp only [smBug, smClean]; rw [haEq]
    exact signalMessage_serialized_len_lt_of_addr_len_lt realCrypto.F currentVersion mk.macKey
      (keyToBytes32 mk.macKey) _ (by rw [haLen]; simp [keyToBytes32])
      (by rw [haLen]; decide) ephA.publicKey 0#32 0#32 ctext idA_key idB_key pqMsg1
  have hpend0 : bug01GA.session.pendingPreKey = true := by rw [hsess]; rfl
  have hrem0 : bug01GA.session.remoteIdentity = some idB_key := by rw [hsess]; rfl
  have hsc0 : bug01GA.session.senderChain = some ⟨ephA, ⟨pA.2, 0#32⟩⟩ := by rw [hsess]; rfl
  set sA1 := { bug01GA.session with
    senderChain := some ⟨ephA, ⟨CryptoGames.HKDF.bytesToKey32
      (CryptoGames.Ratchet.chainHmac realCrypto.F pA.2 CryptoGames.Ratchet.chainKeySeed), 1#32⟩⟩
    pqRatchetState := stA_pq1 }
  have hsA1_eq : { (((SessionState.new currentVersion idA_key idB_key pA.1
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
      ⟨stdBundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain ephA
      ⟨CryptoGames.HKDF.bytesToKey32
        (CryptoGames.Ratchet.chainHmac realCrypto.F pA.2 CryptoGames.Ratchet.chainKeySeed), 1#32⟩
      ).setUnacknowledgedPreKeyMessage with pqRatchetState := stA_pq1 } = sA1 := by
    dsimp only [sA1]; rw [hsess]; rfl
  have hga1_eq : LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto otr1
      (.ofSession (pqSessionOf bug01XA bug01GA)) =
      .ofSession (pqSessionOf bug01XA { bug01GA with session := sA1 }) := by
    simp [LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrProto,
      LibsignalBinary.Proofs.Cli.ExtDepsProtocol3.applyOtrChain,
      ProtoSessionData.ofSession, pqSessionOf,
      LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoChainData.ofSenderChain,
      hsc0, sA1, otr1]
  let kybPay : Option CryptoGames.LibsignalSessionApi.KyberPayload :=
    bug01XA.kyber.map fun k => ⟨k.preKeyId, k.ciphertext⟩
  set pksmBug := CryptoGames.LibsignalSessionApi.PreKeySignalMessage.new currentVersion
    bug01XA.localRegistrationId bug01XA.pending.preKeyId bug01XA.pending.signedPreKeyId
    kybPay bug01XA.pending.baseKey idA_key smBug
  have hR1 : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      stdMeA bug01XA { bug01GA with session := sA1, epoch := 1 } := by
    have hsend := ReachablePqxdhSessionFor.send bug01Plaintext bug01SendSeed.toList hR
      (by have := reachPqFor_encodeRecord_le_1209331_of_eq hR rfl; omega)
    have hmod_step : ((LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor
        realPEParams (partyAddress .A) (partyAddress .B)).send bug01GA bug01Plaintext
        bug01SendSeed.toList).1 = { bug01GA with session := sA1, epoch := 1 } := by
      have hEnc := session_encrypt_ok_local realCrypto protoSignalCodec
        (pqxdhSpqrSession realPEParams) idA_key idB_key ⟨stdBundleB.spkPub⟩ ck0 pA ephA ⟨pA.2, 0#32⟩
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) stA_pq1 salt1 pqMsg1 bug01Plaintext
        bug01SendSeed.toList addrsClean rfl hSpqrSend hSpqrSendPan
      unfold CryptoGames.LibsignalSession.Params.send
      rw [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress,
        show (CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs bug01GA.party =
          addrsClean by rw [hparty]; rfl]
      dsimp only [CryptoVerification.E2E.pqxdhSessionParams]
      rw [show realPEParams.C = realCrypto from rfl, hsess, hEnc]
      have hsi : bug01GA.party.sendsIn 0 = false := by rw [hparty]; decide
      simp only [hepoch, hsi, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (fun s => { bug01GA with session := s, epoch := 1 }) hsA1_eq
    rwa [hmod_step] at hsend
  obtain ⟨hpre, _, _, _, hev⟩ := ratchetEnc_send_reachable_ok
    bug01ProtocolOps bug01StoresSpqrOps bug01Hops bug01StA1 stdMeA idA_key idB_key bug01XA bug01GA
    bug01Plaintext bug01SendSeed otr0 otr1 (fun _ => smBug) sA1 1
    rfl bug01_stA1_in_domain hR hR1 (by decide) hpend0 hrem0 rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl ⟨bug01HrmStack, rfl⟩ hotr_eq (by rw [hsess]; rfl)
    hotr_eval_any (fun _ _ => hsmBug_len) hpan_b (fun _ => trivial) (Or.inr (bug01_spqr_send_terminates pqr0))
    hnew_le hga1_eq
  refine ⟨hpre, ?_⟩
  rw [show cliExecEval (cliRunEval bug01Hops) cmd fs0 bug01SendSeed.toList bug01Plaintext = _ from hev]
  let stA2 : PqParty :=
    { bug01StA1 with peerId := some idB_key, session := some (bug01XA, { bug01GA with session := sA1 }) }
  have hSendMod : pqSendModel realPEParams bug01StA1 bug01Plaintext bug01SendSeed.toList =
      some (some (stA2, wirePrekey :: firstMessageBody bug01XA bug01GA.session smClean)) := by
    have hEnc := session_encrypt_ok_local realCrypto protoSignalCodec
      (pqxdhSpqrSession realPEParams) idA_key idB_key ⟨stdBundleB.spkPub⟩ ck0 pA ephA ⟨pA.2, 0#32⟩
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) stA_pq1 salt1 pqMsg1 bug01Plaintext
      bug01SendSeed.toList addrsClean rfl hSpqrSend hSpqrSendPan
    unfold pqSendModel
    rw [show bug01StA1.session = some (bug01XA, bug01GA) from rfl]; dsimp only
    rw [show (CryptoVerification.E2E.pqxdhSessionParams realPEParams).sendAddrs bug01GA.party =
        addrsClean by rw [hparty]; rfl,
      show realPEParams.C = realCrypto from rfl, hsess, hEnc]; dsimp only
    have hrem : ((((SessionState.new currentVersion idA_key idB_key pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
        ⟨stdBundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage).remoteIdentity =
        some idB_key := rfl
    have hpend : ((((SessionState.new currentVersion idA_key idB_key pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
        ⟨stdBundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage).pendingPreKey =
        true := rfl
    rw [hrem]; dsimp only
    have htr : bug01StA1.trusts idB_key = true := by simp [bug01StA1, stdStA1, PqParty.trusts, idB_key]
    simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpend]
    dsimp only [stA2]; rw [← hsess]
    exact congrArg (fun s => some (some ({ bug01StA1 with
      peerId := some idB_key, session := some (bug01XA, { bug01GA with session := s }) },
      wirePrekey :: firstMessageBody bug01XA bug01GA.session smClean))) hsA1_eq
  rw [hSendMod]; unfold pqxdhExpectedOutcome observe; dsimp only [Option.map]
  intro hEq; injection hEq with _ hStdout _
  have hBugWire : encodeSendWire (.preKey pksmBug smBug.addresses) =
      wirePrekey :: firstMessageBody bug01XA bug01GA.session smBug := by
    dsimp only [encodeSendWire, pksmBug, firstMessageBody]; rw [hsess]; rfl
  change encodeSendWire (.preKey pksmBug smBug.addresses) = _ at hStdout
  rw [hBugWire] at hStdout; injection hStdout with _ hBody
  exact firstMessageBody_ne_of_serialized_len_lt bug01XA bug01GA.session smBug smClean
    hsmBug_lt_clean hBody

end BugInjection.Proofs.Computational.Tier1b.Bug01Witness

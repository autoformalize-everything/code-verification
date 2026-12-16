/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
public import LibsignalBinary.Proofs.Protocol.Pqxdh1a
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1
public import LibsignalBinary.Proofs.Protocol.SessionEncode1
public import LibsignalBinary.Proofs.Protocol.SessionRecord1
public import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
public import LibsignalBinary.Proofs.Cli.Spec
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
public import LibsignalBinary.Proofs.Cli.RatchetDefs
public import LibsignalBinary.Proofs.Cli.LinkBudgets
public import BugInjection.Proofs.Computational.Tier1a.CryptoFast
public import BugInjection.Proofs.Computational.Tier1a.FastPEParams
public import BugInjection.Proofs.Computational.Tier1a.KyberFacts
public import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
public import BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail
public import BugInjection.Proofs.Computational.Tier1a.Bug02Accept
public import BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept
public import BugInjection.Proofs.Computational.Tier1a.Bug19CreateChain
public import BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk
public import BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMk
public import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkem

/-!
# Certified Receive-Path Pure Evaluators & Divergence Lemmas (`RecvMutPure`)

Image-free (`0` `Symbolic.*`) fast certified mirror evaluators and
`decide +kernel` witness evaluation/divergence lemmas for all 9 Tier 1a
receive-path bugs.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1a.RecvMutPure

open Arm64.Process (bytesOfString)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HKDF (bytesToKey32 hkdfExpand)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey KeyPair MessageKeyGenerator MessageType PrivateKey
  PublicKey RatchetState ShaCompress SignalMessage SignalProtocolError
  TripleRatchet aesCbcDecrypt
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.MLKEM (kyber1024Decaps kyber1024DecapsVec)
open CryptoGames.Ratchet (clampScalar whisperRatchetInfo)
open CryptoGames.RFC7748 (x25519Pubkey)
open CryptoVerification.E2E (encodeRecordUnderExtras keyPairOf)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  initialState libsignalSpqrParams recv recvKeyToSalt? spqrDeps spqrHkdfWith
)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (partyAddress realCrypto realPqxdhPrims)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (pksmParse)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (publicKeyIsCanonicalPure)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (hkdfExtractRawBytes)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (hmacWith_length)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoSessionData)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (pqxdhAcceptEval pqxdhDeriveKeys)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (createChainEval)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (sessEnc)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (clearPending promoteMatch)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (trExtract trSessionAfter)
open LibsignalBinary.Proofs.Cli.Spec (pqSessionOf)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  decodeIdentityKey serializeProtocolAddresses
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  applyTrProto consumeMessageKey_seed_len_lt evalMkgGenerateKeys
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  evalDhRatchetStep evalIsSelfSend evalTryDecryptWithState
)
open LibsignalBinary.Proofs.Cli.LinkBudgets (cliSpqrInitB2A)
open BugInjection.Proofs.Computational.Tier1a.CryptoFast (
  x25519PubFast x25519PubFast_eq x25519RefFast x25519RefFast_eq
)
open BugInjection.Proofs.Computational.Tier1a.FastPEParams (
  partyAddrsAB sha256CompressFast sha256CompressFast_eq
)
open BugInjection.Proofs.Computational.Tier1a.KyberFacts
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkem (mlkem768Hybrid mlkem768Hybrid_eq)
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant (pqxdhBobEvalOf)
open BugInjection.Proofs.Computational.Tier1a.PqxdhAcceptTail (pqxdhPatchAcceptEval)
open BugInjection.Proofs.Computational.Tier1a.Bug02Accept (Bug02HappyDom bug02AcceptEval)
open BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept (
  SmallSubgroupHappyDom smallSubgroupAcceptEval
)
open BugInjection.Proofs.Computational.Tier1a.Bug19CreateChain (bug19CreateChainEval)
open BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk (bug22ConsumeMkEval)
open BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMk (bug20ConsumeMkEval)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  aliceIdPub baseKey0 bobIdPriv bobIdPub bobSkippedTriple cleanBobWhisperPair
  cleanMsg0 cleanMsg20_0 cleanMsgOpk0 clean_cleanMsg0_isSome highBitBaseKey0
  highBitMsg0 opk3Priv opk3Pub optOptGet recvCoins0 recvCoins1b recvCoinsWeak
  splicedMsgWeak spk7Priv spk7Pub
)

/-! ## 1. `consumeMk_seed_len_lt` Proofs, `spqrInitB2AFast`, & `kyberDecapsListFast` -/

theorem bug22ConsumeMk_seed_len_lt (F : ShaCompress) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    {rs rs' : RatchetState} {mkg : MessageKeyGenerator}
    (hseed : ∀ rc ∈ rs.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hok : bug22ConsumeMkEval F theirEk ck counter msgType rs = (.ok mkg, rs')) :
    mkg.seed.length < 2 ^ 61 := by
  unfold bug22ConsumeMkEval at hok
  split at hok
  · split at hok
    · split at hok
      · injection hok with h1 _; injection h1 with hm; subst hm
        have : (ck.messageKeys F).seed.length = 32 := hmacWith_length F _ _
        omega
      · exact consumeMessageKey_seed_len_lt F theirEk ck counter msgType hseed hok
    · exact consumeMessageKey_seed_len_lt F theirEk ck counter msgType hseed hok
  · exact consumeMessageKey_seed_len_lt F theirEk ck counter msgType hseed hok

theorem bug20ConsumeMk_seed_len_lt (F : ShaCompress) (theirEk : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    {rs rs' : RatchetState} {mkg : MessageKeyGenerator}
    (hseed : ∀ rc ∈ rs.receiverChains, ∀ g ∈ rc.messageKeys, g.seed.length < 2 ^ 61)
    (hok : bug20ConsumeMkEval F theirEk ck counter msgType rs = (.ok mkg, rs')) :
    mkg.seed.length < 2 ^ 61 := by
  unfold bug20ConsumeMkEval at hok
  split at hok
  · cases hidx : rs.receiverChains.findIdx? (fun c => c.senderRatchetKey == theirEk) with
    | none => simp [hidx] at hok
    | some idx =>
      rw [hidx] at hok; dsimp only at hok
      cases hrc : rs.receiverChains[idx]? with
      | none => simp [hrc] at hok
      | some rc =>
        rw [hrc] at hok; dsimp only at hok
        cases hk : rc.messageKeys.find? (fun k => k.counter == counter) with
        | none => simp [hk] at hok
        | some k =>
          rw [hk] at hok; injection hok with h1 _; injection h1 with hm; subst hm
          exact hseed rc (List.mem_of_getElem? hrc) k (List.mem_of_find?_eq_some hk)
  · exact consumeMessageKey_seed_len_lt F theirEk ck counter msgType hseed hok

noncomputable def spqrInitB2AFast (unauth : Bool) (authKey : List (BitVec 8)) : List (BitVec 8) :=
  match initialState (spqrDeps sha256CompressFast mlkem768Hybrid)
      (libsignalSpqrParams unauth .b2a (bytesToKey32 authKey)) with
  | .ok st => st
  | .error _ => []

theorem spqrInitB2AFast_eq (unauth : Bool) (authKey : List (BitVec 8)) :
    spqrInitB2AFast unauth authKey = cliSpqrInitB2A unauth authKey := by
  unfold spqrInitB2AFast cliSpqrInitB2A; rw [sha256CompressFast_eq, mlkem768Hybrid_eq]; rfl

noncomputable def kyberDecapsListFast (sk ct : List (BitVec 8)) : List (BitVec 8) :=
  if sk == compKyberSk then
    if ct == compKyberCt0 then compKyberSs0
    else if ct == compKyberCt1 then compKyberSs1
    else if ct == compKyberCt2 then compKyberSs2
    else kyber1024Decaps sk ct
  else kyber1024Decaps sk ct

private theorem kyberDecapsListFast_eq : kyberDecapsListFast = kyber1024Decaps := by
  rcases kyber1024Decaps_compSk_ct with ⟨hd0, hd1, hd2⟩
  funext sk ct; unfold kyberDecapsListFast
  exact ite_beq_eq fun hsk => ite3_beq_eq
    (fun hc => (hsk ▸ hc ▸ hd0).symm) (fun hc => (hsk ▸ hc ▸ hd1).symm)
    (fun hc => (hsk ▸ hc ▸ hd2).symm)

/-! ## 2. Fast Mirror Evaluators (Provably Equal to Real `F`/`K`/`x25519`) -/

def createChainEvalCoreFast (salt? : Option (List (BitVec 8)))
    (theirRk : PublicKey) (ourPriv : PrivateKey) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey) :=
  let dhBytes := (x25519RefFast ourPriv.bytes theirRk.bytes).toList
  if dhBytes == List.replicate 32 0#8 then .error .invalidKeyAgreement
  else
    let okm := hkdfExpand sha256CompressFast
      (hkdfExtractRawBytes sha256CompressFast salt? dhBytes) whisperRatchetInfo 64
    .ok (okm.take 32, ⟨bytesToKey32 ((okm.drop 32).take 32), 0#32⟩)

def createChainEvalFast (rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey) :=
  createChainEvalCoreFast (some rk) theirRk ourPriv

theorem createChainEvalFast_eq : createChainEvalFast = createChainEval realCrypto.F := by
  funext _ _ _; unfold createChainEvalFast createChainEvalCoreFast createChainEval
  rw [x25519RefFast_eq, sha256CompressFast_eq]; rfl

def bug19CreateChainEvalFast (_rk : List (BitVec 8)) (theirRk : PublicKey) (ourPriv : PrivateKey) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey) :=
  createChainEvalCoreFast none theirRk ourPriv

theorem bug19CreateChainEvalFast_eq :
    bug19CreateChainEvalFast = bug19CreateChainEval realCrypto.F := by
  funext _ _ _; unfold bug19CreateChainEvalFast createChainEvalCoreFast bug19CreateChainEval
  rw [x25519RefFast_eq, sha256CompressFast_eq]; rfl

noncomputable def pqxdhAcceptCoreFast (canPk? : Option PublicKey) (dh4Pk : PublicKey)
    (pfx : List (BitVec 8)) (checkSkLen : Bool)
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair) (theirIk : IdentityKey)
    (theirEk : PublicKey) (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  if canPk?.any (fun pk => !publicKeyIsCanonicalPure pk) then
    .error (.invalidMessage .preKey .decryptionFailed)
  else
    let z32 := List.replicate 32 0#8
    let dh1 := (x25519RefFast ourSpkKp.privateKey.bytes theirIk.publicKey.bytes).toList
    if dh1 == z32 then .error .invalidKeyAgreement
    else
      let dh2 := (x25519RefFast ourIdSk.bytes theirEk.bytes).toList
      if dh2 == z32 then .error .invalidKeyAgreement
      else
        let dh3 := (x25519RefFast ourSpkKp.privateKey.bytes theirEk.bytes).toList
        if dh3 == z32 then .error .invalidKeyAgreement
        else
          let base := pfx ++ dh1 ++ dh2 ++ dh3
          let secPre? : Option (List (BitVec 8)) :=
            match ourOpkKp with
            | none => some base
            | some opk =>
              let dh4 := (x25519RefFast opk.privateKey.bytes dh4Pk.bytes).toList
              if dh4 == z32 then none else some (base ++ dh4)
          match secPre? with
          | none => .error .invalidKeyAgreement
          | some secPre =>
            match ctBs with
            | [] => .error .noKeyTypeIdentifier
            | b0 :: ctRest =>
              if b0 != 8#8 then .error (.badKeyType b0)
              else if (b0 :: ctRest).length != 1569 then .error (.badKeyLength (b0 :: ctRest).length)
              else if checkSkLen && kpkSec.length != 3168 then .error (.badKeyLength kpkSec.length)
              else .ok (pqxdhDeriveKeys sha256CompressFast (secPre ++ kyberDecapsListFast kpkSec ctRest))

noncomputable def pqxdhAcceptEvalFast (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  pqxdhAcceptCoreFast (some theirEk) theirEk (List.replicate 32 0xff#8) false
    ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp

theorem pqxdhAcceptEvalFast_eq :
    pqxdhAcceptEvalFast = pqxdhAcceptEval realCrypto.F kyber1024Decaps := by
  funext _ _ _ theirEk _ ctBs ourOpkKp
  unfold pqxdhAcceptEvalFast pqxdhAcceptCoreFast pqxdhAcceptEval
  rw [x25519RefFast_eq, sha256CompressFast_eq, kyberDecapsListFast_eq]
  cases ourOpkKp with
  | none =>
    cases ctBs <;>
      simp only [Option.any, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    rfl
  | some opk =>
    cases ctBs <;>
      by_cases h4 : ((CryptoGames.RFC7748.x25519Ref opk.privateKey.bytes theirEk.bytes).toList ==
        List.replicate 32 0#8) = true <;>
      simp only [Option.any, Bool.false_and, Bool.false_eq_true, h4, ↓reduceIte]
    rfl

noncomputable def pqxdhPatchAcceptEvalFast (checkIk dh4Ik : Bool)
    (ourIdSk : PrivateKey) (ourSpkKp : KeyPair) (theirIk : IdentityKey)
    (theirEk : PublicKey) (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  pqxdhAcceptCoreFast (some (if checkIk then theirIk.publicKey else theirEk))
    (if dh4Ik then theirIk.publicKey else theirEk) (List.replicate 32 0xff#8) false
    ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp

theorem pqxdhPatchAcceptEvalFast_eq (checkIk dh4Ik : Bool) :
    pqxdhPatchAcceptEvalFast checkIk dh4Ik =
      pqxdhPatchAcceptEval checkIk dh4Ik realCrypto.F kyber1024Decaps := by
  funext _ _ _ _ _ ctBs _
  unfold pqxdhPatchAcceptEvalFast pqxdhAcceptCoreFast pqxdhPatchAcceptEval
  rw [x25519RefFast_eq, sha256CompressFast_eq, kyberDecapsListFast_eq]
  cases ctBs <;> simp only [Option.any, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;> rfl

noncomputable def bug02AcceptEvalFast (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  pqxdhAcceptCoreFast (some theirEk) theirEk [] true
    ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp

theorem bug02AcceptEvalFast_eq :
    bug02AcceptEvalFast = bug02AcceptEval realCrypto.F kyber1024Decaps := by
  funext _ _ _ _ _ _ ourOpkKp
  unfold bug02AcceptEvalFast pqxdhAcceptCoreFast bug02AcceptEval
  rw [x25519RefFast_eq, sha256CompressFast_eq, kyberDecapsListFast_eq]
  cases ourOpkKp <;> simp only [Option.any, Bool.true_and, List.nil_append] <;> rfl

noncomputable def smallSubgroupAcceptEvalFast (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (theirIk : IdentityKey) (theirEk : PublicKey)
    (kpkSec ctBs : List (BitVec 8)) (ourOpkKp : Option KeyPair) :
    Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)) :=
  pqxdhAcceptCoreFast none theirEk (List.replicate 32 0xff#8) true
    ourIdSk ourSpkKp theirIk theirEk kpkSec ctBs ourOpkKp

theorem smallSubgroupAcceptEvalFast_eq :
    smallSubgroupAcceptEvalFast = smallSubgroupAcceptEval realCrypto.F kyber1024Decaps := by
  funext _ _ _ _ _ _ _
  unfold smallSubgroupAcceptEvalFast pqxdhAcceptCoreFast smallSubgroupAcceptEval
  rw [x25519RefFast_eq, sha256CompressFast_eq, kyberDecapsListFast_eq]
  simp only [Option.any, Bool.false_eq_true, Bool.true_and, ↓reduceIte]; rfl

def evalDhRatchetStepFast
    (ccEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (rs : RatchetState) (theirEk : PublicKey) (tape : List (BitVec 8)) :
    Option (RatchetState × ChainKey) :=
  match rs.senderChain with
  | none => none
  | some oldSc =>
    match ccEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | .error _ => none
    | .ok (rk1Bs, recvCk) =>
      if h32 : (tape.take 32).length = 32 then
        let clamped := clampScalar ⟨tape.take 32, h32⟩
        let newPriv : PrivateKey := ⟨clamped⟩
        let newPub : PublicKey := ⟨x25519PubFast clamped⟩
        match ccEval rk1Bs theirEk newPriv with
        | .error _ => none
        | .ok (rk2Bs, sendCk) =>
          let prevCtr := if oldSc.chainKey.index == 0#32 then 0#32 else oldSc.chainKey.index - 1#32
          let appended := rs.receiverChains ++ [⟨theirEk, some recvCk, []⟩]
          some ({ rs with
            rootKey := bytesToKey32 rk2Bs
            senderChain := some ⟨⟨newPub, newPriv⟩, sendCk⟩
            receiverChains := appended.drop (appended.length - 5)
            previousCounter := prevCtr }, recvCk)
      else none

private theorem pubKey_x25519PubFast_eq (cl : List.Vector (BitVec 8) 32)
    (hlen : (x25519Pubkey cl.toList).length = 32) :
    (⟨x25519PubFast cl⟩ : PublicKey) = ⟨⟨x25519Pubkey cl.toList, hlen⟩⟩ :=
  congrArg PublicKey.mk (Subtype.ext (congrArg Subtype.val (congrFun x25519PubFast_eq cl)))

private theorem evalDhRatchetStepFast_eq {pops : CliProtocolModelOps}
    {ccEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey)}
    (hcc : ccEval = pops.createChainEval) (hevict : pops.dhRatchetEvict = true)
    (rs : RatchetState) (theirEk : PublicKey) (tape : List (BitVec 8)) :
    evalDhRatchetStepFast ccEval rs theirEk tape = evalDhRatchetStep pops rs theirEk tape := by
  unfold evalDhRatchetStepFast evalDhRatchetStep; rw [hcc, hevict]; simp only [↓reduceIte]
  cases rs.senderChain with
  | none => rfl
  | some oldSc =>
    dsimp only
    cases pops.createChainEval (keyToBytes32 rs.rootKey) theirEk oldSc.ratchetKey.privateKey with
    | error _ => rfl
    | ok _ => dsimp only; split <;> [rw [pubKey_x25519PubFast_eq]; skip] <;> rfl

noncomputable def evalTryDecryptHsFast
    (ccEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (cmkEval : ShaCompress → PublicKey → ChainKey → BitVec 32 → MessageType →
      RatchetState → Except SignalProtocolError MessageKeyGenerator × RatchetState)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (serAddrs : Option (List (BitVec 8))) (selfSession : Bool)
    (tape : List (BitVec 8)) : HrmEval (List (BitVec 8) × ProtoSessionData) :=
  match trExtract sd selfSession with
  | .error _ => .err
  | .ok tr =>
    let chainStepOpt : Option (RatchetState × ChainKey) :=
      match (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
      | none => none
      | some (some ck) => some (tr.ratchet, ck)
      | some none => evalDhRatchetStepFast ccEval tr.ratchet sm.senderRatchetKey tape
    match chainStepOpt with
    | none => .err
    | some (rs1, ck) =>
      let (mkRes, rs2) :=
        cmkEval sha256CompressFast sm.senderRatchetKey ck sm.counter msgType rs1
      match mkRes with
      | .error .panic => .panic
      | .error _ => .err
      | .ok mkg =>
        match recv (spqrDeps sha256CompressFast mlkem768Hybrid)
            (spqrHkdfWith sha256CompressFast) tr.pqrState sm.pqRatchet with
        | .error (.panic _) => .panic
        | .error (.err _) => .err
        | .ok spqrOut =>
          match recvKeyToSalt? spqrOut.key with
          | none => .panic
          | some salt =>
            let mks := evalMkgGenerateKeys sha256CompressFast (.seed mkg) salt
            if !sm.verifyMacWithAddresses sha256CompressFast serAddrs
                tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
            else
              match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
                  (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
              | none => .err
              | some pt =>
                let tr' : TripleRatchet (List (BitVec 8)) :=
                  { tr with ratchet := rs2, pqrState := spqrOut.state }
                .ok (pt, { applyTrProto tr' (trSessionAfter sd) with
                  pendingPreKey := none, pendingKyberPreKey := none })

theorem evalTryDecryptHsFast_eq {pops : CliProtocolModelOps}
    {ccEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey)}
    {cmkEval : ShaCompress → PublicKey → ChainKey → BitVec 32 → MessageType →
      RatchetState → Except SignalProtocolError MessageKeyGenerator × RatchetState}
    (htr : pops.trExtract = trExtract) (htrs : pops.trSessionAfter = trSessionAfter)
    (hcc : ccEval = pops.createChainEval) (hcmk : cmkEval = pops.consumeMkEval)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hvmac : pops.verifyMacEval =
      (fun F sm ser sIk rIk mk => sm.verifyMacWithAddresses F ser sIk rIk mk) := by rfl)
    (sd : ProtoSessionData) (sm : SignalMessage) (msgType : MessageType)
    (sName : List (BitVec 8)) (sDev32 : BitVec 32)
    (rName : List (BitVec 8)) (rDev32 : BitVec 32)
    {serAddrs : Option (List (BitVec 8))} {selfSession : Bool}
    (haddrs : serAddrs = serializeProtocolAddresses uuidTryParse sName sDev32 rName rDev32)
    (hself : selfSession = evalIsSelfSend sd rName sName) (tape : List (BitVec 8)) :
    evalTryDecryptHsFast ccEval cmkEval sd sm msgType serAddrs selfSession tape =
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K pops sd sm msgType
        sName sDev32 rName rDev32 tape := by
  unfold evalTryDecryptHsFast evalTryDecryptWithState
  rw [htr, htrs, hcmk, hvmac, hcommit, haddrs, hself, sha256CompressFast_eq, mlkem768Hybrid_eq]
  dsimp only [realCrypto, realPqxdhPrims]
  cases trExtract sd (evalIsSelfSend sd rName sName) with
  | error _ => rfl
  | ok _ => dsimp only; rw [evalDhRatchetStepFast_eq hcc hevict]; simp only [↓reduceIte]; rfl

noncomputable def evalTryDecryptRatchetFast
    (ccEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (cmkEval : ShaCompress → PublicKey → ChainKey → BitVec 32 → MessageType →
      RatchetState → Except SignalProtocolError MessageKeyGenerator × RatchetState)
    (sd : ProtoSessionData) (sm : SignalMessage)
    (serAddrs : Option (List (BitVec 8))) (selfSession : Bool)
    (tape : List (BitVec 8)) : HrmEval (List (BitVec 8) × ProtoSessionData × IdentityKey) :=
  match trExtract sd selfSession with
  | .error _ => .err
  | .ok tr =>
    let chainStepOpt : Option (RatchetState × ChainKey) :=
      match (tr.ratchet.findReceiverChainKey sm.senderRatchetKey).toOption with
      | none => none
      | some (some ck) => some (tr.ratchet, ck)
      | some none => evalDhRatchetStepFast ccEval tr.ratchet sm.senderRatchetKey tape
    match chainStepOpt with
    | none => .err
    | some (rs1, ck) =>
      let (mkRes, rs2) :=
        cmkEval sha256CompressFast sm.senderRatchetKey ck sm.counter .whisper rs1
      match mkRes with
      | .error .panic => .panic
      | .error _ => .err
      | .ok mkg =>
        match recv (spqrDeps sha256CompressFast mlkem768Hybrid)
            (spqrHkdfWith sha256CompressFast) tr.pqrState sm.pqRatchet with
        | .error (.panic _) => .panic
        | .error (.err _) => .err
        | .ok spqrOut =>
          match recvKeyToSalt? spqrOut.key with
          | none => .panic
          | some salt =>
            let mks := evalMkgGenerateKeys sha256CompressFast (.seed mkg) salt
            if !sm.verifyMacWithAddresses sha256CompressFast serAddrs
                tr.remoteIdentityKey tr.localIdentityKey mks.macKey then .err
            else
              match aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey))
                  (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
              | none => .err
              | some pt =>
                let tr' : TripleRatchet (List (BitVec 8)) :=
                  { tr with ratchet := rs2, pqrState := spqrOut.state }
                .ok (pt, { applyTrProto tr' sd with
                  pendingPreKey := none, pendingKyberPreKey := none }, tr.remoteIdentityKey)

theorem evalTryDecryptRatchetFast_eq {pops : CliProtocolModelOps}
    {ccEval : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey)}
    {cmkEval : ShaCompress → PublicKey → ChainKey → BitVec 32 → MessageType →
      RatchetState → Except SignalProtocolError MessageKeyGenerator × RatchetState}
    (htr : pops.trExtract = trExtract)
    (hcc : ccEval = pops.createChainEval) (hcmk : cmkEval = pops.consumeMkEval)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hvmac : pops.verifyMacEval =
      (fun F sm ser sIk rIk mk => sm.verifyMacWithAddresses F ser sIk rIk mk) := by rfl)
    (sd : ProtoSessionData) (sm : SignalMessage)
    (sName : List (BitVec 8)) (sDev : BitVec 8) (rName : List (BitVec 8)) (rDev : BitVec 8)
    {serAddrs : Option (List (BitVec 8))} {selfSession : Bool}
    (haddrs : serAddrs = serializeProtocolAddresses uuidTryParse
      sName (sDev.zeroExtend 32) rName (rDev.zeroExtend 32))
    (hself : selfSession = evalIsSelfSend sd rName sName) (tape : List (BitVec 8)) :
    evalTryDecryptRatchetFast ccEval cmkEval sd sm serAddrs selfSession tape =
      LibsignalBinary.Proofs.Cli.RatchetDefs.evalTryDecryptWithState
        realCrypto.F realPqxdhPrims.K pops sd sm sName sDev rName rDev tape := by
  unfold evalTryDecryptRatchetFast LibsignalBinary.Proofs.Cli.RatchetDefs.evalTryDecryptWithState
  rw [htr, hcmk, hvmac, hcommit, haddrs, hself, sha256CompressFast_eq, mlkem768Hybrid_eq]
  dsimp only [realCrypto, realPqxdhPrims, evalIsSelfSend]
  cases decodeIdentityKey sd.localIdentityPublic <;>
    try (cases sd.remoteIdentityPublic.isEmpty <;> try (cases decodeIdentityKey sd.remoteIdentityPublic))
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, Except.map]
    cases trExtract sd _ with
    | error _ => rfl
    | ok _ =>
      dsimp only
      rw [show evalDhRatchetStepFast ccEval _ _ _ =
        LibsignalBinary.Proofs.Cli.RatchetDefs.evalDhRatchetStep pops _ _ _ from
        evalDhRatchetStepFast_eq hcc hevict _ _ _]; rfl

/-! ## 3. Shared Concrete Bob & Message Inputs -/

def aliceAddrName : List (BitVec 8) := bytesOfString (partyAddress .A).name
def aliceAddrDev : BitVec 8 := BitVec.ofNat 8 (partyAddress .A).device
def bobAddrName : List (BitVec 8) := bytesOfString (partyAddress .B).name
def bobAddrDev : BitVec 8 := BitVec.ofNat 8 (partyAddress .B).device

def aliceIk0 : IdentityKey := ⟨⟨aliceIdPub⟩⟩
def bobIk0 : IdentityKey := ⟨⟨bobIdPub⟩⟩
def bobIdSk0 : PrivateKey := ⟨clampScalar bobIdPriv⟩
def bobSpkKp0 : KeyPair := ⟨⟨spk7Pub⟩, ⟨clampScalar spk7Priv⟩⟩
def bobOpkKp0 : KeyPair := ⟨⟨opk3Pub⟩, ⟨clampScalar opk3Priv⟩⟩

theorem keyPairOf_bobIdPriv : keyPairOf realCrypto bobIdPriv = ⟨⟨bobIdPub⟩, bobIdSk0⟩ := by
  rw [← CryptoFast.fastCrypto_eq_realCrypto]; decide +kernel
theorem keyPairOf_spk7Priv : keyPairOf realCrypto spk7Priv = bobSpkKp0 := by
  rw [← CryptoFast.fastCrypto_eq_realCrypto]; decide +kernel
theorem keyPairOf_opk3Priv : keyPairOf realCrypto opk3Priv = bobOpkKp0 := by
  rw [← CryptoFast.fastCrypto_eq_realCrypto]; decide +kernel

theorem highBitPksm_isSome : (pksmParse highBitMsg0.bytes).isSome = true := by decide +kernel
theorem cleanPksm0_isSome : (pksmParse cleanMsg0.bytes).isSome = true := by decide +kernel
theorem cleanPksmOpk0_isSome : (pksmParse cleanMsgOpk0.bytes).isSome = true := by decide +kernel
theorem splicedPksmWeak_isSome : (pksmParse splicedMsgWeak.bytes).isSome = true := by decide +kernel
theorem cleanSm20_0_isOk :
    (SignalMessage.tryFrom protoSignalCodec cleanMsg20_0.inner).isOk = true := by decide +kernel

def highBitPksm : PreKeySignalMessage := (pksmParse highBitMsg0.bytes).get highBitPksm_isSome
def cleanPksm0 : PreKeySignalMessage := (pksmParse cleanMsg0.bytes).get cleanPksm0_isSome
def cleanPksmOpk0 : PreKeySignalMessage := (pksmParse cleanMsgOpk0.bytes).get cleanPksmOpk0_isSome
def splicedPksmWeak : PreKeySignalMessage := (pksmParse splicedMsgWeak.bytes).get splicedPksmWeak_isSome
def cleanSm20_0 : SignalMessage :=
  match h : SignalMessage.tryFrom protoSignalCodec cleanMsg20_0.inner with
  | .ok sm => sm
  | .error _ => nomatch (h ▸ cleanSm20_0_isOk)

theorem highBitPksm_eq : pksmParse highBitMsg0.bytes = some highBitPksm :=
  (Option.some_get highBitPksm_isSome).symm
theorem cleanPksm0_eq : pksmParse cleanMsg0.bytes = some cleanPksm0 :=
  (Option.some_get cleanPksm0_isSome).symm
theorem cleanPksmOpk0_eq : pksmParse cleanMsgOpk0.bytes = some cleanPksmOpk0 :=
  (Option.some_get cleanPksmOpk0_isSome).symm
theorem splicedPksmWeak_eq : pksmParse splicedMsgWeak.bytes = some splicedPksmWeak :=
  (Option.some_get splicedPksmWeak_isSome).symm
theorem cleanSm20_0_eq :
    SignalMessage.tryFrom protoSignalCodec cleanMsg20_0.inner = .ok cleanSm20_0 := by
  unfold cleanSm20_0; split
  · exact ‹_›
  · rename_i h; have hc := cleanSm20_0_isOk; rw [h] at hc; cases hc

def mkBobSd (sd0 : ProtoSessionData) : ProtoSessionData :=
  { sd0 with remoteRegistrationId := 1111#32, localRegistrationId := 2222#32 }

noncomputable def evalBobFast
    (acc : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (theirEk : PublicKey) (ctBs : List (BitVec 8)) (opk : Option KeyPair) :
    Except SignalProtocolError ProtoSessionData :=
  (pqxdhBobEvalOf acc spqrInitB2AFast bobIk0 bobIdSk0 bobSpkKp0 aliceIk0
    theirEk compKyberPk compKyberSk ctBs opk false bobSpkKp0).map mkBobSd

def hrmIsOk {α : Type} : HrmEval α → Bool
  | .ok _ => true
  | _ => false

def hrmIsErr {α : Type} : HrmEval α → Bool
  | .err => true
  | _ => false

theorem abSendAddrs_eq_partyAddrsAB :
    partyAddrsAB = serializeProtocolAddresses uuidTryParse
      aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName (bobAddrDev.zeroExtend 32) :=
  BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring.aliceSendAddrs0_eq_partyAddrsAB.symm

theorem evalIsSelfSend_false_of_iks {sd : ProtoSessionData} {rName sName : List (BitVec 8)}
    (hl : sd.localIdentityPublic = bobIk0.serialize)
    (hr : sd.remoteIdentityPublic = aliceIk0.serialize) :
    false = evalIsSelfSend sd rName sName := by
  unfold evalIsSelfSend; rw [hl, hr]
  have h1 : decodeIdentityKey bobIk0.serialize = .ok bobIk0 :=
    LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize bobIk0
  have h3 : decodeIdentityKey aliceIk0.serialize = .ok aliceIk0 :=
    LibsignalBinary.Proofs.Protocol.TripleRatchet4.decodeIdentityKey_serialize aliceIk0
  simp [h1, h3, show aliceIk0.serialize.isEmpty = false by decide,
    show (bobIk0 == aliceIk0) = false by decide, isSameAccountBool]

/-! ## 4. Certified Evaluations & Divergence Proofs for All 9 Receive Bugs -/

noncomputable abbrev evalPrekeyTryFast
    (acc : PrivateKey → KeyPair → IdentityKey → PublicKey →
      List (BitVec 8) → List (BitVec 8) → Option KeyPair →
      Except SignalProtocolError (List (BitVec 8) × ChainKey × List (BitVec 8)))
    (cc : List (BitVec 8) → PublicKey → PrivateKey →
      Except SignalProtocolError (List (BitVec 8) × ChainKey))
    (ek : PublicKey) (opk : Option KeyPair) (sm : SignalMessage) :
    HrmEval (List (BitVec 8) × ProtoSessionData) :=
  match evalBobFast acc ek (8#8 :: compKyberCt0) opk with
  | .error _ => .err
  | .ok sd =>
    evalTryDecryptHsFast cc RatchetState.consumeMessageKey sd sm .preKey
      partyAddrsAB false (keyToBytes32 recvCoins0)

theorem bug03TryFast_isOk :
    hrmIsOk (evalPrekeyTryFast (pqxdhPatchAcceptEvalFast true false) createChainEvalFast
      ⟨highBitBaseKey0⟩ none highBitPksm.message) = true := by decide +kernel

theorem smallSubgroupTryFast_isOk :
    hrmIsOk (evalPrekeyTryFast smallSubgroupAcceptEvalFast createChainEvalFast
      ⟨highBitBaseKey0⟩ none highBitPksm.message) = true := by decide +kernel

theorem smallSubgroup_highBit_happyDom :
    SmallSubgroupHappyDom bobIdSk0 bobSpkKp0 aliceIk0 ⟨highBitBaseKey0⟩
      compKyberSk (8#8 :: compKyberCt0) none := by
  unfold SmallSubgroupHappyDom; rw [← x25519RefFast_eq]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl,
    compKyberSk_length, compKyberCt0, rfl, by decide⟩

theorem bug31TryFast_isErr :
    hrmIsErr (evalPrekeyTryFast (pqxdhPatchAcceptEvalFast false true) createChainEvalFast
      ⟨baseKey0⟩ (some bobOpkKp0) cleanPksmOpk0.message) = true := by decide +kernel

theorem bug02TryFast_isErr :
    hrmIsErr (evalPrekeyTryFast bug02AcceptEvalFast createChainEvalFast
      ⟨baseKey0⟩ none cleanPksm0.message) = true := by decide +kernel

theorem bug02_cleanMsg0_happyDom :
    Bug02HappyDom bobIdSk0 bobSpkKp0 aliceIk0 ⟨baseKey0⟩
      compKyberSk (8#8 :: compKyberCt0) none := by
  unfold Bug02HappyDom; rw [← x25519RefFast_eq]
  exact ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    rfl, compKyberSk_length, compKyberCt0, rfl, by decide⟩

theorem bug19TryFast_isErr :
    hrmIsErr (evalPrekeyTryFast pqxdhAcceptEvalFast bug19CreateChainEvalFast
      ⟨baseKey0⟩ none cleanPksm0.message) = true := by decide +kernel

noncomputable def bug22SessBytesFast : Option (List (BitVec 8)) :=
  match evalBobFast pqxdhAcceptEvalFast ⟨baseKey0⟩ (8#8 :: compKyberCt0) none with
  | .error _ => none
  | .ok sd =>
    match evalTryDecryptHsFast createChainEvalFast bug22ConsumeMkEval
        sd cleanPksm0.message .preKey partyAddrsAB false (keyToBytes32 recvCoins0) with
    | .ok (_, sdMut) => sessEnc [] (some sdMut)
    | _ => none

theorem bug22SessBytesFast_isSome : bug22SessBytesFast.isSome = true := by decide +kernel

theorem bug22SessBytesFast_ne_clean :
    (bug22SessBytesFast ==
      some (encodeRecordUnderExtras (fun _ => (optOptGet _ clean_cleanMsg0_isSome).1)
        (optOptGet _ clean_cleanMsg0_isSome).2.1)) = false := by decide +kernel

noncomputable def bobSkippedSd0 : ProtoSessionData :=
  ProtoSessionData.ofSession (pqSessionOf bobSkippedTriple.1 bobSkippedTriple.2.1)

noncomputable def bug20SessBytesFast : Option (List (BitVec 8)) :=
  match evalTryDecryptRatchetFast createChainEvalFast bug20ConsumeMkEval
      bobSkippedSd0 cleanSm20_0 partyAddrsAB false (keyToBytes32 recvCoins1b) with
  | .ok (_, sdMut, _) => sessEnc [] (some sdMut)
  | _ => none

noncomputable def cleanBobWhisperSessBytesFast : Option (List (BitVec 8)) :=
  match cleanBobWhisperPair.1.session with
  | none => none
  | some (x, g) => some (encodeRecordUnderExtras (fun _ => x) g)

theorem bug20SessBytesFast_isSome : bug20SessBytesFast.isSome = true := by decide +kernel
theorem bug20SessBytesFast_ne_clean :
    (bug20SessBytesFast == cleanBobWhisperSessBytesFast) = false := by decide +kernel

noncomputable def bug33TryFast : HrmEval (List (BitVec 8) × ProtoSessionData) :=
  match evalBobFast pqxdhAcceptEvalFast ⟨baseKey0⟩ (8#8 :: compKyberCt0) (some bobOpkKp0) with
  | .error _ => .err
  | .ok sd =>
    evalTryDecryptHsFast createChainEvalFast RatchetState.consumeMessageKey
      sd cleanPksmOpk0.message .preKey partyAddrsAB false (keyToBytes32 recvCoins0)
theorem bug33TryFast_isOk : hrmIsOk bug33TryFast = true := by decide +kernel

noncomputable def wsOldTryFast : HrmEval (List (BitVec 8) × ProtoSessionData) :=
  evalTryDecryptHsFast createChainEvalFast RatchetState.consumeMessageKey
    (clearPending bobSkippedSd0) splicedPksmWeak.message .preKey partyAddrsAB
    false (keyToBytes32 recvCoinsWeak)
theorem wsOldTryFast_isOk : hrmIsOk wsOldTryFast = true := by decide +kernel

theorem wsPromoteMatch_eq :
    promoteMatch [] (some bobSkippedSd0) 4 splicedPksmWeak.baseKey.serialize =
      some (false, [], some bobSkippedSd0) := by
  unfold promoteMatch
  simp only [LibsignalBinary.Proofs.Protocol.SessionRecord1.promoteMatchingLoop,
    LibsignalBinary.Proofs.Protocol.SessionRecord1.sessionMatches,
    show (bobSkippedSd0.aliceBaseKey == splicedPksmWeak.baseKey.serialize) = false by decide +kernel,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte]

end BugInjection.Proofs.Computational.Tier1a.RecvMutPure

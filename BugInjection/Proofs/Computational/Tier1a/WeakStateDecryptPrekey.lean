/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
public import BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2a
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2b
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3a
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3b
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4a
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4b
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
import ProofLib.ABI.FrameAuto

/-!
# Top-Level `Historical/WeakState` `decrypt_prekey` Contract (`WeakStateDecryptPrekey`)

Composes `WeakStateDecryptPrekey{1,2a,2b,3a,3b,4a,4b}` (Stage A + Stage B on the
`Historical/WeakState` old-session fallback path where the newly created Bob
session fails MAC verification and decryption falls back to the archived session
`oldSd`, promotes `oldSd'`, and persists the session) with
`WeakStateTryDecryptErr.try_decrypt_with_state_mac_fail_ok`,
`HandshakeTryDecrypt.try_decrypt_with_state_of_narrow_ctx`, and the clean
`handshakeDecryptPrekeyAtom` outer wrapper (without `CliHrmLoadedCtx`) to prove
`ws_decrypt_prekey_ok` against `HrmSpecs.handshakeDecryptPrekeySpec`.
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep hiding ptsToU64_pair_eq
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Pure
open CryptoGames.LibsignalSession
open CryptoGames.LibsignalSessionApi
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoVerification.LibsignalSpqrV1
open LibsignalBinary.Generated.Cli
open LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (encodeSessionStructure)
open LibsignalBinary.Proofs.Cli.HrmSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool kemKeyPairOpt
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom ptsToU64_pair_eq
  reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded evalTryDecryptWithState tryDecryptPhysCost
  tryDecryptSlotsCost tryDecryptStackNeed
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt (
  try_decrypt_with_state_of_narrow_ctx
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid peerTrustedBool
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  SessionStructureArchiveBounded sessionDecodePhys sessionDecodeSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (
  chainMergeSubStack chainMergeSubStack_le
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3
open BugInjection.Proofs.Computational.Tier1a.MdpCommon
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
open BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1 (
  TryDecryptMacFailPath
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr (
  try_decrypt_with_state_mac_fail_ok
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2a
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2b
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3a
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey3b
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4a
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4b

attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16
  readSlice_zero_pair64 word64_pair_0 word64_pair_8

/-! ## 1. `WeakState` Budgets, Domain, & Fallback Evaluator -/

/-- Physical memory budget for `WeakState`'s two-attempt PreKey fallback path. -/
def wsDecPrekeyPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (n : Nat) : Nat :=
  38000000 + 2 * pops.consumeMkPhys + 2 * pops.spqrRecvPhys + 2 * n +
  25 * pops.callPhys +
  2 * sops.sessPollPhys + sops.spkPollPhys + sops.kpkPollPhys +
  2 * sops.keyPollPhys + 3 * sops.pollPhys

/-- VMA slot budget for `WeakState`'s two-attempt PreKey fallback path. -/
def wsDecPrekeySlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  10000 + 2 * pops.consumeMkSlots + 2 * pops.spqrRecvSlots +
  25 * pops.callSlots +
  2 * sops.sessPollSlots + sops.spkPollSlots + sops.kpkPollSlots +
  2 * sops.keyPollSlots + 3 * sops.pollSlots

/-- Pure domain predicate for `WeakState`'s old-session fallback path through
`libsignal_cli_handshake::decrypt_prekey`: loads `some ([], some oldSd)`,
`promote_matching = false`, no OPK (`pm.preKeyId = none`), fresh `bobSd` fails
MAC verification (`TryDecryptMacFailPath`), archived `oldSd` decrypts with
`Ok (pt, oldSd')`, `promote_old_session` archives `bobSd` and promotes `oldSd'`,
and stores commit cleanly. -/
def wsDecPrekeyDom
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr _chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧
  pm.message.ciphertext.length ≤ pm.serialized.length ∧
  chIdPeers.length ≤ 64 ∧ chKpkOt.length ≤ 64 ∧
  chKpkLr.length ≤ 64 ∧ chSess.length ≤ 64 ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess
      (addressTextBytes rName rDev) = some bs → bs ≠ [] →
    sops.sessDeserBounded bs) ∧
  ∃ (oldSd : ProtoSessionData),
    evalLoadSession sops.sessDec entries chSess rName rDev =
      some (some ([], some oldSd)) ∧
    DirValidRead entries identitiesDirBytes chIdPeers rName ∧
    (∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt ∧
      peerTrustedBool peerOpt pm.identityKey = true) ∧
    pops.promoteMatchingBounded [] (some oldSd) ∧
    pops.promoteMatch [] (some oldSd) pm.messageVersion.toNat
      pm.baseKey.serialize = some (false, [], some oldSd) ∧
    pm.messageVersion ≠ 3#8 ∧
    ∃ (kp : KyberPayload)
        (spkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure)
        (ourSpkKp : KeyPair)
        (kpkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure)
        (kpkPub kpkSec : List (BitVec 8))
        (ourIk : IdentityKey) (ourIdSk : PrivateKey)
        (bobSd0 : ProtoSessionData) (localRegId : BitVec 32)
        (pt : List (BitVec 8)) (oldSd' : ProtoSessionData)
        (chOt' chLr' : DirChanges) (serBs : List (BitVec 8)),
      pm.kyberPayload = some kp ∧
      pm.preKeyId = none ∧
      DirValidRead entries signedPreKeysDirBytes chSpk
        (decimalBytes pm.signedPreKeyId.toNat) ∧
      SpkFileBounded entries signedPreKeysDirBytes chSpk
        (decimalBytes pm.signedPreKeyId.toNat) ∧
      evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec ∧
      curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp ∧
      DirValidRead entries oneTimeKyberDirBytes chKpkOt
        (decimalBytes kp.preKeyId.toNat) ∧
      DirValidRead entries lastResortKyberDirBytes chKpkLr
        (decimalBytes kp.preKeyId.toNat) ∧
      SpkFileBounded entries oneTimeKyberDirBytes chKpkOt
        (decimalBytes kp.preKeyId.toNat) ∧
      SpkFileBounded entries lastResortKyberDirBytes chKpkLr
        (decimalBytes kp.preKeyId.toNat) ∧
      evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec ∧
      kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec) ∧
      DirValidRead entries [] chIdOwn idKeyPairFileBytes ∧
      evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) ∧
      Kyber1024DecapsTerminates kpkSec ∧
      pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
        kp.ciphertext none ∧
      pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
        kp.ciphertext none
        (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp =
        .ok bobSd0 ∧
      pops.archiveCurrBounded (some oldSd) ∧
      pops.promotePrev [] (some oldSd) = [encodeSessionStructure oldSd] ∧
      DirValidRead entries [] chIdOwn regIdFileBytes ∧
      evalGetLocalRegId entries chIdOwn = some localRegId ∧
      let bobSd : ProtoSessionData :=
        { bobSd0 with
          remoteRegistrationId := pm.registrationId
          localRegistrationId := localRegId }
      Bug33FreshBobSd bobSd pm.message.messageVersion ∧
      oldSd.sessionVersion = 4#32 ∧
      pm.message.messageVersion.zeroExtend 32 = 4#32 ∧
      SessionStructureArchiveBounded oldSd ∧
      sessionDecodePhys pops oldSd ≤ 10000000 + 6 * pops.callPhys ∧
      sessionDecodeSlots pops oldSd ≤ 8000 + 6 * pops.callSlots ∧
      TryDecryptWithStateBounded F K pops bobSd pm.message rName lName tape ∧
      (∀ rDev32 lDev32, rDev32.truncate 8 = rDev → lDev32.truncate 8 = lDev →
        TryDecryptMacFailPath F K pops bobSd pm.message .preKey
          rName rDev32 lName lDev32 tape) ∧
      (∀ tp', TryDecryptWithStateBounded F K pops oldSd pm.message rName lName tp') ∧
      (∀ tp', pops.tryDecryptPred oldSd pm.message .preKey rName rDev lName lDev tp') ∧
      (∀ tp', evalTryDecryptWithState F K pops oldSd pm.message .preKey rName
        (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tp' = .ok (pt, oldSd')) ∧
      pops.archiveCurrBounded (some bobSd) ∧
      let prevAfter := pops.promoteOld [encodeSessionStructure oldSd] (some bobSd) 0
      1 ≤ prevAfter.length ∧
      DirValidRead entries lastResortKyberDirBytes chKpkLr
        (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes) ∧
      evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId
        pm.baseKey = (true, chOt', chLr') ∧
      sops.sessSerBounded prevAfter (some oldSd') ∧
      sops.sessEnc prevAfter (some oldSd') = some serBs

/-- Deterministic evaluator for `WeakState`'s old-session fallback path. -/
def wsDecPrekeyEval
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (_tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges ×
      DirChanges × DirChanges × DirChanges) :=
  match evalLoadSession sops.sessDec entries chSess rName rDev with
  | some (some ([], some oldSd)) =>
    match pm.kyberPayload, pm.preKeyId with
    | some kp, none =>
      match evalGetSignedPreKey entries chSpk pm.signedPreKeyId with
      | some spkRec =>
        match curveKeyPairDecode spkRec.publicKey spkRec.privateKey with
        | .ok ourSpkKp =>
          match evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId with
          | some kpkRec =>
            match kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey with
            | some (kpkPub, kpkSec) =>
              match evalGetIdentityKeyPair entries chIdOwn with
              | some (ourIk, ourIdSk) =>
                match pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
                    kpkPub kpkSec kp.ciphertext none
                    (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp with
                | .ok bobSd0 =>
                  match evalGetLocalRegId entries chIdOwn with
                  | some localRegId =>
                    let bobSd : ProtoSessionData :=
                      { bobSd0 with
                        remoteRegistrationId := pm.registrationId
                        localRegistrationId := localRegId }
                    match evalTryDecryptWithState F K pops oldSd pm.message .preKey
                        rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) [] with
                    | .ok (pt, oldSd') =>
                      let prevAfter :=
                        pops.promoteOld [encodeSessionStructure oldSd] (some bobSd) 0
                      let chPeers' :=
                        dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize
                      let (ok, chOt', chLr') :=
                        evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId
                          pm.signedPreKeyId pm.baseKey
                      if ok then
                        match sops.sessEnc prevAfter (some oldSd') with
                        | some serBs =>
                          let chSess' :=
                            dirUpsert chSess (addressTextBytes rName rDev) serBs
                          .ok (pt, chIdOwn, chPeers', chOt', chLr', chOpk, chSess')
                        | none => .err
                      else .err
                    | _ => .err
                  | none => .err
                | .error _ => .err
              | none => .err
            | none => .err
          | none => .err
        | .error _ => .err
      | none => .err
    | _, _ => .err
  | _ => .err

theorem wsDecPrekeyEval_isPanic_false
    {F : ShaCompress} {K : MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)} :
    (wsDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape).isPanic = false := by
  unfold wsDecPrekeyEval
  repeat ((try dsimp only); split <;> try rfl)

private theorem encodeSessionStructure_eq_prev0 (sd : ProtoSessionData) :
    LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure sd =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeSessionStructure sd := by
  have hv := LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.spqr_encodeVarint_eq
  have hmk : ∀ mk, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeMessageKey mk =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeMessageKey mk := fun mk => by
    simp only [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeMessageKey,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeMessageKey,
      LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3U32,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3U32,
      LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3Bytes,
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3Bytes, hv]
  have hmkl : ∀ mks, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeMessageKeyList mks =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeMessageKeyList mks := by
    intro mks; induction mks with
    | nil => rfl
    | cons m ms ih =>
      simp only [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeMessageKeyList,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeMessageKeyList,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeDelimited,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeDelimited, hv, hmk, ih]
  have hch : ∀ ch, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeChainRaw ch =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeChainRaw ch := fun ch => by
    cases hck : ch.chainKey <;>
      simp only [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeChainRaw,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeChainRaw,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptChainKey,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptChainKey,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeChainKey,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeChainKey,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeDelimited,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeDelimited,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3U32,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3U32,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3Bytes,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3Bytes, hck, hv, hmkl]
  have hchl : ∀ chs, LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeChainList chs =
      LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeChainList chs := by
    intro chs; induction chs with
    | nil => rfl
    | cons c cs ih =>
      simp only [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeChainList,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeChainList,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeDelimited,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeDelimited, hv, hch, ih]
  cases hsc : sd.senderChain <;> cases hppk : sd.pendingPreKey with
  | none =>
    cases hpkp : sd.pendingKyberPreKey <;>
      simp only [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeSessionStructure,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptChain,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptChain,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptPendingPreKey,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptPendingPreKey,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptPendingKyber,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptPendingKyber,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodePendingKyber,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodePendingKyber,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeDelimited,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeDelimited,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3U32,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3U32,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3Bytes,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3Bytes,
        hsc, hppk, hpkp, hv, hch, hchl]
  | some ppk =>
    cases hpkid : ppk.preKeyId <;> cases hpkp : sd.pendingKyberPreKey <;>
      simp only [LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeSessionStructure,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeSessionStructure,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptChain,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptChain,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptPendingPreKey,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptPendingPreKey,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodePendingPreKey,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodePendingPreKey,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptPendingKyber,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptPendingKyber,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodePendingKyber,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodePendingKyber,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeOptU32,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptU32,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeDelimited,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeDelimited,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3U32,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3U32,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3I32,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3I32,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3U64,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3U64,
        LibsignalBinary.Proofs.Protocol.SessionEncode1.encodeProto3Bytes,
        LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeProto3Bytes,
        hsc, hppk, hpkid, hpkp, hv, hch, hchl]

/-! ## 2. Narrow Loaded Context & Closure `AbiSpec` -/

/-- Narrow persistent loaded context for `WeakState`'s `decrypt_prekey`
(ZERO `CliHrmLoadedCtx` / `libsignal_cli_ratchet` required). -/
def WeakStateDecryptLoadedCtx (pl : LinkPlacement) : SepProp :=
  WeakStateDecryptPrekeyCtx pl ∗
  TryDecryptLoadedCtx pl ∗
  StoresTraitVtablesLoaded pl ∗
  MaxLogOffCtx pl

instance instSepPersistentWeakStateDecryptLoadedCtx (pl : LinkPlacement) :
    SepPersistent (WeakStateDecryptLoadedCtx pl) := by
  unfold WeakStateDecryptLoadedCtx WeakStateDecryptPrekeyCtx
    StoresTraitVtablesLoaded MaxLogOffCtx ptsToU64
  dsimp only
  infer_instance

/-- `AbiSpec` for `WeakState`'s mutated `message_decrypt_prekey<Coins>` closure
(exact clean future layout `MdpFutureInitOwn`, `0x7d8` B, state byte at `+0x2c0`). -/
def wsMdpClosureSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
      spkPtr kpkPtr csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := messageDecryptPrekeyClosureStack m pops sops
  pre := fun rb =>
    ⌜rb.x0 = pollSretPtr ∧ rb.x1 = futPtr ∧ rb.x2 = cxPtr ∧
      pollSretPtr ≠ 0#64 ∧ pollSretPtr.toNat % 8 = 0 ∧
      pollSretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      futPtr ≠ 0#64 ∧ futPtr.toNat % 16 = 0 ∧ futPtr.toNat + 0x7d8 ≤ 2 ^ 64 ∧
      cxPtr ≠ 0#64 ∧ cxPtr.toNat % 8 = 0 ∧ cxPtr.toNat + 24 ≤ 2 ^ 64 ∧
      ctPtr ≠ 0#64 ∧ ctPtr.toNat % 8 = 0 ∧ ctPtr.toNat + 248 ≤ 2 ^ 64 ∧
      remotePtr ≠ 0#64 ∧ remotePtr.toNat % 8 = 0 ∧
      localPtr ≠ 0#64 ∧ localPtr.toNat % 8 = 0 ∧
      sessPtr ≠ 0#64 ∧ sessPtr.toNat % 8 = 0 ∧
      idPtr ≠ 0#64 ∧ idPtr.toNat % 8 = 0 ∧ idPtr.toNat + 80 ≤ 2 ^ 64 ∧
      opkPtr ≠ 0#64 ∧ opkPtr.toNat % 8 = 0 ∧
      spkPtr ≠ 0#64 ∧ spkPtr.toNat % 8 = 0 ∧
      kpkPtr ≠ 0#64 ∧ kpkPtr.toNat % 8 = 0 ∧ kpkPtr.toNat + 80 ≤ 2 ^ 64 ∧
      csprngPtr ≠ 0#64 ∧
      wakerVt = pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id ∧
      innerAddrs = pm.message.addresses ∧
      wsDecPrekeyDom F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
      wsDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail ∧
      wsDecPrekeySlots pops sops ≤ slotsAvail⌝ ∗
    ptsToUninit pollSretPtr 48 ∗
    MdpFutureInitOwn pl futPtr ctPtr remotePtr localPtr sessPtr idPtr
      opkPtr spkPtr kpkPtr csprngPtr ∗
    MdpWakerCtxOwn cxPtr wakerVt ∗
    MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev
      lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
      physAvail slotsAvail
  post := fun _ _ =>
    match wsDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
    | .ok (pt, c1, c2, c4, c5, c6, c7) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - wsDecPrekeyPhys pops sops pm.serialized.length ≤ pa ∧
          slotsAvail - wsDecPrekeySlots pops sops ≤ sa⌝ ∗
        MdpClosureReadyPost m pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr
          sessPtr idPtr opkPtr spkPtr kpkPtr wakerVt np' dqCt dqR dqL dqSpk
          dqFs dqTape entries pm innerAddrs (some pt) rName rDev lName lDev
          c1 c2 chSpk c4 c5 c6 c7 tp' pa sa
    | _ => ⌜False⌝

#derive_abi_frames wsMdpClosureSpec

attribute [local simp] wsMdpClosureSpec_frameX16 wsMdpClosureSpec_frameX30

/-! ## 3. Closure Composition (`ws_mdp_closure_ok`) -/

private theorem ws_phys_le (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ctLen serLen decP : Nat) (hct : ctLen ≤ serLen)
    (hdec : decP ≤ 10000000 + 6 * pops.callPhys) :
    (200000 + sops.sessPollPhys) + ((200000 + sops.pollPhys) +
    ((200000 + pops.callPhys) + ((300000 + sops.spkPollPhys) +
    ((4500000 + sops.kpkPollPhys) + ((300000 + pops.callPhys + sops.keyPollPhys) +
    ((pops.callPhys + sops.pollPhys) + (10000000 +
    ((2 * tryDecryptPhysCost pops ctLen + pops.callPhys + decP) +
    ((pops.callPhys + mallocPhysCost 32) +
    (2 * mallocPhysCost 32 + sops.pollPhys + sops.keyPollPhys + sops.sessPollPhys)))))))))) ≤
    wsDecPrekeyPhys pops sops serLen := by
  have hmc32p : mallocPhysCost 32 ≤ 200000 := by decide
  have htdp := tryDecryptPhysCost_le_linear pops ctLen
  unfold wsDecPrekeyPhys; omega

private theorem ws_slots_le (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ctLen decS : Nat) (hdec : decS ≤ 8000 + 6 * pops.callSlots) :
    (64 + sops.sessPollSlots) + ((64 + sops.pollSlots) +
    ((64 + pops.callSlots) + ((64 + sops.spkPollSlots) +
    ((256 + sops.kpkPollSlots) + ((64 + pops.callSlots + sops.keyPollSlots) +
    ((pops.callSlots + sops.pollSlots) + (640 +
    ((2 * tryDecryptSlotsCost pops ctLen + pops.callSlots + decS) +
    ((pops.callSlots + mallocSlotsCost 32) +
    (2 * mallocSlotsCost 32 + sops.pollSlots + sops.keyPollSlots + sops.sessPollSlots)))))))))) ≤
    wsDecPrekeySlots pops sops := by
  have hmc32s : mallocSlotsCost 32 ≤ 32 := by decide
  have htds := tryDecryptSlotsCost_le_const pops ctLen
  unfold wsDecPrekeySlots; omega

private theorem ws_stack_split {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0Sp : Nat}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) :
    let rem := messageDecryptPrekeyClosureStack m pops sops - 3296
    messageDecryptPrekeyClosureStack m pops sops = rem + 3296 ∧
    (rem + 3296 ≤ rb0Sp → 3312 ≤ rb0Sp) ∧
    48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem ∧
    48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem ∧
    304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem ∧
    64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem ∧
    1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem ∧
    64 + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem ∧
    208 + m.mallocStackNeed ≤ rem ∧
    tryDecryptStackNeed m pops ≤ rem ∧
    432 + chainMergeSubStack m pops ≤ rem ∧
    pops.callStack ≤ rem ∧
    128 + m.freeStackNeed ≤ rem ∧
    208 + pops.callStack + m.mallocStackNeed + m.freeStackNeed ≤ rem ∧
    208 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem := by
  have hcm_le := chainMergeSubStack_le m pops
  dsimp only [messageDecryptPrekeyClosureStack]; omega

theorem ws_mdp_closure_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortPre : SepProp)
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr
      spkPtr kpkPtr csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hplHrm : LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ WeakStateDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id) ctx
      (wsMdpClosureSpec m F K pops sops pollSretPtr futPtr cxPtr ctPtr
        remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr wakerVt
        nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev
        lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) := by
  have hpl : WeakStatePlacement pl := weakStatePlacement_of_hrm hplHrm
  have hctxW : ctx ⊢ WeakStateDecryptPrekeyCtx pl :=
    Entails.trans hctx (by unfold WeakStateDecryptLoadedCtx; sep_cancel)
  have hctxTd : ctx ⊢ TryDecryptLoadedCtx pl :=
    Entails.trans hctx (by unfold WeakStateDecryptLoadedCtx; sep_cancel)
  have hvt : ctx ⊢ StoresTraitVtablesLoaded pl :=
    Entails.trans hctx (by unfold WeakStateDecryptLoadedCtx; sep_cancel)
  have hlog : ctx ⊢ MaxLogOffCtx pl :=
    Entails.trans hctx (by unfold WeakStateDecryptLoadedCtx; sep_cancel)
  have htry_fail := fun sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR'
      dqSm dqTp sd sm smA mt st sN sD rN rD tp pa sa =>
    try_decrypt_with_state_mac_fail_ok m F K pops abortPre hplHrm hndef_mc
      hctxTd hrt hm hp hs.protocol_addr_fmt_ok sretPtr statePtr senderPtr
      receiverPtr smPtr np dqS dqR' dqSm dqTp sd sm smA mt st sN sD rN rD tp
      pa sa hevict hmlkem
  have htry_ok := fun sretPtr statePtr senderPtr receiverPtr smPtr np dqS dqR'
      dqSm dqTp sd sm smA mt st sN sD rN rD tp pa sa =>
    try_decrypt_with_state_of_narrow_ctx m F K pops abortPre hplHrm hndef_mc
      hctxTd hrt hm hp hs.protocol_addr_fmt_ok hs.spqr_recv_panic sretPtr
      statePtr senderPtr receiverPtr smPtr np dqS dqR' dqSm dqTp sd sm smA mt
      st sN sD rN rD tp pa sa hevict hcommit hmlkem
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [wsMdpClosureSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hpsr_ne, hpsr_al, hpsr_48,
      hfut_ne, hfut_al, hfut_7d8, hcx_ne, hcx_al, hcx_24, hct_ne, hct_al,
      hct_248, hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al, hid_ne,
      hid_al, hid_80, hopk_ne, hopk_al, hspk_ne, hspk_al, hkpk_ne, hkpk_al,
      hkpk_80, hcsprng_ne, hwaker, hinner_addrs, hdom, hpa_in, hsa_in⟩ => ?_
  rcases hdom with ⟨hrn_len, hct_le, hch_peers, hch_ot, hch_lr, hch_sess,
    hv_sess, hbs_deser, oldSd, hload_some, hv_peers, ⟨peerOpt, hpeer, htrusted⟩,
    hpm_bnd, hpm_false, hver_ne3, kp, spkRec, ourSpkKp, kpkRec, kpkPub, kpkSec,
    ourIk, ourIdSk, bobSd0, localRegId, pt, oldSd', chOt', chLr', serBs,
    hkp_eq, hopk_none, hv_spk, hb_spk, hspk, hspk_dec, hv_kpk_ot, hv_kpk_lr,
    hb_kpk_ot, hb_kpk_lr, hkpk, hkem, hv_id, hid, hdec_ok, hbob_pre, hbob,
    hacb_old, hprom_prev, hv_reg, hlr, hfresh, hver_old, hver_msg, harch,
    hdec_p, hdec_s, htry1_bnd, htry1_fail, htry2_bnd, htry2_pred, htry2_ok,
    hacb_bob, hprev_pos, hv_lr_used, hmk_ok, hser_bnd, hser_ok⟩
  let bobSd : ProtoSessionData :=
    { bobSd0 with
      remoteRegistrationId := pm.registrationId
      localRegistrationId := localRegId }
  let prevAfter := pops.promoteOld [encodeSessionStructure oldSd] (some bobSd) 0
  have heval_ok : wsDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
      .ok (pt, chIdOwn,
        dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
        chOt', chLr', chOpk,
        dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
    unfold wsDecPrekeyEval
    simp only [hload_some, hkp_eq, hopk_none, hspk, hspk_dec, hkpk, hkem, hid,
      hbob, hlr, htry2_ok [], hmk_ok, ↓reduceIte, hser_ok]
  rw [heval_ok]; dsimp only
  let a : MdpFrontArgs :=
    { pollSretPtr := pollSretPtr, futPtr := futPtr, cxPtr := cxPtr,
      ctPtr := ctPtr, remoteAddrPtr := remotePtr, localAddrPtr := localPtr,
      sessionStorePtr := sessPtr, identityStorePtr := idPtr,
      preKeyStorePtr := opkPtr, signedPreKeyStorePtr := spkPtr,
      kyberPreKeyStorePtr := kpkPtr, csprngPtr := csprngPtr, wakerVt := wakerVt }
  have ha : MdpFrontArgsValid a :=
    ⟨hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hfut_al, hfut_7d8, hcx_ne, hcx_al,
     hcx_24, hct_ne, hct_al, hct_248, hrem_ne, hrem_al, hloc_ne, hloc_al,
     hsess_ne, hsess_al, hid_ne, hid_al, hid_80, hopk_ne, hopk_al, hspk_ne, hspk_al,
     hkpk_ne, hkpk_al, hkpk_80, hcsprng_ne⟩
  let rem := messageDecryptPrekeyClosureStack m pops sops - 3296
  obtain ⟨hstk_eq, hf_le_fn, hrem_12, hrem_3, hrem_4, hrem_5, hrem_6a, hrem_6b,
    hrem_3a, hrem_3b_td, hrem_3b_prev, hrem_3b_call, hrem_3b_free, hrem_4a, hrem_4b⟩ :=
    ws_stack_split (rb0Sp := rb0.sp.toNat) m pops sops
  rw [hstk_eq]
  apply Reaches.assert_pure (φ := rem + 3296 ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge
  have hf_le3312 : 3312 ≤ rb0.sp.toNat := hf_le_fn hsp_ge
  have hpa_le := ws_phys_le pops sops pm.message.ciphertext.length pm.serialized.length
    (sessionDecodePhys pops oldSd) hct_le hdec_p
  have hsa_le := ws_slots_le pops sops pm.message.ciphertext.length
    (sessionDecodeSlots pops oldSd) hdec_s
  have hp0 := Nat.le_trans hpa_le hpa_in
  have hs0 := Nat.le_trans hsa_le hsa_in
  refine Reaches.mono_pre
    (by dsimp only [MdpFutureInitOwn, MdpEnvOwn, MdpArgsBlock, a]
        sep_frame; exact Entails.rfl) <|
    ws_step1_load_some m a hpl.runtime hpl.no_veneers hctxW hvt hrt hm hs ha
      hsp0 hx0 hx1 hx2 hrem_12 hrn_len hv_sess hbs_deser hload_some
      (mdp_bhead hp0) (mdp_bhead hs0)
      fun hf_le pa1 sa1 wHead w1 tail352 r1 hpa1 hsa1 htl352 hsp1 h19_1 h21_1
        h23_1 h25_1 h26_1 _ h28_1 h29_1 hsimd1 => ?_
  have hp1 := mdp_bnext hp0 hpa1; have hs1 := mdp_bnext hs0 hsa1
  refine reaches_apply_sub (pksm_focus_idKey m.Block a.ctPtr dqCt pm innerAddrs)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_step2_is_trusted m a hpl.runtime hpl.no_veneers hctxW hvt hrt hm hs ha
      hsp0 hf_le hrem_12 htl352 hrn_len hv_peers hpeer htrusted (mdp_bhead hp1)
      (mdp_bhead hs1) hsp1 h19_1 h21_1 h23_1 h25_1 h26_1 h28_1 h29_1 hsimd1
      fun pa2 sa2 r2 hpa2 hsa2 hsp2 hx8_2 hx9_2 hx10_2 hx11_2 hx12_2 hx13_2
        hx14_2 hx15_2 hx16_2 hx19_2 hx22_2 hx23_2 hx24_2 hx27_2 hx28_2 hx29_2
        hsimd2 => ?_
  have hp2 := mdp_bnext hp1 hpa2; have hs2 := mdp_bnext hs1 hsa2
  have hc2p := mdp_bchain hpa1 hpa2; have hc2s := mdp_bchain hsa1 hsa2
  refine reaches_apply_sub (sepImp_mp
      (LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_step3_promote_matching m a hpl.runtime hpl.no_veneers hctxW hrt hm hp ha
      hsp0 hf_le hrem_3 (mdp_bhead hp2) (mdp_bhead hs2) hpm_bnd hpm_false hver_ne3
      hsp2 hx8_2 hx9_2 hx10_2 hx11_2 hx12_2 hx13_2 hx14_2 hx15_2 hx16_2 hx19_2
      hx22_2 hx23_2 hx24_2 hx27_2 hx28_2 hx29_2 hsimd2
      fun pa3 sa3 r3 hpa3 hsa3 hsp3 hx8_3 hx19_3 hx22_3 hx23_3 hx24_3
        hx27_3 hx28_3 hx29_3 hsimd3 => ?_
  have hp3 := mdp_bnext hp2 hpa3; have hs3 := mdp_bnext hs2 hsa3
  have hc3p := mdp_bchain hc2p hpa3; have hc3s := mdp_bchain hc2s hsa3
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_step4_get_spk m a hpl hctxW hvt hrt hm hp hs ha hsp0 hf_le hrem_4
      (mdp_bhead hp3) (mdp_bhead hs3) hv_spk hb_spk hspk hspk_dec hkp_eq
      hsp3 hx8_3 hx19_3 hx22_3 hx23_3 hx24_3 hx27_3 hx28_3 hx29_3 hsimd3
      fun kpkFut pa4 sa4 r4 hpa4 hsa4 hsp4 hx0_4 hx1_4 hx19_4 hx21_4 hx23_4
        hx26_4 hx27_4 hx28_4 hx29_4 hsimd4 => ?_
  have hp4 := mdp_bnext hp3 hpa4; have hs4 := mdp_bnext hs3 hsa4
  have hc4p := mdp_bchain hc3p hpa4; have hc4s := mdp_bchain hc3s hsa4
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_step5_get_kpk_no_opk m a hpl hctxW hvt hrt hm hrts hlog hp hs ha hsp0
      hf_le hrem_5 (mdp_bhead hp4) (mdp_bhead hs4) hkp_eq hopk_none hv_kpk_ot hv_kpk_lr
      hb_kpk_ot hb_kpk_lr hkpk hkem hsp4 hx0_4 hx1_4 hx19_4 hx21_4 hx23_4
      hx26_4 hx27_4 hx28_4 hx29_4 hsimd4
      fun idFut pa5 sa5 r5 hpa5 hsa5 hsp5 hx0_5 hx1_5 hx19_5 hx21_5 hx23_5
        hx26_5 hx27_5 hx28_5 hx29_5 hsimd5 => ?_
  have hp5 := mdp_bnext hp4 hpa5; have hs5 := mdp_bnext hs4 hsa5
  have hc5p := mdp_bchain hc4p hpa5; have hc5s := mdp_bchain hc4s hsa5
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_step6a_idkp_and_bob m a hpl hctxW hvt hrt hm hp hs ha hsp0 hf_le
      hrem_6a (mdp_bhead hp5) (mdp_bhead hs5) hkp_eq hv_id hid hdec_ok hbob_pre hbob
      hsp5 hx0_5 hx1_5 hx19_5 hx21_5 hx23_5 hx26_5 hx27_5 hx28_5 hx29_5 hsimd5 hmlkem
      fun localRegFut paL saL rLr hpaL hsaL hspL hx0_L hx1_L hx19_L hx21_L
        hx23_L hx26_L hx27_L hx28_L hx29_L hsimdL => ?_
  have hpL := mdp_bnext hp5 hpaL; have hsL := mdp_bnext hs5 hsaL
  have hcLp := mdp_bchain hc5p hpaL; have hcLs := mdp_bchain hc5s hsaL
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_step6b_local_reg_promote m a hpl hctxW hrt hm hp hs ha hsp0 hf_le
      hrem_6b (mdp_bhead hpL) (mdp_bhead hsL) hacb_old hkp_eq hopk_none hv_reg hlr
      hspL hx0_L hx1_L hx19_L hx21_L hx23_L hx26_L hx27_L hx28_L hx29_L hsimdL
      fun paP saP rB hpaP hsaP hspB hx10_B hx19_B hx21_B hx23_B hx24_B hx25_B
        hx26_B hx28_B hx29_B hsimdB => ?_
  have hpP := mdp_bnext hpL hpaP; have hsP := mdp_bnext hsL hsaP
  have hcPp := mdp_bchain hcLp hpaP; have hcPs := mdp_bchain hcLs hsaP
  rw [hprom_prev]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_stageb_clone_15a8 m hpool a hpl hctxW hrt hm hrts ha hsp0 hf_le hrem_3a
      (mdp_bhead hpP) (mdp_bhead hsP) hfresh hspB hx10_B hx19_B hx21_B hx23_B hx24_B
      hx25_B hx26_B hx28_B hx29_B hsimdB
      fun opkWord paC saC rC hopk32 hpaC hsaC hspC hx19_C hx27_C hx29_C hsimdC => ?_
  have hpC := mdp_bnext hpP hpaC; have hsC := mdp_bnext hsP hsaC
  have hcCp := mdp_bchain hcPp hpaC; have hcCs := mdp_bchain hcPs hsaC
  rw [encodeSessionStructure_eq_prev0 oldSd]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_stageb_try1_prev_try2 m hpool a hpl hctxW hrt hm hrts hlog hwire hp
      hslow htry_fail htry_ok ha hsp0 hf_le3312 hrem_3b_td hrem_3b_prev
      hrem_3b_call hrem_3b_free hinner_addrs hver_old hver_msg harch htry1_bnd
      htry1_fail htry2_bnd htry2_pred htry2_ok (mdp_bhead hpC) (mdp_bhead hsC) hspC
      hx19_C hx27_C hx29_C hsimdC
      fun errCap errBuf nextPtr2 tape2 paD saD rD hecap_pos hecap48 hebuf_nz
        hebuf_al hebuf_bd hpaD hsaD hspD hx19_D hx21_D hx27_D hx29_D hsimdD => ?_
  have hpaD' : paC - (2 * tryDecryptPhysCost pops pm.message.ciphertext.length +
      pops.callPhys + sessionDecodePhys pops oldSd) ≤ paD := by
    simpa only [Nat.sub_sub] using hpaD
  have hsaD' : saC - (2 * tryDecryptSlotsCost pops pm.message.ciphertext.length +
      pops.callSlots + sessionDecodeSlots pops oldSd) ≤ saD := by
    simpa only [Nat.sub_sub] using hsaD
  have hpD := mdp_bnext hpC hpaD'; have hsD := mdp_bnext hsC hsaD'
  have hcDp := mdp_bchain hcCp hpaD'; have hcDs := mdp_bchain hcCs hsaD'
  rw [← encodeSessionStructure_eq_prev0 oldSd]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ws_stageb_promote_2d50 m a hpl hctxW hvt hrt hm hlog hp hs ha hsp0 hf_le
      hrem_4a hecap_pos hecap48 hebuf_nz hebuf_al hebuf_bd hacb_bob
      (mdp_bhead hpD) (mdp_bhead hsD) hspD hx19_D hx21_D hx27_D hx29_D hsimdD
      fun saveFut paE saE rE hpaE hsaE hspE hx0_E hx1_E hx19_E hx26_E hx27_E
        hx28_E hx29_E hsimdE => ?_
  have hpaE' : paD - (pops.callPhys + mallocPhysCost 32) ≤ paE := by
    simpa only [Nat.sub_sub] using hpaE
  have hsaE' : saD - (pops.callSlots + mallocSlotsCost 32) ≤ saE := by
    simpa only [Nat.sub_sub] using hsaE
  have hpE := mdp_bnext hpD hpaE'; have hsE := mdp_bnext hsD hsaE'
  have hcEp := mdp_bchain hcDp hpaE'; have hcEs := mdp_bchain hcDs hsaE'
  refine Reaches.mono_pre (by dsimp only [MdpCommitDirs]; sep_frame; exact Entails.rfl) <|
    ws_stageb_commit_0060 m a hpl hctxW hvt hrt hm hs ha hid_80 hkpk_80 hsp0
      hf_le hrem_4b hopk32 hprev_pos hrn_len hch_peers hch_ot hch_lr hch_sess
      hv_peers ⟨peerOpt, hpeer⟩ hv_kpk_ot hv_lr_used hmk_ok hser_bnd hser_ok
      hpE hsE hspE hx0_E hx1_E hx19_E hx26_E hx27_E hx28_E hx29_E
      hsimdE fun paF saF hpaF hsaF => ?_
  have hpaF' : paE - (2 * mallocPhysCost 32 + sops.pollPhys + sops.keyPollPhys +
      sops.sessPollPhys) ≤ paF := by
    simpa only [Nat.sub_sub] using hpaF
  have hsaF' : saE - (2 * mallocSlotsCost 32 + sops.pollSlots + sops.keyPollSlots +
      sops.sessPollSlots) ≤ saF := by
    simpa only [Nat.sub_sub] using hsaF
  have hcFp := mdp_bchain hcEp hpaF'; have hcFs := mdp_bchain hcEs hsaF'
  rw [mdp_bsum11] at hcFp hcFs
  refine Entails.trans ?_ (sepExists_intro _ paF)
  refine Entails.trans ?_ (sepExists_intro _ saF)
  refine Entails.trans ?_ (sepExists_intro _ nextPtr2)
  refine Entails.trans ?_ (sepExists_intro _ tape2)
  rw [pure_eq_emp ⟨mdp_bend hpa_le hcFp, mdp_bend hsa_le hcFs⟩, emp_sepConj]
  dsimp only [MdpClosureReadyPost, MdpEnvOwn, MdpCommitDirs, a]
  exact Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)

/-! ## 4. Clean Outer Wrapper Without `CliHrmLoadedCtx` (`ws_decrypt_prekey_ok`) -/

private theorem ws_decrypt_prekey_epilogue_64 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {rem : Nat} {sretPtr wakerVt : BitVec 64}
    {pt : List (BitVec 8)} {Frame Out : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDecryptPrekeyAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 2144 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 2144#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 2144#64) + 0x830#64)
    (hcs_mid : rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧
      rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ Frame ⊢ Out) :
    Reaches onExit (pl.atomAddr handshakeDecryptPrekeyAtom.id + 0x064#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 2144#64) rem ∗ ptsToUninit sretPtr 48 ∗
        PollReadyVecResultOwn m.Block ((rb0.sp - 2144#64) + 0x7f8#64) (some pt) ∗
        ptsToUninit (rb0.sp - 2144#64) 0x2c0 ∗ ptsToU8 ((rb0.sp - 2144#64) + 0x2c0#64) .full 1#8 ∗
        ptsToUninit ((rb0.sp - 2144#64) + 0x2c1#64) 0x517 ∗ MdpWakerCtxOwn ((rb0.sp - 2144#64) + 0x7d8#64) wakerVt ∗
        ptsToUninit ((rb0.sp - 2144#64) + 0x7f0#64) 8 ∗ ptsToUninit ((rb0.sp - 2144#64) + 0x828#64) 8 ∗
        DecryptOuterSavedRegs ((rb0.sp - 2144#64) + 0x830#64) rb0 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 2144) ∗ Out) := by
  have _ := hcode; have _ := hsret_al
  have hspF_al : (rb0.sp - 2144#64).toNat % 16 = 0 := by bv_omega
  refine reaches_apply_sub
    (relocHead_pollReadyVecResult m.Block pt ((rb0.sp - 2144#64) + 0x7f8#64) sretPtr hsret_48)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs40, hw0_ne, hl40⟩
  rw [show ((rb0.sp - 2144#64) + 0x7f8#64) + 8#64 = (rb0.sp - 2144#64) + 0x800#64 by bv_omega]
  sym_regs; sym_steps to 0x6c; sym_branch hpend; swap
  · exact False.elim ((by intro heq; apply hw0_ne; bv_omega : w0 + 3#64 ≠ 0#64) (by simpa using hpend))
  have hpack_src := ptsTo_u64_tail40_eq_u128x3 ((rb0.sp - 2144#64) + 0x7f8#64) w0 hl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_src
  sep_rw [Entails.of_eq hpack_src]
  sym_uninit_split sretPtr, [32, 16]
  sym_steps to 0xb0; repeat rw [← ptsToU128_pair_eq]
  dsimp only [MdpWakerCtxOwn, DecryptOuterSavedRegs]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x1e0
  sym_reclaim rb0.sp - 2144#64, 2144
  sep_rw [Entails.of_eq (stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 2144) hf_le)]
  sep_rw [Entails.of_eq (ptsTo_u64_tail40_eq_u128x3 sretPtr w0 hl40).symm]
  have hout :
      (((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
        ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
          PollReadyVecResultOwn m.Block sretPtr (some pt))) ∗ Frame) ⊢ Out :=
    Entails.trans (sepConj_mono_left Frame
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp _ _))) hwand
  refine reaches_apply_sub hout (by sep_frame; exact Entails.rfl) ?_
  sym_steps 1; sym_bind_regs rbFin
  rcases hcs_mid with ⟨e22, e23, e24, e25, e26, e27⟩
  rcases hsimd with ⟨ed8, ed9, ed10, ed11, ed12, ed13, ed14, ed15⟩
  have hcs : CalleeSavedPreserved rb0 rbFin :=
    ⟨rfl, rfl, rfl, e22, e23, e24, e25, e26, e27, rfl, rfl, rfl,
     ed8, ed9, ed10, ed11, ed12, ed13, ed14, ed15⟩
  refine Reaches.mono_pre ?_ (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans ?_ (sepExists_intro _ rbFin)
  exact pure_sepConj_intro_left hcs (by sep_cancel)

private theorem ws_fold_mdpFutureInit_stk (pl : LinkPlacement) (rb0 : MachineRegs)
    (spF ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr wakerVt : BitVec 64) :
    (ptsTo spF .full (leBytes64 ctPtr ++ leBytes64 remotePtr) ∗
      ptsTo (spF + 16#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
      ptsTo (spF + 32#64) .full (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 idPtr) ∗
      ptsTo (spF + 48#64) .full (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 opkPtr) ∗
      ptsTo (spF + 64#64) .full (leBytes128 (spkPtr ++ pl.atomAddr preKeyStoreVtAtom.id) ++
        leBytes128 (word128OfBytesLE (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
          (leBytes64 spkPtr ++ (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr))) 16)) ∗
      ptsTo (spF + 96#64) .full (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++ leBytes64 (spF + 0x82f#64)) ∗
      ptsToUninit (spF + 0x70#64) 0x250 ∗ ptsTo (spF + 0x2c0#64) .full [BitVec.truncate 8 0#64] ∗
      ptsToUninit (spF + 0x2c1#64) 0x517 ∗ ptsTo (spF + 0x7d8#64) .full (leBytes64 wakerVt ++ leBytes64 wakerVt) ∗
      ptsTo (spF + 0x7e8#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x830#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo (spF + 0x840#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x21) ∗
      ptsTo (spF + 0x850#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
    (MdpFutureInitOwn pl spF ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr (spF + 0x82f#64) ∗
      MdpWakerCtxOwn (spF + 0x7d8#64) wakerVt ∗ DecryptOuterSavedRegs (spF + 0x830#64) rb0) := by
  have hq1 (a b c d : BitVec 64) :
      leBytes128 (word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16) =
        leBytes64 c ++ leBytes64 d := by
    rw [← List.append_assoc, ← leBytes128_append64 b a, ← leBytes128_append64 d c,
      word128OfBytesLE_leBytes128_pair_16, leBytes128_append64]
  rw [← ptsToU128_pair_eq]
  dsimp only [MdpFutureInitOwn, MdpWakerCtxOwn, DecryptOuterSavedRegs, ptsToU128, ptsToU8]
  rw [leBytes128_append64, hq1, show BitVec.truncate 8 0#64 = 0#8 from rfl]
  simp only [← ptsToU64_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64]; sep_perm

/-- Top-level `AbiCallOk` contract for `Historical/WeakState`'s
`libsignal_cli_handshake::decrypt_prekey` (`handshakeDecryptPrekeySym`) against
`HrmSpecs.handshakeDecryptPrekeySpec` (ZERO `CliHrmLoadedCtx` required). -/
theorem ws_decrypt_prekey_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac)
    (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hplHrm : LibsignalBinary.Proofs.Cli.ExtDepsPlacement.CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ WeakStateDecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortEnv)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortEnv)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hdom : hops.decPrekeyDom = wsDecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = wsDecPrekeyEval F K pops sops := by rfl)
    (hphys : wsDecPrekeyPhys pops sops pm.serialized.length ≤
      hops.hrmPhys pm.serialized.length)
    (hslots : wsDecPrekeySlots pops sops ≤ hops.hrmSlots pm.serialized.length)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv sretPtr ctPtr remotePtr
        localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr dqCt dqR dqL dqSpk
        dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev chIdOwn
        chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  rw [hplHrm.sym_decrypt_prekey]
  have hctxW : ctx ⊢ WeakStateDecryptPrekeyCtx pl :=
    Entails.trans hctx (by unfold WeakStateDecryptLoadedCtx; sep_cancel)
  have hcode : ctx ⊢ CodeAtomLoaded handshakeDecryptPrekeyAtom pl :=
    ws_ctx_outer hctxW
  have hv_60 := hplHrm.no_veneers handshakeDecryptPrekeyAtom.id 0x60
  have _ := hcode; have _ := hv_60
  have hclosure := fun pollSretPtr futPtr cxPtr csprngPtr =>
    ws_mdp_closure_ok m hpool F K pops sops abortEnv pollSretPtr futPtr cxPtr
      ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id) nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail
      slotsAvail hplHrm hndef_mc hctx hrt hm hrts hwire hp hs hslow hevict hcommit hmlkem
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [handshakeDecryptPrekeySpec]; rw [hdom, heval]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
      hsret_ne, hsret_al, hsret_48, hct_ne, hct_al, hrem_ne, hrem_al, hloc_ne,
      hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80, hopk_ne, hopk_al,
      hspk_ne, hspk_al, hkpk_ne, hkpk_al, hkpk_80, hinner_addrs, hdqFs_panic,
      hdom_ok, hpa_in, hsa_in⟩ => ?_
  have _ := hsret_ne; have _ := hinner_addrs; have _ := hdqFs_panic
  rw [wsDecPrekeyEval_isPanic_false]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
  refine reaches_pksm_bound_248 (by sep_frame; exact Entails.rfl) fun hct_248 => ?_
  let stackArgs :=
    leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++ leBytes64 spkPtr ++
    leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++ leBytes64 kpkPtr ++
    leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  refine reaches_ptsTo_lt_pow64 (ptr := rb0.sp) (dq := dqSp) (bs := stackArgs)
    (by sep_frame; exact Entails.rfl) fun hsp_args_lt => ?_
  apply Reaches.assert_pure (φ := hops.hrmStack ≤ rb0.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame)
  intro hsp_ge_hrm
  have _ : 16384 ≤ hops.hrmStack := by dsimp only [handshakeDecPrekeyStack] at hstack; omega
  have hf_le : 2144 ≤ rb0.sp.toNat := by omega
  let rem := hops.hrmStack - 2144
  have hrem_eq : hops.hrmStack = 2144 + rem := by omega
  have hrem_need : messageDecryptPrekeyClosureStack m pops sops ≤ rem := by
    dsimp only [handshakeDecPrekeyStack] at hstack
    dsimp only [messageDecryptPrekeyClosureStack]; omega
  have hstackArgs_split := mdp_stackArgs_split rb0.sp dqSp
    (pl.atomAddr preKeyStoreVtAtom.id) spkPtr
    (pl.atomAddr signedPreKeyStoreVtAtom.id) kpkPtr
    (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  sep_rw [Entails.of_eq hstackArgs_split]
  sym_regs; rw [hrem_eq]
  sym_stack_alloc 2144; sym_steps to 0x28
  rw [show (rb0.sp - 48#64) - 2096#64 = rb0.sp - 2144#64 by bv_omega]
  sym_reclaim rb0.sp - 2144#64, 2096
  sym_steps to 0x60; sym_bind_regs rCall
  sep_rw [Entails.of_eq hstackArgs_split.symm]
  rw [show (rb0.sp - 48#64) - 88#64 = (rb0.sp - 2144#64) + 0x7d8#64 by bv_omega,
    show (rb0.sp - 48#64) - 1#64 = (rb0.sp - 2144#64) + 0x82f#64 by bv_omega,
    show rb0.sp - 48#64 = (rb0.sp - 2144#64) + 0x830#64 by bv_omega]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.add_sub_cancel_left]
  sym_uninit_split (rb0.sp - 2144#64) + 0x7f0#64, [8, 48, 8]
  refine reaches_apply_sub
    (ws_fold_mdpFutureInit_stk pl rb0 (rb0.sp - 2144#64) ctPtr remotePtr localPtr
      sessPtr idPtr opkPtr spkPtr kpkPtr
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (B := MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr
      kpkPtr nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName
      rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
      physAvail slotsAvail)
    Entails.rfl (by dsimp only [MdpEnvOwn]; sep_frame; exact Entails.rfl) ?_
  have ⟨hrC_x0, hrC_x1, hrC_x2, hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hspF_al,
      hfut_bnd, hcx_ne, hcx_al, hcx_24, hcsprng_ne⟩ :
      rCall.x0 = (rb0.sp - 2144#64) + 0x7f8#64 ∧ rCall.x1 = rb0.sp - 2144#64 ∧
      rCall.x2 = (rb0.sp - 2144#64) + 0x7d8#64 ∧ (rb0.sp - 2144#64) + 0x7f8#64 ≠ 0#64 ∧
      ((rb0.sp - 2144#64) + 0x7f8#64).toNat % 8 = 0 ∧ ((rb0.sp - 2144#64) + 0x7f8#64).toNat + 48 ≤ 2 ^ 64 ∧
      rb0.sp - 2144#64 ≠ 0#64 ∧ (rb0.sp - 2144#64).toNat % 16 = 0 ∧ (rb0.sp - 2144#64).toNat + 0x7d8 ≤ 2 ^ 64 ∧
      (rb0.sp - 2144#64) + 0x7d8#64 ≠ 0#64 ∧ ((rb0.sp - 2144#64) + 0x7d8#64).toNat % 8 = 0 ∧
      ((rb0.sp - 2144#64) + 0x7d8#64).toNat + 24 ≤ 2 ^ 64 ∧ (rb0.sp - 2144#64) + 0x82f#64 ≠ 0#64 := by
    dsimp only [rCall]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega
  have hpa_cl : wsDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail :=
    Nat.le_trans hphys hpa_in
  have hsa_cl : wsDecPrekeySlots pops sops ≤ slotsAvail :=
    Nat.le_trans hslots hsa_in
  sym_call (hclosure ((rb0.sp - 2144#64) + 0x7f8#64) (rb0.sp - 2144#64)
    ((rb0.sp - 2144#64) + 0x7d8#64) ((rb0.sp - 2144#64) + 0x82f#64))
  sym_bind_regs rRet; have hcsRet : CalleeSavedPreserved rCall _ := ‹_›
  rw [show 2144 + rem = rem + 2144 by omega]
  have hrRet_29 : rRet.x29 = (rb0.sp - 2144#64) + 0x830#64 := by dsimp only [rRet]; bv_omega
  have hsimd_ret : SimdCsEq rb0 rRet :=
    ⟨hcsRet.d8_eq, hcsRet.d9_eq, hcsRet.d10_eq, hcsRet.d11_eq,
     hcsRet.d12_eq, hcsRet.d13_eq, hcsRet.d14_eq, hcsRet.d15_eq⟩
  cases hres : wsDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
  | panic =>
    dsimp only; sym_open_inv as ⟨hf⟩; exact False.elim hf
  | err =>
    dsimp only; sym_open_inv as ⟨hf⟩; exact False.elim hf
  | ok val =>
    rcases val with ⟨pt, c1, c2, c4, c5, c6, c7⟩
    dsimp only [MdpClosureReadyPost, MdpEnvOwn]
    sym_open_inv as ⟨pa', sa', np', tp', hpa', hsa'⟩
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (ws_decrypt_prekey_epilogue_64 (rb := rRet) (pt := pt)
        (wakerVt := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id)
        m hcode hsp0 hf_le hsret_al hsret_48 rfl rfl hrRet_29
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsimd_ret ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp')
    rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]; sep_perm

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import VerifiedLibraries.Mallocng
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import BugInjection.Proofs.Computational.Tier1a.MdpCommon

/-!
# Top-Level `Natural/Bug33` `decrypt_prekey` Contract (`Bug33DecryptPrekey`)

Composes `Bug33DecryptPrekey1..4` (Stage A + Stage B on the OPK happy path)
with `HandshakeTryDecrypt.try_decrypt_with_state_of_narrow_ctx` and the
45-instruction outer wrapper (`bug33OuterWin_000` + `bug33OuterWin_140`, frame
`2112` B) to prove `bug33_decrypt_prekey_ok` against `handshakeDecryptPrekeySpec`
with `Bug33`'s OPK-preserving evaluator `bug33DecPrekeyEval` (`chOpk` unchanged).
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep hiding ptsToU64_pair_eq
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng hiding mallocPhysCost_le_linear
open VerifiedLibraries.Mallocng.Pure
open CryptoGames.LibsignalSession
open CryptoGames.LibsignalSessionApi
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoVerification.LibsignalSpqrV1
open LibsignalBinary.Generated.Cli
open LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmPlacement handshakeDecryptPrekeySym
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool kemKeyPairOpt
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeChainCloneAtom handshakeDecryptPrekeyAtom
  messageDecryptPrekeyClosureAtom reaches_pure_4th tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (
  TryDecryptWithStateBounded evalTryDecryptWithState tryDecryptPhysCost
  tryDecryptSlotsCost tryDecryptStackNeed tryDecryptWithStateSpec
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt (
  try_decrypt_with_state_of_narrow_ctx
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid peerTrustedBool regs_eq_of_fields
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  SimdCsEq pure_eq_emp ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3
open BugInjection.Proofs.Computational.Tier1a.MdpCommon
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey2
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey3
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4

/-! ## 1. `Bug33` Pure Domain & OPK-Preserving Evaluator -/

/-- Pure domain predicate for `Bug33`'s OPK happy path through
`libsignal_cli_handshake::decrypt_prekey` (`load_session = none`,
`promote_matching = false`, `opkId = some`, fresh Bob session decrypts and
commits with `chOpk` left intact). -/
def bug33DecPrekeyDom
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) : Prop :=
  rName.length ≤ 8180 ∧
  pm.message.ciphertext.length ≤ pm.serialized.length ∧
  chIdPeers.length ≤ 64 ∧ chKpkOt.length ≤ 64 ∧
  chKpkLr.length ≤ 64 ∧ chSess.length ≤ 64 ∧
  DirValidRead entries sessionsDirBytes chSess (addressTextBytes rName rDev) ∧
  (∀ bs, dirGetOpt entries sessionsDirBytes chSess
      (addressTextBytes rName rDev) = some bs → bs ≠ [] →
    sops.sessDeserBounded bs) ∧
  evalLoadSession sops.sessDec entries chSess rName rDev = some none ∧
  DirValidRead entries identitiesDirBytes chIdPeers rName ∧
  (∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt ∧
    peerTrustedBool peerOpt pm.identityKey = true) ∧
  pops.promoteMatchingBounded [] none ∧
  pops.promoteMatch [] none pm.messageVersion.toNat pm.baseKey.serialize =
    some (false, [], none) ∧
  pm.messageVersion ≠ 3#8 ∧
  ∃ (kp : KyberPayload) (opkId : BitVec 32)
      (spkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure)
      (ourSpkKp : KeyPair)
      (kpkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure)
      (kpkPub kpkSec : List (BitVec 8))
      (opkRec : CryptoVerification.RecordCodecs.PreKeyRecord)
      (ourOpkKp : KeyPair)
      (ourIk : IdentityKey) (ourIdSk : PrivateKey)
      (bobSd0 : ProtoSessionData) (localRegId : BitVec 32)
      (pt : List (BitVec 8)) (sd'' : ProtoSessionData)
      (chOt' chLr' : DirChanges) (serBs : List (BitVec 8)),
    pm.kyberPayload = some kp ∧
    pm.preKeyId = some opkId ∧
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
    DirValidRead entries oneTimePreKeysDirBytes chOpk
      (decimalBytes opkId.toNat) ∧
    evalGetPreKey entries chOpk opkId = some opkRec ∧
    curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey =
      .ok ourOpkKp ∧
    DirValidRead entries [] chIdOwn idKeyPairFileBytes ∧
    evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) ∧
    Kyber1024DecapsTerminates kpkSec ∧
    pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kp.ciphertext (some ourOpkKp) ∧
    pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext (some ourOpkKp)
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp =
      .ok bobSd0 ∧
    pops.archiveCurrBounded none ∧
    pops.promotePrev [] none = [] ∧
    DirValidRead entries [] chIdOwn regIdFileBytes ∧
    evalGetLocalRegId entries chIdOwn = some localRegId ∧
    let bobSd : ProtoSessionData :=
      { bobSd0 with
        remoteRegistrationId := pm.registrationId
        localRegistrationId := localRegId }
    Bug33FreshBobSd bobSd pm.message.messageVersion ∧
    TryDecryptWithStateBounded F K pops bobSd pm.message rName lName tape ∧
    pops.tryDecryptPred bobSd pm.message .preKey rName rDev lName lDev tape ∧
    pops.allowSetSessionState ∧
    evalTryDecryptWithState F K pops bobSd pm.message .preKey rName
      (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd'') ∧
    DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes) ∧
    evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId
      pm.baseKey = (true, chOt', chLr') ∧
    sops.sessSerBounded [] (some sd'') ∧
    sops.sessEnc [] (some sd'') = some serBs

/-- OPK-preserving evaluator for `Bug33`'s `decrypt_prekey`: identical to clean
`handshakeDecPrekeyEval` on the OPK happy path except `chOpk` is returned
unchanged (no `remove_pre_key`). -/
def bug33DecPrekeyEval
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges ×
      DirChanges × DirChanges × DirChanges) :=
  match evalLoadSession sops.sessDec entries chSess rName rDev with
  | some none =>
    match handshakeProcessPrekeyEval pops entries pm rName lName
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk none with
    | some ([], sd, some (kpkId, spkId), some _opkId) =>
      let sessVer : BitVec 32 :=
        if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
      if sessVer != pm.message.messageVersion.zeroExtend 32 then .err
      else
        match evalTryDecryptWithState F K pops sd pm.message .preKey
          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
        | .ok (pt, sd'') =>
          let chPeers' :=
            dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize
          let (ok, chOt', chLr') :=
            evalMarkKyberUsed entries chKpkOt chKpkLr kpkId spkId pm.baseKey
          if ok then
            match sops.sessEnc [] (some sd'') with
            | some serBs =>
              let chSess' :=
                dirUpsert chSess (addressTextBytes rName rDev) serBs
              .ok (pt, chIdOwn, chPeers', chOt', chLr', chOpk, chSess')
            | none => .err
          else .err
        | .err => .err
        | .panic => .panic
    | _ => .err
  | _ => .err

/-! ## 2. Narrow Closure Context & `Bug33` Future Layout -/

/-- Minimal persistent context for `Bug33`'s `decrypt_prekey` (closure +
outer wrapper + `try_decrypt_with_state` + trait vtables + log off). -/
def Bug33DecryptLoadedCtx (pl : LinkPlacement) : SepProp :=
  Bug33DecryptPrekeyCtx pl ∗
  CodeAtomLoaded bug33MdpWin_0420
    (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0420.id 0x420) ∗
  TryDecryptLoadedCtx pl ∗
  StoresTraitVtablesLoaded pl ∗
  MaxLogOffCtx pl

instance instSepPersistentBug33DecryptLoadedCtx (pl : LinkPlacement) :
    SepPersistent (Bug33DecryptLoadedCtx pl) := by
  unfold Bug33DecryptLoadedCtx Bug33DecryptPrekeyCtx MaxLogOffCtx
    StoresTraitVtablesLoaded ptsToU64
  dsimp only
  infer_instance

/-- Initial `Bug33` `message_decrypt_prekey` future state (`0x7b8` B, state byte
at `+0x2a4`). -/
def Bug33MdpFutureInitOwn (pl : LinkPlacement)
    (futPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr : BitVec 64) : SepProp :=
  MdpArgsBlock pl futPtr
    { pollSretPtr := 0#64, futPtr := futPtr, cxPtr := 0#64, ctPtr := ctPtr,
      remoteAddrPtr := remotePtr, localAddrPtr := localPtr,
      sessionStorePtr := sessPtr, identityStorePtr := idPtr,
      preKeyStorePtr := opkPtr, signedPreKeyStorePtr := spkPtr,
      kyberPreKeyStorePtr := kpkPtr, csprngPtr := csprngPtr, wakerVt := 0#64 } ∗
  ptsToUninit (futPtr + 0x70#64) 0x234 ∗
  ptsToU8 (futPtr + 0x2a4#64) .full 0#8 ∗
  ptsToUninit (futPtr + 0x2a5#64) 0x513

/-- Ready closure postcondition for `Bug33` (`0x7b8` B future with state `1#8` at
`+0x2a4`). -/
def Bug33MdpClosureReadyPost {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (pollSretPtr futPtr : BitVec 64) (optPt : Option (List (BitVec 8))) :
    SepProp :=
  PollReadyVecResultOwn m.Block pollSretPtr optPt ∗
  ptsToUninit futPtr 0x2a4 ∗
  ptsToU8 (futPtr + 0x2a4#64) .full 1#8 ∗
  ptsToUninit (futPtr + 0x2a5#64) 0x513

/-- `AbiSpec` for `Bug33`'s mutated `message_decrypt_prekey<Coins>` closure. -/
def bug33MdpClosureSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
      csprngPtr ≠ 0#64 ∧ innerAddrs = pm.message.addresses ∧
      bug33DecPrekeyDom F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape ∧
      handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ physAvail ∧
      handshakeDecPrekeySlots pops sops pm.serialized.length ≤ slotsAvail⌝ ∗
    ptsToUninit pollSretPtr 48 ∗
    Bug33MdpFutureInitOwn pl futPtr ctPtr remotePtr localPtr sessPtr idPtr
      opkPtr spkPtr kpkPtr csprngPtr ∗
    MdpWakerCtxOwn cxPtr wakerVt ∗
    MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev
      lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
      physAvail slotsAvail
  post := fun _ _ =>
    match bug33DecPrekeyEval F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
    | .ok (pt, c1, c2, c4, c5, c6, c7) =>
      ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
        ⌜physAvail - handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ pa ∧
          slotsAvail - handshakeDecPrekeySlots pops sops pm.serialized.length ≤ sa⌝ ∗
        Bug33MdpClosureReadyPost m pollSretPtr futPtr (some pt) ∗
        MdpWakerCtxOwn cxPtr wakerVt ∗
        MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
          np' dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev
          lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa sa
    | _ => ⌜False⌝

#derive_abi_frames bug33MdpClosureSpec

attribute [local simp] bug33MdpClosureSpec_frameX16 bug33MdpClosureSpec_frameX30

/-! ## 3. Closure Composition (`bug33_mdp_closure_ok`) -/

attribute [local simp] readSlice_zero_pair64 word64_pair_0 word64_pair_8 word128_pair_16

private theorem b33_phys_le (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ctLen serLen : Nat) (hct : ctLen ≤ serLen) :
    (200000 + sops.sessPollPhys) + ((200000 + sops.pollPhys) +
    ((200000 + pops.callPhys) + ((300000 + sops.spkPollPhys) +
    ((4500000 + sops.kpkPollPhys) + ((200000 + sops.keyPollPhys) +
    ((400000 + pops.callPhys + sops.keyPollPhys) + ((pops.callPhys + sops.pollPhys) +
    (10000000 + ((tryDecryptPhysCost pops ctLen + pops.callPhys + mallocPhysCost 32) +
    (2 * mallocPhysCost 32 + sops.pollPhys + sops.keyPollPhys + sops.sessPollPhys)))))))))) ≤
    handshakeDecPrekeyPhys pops sops serLen := by
  have hmc32p := mallocPhysCost_le_linear 32
  have htdp := tryDecryptPhysCost_le_linear pops ctLen
  unfold handshakeDecPrekeyPhys; omega

private theorem b33_slots_le (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (ctLen serLen : Nat) :
    (64 + sops.sessPollSlots) + ((64 + sops.pollSlots) +
    ((64 + pops.callSlots) + ((64 + sops.spkPollSlots) +
    ((256 + sops.kpkPollSlots) + ((64 + sops.keyPollSlots) +
    ((128 + pops.callSlots + sops.keyPollSlots) + ((pops.callSlots + sops.pollSlots) +
    (640 + ((tryDecryptSlotsCost pops ctLen + pops.callSlots + mallocSlotsCost 32) +
    (2 * mallocSlotsCost 32 + sops.pollSlots + sops.keyPollSlots + sops.sessPollSlots)))))))))) ≤
    handshakeDecPrekeySlots pops sops serLen := by
  have hmc32s := mallocSlotsCost_le_const 32
  have htds := tryDecryptSlotsCost_le_const pops ctLen
  unfold handshakeDecPrekeySlots; omega

private theorem b33_stack_split {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) :
    let rem := messageDecryptPrekeyClosureStack m pops sops - 3280
    messageDecryptPrekeyClosureStack m pops sops = rem + 3280 ∧
    48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem ∧
    48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem ∧
    304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem ∧
    64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem ∧
    64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack + pops.callStack ≤ rem ∧
    1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem ∧
    64 + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem ∧
    208 + m.mallocStackNeed ≤ rem ∧
    208 + tryDecryptStackNeed m pops + pops.callStack + m.mallocStackNeed + m.freeStackNeed ≤ rem ∧
    208 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem := by
  dsimp only [messageDecryptPrekeyClosureStack]; omega

theorem bug33_mdp_closure_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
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
    (hpl : CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ Bug33DecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hchain : ∀ srcBlock sretPtr srcPtr dq ch pa sa,
      AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
        (bug33ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch pa sa
          m.mallocStackNeed))
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id) ctx
      (bug33MdpClosureSpec m F K pops sops pollSretPtr futPtr cxPtr ctPtr
        remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr wakerVt
        nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev
        lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) := by
  have hctxB : ctx ⊢ Bug33DecryptPrekeyCtx pl :=
    Entails.trans hctx (by unfold Bug33DecryptLoadedCtx; sep_cancel)
  have h420 : ctx ⊢ CodeAtomLoaded bug33MdpWin_0420
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
        bug33MdpWin_0420.id 0x420) :=
    Entails.trans hctx (by unfold Bug33DecryptLoadedCtx; sep_cancel)
  have htd : ctx ⊢ TryDecryptLoadedCtx pl :=
    Entails.trans hctx (by unfold Bug33DecryptLoadedCtx; sep_cancel)
  have hvt : ctx ⊢ StoresTraitVtablesLoaded pl :=
    Entails.trans hctx (by unfold Bug33DecryptLoadedCtx; sep_cancel)
  have hlog : ctx ⊢ MaxLogOffCtx pl :=
    Entails.trans hctx (by unfold Bug33DecryptLoadedCtx; sep_cancel)
  have htry := try_decrypt_with_state_of_narrow_ctx m F K pops abortPre hpl
    hndef_mc htd hrt hm hp hs.protocol_addr_fmt_ok hs.spqr_recv_panic
    (hevict := hevict) (hcommit := hcommit) (hmlkem := hmlkem)
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [bug33MdpClosureSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2,
      hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hfut_al, hfut_bnd,
      hcx_ne, hcx_al, hcx_24, hct_ne, hct_al, hct_248,
      hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al,
      hid_ne, hid_al, hid_80, hopk_ne, hopk_al, hspk_ne, hspk_al,
      hkpk_ne, hkpk_al, hkpk_80, hcsprng_ne, hinner_addrs,
      hdom, hpa_in, hsa_in⟩ => ?_
  rcases hdom with ⟨hrn_len, hct_le_ser, hch_peers, hch_ot, hch_lr, hch_sess,
    hv_sess, hbs_deser, hload_none, hv_peers, ⟨peerOpt, hpeer, htrusted⟩,
    hpm_bnd, hpm_false, hver_ne3,
    kp, opkId, spkRec, ourSpkKp, kpkRec, kpkPub, kpkSec, opkRec, ourOpkKp,
    ourIk, ourIdSk, bobSd0, localRegId, pt, sd'', chOt', chLr', serBs,
    hkp_eq, hopk_id, hv_spk, hb_spk, hspk, hspk_dec,
    hv_kpk_ot, hv_kpk_lr, hb_kpk_ot, hb_kpk_lr, hkpk, hkem,
    hv_opk, hopk, hopk_dec, hv_id, hid, hdec_ok, hbob_pre, hbob,
    hacb, hprom_nil, hv_reg, hlr, hfresh, htry_bnd, htry_pred, hset_allow, htry_ok, hv_lr_bk, hmk_ok,
    hser_bnd, hser_ok⟩
  let a : MdpFrontArgs :=
    { pollSretPtr := pollSretPtr, futPtr := futPtr, cxPtr := cxPtr
      ctPtr := ctPtr, remoteAddrPtr := remotePtr, localAddrPtr := localPtr
      sessionStorePtr := sessPtr, identityStorePtr := idPtr
      preKeyStorePtr := opkPtr, signedPreKeyStorePtr := spkPtr
      kyberPreKeyStorePtr := kpkPtr, csprngPtr := csprngPtr
      wakerVt := wakerVt }
  have ha : MdpFrontArgsValid a :=
    ⟨hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hfut_al, hfut_bnd,
     hcx_ne, hcx_al, hcx_24, hct_ne, hct_al, hct_248,
     hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al,
     hid_ne, hid_al, hid_80, hopk_ne, hopk_al, hspk_ne, hspk_al,
     hkpk_ne, hkpk_al, hkpk_80, hcsprng_ne⟩
  have hpa_le := b33_phys_le pops sops pm.message.ciphertext.length pm.serialized.length hct_le_ser
  have hsa_le := b33_slots_le pops sops pm.message.ciphertext.length pm.serialized.length
  have hp0 := Nat.le_trans hpa_le hpa_in
  have hs0 := Nat.le_trans hsa_le hsa_in
  have heval_ok : bug33DecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
      .ok (pt, chIdOwn, dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize,
        chOt', chLr', chOpk, dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
    have hv3_f : (pm.messageVersion == 3#8) = false := beq_false_of_ne hver_ne3
    have hne_f : ((if bobSd0.sessionVersion == 0#32 then 2#32 else bobSd0.sessionVersion) !=
        pm.message.messageVersion.zeroExtend 32) = false := by
      simpa using hfresh.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    unfold bug33DecPrekeyEval handshakeProcessPrekeyEval
    cases peerOpt with
    | none =>
      simp only [hload_none, hpeer, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpm_false,
        hv3_f, hspk, hspk_dec, hkp_eq, hkpk, hkem, hopk_id, hopk, hopk_dec, Except.toOption,
        Option.map_some, hid, hbob, hlr, hprom_nil, hne_f, htry_ok, hmk_ok, hser_ok]
    | some k =>
      have hk_eq : (k == pm.identityKey) = true := htrusted
      simp only [hload_none, hpeer, hk_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hpm_false, hv3_f, hspk, hspk_dec, hkp_eq, hkpk, hkem, hopk_id, hopk, hopk_dec,
        Except.toOption, Option.map_some, hid, hbob, hlr, hprom_nil, hne_f, htry_ok, hmk_ok,
        hser_ok]
  rw [heval_ok]
  let rem := messageDecryptPrekeyClosureStack m pops sops - 3280
  obtain ⟨hst_eq, hrem_12, hrem_3, hrem_4, hrem_5a, hrem_5b, hrem_6a, hrem_6b,
    hrem_cl, hrem_td, hrem_cm⟩ := b33_stack_split m pops sops
  rw [hst_eq]
  have hargs_eq :
      MdpArgsBlock pl futPtr
        { pollSretPtr := 0#64, futPtr := futPtr, cxPtr := 0#64, ctPtr := ctPtr
          remoteAddrPtr := remotePtr, localAddrPtr := localPtr
          sessionStorePtr := sessPtr, identityStorePtr := idPtr
          preKeyStorePtr := opkPtr, signedPreKeyStorePtr := spkPtr
          kyberPreKeyStorePtr := kpkPtr, csprngPtr := csprngPtr, wakerVt := 0#64 } =
      MdpArgsBlock pl a.futPtr a := rfl
  refine Reaches.mono_pre
    (by dsimp only [Bug33MdpFutureInitOwn, MdpEnvOwn]; rw [hargs_eq]; sep_frame; exact Entails.rfl) <|
    bug33_step1_load_none m a hpl.runtime hpl.no_veneers hctxB hvt hrt hm hs ha
      hsp0 hx0 hx1 hx2 hrem_12 hrn_len hv_sess hbs_deser hload_none
      (mdp_bhead hp0) (mdp_bhead hs0) fun hf_le pa1 sa1 r1 hpa1 hsa1 hsp1 h19_1 h21_1 h24_1
        _ h27_1 _ h29_1 hsimd1 => ?_
  have hp1 := mdp_bnext hp0 hpa1; have hs1 := mdp_bnext hs0 hsa1
  refine reaches_apply_sub (pksm_focus_idKey m.Block a.ctPtr dqCt pm innerAddrs)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    bug33_step2_is_trusted m a hpl.runtime hpl.no_veneers hctxB hvt hrt hm hs ha
      hsp0 hf_le hrem_12 hrn_len hv_peers hpeer htrusted (mdp_bhead hp1) (mdp_bhead hs1)
      hsp1 h19_1 h21_1 h24_1 h27_1 h29_1 hsimd1
      fun pa2 sa2 _wD0 r2 hpa2 hsa2 hsp2 h8_2 h9_2 h10_2 h11_2 h12_2 h13_2 h14_2
        h15_2 h16_2 h19_2 h20_2 h22_2 h23_2 h24_2 h26_2 h29_2 hsimd2 => ?_
  have hp2 := mdp_bnext hp1 hpa2; have hs2 := mdp_bnext hs1 hsa2
  have hc2p := mdp_bchain hpa1 hpa2; have hc2s := mdp_bchain hsa1 hsa2
  refine reaches_apply_sub (sepImp_mp
      (LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    bug33_step3_promote_false m a hpl.runtime hpl.no_veneers hctxB hrt hm hp ha
      hsp0 hf_le hrem_3 (mdp_bhead hp2) (mdp_bhead hs2) hpm_bnd hpm_false hver_ne3
      hsp2 h8_2 h9_2 h10_2 h11_2 h12_2 h13_2 h14_2 h15_2 h16_2 h19_2 h20_2 h22_2
      h23_2 h24_2 h26_2 h29_2 hsimd2
      fun pa3 sa3 r3 hpa3 hsa3 hsp3 h8_3 h19_3 h20_3 h22_3 h24_3 h26_3 h29_3
        hsimd3 => ?_
  have hp3 := mdp_bnext hp2 hpa3; have hs3 := mdp_bnext hs2 hsa3
  have hc3p := mdp_bchain hc2p hpa3; have hc3s := mdp_bchain hc2s hsa3
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    bug33_step4_get_spk m a hpl.runtime hpl.no_veneers hctxB hvt hrt hm hp hs ha
      hsp0 hf_le hrem_4 (mdp_bhead hp3) (mdp_bhead hs3) hv_spk hb_spk hspk hspk_dec
      hkp_eq hsp3 h8_3 h19_3 h20_3 h22_3 h24_3 h26_3 h29_3 hsimd3
      fun kpkFut pa4 sa4 r4 hpa4 hsa4 hsp4 h0_4 h1_4 h19_4 h21_4 h24_4 h26_4 h27_4
        h29_4 hsimd4 => ?_
  have hp4 := mdp_bnext hp3 hpa4; have hs4 := mdp_bnext hs3 hsa4
  have hc4p := mdp_bchain hc3p hpa4; have hc4s := mdp_bchain hc3s hsa4
  refine Reaches.mono_pre (by dsimp only [Bug33KpkDirs]; sep_frame; exact Entails.rfl) <|
    bug33_step5a_get_kpk m a hpl.runtime hpl.no_veneers hctxB hvt hrt hm hrts
      hlog hp hs ha hsp0 hf_le hrem_5a (mdp_bhead hp4) (mdp_bhead hs4) hkp_eq hopk_id
      hv_kpk_ot hv_kpk_lr hb_kpk_ot hb_kpk_lr hkpk hkem hsp4 h0_4 h1_4 h19_4
      h21_4 h24_4 h26_4 h27_4 h29_4 hsimd4
      fun opkFut pa5 sa5 r5 hpa5 hsa5 hsp5 h0_5 h1_5 h19_5 h21_5 h24_5 h26_5
        h27_5 h28_5 h29_5 hsimd5 => ?_
  have hp5 := mdp_bnext hp4 hpa5; have hs5 := mdp_bnext hs4 hsa5
  have hc5p := mdp_bchain hc4p hpa5; have hc5s := mdp_bchain hc4s hsa5
  refine Reaches.mono_pre (by dsimp only [Bug33KpkDirs]; sep_frame; exact Entails.rfl) <|
    bug33_step5b_get_opk m a hpl.runtime hpl.no_veneers hctxB hrt hm hp hs ha
      hsp0 hf_le hrem_5b (mdp_bhead hp5) (mdp_bhead hs5) hv_opk hopk hopk_dec hsp5
      h0_5 h1_5 h19_5 h21_5 h24_5 h26_5 h27_5 h28_5 h29_5 hsimd5
      fun pa6 sa6 r6 hpa6 hsa6 hsp6 h19_6 h21_6 h24_6 h26_6 h27_6 h28_6 h29_6
        hsimd6 => ?_
  have hpa6' := mdp_bsub_le (Nat.le_add_left _ 200000) hpa6
  have hsa6' := mdp_bsub_le (Nat.le_add_left _ 64) hsa6
  have hp6 := mdp_bnext hp5 hpa6'; have hs6 := mdp_bnext hs5 hsa6'
  have hc6p := mdp_bchain hc5p hpa6'; have hc6s := mdp_bchain hc5s hsa6'
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    bug33_step6a_idkp_and_bob m a hpl.runtime hpl.no_veneers hctxB hvt hrt
      hm hp hs ha hsp0 hf_le hrem_6a (mdp_bhead hp6) (mdp_bhead hs6) hkp_eq hv_id
      hid hdec_ok hbob_pre hbob hsp6 h19_6 h21_6 h24_6 h26_6 h27_6 h28_6
      h29_6 hsimd6 hmlkem
      fun localRegFut paL saL rLr hpaL hsaL hspL h0_L h1_L h19_L h21_L
        h24_L h26_L h27_L h29_L hsimdL => ?_
  have hpL := mdp_bnext hp6 hpaL; have hsL := mdp_bnext hs6 hsaL
  have hcLp := mdp_bchain hc6p hpaL; have hcLs := mdp_bchain hc6s hsaL
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    bug33_step6b_local_reg_promote m a hpl.runtime hpl.no_veneers hctxB
      hrt hm hp hs ha hsp0 hf_le hrem_6b (mdp_bhead hpL) (mdp_bhead hsL) hacb
      hkp_eq hv_reg hlr hspL h0_L h1_L h19_L h21_L h24_L h26_L h27_L
      h29_L hsimdL
      fun paB saB rB hpaB hsaB hspB h19_B h21_B h25_B h27_B h29_B hsimdB => ?_
  have hpB := mdp_bnext hpL hpaB; have hsB := mdp_bnext hsL hsaB
  have hcBp := mdp_bchain hcLp hpaB; have hcBs := mdp_bchain hcLs hsaB
  refine Reaches.mono_pre (by rw [hprom_nil]; sep_frame; exact Entails.rfl) <|
    bug33_stageb_clone_15b0 m a hpl.runtime hpl.no_veneers hctxB hrt hm hrts
      hchain ha hsp0 hf_le hrem_cl (mdp_bhead hpB) (mdp_bhead hsB) hfresh
      hspB h19_B h21_B h25_B h27_B h29_B hsimdB
      fun paC saC rC hpaC hsaC hspC h19_C h29_C hsimdC => ?_
  have hpC := mdp_bnext hpB hpaC; have hsC := mdp_bnext hsB hsaC
  have hcCp := mdp_bchain hcBp hpaC; have hcCs := mdp_bchain hcBs hsaC
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    bug33_stageb_try_decrypt_1b70 m a hpl.runtime hpl.no_veneers hctxB hvt hrt
      hm hlog hp hs htry ha hsp0 hf_le hrem_td hinner_addrs htry_bnd htry_pred
      hset_allow htry_ok (mdp_bhead hpC) (mdp_bhead hsC) hspC h19_C h29_C hsimdC
      fun saveFut np' tp' paD saD rD hpaD hsaD hspD h0_D h1_D h19_D
        h24_D h26_D h27_D h28_D h29_D hsimdD => ?_
  have hpaD' : paC - (tryDecryptPhysCost pops pm.message.ciphertext.length +
      pops.callPhys + mallocPhysCost 32) ≤ paD := by simpa only [Nat.sub_sub] using hpaD
  have hsaD' : saC - (tryDecryptSlotsCost pops pm.message.ciphertext.length +
      pops.callSlots + mallocSlotsCost 32) ≤ saD := by simpa only [Nat.sub_sub] using hsaD
  have hpD := mdp_bnext hpC hpaD'; have hsD := mdp_bnext hsC hsaD'
  have hcDp := mdp_bchain hcCp hpaD'; have hcDs := mdp_bchain hcCs hsaD'
  refine Reaches.mono_pre (by dsimp only [MdpCommitDirs]; sep_frame; exact Entails.rfl) <|
    bug33_stageb_commit_01e0 m a hpl.runtime hpl.no_veneers hctxB h420 hvt hrt
      hm hs ha hid_80 hkpk_80 hsp0 hf_le hrem_cm hrn_len hch_peers hch_ot
      hch_lr hch_sess hv_peers ⟨peerOpt, hpeer⟩ hv_kpk_ot hv_lr_bk hmk_ok
      hser_bnd hser_ok hpD hsD hspD h0_D h1_D h19_D h24_D h26_D h27_D h28_D
      h29_D hsimdD fun paE saE hpaE hsaE => ?_
  have hpaE' : paD - (2 * mallocPhysCost 32 + sops.pollPhys + sops.keyPollPhys +
      sops.sessPollPhys) ≤ paE := by simpa only [Nat.sub_sub] using hpaE
  have hsaE' : saD - (2 * mallocSlotsCost 32 + sops.pollSlots + sops.keyPollSlots +
      sops.sessPollSlots) ≤ saE := by simpa only [Nat.sub_sub] using hsaE
  have hcEp := mdp_bchain hcDp hpaE'; have hcEs := mdp_bchain hcDs hsaE'
  rw [mdp_bsum11] at hcEp hcEs
  refine Entails.trans ?_ (sepExists_intro _ paE)
  refine Entails.trans ?_ (sepExists_intro _ saE)
  refine Entails.trans ?_ (sepExists_intro _ np')
  refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨mdp_bend hpa_le hcEp, mdp_bend hsa_le hcEs⟩, emp_sepConj]
  dsimp only [Bug33MdpClosureReadyPost, MdpEnvOwn, MdpCommitDirs, a]
  exact Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _)

/-! ## 4. Outer 45-Instruction Wrapper (`bug33_decrypt_prekey_ok`) -/

private theorem bug33_fold_outerFuture_stk (pl : LinkPlacement)
    (rb0 : MachineRegs)
    (spF ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      wakerVt : BitVec 64) :
    (ptsTo spF .full (leBytes64 ctPtr ++ leBytes64 remotePtr) ∗
     ptsTo (spF + 16#64) .full (leBytes64 localPtr ++ leBytes64 sessPtr) ∗
     ptsTo (spF + 32#64) .full
       (leBytes64 (pl.atomAddr sessionStoreVtAtom.id) ++ leBytes64 idPtr) ∗
     ptsTo (spF + 48#64) .full
       (leBytes64 (pl.atomAddr identityStoreVtAtom.id) ++ leBytes64 opkPtr) ∗
     ptsTo (spF + 64#64) .full
       (leBytes128 (spkPtr ++ pl.atomAddr preKeyStoreVtAtom.id) ++
        leBytes128 (word128OfBytesLE
          (leBytes64 (pl.atomAddr preKeyStoreVtAtom.id) ++
           (leBytes64 spkPtr ++
            (leBytes64 (pl.atomAddr signedPreKeyStoreVtAtom.id) ++
             leBytes64 kpkPtr))) 16)) ∗
     ptsTo (spF + 96#64) .full
       (leBytes64 (pl.atomAddr kyberPreKeyStoreVtAtom.id) ++
        leBytes64 (spF + 0x80f#64)) ∗
     ptsToUninit (spF + 0x70#64) 0x234 ∗
     ptsTo (spF + 0x2a4#64) .full [BitVec.truncate 8 0#64] ∗
     ptsToUninit (spF + 0x2a5#64) 0x513 ∗
     ptsTo (spF + 0x7b8#64) .full (leBytes64 wakerVt ++ leBytes64 wakerVt) ∗
     ptsTo (spF + 0x7c8#64) .full (leBytes64 0#64) ∗
     ptsTo (spF + 0x810#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
     ptsTo (spF + 0x820#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x21) ∗
     ptsTo (spF + 0x830#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) ⊢
    (Bug33MdpFutureInitOwn pl spF ctPtr remotePtr localPtr sessPtr idPtr opkPtr
       spkPtr kpkPtr (spF + 0x80f#64) ∗
     MdpWakerCtxOwn (spF + 0x7b8#64) wakerVt ∗
     DecryptOuterSavedRegs (spF + 0x810#64) rb0) := by
  have hq1 (a b c d : BitVec 64) :
      leBytes128 (word128OfBytesLE
        (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16) =
        leBytes64 c ++ leBytes64 d := by
    rw [← List.append_assoc, ← leBytes128_append64 b a, ← leBytes128_append64 d c,
      word128_pair_16, leBytes128_append64]
  rw [← ptsToU128_pair_eq]
  dsimp only [Bug33MdpFutureInitOwn, MdpArgsBlock, MdpWakerCtxOwn,
    DecryptOuterSavedRegs, ptsToU128, ptsToU8]
  rw [leBytes128_append64, hq1, show BitVec.truncate 8 0#64 = 0#8 from rfl]
  simp only [← ptsToU64_pair_eq, BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [ptsToU64]; sep_perm

private theorem bug33_outer_epilogue_154 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    {rb0 rb : MachineRegs} {rem : Nat} {sretPtr wakerVt : BitVec 64}
    {optPt : Option (List (BitVec 8))} {w0 : BitVec 64} {bs40 : List (BitVec 8)}
    {Frame Out : SepProp}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 2112 ≤ rb0.sp.toNat)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hl40 : bs40.length = 40)
    (hsp : rb.sp = rb0.sp - 2112#64) (hx19 : rb.x19 = sretPtr)
    (hx29 : rb.x29 = (rb0.sp - 2112#64) + 0x810#64)
    (hcs_mid : rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧
      rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27)
    (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyVecResultOwn m.Block sretPtr optPt ∗ Frame ⊢ Out) :
    Reaches onExit (pl.atomAddr handshakeDecryptPrekeyAtom.id + 0x154#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 2112#64) rem ∗
       ptsToUninit sretPtr 48 ∗
       ptsToU64 ((rb0.sp - 2112#64) + 0x7d8#64) .full w0 ∗
       ptsTo ((rb0.sp - 2112#64) + 0x7e0#64) .full bs40 ∗
       ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
         PollReadyVecResultOwn m.Block sretPtr optPt) ∗
       ptsToUninit (rb0.sp - 2112#64) 0x2a4 ∗
       ptsToU8 ((rb0.sp - 2112#64) + 0x2a4#64) .full 1#8 ∗
       ptsToUninit ((rb0.sp - 2112#64) + 0x2a5#64) 0x513 ∗
       MdpWakerCtxOwn ((rb0.sp - 2112#64) + 0x7b8#64) wakerVt ∗
       ptsToUninit ((rb0.sp - 2112#64) + 0x7d0#64) 8 ∗
       ptsToUninit ((rb0.sp - 2112#64) + 0x808#64) 8 ∗
       DecryptOuterSavedRegs ((rb0.sp - 2112#64) + 0x810#64) rb0 ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (rem + 2112) ∗ Out) := by
  have _ := hsret_al; have _ := hsret_48
  have hspF_al : (rb0.sp - 2112#64).toNat % 16 = 0 := by bv_omega
  refine reaches_with_bug33Outer bug33OuterWin_140 0x140 0x14 hven hctx
    (by decide) rfl (by sep_frame; exact Entails.rfl) fun [_] hcode _ => ?_
  have _ := hcode
  sym_regs
  have hpack_src := ptsTo_u64_tail40_eq_u128x3 ((rb0.sp - 2112#64) + 0x7d8#64) w0 hl40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_src
  sep_rw [Entails.of_eq hpack_src]
  sym_uninit_split sretPtr, [32, 16]
  dsimp only [MdpWakerCtxOwn, DecryptOuterSavedRegs]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x28
  repeat rw [← ptsToU128_pair_eq]
  sym_steps to 0x10
  sym_reclaim rb0.sp - 2112#64, 2112
  sep_rw [Entails.of_eq (stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 2112) hf_le)]
  sep_rw [Entails.of_eq (ptsTo_u64_tail40_eq_u128x3 sretPtr w0 hl40).symm]
  have hout :
      (((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
        ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
          PollReadyVecResultOwn m.Block sretPtr optPt)) ∗ Frame) ⊢ Out :=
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

/-- Top-level `AbiCallOk` contract for `Bug33`'s mutated
`libsignal_cli_handshake::decrypt_prekey` against `handshakeDecryptPrekeySpec`
with `Bug33`'s OPK-preserving evaluator `bug33DecPrekeyEval`. -/
theorem bug33_decrypt_prekey_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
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
    (hpl : CliHrmPlacement pl)
    (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ Bug33DecryptLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl)
    (hchain : ∀ srcBlock sretPtr srcPtr dq ch pa sa,
      AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
        (bug33ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch pa sa
          m.mallocStackNeed))
    (hp : CliExtProtocol onExit pl ctx m F K pops abortEnv)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortEnv)
    (hdom : hops.decPrekeyDom = bug33DecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = bug33DecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤
      hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤
      hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv sretPtr ctPtr remotePtr
        localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr dqCt dqR dqL dqSpk
        dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev chIdOwn
        chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  rw [hpl.sym_decrypt_prekey]
  have hctxB : ctx ⊢ Bug33DecryptPrekeyCtx pl :=
    Entails.trans hctx (by unfold Bug33DecryptLoadedCtx; sep_cancel)
  have hclosure := fun pollSretPtr futPtr cxPtr csprngPtr =>
    bug33_mdp_closure_ok m F K pops sops abortEnv pollSretPtr futPtr cxPtr
      ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr csprngPtr
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id) nextPtr
      dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail
      slotsAvail hpl hndef_mc hctx hrt hm hrts hchain hp hs hevict hcommit hmlkem
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [handshakeDecryptPrekeySpec]; rw [hdom, heval]
  refine reaches_pure_4th fun ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
      hsret_ne, hsret_al, hsret_48, hct_ne, hct_al, hrem_ne, hrem_al, hloc_ne,
      hloc_al, hsess_ne, hsess_al, hid_ne, hid_al, hid_80, hopk_ne, hopk_al,
      hspk_ne, hspk_al, hkpk_ne, hkpk_al, hkpk_80, hinner_addrs, hdqFs_panic,
      hdom_ok, hpa_in, hsa_in⟩ => ?_
  have _ := hsret_ne; have _ := hinner_addrs; have _ := hdqFs_panic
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
  have _ : 16384 ≤ hops.hrmStack := by
    dsimp only [handshakeDecPrekeyStack] at hstack; omega
  have hf_le : 2112 ≤ rb0.sp.toNat := by omega
  let rem := hops.hrmStack - 2112
  have hrem_eq : hops.hrmStack = 2112 + rem := by omega
  have hrem_need : messageDecryptPrekeyClosureStack m pops sops ≤ rem := by
    dsimp only [handshakeDecPrekeyStack] at hstack
    dsimp only [messageDecryptPrekeyClosureStack]; omega
  have hstackArgs_split := mdp_stackArgs_split rb0.sp dqSp
    (pl.atomAddr preKeyStoreVtAtom.id) spkPtr
    (pl.atomAddr signedPreKeyStoreVtAtom.id) kpkPtr
    (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  sep_rw [Entails.of_eq hstackArgs_split]
  sym_regs; rw [hrem_eq]
  rw [← BitVec.add_zero (pl.atomAddr handshakeDecryptPrekeyAtom.id)]
  refine reaches_with_bug33Outer bug33OuterWin_000 0x0 0x0 hpl.no_veneers hctxB
    (by decide) rfl (by sep_frame; exact Entails.rfl) fun [_] hcode0 hven0 => ?_
  have _ := hcode0
  have hv_60 := hven0 bug33OuterWin_000.id 0x60; have _ := hv_60
  sym_stack_alloc 2112; sym_steps to 0x28
  rw [show (rb0.sp - 48#64) - 2064#64 = rb0.sp - 2112#64 by bv_omega]
  sym_reclaim rb0.sp - 2112#64, 2064
  sym_steps to 0x60; sym_bind_regs rCall
  sep_rw [Entails.of_eq hstackArgs_split.symm]
  rw [show (rb0.sp - 48#64) - 88#64 = (rb0.sp - 2112#64) + 0x7b8#64 by bv_omega,
      show (rb0.sp - 48#64) - 1#64 = (rb0.sp - 2112#64) + 0x80f#64 by bv_omega,
      show rb0.sp - 48#64 = (rb0.sp - 2112#64) + 0x810#64 by bv_omega]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.add_sub_cancel_left]
  sym_uninit_split (rb0.sp - 2112#64) + 0x7d0#64, [8, 48, 8]
  rw [show (shiftAtomPl pl handshakeDecryptPrekeyAtom.id bug33OuterWin_000.id 0).atomAddr
        lanon_f338034f43cf1bed19add95adef97012_1Atom.id =
      pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id from rfl]
  refine reaches_apply_sub
    (bug33_fold_outerFuture_stk pl rb0 (rb0.sp - 2112#64) ctPtr remotePtr
      localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (B := MdpEnvOwn m ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr
      kpkPtr nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
      rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk
      chSess tape physAvail slotsAvail)
    Entails.rfl (by dsimp only [MdpEnvOwn]; sep_frame; exact Entails.rfl) ?_
  have ⟨hrC_x0, hrC_x1, hrC_x2, hpsr_ne, hpsr_al, hpsr_48, hfut_ne, hspF_al,
      hfut_bnd, hcx_ne, hcx_al, hcx_24, hcsprng_ne⟩ :
      rCall.x0 = (rb0.sp - 2112#64) + 0x7d8#64 ∧ rCall.x1 = rb0.sp - 2112#64 ∧
      rCall.x2 = (rb0.sp - 2112#64) + 0x7b8#64 ∧ (rb0.sp - 2112#64) + 0x7d8#64 ≠ 0#64 ∧
      ((rb0.sp - 2112#64) + 0x7d8#64).toNat % 8 = 0 ∧ ((rb0.sp - 2112#64) + 0x7d8#64).toNat + 48 ≤ 2 ^ 64 ∧
      rb0.sp - 2112#64 ≠ 0#64 ∧ (rb0.sp - 2112#64).toNat % 16 = 0 ∧ (rb0.sp - 2112#64).toNat + 0x7d8 ≤ 2 ^ 64 ∧
      (rb0.sp - 2112#64) + 0x7b8#64 ≠ 0#64 ∧ ((rb0.sp - 2112#64) + 0x7b8#64).toNat % 8 = 0 ∧
      ((rb0.sp - 2112#64) + 0x7b8#64).toNat + 24 ≤ 2 ^ 64 ∧ (rb0.sp - 2112#64) + 0x80f#64 ≠ 0#64 := by
    dsimp only [rCall]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega
  have hpa_cl := Nat.le_trans hphys hpa_in
  have hsa_cl := Nat.le_trans hslots hsa_in
  have hcl_sub :
      AbiCallOk onExit
        ((shiftAtomPl pl handshakeDecryptPrekeyAtom.id bug33OuterWin_000.id 0).atomAddr
          messageDecryptPrekeyClosureAtom.id)
        (CodeAtomLoaded bug33OuterWin_000
          (shiftAtomPl pl handshakeDecryptPrekeyAtom.id bug33OuterWin_000.id 0) ∗ ctx)
        (bug33MdpClosureSpec m F K pops sops
          ((rb0.sp - 2112#64) + 0x7d8#64) (rb0.sp - 2112#64)
          ((rb0.sp - 2112#64) + 0x7b8#64) ctPtr remotePtr localPtr sessPtr idPtr
          opkPtr spkPtr kpkPtr ((rb0.sp - 2112#64) + 0x80f#64)
          (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id) nextPtr
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName
          lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
          physAvail slotsAvail) := by
    rw [show (shiftAtomPl pl handshakeDecryptPrekeyAtom.id bug33OuterWin_000.id 0).atomAddr
          messageDecryptPrekeyClosureAtom.id =
        pl.atomAddr messageDecryptPrekeyClosureAtom.id from rfl]
    exact AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hclosure ((rb0.sp - 2112#64) + 0x7d8#64) (rb0.sp - 2112#64)
        ((rb0.sp - 2112#64) + 0x7b8#64) ((rb0.sp - 2112#64) + 0x80f#64))
  sym_call hcl_sub
  sym_bind_regs rRet; have hcsRet : CalleeSavedPreserved rCall _ := ‹_›
  rw [show 2112 + rem = rem + 2112 by omega]
  have hrRet_29 : rRet.x29 = (rb0.sp - 2112#64) + 0x810#64 := by
    dsimp only [rRet]; bv_omega
  have hsimd_ret : SimdCsEq rb0 rRet :=
    ⟨hcsRet.d8_eq, hcsRet.d9_eq, hcsRet.d10_eq, hcsRet.d11_eq,
     hcsRet.d12_eq, hcsRet.d13_eq, hcsRet.d14_eq, hcsRet.d15_eq⟩
  cases hres : bug33DecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape with
  | panic =>
    dsimp only; sym_open_inv as ⟨hf⟩; exact False.elim hf
  | err =>
    dsimp only; sym_open_inv as ⟨hf⟩; exact False.elim hf
  | ok val =>
    rcases val with ⟨pt, c1, c2, c4, c5, c6, c7⟩
    dsimp only [Bug33MdpClosureReadyPost, MdpEnvOwn, HrmEval.isPanic]
    simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
    sym_open_inv as ⟨pa', sa', np', tp', hpa', hsa'⟩
    refine reaches_apply_sub
      (relocHead_pollReadyVecResult m.Block pt
        ((rb0.sp - 2112#64) + 0x7d8#64) sretPtr hsret_48)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bs40, hw0_ne, hl40⟩
    rw [show ((rb0.sp - 2112#64) + 0x7d8#64) + 8#64 =
          (rb0.sp - 2112#64) + 0x7e0#64 by bv_omega]
    sym_steps to 0x6c; sym_branch hpend; swap
    · exact False.elim
        ((by intro heq; apply hw0_ne; bv_omega : w0 + 3#64 ≠ 0#64)
          (by simpa using hpend))
    sym_bind_regs r154
    rw [show (shiftAtomPl pl handshakeDecryptPrekeyAtom.id bug33OuterWin_000.id 0).atomAddr
            bug33OuterWin_000.id + 0x154#64 =
        pl.atomAddr handshakeDecryptPrekeyAtom.id + 0x154#64 by
      dsimp only [shiftAtomPl, shiftAtomAddr]; simp only [BEq.rfl, ↓reduceIte, BitVec.add_zero]]
    refine Reaches.mono_pre
      (Entails.trans (sepConj_elim_right _ _) (by sep_frame; exact Entails.rfl))
      (bug33_outer_epilogue_154 (rb := r154) (optPt := some pt) (w0 := w0)
        (bs40 := bs40)
        (wakerVt := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_1Atom.id)
        m hpl.no_veneers hctxB hsp0 hf_le hsret_al hsret_48 hl40 rfl rfl hrRet_29
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hsimd_ret ?_)
    refine Entails.trans ?_ (sepExists_intro _ pa')
    refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp')
    rw [pure_eq_emp ⟨by omega, by omega⟩, emp_sepConj]; sep_perm

end BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey

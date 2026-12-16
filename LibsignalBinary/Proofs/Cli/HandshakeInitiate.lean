/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate0 -- proof-setup: allow-public-import
import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.Cli.HandshakeInitiate1
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4
import LibsignalBinary.Proofs.Cli.RatchetClone0

/-!
# Top-Level `libsignal_cli_handshake::initiate` Proof (`Cli.HandshakeInitiate`)

Assembles the seven stage theorems (`+0x0000..+0x18bc`) into the top-level AAPCS64 contract
`handshake_initiate_ok` (`HrmSpecs.handshakeInitiateSpec`) for `libsignal_cli_handshake::initiate`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk
  StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  fdCredit fsEntries emp_sepConj sepConj_emp sepConj_comm sepConj_assoc
  sepExists_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey ChainKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own KeyPairAt ChainKeyAt ProtoSessionData SessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  handshakeInitiateSym CliHrmPlacement CliHrmLoadedCtx CliHandshakeInitCodeCtx
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  addressTextBytes CliAddressOwn PreKeyBundleData PreKeyBundleOwn
  PollReadyUnitResultOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrInitialStateRes)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  sessionStoreVtAtom identityStoreVtAtom dirUpsert
  evalLoadSession evalPeerIdentity evalGetIdentityKeyPair evalGetLocalRegId
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliStoresSpqrOps CliExtStoresSpqr
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval CliHrmModelOps handshakeInitiateSpec)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom pers_pair)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  CliHandshakeInitLoadedCtx
  initKeyPairFromRaw32 initKemCoins initBuildSecrets initSpqrParams initBuildSessionState
  handshakeInitDom handshakeInitEval handshakeInitEval_isPanic_false
  handshakeInitPhys handshakeInitSlots handshakeInitStack
  InitiateLocals InitiateWakerSlots
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (initiate_prechecks_to_3b4)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (InitiateParams75c initiate_step_3b4_to_75c)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (
  dhStageEval reaches_mono_pre' sub_step le_sub_of_le sub_mono_l initiate_step_75c_to_b68
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b3 (initiate_step_b68_to_109c initiate_step_109c_to_12e8)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b4 (
  InitiateParams45a initPreRegSessionState initiate_step_12e8_to_14ac initiate_step_14ac_to_ret
)

/-! ## 1. Pure Evaluator Reductions & Postcondition Builders -/

private def initEvalTail (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape1 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ourIk : IdentityKey) (baseKp : KeyPair) (selfSession : Bool)
    (dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8))) :
    HrmEval (DirChanges × DirChanges × DirChanges) :=
  let kemRes := pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)
  let ctBs := kemRes.1
  let ssBs := kemRes.2
  let dkRes := pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)
  let rk := dkRes.1
  let ck := dkRes.2.1
  let pqrKey := dkRes.2.2
  let tape2 := tape1.drop 128
  let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
  match pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
  | .error _ => .err
  | .ok ccRes =>
    match spqrInitialStateRes F K (initSpqrParams pqrKey selfSession) with
    | .error _ => .err
    | .ok pqState =>
      match evalGetLocalRegId entries chIdOwn with
      | none => .err
      | some localRegId =>
        let newSd := initBuildSessionState ourIk bundle
          baseKp.publicKey sendKp ccRes.1 ck ccRes.2 pqState ctBs localRegId
        let chIdPeers' := dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize
        match sops.sessEnc (pops.promotePrev prev curr) (some newSd) with
        | none => .err
        | some serBs =>
          .ok (chIdOwn, chIdPeers', dirUpsert chSess (addressTextBytes rName rDev) serBs)

private theorem if_not_false {α : Type} {b : Bool} (hb : b = false) (x y : α) : (if (!b) = true then x else y) = x := by cases hb; rfl
private theorem if_not_true {α : Type} {b : Bool} (hb : b = true) (x y : α) : (if (!b) = true then x else y) = y := by cases hb; rfl
private theorem if_eq_true_of_true {α : Type} {b : Bool} (hb : b = true) (x y : α) : (if b = true then x else y) = x := by cases hb; rfl
private theorem if_eq_true_of_false {α : Type} {b : Bool} (hb : b = false) (x y : α) : (if b = true then x else y) = y := by cases hb; rfl

private theorem initEval_err_prechecks (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    {peerOpt? : Option (Option IdentityKey)}
    (herr :
      evalPeerIdentity entries chIdPeers rName = none ∧ peerOpt? = none ∨
        ∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt ∧ peerOpt? = some peerOpt ∧
          ((match peerOpt with | none => true | some known => known == bundle.identityKey) = false ∨
            pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = false ∨
            pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = false ∨
            evalLoadSession sops.sessDec entries chSess rName rDev = none)) :
    handshakeInitEval F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape = .err := by
  unfold handshakeInitEval
  rcases herr with ⟨hp, _⟩ | ⟨peerOpt, hp, _, hbad⟩
  · rw [hp]
  · rw [hp]
    rcases hbad with h1 | h2 | h3 | h4
    · cases peerOpt with
      | none => cases h1
      | some known =>
        change (known == bundle.identityKey) = false at h1
        exact if_not_false h1 _ _
    · cases peerOpt with
      | none => exact (if_not_true (rfl : true = true) _ _).trans (if_not_false h2 _ _)
      | some known =>
        by_cases hk : (known == bundle.identityKey) = true
        · exact (if_not_true hk _ _).trans (if_not_false h2 _ _)
        · exact if_not_false (Bool.eq_false_iff.mpr hk) _ _
    · cases peerOpt with
      | none =>
        refine (if_not_true (rfl : true = true) _ _).trans ?_
        by_cases hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true
        · exact (if_not_true hs1 _ _).trans (if_not_false h3 _ _)
        · exact if_not_false (Bool.eq_false_iff.mpr hs1) _ _
      | some known =>
        by_cases hk : (known == bundle.identityKey) = true
        · refine (if_not_true hk _ _).trans ?_
          by_cases hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true
          · exact (if_not_true hs1 _ _).trans (if_not_false h3 _ _)
          · exact if_not_false (Bool.eq_false_iff.mpr hs1) _ _
        · exact if_not_false (Bool.eq_false_iff.mpr hk) _ _
    · cases peerOpt with
      | none =>
        refine (if_not_true (rfl : true = true) _ _).trans ?_
        by_cases hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true
        · refine (if_not_true hs1 _ _).trans ?_
          by_cases hs2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true
          · refine (if_not_true hs2 _ _).trans ?_; rw [h4]
          · exact if_not_false (Bool.eq_false_iff.mpr hs2) _ _
        · exact if_not_false (Bool.eq_false_iff.mpr hs1) _ _
      | some known =>
        by_cases hk : (known == bundle.identityKey) = true
        · refine (if_not_true hk _ _).trans ?_
          by_cases hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true
          · refine (if_not_true hs1 _ _).trans ?_
            by_cases hs2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true
            · refine (if_not_true hs2 _ _).trans ?_; rw [h4]
            · exact if_not_false (Bool.eq_false_iff.mpr hs2) _ _
          · exact if_not_false (Bool.eq_false_iff.mpr hs1) _ _
        · exact if_not_false (Bool.eq_false_iff.mpr hk) _ _

private theorem initEval_err_idkp (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    {peerOpt : Option IdentityKey} {sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    (ht : (match peerOpt with | none => true | some known => known == bundle.identityKey) = true)
    (hp : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true)
    (hs2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true)
    (hls : evalLoadSession sops.sessDec entries chSess rName rDev = some sessOpt)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = none) :
    handshakeInitEval F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape = .err := by
  unfold handshakeInitEval; rw [hp]
  cases peerOpt with
  | none =>
    refine (if_not_true (rfl : true = true) _ _).trans ((if_not_true hs1 _ _).trans ((if_not_true hs2 _ _).trans ?_))
    rw [hls, hidkp]
  | some known =>
    change (known == bundle.identityKey) = true at ht
    refine (if_not_true ht _ _).trans ((if_not_true hs1 _ _).trans ((if_not_true hs2 _ _).trans ?_))
    rw [hls, hidkp]

private def initAfterIdkp (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8))
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) :
    HrmEval (DirChanges × DirChanges × DirChanges) :=
  match dhStageEval ourIdSk (initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)) bundle with
  | none => .err
  | some dhOut =>
    if bundle.kyberPreKeyPublicRaw.length != 1568 then .err
    else
      initEvalTail F K pops sops entries rName rDev chIdOwn chIdPeers chSess
        bundle (tape.drop 32) prev curr ourIk
        (initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32))
        (isSameAccountBool ourIk lName bundle.identityKey rName)
        dhOut.1 dhOut.2.1 dhOut.2.2.1 dhOut.2.2.2

private theorem tail_eq_initEvalTail (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (chIdOwn chIdPeers chSess : DirChanges)
    (bundle : PreKeyBundleData) (tape1 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ourIk : IdentityKey) (baseKp : KeyPair) (selfSession : Bool)
    (dh1 dh2 dh3 : List (BitVec 8)) (dh4Opt : Option (List (BitVec 8))) :
    (if bundle.kyberPreKeyPublicRaw.length != 1568 then HrmEval.err
     else
       let kemCoins := initKemCoins tape1
       let (ctBs, ssBs) := pops.kyberEncaps bundle.kyberPreKeyPublicRaw kemCoins
       let secretsBs := initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs
       let (rk, ck, pqrKey) := pops.deriveKeys secretsBs
       let tape2 := tape1.drop 128
       let sendDraw := coinsDraw tape2 32
       let sendKp := initKeyPairFromRaw32 sendDraw.1 (coinsDraw_fst_length tape2 32)
       match pops.createChainEval rk bundle.signedPreKeyPublic sendKp.privateKey with
       | .error _ => .err
       | .ok (sendRk, sendCk) =>
         match spqrInitialStateRes F K (initSpqrParams pqrKey selfSession) with
         | .error _ => .err
         | .ok pqState =>
           match evalGetLocalRegId entries chIdOwn with
           | none => .err
           | some localRegId =>
             let newSd := initBuildSessionState ourIk bundle
               baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId
             let chIdPeers' := dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize
             match sops.sessEnc (pops.promotePrev prev curr) (some newSd) with
             | none => .err
             | some serBs =>
               .ok (chIdOwn, chIdPeers', dirUpsert chSess (addressTextBytes rName rDev) serBs)) =
    (if bundle.kyberPreKeyPublicRaw.length != 1568 then .err
     else initEvalTail F K pops sops entries rName rDev chIdOwn chIdPeers chSess
       bundle tape1 prev curr ourIk baseKp selfSession dh1 dh2 dh3 dh4Opt) := by
  by_cases ck : (bundle.kyberPreKeyPublicRaw.length != 1568) = true
  · exact (if_eq_true_of_true ck _ _).trans (if_eq_true_of_true ck _ _).symm
  · have ckf := Bool.eq_false_iff.mpr ck
    refine (if_eq_true_of_false ckf _ _).trans (Eq.trans ?_ (if_eq_true_of_false ckf _ _).symm)
    cases pops; cases sops
    unfold initEvalTail; dsimp only
    repeat' (split <;> simp_all)

private theorem initEval_eq_afterIdkp (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    {peerOpt : Option IdentityKey} {sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    (ht : (match peerOpt with | none => true | some known => known == bundle.identityKey) = true)
    (hp : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true)
    (hs2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true)
    (hls : evalLoadSession sops.sessDec entries chSess rName rDev = some sessOpt)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk)) :
    handshakeInitEval F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape =
    initAfterIdkp F K pops sops entries rName rDev lName
      chIdOwn chIdPeers chSess bundle tape ((sessOpt.map Prod.fst).getD []) (sessOpt.bind Prod.snd) ourIk ourIdSk := by
  unfold handshakeInitEval initAfterIdkp dhStageEval; rw [hp]
  cases peerOpt
  on_goal 1 => refine (if_not_true (rfl : true = true) _ _).trans ?_
  on_goal 2 =>
    rename_i known; change (known == bundle.identityKey) = true at ht
    refine (if_not_true ht _ _).trans ?_
  all_goals
    refine (if_not_true hs1 _ _).trans ((if_not_true hs2 _ _).trans ?_)
    rw [hls]
    cases sessOpt
    on_goal 1 => rw [hidkp]
    on_goal 2 => rename_i p; cases p; rw [hidkp]
    all_goals
      let bkp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
      dsimp only
      cases ((x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8)
      · cases ((x25519Ref bkp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList == List.replicate 32 0#8)
        · cases ((x25519Ref bkp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList == List.replicate 32 0#8)
          · cases bundle.preKeyPublic with
            | none =>
              exact tail_eq_initEvalTail F K pops sops entries rName rDev chIdOwn chIdPeers chSess
                bundle (tape.drop 32) _ _ ourIk bkp (isSameAccountBool ourIk lName bundle.identityKey rName)
                (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
                (x25519Ref bkp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
                (x25519Ref bkp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList none
            | some opkPk =>
              dsimp only
              cases ((x25519Ref bkp.privateKey.bytes opkPk.bytes).toList == List.replicate 32 0#8)
              · exact tail_eq_initEvalTail F K pops sops entries rName rDev chIdOwn chIdPeers chSess
                  bundle (tape.drop 32) _ _ ourIk bkp (isSameAccountBool ourIk lName bundle.identityKey rName)
                  (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
                  (x25519Ref bkp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
                  (x25519Ref bkp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
                  (some (x25519Ref bkp.privateKey.bytes opkPk.bytes).toList)
              · rfl
          · rfl
        · rfl
      · rfl

private theorem initEval_err_dh (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    {peerOpt : Option IdentityKey} {sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    (ht : (match peerOpt with | none => true | some known => known == bundle.identityKey) = true)
    (hp : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true)
    (hs2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true)
    (hls : evalLoadSession sops.sessDec entries chSess rName rDev = some sessOpt)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hdh : dhStageEval ourIdSk (initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)) bundle = none) :
    handshakeInitEval F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape = .err := by
  rw [initEval_eq_afterIdkp F K pops sops entries rName rDev lName lDev
    chIdOwn chIdPeers chSess bundle tape ht hp hs1 hs2 hls hidkp]
  unfold initAfterIdkp; rw [hdh]

private theorem initEval_eq_tail (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    {peerOpt : Option IdentityKey} {sessOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {dh1 dh2 dh3 : List (BitVec 8)} {dh4Opt : Option (List (BitVec 8))}
    (ht : (match peerOpt with | none => true | some known => known == bundle.identityKey) = true)
    (hp : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hs1 : pops.sigVerify bundle.identityKey.publicKey bundle.signedPreKeyPublic.serialize bundle.signedPreKeySig = true)
    (hs2 : pops.sigVerify bundle.identityKey.publicKey (8#8 :: bundle.kyberPreKeyPublicRaw) bundle.kyberPreKeySig = true)
    (hls : evalLoadSession sops.sessDec entries chSess rName rDev = some sessOpt)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hdh : dhStageEval ourIdSk (initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)) bundle =
      some (dh1, dh2, dh3, dh4Opt))
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) :
    let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
    let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
    handshakeInitEval F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape =
    initEvalTail F K pops sops entries rName rDev chIdOwn chIdPeers chSess
      bundle (tape.drop 32) ((sessOpt.map Prod.fst).getD []) (sessOpt.bind Prod.snd) ourIk baseKp selfS dh1 dh2 dh3 dh4Opt := by
  rw [initEval_eq_afterIdkp F K pops sops entries rName rDev lName lDev
    chIdOwn chIdPeers chSess bundle tape ht hp hs1 hs2 hls hidkp]
  unfold initAfterIdkp; rw [hdh]
  exact if_eq_true_of_false (by rw [hkpk_len]; rfl) _ _

private theorem mk_err_out {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps) (abortEnv : SepProp) (rb0 : MachineRegs)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail pa' sa' : Nat)
    (chIdOwn' chIdPeers' chSess' : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8))
    (heval_err : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err)
    (hpa : physAvail - hops.initPhys ≤ pa') (hsa : slotsAvail - hops.initSlots ≤ sa') :
    PollReadyUnitResultOwn m.Block sretPtr false ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn' ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape np' tp' ∗
      openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ⊢
    (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
      bundle tape physAvail slotsAvail).post rb0 rb0 := by
  dsimp only [handshakeInitiateSpec]; rw [heval_err]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
  refine Entails.trans ?_ (sepExists_intro _ chIdOwn'); refine Entails.trans ?_ (sepExists_intro _ chIdPeers')
  refine Entails.trans ?_ (sepExists_intro _ chSess'); refine Entails.trans ?_ (sepExists_intro _ np')
  refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; exact Entails.rfl

private theorem mk_ok_out {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps) (abortEnv : SepProp) (rb0 : MachineRegs)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail pa' sa' : Nat)
    (chIdOwn' chIdPeers' chSess' : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8))
    (heval_ok : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
      .ok (chIdOwn', chIdPeers', chSess'))
    (hpa : physAvail - hops.initPhys ≤ pa') (hsa : slotsAvail - hops.initSlots ≤ sa') :
    PollReadyUnitResultOwn m.Block sretPtr true ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full chIdOwn' ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers' ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess' ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape np' tp' ∗
      openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ⊢
    (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
      bundle tape physAvail slotsAvail).post rb0 rb0 := by
  dsimp only [handshakeInitiateSpec]; rw [heval_ok]; dsimp only
  refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
  refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; exact Entails.rfl

private theorem reaches_pull_pre_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {P : Prop} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ Rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ Rest)) post := by
  refine Reaches.mono_pre (by sep_perm : A ∗ B ∗ C ∗ (⌜P⌝ ∗ Rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ Rest)) ?_
  exact Reaches.pure_left hk

private theorem dhStageEval_eq_some_fst3 {ourIdSk : PrivateKey} {baseKp : KeyPair}
    {bundle : PreKeyBundleData} {dh1 dh2 dh3 : List (BitVec 8)} {dh4Opt : Option (List (BitVec 8))}
    (h : dhStageEval ourIdSk baseKp bundle = some (dh1, dh2, dh3, dh4Opt)) :
    dh1 = (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList ∧
    dh2 = (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList ∧
    dh3 = (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList := by
  unfold dhStageEval at h; dsimp only at h
  repeat' (split at h <;> simp_all)

/-! ## 2. Top-Level `handshake_initiate_ok` (`+0x0000..+0x18bc`) -/

set_option maxHeartbeats 400000 in
/-- End-to-end AAPCS64 contract for `libsignal_cli_handshake::initiate`, parameterized over any
domain `hops.initDom` refining `handshakeInitDom`. -/
theorem handshake_initiate_of_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {abortP : SepProp} (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortP)
    (hdom : ∀ ent rn rd ln ld c1 c2 c3 b tp, hops.initDom ent rn rd ln ld c1 c2 c3 b tp →
      handshakeInitDom F K pops sops ent rn rd ln ld c1 c2 c3 b tp)
    (heval : hops.initEval = handshakeInitEval F K pops sops := by rfl)
    (hphys : handshakeInitPhys pops sops ≤ hops.initPhys := by omega)
    (hslots : handshakeInitSlots pops sops ≤ hops.initSlots := by omega)
    (hstack : handshakeInitStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega)
    (hinit : ctx ⊢ CliHandshakeInitCodeCtx pl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape physAvail slotsAvail) := by
  have hctxI : ctx ⊢ CliHandshakeInitLoadedCtx pl := pers_pair hctx hinit
  rw [hpl.sym_initiate]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have hstack_cap : 12000 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ hops.hrmStack := by
    simpa only [handshakeInitStack] using hstack
  let rem : Nat := hops.hrmStack - 7408
  have hcap_eq : hops.hrmStack = rem + 7408 := by dsimp only [rem]; omega
  have hrem48 : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem := by dsimp only [rem]; omega
  have hrem1200 : 1200 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem := by dsimp only [rem]; omega
  have hrem4352 : 4352 + m.mallocStackNeed + m.freeStackNeed ≤ rem := by dsimp only [rem]; omega
  have hrem_b68 : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem := by dsimp only [rem]; omega
  have hrem_109c : 128 + m.freeStackNeed + pops.callStack ≤ rem := by dsimp only [rem]; omega
  have hrem_12e8 : 48 + m.freeStackNeed + pops.callStack ≤ rem := by dsimp only [rem]; omega
  have hrem_14ac : 128 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem := by dsimp only [rem]; omega
  let Out : SepProp :=
    (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
      dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape physAvail slotsAvail).post rb0 rb0
  change Reaches onExit (pl.atomAddr handshakeInitiateAtom.id)
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp hops.hrmStack ∗
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape physAvail slotsAvail).pre rb0)
    (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp hops.hrmStack ∗ Out)
  rw [hcap_eq]; dsimp only [handshakeInitiateSpec]
  have hno_panic : (hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape).isPanic = false := by
    rw [heval]; exact handshakeInitEval_isPanic_false F K pops sops entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape
  rw [hno_panic]; simp only [Bool.false_eq_true, ↓reduceIte, sepConj_emp]
  refine reaches_pull_pre_pure fun hpure => ?_
  rcases hpure with ⟨hx8, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7,
    _, hsret_al, hsret_48, hrem_ne, hrem_al, _, _, _, _, _, _, hid_80, _, _,
    hdom_in, hpa_in, hsa_in⟩
  rcases hdom _ _ _ _ _ _ _ _ _ _ hdom_in with
    ⟨hrn_len, _, hspk_sig, hkpk_sig, hkpk_len, hv_idkp, hv_reg, hv_peers, hv_sess,
      hpeers_cap, hsess_cap, hsess_deser, hacb_dom, hsess_ser_dom, henc_ok, hfmt_ok, hunack_ok⟩
  have hpa_tot : handshakeInitPhys pops sops ≤ physAvail := Nat.le_trans hphys hpa_in
  have hsa_tot : handshakeInitSlots pops sops ≤ slotsAvail := Nat.le_trans hslots hsa_in
  -- Step 1 (`+0x0000..+0x03b4`): pre-checks (`is_trusted_identity`, sigs, `load_session`).
  refine reaches_mono_pre'
    (initiate_prechecks_to_3b4 (abortPre := abortP)
      (dqR := dqR) (dqB := dqB) (dqFs := dqFs) (dqSp := dqSp)
      (Keep := CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ CoinsState pl dqTape nextPtr tape)
      (Out := Out) (rb0 := rb0) (rem := rem) (pa0 := physAvail) (sa0 := slotsAvail)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      hpl hctxI hm hproto hs hsp0 hrem48 hx8 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7
      hsret_al hsret_48 hrem_ne hrem_al hid_80 hrn_len hspk_sig hkpk_sig hkpk_len hv_peers hv_sess hsess_deser
      (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot)
      (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot)
      (fun peerOpt? herr1 pa' sa' hpa' hsa' => by
        have hev : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err := by
          rw [heval]; exact initEval_err_prechecks F K pops sops entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape herr1
        exact Entails.trans (by sep_perm)
          (mk_err_out m hops abortEnv rb0 sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
            dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
            bundle tape physAvail slotsAvail pa' sa' chIdOwn chIdPeers chSess nextPtr tape hev
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitPhys; omega) hphys) hpa')
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitSlots; omega) hslots) hsa')))
      fun peerOpt sessOpt pa1 sa1 r1 hf_le hp1 ht1 hs1_ok hs2_ok hls1 hcpa1 hcsa1
          hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx23_1 hx29_1 hsimd1 => ?_)
    (by sep_perm)
  let prev : List (List (BitVec 8)) := (sessOpt.map Prod.fst).getD []
  let curr : Option ProtoSessionData := sessOpt.bind Prod.snd
  suffices hstep2 : Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x3b4#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow (rb0.sp - 7408#64) rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit (rb0.sp - 7408#64) 0x80 ∗
        InitiateLocals pl (rb0.sp - 7408#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full prev curr ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x340 ∗ InitiateWakerSlots pl (rb0.sp - 7408#64) ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗
        ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗
        (CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ CoinsState pl dqTape nextPtr tape))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) by
    cases sessOpt with
    | none => exact hstep2
    | some p => cases p; exact hstep2
  -- Step 2 (`+0x03b4..+0x075c`): `baseKp`, `get_identity_key_pair`, `is_same_account`, `InitiateParams75c`.
  refine reaches_mono_pre'
    (initiate_step_3b4_to_75c (abortPre := abortP)
      (dqR := dqR) (dqL := dqL) (dqB := dqB) (dqOwn := .full) (dqFs := dqFs) (dqTape := dqTape)
      (rName := rName) (lName := lName) (rDev := rDev) (lDev := lDev)
      (Keep := ptsToU32 rb0.sp dqSp 0#32 ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess)
      (Out := Out) (rb0 := rb0) (r1 := r1) (rem := rem) (pa1 := pa1) (sa1 := sa1)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr bundle tape prev curr
      hpl hctxI hm hproto hs hsp0 hf_le hrem1200 hsret_al hsret_48 hkpk_len hv_idkp
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa1)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa1)
      hsp1 hx0_1 hx1_1 hx19_1 hx21_1 hx23_1 hx29_1 hsimd1
      (fun hidkp_none pa' sa' np' tp' hpa' hsa' => by
        have hev : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err := by
          rw [heval]; exact initEval_err_idkp F K pops sops entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape ht1 hp1 hs1_ok hs2_ok hls1 hidkp_none
        exact Entails.trans (by sep_perm)
          (mk_err_out m hops abortEnv rb0 sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
            dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
            bundle tape physAvail slotsAvail pa' sa' chIdOwn chIdPeers chSess np' tp' hev
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitPhys; omega) hphys) (sub_step rfl hcpa1 hpa'))
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitSlots; omega) hslots) (sub_step rfl hcsa1 hsa'))))
      fun ourIk ourIdSk kpkClonePtr pa2 sa2 r5 hidkp_ok hpa2 hsa2
          hsp5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx24_5 hx29_5 hsimd5 => ?_)
    (by sep_perm)
  have hcpa2 := sub_step rfl hcpa1 hpa2
  have hcsa2 := sub_step rfl hcsa1 hsa2
  let baseKp := initKeyPairFromRaw32 (coinsDraw tape 32).1 (coinsDraw_fst_length tape 32)
  let np1 := nextPtr + BitVec.ofNat 64 (min tape.length 32)
  let tape1 := tape.drop 32
  let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
  -- Step 3 (`+0x075c..+0x0b68`): `secBuf` allocation + `dh1..dh4` X25519 agreements.
  refine reaches_mono_pre'
    (initiate_step_75c_to_b68 (abortPre := abortP)
      (Frame := ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape np1 tape1 ∗ openatCap ∗ fsEntries dqFs entries)
      (Out := Out) (rb0 := rb0) (r5 := r5) (rem := rem) (pa2 := pa2) (sa2 := sa2)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS prev curr
      hpl hctxI hm hproto hs hsp0 hf_le hrem4352 hsret_al hsret_48 hkpk_len
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa2)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa2)
      hsp5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx24_5 hx29_5 hsimd5
      (fun hdh_none pa' sa' hpa' hsa' => by
        have hev : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err := by
          rw [heval]; exact initEval_err_dh F K pops sops entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape ht1 hp1 hs1_ok hs2_ok hls1 hidkp_ok hdh_none
        exact Entails.trans (by sep_perm)
          (mk_err_out m hops abortEnv rb0 sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
            dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
            bundle tape physAvail slotsAvail pa' sa' chIdOwn chIdPeers chSess np1 tape1 hev
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitPhys; omega) hphys) (sub_step rfl hcpa2 hpa'))
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitSlots; omega) hslots) (sub_step rfl hcsa2 hsa'))))
      fun dh1 dh2 dh3 dh4Opt secBuf pa3 sa3 r7 hdh_ok hsec_len hsec_ne hsec_bnd hpa3 hsa3
          hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx29_7 hsimd7 => ?_)
    (by sep_perm)
  have hcpa3 := sub_step rfl hcpa2 hpa3
  have hcsa3 := sub_step rfl hcsa2 hsa3
  have hev_tail : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
      initEvalTail F K pops sops entries rName rDev chIdOwn chIdPeers chSess
        bundle tape1 prev curr ourIk baseKp selfS dh1 dh2 dh3 dh4Opt := by
    rw [heval]
    exact initEval_eq_tail F K pops sops entries rName rDev lName lDev
      chIdOwn chIdPeers chSess bundle tape ht1 hp1 hs1_ok hs2_ok hls1 hidkp_ok hdh_ok hkpk_len
  -- Step 4 (`+0x0b68..+0x109c`): 32 `coins_fill(4)` draws, ML-KEM `encapsulate`, `HandshakeKeys::derive`.
  refine reaches_mono_pre'
    (initiate_step_b68_to_109c (abortPre := abortP) (dqTape := dqTape)
      (Keep := ptsToUninit sretPtr 48 ∗ ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries)
      (rb0 := rb0) (r7 := r7) (rem := rem) (pa3 := pa3) (sa3 := sa3)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf np1
      ourIk ourIdSk baseKp bundle selfS tape1 dh1 dh2 dh3 dh4Opt prev curr
      hpl hctxI hm hproto hs hsp0 hf_le hrem_b68 hkpk_len henc_ok hsec_len hsec_ne hsec_bnd
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa3)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa3)
      hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx29_7 hsimd7
      (fun ctPtr ctLen pa4 sa4 r8 _ _ _ hpa4 hsa4 hsp8 hx19_8 hx20_8 hx21_8 hx29_8 hsimd8 => ?_)
      hmlkem)
    (by sep_perm)
  have hcpa4 := sub_step rfl hcpa3 hpa4
  have hcsa4 := sub_step rfl hcsa3 hsa4
  let ctBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).1
  let ssBs := (pops.kyberEncaps bundle.kyberPreKeyPublicRaw (initKemCoins tape1)).2
  let rk := (pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)).1
  let ck := (pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)).2.1
  let pqrKey := (pops.deriveKeys (initBuildSecrets dh1 dh2 dh3 dh4Opt ssBs)).2.2
  let np2 := np1 + BitVec.ofNat 64 (min tape1.length 128)
  let tape2 := tape1.drop 128
  -- Step 5 (`+0x109c..+0x12e8`): `sendKp`, `RootKey::create_chain`, `spqr::initial_state`.
  refine reaches_mono_pre'
    (initiate_step_109c_to_12e8 (abortPre := abortP) (dqTape := dqTape)
      (Frame := ptsToU32 rb0.sp dqSp 0#32 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsEntries dqFs entries)
      (Out := Out) (rb0 := rb0) (r8 := r8) (rem := rem) (pa4 := pa4) (sa4 := sa4)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen np2
      ctBs rk pqrKey tape2 ourIk ourIdSk baseKp bundle selfS ck prev curr
      hpl hctxI hm hproto hs hsp0 hf_le hrem_109c hsret_al hsret_48 hkpk_len
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa4)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa4)
      hfmt_ok
      hsp8 hx19_8 hx20_8 hx21_8 hx29_8 hsimd8
      (fun herr5 pa' sa' hpa' hsa' => by
        have hev : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err := by
          rw [hev_tail]; dsimp only [initEvalTail, rk, pqrKey, ssBs, tape2] at herr5 ⊢
          rcases herr5 with ⟨e, hc⟩ | ⟨_, _, e, hc, hspqr⟩
          · rw [hc]
          · rw [hc]; dsimp only; rw [hspqr]
        exact Entails.trans (by sep_perm)
          (mk_err_out m hops abortEnv rb0 sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
            dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
            bundle tape physAvail slotsAvail pa' sa' chIdOwn chIdPeers chSess
            (np2 + BitVec.ofNat 64 (min tape2.length 32)) (tape2.drop 32) hev
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitPhys; omega) hphys) (sub_step rfl hcpa4 hpa'))
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitSlots; omega) hslots) (sub_step rfl hcsa4 hsa'))))
      fun sendRk pqState sendCk pa6 sa6 r9 hchain_ok hspqr_ok hsrk32 hpa6 hsa6
          hsp9 hx19_9 hx20_9 hx21_9 hx24_9 hx29_9 hsimd9 => ?_)
    (by sep_perm)
  have hcpa6 := sub_step rfl hcpa4 hpa6
  have hcsa6 := sub_step rfl hcsa4 hsa6
  let sendKp := initKeyPairFromRaw32 (coinsDraw tape2 32).1 (coinsDraw_fst_length tape2 32)
  let np3 := np2 + BitVec.ofNat 64 (min tape2.length 32)
  let tape3 := tape2.drop 32
  -- Step 6 (`+0x12e8..+0x14ac`): assemble `SessionStructure` at `spF + 0x460`.
  refine reaches_mono_pre'
    (initiate_step_12e8_to_14ac (dqB := dqB)
      (Keep := ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full prev curr ∗
        InitiateWakerSlots pl (rb0.sp - 7408#64) ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗
        ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape np3 tape3 ∗ openatCap ∗ fsEntries dqFs entries)
      (rb0 := rb0) (r9 := r9) (rem := rem) (pa6 := pa6) (sa6 := sa6)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen
      ctBs sendRk pqState ourIk ourIdSk baseKp sendKp bundle selfS ck sendCk
      hpl hctxI hproto hunack_ok hsp0 hf_le hrem_12e8 hsrk32
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa6)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa6)
      hsp9 hx19_9 hx20_9 hx21_9 hx24_9 hx29_9 hsimd9
      fun pa8 sa8 r11 hpa8 hsa8 hsp11 hx19_11 hx20_11 _ hx29_11 hsimd11 => ?_)
    (by sep_perm)
  have hcpa8 := sub_step rfl hcpa6 hpa8
  have hcsa8 := sub_step rfl hcsa6 hsa8
  -- Step 7 (`+0x14ac..+0x18bc`): `get_local_registration_id`, `save_identity`, `store_session`, epilogue.
  have hacb : pops.archiveCurrBounded curr := by
    cases sessOpt with
    | none => exact hproto.archiveCurrBounded_none
    | some p => cases p; exact hacb_dom _ _ hls1
  have hsess_ser : ∀ localRegId, evalGetLocalRegId entries chIdOwn = some localRegId →
      sops.sessSerBounded (pops.promotePrev prev curr)
        (some (initBuildSessionState ourIk bundle baseKp.publicKey sendKp sendRk ck sendCk pqState ctBs localRegId)) :=
    fun localRegId hreg_ok => by
      have ⟨hdh1, hdh2, hdh3⟩ := dhStageEval_eq_some_fst3 hdh_ok
      have hls_disj : evalLoadSession sops.sessDec entries chSess rName rDev = some (some (prev, curr)) ∨
          (evalLoadSession sops.sessDec entries chSess rName rDev = some none ∧ prev = [] ∧ curr = none) := by
        cases sessOpt with
        | none => exact Or.inr ⟨hls1, rfl, rfl⟩
        | some p => cases p; exact Or.inl hls1
      have hser := hsess_ser_dom prev curr ourIk ourIdSk dh4Opt sendRk sendCk pqState localRegId hls_disj hidkp_ok hreg_ok
      dsimp only at hser; rw [← hdh1, ← hdh2, ← hdh3] at hser; exact hser hchain_ok hspqr_ok
  exact reaches_mono_pre'
    (initiate_step_14ac_to_ret (abortPre := abortP)
      (dqR := dqR) (dqB := dqB) (dqIdOwn := .full) (dqFs := dqFs) (rDev := rDev)
      (Frame := ptsToU32 rb0.sp dqSp 0#32 ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ CoinsState pl dqTape np3 tape3)
      (Out := Out) (rb0 := rb0) (r11 := r11) (rem := rem) (pa8 := pa8) (sa8 := sa8)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      ctBs sendRk pqState ourIk ourIdSk baseKp sendKp bundle selfS ck sendCk prev curr
      hpl hctxI hm hproto hs hsp0 hf_le hrem_14ac hsret_al hsret_48 hid_80 hrn_len hkpk_len
      hv_reg hv_peers hacb hpeers_cap hsess_cap hsess_ser hp1
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitPhys; omega) hpa_tot) hcpa8)
      (le_sub_of_le rfl (Nat.le_trans (by unfold handshakeInitSlots; omega) hsa_tot) hcsa8)
      hsp11 hx19_11 hx20_11 hx29_11 hsimd11
      (fun herr7 chIdPeersErr pa' sa' hpa' hsa' => by
        have hev : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape = .err := by
          rw [hev_tail]; dsimp only [initEvalTail, rk, ck, pqrKey, ctBs, ssBs, tape2, sendKp] at hchain_ok hspqr_ok herr7 ⊢
          rw [hchain_ok, hspqr_ok]; dsimp only
          rcases herr7 with hreg | ⟨regId, hreg, henc⟩
          · rw [hreg]
          · rw [hreg]; dsimp only; rw [henc]
        exact Entails.trans (by sep_perm)
          (mk_err_out m hops abortEnv rb0 sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
            dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
            bundle tape physAvail slotsAvail pa' sa' chIdOwn chIdPeersErr chSess np3 tape3 hev
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitPhys; omega) hphys) (sub_step rfl hcpa8 hpa'))
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitSlots; omega) hslots) (sub_step rfl hcsa8 hsa'))))
      (fun localRegId serBs pa' sa' hreg_ok henc_ok hpa' hsa' => by
        have hev : hops.initEval entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape =
            .ok (chIdOwn, dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize,
              dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
          rw [hev_tail]; dsimp only [initEvalTail, rk, ck, pqrKey, ctBs, ssBs, tape2, sendKp] at hchain_ok hspqr_ok henc_ok ⊢
          rw [hchain_ok, hspqr_ok, hreg_ok]; dsimp only; rw [henc_ok]
        exact Entails.trans (by sep_perm)
          (mk_ok_out m hops abortEnv rb0 sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
            dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess
            bundle tape physAvail slotsAvail pa' sa' chIdOwn
            (dirUpsert chIdPeers rName bundle.identityKey.publicKey.serialize)
            (dirUpsert chSess (addressTextBytes rName rDev) serBs) np3 tape3 hev
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitPhys; omega) hphys) (sub_step rfl hcpa8 hpa'))
            (sub_mono_l (Nat.le_trans (by unfold handshakeInitSlots; omega) hslots) (sub_step rfl hcsa8 hsa')))))
    (by sep_perm)

/-- End-to-end AAPCS64 contract for `libsignal_cli_handshake::initiate` at `handshakeInitDom`. -/
theorem handshake_initiate_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {abortP : SepProp} (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    (dqR dqL dqB dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (bundle : PreKeyBundleData) (tape : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortP)
    (hdom : hops.initDom = handshakeInitDom F K pops sops := by rfl)
    (heval : hops.initEval = handshakeInitEval F K pops sops := by rfl)
    (hphys : handshakeInitPhys pops sops ≤ hops.initPhys := by omega)
    (hslots : handshakeInitSlots pops sops ≤ hops.initSlots := by omega)
    (hstack : handshakeInitStack m.mallocStackNeed m.freeStackNeed pops sops ≤ hops.hrmStack := by omega)
    (hinit : ctx ⊢ CliHandshakeInitCodeCtx pl)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeInitiateSym) ctx
      (handshakeInitiateSpec m hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
        dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape physAvail slotsAvail) :=
  handshake_initiate_of_dom_ok m F K pops sops hops abortEnv sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
    dqR dqL dqB dqFs dqTape dqSp entries rName rDev lName lDev chIdOwn chIdPeers chSess bundle tape physAvail slotsAvail
    hpl hctx hm hproto hs (fun _ _ _ _ _ _ _ _ _ _ h => hdom ▸ h) heval hphys hslots hstack hinit hmlkem

end LibsignalBinary.Proofs.Cli.HandshakeInitiate

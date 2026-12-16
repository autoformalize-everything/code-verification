/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SmallClonePool1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2
import GeneratedLean.CliAtoms

/-!
# `message_decrypt_prekey` Stage B Top Composition (`Cli.HandshakeDecryptPrekey3`)

Composes `HandshakeDecryptPrekey2.mdp_clone_session_from_16b4`, `HandshakeDecryptPrekey3a`, and
`HandshakeDecryptPrekey3b` into `mdp_stage_b_from_16b4_gen` and `mdp_stage_b_from_16b4`
(`+0x16b4 -> rb0.x30` establishing `MdpClosureReadyPost`, keeping `hprev_loop` at `+0x1e38`
parameterized for `prev ≠ []` without relying on any version-match domain conjunct) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk Reaches StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_mono_left pure_sepConj_intro_left sepExists_intro)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (decimalBytes addressTextBytes CliAddressOwn PreKeySignalMessageOwn DirOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey curveKeyPairDecode)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (kemKeyPairOpt isSameAccountBool)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (dirUpsert DirValidRead dirGetOpt baseKeysSuffixBytes identitiesDirBytes oneTimePreKeysDirBytes oneTimeKyberDirBytes lastResortKyberDirBytes evalLoadSession evalPeerIdentity evalGetSignedPreKey evalGetPreKey evalGetKyberPreKey evalGetIdentityKeyPair evalGetLocalRegId evalMarkKyberUsed)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.RatchetDefs (SessionStructureCloneBounded
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (TryDecryptWithStateBounded
  evalTryDecryptWithState tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
  tryDecryptWithStateSpec)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  SessionTargetReady handshakeProcessPrekeyEval handshakeDecPrekeyEval
  dirGetOpt_opk_nonempty_of_evalGetPreKey
  tryDecryptPhysCost_le_linear tryDecryptSlotsCost_le_const MdpSavedRegs SimdV10To15Eq)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (MdpWakerCtxOwn MdpEnvOwn MdpClosureReadyPost)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool MdpArgsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2 (mdp_clone_session_from_16b4)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (MdpPkoValid SpeSliceOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a3 (mdp_ver_mismatch_1db4)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a (mdp_try_decrypt_at_1c68)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2a (mdp_save_id_from_3508)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2 (mdp_kpk_opk_from_02fc)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b (mdp_store_session_from_03c0)

/-! ## 1. Pure Stage-B Evaluator, Quantitative Budgets, & `+0x1e38` Loop State -/

/-- Pure Stage-B evaluator (`+0x16b4 -> return`) starting from `(prev, sd, kyberUsedOpt, opkUsedOpt)`. -/
@[expose] def mdpStageBEval
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess : DirChanges) (tape : List (BitVec 8))
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (kyberUsedOpt : Option (BitVec 32 × BitVec 32)) (opkUsedOpt : Option (BitVec 32)) :
    HrmEval (List (BitVec 8) × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges × DirChanges) :=
  let sessVer : BitVec 32 := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
  if sessVer != pm.message.messageVersion.zeroExtend 32 then .err
  else match evalTryDecryptWithState F K pops sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
    | .panic => .panic | .err => .err
    | .ok (pt, sd'') =>
      let chPeers' := dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize
      let kpkStep : Option (DirChanges × DirChanges) := match kyberUsedOpt with
        | none => some (chKpkOt, chKpkLr)
        | some (kpkId, spkId) =>
          let (ok, ot', lr') := evalMarkKyberUsed entries chKpkOt chKpkLr kpkId spkId pm.baseKey
          if ok then some (ot', lr') else none
      match kpkStep with
      | none => .err
      | some (chKpkOt', chKpkLr') =>
        let chOpk' := match opkUsedOpt with
          | none => chOpk | some opkId => dirUpsert chOpk (decimalBytes opkId.toNat) []
        match sops.sessEnc prev (some sd'') with
        | none => .err
        | some serBs => .ok (pt, chIdOwn, chPeers', chKpkOt', chKpkLr', chOpk',
            dirUpsert chSess (addressTextBytes rName rDev) serBs)

theorem handshakeDecPrekeyEval_eq_mdpStageBEval
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges) (tape : List (BitVec 8))
    {loadOpt : Option (List (List (BitVec 8)) × Option ProtoSessionData)} {prev : List (List (BitVec 8))} {sd : ProtoSessionData}
    {kyberUsedOpt : Option (BitVec 32 × BitVec 32)} {opkUsedOpt : Option (BitVec 32)}
    (hload : evalLoadSession sops.sessDec entries chSess rName rDev = some loadOpt)
    (hpp : handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk
      (match loadOpt with | none => none | some (_p, c) => c) = some (prev, sd, kyberUsedOpt, opkUsedOpt)) :
    handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape =
    mdpStageBEval F K pops sops entries pm rName rDev lName lDev chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt := by
  rcases loadOpt with _ | ⟨_, _⟩ <;> (unfold handshakeDecPrekeyEval mdpStageBEval; rw [hload]; dsimp only at hpp ⊢; rw [hpp]; dsimp only)
  all_goals
    cases ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) != pm.message.messageVersion.zeroExtend 32)
    on_goal 2 => rfl
    on_goal 1 =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases evalTryDecryptWithState F K pops sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
      | panic => rfl
      | err => rfl
      | ok p =>
        rcases p with ⟨_, sd''⟩; dsimp only; cases kyberUsedOpt with
        | none => dsimp only; cases sops.sessEnc prev (some sd'') <;> cases opkUsedOpt <;> rfl
        | some kp =>
          rcases kp with ⟨kpkId, spkId⟩; dsimp only
          rcases evalMarkKyberUsed entries chKpkOt chKpkLr kpkId spkId pm.baseKey with ⟨okK, _, _⟩
          cases okK; · rfl
          · dsimp only; cases sops.sessEnc prev (some sd'') <;> cases opkUsedOpt <;> rfl

/-- Exact physical-byte budget consumed by Stage B (`+0x16b4 -> return`). -/
@[expose] def mdpStageBPhys (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (sd : ProtoSessionData) (ctLen : Nat) : Nat :=
  SMALL_POOL_ENTRY_PHYS + amortizedSessionClonePhysCost sd + tryDecryptPhysCost pops ctLen + pops.callPhys +
  mallocPhysCost 17 + 3 * mallocPhysCost 32 + mallocPhysCost 16 + sops.sessPollPhys + sops.keyPollPhys + 2 * sops.pollPhys

/-- Exact allocator-slot budget consumed by Stage B (`+0x16b4 -> return`). -/
@[expose] def mdpStageBSlots (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (sd : ProtoSessionData) (ctLen : Nat) : Nat :=
  SMALL_POOL_ENTRY_SLOTS + amortizedSessionCloneSlotsCost sd + tryDecryptSlotsCost pops ctLen + pops.callSlots +
  mallocSlotsCost 17 + 3 * mallocSlotsCost 32 + mallocSlotsCost 16 + sops.sessPollSlots + sops.keyPollSlots + 2 * sops.pollSlots

/-- Stack headroom (`rem` below `spF = rb0.sp - 0xcf0#64`) required by Stage B. -/
@[expose] def mdpStageBStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) : Nat :=
  432 + tryDecryptStackNeed m pops + pops.callStack + sops.pollStack + m.mallocStackNeed + m.freeStackNeed

theorem mdpStageBPhys_le (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (sd : ProtoSessionData) {ctLen serLen : Nat}
    (hcl : amortizedSessionClonePhysCost sd ≤ 33554432) (hct : ctLen ≤ serLen + 4096) :
    mdpStageBPhys pops sops sd ctLen ≤ 45504096 + pops.consumeMkPhys + pops.spqrRecvPhys + 8 * pops.callPhys +
      sops.sessPollPhys + sops.keyPollPhys + 2 * sops.pollPhys + serLen := by
  unfold mdpStageBPhys; rw [show SMALL_POOL_ENTRY_PHYS = 295168 from rfl]
  have _ := tryDecryptPhysCost_le_linear pops ctLen; have _ := mallocPhysCost_le_linear 17
  have _ := mallocPhysCost_le_linear 32; have _ := mallocPhysCost_le_linear 16; omega

theorem mdpStageBSlots_le (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (sd : ProtoSessionData) (ctLen : Nat)
    (hcl : amortizedSessionCloneSlotsCost sd ≤ 16384) :
    mdpStageBSlots pops sops sd ctLen ≤ 17680 + pops.consumeMkSlots + pops.spqrRecvSlots + 8 * pops.callSlots +
      sops.sessPollSlots + sops.keyPollSlots + 2 * sops.pollSlots := by
  unfold mdpStageBSlots; rw [show SMALL_POOL_ENTRY_SLOTS = 112 from rfl]
  have _ := tryDecryptSlotsCost_le_const pops ctLen; have _ := mallocSlotsCost_le_const 17
  have _ := mallocSlotsCost_le_const 32; have _ := mallocSlotsCost_le_const 16; omega

/-- Pure Stage-B domain hypothesis bundle (no version-match restriction). -/
@[expose] def MdpStageBDom (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (a : MdpArgs) (entries : FsPath → Option FsEntry) (pm : PreKeySignalMessage)
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdPeers chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (sd : ProtoSessionData) (kyberUsedOpt : Option (BitVec 32 × BitVec 32))
    (opkUsedOpt : Option (BitVec 32)) (pko20 : List (BitVec 8)) : Prop :=
  MdpArgsValid a ∧ a.identityStorePtr.toNat + 80 ≤ 2 ^ 64 ∧ a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 ∧
  rName.length ≤ 8180 ∧ chIdPeers.length ≤ 64 ∧ chSess.length ≤ 64 ∧
  DirValidRead entries identitiesDirBytes chIdPeers rName ∧ (∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt) ∧
  SessionStructureCloneBounded sd ∧ TryDecryptWithStateBounded F K pops sd pm.message rName lName tape ∧
  pops.tryDecryptPred sd pm.message .preKey rName rDev lName lDev tape ∧
  pops.allowSetSessionState ∧
  MdpPkoValid kyberUsedOpt opkUsedOpt pko20 ∧ (kyberUsedOpt = none → opkUsedOpt = none) ∧
  (∀ kpkId spkId, kyberUsedOpt = some (kpkId, spkId) →
    chKpkOt.length ≤ 64 ∧ chKpkLr.length ≤ 64 ∧
    DirValidRead entries oneTimeKyberDirBytes chKpkOt (decimalBytes kpkId.toNat) ∧
    DirValidRead entries lastResortKyberDirBytes chKpkLr (decimalBytes kpkId.toNat ++ baseKeysSuffixBytes)) ∧
  (∀ kpkId spkId opkId, kyberUsedOpt = some (kpkId, spkId) → opkUsedOpt = some opkId →
    chOpk.length ≤ 64 ∧
    DirValidRead entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat) ∧
    (∃ b rest, dirGetOpt entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat) = some (b :: rest)))

theorem mdpStageBDom_of_processPrekeyEval {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {a : MdpArgs} {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges} {tape : List (BitVec 8)}
    {curr : Option ProtoSessionData} {prev : List (List (BitVec 8))} {sd : ProtoSessionData}
    {kyberUsedOpt : Option (BitVec 32 × BitVec 32)} {opkUsedOpt : Option (BitVec 32)} {pko20 : List (BitVec 8)}
    (ha : MdpArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64) (hrn_len : rName.length ≤ 8180)
    (hch_peers : chIdPeers.length ≤ 64) (hch_kpk_ot : chKpkOt.length ≤ 64) (hch_kpk_lr : chKpkLr.length ≤ 64)
    (hch_opk : chOpk.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hv_opk : ∀ opkId, pm.preKeyId = some opkId → DirValidRead entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat))
    (hv_kpk : ∀ kp, pm.kyberPayload = some kp →
      DirValidRead entries oneTimeKyberDirBytes chKpkOt (decimalBytes kp.preKeyId.toNat) ∧
      DirValidRead entries lastResortKyberDirBytes chKpkLr (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes))
    (hready : SessionTargetReady F K pops sd pm rName rDev lName lDev tape) (hpko : MdpPkoValid kyberUsedOpt opkUsedOpt pko20)
    (hpp : handshakeProcessPrekeyEval pops entries pm rName lName chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk curr =
      some (prev, sd, kyberUsedOpt, opkUsedOpt)) :
    MdpStageBDom F K pops a entries pm rName rDev lName lDev chIdPeers chKpkOt chKpkLr chOpk chSess tape sd kyberUsedOpt opkUsedOpt pko20 := by
  unfold handshakeProcessPrekeyEval at hpp
  cases hpeer : evalPeerIdentity entries chIdPeers rName with
  | none => rw [hpeer] at hpp; cases hpp
  | some peerOpt =>
    rw [hpeer] at hpp; dsimp only at hpp
    have hpeer_witness : ∃ peerOpt0, evalPeerIdentity entries chIdPeers rName = some peerOpt0 := ⟨peerOpt, hpeer⟩
    rcases peerOpt with _ | known
    on_goal 1 => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpp
    on_goal 2 =>
      dsimp only at hpp; cases hkn : (known == pm.identityKey)
      on_goal 1 => simp only [hkn, Bool.not_false, ↓reduceIte, reduceCtorEq] at hpp
      on_goal 1 => simp only [hkn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpp
    all_goals
      cases hprom : pops.promoteMatch [] curr pm.messageVersion.toNat pm.baseKey.serialize with
      | none => rw [hprom] at hpp; cases hpp
      | some trip =>
        rcases trip with ⟨matched, prev', curr'⟩; rw [hprom] at hpp
        cases matched with
        | true =>
          dsimp only at hpp; cases curr' with | none => cases hpp | some sd0 =>
            dsimp only at hpp
            cases hrem : (if sd0.remoteIdentityPublic.isEmpty then Except.ok none
                else (decodeIdentityKey sd0.remoteIdentityPublic).map some) with
            | error _ => rw [hrem] at hpp; cases hpp
            | ok optIk =>
              rw [hrem] at hpp; cases optIk with | none => cases hpp | some remIk =>
                dsimp only at hpp; cases hik : (pm.identityKey.publicKey == remIk.publicKey) with
                | false => rw [hik] at hpp; cases hpp
                | true =>
                  rw [hik] at hpp; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpp
                  rcases hpp with ⟨rfl, rfl, rfl, rfl⟩
                  refine ⟨ha, hid_80, hkpk_80, hrn_len, hch_peers, hch_sess, hv_peers, hpeer_witness,
                    hready.1, hready.2.2.2.2.1, hready.2.2.2.2.2.1, hready.2.2.2.2.2.2.1, hpko, fun _ => rfl, ?_, ?_⟩
                  · intro _ _ h; cases h
                  · intro _ _ _ h _; cases h
        | false =>
          dsimp only at hpp
          cases hm3 : (pm.messageVersion == 3#8) with | true => rw [hm3] at hpp; cases hpp | false =>
            rw [hm3] at hpp; simp only [Bool.false_eq_true, ↓reduceIte] at hpp
            cases hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId with | none => rw [hspk] at hpp; cases hpp | some spkRec =>
              rw [hspk] at hpp; dsimp only at hpp
              cases hckp : curveKeyPairDecode spkRec.publicKey spkRec.privateKey with
              | error _ => rw [hckp] at hpp; cases hpp
              | ok ourSpkKp =>
                rw [hckp] at hpp; dsimp only at hpp; cases hkp : pm.kyberPayload with
                | none => rw [hkp] at hpp; cases hpp
                | some kp =>
                  rw [hkp] at hpp; dsimp only at hpp
                  cases hkpk : evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId with
                  | none => rw [hkpk] at hpp; cases hpp
                  | some kpkRec =>
                    rw [hkpk] at hpp; dsimp only at hpp
                    cases hkem : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey with
                    | none => rw [hkem] at hpp; cases hpp
                    | some kemPair =>
                      rcases kemPair with ⟨kpkPub, kpkSec⟩; rw [hkem] at hpp; dsimp only at hpp
                      have hkpk_out : ∀ kpkId spkId, some (kp.preKeyId, pm.signedPreKeyId) = some (kpkId, spkId) →
                          chKpkOt.length ≤ 64 ∧ chKpkLr.length ≤ 64 ∧
                          DirValidRead entries oneTimeKyberDirBytes chKpkOt (decimalBytes kpkId.toNat) ∧
                          DirValidRead entries lastResortKyberDirBytes chKpkLr (decimalBytes kpkId.toNat ++ baseKeysSuffixBytes) := by
                        intro kpkId spkId hs2; injection hs2 with hp2; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                        exact ⟨hch_kpk_ot, hch_kpk_lr, (hv_kpk kp hkp).1, (hv_kpk kp hkp).2⟩
                      cases hopk_id : pm.preKeyId with
                      | none =>
                        rw [hopk_id] at hpp; dsimp only at hpp
                        cases hidkp : evalGetIdentityKeyPair entries chIdOwn with | none => rw [hidkp] at hpp; cases hpp | some idPair =>
                          rcases idPair with ⟨ourIk, ourIdSk⟩; rw [hidkp] at hpp; dsimp only at hpp
                          cases hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext none (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp with
                          | error _ => rw [hbob] at hpp; cases hpp
                          | ok _ =>
                            rw [hbob] at hpp; dsimp only at hpp
                            cases hreg : evalGetLocalRegId entries chIdOwn with | none => rw [hreg] at hpp; cases hpp | some _ =>
                              rw [hreg] at hpp; simp only [Option.some.injEq, Prod.mk.injEq] at hpp; rcases hpp with ⟨rfl, rfl, rfl, rfl⟩
                              refine ⟨ha, hid_80, hkpk_80, hrn_len, hch_peers, hch_sess, hv_peers, hpeer_witness, hready.1,
                                hready.2.2.2.2.1, hready.2.2.2.2.2.1, hready.2.2.2.2.2.2.1, hpko, ?_, hkpk_out, ?_⟩
                              · intro h; cases h
                              · intro _ _ _ _ h; cases h
                      | some opkId =>
                        rw [hopk_id] at hpp; dsimp only at hpp
                        cases hgpk : evalGetPreKey entries chOpk opkId with | none => rw [hgpk] at hpp; cases hpp | some opkRec =>
                          rw [hgpk] at hpp; dsimp only at hpp
                          cases hdec : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey with
                          | error _ => rw [hdec] at hpp; cases hpp
                          | ok opkKp =>
                            rw [hdec] at hpp; dsimp only [Except.toOption, Option.map] at hpp
                            cases hidkp : evalGetIdentityKeyPair entries chIdOwn with | none => rw [hidkp] at hpp; cases hpp | some idPair =>
                              rcases idPair with ⟨ourIk, ourIdSk⟩; rw [hidkp] at hpp; dsimp only at hpp
                              cases hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext (some opkKp) (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp with
                              | error _ => rw [hbob] at hpp; cases hpp
                              | ok _ =>
                                rw [hbob] at hpp; dsimp only at hpp
                                cases hreg : evalGetLocalRegId entries chIdOwn with | none => rw [hreg] at hpp; cases hpp | some _ =>
                                  rw [hreg] at hpp; simp only [Option.some.injEq, Prod.mk.injEq] at hpp; rcases hpp with ⟨rfl, rfl, rfl, rfl⟩
                                  refine ⟨ha, hid_80, hkpk_80, hrn_len, hch_peers, hch_sess, hv_peers, hpeer_witness,
                                    hready.1, hready.2.2.2.2.1, hready.2.2.2.2.2.1, hready.2.2.2.2.2.2.1, hpko, ?_, hkpk_out, ?_⟩
                                  · intro h; cases h
                                  · intro _ _ oid _ ho; injection ho with ho'; subst ho'
                                    exact ⟨hch_opk, hv_opk opkId hopk_id, dirGetOpt_opk_nonempty_of_evalGetPreKey hgpk⟩

/-- Spatial precondition at `+0x16b4#64` entering Stage B. -/
@[expose] def MdpStageBPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpArgs) (rb0 rb : MachineRegs) (rem pa sa : Nat) (nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (pko20 : List (BitVec 8)) (ctx abortOpt : SepProp) : SepProp :=
  let spF := rb0.sp - 0xcf0#64
  ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
  ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
  SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
  ptsToUninit (a.futPtr + 0x250#64) 8 ∗ ptsTo (a.futPtr + 0x258#64) .full pko20 ∗
  ptsToUninit (a.futPtr + 0x26c#64) 20 ∗ ptsToUninit (a.futPtr + 0x280#64) 24 ∗
  ptsToUninit (a.futPtr + 0x298#64) 20 ∗ ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
  ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
  ptsToUninit spF 0xb0 ∗ ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
  ptsToUninit (spF + 0xb8#64) 0xbc8 ∗ MdpWakerCtxOwn a.cxPtr a.wakerVt ∗
  MdpEnvOwn m a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr a.identityStorePtr
    a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape pa sa ∗
  abortOpt ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0

/-- Spatial precondition at `+0x1e38#64` entering the archived-sessions loop (`prev ≠ []` on `sessVer != msgVer`). -/
@[expose] def MdpPrevLoop1e38Pre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpArgs) (rb0 rLoop : MachineRegs)
    (rem errCap pa1 sa1 : Nat) (errBuf nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (pko20 : List (BitVec 8)) (ctx Extra : SepProp) : SepProp :=
  let spF := rb0.sp - 0xcf0#64
  ctx ∗ regsOwn rLoop ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
  ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
  SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd) ∗
  ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
  ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
  ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
  ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
  ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
  ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗ ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
  ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToUninit (spF + 0xc8#64) 0x2e8 ∗
  ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
  ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
  ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
  ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗ ptsToU64 (spF + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
  ptsToU64 (spF + 0x3e0#64) .full errBuf ∗ ptsToU64 (spF + 0x3e8#64) .full 1#64 ∗
  ptsToU64 (spF + 0x3f0#64) .full vecNoneNicheWord ∗ ptsToUninit (spF + 0x3f8#64) 0x888 ∗
  SpeSliceOwn m.Block errBuf 1 ∗ ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗
  m.Block errBuf (48 * errCap) ∗ MdpWakerCtxOwn a.cxPtr a.wakerVt ∗
  MdpEnvOwn m a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr a.identityStorePtr
    a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape pa1 sa1 ∗
  Extra ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0

/-- Post-poll spatial result matching `messageDecryptPrekeyClosureSpec.post` on `mdpStageBEval`. -/
@[expose] def MdpStageBReadyOut {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (a : MdpArgs) (pa sa : Nat) (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges) (tape : List (BitVec 8))
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData)
    (kyberUsedOpt : Option (BitVec 32 × BitVec 32)) (opkUsedOpt : Option (BitVec 32)) : SepProp :=
  match mdpStageBEval F K pops sops entries pm rName rDev lName lDev chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt with
  | .panic => ⌜False⌝
  | .err =>
    ∃ₛ (pa' sa' : Nat) (c1 c2 c4 c5 c6 c7 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜pa - mdpStageBPhys pops sops sd pm.message.ciphertext.length ≤ pa' ∧ sa - mdpStageBSlots pops sops sd pm.message.ciphertext.length ≤ sa'⌝ ∗
      MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr a.identityStorePtr
        a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr a.wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs none
        rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa'
  | .ok (pt, c1, c2, c4, c5, c6, c7) =>
    ∃ₛ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜pa - mdpStageBPhys pops sops sd pm.message.ciphertext.length ≤ pa' ∧ sa - mdpStageBSlots pops sops sd pm.message.ciphertext.length ≤ sa'⌝ ∗
      MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr a.identityStorePtr
        a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr a.wakerVt np' dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs (some pt)
        rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa'

/-- Callback obligation at `+0x1e38#64` for `prev ≠ []` on `sessVer != msgVer`. -/
@[expose] def MdpPrevLoop1e38Ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (a : MdpArgs) (rb0 : MachineRegs) (rem pa sa : Nat) (nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges) (tape : List (BitVec 8))
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData) (pko20 : List (BitVec 8)) (ctx Extra Out : SepProp) : Prop :=
  ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) == pm.message.messageVersion.zeroExtend 32) = false → prev ≠ [] →
  ∀ (errCap pa1 sa1 : Nat) (errBuf : BitVec 64) (rLoop : MachineRegs),
    0 < errCap → 48 * errCap < 2 ^ 63 → errBuf ≠ 0#64 → errBuf.toNat % 8 = 0 → errBuf.toNat + 48 * errCap ≤ 2 ^ 64 →
    pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd - pops.callPhys ≤ pa1 →
    sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd - pops.callSlots ≤ sa1 →
    rLoop.sp = rb0.sp - 0xcf0#64 → rLoop.x8 = BitVec.ofNat 64 prev.length → rLoop.x19 = a.futPtr → rLoop.x20 = a.pollSretPtr →
    rLoop.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rLoop.x29 = (rb0.sp - 0xcf0#64) + 0xc90#64 → SimdV10To15Eq rb0 rLoop →
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1e38#64)
      (MdpPrevLoop1e38Pre m a rb0 rLoop rem errCap pa1 sa1 errBuf nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd pko20 ctx Extra)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out)

private def MdpInvBase {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpArgs) (dqSpk : Dfrac) (chIdOwn chSpk : DirChanges) (Extra : SepProp) : SepProp :=
  MdpWakerCtxOwn a.cxPtr a.wakerVt ∗ DirOwn m.Block a.identityStorePtr 1#64 0 .full chIdOwn ∗
  DirOwn m.Block a.signedPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗ Extra

/-! ## 2. General & `MdpClosureReadyPost` Stage-B Composition (`+0x16b4 -> rb0.x30`) -/

attribute [local irreducible] mallocPhysCost mallocSlotsCost SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost tryDecryptPhysCost tryDecryptSlotsCost tryDecryptStackNeed
  MdpWakerCtxOwn MdpArgsBlock SessionRecordRawOwn MdpSavedRegs PreKeySignalMessageOwn CliAddressOwn DirOwn CoinsState CliHwStorageInv SpeSliceOwn

private theorem mdpStageBStack_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {rem : Nat}
    (h : mdpStageBStack m pops sops ≤ rem) :
    208 + m.mallocStackNeed ≤ rem ∧ 432 + pops.callStack + m.mallocStackNeed + m.freeStackNeed ≤ rem ∧
    432 + tryDecryptStackNeed m pops + pops.callStack + m.mallocStackNeed + m.freeStackNeed ≤ rem ∧
    48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem ∧
    208 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem := by
  unfold mdpStageBStack at h; exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem mdpStageB_clone_le {cPool cClone cTry cCall c17 c32 c16 cSess cKey cPoll pa : Nat}
    (h : cPool + cClone + cTry + cCall + c17 + 3 * c32 + c16 + cSess + cKey + 2 * cPoll ≤ pa) :
    cPool + cClone ≤ pa ∧ cCall + c17 ≤ pa - cPool - cClone ∧ cTry + cCall + c17 ≤ pa - cPool - cClone ∧
    (∀ {pa'}, (pa - cPool - cClone) - cCall - c17 ≤ pa' →
      pa - (cPool + cClone + cTry + cCall + c17 + 3 * c32 + c16 + cSess + cKey + 2 * cPoll) ≤ pa') ∧
    (∀ {pa'}, (pa - cPool - cClone) - cTry - cCall - c17 ≤ pa' →
      pa - (cPool + cClone + cTry + cCall + c17 + 3 * c32 + c16 + cSess + cKey + 2 * cPoll) ≤ pa') :=
  ⟨by omega, by omega, by omega, fun _ => by omega, fun _ => by omega⟩

private theorem mdpStageB_tail_le {cPool cClone cTry cCall c17 c32 c16 cSess cKey cPoll pa pa1 : Nat}
    (h : cPool + cClone + cTry + cCall + c17 + 3 * c32 + c16 + cSess + cKey + 2 * cPoll ≤ pa)
    (h1 : (pa - cPool - cClone) - cTry ≤ pa1) :
    c32 + cPoll ≤ pa1 ∧
    (∀ {pa2}, pa1 - c32 - cPoll ≤ pa2 →
      c32 + c16 + cKey + cPoll ≤ pa2 ∧
      (∀ {pa'}, pa2 - c32 - cKey ≤ pa' →
        pa - (cPool + cClone + cTry + cCall + c17 + 3 * c32 + c16 + cSess + cKey + 2 * cPoll) ≤ pa') ∧
      (∀ {pa3}, pa2 - c32 - c16 - cKey - cPoll ≤ pa3 →
        c32 + cSess ≤ pa3 ∧
        (∀ {pa'}, pa3 - c32 - cSess ≤ pa' →
          pa - (cPool + cClone + cTry + cCall + c17 + 3 * c32 + c16 + cSess + cKey + 2 * cPoll) ≤ pa'))) :=
  ⟨by omega, fun _ => ⟨by omega, fun _ => by omega, fun _ => ⟨by omega, fun _ => by omega⟩⟩⟩

set_option maxHeartbeats 400000 in
/-- General Stage-B composition (`+0x16b4 -> rb0.x30`) parameterized by `Out` and `hprev_loop`. -/
theorem mdp_stage_b_from_16b4_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs) (hpool : HandshakeSmallPool onExit pl ctx m)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortEnv abortPre Extra Out : SepProp}
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
          smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {nextPtr : BitVec 64}
    {dqCt dqR dqL dqSpk dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges}
    {tape : List (BitVec 8)} {prev : List (List (BitVec 8))} {sd : ProtoSessionData}
    {kyberUsedOpt : Option (BitVec 32 × BitVec 32)} {opkUsedOpt : Option (BitVec 32)} {pko20 : List (BitVec 8)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hdom : MdpStageBDom F K pops a entries pm rName rDev lName lDev chIdPeers chKpkOt chKpkLr chOpk chSess tape sd kyberUsedOpt opkUsedOpt pko20)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (hser_bnd : ∀ pt sd'', evalTryDecryptWithState F K pops sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd'') → sops.sessSerBounded prev (some sd''))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : mdpStageBStack m pops sops ≤ rem)
    (hpa : mdpStageBPhys pops sops sd pm.message.ciphertext.length ≤ pa)
    (hsa : mdpStageBSlots pops sops sd pm.message.ciphertext.length ≤ sa)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx25 : rb.x25 = a.pollSretPtr)
    (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx27 : rb.x27 = a.remoteAddrPtr) (hx28 : rb.x28 = a.cxPtr)
    (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb)
    (herr_out : mdpStageBEval F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt = .err →
      ∀ pa' sa' c1 c2 c4 c5 c6 c7 np' tp',
        pa - mdpStageBPhys pops sops sd pm.message.ciphertext.length ≤ pa' →
        sa - mdpStageBSlots pops sops sd pm.message.ciphertext.length ≤ sa' →
        MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr
          a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr a.wakerVt np'
          dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs none rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa' ∗ Extra ⊢ Out)
    (hok_out : ∀ pt c1 c2 c4 c5 c6 c7 pa' sa' np' tp',
      mdpStageBEval F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt = .ok (pt, c1, c2, c4, c5, c6, c7) →
      pa - mdpStageBPhys pops sops sd pm.message.ciphertext.length ≤ pa' →
      sa - mdpStageBSlots pops sops sd pm.message.ciphertext.length ≤ sa' →
      MdpClosureReadyPost m a.pollSretPtr a.futPtr a.cxPtr a.ctPtr a.remoteAddrPtr a.localAddrPtr a.sessionStorePtr
        a.identityStorePtr a.preKeyStorePtr a.signedPreKeyStorePtr a.kyberPreKeyStorePtr a.wakerVt np'
        dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs (some pt) rName rDev lName lDev c1 c2 chSpk c4 c5 c6 c7 tp' pa' sa' ∗ Extra ⊢ Out)
    (hprev_loop : MdpPrevLoop1e38Ok m pops a rb0 rem pa sa nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries
      pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd pko20 ctx Extra Out)
    (habort : ((mdpStageBEval F K pops sops entries pm rName rDev lName lDev
        chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt).isPanic = true →
      ∃ R, abortEnv ∗ fsEntries dqFs entries ⊢ abortPre ∗ R) := by
        intro _; first | exact ⟨fsEntries dqFs entries, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩) :
    let stageBRes := mdpStageBEval F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x16b4#64)
      (MdpStageBPre m a rb0 rb rem pa sa nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd pko20
        ctx ((if stageBRes.isPanic then abortEnv else emp) ∗ Extra))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗ Out) := by
  intro stageBRes
  have ⟨hr_cl, hr_vm, hr_td, hr_sv, hr_st⟩ := mdpStageBStack_bounds hrem
  have ⟨hp_cl, hp_vm, hp_td, hp_ev, hp_et⟩ := mdpStageB_clone_le hpa
  have ⟨hs_cl, hs_vm, hs_td, hs_ev, hs_et⟩ := mdpStageB_clone_le hsa
  rcases hdom with ⟨ha, hid_80, hkpk_80, hrn_len, hch_peers_cap, hch_sess_cap, hv_peers,
    hpeer_some, hcl_bnd, htry_bnd, htd_pred, hset_ok, hpko, hkyb_opk, hkpk_dom, hopk_dom⟩
  have hpko_len : pko20.length = 20 := hpko.1
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  let spF := rb0.sp - 0xcf0#64
  have hsp_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  dsimp only [MdpStageBPre, MdpEnvOwn]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (mdp_clone_session_from_16b4 m a hpool hpl hctx hrt ha hsp_al hsp_bnd hr_cl hpko_len hcl_bnd hp_cl hs_cl
      hsp hx19 hx25 hx26 hx27 hx28 hsimd fun rbClone c_sp c_x9 c_19 c_20 c_27 c_29 c_simd => ?_)
  dsimp only
  sep_rw [uninit_merge_off a.futPtr 0x250 8 20 0x258 28,
    uninit_merge_off a.futPtr 0x250 28 20 0x26c 48, uninit_merge_off a.futPtr 0x250 48 24 0x280 0x48]
  let sessVer := if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion
  let paC := pa - SMALL_POOL_ENTRY_PHYS - amortizedSessionClonePhysCost sd
  let saC := sa - SMALL_POOL_ENTRY_SLOTS - amortizedSessionCloneSlotsCost sd
  cases hver : sessVer == pm.message.messageVersion.zeroExtend 32 with
  | false =>
    have hver_ne : (sessVer != pm.message.messageVersion.zeroExtend 32) = true := by simpa [bne] using hver
    have hres_err : stageBRes = .err := by
      dsimp only [stageBRes, mdpStageBEval]
      rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl, hver_ne]; rfl
    simp only [hres_err, HrmEval.isPanic, Bool.false_eq_true, ↓reduceIte, emp_sepConj]
    let StoresRest :=
      MdpInvBase m a dqSpk chIdOwn chSpk Extra ∗
      CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗ CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
      DirOwn m.Block (a.identityStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
      DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
      DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
      DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries
    refine Reaches.mono_pre (by dsimp only [StoresRest, MdpInvBase, paC, saC, spF]; sep_perm)
      (mdp_ver_mismatch_1db4 m a hp (rb0 := rb0) (rb := rbClone) (rem := rem) (pa := paC) (sa := saC)
        (dqCt := dqCt) (pm := pm) (innerAddrs := innerAddrs) (prev := prev) (sd := sd) (pko20 := pko20)
        (Frame := StoresRest) (Out := Out) hpl hctx hrt hm hlog ha hsp0 hf_le hr_vm hp_vm hs_vm
        hpko_len c_sp c_x9 c_19 c_20 c_27 c_simd (fun pa' sa' hpa' hsa' => ?_)
        (fun hp_ne errCap pa1 sa1 errBuf rLoop hc1 hc2 hb1 hb2 hb3 hpa1 hsa1 l_sp l_x8 l_19 l_20 l_27 l_29 l_simd => ?_))
    · exact Entails.trans (by dsimp only [MdpClosureReadyPost, MdpEnvOwn, StoresRest, MdpInvBase]; sep_perm)
        (herr_out hres_err pa' sa' chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess nextPtr tape (hp_ev hpa') (hs_ev hsa'))
    · dsimp only; exact Reaches.mono_pre
        (by dsimp only [MdpPrevLoop1e38Pre, MdpEnvOwn, StoresRest, MdpInvBase]; sep_perm)
        (hprev_loop hver hp_ne errCap pa1 sa1 errBuf rLoop hc1 hc2 hb1 hb2 hb3 hpa1 hsa1 l_sp l_x8 l_19 l_20 l_27
          ((l_29.trans (c_29.trans hx29)).trans (by bv_omega)) l_simd)
  | true =>
    have hver_eq_f : (sessVer != pm.message.messageVersion.zeroExtend 32) = false := by simpa [bne] using hver
    let resTry := evalTryDecryptWithState F K pops sd pm.message .preKey
      rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape
    have hpanic_eq : stageBRes.isPanic = resTry.isPanic := by
      dsimp only [stageBRes, mdpStageBEval, resTry]
      rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl, hver_eq_f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases evalTryDecryptWithState F K pops sd pm.message .preKey
          rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape with
      | panic => rfl
      | err => rfl
      | ok p =>
        rcases p with ⟨pt, sd''⟩; dsimp only
        cases kyberUsedOpt with
        | none => dsimp only; cases sops.sessEnc prev (some sd'') <;> rfl
        | some kp =>
          rcases kp with ⟨kpkId, spkId⟩; dsimp only
          rcases evalMarkKyberUsed entries chKpkOt chKpkLr kpkId spkId pm.baseKey with ⟨okK, ot', lr'⟩
          cases okK <;> [rfl; (dsimp only; cases sops.sessEnc prev (some sd'') <;> rfl)]
    simp only [↓reduceIte, hpanic_eq]
    have hex_abort : ∃ R, resTry.isPanic = true → abortEnv ∗ fsEntries dqFs entries ⊢ abortPre ∗ R := by
      cases hp_try : resTry.isPanic
      · exact ⟨emp, fun h => Bool.noConfusion h⟩
      · obtain ⟨R, hR⟩ := habort (hpanic_eq.trans hp_try); exact ⟨R, fun _ => hR⟩
    obtain ⟨R_abort, hR_abort⟩ := hex_abort
    let FsTry : SepProp := if resTry.isPanic then R_abort else fsEntries dqFs entries
    have hsplit_abort : (if resTry.isPanic then abortEnv else emp) ∗ fsEntries dqFs entries ⊢
        (if resTry.isPanic then abortPre else emp) ∗ FsTry := by
      cases hp_try : resTry.isPanic <;> simp only [hp_try, Bool.false_eq_true, ↓reduceIte, FsTry]
      · exact Entails.rfl
      · exact hR_abort hp_try
    let TryFrame :=
      MdpInvBase m a dqSpk chIdOwn chSpk Extra ∗
      DirOwn m.Block (a.identityStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
      DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
      DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
      DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ openatCap ∗ FsTry
    refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ hsplit_abort)) ?_
    refine Reaches.mono_pre (by dsimp only [TryFrame, MdpInvBase, resTry, paC, saC, spF]; sep_perm)
      (mdp_try_decrypt_at_1c68 m a hp htry (rb0 := rb0) (rb := rbClone) (rem := rem) (pa := paC) (sa := saC)
        (nextPtr := nextPtr) (dqCt := dqCt) (dqR := dqR) (dqL := dqL) (dqTape := dqTape) (pm := pm)
        (innerAddrs := innerAddrs) (rName := rName) (rDev := rDev) (lName := lName) (lDev := lDev)
        (tape := tape) (prev := prev) (sd := sd) (pko20 := pko20) (Frame := TryFrame) (Out := Out)
        hpl hctx hrt hm hlog ha hsp0 hf_le hr_td hsm_addrs htry_bnd htd_pred hset_ok hp_td hs_td hpko_len c_sp c_19 c_20 c_27 c_simd
        (fun htry_err pa' sa' np' tp' hpa' hsa' => ?_)
        (fun pt sd'' pa1 sa1 np' tp' vecBs24 rOk htry_ok hpa1 hsa1 hvec24
          rok_sp rok_19 rok_20 rok_w22 _ rok_26 rok_27 rok_28 rok_simd => ?_))
    · have hres_err : stageBRes = .err := by
        dsimp only [stageBRes, mdpStageBEval]
        rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl, hver_eq_f]
        simp only [Bool.false_eq_true, ↓reduceIte, htry_err]
      have hfs_eq : FsTry = fsEntries dqFs entries := by simp only [FsTry, resTry, htry_err]; rfl
      exact Entails.trans (by dsimp only [MdpClosureReadyPost, MdpEnvOwn, TryFrame, MdpInvBase]; rw [hfs_eq]; sep_perm)
        (herr_out hres_err pa' sa' chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess np' tp' (hp_et hpa') (hs_et hsa'))
    · dsimp only
      have hfs_eq : FsTry = fsEntries dqFs entries := by simp only [FsTry, resTry, htry_ok]; rfl
      have ⟨hp_sv, hp_step2⟩ := mdpStageB_tail_le hpa hpa1
      have ⟨hs_sv, hs_step2⟩ := mdpStageB_tail_le hsa hsa1
      let SaveRest :=
        MdpInvBase m a dqSpk chIdOwn chSpk Extra ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev (some sd'') ∗ ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
        DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
        DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0
      refine Reaches.mono_pre (by dsimp only [TryFrame, SaveRest]; rw [hfs_eq]; sep_perm)
        (mdp_save_id_from_3508 m a hs (Rest := SaveRest) (rb0 := rb0) (rb := rOk) (rem := rem) (pa := pa1) (sa := sa1)
          (dqCt := dqCt) (dqR := dqR) (dqFs := dqFs) (entries := entries) (pm := pm) (innerAddrs := innerAddrs)
          (rName := rName) (rDev := rDev) (chIdPeers := chIdPeers) (pt := pt) (vecBs24 := vecBs24) (pko20 := pko20)
          hpl hctx hm ha hid_80 hsp0 hf_le hr_sv hrn_len hch_peers_cap hv_peers hpeer_some hp_sv hs_sv
          hvec24 rok_sp rok_19 rok_20 rok_w22 rok_26 rok_27 rok_28 rok_simd
          fun pa2 sa2 r02fc hpa2 hsa2 s_sp s_19 s_20 s_26 s_27 s_28 s_simd => ?_)
      dsimp only
      have ⟨hp_kp, hp_ek, hp_step3⟩ := hp_step2 hpa2
      have ⟨hs_kp, hs_ek, hs_step3⟩ := hs_step2 hsa2
      let chPeers' := dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize
      let KpkFrame :=
        MdpInvBase m a dqSpk chIdOwn chSpk Extra ∗ CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chPeers' ∗
        DirOwn m.Block a.sessionStorePtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl
      refine Reaches.mono_pre (by dsimp only [SaveRest, KpkFrame, chPeers']; sep_perm)
        (mdp_kpk_opk_from_02fc m a hs (Frame := KpkFrame) (Out := Out) (rb0 := rb0) (rb := r02fc)
          (rem := rem) (pa := pa2) (sa := sa2) (dqCt := dqCt) (dqFs := dqFs) (entries := entries) (pm := pm)
          (innerAddrs := innerAddrs) (chKpkOt := chKpkOt) (chKpkLr := chKpkLr) (chOpk := chOpk)
          (kyberUsedOpt := kyberUsedOpt) (opkUsedOpt := opkUsedOpt) (prev := prev) (sd'' := sd'') (pt := pt) (pko20 := pko20)
          hpl hctx hm ha hkpk_80 hsp0 hf_le hr_st hpko hkpk_dom hopk_dom hp_kp hs_kp
          s_sp s_19 s_20 s_26 s_27 s_28 s_simd
          (fun kpkId spkId chOt' chLr' pa' sa' hkyb_eq hmk_false hpa' hsa' => ?_)
          (fun chOt' chLr' chOpk' pa3 sa3 r03c0 hkpk_step hpa3 hsa3 k_sp k_19 k_20 k_26 k_27 k_28 k_simd => ?_))
      · have hres_err : stageBRes = .err := by
          dsimp only [stageBRes, mdpStageBEval]
          rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl, hver_eq_f]
          simp only [Bool.false_eq_true, ↓reduceIte, htry_ok, hkyb_eq, hmk_false]
        exact Entails.trans (by dsimp only [MdpClosureReadyPost, MdpEnvOwn, KpkFrame, MdpInvBase]; sep_perm)
          (herr_out hres_err pa' sa' chIdOwn chPeers' chOt' chLr' chOpk chSess np' tp' (hp_ek hpa') (hs_ek hsa'))
      · dsimp only
        have ⟨hp_ss, hp_end⟩ := hp_step3 hpa3
        have ⟨hs_ss, hs_end⟩ := hs_step3 hsa3
        let SessFrame :=
          MdpInvBase m a dqSpk chIdOwn chSpk Extra ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.localAddrPtr dqL lName lDev ∗
          DirOwn m.Block (a.identityStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chPeers' ∗
          DirOwn m.Block a.kyberPreKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chOt' ∗
          DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chLr' ∗
          DirOwn m.Block a.preKeyStorePtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk' ∗
          CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries
        refine Reaches.mono_pre (by dsimp only [KpkFrame, SessFrame]; sep_perm)
          (mdp_store_session_from_03c0 m a hs (Frame := SessFrame) (Out := Out) (rb0 := rb0) (rb := r03c0)
            (rem := rem) (pa := pa3) (sa := sa3) (dqR := dqR) (rName := rName) (rDev := rDev) (chSess := chSess)
            (prev := prev) (sd'' := sd'') (pt := pt) hpl hctx hm ha hsp0 hf_le hr_st hrn_len hch_sess_cap
            (hser_bnd pt sd'' htry_ok) hp_ss hs_ss k_sp k_19 k_20 k_26 k_27 k_28 k_simd
            (fun hser_none pa' sa' hpa' hsa' => ?_) (fun serBs pa' sa' hser_some hpa' hsa' => ?_))
        · have hres_err : stageBRes = .err := by
            dsimp only [stageBRes, mdpStageBEval]
            rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl, hver_eq_f]
            simp only [Bool.false_eq_true, ↓reduceIte, htry_ok]
            cases kyberUsedOpt with
            | none => dsimp only; rw [hser_none]
            | some kp => rcases kp with ⟨_, _⟩; rcases hkpk_step with ⟨ht, _⟩; dsimp only; rw [ht]; simp [hser_none]
          exact Entails.trans (by dsimp only [MdpClosureReadyPost, MdpEnvOwn, SessFrame, MdpInvBase]; sep_perm)
            (herr_out hres_err pa' sa' chIdOwn chPeers' chOt' chLr' chOpk' chSess np' tp' (hp_end hpa') (hs_end hsa'))
        · have hres_ok : stageBRes = .ok (pt, chIdOwn, chPeers', chOt', chLr', chOpk',
              dirUpsert chSess (addressTextBytes rName rDev) serBs) := by
            dsimp only [stageBRes, mdpStageBEval, chPeers']
            rw [show (if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) = sessVer from rfl, hver_eq_f]
            simp only [Bool.false_eq_true, ↓reduceIte, htry_ok]
            cases kyberUsedOpt with
            | none =>
              have hopk_none : opkUsedOpt = none := hkyb_opk rfl; subst hopk_none
              rcases hkpk_step with ⟨rfl, rfl, rfl⟩; dsimp only; rw [hser_some]
            | some kp =>
              rcases kp with ⟨_, _⟩; rcases hkpk_step with ⟨ht, rfl⟩
              dsimp only; rw [ht]; simp only [↓reduceIte]; rw [hser_some]; cases opkUsedOpt <;> rfl
          exact Entails.trans (by dsimp only [MdpClosureReadyPost, MdpEnvOwn, SessFrame, MdpInvBase]; sep_perm)
            (hok_out pt chIdOwn chPeers' chOt' chLr' chOpk'
              (dirUpsert chSess (addressTextBytes rName rDev) serBs) pa' sa' np' tp' hres_ok (hp_end hpa') (hs_end hsa'))

/-- Stage-B top theorem (`+0x16b4 -> rb0.x30`) establishing `MdpStageBReadyOut` (`MdpClosureReadyPost`
for `mdpStageBEval`), keeping `hprev_loop` at `+0x1e38` parameterized for `prev ≠ []`. -/
theorem mdp_stage_b_from_16b4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpArgs) (hpool : HandshakeSmallPool onExit pl ctx m)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType sN sD rN rD tape pa sa,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType sN sD rN rD tape pa sa))
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {nextPtr : BitVec 64} {dqCt dqR dqL dqSpk dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {innerAddrs : Option (List (BitVec 8))} {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges} {tape : List (BitVec 8)} {prev : List (List (BitVec 8))} {sd : ProtoSessionData}
    {kyberUsedOpt : Option (BitVec 32 × BitVec 32)} {opkUsedOpt : Option (BitVec 32)} {pko20 : List (BitVec 8)}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hdom : MdpStageBDom F K pops a entries pm rName rDev lName lDev chIdPeers chKpkOt chKpkLr chOpk chSess tape sd kyberUsedOpt opkUsedOpt pko20)
    (hsm_addrs : innerAddrs = pm.message.addresses)
    (hser_bnd : ∀ pt sd'', evalTryDecryptWithState F K pops sd pm.message .preKey rName (rDev.zeroExtend 32) lName (lDev.zeroExtend 32) tape = .ok (pt, sd'') → sops.sessSerBounded prev (some sd''))
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : mdpStageBStack m pops sops ≤ rem)
    (hpa : mdpStageBPhys pops sops sd pm.message.ciphertext.length ≤ pa) (hsa : mdpStageBSlots pops sops sd pm.message.ciphertext.length ≤ sa)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx25 : rb.x25 = a.pollSretPtr)
    (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx27 : rb.x27 = a.remoteAddrPtr) (hx28 : rb.x28 = a.cxPtr)
    (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hprev_loop : MdpPrevLoop1e38Ok m pops a rb0 rem pa sa nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd pko20 ctx emp
      (MdpStageBReadyOut m F K pops sops a pa sa dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt)) :
    let stageBRes := mdpStageBEval F K pops sops entries pm rName rDev lName lDev chIdOwn chIdPeers chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x16b4#64)
      (MdpStageBPre m a rb0 rb rem pa sa nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd pko20 ctx (if stageBRes.isPanic then abortPre else emp))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 3312) ∗
        MdpStageBReadyOut m F K pops sops a pa sa dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt) := by
  intro stageBRes
  refine Reaches.mono_pre (by dsimp only [MdpStageBPre, stageBRes]; rw [sepConj_emp]; exact Entails.rfl)
    (mdp_stage_b_from_16b4_gen m a hpool (abortEnv := abortPre) (Extra := emp)
      (Out := MdpStageBReadyOut m F K pops sops a pa sa dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape prev sd kyberUsedOpt opkUsedOpt)
      hp hs htry hpl hctx hrt hm hlog hdom hsm_addrs hser_bnd hsp0 hf_le hrem hpa hsa hsp hx19 hx25 hx26 hx27 hx28 hx29 hsimd
      (fun hres pa' sa' c1 c2 c4 c5 c6 c7 np' tp' hpa' hsa' => ?_) (fun pt c1 c2 c4 c5 c6 c7 pa' sa' np' tp' hres hpa' hsa' => ?_) hprev_loop)
  · unfold MdpStageBReadyOut; rw [hres, sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); refine Entails.trans ?_ (sepExists_intro _ c1)
    refine Entails.trans ?_ (sepExists_intro _ c2); refine Entails.trans ?_ (sepExists_intro _ c4); refine Entails.trans ?_ (sepExists_intro _ c5)
    refine Entails.trans ?_ (sepExists_intro _ c6); refine Entails.trans ?_ (sepExists_intro _ c7); refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp'); exact pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl
  · unfold MdpStageBReadyOut; rw [hres, sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa'); refine Entails.trans ?_ (sepExists_intro _ np')
    refine Entails.trans ?_ (sepExists_intro _ tp'); exact pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3

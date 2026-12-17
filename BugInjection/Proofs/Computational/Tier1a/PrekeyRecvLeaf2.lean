/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.LinkBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HrmSpecs
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
public import LibsignalBinary.Proofs.Cli.MainExecStartup
public import LibsignalBinary.Proofs.Cli.MainExecStartup2
public import LibsignalBinary.Proofs.Cli.MainBridge8
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
public import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey
public import BugInjection.Proofs.Computational.Tier1a.RecvMutPure
public import BugInjection.Proofs.Computational.Tier1a.Witnesses
import LibsignalBinary.Specifications.Curve25519
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.Protocol.RatchetKeys1
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionRecord1
import LibsignalBinary.Proofs.Protocol.TripleRatchet4
import LibsignalBinary.Proofs.Protocol.TripleRatchet10a
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
import LibsignalBinary.Proofs.Cli.LinkBudgets
import LibsignalBinary.Proofs.Cli.LinkPureLaws
import LibsignalBinary.Proofs.Cli.MainBridge2
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Cli.MainBridge5
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.MainExecDefs
import LibsignalBinary.Proofs.Cli.MainRunDefs
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.SmallClonePool
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.SmallClonePool2
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
import BugInjection.Proofs.Computational.Tier1a.FastPEParams
import BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
import BugInjection.Proofs.Computational.Tier1a.KyberFacts
import BugInjection.Proofs.Computational.Tier1a.SpqrRecvNoDecaps

/-!
# Image-Free Leaf Helpers for `Natural/Bug33` & `Natural/Bug22` (`PrekeyRecvLeaf2`)

Companion to `PrekeyRecvLeaf`: `bug33_handshake_chain_clone_ok`,
`bug33_decrypt_prekey_runEnv_ok`, `bug33_prekey_bridge`, and `bug22_prekey_bridge`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf2

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.Pure
open CryptoGames.HMAC CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoGames.MLKEM CryptoVerification.E2E CryptoVerification.SignalSession
open LibsignalBinary.Proofs.LinkBase LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Runtime.AllocShims LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.SessionEncode1
open LibsignalBinary.Proofs.Cli.AutoCliTransfer LibsignalBinary.Proofs.Cli.ExtDepsPlacement
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
open LibsignalBinary.Proofs.Cli.ExtDepsTypes LibsignalBinary.Proofs.Cli.HandshakeBase
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0
open LibsignalBinary.Proofs.Cli.HrmSpecs LibsignalBinary.Proofs.Cli.LinkBudgets
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv LibsignalBinary.Proofs.Cli.LinkPureLaws
open LibsignalBinary.Proofs.Cli.MainBridge2 LibsignalBinary.Proofs.Cli.MainBridge3
open LibsignalBinary.Proofs.Cli.MainBridge5 LibsignalBinary.Proofs.Cli.MainBridge8
open LibsignalBinary.Proofs.Cli.MainDeps LibsignalBinary.Proofs.Cli.MainExecDefs
open LibsignalBinary.Proofs.Cli.MainExecStartup LibsignalBinary.Proofs.Cli.MainRunDefs
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  amortizedProtoChainClonePhys amortizedProtoChainCloneSlots chainCloneAtom
)
open LibsignalBinary.Proofs.Cli.SmallClonePool
open LibsignalBinary.Proofs.Cli.SmallClonePool1 LibsignalBinary.Proofs.Cli.SmallClonePool2
open LibsignalBinary.Proofs.Cli.AddressParamDefs
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey
open BugInjection.Proofs.Computational.Tier1a.FastPEParams
open BugInjection.Proofs.Computational.Tier1a.InitBobSessionMutant
open BugInjection.Proofs.Computational.Tier1a.KyberFacts
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
open BugInjection.Proofs.Computational.Tier1a.RecvMutPure
open BugInjection.Proofs.Computational.Tier1a.Witnesses
open scoped LibsignalBinary.Proofs.Common.RflKernel

/-! ## 1. `Bug33` `Chain::clone` Transport & `abortEnv` Switch -/

private def bug33ChainCloneRemap : PlRemap :=
  { atoms := [(chainCloneAtom.id, .atom handshakeChainCloneAtom.id 0)] }

/-- Zero-`CliHrmLoadedCtx` contract for `Cli.handshakeChainCloneAtom`. -/
theorem bug33_handshake_chain_clone_ok {pl : LinkPlacement}
    {entryAddr phdrAddr sp0 : BitVec 64} {phnum : Nat}
    {ctx : SepProp} [SepPersistent ctx]
    {i : Inputs} {P : Outcome → Prop} {γ : GName}
    (hfull : LibsignalCliFullPlacement pl entryAddr)
    (hchain_code : ctx ⊢ CodeAtomLoaded handshakeChainCloneAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢
      (cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P phdrAddr phnum γ).Ctx)
    (srcBlock : BitVec 64 → Nat → SepProp) (sretPtr srcPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (pa sa : Nat) :
    let onExit := fun out => ∃ o, P o ∧ OutcomeMatchesProcess o out
    let m := cliMkMallocngGib2 (cliStartupPlacement_of_full hfull) sp0 i P phdrAddr phnum γ
    AbiCallOk onExit (pl.atomAddr handshakeChainCloneAtom.id) ctx
      (bug33ChainCloneSpec m.Heap m.Block srcBlock sretPtr srcPtr dq ch pa sa
        m.mallocStackNeed) := by
  intro onExit m
  let hplStart := cliStartupPlacement_of_full hfull
  let hplHrm := hfull.cliAll.hrm
  have hraw := amortized_chain_clone_raw_ok (pl := bug33ChainCloneRemap.apply pl)
    (SmallClonePoolHeap γ pl) (MallocngBlock γ) 4880 srcBlock sretPtr srcPtr
    dq ch (pa - SMALL_POOL_ENTRY_PHYS) (sa - SMALL_POOL_ENTRY_SLOTS)
    (Entails.trans hchain_code
      (codeAtomLoaded_of_checkTwin (m := bug33ChainCloneRemap)
        (aSrc := handshakeChainCloneAtom) (aDst := chainCloneAtom) (by rfl_kernel)))
    (bug33ChainCloneRemap.apply_no_veneers hplHrm.no_veneers chainCloneAtom.id)
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplHrm.runtime hrt)
    (fun bs => bug33_memcpy_uninit_ok (onExit := onExit) (pl := pl) dq bs hplHrm.runtime hrt)
    smallClonePoolHeap_mono
    (fun pa' sa' =>
      rust_alloc_amortized_in_runtime_ctx (onExit := onExit) (pl := pl)
        hplStart.full.mallocng _ _ _ _ _ _ γ hplHrm.runtime hrt hm pa' sa')
  have haddr : (bug33ChainCloneRemap.apply pl).atomAddr chainCloneAtom.id =
      pl.atomAddr handshakeChainCloneAtom.id := by
    rw [bug33ChainCloneRemap.apply_atomAddr_of_lookup pl _
      (t := .atom handshakeChainCloneAtom.id 0) (by rfl_kernel)]
    simp only [LinkPlacement.targetBase, BitVec.add_zero]
  rw [haddr] at hraw
  refine AbiCallOk.conseq
    (by dsimp only [bug33ChainCloneSpec, amortizedChainCloneSpec, AbiSpec.frame, m,
          cliMkMallocngGib2, cliMkMallocngGib2Raw,
          LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame,
          mkMallocngIfaceGib2]; omega)
    (fun rb => ?_) (fun _ _ => ?_) (AbiCallOk.frame (cliShaHwStorageInv pl) hraw)
  · dsimp only [bug33ChainCloneSpec, amortizedChainCloneSpec, AbiSpec.frame, m,
      cliMkMallocngGib2, cliMkMallocngGib2Raw,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame, mkMallocngIfaceGib2]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hs104, hbnd, hpa, hsa⟩ => ?_
    have hent := enter_smallClonePool γ pl (pa - SMALL_POOL_ENTRY_PHYS) (sa - SMALL_POOL_ENTRY_SLOTS)
    rw [show (pa - SMALL_POOL_ENTRY_PHYS) + SMALL_POOL_ENTRY_PHYS = pa by omega,
        show (sa - SMALL_POOL_ENTRY_SLOTS) + SMALL_POOL_ENTRY_SLOTS = sa by omega] at hent
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨hx0, hx1, hs104, hbnd, by omega, by omega⟩ Entails.rfl))
    sep_rw [hent]; sep_perm
  · dsimp only [bug33ChainCloneSpec, amortizedChainCloneSpec, AbiSpec.frame, m,
      cliMkMallocngGib2, cliMkMallocngGib2Raw,
      LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a.mallocngWithFrame, mkMallocngIfaceGib2]
    have hex := exit_smallClonePool γ pl
      (pa - SMALL_POOL_ENTRY_PHYS - amortizedProtoChainClonePhys ch)
      (sa - SMALL_POOL_ENTRY_SLOTS - amortizedProtoChainCloneSlots ch)
    exact Entails.trans (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ hex)))
      (by sep_perm)

private theorem bug33DecPrekeyEval_isPanic_false {F : ShaCompress}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {rName : List (BitVec 8)} {rDev : BitVec 8} {lName : List (BitVec 8)} {lDev : BitVec 8}
    {c1 c2 c3 c4 c5 c6 c7 : DirChanges} {tape : List (BitVec 8)}
    (hdom : bug33DecPrekeyDom F K pops sops entries pm rName rDev lName lDev
      c1 c2 c3 c4 c5 c6 c7 tape) :
    (bug33DecPrekeyEval F K pops sops entries pm rName rDev lName lDev
      c1 c2 c3 c4 c5 c6 c7 tape).isPanic = false := by
  rcases hdom with ⟨_, _, _, _, _, _, _, _, hload_none, _,
    ⟨peerOpt, hpeer, htrusted⟩, _, hpm_false, hver_ne3,
    kp, opkId, spkRec, ourSpkKp, kpkRec, kpkPub, kpkSec, opkRec, ourOpkKp,
    ourIk, ourIdSk, bobSd0, localRegId, pt, sd'', chOt', chLr', serBs,
    hkp_eq, hopk_id, _, _, hspk, hspk_dec, _, _, _, _, hkpk, hkem, _, hopk,
    hopk_dec, _, hid, _, _, hbob, _, hprom_nil, _, hlr, hfresh, _, _, _, htry_ok, _,
    hmk_ok, _, hser_ok⟩
  have hv3_f : (pm.messageVersion == 3#8) = false := beq_false_of_ne hver_ne3
  have hne_f : ((if bobSd0.sessionVersion == 0#32 then 2#32 else bobSd0.sessionVersion) !=
      pm.message.messageVersion.zeroExtend 32) = false := by
    simpa using hfresh.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  unfold bug33DecPrekeyEval handshakeProcessPrekeyEval
  cases peerOpt with
  | none =>
    simp only [hload_none, hpeer, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hpm_false, hv3_f, hspk, hspk_dec, hkp_eq, hkpk, hkem, hopk_id, hopk, hopk_dec,
      Except.toOption, Option.map_some, hid, hbob, hlr, hprom_nil, hne_f, htry_ok,
      hmk_ok, hser_ok, HrmEval.isPanic]
  | some k =>
    have hk_eq : (k == pm.identityKey) = true := htrusted
    simp only [hload_none, hpeer, hk_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hpm_false, hv3_f, hspk, hspk_dec, hkp_eq, hkpk, hkem, hopk_id, hopk, hopk_dec,
      Except.toOption, Option.map_some, hid, hbob, hlr, hprom_nil, hne_f, htry_ok,
      hmk_ok, hser_ok, HrmEval.isPanic]

/-- Wrapper around `bug33_decrypt_prekey_ok` switching `abortEnv` to `abortEnv'`. -/
theorem bug33_decrypt_prekey_runEnv_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (hops : CliHrmModelOps) (abortPre abortEnv' : SepProp)
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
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
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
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
      (handshakeDecryptPrekeySpec m hops abortEnv' sretPtr ctPtr remotePtr
        localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr dqCt dqR dqL dqSpk
        dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev chIdOwn
        chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  have hbase := bug33_decrypt_prekey_ok m F K pops sops hops abortPre sretPtr
    ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr dqCt
    dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hpl hndef_mc hctx hrt hm hrts hchain hp hs hdom heval hphys hslots hstack
    hevict hcommit hmlkem
  refine AbiCallOk.conseq (by dsimp only [handshakeDecryptPrekeySpec]; exact Nat.le_refl _)
    (fun _ => ?_) (fun _ _ => by dsimp only [handshakeDecryptPrekeySpec]; exact Entails.rfl) hbase
  dsimp only [handshakeDecryptPrekeySpec]
  refine pure_sepConj_elim_left fun h => ?_
  have hdom' : bug33DecPrekeyDom F K pops sops entries pm rName rDev lName lDev
      chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape := by
    rw [← hdom]; exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnp : (hops.decPrekeyEval entries pm rName rDev lName lDev chIdOwn chIdPeers
      chSpk chKpkOt chKpkLr chOpk chSess tape).isPanic = false := by
    rw [heval]; exact bug33DecPrekeyEval_isPanic_false hdom'
  simp only [hnp, Bool.false_eq_true, ↓reduceIte] at h ⊢
  exact pure_sepConj_intro_left h Entails.rfl

/-! ## 2. `Natural/Bug33` Pure + Domain Evaluation Bridge -/

private theorem bug33_pqRatchetState_bounds_bool :
    (match evalBobFast pqxdhAcceptEvalFast ⟨Witnesses.baseKey0⟩
        (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
        (some bobOpkKp0) with
     | .ok sd => decide (1 ≤ sd.pqRatchetState.length ∧ sd.pqRatchetState.length ≤ 262144)
     | .error _ => false) = true := by decide +kernel

/-- `Natural/Bug33`: `cliExecPre` + mutant accepts `cleanMsgOpk0` while leaving
`oneTimePreKeyFile 3#32` non-empty (`≠ some []`). -/
theorem bug33_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0Opk (wirePrekey :: cleanMsgOpk0.bytes) recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps recvCleanOps recvMutStoresSpqrOps
      (bug33DecPrekeyDom realCrypto.F realPqxdhPrims.K recvCleanOps recvMutStoresSpqrOps)
      (bug33DecPrekeyEval realCrypto.F realPqxdhPrims.K recvCleanOps recvMutStoresSpqrOps)
      (hrmStackMax recvCleanOps recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsgOpk0.bytes) ∧
    ∃ out fs,
      cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
        (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsgOpk0.bytes) = .exited 0 out fs ∧
      fs (oneTimePreKeyFile 3#32) ≠ some [] := by
  intro inp fs0 hops
  have hpair := validAddressPair_partyAddress
  have hdom' := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr bobSt0Opk_inSpecDomain
  have hinp_eq : inp = pqRecvInputsFor realPEParams (partyAddress .A) (partyAddress .B)
      bobSt0Opk (wirePrekey :: cleanMsgOpk0.bytes) recvCoins0 :=
    (pqRecvInputsFor_partyAddress realPEParams bobSt0Opk (wirePrekey :: cleanMsgOpk0.bytes) recvCoins0).symm
  have hlaws := cliProtocolFullLawsFor_holds
  obtain ⟨hmv4, hreg_eq, hopk_eq, hspk_eq, hkyb_eq, hbk_eq, hik_eq, _⟩ := pkToE?_inv cleanPksmOpk0_meta.1
  obtain ⟨hpm_ser, _, _, _, _, _, _, _⟩ := pksmParse_bounds cleanPksmOpk0_eq
  obtain ⟨bobSd0, bobSd, hbob_sd0, hmk_bobSd, hbob_parts, hlik, hrik, hsc, hpp, hpkp, hspqr_b, hbob_fast⟩ :=
    bobSd_of_spqrBool pqxdhAcceptEvalFast_eq (fun _ _ _ _ _ _ _ _ _ _ h => pqxdhAcceptEval_lengths h)
      ⟨Witnesses.baseKey0⟩
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
      (some bobOpkKp0) cleanPksmOpk0.message.pqRatchet cleanMsgOpk0_spqrRecvNoHdrDom_bool
  have hpq_bnd : 1 ≤ bobSd.pqRatchetState.length ∧ bobSd.pqRatchetState.length ≤ 262144 := by
    have hb := bug33_pqRatchetState_bounds_bool; rw [hbob_fast] at hb; exact of_decide_eq_true hb
  have hfresh : Bug33FreshBobSd bobSd cleanPksmOpk0.message.messageVersion := by
    rw [cleanPksmOpk0_meta.2.1]; rcases hbob_parts.1 with ⟨hl1, hl2, hl3, hl4, _⟩
    rcases hsc with ⟨sc, hsc1, hsc2, hsc3, hsc4, hsc5⟩
    exact ⟨⟨sc, hsc1, by omega, by omega, fun ck hck => by have := hsc4 ck hck; omega, hsc5⟩,
      hbob_parts.2.2.2, hpp, hpkp, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, hpq_bnd.1, hpq_bnd.2, by rw [hbob_parts.2.2.1]; decide⟩
  have htry_fast : hrmIsOk (evalTryDecryptHsFast createChainEvalFast RatchetState.consumeMessageKey
      bobSd cleanPksmOpk0.message .preKey partyAddrsAB false (keyToBytes32 recvCoins0)) = true := by
    have h2 := bug33TryFast_isOk; unfold bug33TryFast at h2; rw [hbob_fast] at h2; exact h2
  obtain ⟨pt, sd'', htry_eq⟩ := tryDecryptHs_ok_of_fast (pops := recvCleanOps) {}
    createChainEvalFast_eq rfl hlik hrik htry_fast
  have hready := sessionTargetReady_and_post_of_parts_noExcuse (pops := recvCleanOps)
    (pm := cleanPksmOpk0) bobSd recvCoins0 hbob_parts.1 cleanPksmOpk0_meta.2.2 cleanPksmOpk0_eq {}
    (trExtract_inv_of_bobParts (pops := recvCleanOps) rfl hbob_parts.2.1 hbob_parts.2.2.2)
    (spqrRecvNoHdrDom_of_pops recvCleanOps rfl rfl hspqr_b)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
    (fun pt' sd' h => sessionDataBounded_of_parts
      (sessionDataParts_hsTryDecrypt (pops := recvCleanOps) hbob_parts.1
        (let hi := trExtract_inv_of_bobParts (pops := recvCleanOps) rfl hbob_parts.2.1 hbob_parts.2.2.2
         fun s tr htr => ⟨(hi s tr htr).1, (hi s tr htr).2.1⟩)
        (fun tr' => applyTrProto_trSessionAfter_of (pops := recvCleanOps) rfl tr' bobSd) rfl h rfl))
  have hser_bnd := hlaws.sessSerBounded_of_bounded [] sd'' (Nat.zero_le _) nofun (hready.2 pt sd'' htry_eq)
  set serBs := encodeRecordStructure [] (some sd'')
  have hser_eq : sessEnc [] (some sd'') = some serBs := rfl
  have hser_le : serBs.length ≤ FS_SAFE_MAX_FILESIZE := Nat.le_trans hser_bnd.2.2.2.1 (by decide)
  obtain ⟨hfs_own, hfs_idKp, hfs_reg, hfs_peer0, hfs_spk, hfs_kpk, hds_sess⟩ :=
    pqRecv_bobFs_basic (st := bobSt0Opk) rfl rfl bobSt0Opk_inSpecDomain rfl rfl rfl
      cleanMsgOpk0.bytes recvCoins0
  have hfs_peer : evalPeerIdentity fs0.entries [] aliceAddrName = some none := hfs_peer0
  obtain ⟨hdvr_addr, hdvr_s, hdvr_p, hdvr_id, hdvr_reg, hdvr_spk, hdvr_opk, hdvr_kpk⟩ :=
    pqRecv_bobFs_valid (st := bobSt0Opk) rfl bobSt0Opk_inSpecDomain cleanMsgOpk0.bytes recvCoins0
  have hst_ev := storesEval_pqInputsFor hpair hdom' (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 recvCoins0) (stdin := wirePrekey :: cleanMsgOpk0.bytes)
    nil_dirs_bundle bundleFlat_nil
  have hload := evalLoadSession_pqInputsFor hlaws hpair hdom' (cmd := .recv (partyAddress .A))
    (coins := keyToBytes32 recvCoins0) (stdin := wirePrekey :: cleanMsgOpk0.bytes)
    nil_dirs_bundle bundleFlat_nil
  have hload_none : evalLoadSession recvMutStoresSpqrOps.sessDec fs0.entries []
      aliceAddrName aliceAddrDev = some none := by
    change evalLoadSession cliStoresSpqrOps.sessDec _ [] _ _ = _
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
    simpa [addrOfParty, aliceAddrName, aliceAddrDev, bobSt0Opk, bobSt0] using hload
  have hfs_opk : evalGetPreKey fs0.entries [] 3#32 =
      some ⟨⟨3#32, djbKey (keyPairOf realCrypto opk3Priv).publicKey.bytes, opk3Priv.toList⟩⟩ := by
    dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
    simpa [addrOfParty, bobSt0Opk, bobSt0, show realPEParams.C = realCrypto from rfl] using
      hst_ev.2.2.2.2.2.1 3#32
  have hk_mark := pqRecv_markKyberUsed_ok (st := bobSt0Opk) rfl bobSt0Opk_inSpecDomain rfl rfl
    cleanMsgOpk0.bytes recvCoins0 cleanPksmOpk0.baseKey (by decide) (by decide)
    (by simp [baseKeysBytes, hasChunk37])
  simp only [baseKeysBytes, List.map_nil, List.flatten_nil, List.nil_append] at hk_mark
  have hbob_eval_ok : recvCleanOps.bobEval bobIk0 bobIdSk0 bobSpkKp0 cleanPksmOpk0.identityKey
      cleanPksmOpk0.baseKey kpk9.pub.toList kpk9.sec.toList (8#8 :: cleanMsgOpk0.kyberCt.toList)
      (some bobOpkKp0) (isSameAccountBool bobIk0 bobAddrName cleanPksmOpk0.identityKey aliceAddrName)
      bobSpkKp0 = .ok bobSd0 := by
    rw [hik_eq, hbk_eq]
    have hsf : isSameAccountBool bobIk0 bobAddrName aliceIk0 aliceAddrName = false :=
      isSameAccountBool_validPair hpair .B bobIk0 aliceIk0
    change recvCleanOps.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨Witnesses.baseKey0⟩
      kpk9.pub.toList kpk9.sec.toList
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
      (some bobOpkKp0) (isSameAccountBool bobIk0 bobAddrName aliceIk0 aliceAddrName) bobSpkKp0 = _
    rw [hsf]; exact hbob_sd0
  have hdom_bug33 : bug33DecPrekeyDom realCrypto.F realPqxdhPrims.K recvCleanOps
      recvMutStoresSpqrOps fs0.entries cleanPksmOpk0 aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 recvCoins0) :=
    ⟨by decide, by rw [hpm_ser]; omega, by decide, by decide, by decide, by decide,
      hdvr_s, hds_sess, hload_none, hdvr_p, ⟨none, hfs_peer, rfl⟩,
      hlaws.promoteMatchingBounded_nil none hlaws.archiveCurrBounded_none,
      hlaws.promoteMatch_none cleanPksmOpk0.messageVersion.toNat cleanPksmOpk0.baseKey.serialize,
      by rw [hmv4]; decide,
      ⟨9#32, 8#8 :: cleanMsgOpk0.kyberCt.toList⟩, 3#32,
      ⟨7#32, djbKey (keyPairOf realCrypto spk7Priv).publicKey.bytes, spk7Priv.toList, spk7Sig.toList, 0#64⟩,
      bobSpkKp0,
      ⟨9#32, kyberKey kpk9.pub, 0x08#8 :: kpk9.sec.toList, kpk9.sig.toList, kpk9.timestamp⟩,
      kpk9.pub.toList, kpk9.sec.toList,
      ⟨⟨3#32, djbKey (keyPairOf realCrypto opk3Priv).publicKey.bytes, opk3Priv.toList⟩⟩,
      bobOpkKp0, bobIk0, bobIdSk0, bobSd0, 2222#32, pt, sd'', [],
      [(decimalBytes 9 ++ baseKeysSuffixBytes, leBytes32 7#32 ++ cleanPksmOpk0.baseKey.serialize)],
      serBs, hkyb_eq, hopk_eq, by rw [hspk_eq]; exact (hdvr_spk 7#32).1,
      by rw [hspk_eq]; exact (hdvr_spk 7#32).2, by rw [hspk_eq]; exact hfs_spk,
      by rw [curveKeyPairDecode_keyPairOf, keyPairOf_spk7Priv],
      (hdvr_kpk 9#32).1, (hdvr_kpk 9#32).2.2.1, (hdvr_kpk 9#32).2.1, (hdvr_kpk 9#32).2.2.2.1,
      hfs_kpk, kemKeyPairOpt_kyberKey _ _, hdvr_opk 3#32, hfs_opk,
      by rw [curveKeyPairDecode_keyPairOf, keyPairOf_opk3Priv],
      hdvr_id, hfs_idKp, kyber1024DecapsTerminates_compSk, trivial, hbob_eval_ok,
      hlaws.archiveCurrBounded_none, hlaws.promotePrev_nil_none, hdvr_reg, hfs_reg,
      by rw [hreg_eq]; change Bug33FreshBobSd (mkBobSd bobSd0) _; rw [hmk_bobSd]; exact hfresh,
      by rw [hreg_eq]; change TryDecryptWithStateBounded _ _ _ (mkBobSd bobSd0) _ _ _ _
         rw [hmk_bobSd]; exact hready.1.2.2.2.2.1,
      trivial, trivial,
      by rw [hreg_eq]; change evalTryDecryptWithState _ _ _ (mkBobSd bobSd0) _ _ _ _ _ _ _ = _
         rw [hmk_bobSd]; exact htry_eq,
      (hdvr_kpk 9#32).2.2.2.2, by rw [hspk_eq]; exact hk_mark, hser_bnd, hser_eq⟩
  have heval_bug33 : bug33DecPrekeyEval realCrypto.F realPqxdhPrims.K recvCleanOps
      recvMutStoresSpqrOps fs0.entries cleanPksmOpk0 aliceAddrName aliceAddrDev
      bobAddrName bobAddrDev [] [] [] [] [] [] [] (keyToBytes32 recvCoins0) =
      .ok (pt, [], [(aliceAddrName, aliceIk0.publicKey.serialize)], [],
        [(decimalBytes 9 ++ baseKeysSuffixBytes, leBytes32 7#32 ++ cleanPksmOpk0.baseKey.serialize)],
        [], [(addressTextBytes aliceAddrName aliceAddrDev, serBs)]) := by
    have hv3_f : (cleanPksmOpk0.messageVersion == 3#8) = false := by rw [hmv4]; decide
    have hver_f : ((if bobSd.sessionVersion == 0#32 then 2#32 else bobSd.sessionVersion) !=
        cleanPksmOpk0.message.messageVersion.zeroExtend 32) = false := by
      rw [hbob_parts.2.2.1, cleanPksmOpk0_meta.2.1]; decide
    unfold bug33DecPrekeyEval handshakeProcessPrekeyEval
    rw [hload_none, hfs_peer]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [show recvCleanOps.promoteMatch = cliProtocolOps.promoteMatch from rfl, hlaws.promoteMatch_none]
    dsimp only; rw [hv3_f]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hspk_eq, show cleanMsgOpk0.spkId = 7#32 from rfl, hfs_spk]; dsimp only
    rw [curveKeyPairDecode_keyPairOf, keyPairOf_spk7Priv]; dsimp only
    rw [hkyb_eq]; dsimp only; rw [show cleanMsgOpk0.kpkId = 9#32 from rfl, hfs_kpk]; dsimp only
    rw [kemKeyPairOpt_kyberKey]; dsimp only; rw [hopk_eq, show cleanMsgOpk0.opkId = some 3#32 from rfl]
    dsimp only; rw [hfs_opk]; dsimp only; rw [curveKeyPairDecode_keyPairOf, keyPairOf_opk3Priv]
    simp only [Except.toOption, Option.map]; rw [hfs_idKp]; dsimp only; rw [hbob_eval_ok]; dsimp only
    rw [hfs_reg, hreg_eq, show recvCleanOps.promotePrev = cliProtocolOps.promotePrev from rfl,
      hlaws.promotePrev_nil_none]; dsimp only
    have hmk_ver : bobSd0.sessionVersion = bobSd.sessionVersion := by rw [← hmk_bobSd]; rfl
    rw [hmk_ver, hver_f]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hmk_ver]
    change (match evalTryDecryptWithState realCrypto.F realPqxdhPrims.K recvCleanOps (mkBobSd bobSd0)
        cleanPksmOpk0.message .preKey aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) (keyToBytes32 recvCoins0) with
      | .ok (pt, sd'') =>
        if (evalMarkKyberUsed fs0.entries [] [] 9#32 7#32 cleanPksmOpk0.baseKey).1 = true then
          match recvMutStoresSpqrOps.sessEnc [] (some sd'') with
          | some serBs => HrmEval.ok (pt, [], dirUpsert [] aliceAddrName cleanPksmOpk0.identityKey.publicKey.serialize,
              (evalMarkKyberUsed fs0.entries [] [] 9#32 7#32 cleanPksmOpk0.baseKey).2.1,
              (evalMarkKyberUsed fs0.entries [] [] 9#32 7#32 cleanPksmOpk0.baseKey).2.2, [],
              dirUpsert [] (addressTextBytes aliceAddrName aliceAddrDev) serBs)
          | none => .err
        else .err
      | .err => .err | .panic => .panic) = _
    rw [hmk_bobSd, htry_eq]; dsimp only; rw [hk_mark]; simp only [↓reduceIte]
    rw [show recvMutStoresSpqrOps.sessEnc = sessEnc from rfl, hser_eq, hik_eq]; rfl
  let mNoOpk : PreKeyMessageFields := { cleanMsgOpk0 with opkId := none }
  have hmk_kyb : markKyberUsed bobSt0Opk mNoOpk =
      some { bobSt0Opk with kyberLastResort := [(9#32, kpk9, [(7#32, Witnesses.baseKey0)])] } := by
    unfold markKyberUsed
    simp only [bobSt0Opk, bobSt0, mNoOpk, cleanMsgOpk0, cleanMsg0, List.lookup,
      beq_self_eq_true, List.not_mem_nil, or_false, fileCapBytes, List.length_nil, Nat.mul_zero]
    have hcap : ¬ (0 > 2 ^ 21) := by decide
    simp only [hcap, ↓reduceIte, List.map_cons, List.map_nil, List.nil_append]
  have hkyb_ch := kyberCommitChannel_kpk9 (st := bobSt0Opk) (m := mNoOpk) (bk := cleanPksmOpk0.baseKey)
    rfl rfl rfl rfl hbk_eq
  have hcom := commit_prekey_recv_fsView_for (W := realPEParams)
    (aA := partyAddress .A) (aB := partyAddress .B) (st := bobSt0Opk)
    (coins := keyToBytes32 recvCoins0) (stdin := wirePrekey :: cleanMsgOpk0.bytes)
    (m := mNoOpk) (idA := aliceIk0) (x' := responderRecordExtras bobSt0Opk.me mNoOpk)
    (g' := ⟨.B, SessionState.new 4#8 bobIk0 aliceIk0 0#256 [], 1, [1]⟩)
    (serBs := serBs) hpair hdom' hmk_kyb hkyb_ch (fun _ h => by cases h) hser_le
  obtain ⟨hpre, hev⟩ := cliExec_recv_prekey_ok (hops := hops) (fs0 := fs0) cleanPksmOpk0_meta.2.2
    cleanPksmOpk0_eq hfs_own hdvr_addr hdom_bug33 heval_bug33
    (by dsimp only [fs0]; rw [hinp_eq]; unfold pqRecvInputsFor
        rw [show addrOfParty (partyAddress .A) (partyAddress .B) bobSt0Opk.party.other = partyAddress .A from rfl]
        have h1 := hcom.1
        rw [show addrOfParty (partyAddress .A) (partyAddress .B) bobSt0Opk.party.other = partyAddress .A from rfl,
          show bytesOfString (partyAddress .A).name = aliceAddrName from rfl,
          show BitVec.ofNat 8 (partyAddress .A).device = aliceAddrDev from rfl] at h1
        exact h1)
  refine ⟨hpre, pt, _, hev, ?_⟩
  have hq_ne : normalizePath (oneTimePreKeyFile 3#32) ≠ normalizePath (sessionFile (partyAddress .A)) := by
    rw [FsEquiv.norm_oneTimePreKeyFile, FsEquiv.norm_sessionFile]; intro h; simp at h
  have h_enc_eq (st : PqParty) : encodeDirFor realPEParams (partyAddress .A) (partyAddress .B) st =
      encodeDir realPEParams st := by
    unfold encodeDirFor encodeDir; cases st.party <;> rfl
  let stNew : PqParty :=
    { removeOpk { bobSt0Opk with kyberLastResort := [(9#32, kpk9, [(7#32, Witnesses.baseKey0)])] } mNoOpk with
      peerId := some aliceIk0
      session := some (responderRecordExtras bobSt0Opk.me mNoOpk,
        ⟨.B, SessionState.new 4#8 bobIk0 aliceIk0 0#256 [], 1, [1]⟩) }
  let stCommit : StoresState :=
    { identityOwn := [], identityPeers := [(aliceAddrName, aliceIk0.publicKey.serialize)],
      kyberOneTime := [],
      kyberLastResort := [(decimalBytes 9 ++ baseKeysSuffixBytes,
        leBytes32 7#32 ++ cleanPksmOpk0.baseKey.serialize)],
      oneTime := [], sessions := [(addressTextBytes aliceAddrName aliceAddrDev, serBs)] }
  have hfs_eq : fsView ({ fs0 with entries := commitStoresEntries fs0.entries stCommit })
        (oneTimePreKeyFile 3#32) =
      filesOf ((pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) bobSt0Opk
        (.recv (partyAddress .A)) [] (keyToBytes32 recvCoins0)
        (wirePrekey :: cleanMsgOpk0.bytes)).files ++ encodeDir realPEParams stNew)
        (oneTimePreKeyFile 3#32) := by
    dsimp only [fs0, stCommit]; rw [hinp_eq]; unfold pqRecvInputsFor
    rw [show addrOfParty (partyAddress .A) (partyAddress .B) bobSt0Opk.party.other = partyAddress .A from rfl]
    have hfv := hcom.2.2.1 (oneTimePreKeyFile 3#32) hq_ne
    rw [show addrOfParty (partyAddress .A) (partyAddress .B) bobSt0Opk.party.other = partyAddress .A from rfl,
      show bytesOfString (partyAddress .A).name = aliceAddrName from rfl,
      show BitVec.ofNat 8 (partyAddress .A).device = aliceAddrDev from rfl, h_enc_eq] at hfv
    exact hfv
  rw [hfs_eq]
  have hkeys1 : ∀ f ∈ (pqInputsFor realPEParams (partyAddress .A) (partyAddress .B) bobSt0Opk
      (.recv (partyAddress .A)) [] (keyToBytes32 recvCoins0)
      (wirePrekey :: cleanMsgOpk0.bytes)).files,
      FsEquiv.isCliFsKeyBool (normalizePath f.1) = true := by
    intro f hf; unfold pqInputsFor at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | rfl
    · rw [h_enc_eq] at hf; exact (FsEquiv.encodeDir_keys_valid realPEParams bobSt0Opk f hf).1
    · decide
  have hkeys2 : ∀ f ∈ encodeDir realPEParams stNew, FsEquiv.isCliFsKeyBool (normalizePath f.1) = true :=
    fun f hf => (FsEquiv.encodeDir_keys_valid realPEParams stNew f hf).1
  have hkeyOpk : FsEquiv.isCliFsKeyBool (normalizePath (oneTimePreKeyFile 3#32)) = true := by
    rw [FsEquiv.norm_oneTimePreKeyFile]; rfl
  rw [FsEquiv.filesOf_append_cliKeys hkeys1 hkeys2, FsEquiv.filesOf_eq_filesLookup hkeys2 hkeyOpk]
  have hlu : FsEquiv.filesLookup (encodeDir realPEParams stNew) (normalizePath (oneTimePreKeyFile 3#32)) =
      some (oneTimeRecordBytes realCrypto 3#32 opk3Priv) := by
    have hot : stNew.oneTime = [(3#32, some opk3Priv)] := rfl
    have hkt : stNew.kyberOneTime = [] := rfl
    have hklr : stNew.kyberLastResort = [(9#32, kpk9, [(7#32, Witnesses.baseKey0)])] := rfl
    unfold encodeDir; rw [hot, hkt, hklr]
    simp only [List.map_nil, List.append_nil, FsEquiv.filesLookup_append]
    have h1 : (normalizePath (baseKeysFile 9#32) == normalizePath (oneTimePreKeyFile 3#32)) = false := by
      rw [FsEquiv.norm_baseKeysFile, FsEquiv.norm_oneTimePreKeyFile]; rfl
    have h2 : (normalizePath (lastResortKyberPreKeyFile 9#32) == normalizePath (oneTimePreKeyFile 3#32)) = false := by
      rw [FsEquiv.norm_lastResortKyberPreKeyFile, FsEquiv.norm_oneTimePreKeyFile]; rfl
    simp [FsEquiv.filesLookup, h1, h2, show realPEParams.C = realCrypto from rfl]
  rw [hlu]; intro heq; injection heq with hnil
  have hne : oneTimeRecordBytes realCrypto 3#32 opk3Priv ≠ [] := by
    unfold oneTimeRecordBytes CryptoVerification.RecordCodecs.PreKeyRecordStructure.encode
    rw [show CryptoVerification.RecordCodecs.encodeProto3Uint32Field 1 3#32 = [8#8, 3#8] by decide]
    simp
  exact hne hnil

/-! ## 3. `Natural/Bug22` Pure + Domain Evaluation Bridge -/

private theorem cleanPksm0_counter_zero : cleanPksm0.message.counter = 0#32 := by decide +kernel

private theorem bug22_cmk_dom_of_step {rs rs1 : RatchetState} {theirEk : PublicKey}
    {tape : List (BitVec 8)} {ck : ChainKey}
    (hstep : evalDhRatchetStep recvBug22Ops rs theirEk tape = some (rs1, ck)) :
    bug22ConsumeMkDom theirEk ck 0#32 .preKey rs1 := by
  unfold evalDhRatchetStep at hstep
  simp only [show recvBug22Ops.dhRatchetEvict = true from rfl, ↓reduceIte] at hstep
  cases hsc : rs.senderChain with
  | none => rw [hsc] at hstep; cases hstep
  | some oldSc =>
    rw [hsc] at hstep; dsimp only at hstep
    cases hc1 : recvBug22Ops.createChainEval (keyToBytes32 rs.rootKey) theirEk
        oldSc.ratchetKey.privateKey with
    | error _ => rw [hc1] at hstep; cases hstep
    | ok v1 =>
      rcases v1 with ⟨rk1Bs, recvCk⟩
      rw [hc1] at hstep; dsimp only at hstep; rw [dite_eq_iff] at hstep
      rcases hstep with ⟨_, hstep⟩ | ⟨_, hstep⟩
      · cases hc2 : recvBug22Ops.createChainEval rk1Bs theirEk _ with
        | error _ => rw [hc2] at hstep; cases hstep
        | ok v2 =>
          rcases v2 with ⟨rk2Bs, sendCk⟩
          rw [hc2] at hstep; dsimp only at hstep
          injection hstep with h'; rcases Prod.mk.inj h' with ⟨hrs1, hck⟩
          have hck_idx : recvCk.index = 0#32 := by
            change LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval
              realCrypto.F _ _ _ = .ok (rk1Bs, recvCk) at hc1
            unfold LibsignalBinary.Proofs.Protocol.RatchetKeys1.createChainEval at hc1
            dsimp only at hc1; split_ifs at hc1
            injection hc1 with h1; rw [← (Prod.mk.inj h1).2]
          refine ⟨by rw [← hck, hck_idx], ?_⟩; rw [← hrs1]
          let rcNew : ReceiverChain :=
            { senderRatchetKey := theirEk, chainKey := recvCk, messageKeys := [] }
          let L := rs.receiverChains ++ [rcNew]
          have hne : L ≠ [] := by simp [L]
          have hmem_drop : L.getLast hne ∈ L.drop (L.length - 5) := by
            rw [List.getLast_eq_getElem]
            have hlt : L.length - 1 - (L.length - 5) < (L.drop (L.length - 5)).length := by
              have := List.length_pos_of_ne_nil hne; simp only [List.length_drop]; omega
            have hget : (L.drop (L.length - 5))[L.length - 1 - (L.length - 5)]'hlt =
                L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) := by
              rw [List.getElem_drop]; congr 1; omega
            rw [← hget]; exact List.getElem_mem hlt
          dsimp only
          cases hf : (L.drop (L.length - 5)).findIdx? (fun c => c.senderRatchetKey == theirEk) with
          | some idx => exact ⟨idx, rfl⟩
          | none =>
            have hnone := List.findIdx?_eq_none_iff.mp hf (L.getLast hne) hmem_drop
            simp [L, rcNew] at hnone
      · cases hstep

/-- `Natural/Bug22`: `cliExecPre` + mutant accepts `cleanMsg0` with a session
file differing from clean `pqRecvPrekeyModel`'s session file. -/
theorem bug22_prekey_bridge :
    let inp := pqRecvInputs realPEParams bobSt0 (wirePrekey :: cleanMsg0.bytes) recvCoins0
    let fs0 := initFsState (cliProcessInputs inp)
    let hops := recvPrekeyOnlyHrmOps recvBug22Ops recvMutStoresSpqrOps
      (handshakeDecPrekeyDom realCrypto.F realPqxdhPrims.K recvBug22Ops recvMutStoresSpqrOps)
      (handshakeDecPrekeyEval realCrypto.F realPqxdhPrims.K recvBug22Ops recvMutStoresSpqrOps)
      (hrmStackMax recvBug22Ops recvMutStoresSpqrOps)
    cliExecPre (cliRunDom hops) (cliRunEval hops) (.recv (partyAddress .A))
      fs0.entries (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsg0.bytes) ∧
    ∃ out fs,
      cliExecEval (cliRunEval hops) (.recv (partyAddress .A)) fs0
        (keyToBytes32 recvCoins0) (wirePrekey :: cleanMsg0.bytes) = .exited 0 out fs ∧
      fs (sessionFile (partyAddress .A)) ≠
        some (encodeRecordUnderExtras
          (fun _ => (optOptGet _ clean_cleanMsg0_isSome).1)
          (optOptGet _ clean_cleanMsg0_isSome).2.1) := by
  obtain ⟨bobSd0, bobSd, hbob_sd0, hmk_bobSd, hbob_parts, hlik, hrik, _, _, _, hspqr_b, hbob_fast⟩ :=
    bobSd_of_spqrBool pqxdhAcceptEvalFast_eq (fun _ _ _ _ _ _ _ _ _ _ h => pqxdhAcceptEval_lengths h)
      ⟨Witnesses.baseKey0⟩
      (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
      none cleanPksm0.message.pqRatchet cleanMsg0_spqrRecvNoHdrDom_bool
  have htry_ok : ∃ pt sd'' serBs,
      evalTryDecryptWithState realCrypto.F realPqxdhPrims.K recvBug22Ops bobSd cleanPksm0.message
        .preKey aliceAddrName (aliceAddrDev.zeroExtend 32) bobAddrName
        (bobAddrDev.zeroExtend 32) (keyToBytes32 recvCoins0) = .ok (pt, sd'') ∧
      sessEnc [] (some sd'') = some serBs ∧ bug22SessBytesFast = some serBs := by
    have h1 := evalTryDecryptHsFast_eq (pops := recvBug22Ops) rfl rfl createChainEvalFast_eq
      rfl rfl rfl rfl bobSd cleanPksm0.message .preKey aliceAddrName (aliceAddrDev.zeroExtend 32)
      bobAddrName (bobAddrDev.zeroExtend 32) abSendAddrs_eq_partyAddrsAB
      (evalIsSelfSend_false_of_iks hlik hrik) (keyToBytes32 recvCoins0)
    have h2 := bug22SessBytesFast_isSome
    have hfast : bug22SessBytesFast =
        match evalTryDecryptHsFast createChainEvalFast
            BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk.bug22ConsumeMkEval
            bobSd cleanPksm0.message .preKey partyAddrsAB false (keyToBytes32 recvCoins0) with
        | .ok (_, sdMut) => sessEnc [] (some sdMut)
        | _ => none := by unfold bug22SessBytesFast; rw [hbob_fast]; rfl
    rw [hfast] at h2; rw [← h1]
    rw [show recvBug22Ops.consumeMkEval =
      BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk.bug22ConsumeMkEval from rfl]
    cases hres : evalTryDecryptHsFast createChainEvalFast
        BugInjection.Proofs.Computational.Tier1a.Bug22ConsumeMk.bug22ConsumeMkEval
        bobSd cleanPksm0.message .preKey partyAddrsAB false (keyToBytes32 recvCoins0) with
    | err => rw [hres] at h2; cases h2
    | panic => rw [hres] at h2; cases h2
    | ok v =>
      rw [hres] at h2 hfast; dsimp only at h2 hfast
      cases hs : sessEnc [] (some v.2) with
      | none => rw [hs] at h2; cases h2
      | some serBs => rw [hs] at hfast; exact ⟨v.1, v.2, serBs, rfl, hs, hfast⟩
  obtain ⟨pt, sd'', serBs, htry_eq, hser_eq, hfast_eq⟩ := htry_ok
  have hbob_eq : (recvBug22Ops.bobEval bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨cleanMsg0.baseKey⟩
      kpk9.pub.toList kpk9.sec.toList (8#8 :: cleanMsg0.kyberCt.toList)
      (cleanMsg0.opkId.map fun _ => bobOpkKp0) false bobSpkKp0).map mkBobSd = .ok bobSd := by
    change (pqxdhBobEvalOf
      (LibsignalBinary.Proofs.Protocol.Pqxdh1a.pqxdhAcceptEval realCrypto.F kyber1024Decaps)
      cliSpqrInitB2A bobIk0 bobIdSk0 bobSpkKp0 aliceIk0 ⟨Witnesses.baseKey0⟩ kpk9.pub.toList
      kpk9.sec.toList (8#8 :: Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits.compKyberCt0)
      none false bobSpkKp0).map mkBobSd = .ok bobSd
    rw [hbob_sd0]; simp only [Except.map, hmk_bobSd]
  have hcmk_hit : ∀ selfS tr, recvBug22Ops.trExtract bobSd selfS = .ok tr →
      ∀ ck mt, (tr.ratchet.findReceiverChainKey cleanPksm0.message.senderRatchetKey).toOption =
          some (some ck) →
        recvBug22Ops.consumeMkDom cleanPksm0.message.senderRatchetKey ck
          cleanPksm0.message.counter mt tr.ratchet := by
    intro selfS tr htr ck _ hhit
    have hrcs : tr.ratchet.receiverChains = [] := by
      have h := trExtract_rcs_eq htr; rw [hbob_parts.2.2.2] at h; exact h
    unfold RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex at hhit
    simp [hrcs, Except.toOption] at hhit
  have hcmk_step : ∀ selfS tr, recvBug22Ops.trExtract bobSd selfS = .ok tr →
      (tr.ratchet.findReceiverChainKey cleanPksm0.message.senderRatchetKey).toOption = some none →
      ∀ rs1 ck mt, evalDhRatchetStep recvBug22Ops tr.ratchet cleanPksm0.message.senderRatchetKey
          (keyToBytes32 recvCoins0) = some (rs1, ck) →
        recvBug22Ops.consumeMkDom cleanPksm0.message.senderRatchetKey ck
          cleanPksm0.message.counter mt rs1 :=
    fun _ _ _ _ _ _ _ hstep => cleanPksm0_counter_zero ▸ bug22_cmk_dom_of_step hstep
  obtain ⟨hpre, heval⟩ := cliExec_freshBob_prekey_bridge (pops := recvBug22Ops) (st := bobSt0)
    { hdom := bobSt0_inSpecDomain } recvCoins0 cleanPksm0_meta.2.2 cleanPksm0_eq
    cleanPksm0_meta.1 rfl rfl rfl rfl cleanPksm0_meta.2.1 (fun _ h => by cases h) {} trivial
    hbob_eq hbob_parts (spqrRecvNoHdrDom_of_pops recvBug22Ops rfl rfl hspqr_b) hcmk_hit hcmk_step
    (fun pt' sd' h => sessionDataBounded_of_parts
      (sessionDataParts_hsTryDecrypt_bug22 (pops := recvBug22Ops) hbob_parts.1
        (let h0 := trExtract_inv_of_bobParts (pops := recvBug22Ops) rfl hbob_parts.2.1 hbob_parts.2.2.2
         fun s tr htr => ⟨(h0 s tr htr).1, (h0 s tr htr).2.1⟩)
        (fun tr' => applyTrProto_trSessionAfter_of (pops := recvBug22Ops) rfl tr' bobSd) rfl
        (fun s tr htr => ⟨fun ck hh => hcmk_hit s tr htr ck .preKey hh,
          fun hn rs1 ck hs => hcmk_step s tr htr hn rs1 ck .preKey hs⟩)
        h rfl))
  rw [htry_eq] at heval
  obtain ⟨serBs', hser_eq', hres, hfs_sess⟩ := heval
  have hser_same := Option.some.inj (hser_eq'.symm.trans hser_eq); subst hser_same
  refine ⟨hpre, pt, _, hres, ?_⟩
  rw [hfs_sess]; have hne := bug22SessBytesFast_ne_clean; rw [hfast_eq] at hne
  intro heq; rw [heq] at hne; simp at hne

end BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf2

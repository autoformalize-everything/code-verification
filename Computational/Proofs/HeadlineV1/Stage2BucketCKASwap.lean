/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperCKA -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.SendShortC -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim
import Computational.Proofs.SessionCostedFig8.DFFsAtomicBSwapPaper
import Computational.Proofs.CryptoGames.CKA.DHProof
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgeBucketSimEval
import Computational.Proofs.SessionCostedFig8.BucketCKAEval
import Computational.Proofs.SessionCostedFig8.BucketCKASwap
import Computational.Proofs.Fig8SchemeBridge
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedFig8.QuerySubsumes

set_option autoImplicit false

open scoped BigOperators ENNReal MeasureTheory
open OracleSpec OracleComp
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open Computational.Proofs.ReductionDsl.Fig8Atomic (
  dhSchemeFb aeadAtomic atomicShortPubB fsAtomicB fsAtomicB_send_eq fsAtomicB_receive_eq RSReachB)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (CoinSimEquiv ckaAdvantage_congr prngAdvantage_congr)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesEval (
  compileCkaDFAtomic_coinSimEquiv fsAtomicB_receive_rsReach hooksCKA_vrInv_fsAtomicB)
open Computational.Proofs.SessionCostedFig8.FsAtomicBSwap (
  HooksLocalFsAgree hooksCKA_vrInv_lFS vRecv_localFs_eq vSend_localFs_eq)
open CryptoGames (CKAScheme FSAEADScheme PRFPRNG Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun ckaIface ckaOps ckaSchemeOps dhScheme)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet (rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart lAead lChainPRG lFS lPubOf)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (Config Record ite_eval letE_eval pair_eval senderOfE_eval validGuessE_eval)
open CryptoGames.SM.Construction (
  CKAState Header Mode PartyState bucketParPaperAuthCfgEC ckaBucketEsTy ckaCommitC_eval ckaEsTy
  ckaFsRecvC ckaFsSendC ckaHsEnc ckaHsTy ckaRevealC_eval ckaStartRecvBucketParPaperAnsE
  ckaStartSendC_eval ckaVpEnc hooksCKA hooksCKABucketParPaperC hooksCKA_startRecv_rs
  inStage2BucketGen initCKA initCKAEStateC_eval initCKARaw initCKARaw_inv initCKARaw_vrInv
  redCKAAuthDFPaperBucketProg redCKAAuthDFPaperBucketProgGen sampleT validGuessBucketParPaperE)
open CryptoGames.SM.Engine (
  ConfigECAgrees Ctx EState Hooks HooksCAgrees HooksVRInv RSReach SMEngineInv SMVRInv TComp VP
  abortE authOut cAuthOKE_eval cGsTy cGsWin coinsE commitE corrEPaperBucket_eq_corrEPaper deliverE
  esAbort esEnc esG eval_bind eval_bind_ret eval_caseOpt eval_ret implEDFPaperBucketRaw_inv
  implEDFPaperBucketRaw_vrInv injectE optNatLit run_liftH_bind simulateQ_implEDFPaperBucket_vr_eq
  vRecv vSend vpTblEnc vpTblTy)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession.Fig8SchemeBridge (
  CkaStateInv OptCKASync OptPartySync badSendMsg_transmit_false ckaBranch_dhSchemeFb_eq ckaFullImpl
  ckaStateInv_init commitE_ckaSync ddhRoleOk_initA ddhRoleOk_initB liftC_corrQuery_support
  optPartySync_of_epoch_eq record_st_eq simulateQ_ckaFullImpl_liftProb vRecv_hooksCKA_pure_eq
  vSend_ckaSync_eq)
open CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF badSendMsgDF)
open ReductionDsl (CostedReduction Env Expr Ops Sig Ty handlerImpl)

namespace Computational.Proofs.HeadlineV1.Stage2BucketCKASwap

public section
local instance {Pt : Type} [Zero Pt] : Inhabited Pt := ⟨0⟩
private abbrev vpEncCKA {KC Γ CCoins T I KR RSt K SS RS M E : Type} :=
  vpTblEnc (KC := KC) (Γ := Γ) (CCoins := CCoins) (T := T) (I := I) (KR := KR) (RSt := RSt) (K := K) (SS :=
    SS) (RS := RS) (M := M) (E := E) (γvT := .opt (.base .γ)) (svT := .base .sig) (ssvT := .base .ss) (rsvT :=
    .base .rs)

private theorem startRecv_hooksCKABucket_df_eq {KC Γ CCoins T I KR Sig K SS RS M E : Type} [DecidableEq T]
    [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
      (Δcka : ℕ) (tL : Option ℕ) (par : Bool)
    (ctx : Ctx (Option Γ) T Sig SS RS M E) (P : Party) (t0 : ℕ) (γ0 : Option Γ) (σ0 : Sig) (tn0 : T) :
    (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket cka prng fs Δcka tL par).startRecv ctx P t0 γ0 σ0 tn0 =
      (hooksCKA cka prng fs Δcka ⟨true, tL,
        if CryptoGames.SM.Construction.DeliverForge.inStage2Bucket Δcka tL par t0 then t0 else t0 +
        1⟩).startRecv ctx P t0 γ0 σ0 tn0 := by
  ext h
  simp only [CryptoGames.SM.Construction.DeliverForge.hooksCKABucket, hooksCKA, StateT.run_bind, StateT.run_get,
    pure_bind]
  cases h.cache t0 with
  | none => cases CryptoGames.SM.Construction.DeliverForge.inStage2Bucket Δcka tL par t0 <;> (simp; try rfl)
  | some p =>
    rcases p with ⟨Tc, _⟩
    by_cases hTc : Tc = tn0
    · simp [hTc]
    · cases CryptoGames.SM.Construction.DeliverForge.inStage2Bucket Δcka tL par t0 <;> (simp [hTc]; try rfl)

private theorem hooksCKABucket_df_vrInv_fsAtomicB {Pt : Type} [DecidableEq Pt] [Zero Pt] (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party →
    IdentityKey) (B0 Δcka : ℕ) (tL : Option ℕ) (par : Bool) :
    HooksVRInv (CryptoGames.SM.Engine.RSReach maxForwardJumps)
      (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket (dhSchemeFb Dh) (rootPRNG C.F encPt)
      (fsAtomicB C ℓ encT idOf B0) Δcka tL par) where
  mono hle hv := hv.mono hle
  startRecv_step ctx P t0 γ0 σ0 tn0 h res hmem γ' σ' rs hEq := by
    rw [startRecv_hooksCKABucket_df_eq] at hmem
    exact (hooksCKA_vrInv_fsAtomicB Dh encPt C ℓ encT idOf B0 Δcka
      _).startRecv_step ctx P t0 γ0 σ0 tn0 h res hmem γ' σ' rs hEq
  fsRecv_step := (hooksCKA_vrInv_fsAtomicB Dh encPt C ℓ encT idOf B0 Δcka ⟨true, tL, 0⟩).fsRecv_step
  commit_vR := (hooksCKA_vrInv_fsAtomicB Dh encPt C ℓ encT idOf B0 Δcka ⟨true, tL, 0⟩).commit_vR

private theorem hooksCKABucket_df_vrInv_lFS {Pt KC Γ CCoins I KR RSt : Type} [DecidableEq Pt] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256)) (C : Crypto) (ℓ : ℕ) (encT : Pt →
      PublicKey) (idOf : Party → IdentityKey) (Δcka : ℕ) (tL : Option ℕ) (par : Bool) :
    HooksVRInv (RSReachB maxForwardJumps)
      (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket cka prng
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka tL par) where
  mono hle hv := hv.mono hle
  startRecv_step ctx P t0 γ0 σ0 tn0 h res hmem γ' σ' rs hEq := by
    rw [startRecv_hooksCKABucket_df_eq] at hmem
    exact (hooksCKA_vrInv_lFS cka prng C ℓ encT idOf Δcka _).startRecv_step ctx P t0 γ0 σ0 tn0 h res hmem γ' σ' rs hEq
  fsRecv_step := (hooksCKA_vrInv_lFS cka prng C ℓ encT idOf Δcka ⟨true, tL, 0⟩).fsRecv_step
  commit_vR := (hooksCKA_vrInv_lFS cka prng C ℓ encT idOf Δcka ⟨true, tL, 0⟩).commit_vR

private theorem redCKAAuthDFPaperBucketProg_eval_atomic {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (encT : Pt →
      PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (qep q : ℕ) (tL : Option ℕ) (par : Bool)
    (A : CryptoGames.SM.Construction.DeliverForge.SchemeAdversaryDF (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt
      (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (ℕ × LibsignalCiphertextWithSalt32))
    (hqA : CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF A q) :
    let B0 := (q + 1) * (maxForwardJumps + 1)
    (redCKAAuthDFPaperBucketProg (q + 1) B0 1 qep maxForwardJumps tL par :
      CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
        (ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
          (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart ×
            Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
            ($ᵗ (BitVec 256))) _ _ .unit .unit .bool .bool).eval (fun _ => A) () =
      CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket (dhSchemeFb Dh) (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT idOf B0) lam 1 qep tL par A := by
  intro B0
  let cka := dhSchemeFb Dh
  let prng := rootPRNG C.F encPt
  let fs := fsAtomicB C ℓ encT idOf B0
  let eqM0 : (LibsignalMsgPublicPart × Plain ℓ) → (LibsignalMsgPublicPart × Plain ℓ) → Bool :=
    @BEq.beq _ instBEqOfDecidableEq
  let eqE0 : (ℕ × LibsignalCiphertextWithSalt32) → (ℕ × LibsignalCiphertextWithSalt32) → Bool :=
    @BEq.beq _ instBEqOfDecidableEq
  let OO0 := ckaOps cka.initA cka.initB cka.send cka.receive prng.init prng.up fs.initSender fs.initReceiver
    fs.send fs.receive (· == ·) (· == ·) eqM0 eqE0 lam (0, default)
  have hA' : A.IsQueryBoundP (ReductionDsl.isGameQuery (G :=
    CryptoGames.SM.Construction.DeliverForge.specDF
    (PartyState (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Header Pt ×
    (ℕ × LibsignalCiphertextWithSalt32)))) q :=
    hqA.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [ReductionDsl.isGameQuery]
  have hVRHk := hooksCKABucket_df_vrInv_fsAtomicB Dh encPt C ℓ encT idOf B0 1 tL par
  have hInitR : ∀ k, RSReach maxForwardJumps 0 (fs.initReceiver k) :=
    CryptoGames.SM.Engine.RSReach.init ((aeadAtomic C ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
    (lChainPRG C.F) maxForwardJumps
  have hValE : ∀ {Γ'} (tE : Expr OO0 Γ' .nat) (ρ : Env Γ'), (validGuessBucketParPaperE (3 + 1) tL par tE).eval ρ =
    inStage2BucketGen (3 + 1) tL par (tE.eval ρ) := fun tE ρ => by
    unfold validGuessBucketParPaperE inStage2BucketGen
    have htL : (optNatLit (O' := OO0) tL).eval ρ = tL := by cases tL <;> rfl
    simp only [ReductionDsl.Expr.eval, validGuessE_eval, senderOfE_eval, htL]
    congr 1
    cases par <;> cases CryptoGames.Party.senderOf (tE.eval ρ) <;> rfl
  have hHk : HooksCAgrees (ckaInitA := cka.initA) (ckaInitB := cka.initB) (ckaSend := cka.send) (ckaReceive :=
    cka.receive) (prngInit := prng.init) (prngUp := prng.up) (fsInitSender := fs.initSender) (fsInitReceiver :=
    fs.initReceiver) (fsSend := fs.send) (fsReceive := fs.receive) (eqT := (· == ·)) (eqI := (· == ·)) (eqM :=
    eqM0) (eqE := eqE0) (lam := lam) (defaultE := (0,
    default)) ckaHsEnc (fun _ => True) (HBoundedPost := fun _ => True) (VROk :=
    RSReach maxForwardJumps q) (hooksCKABucketParPaperC (sampKR := ($ᵗ (BitVec 256))) (sampKC :=
    ($ᵗ (BitVec 256))) (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK := ($ᵗ (BitVec 256))) B0 1 (3 +
    1) tL par) (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket cka prng fs 1 tL par) :=
    { hBounded_post := fun _ _ => trivial, startSend_bounded := fun _ _ _ _ _ _ _ _ _ _ => trivial,
      startRecv_bounded := fun _ _ _ _ _ _ _ _ _ _ => trivial, fsRecv_bounded := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
      startSend_eval := fun hE ctxE pE tE γE σE rE ρ h ctx P _ hh _ hp => ckaStartSendC_eval cka prng fs rfl rfl rfl rfl 1 ⟨true, tL, 0⟩ hE ctxE pE tE γE σE rE ρ h ctx P hh hp
      startRecv_eval := fun hE _ _ tE γvE σE tnE ρ h _ _ _ hh _ _ => by
        dsimp only [hooksCKABucketParPaperC, ckaStartRecvBucketParPaperAnsE,
          CryptoGames.SM.Construction.DeliverForge.hooksCKABucket]
        simp only [eval_ret, pair_eval, letE_eval, hh, StateT.run_bind, StateT.run_get, pure_bind]
        set t := tE.eval ρ; set γv := γvE.eval ρ; set σ := σE.eval ρ; set Tn := tnE.eval ρ
        set ρ₁ := ReductionDsl.Env.cons (t :=
          .prod (@ckaHsTy _ _ _ _ _ _ _ _ _ _ _ _) (.prod .nat (.prod (.opt (.base CryptoGames.CKA.CKASort.γ))
          (.prod (.base CryptoGames.CKA.CKASort.sig) (.base CryptoGames.CKA.CKASort.t))))) (ckaHsEnc h, t, γv, σ, Tn) ρ
        change (pure ((ReductionDsl.Expr.caseOpt _ _ _).eval ρ₁,
          ckaHsEnc h) : TComp (CryptoGames.CKA.spec _ _ _ _) _) = _
        have hHon : (ReductionDsl.Expr.caseOpt (.tget (.fst (ReductionDsl.Expr.v0 (O :=
          OO0))) (.fst (.snd .v0))) .none (.ite (ReductionDsl.Expr.op (O :=
          OO0) CryptoGames.CKA.CKAOp.eqT (.pair (.fst .v0) (.snd (.snd (.snd (.snd .v1)))))) (.some
          (.snd .v0)) .none)).eval ρ₁ = match h.cache t with | some (Tc, Ik) => if Tc = Tn then some Ik else none | none => none := by
          simp only [ρ₁, OO0, ckaOps, ckaHsEnc, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1,
            ReductionDsl.Env.get_cons_zero, ReductionDsl.Env.get_cons_succ]
          rcases h.cache t with _ | ⟨Tc, Ik⟩
          · rfl
          · dsimp only
            by_cases hEq : Tc = Tn <;> simp [hEq]
        have hCond : (validGuessBucketParPaperE (O' := OO0) (3 + 1) tL par (.fst (.snd (ReductionDsl.Expr.v0 (O :=
          OO0))))).eval ρ₁ = CryptoGames.SM.Construction.DeliverForge.inStage2Bucket 1 tL par t := by
          simpa [ρ₁, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0,
            CryptoGames.SM.Construction.DeliverForge.inStage2Bucket, inStage2BucketGen] using hValE (.fst (.snd
            (ReductionDsl.Expr.v0 (O := OO0)))) ρ₁
        have hCase : ∀ {α' β' : Ty _} (e : Expr OO0 _
          (.opt α')) (n : Expr OO0 _ β') (s : Expr OO0 _ β'), (ReductionDsl.Expr.caseOpt e n
          s).eval ρ₁ = match e.eval ρ₁ with | none => n.eval ρ₁ | some x => s.eval (.cons x ρ₁) := fun e n s => by cases h_e : e.eval ρ₁ <;> simp [ReductionDsl.Expr.eval, h_e]
        rw [hCase, hHon]
        rcases h.cache t with _ | ⟨Tc, Ik⟩
        · dsimp only
          rw [ite_eval, hCond]
          by_cases hAdm : CryptoGames.SM.Construction.DeliverForge.inStage2Bucket 1 tL par t = true
          · simp only [hAdm, ↓reduceIte]
            rcases γv with _ | γ <;> simp [StateT.run_pure, map_pure, Prod.map, ρ₁, OO0, ckaOps, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1]
          · simp only [hAdm, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
            rfl
        · dsimp only
          by_cases hEq : Tc = Tn
          · simp only [hEq, ↓reduceIte]
            rcases γv with _ | γ <;> simp [StateT.run_pure, map_pure, Prod.map, ρ₁, OO0, ckaOps, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.v2]
          · simp only [hEq, ↓reduceIte]
            rw [ite_eval, hCond]
            by_cases hAdm : CryptoGames.SM.Construction.DeliverForge.inStage2Bucket 1 tL par t = true
            · simp only [hAdm, ↓reduceIte]
              rcases γv with _ | γ <;> simp [StateT.run_pure, map_pure, Prod.map, ρ₁, OO0, ckaOps, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1]
            · simp only [hAdm, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, map_pure]
              rfl
      startRecv_vrOk := fun ctx P t γ σ Tn h _ res hmem γ' σ' rs hEq => by
        rw [startRecv_hooksCKABucket_df_eq] at hmem
        exact hooksCKA_startRecv_rs cka prng fs 1 _ (fun k =>
          hVRHk.mono (Nat.zero_le q) (hInitR k)) ctx P t γ σ Tn h res hmem γ' σ' rs hEq
      fsSend_eval := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hh _ _ => by
        simp [hooksCKABucketParPaperC, ckaFsSendC, CryptoGames.SM.Construction.DeliverForge.hooksCKABucket,
          hooksCKA, ckaOps, hh, StateT.run_pure, Prod.map, ReductionDsl.Expr.eval]
      fsRecv_eval := fun _ _ _ _ rsE hdrE eE _ ρ _ _ _ _ _ hVR hh _ _ _ => by
        simp only [hooksCKABucketParPaperC, ckaFsRecvC, CryptoGames.SM.Construction.DeliverForge.hooksCKABucket,
          hooksCKA, eval_ret, ckaOps, hh, StateT.run_pure, map_pure, Prod.map, id_eq, ReductionDsl.Expr.eval]
        congr 2
        rcases hrc : fs.receive (rsE.eval ρ) (hdrE.eval ρ) (eE.eval ρ) with _ | ⟨rs', i, m⟩
        · rfl
        · simp
          exact (fsAtomicB_receive_rsReach C ℓ encT idOf B0 q hVR hrc).1
      commit_eval := fun hE ctxE pE oldE newE ρ h ctx P old new _ hh _ hp hold hnew => ckaCommitC_eval cka prng fs 1 ⟨true, tL, 0⟩ hE ctxE pE oldE newE ρ h ctx P old new hh hp hold hnew
      reveal_eval := fun hE ctxE pE vpE ρ h ctx P vp _ hh _ hp hvp => ckaRevealC_eval cka prng fs 1 ⟨true, tL,
        0⟩ hE ctxE pE vpE ρ h ctx P vp hh hp hvp }
  have hCfg : ConfigECAgrees (bucketParPaperAuthCfgEC (ckaInitA := cka.initA) (ckaInitB := cka.initB) (ckaSend :=
    cka.send) (ckaReceive := cka.receive) (prngInit := prng.init) (prngUp := prng.up) (fsInitSender :=
    fs.initSender) (fsInitReceiver := fs.initReceiver) (fsSend := fs.send) (fsReceive := fs.receive) (eqT :=
    (· == ·)) (eqI := (· == ·)) (eqM := eqM0) (eqE := eqE0) (lam := lam) (defaultE := (0,
    default)) (3 + 1) tL par) (CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg 1 tL par) :=
    ⟨rfl, fun e ρ => by simpa [bucketParPaperAuthCfgEC, CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg, CryptoGames.SM.Construction.DeliverForge.inStage2Bucket, inStage2BucketGen] using hValE e ρ, fun _ _ => rfl, fun _ _ _ _ _ => by simp [bucketParPaperAuthCfgEC, CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg, ite_eval]⟩
  let prog : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
    (ckaIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
    (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ ×
    LibsignalCiphertextWithSalt32) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
    ($ᵗ (BitVec 256))) _ _ .unit .unit .bool .bool :=
    redCKAAuthDFPaperBucketProg (q + 1) B0 1 qep maxForwardJumps tL par
  have hInit := initCKAEStateC_eval (ckaSend := cka.send) (ckaReceive := cka.receive) (fsSend :=
    fs.send) (fsReceive := fs.receive) (eqT := (· == ·)) (eqI := (· == ·)) (eqM := eqM0) (eqE := eqE0) (lam :=
    lam) (defaultE := (0,
    default)) (sampCCoins := ($ᵗ (BitVec 256))) (sampI := ($ᵗ Pt)) (sampK :=
    ($ᵗ (BitVec 256))) cka prng fs rfl rfl rfl rfl rfl rfl rfl rfl ⟨true, tL,
    0⟩ (ReductionDsl.Expr.bool (O := OO0) false) (ReductionDsl.Env.cons (t := .unit) () .nil)
  have hInitP : (prog.init.eval (ReductionDsl.Env.cons (t := .unit) () .nil) : OracleComp (unifSpec +
    CryptoGames.CKA.spec (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt) _) =
    ((initCKARaw cka prng fs lam ⟨true, tL,
    0⟩ false : OracleComp (unifSpec + CryptoGames.CKA.spec _ _ _ _) _) >>= fun es₀ => pure ((),
    (esEnc vpEncCKA ckaHsEnc es₀, none))) := by
    dsimp only [prog, redCKAAuthDFPaperBucketProg, redCKAAuthDFPaperBucketProgGen, fig8CkaOpsShallow, ckaSchemeOps]
    rw [eval_bind, hInit]
    simp only [eval_ret, ReductionDsl.Expr.eval, bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
    rfl
  have hRaw : (CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket cka prng fs lam 1 qep tL par
    A : OracleComp (unifSpec +
    CryptoGames.CKA.spec (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt) Bool) =
    ((do let es₀ ← (initCKARaw cka prng fs lam ⟨true, tL, 0⟩ false : OracleComp (unifSpec + CryptoGames.CKA.spec _ _ _ _) _); let (_, st) ← (simulateQ (CryptoGames.SM.Construction.DeliverForge.implEDFPaperBucket (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket cka prng fs 1 tL par) (2 + 1) qep fs.maxSkip (CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg 1 tL par)) A).run (es₀, none); return CryptoGames.SM.Construction.DeliverForge.authOutBucketPaper (2 + 1) tL st) : OracleComp (unifSpec + CryptoGames.CKA.spec _ _ _ _) Bool) := by
    unfold CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket
      CryptoGames.SM.Construction.DeliverForge.engRunDFPaperBucket initCKARaw initCKA
    cases tL <;> simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def] <;> rfl
  rw [show prog.eval (fun _ => A) () = (initCKARaw cka prng fs lam ⟨true, tL, 0⟩ false : OracleComp (unifSpec + CryptoGames.CKA.spec _ _ _ _) _) >>= fun es₀ => ((simulateQ (handlerImpl prog.handle) A).run ((esEnc vpEncCKA ckaHsEnc es₀, none) : prog.σ.denote) : OracleComp _ _) >>= fun x => prog.finish.eval (.cons x.2 (.cons (t := .bool) x.1 .nil)) by unfold ReductionDsl.CostedReduction.eval ReductionDsl.CostedReduction.impl; dsimp only; exact (congrArg (fun m => (m : OracleComp _ _) >>= _) hInitP).trans ((bind_assoc _ _ _).trans (bind_congr fun _ => pure_bind _ _)), hRaw]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun es₀ hes₀ => ?_
  have ⟨hInv₀, _⟩ := initCKARaw_inv cka prng fs lam ⟨true, tL,
    0⟩ false (Nat.le_refl q) (Nat.le_refl (q + 1)) (Nat.mul_le_mul (Nat.le_succ q) (Nat.le_succ q)) es₀ hes₀
  have hVR₀ := initCKARaw_vrInv (B := q) (qAdv := q) cka prng fs lam ⟨true, tL,
    0⟩ false (fun k => hVRHk.mono (Nat.zero_le _) (hInitR k)) es₀ hes₀
  have ⟨hSim, hSimInv⟩ :=
    simulateQ_implEDFPaperBucket_vr_eq (KC := BitVec 256) (CCoins := BitVec 256) (KR := BitVec 256) (K :=
    BitVec 256) (I := Pt) (eqT := (· == ·)) (eqI := (· == ·)) (eqM := eqM0) (eqE := eqE0) (defaultE := (0,
    default)) rfl (fun _ => rfl) ckaHsEnc (fun _ _ => True) (fun _ h => h) (hooksCKABucketParPaperC B0 1 (3 +
    1) tL par) (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket cka prng fs 1 tL par) (q + 1) q (2 +
    1) qep maxForwardJumps hHk hVRHk (bucketParPaperAuthCfgEC (3 +
    1) tL par) (CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg 1 tL par) hCfg rfl rfl rfl rfl (fun _ _
    _ _ _ _ => trivial) hA' es₀ none trivial hInv₀ hVR₀
  refine (congrArg (fun m => (m : OracleComp _ _) >>=
    _) hSim).trans ((bind_map_left _ _ _).trans (OracleComp.bind_congr_of_forall_mem_support _ fun ⟨b', es',
    winEp'⟩ hes' => ?_))
  have hBnd' := (hSimInv (b', es', winEp') hes').2.1.toBoundedEngine
  dsimp only [Prod.map, id_eq, prog, redCKAAuthDFPaperBucketProg, redCKAAuthDFPaperBucketProgGen, fig8CkaOpsShallow,
    ckaSchemeOps, CryptoGames.SM.Construction.DeliverForge.authOutBucketPaper,
    CryptoGames.SM.Construction.DeliverForge.authOutBucket]
  rw [eval_bind_ret,
    show (ReductionDsl.Expr.pair (.fst (ReductionDsl.Expr.v0 (O := OO0))) (.snd .v0)).eval (ReductionDsl.Env.cons (t :=
    ckaBucketEsTy) (esEnc vpEncCKA ckaHsEnc es',
    winEp') (ReductionDsl.Env.cons (t := .bool) b' .nil)) = (esEnc vpEncCKA ckaHsEnc es',
    winEp') from rfl, eval_caseOpt]
  rcases winEp' with _ | tWin
  · rfl
  set ρ_fin := ReductionDsl.Env.cons (t := .nat) tWin (ReductionDsl.Env.cons (t :=
    .prod ckaEsTy (.opt .nat)) (esEnc vpEncCKA ckaHsEnc es',
    some tWin) (ReductionDsl.Env.cons (t := ckaBucketEsTy) (esEnc vpEncCKA ckaHsEnc es',
    some tWin) (ReductionDsl.Env.cons (t := .bool) b' .nil)))
  change (ReductionDsl.Comp.ret _).eval ρ_fin = _
  rw [eval_ret]
  congr 1
  have hAuth := cAuthOKE_eval vpEncCKA (O' := OO0) (q + 1) (2 +
    1) (optNatLit tL) .v0 (esG (.fst .v1)) ρ_fin es'.g hBnd'.leaks_le hBnd'.corrs_le rfl
  have htL : (optNatLit (O' := OO0) tL).eval ρ_fin = tL := by cases tL <;> rfl
  simp only [ReductionDsl.Expr.eval, authOut, show (esAbort (O' := OO0) (.fst .v1)).eval ρ_fin = es'.abort from rfl,
    show (cGsWin (O' := OO0) (esG (.fst .v1))).eval ρ_fin =
    es'.g.win from rfl, hAuth, htL, show (ReductionDsl.Expr.v0 (O := OO0)).eval ρ_fin = tWin from rfl, Bool.and_assoc]

private theorem redCKAAuthDFPaperBucket_fsAtomicB_eq_lFS {Pt KC Γ CCoins I KR RSt : Type} [DecidableEq Pt]
    [DecidableEq I] [SampleableType KC] [SampleableType CCoins] [SampleableType KR]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256)) (C : Crypto) (ℓ : ℕ) (encT : Pt →
      PublicKey) (idOf : Party → IdentityKey) (lam : I)
    (B0 B_q Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (hB0 : (B_q + 1) * (maxForwardJumps + 1) ≤ B0)
    (A : CryptoGames.SM.Construction.DeliverForge.SchemeAdversaryDF Γ Pt RSt (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256)) (LibsignalMsgPublicPart × Plain ℓ) CCoins (ℕ ×
      LibsignalCiphertextWithSalt32))
    (qAdv : ℕ) (hA : CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤
      B_q) (hSendOk : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket cka prng
      (fsAtomicB C ℓ encT idOf B0) lam Δcka qep tL par A =
      CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket cka prng
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep tL par A := by
  have hA' : A.IsQueryBoundP (ReductionDsl.isGameQuery (G :=
    CryptoGames.SM.Construction.DeliverForge.specDF
    (PartyState Γ Pt RSt (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
    (LibsignalMsgPublicPart × Plain ℓ) CCoins (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)))) qAdv :=
    hA.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [ReductionDsl.isGameQuery]
  have hRaw : ∀ fs, (CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket cka prng fs lam Δcka qep
    tL par A : OracleComp (unifSpec + CryptoGames.CKA.spec Γ CCoins Pt I) Bool) =
    ((do let es₀ ← (initCKARaw cka prng fs lam ⟨true, tL, 0⟩ false : OracleComp (unifSpec + CryptoGames.CKA.spec Γ CCoins Pt I) _); let (_, st) ← (simulateQ (CryptoGames.SM.Construction.DeliverForge.implEDFPaperBucket (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket cka prng fs Δcka tL par) (2 + Δcka) qep fs.maxSkip (CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg Δcka tL par)) A).run (es₀, none); return CryptoGames.SM.Construction.DeliverForge.authOutBucketPaper (2 + Δcka) tL st) : OracleComp (unifSpec + CryptoGames.CKA.spec Γ CCoins Pt I) Bool) := fun fs => by
    unfold CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket
      CryptoGames.SM.Construction.DeliverForge.engRunDFPaperBucket initCKARaw initCKA
    cases tL <;> simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
      map_eq_bind_pure_comp, Function.comp_def] <;> rfl
  have hS : (fsAtomicB C ℓ encT idOf B0).initSender = (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender :=
    rfl
  have hR : (fsAtomicB C ℓ encT idOf B0).initReceiver =
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver := rfl
  have hAg : HooksLocalFsAgree ℓ B0
    (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket cka prng (fsAtomicB C ℓ encT idOf B0) Δcka tL par)
    (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket cka prng
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) Δcka tL par) :=
    { startSend_eq := by dsimp only [CryptoGames.SM.Construction.DeliverForge.hooksCKABucket, hooksCKA]; rw [hS]
      startRecv_eq := by
        dsimp only [CryptoGames.SM.Construction.DeliverForge.hooksCKABucket, hooksCKA]
        rw [hR]
      commit_eq := by dsimp only [CryptoGames.SM.Construction.DeliverForge.hooksCKABucket, hooksCKA]
      reveal_eq := by dsimp only [CryptoGames.SM.Construction.DeliverForge.hooksCKABucket, hooksCKA]
      fsSend_eq := fun _ _ _ ss hdr m _ hm => by
        dsimp only [CryptoGames.SM.Construction.DeliverForge.hooksCKABucket, hooksCKA]
        rw [fsAtomicB_send_eq C ℓ encT idOf B0 ss hdr m hm]
      fsRecv_eq := fun _ _ _ rs hdr e _ hlen => by dsimp only [CryptoGames.SM.Construction.DeliverForge.hooksCKABucket, hooksCKA]; rw [fsAtomicB_receive_eq C ℓ encT idOf B0 rs hdr e hlen] }
  have hVRHk := hooksCKABucket_df_vrInv_lFS cka prng C ℓ encT idOf Δcka tL par
  have hSimEq : ∀ {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec Γ CCoins Pt I) (CKAState Pt I) Γ Pt RSt
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32) CCoins
        (Option Γ) RSt (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))}
      (hAg : HooksLocalFsAgree ℓ B0 hk₁ hk₂) (hVRHk : HooksVRInv (RSReachB maxForwardJumps) hk₂)
      {α} (oa : CryptoGames.SM.Construction.DeliverForge.AdversaryCompDF _ _ _ _ α) (q : ℕ) (es : EState _ _ _ _)
        (winEp : Option ℕ),
      oa.IsQueryBoundP (ReductionDsl.isGameQuery (G :=
        CryptoGames.SM.Construction.DeliverForge.specDF
        (PartyState Γ Pt RSt (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
        (LibsignalMsgPublicPart × Plain ℓ) CCoins (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)))) q →
      IsQueryBoundP oa (fun t => badSendMsgDF (St :=
        PartyState Γ Pt RSt (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256)))
        (Coins := CCoins) (C := Header Pt × (ℕ × LibsignalCiphertextWithSalt32)) (fun m => atomicShortPubB m.1) t =
        true) 0 →
      SMEngineInv (B_q + 1) B_q q es.g → SMVRInv (RSReachB maxForwardJumps) B_q q es.g →
      (simulateQ (CryptoGames.SM.Construction.DeliverForge.implEDFPaperBucket hk₁ (2 +
        Δcka) qep maxForwardJumps (CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg Δcka tL par)) oa).run (es,
        winEp) =
      (simulateQ (CryptoGames.SM.Construction.DeliverForge.implEDFPaperBucket hk₂ (2 +
        Δcka) qep maxForwardJumps (CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg Δcka tL par)) oa).run (es,
        winEp) := by
    have hLift : ∀ {M' : Type → Type} [Monad M'] {σ' α' : Type} (m : StateT σ' M' α') (s : σ'),
      (liftM m : StateT σ' M' α').run s = m.run s := fun _ _ => rfl
    intro hk₁ hk₂ hAg hVRHk α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
      intro _ _ _ _ _ _ _
      simp only [simulateQ_pure, StateT.run_pure]
    | query_bind qy mx ih =>
      intro q es winEp hoa hOk hInv hVR
      rw [isQueryBoundP_query_bind_iff] at hoa hOk
      have hBadQ : badSendMsgDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) qy = false :=
        Bool.eq_false_iff.mpr (hOk.1.resolve_right (by omega))
      have hBadMx : ∀ u, IsQueryBoundP (mx u) _ 0 := fun u => by
        have hu := hOk.2 u
        simp only [hBadQ, Bool.false_eq_true, ↓reduceIte] at hu
        exact hu
      rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind, hLift, hLift]
      simp only [OracleQuery.input_query, OracleQuery.cont_query]
      unfold CryptoGames.SM.Construction.DeliverForge.implEDFPaperBucket
        CryptoGames.SM.Construction.DeliverForge.withWinEpDF
      dsimp only [StateT.run_mk]
      simp only [bind_assoc]
      rcases qy with n | t_sm
      · have hmx : ∀ u, (mx u).IsQueryBoundP _ q :=
          fun u => by have hu := hoa.2 u; simp only [ReductionDsl.isGameQuery, ↓reduceIte] at hu; exact hu
        change ((coinsE n).run es >>= _) = ((coinsE n).run es >>= _)
        simp only [coinsE, StateT.run_lift, bind_assoc, pure_bind]
        exact bind_congr fun u => ih u q es _ (hmx u) (hBadMx u) hInv hVR
      · rcases q with _ | q'
        · exact absurd (hoa.1.resolve_left (by simp [ReductionDsl.isGameQuery])) (by omega)
        have hmx : ∀ u, (mx u).IsQueryBoundP _ q' := fun u => by
          have hu := hoa.2 u
          simp only [ReductionDsl.isGameQuery, ↓reduceIte] at hu
          exact hu
        have hkB : (B_q - (q' + 1) + 1) * (maxForwardJumps + 1) ≤ B0 :=
          (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.sub_le _ _) 1)).trans hB0
        have hStep : (CryptoGames.SM.Construction.DeliverForge.implEDFPaperBucketRaw hk₁ (2 +
          Δcka) qep maxForwardJumps (CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg Δcka tL par)
          (.inr t_sm)).run es =
            (CryptoGames.SM.Construction.DeliverForge.implEDFPaperBucketRaw hk₂ (2 +
              Δcka) qep maxForwardJumps (CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg Δcka tL par)
              (.inr t_sm)).run es := by
          have hCm : commitE hk₁ = commitE hk₂ := by
            funext s P old new pos
            unfold commitE
            rw [hAg.commit_eq]
          rcases t_sm with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
          · change (CryptoGames.SM.Construction.DeliverForge.transmitEBucket _ _ _ (P, m,
              r)).run es = (CryptoGames.SM.Construction.DeliverForge.transmitEBucket _ _ _ (P, m, r)).run es
            unfold CryptoGames.SM.Construction.DeliverForge.transmitEBucket
            simp only [StateT.run_bind, StateT.run_get, pure_bind]
            by_cases hab : (es.abort || es.g.win) = true
            · simp [hab]
            simp only [hab, Bool.false_eq_true, ↓reduceIte]
            rcases es.g.epMgmt (2 + Δcka) qep P r.isSome with _ | s₁
            · rfl
            simp only [run_liftH_bind]
            exact congrArg (· >>=
              _) (vSend_localFs_eq hAg s₁ P (s₁.st P) m none r (by simpa [badSendMsgDF] using hBadQ) es.h)
          · change (pure (none, es) : OracleComp _ _) = pure (none, es)
            rfl
          · change (deliverE _ _ _ (P, c)).run es = (deliverE _ _ _ (P, c)).run es
            unfold deliverE
            simp only [StateT.run_bind, StateT.run_get, pure_bind]
            by_cases hab : (es.abort || es.g.win) = true
            · simp [hab]
            simp only [hab, Bool.false_eq_true, ↓reduceIte]
            rcases es.g.inTransit P.other c with _ | r
            · rfl
            simp only [run_liftH_bind, vRecv_localFs_eq hAg hVRHk hkB es.g P (es.g.st P) c (some r) es.h (hVR P), hCm]
          · change (injectE _ _ _ _ (P, c)).run es = (injectE _ _ _ _ (P, c)).run es
            unfold injectE
            simp only [StateT.run_bind, StateT.run_get, pure_bind]
            by_cases href : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj (2 + Δcka))) =
              true
            · simp [href]
            simp only [href, Bool.false_eq_true, ↓reduceIte, run_liftH_bind,
              vRecv_localFs_eq hAg hVRHk hkB es.g P (es.g.st P) c none es.h (hVR P), hCm]
          · change (CryptoGames.SM.Construction.DeliverForge.corrEPaperBucket _ P).run es =
              (CryptoGames.SM.Construction.DeliverForge.corrEPaperBucket _ P).run es
            unfold CryptoGames.SM.Construction.DeliverForge.corrEPaperBucket
            rw [hAg.reveal_eq]
          · change (CryptoGames.SM.Construction.DeliverForge.deliverForgeE _ _ _ _ (P, c,
              c')).run es = (CryptoGames.SM.Construction.DeliverForge.deliverForgeE _ _ _ _ (P, c, c')).run es
            unfold CryptoGames.SM.Construction.DeliverForge.deliverForgeE
            simp only [StateT.run_bind, StateT.run_get, pure_bind]
            by_cases hab : (es.abort || es.g.win) = true
            · simp [hab]
            simp only [hab, Bool.false_eq_true, ↓reduceIte]
            rcases es.g.inTransit P.other c with _ | r
            · rfl
            dsimp only
            split_ifs
            · rfl
            simp only [run_liftH_bind, vRecv_localFs_eq hAg hVRHk hkB es.g P (es.g.st P) c' none es.h (hVR P), hCm]
        rw [hStep]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es'⟩ hr => by
          simp only [pure_bind]
          exact ih u q' es' _ (hmx u) (hBadMx u) (implEDFPaperBucketRaw_inv _ _ es t_sm hInv (u,
            es') hr) (implEDFPaperBucketRaw_vrInv _ hVRHk _ es t_sm hInv hVR (u, es') hr)
  have hInitEq : (initCKARaw cka prng (fsAtomicB C ℓ encT idOf B0) lam ⟨true, tL,
    0⟩ false : OracleComp (unifSpec + CryptoGames.CKA.spec Γ CCoins Pt I) _) =
    initCKARaw cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam ⟨true, tL, 0⟩ false := by
    unfold initCKARaw
    simp only [hS, hR]
  rw [hRaw, hRaw, hInitEq]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun es₀ hes₀ => ?_
  have ⟨hInv₀, _⟩ := initCKARaw_inv cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam ⟨true,
    tL, 0⟩ false hqB (Nat.le_refl (B_q + 1)) (Nat.mul_le_mul (Nat.le_succ B_q) (Nat.le_succ B_q)) es₀ hes₀
  have hVR₀ := initCKARaw_vrInv (B := B_q) (qAdv :=
    qAdv) cka prng (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam ⟨true, tL,
    0⟩ false (fun k =>
    hVRHk.mono (Nat.zero_le _)
    (RSReachB.init ((lAead C protoSignalCodec ℓ encT idOf).movePubPartToAD (lPubOf protoSignalCodec))
    (lChainPRG C.F) maxForwardJumps k)) es₀ hes₀
  rw [show (fsAtomicB C ℓ encT idOf B0).maxSkip = maxForwardJumps from rfl,
    show (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).maxSkip =
    maxForwardJumps from rfl, hSimEq hAg hVRHk A qAdv es₀ none hA' hSendOk hInv₀ hVR₀]

private theorem ckaBranch_redCKAAuthDFPaperBucket_dhSchemeFb_eq {Pt KR RSt K SS RS M E : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [SampleableType KR] [SampleableType K] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K) (fs : FSAEADScheme K SS RS (Header Pt) M E)
      (lam : Pt) (Δcka tStar qep : ℕ) (tL : Option ℕ) (par b : Bool)
    (A : CryptoGames.SM.Construction.DeliverForge.SchemeAdversaryDF (CryptoGames.CKA.DDH.State
      (BitVec 256) Pt) Pt RSt SS RS M (BitVec 256) E) :
    CryptoGames.CKA.branch (dhSchemeFb Dh) Δcka tStar b
      (CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket (dhSchemeFb Dh) prng fs lam Δcka qep tL par A) =
    CryptoGames.CKA.branch (dhScheme Dh) Δcka tStar b
      (CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket
      (dhScheme Dh) prng fs lam Δcka qep tL par A) := by
  let hk₁ := CryptoGames.SM.Construction.DeliverForge.hooksCKABucket (dhSchemeFb Dh) prng fs Δcka tL par
  let hk₂ := CryptoGames.SM.Construction.DeliverForge.hooksCKABucket (dhScheme Dh) prng fs Δcka tL par
  let mo₀ : Mode := ⟨true, tL, 0⟩
  have hvRecvEq : ∀ (Sch : CKAScheme (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt)
    (ctx : Ctx _ _ _ _ _ M E) P vp c rec,
      vRecv (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket Sch prng fs Δcka tL par) ctx P vp c rec =
        vRecv (hooksCKA Sch prng fs Δcka ⟨true, tL,
        if CryptoGames.SM.Construction.DeliverForge.inStage2Bucket Δcka tL par c.1.1 then c.1.1 else c.1.1 +
        1⟩) ctx P vp c rec := fun Sch ctx P vp c rec => by
    unfold vRecv
    by_cases h1 : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
    · simp [h1]
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c.1.1 = vp.tcur + 1 <;> simp only [h2, ↓reduceIte, startRecv_hooksCKABucket_df_eq] <;> rfl
  have hRawSync : ∀ (es : EState _ M (Header Pt × E) (CKAState Pt Pt)) sc t, OptCKASync es sc →
      (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
        ((CryptoGames.SM.Construction.DeliverForge.implEDFPaperBucketRaw hk₁ (2 +
        Δcka) qep fs.maxSkip (CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg Δcka tL par)
        (.inr t)).run es)).run sc =
      (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
        ((CryptoGames.SM.Construction.DeliverForge.implEDFPaperBucketRaw hk₂ (2 +
        Δcka) qep fs.maxSkip (CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg Δcka tL par)
        (.inr t)).run es)).run sc ∧
      ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
        ((CryptoGames.SM.Construction.DeliverForge.implEDFPaperBucketRaw hk₂ (2 +
        Δcka) qep fs.maxSkip (CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg Δcka tL par)
        (.inr t)).run es)).run sc), OptCKASync z.1.2 z.2 := fun es sc t hSync => by
    rcases t with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
    · change (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
        ((CryptoGames.SM.Construction.DeliverForge.transmitEBucket hk₁ (2 + Δcka) qep (P, m,
        r)).run es)).run sc =
        (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) ((CryptoGames.SM.Construction.DeliverForge.transmitEBucket hk₂
        (2 + Δcka) qep (P, m,
        r)).run es)).run sc ∧
        ∀ z ∈ support
        ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
        ((CryptoGames.SM.Construction.DeliverForge.transmitEBucket hk₂ (2 + Δcka) qep (P, m, r)).run es)).run sc), _
      unfold CryptoGames.SM.Construction.DeliverForge.transmitEBucket abortE
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hab : (es.abort || es.g.win) = true
      · simp only [hab, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      have habF : es.abort = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hab)).1
      simp only [hab, Bool.false_eq_true, ↓reduceIte]
      rcases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with _ | s₁
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      have hs₁All : ∀ Q, OptPartySync sc Q (s₁.st Q) := fun Q => by
        rw [CryptoGames.SM.Engine.epMgmt_st_eq hep]
        exact hSync.2 habF Q
      have hvs := vSend_ckaSync_eq Dh prng fs Δcka tStar mo₀ s₁ P (s₁.st P) m none r es.h sc hSync.1 (hs₁All P)
      rw [show vSend hk₁ = vSend (hooksCKA (dhSchemeFb Dh) prng fs Δcka mo₀) from rfl,
        show vSend hk₂ = vSend (hooksCKA (dhScheme Dh) prng fs Δcka mo₀) from rfl, run_liftH_bind, run_liftH_bind]
      simp only [simulateQ_bind, StateT.run_bind]
      rw [hvs.1]
      refine ⟨rfl, fun z hz => ?_⟩
      rw [mem_support_bind_iff] at hz
      obtain ⟨⟨⟨vsRes, _⟩, sc₁⟩, hvsMem, hz⟩ := hz
      have ⟨hsc₁, hvsPost⟩ := hvs.2 _ hvsMem
      rcases vsRes with _ | ⟨st', ct⟩
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨hsc₁, fun h' => nomatch h'⟩
      · obtain ⟨hst'P, hepQ⟩ := hvsPost st' ct rfl
        simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨hsc₁, fun _ Q => by
          by_cases hQP : Q = P
          · subst hQP
            simp [record_st_eq, hst'P]
          · simp [record_st_eq, Function.update_of_ne hQP]; exact optPartySync_of_epoch_eq (hs₁All Q) (hepQ Q hQP)⟩
    · change (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) (pure (none,
        es))).run sc = (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) (pure (none,
        es))).run sc ∧ ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) (pure (none, es))).run sc), _
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
    · change (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) ((deliverE hk₁ fs.maxSkip _ (P,
        c)).run es)).run sc = (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) ((deliverE hk₂ fs.maxSkip _ (P,
        c)).run es)).run sc ∧
        ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) ((deliverE hk₂ fs.maxSkip _ (P,
        c)).run es)).run sc), _
      unfold deliverE abortE
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hab : (es.abort || es.g.win) = true
      · simp only [hab, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      have habF : es.abort = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hab)).1
      simp only [hab, Bool.false_eq_true, ↓reduceIte]
      rcases htr : es.g.inTransit P.other c with _ | r
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      obtain ⟨hvrEq, ⟨⟨vrRes, h'⟩, hvrPure, hvrPost⟩⟩ := vRecv_hooksCKA_pure_eq Dh prng fs Δcka ⟨true, tL,
        if CryptoGames.SM.Construction.DeliverForge.inStage2Bucket Δcka tL par c.1.1 then c.1.1 else c.1.1 +
        1⟩ es.g P (es.g.st P) c (some r) es.h sc (hSync.2 habF P)
      rw [run_liftH_bind, run_liftH_bind]
      dsimp only [hk₁, hk₂]
      rw [hvRecvEq, hvRecvEq, hvrEq, hvrPure]
      simp only [pure_bind]
      rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure,
          Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact ⟨hSync.1, fun h' => nomatch h'⟩⟩
      · split_ifs <;>
          (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff]; exact ⟨trivial, fun _ h => by subst h; exact hSync⟩)
      · have hcm := commitE_ckaSync Dh prng fs Δcka tStar mo₀ es.g P (es.g.st P) st' r.pos
          { es with h := h' } sc hSync.1 (hSync.2 habF) hSync.2 (hvrPost st' t' i' m' rfl)
        simp only [StateT.run_bind, simulateQ_bind,
          show commitE (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket (dhSchemeFb Dh) prng fs Δcka tL par) =
          commitE (hooksCKA (dhSchemeFb Dh) prng fs Δcka mo₀) from rfl,
          show commitE (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket (dhScheme Dh) prng fs Δcka tL par) =
          commitE (hooksCKA (dhScheme Dh) prng fs Δcka mo₀) from rfl]
        rw [hcm.1]
        refine ⟨rfl, fun z hz => ?_⟩
        rw [mem_support_bind_iff] at hz
        obtain ⟨⟨⟨cmRes, _⟩, sc₁⟩, hcmMem, hz⟩ := hz
        obtain ⟨hsc₁, hcmNone, hcmSome⟩ := hcm.2 _ hcmMem
        rcases cmRes with _ | s₁
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact hcmNone rfl
        · obtain ⟨_, hs₁Sync⟩ := hcmSome s₁ rfl
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨hsc₁, fun _ Q => by split_ifs <;> exact hs₁Sync Q⟩
    · change (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) ((injectE hk₁ (2 + Δcka) qep _ (P,
        c)).run es)).run sc = (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) ((injectE hk₂ (2 + Δcka) qep _ (P,
        c)).run es)).run sc ∧
        ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) ((injectE hk₂ (2 + Δcka) qep _ (P,
        c)).run es)).run sc), _
      unfold injectE abortE
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      by_cases href : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj (2 + Δcka))) = true
      · simp only [href, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      have habF : es.abort = false :=
        ((Bool.or_eq_false_iff.mp ((Bool.or_eq_false_iff.mp
        (Bool.eq_false_iff.mpr href)).1)).1 |> Bool.or_eq_false_iff.mp).1
      obtain ⟨hvrEq, ⟨⟨vrRes, h'⟩, hvrPure, hvrPost⟩⟩ := vRecv_hooksCKA_pure_eq Dh prng fs Δcka ⟨true, tL,
        if CryptoGames.SM.Construction.DeliverForge.inStage2Bucket Δcka tL par c.1.1 then c.1.1 else c.1.1 +
        1⟩ es.g P (es.g.st P) c none es.h sc (hSync.2 habF P)
      simp only [href, Bool.false_eq_true, ↓reduceIte]
      rw [run_liftH_bind, run_liftH_bind]
      dsimp only [hk₁, hk₂]
      rw [hvRecvEq, hvRecvEq, hvrEq, hvrPure]
      simp only [pure_bind]
      rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure,
          Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact ⟨hSync.1, fun h' => nomatch h'⟩⟩
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      · by_cases hqep : qep + 1 < t'
        · simp only [hqep, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
          exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
        simp only [hqep, ↓reduceIte]
        by_cases htriv : es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ = true
        · have hcm := commitE_ckaSync Dh prng fs Δcka tStar mo₀ es.g P (es.g.st P) st' ⟨P.other, t',
            i'⟩ { es with h := h' } sc hSync.1 (hSync.2 habF) hSync.2 (hvrPost st' t' i' m' rfl)
          simp only [htriv, ↓reduceIte, StateT.run_bind, simulateQ_bind,
            show commitE (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket (dhSchemeFb Dh) prng fs Δcka tL par) =
            commitE (hooksCKA (dhSchemeFb Dh) prng fs Δcka mo₀) from rfl,
            show commitE (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket (dhScheme Dh) prng fs Δcka tL par) =
            commitE (hooksCKA (dhScheme Dh) prng fs Δcka mo₀) from rfl]
          rw [hcm.1]
          refine ⟨rfl, fun z hz => ?_⟩
          rw [mem_support_bind_iff] at hz
          obtain ⟨⟨⟨cmRes, _⟩, sc₁⟩, hcmMem, hz⟩ := hz
          obtain ⟨hsc₁, hcmNone, hcmSome⟩ := hcm.2 _ hcmMem
          rcases cmRes with _ | s₁
          · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz
            exact hcmNone rfl
          · obtain ⟨_, hs₁Sync⟩ := hcmSome s₁ rfl
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure,
              support_pure, Set.mem_singleton_iff] at hz
            subst hz
            exact ⟨hsc₁, fun _ => hs₁Sync⟩
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;>
            (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff]; exact ⟨trivial, fun _ h => by subst h; exact hSync⟩)
    · change (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
        ((CryptoGames.SM.Construction.DeliverForge.corrEPaperBucket hk₁ P).run es)).run sc =
        (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
        ((CryptoGames.SM.Construction.DeliverForge.corrEPaperBucket hk₂ P).run es)).run sc ∧
        ∀ z ∈ support
        ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
        ((CryptoGames.SM.Construction.DeliverForge.corrEPaperBucket hk₂ P).run es)).run sc), _
      unfold CryptoGames.SM.Construction.DeliverForge.corrEPaperBucket abortE
      simp only [StateT.run_bind, StateT.run_get, pure_bind, show hk₁.reveal = hk₂.reveal from rfl]
      refine ⟨trivial, fun z hz => ?_⟩
      by_cases href : (es.abort || es.g.win || !(es.g.corrAllowedPaper P)) = true
      · simp only [href, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hSync
      simp only [href, Bool.false_eq_true, ↓reduceIte] at hz
      rw [run_liftH_bind] at hz
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨⟨revRes, _⟩, sc₁⟩, hrev, hz⟩ := hz
      have hsc₁_eq : sc₁ = sc := by
        dsimp only [hk₂, CryptoGames.SM.Construction.DeliverForge.hooksCKABucket, hooksCKA] at hrev
        rcases hγ : (es.g.st P).γ with _ | _
        · simp only [hγ, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hrev
          obtain ⟨⟨⟨corrAns, _⟩, _⟩, hcorr, hrev⟩ := hrev
          have ⟨heq, _⟩ := liftC_corrQuery_support Dh Δcka tStar P es.h sc hSync.1 hcorr
          subst heq
          rcases corrAns with _
            | _ <;> (simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hrev; exact (Prod.mk.inj hrev).2)
        · simp only [hγ, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hrev
          exact (Prod.mk.inj hrev).2
      subst hsc₁_eq
      rcases revRes with _
        | _ <;> (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz)
      · exact ⟨hSync.1, fun h' => nomatch h'⟩
      · exact ⟨hSync.1, hSync.2⟩
    · change (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar)
        ((CryptoGames.SM.Construction.DeliverForge.deliverForgeE hk₁ (2 + Δcka) qep _ (P, c,
        c')).run es)).run sc =
        (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) ((CryptoGames.SM.Construction.DeliverForge.deliverForgeE hk₂
        (2 + Δcka) qep _ (P, c,
        c')).run es)).run sc ∧
        ∀ z ∈ support
        ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) ((CryptoGames.SM.Construction.DeliverForge.deliverForgeE hk₂
        (2 + Δcka) qep _ (P, c, c')).run es)).run sc), _
      unfold CryptoGames.SM.Construction.DeliverForge.deliverForgeE abortE
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hab : (es.abort || es.g.win) = true
      · simp only [hab, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      have habF : es.abort = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hab)).1
      simp only [hab, Bool.false_eq_true, ↓reduceIte]
      rcases htr : es.g.inTransit P.other c with _ | r
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      dsimp only
      by_cases hchk : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || c.1 != c'.1) = true
      · simp only [hchk, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      obtain ⟨hvrEq, ⟨⟨vrRes, h'⟩, hvrPure, hvrPost⟩⟩ := vRecv_hooksCKA_pure_eq Dh prng fs Δcka ⟨true, tL,
        if CryptoGames.SM.Construction.DeliverForge.inStage2Bucket Δcka tL par c'.1.1 then c'.1.1 else c'.1.1 +
        1⟩ es.g P (es.g.st P) c' none es.h sc (hSync.2 habF P)
      simp only [hchk, Bool.false_eq_true, ↓reduceIte]
      rw [run_liftH_bind, run_liftH_bind]
      dsimp only [hk₁, hk₂]
      rw [hvRecvEq, hvRecvEq, hvrEq, hvrPure]
      simp only [pure_bind]
      rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure,
          Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact ⟨hSync.1, fun h' => nomatch h'⟩⟩
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      · by_cases hqep : (decide (qep + 1 < t') || t' != r.pos.epoch) = true
        · simp only [hqep, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
          exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
        simp only [hqep, Bool.false_eq_true, ↓reduceIte]
        by_cases htriv : es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ = true
        · have hcm := commitE_ckaSync Dh prng fs Δcka tStar mo₀ es.g P (es.g.st P) st' ⟨P.other, t',
            i'⟩ { es with h := h' } sc hSync.1 (hSync.2 habF) hSync.2 (hvrPost st' t' i' m' rfl)
          simp only [htriv, ↓reduceIte, StateT.run_bind, simulateQ_bind,
            show commitE (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket (dhSchemeFb Dh) prng fs Δcka tL par) =
            commitE (hooksCKA (dhSchemeFb Dh) prng fs Δcka mo₀) from rfl,
            show commitE (CryptoGames.SM.Construction.DeliverForge.hooksCKABucket (dhScheme Dh) prng fs Δcka tL par) =
            commitE (hooksCKA (dhScheme Dh) prng fs Δcka mo₀) from rfl]
          rw [hcm.1]
          refine ⟨rfl, fun z hz => ?_⟩
          rw [mem_support_bind_iff] at hz
          obtain ⟨⟨⟨cmRes, _⟩, sc₁⟩, hcmMem, hz⟩ := hz
          obtain ⟨hsc₁, hcmNone, hcmSome⟩ := hcm.2 _ hcmMem
          rcases cmRes with _ | s₁
          · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz
            exact hcmNone rfl
          · obtain ⟨_, hs₁Sync⟩ := hcmSome s₁ rfl
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure,
              support_pure, Set.mem_singleton_iff] at hz
            subst hz
            exact ⟨hsc₁, fun _ => hs₁Sync⟩
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;>
            (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff]; exact ⟨trivial, fun _ h => by subst h; exact hSync⟩)
  have hSimSync : ∀ {α} (oa : CryptoGames.SM.Construction.DeliverForge.AdversaryCompDF _ M (BitVec 256) (Header Pt ×
    E) α) es winEp sc, OptCKASync es sc →
      (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) ((simulateQ
        (CryptoGames.SM.Construction.DeliverForge.implEDFPaperBucket hk₁ (2 +
        Δcka) qep fs.maxSkip (CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg Δcka tL par)) oa).run (es,
        winEp))).run sc =
      (simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) ((simulateQ
        (CryptoGames.SM.Construction.DeliverForge.implEDFPaperBucket hk₂ (2 +
        Δcka) qep fs.maxSkip (CryptoGames.SM.Construction.DeliverForge.bucketAuthCfg Δcka tL par)) oa).run (es,
        winEp))).run sc := by
    have hLift : ∀ {M' : Type → Type} [Monad M'] {σ' α' : Type} (m : StateT σ' M' α') (s : σ'),
      (liftM m : StateT σ' M' α').run s = m.run s := fun _ _ => rfl
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
      intro _ _ _ _
      simp only [simulateQ_pure, StateT.run_pure]
    | query_bind qy mx ih =>
      intro es winEp sc hSync
      rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind, simulateQ_bind,
        simulateQ_bind, StateT.run_bind, StateT.run_bind, hLift, hLift]
      simp only [OracleQuery.input_query, OracleQuery.cont_query]
      unfold CryptoGames.SM.Construction.DeliverForge.implEDFPaperBucket
        CryptoGames.SM.Construction.DeliverForge.withWinEpDF
      dsimp only [StateT.run_mk]
      simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc]
      rcases qy with n | t_sm
      · change ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) ((coinsE n).run es)).run sc >>= _) =
          ((simulateQ (ckaFullImpl (dhScheme Dh) Δcka tStar) ((coinsE n).run es)).run sc >>= _)
        refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨u, es'⟩, sc'⟩ hmem => ?_
        simp only [coinsE, StateT.run_lift, simulateQ_bind, simulateQ_HasQuery_query, simulateQ_pure,
          StateT.run_bind, StateT.run_pure, show ckaFullImpl (dhScheme Dh) Δcka tStar (Sum.inl n) =
          StateT.lift ($ᵗ (Fin (n + 1)) : ProbComp (Fin (n + 1))) from rfl, bind_assoc, pure_bind,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
        obtain ⟨_, _, hEq⟩ := hmem
        rcases Prod.mk.inj hEq with ⟨hEq1, hscEq⟩
        rcases Prod.mk.inj hEq1 with ⟨rfl, hesEq⟩
        simp only [pure_bind]
        rw [hesEq, hscEq]
        exact ih u es _ sc hSync
      · obtain ⟨hEq, hPost⟩ := hRawSync es sc t_sm hSync
        rw [hEq]
        exact OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨u, es'⟩, sc'⟩ hmem => by
          simp only [pure_bind]
          exact ih u es' _ sc' (hPost _ hmem)
  rw [ckaBranch_dhSchemeFb_eq]
  unfold CryptoGames.CKA.branch CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket
    CryptoGames.SM.Construction.DeliverForge.engRunDFPaperBucket
  refine bind_congr fun k => ?_; rw [StateT.run'_eq, StateT.run'_eq]; refine congrArg (Prod.fst <$> ·) ?_
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  let sc := CryptoGames.CKA.initState (dhScheme Dh) k b
  have hsc : CkaStateInv sc := ckaStateInv_init Dh k b
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨vs, h⟩, sc₁⟩ hmem => ?_
  have hSyncInit : sc₁ = sc ∧ ∀ vA vB, vs = some (vA,
    vB) → OptCKASync (M := M) (E := Header Pt ×
    E) { g := { st := fun | .A => vA | .B => vB, b := false }, h := h } sc := by
    unfold initCKA at hmem
    simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, bind_assoc, pure_bind] at hmem
    rw [sampleT, simulateQ_ckaFullImpl_liftProb] at hmem
    simp only [bind_assoc, pure_bind, mem_support_bind_iff] at hmem
    obtain ⟨_, _, hmem⟩ := hmem
    cases tL with
    | none =>
      dsimp only [mo₀] at hmem
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc,
        pure_bind] at hmem
      rw [sampleT, simulateQ_ckaFullImpl_liftProb] at hmem
      simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hmem
      obtain ⟨kc, _, hmem⟩ := hmem
      rcases Prod.mk.inj hmem with ⟨hEq1, hscEq⟩
      rcases Prod.mk.inj hEq1 with ⟨hvs, _⟩
      exact ⟨hscEq, fun vA vB
        hEq => by rw [hvs, Option.some.injEq] at hEq; cases hEq; exact ⟨hsc, fun _ P => by cases P <;> [exact ⟨rfl, ddhRoleOk_initA Dh kc⟩; exact ⟨rfl, ddhRoleOk_initB Dh kc⟩]⟩⟩
    | some _ =>
      dsimp only [mo₀] at hmem
      simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hmem
      rcases Prod.mk.inj hmem with ⟨hEq1, hscEq⟩
      rcases Prod.mk.inj hEq1 with ⟨hvs, _⟩
      exact ⟨hscEq, fun vA vB
        hEq => by rw [hvs, Option.some.injEq] at hEq; cases hEq; exact ⟨hsc, fun _ P => by cases P <;> exact ⟨rfl, rfl⟩⟩⟩
  rw [hSyncInit.1]
  rcases vs with _ | ⟨vA, vB⟩
  · rfl
  dsimp only
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc]
  exact congrArg (· >>= _) (hSimSync A _ none sc (hSyncInit.2 vA vB rfl))

theorem compileCkaDFAtomic_paperBucket_mix_advantage {Pt α : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party →
      IdentityKey) (lam : Pt) (tStar qep q : ℕ) (tL : Option ℕ) (par : Bool)
    (A : α → CryptoGames.SM.Construction.DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart ×
      Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : ∀ o, CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF (A o) q) (hshA : ∀ o,
      SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (A o)) :
    CryptoGames.CKA.advantage (dhScheme Dh) 1 tStar (CryptoVerification.E2E.Signed.advAvg oa fun o =>
      (Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT
      (idOf o) lam qep q tL par).eval (fun _ => A o) ()) =
    CryptoGames.CKA.advantage (dhScheme Dh) 1 tStar (CryptoVerification.E2E.Signed.advAvg oa fun o =>
      CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam 1 qep tL par (A o)) := by
  have hDhEq : ∀ B, CryptoGames.CKA.advantage (dhScheme Dh) 1 tStar B =
    CryptoGames.CKA.advantage (dhSchemeFb Dh) 1 tStar B := fun B => by
    rw [CryptoGames.CKA.advantage_eq_boolDist, CryptoGames.CKA.advantage_eq_boolDist, ckaBranch_dhSchemeFb_eq,
      ckaBranch_dhSchemeFb_eq]
  rw [hDhEq]
  unfold Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.redCKAAuthDFPaperBucketAtomicProg
  dsimp only
  let B0 := (q + 1) * (maxForwardJumps + 1)
  rw [Computational.Proofs.SessionCostedFig8.QuerySubsumes.ckaAdvantage_advAvg_congr (dhSchemeFb Dh) 1 tStar oa
    (fun o => compileCkaDFAtomic_coinSimEquiv ℓ Pt C Dh encPt encT (idOf o) lam hℓ B0
    (CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProg (q + 1) B0 1 qep maxForwardJumps tL par) (A o)),
    CryptoGames.CKA.advantage_eq_boolDist, CryptoGames.CKA.advantage_eq_boolDist,
      CryptoVerification.E2E.Signed.ckaBranch_avg, CryptoVerification.E2E.Signed.ckaBranch_avg,
      CryptoVerification.E2E.Signed.ckaBranch_avg, CryptoVerification.E2E.Signed.ckaBranch_avg]
  have hBr : ∀ b : Bool, (oa >>= fun o =>
    CryptoGames.CKA.branch (dhSchemeFb Dh) 1 tStar b ((CryptoGames.SM.Construction.redCKAAuthDFPaperBucketProg (q +
    1) B0 1 qep maxForwardJumps tL par : CostedReduction
    (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idOf o) lam B0) _ _ _ .unit .unit .bool .bool).eval (fun _ => A o) ())) =
      (oa >>= fun o =>
        CryptoGames.CKA.branch (dhScheme Dh) 1 tStar b
        (CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT (idOf o) maxForwardJumps) lam 1 qep tL par (A o))) := fun b =>
    bind_congr fun o => by
      rw [redCKAAuthDFPaperBucketProg_eval_atomic Dh encPt C ℓ encT (idOf o) lam qep q tL par (A o) (hqA o),
        ckaBranch_redCKAAuthDFPaperBucket_dhSchemeFb_eq Dh (rootPRNG C.F encPt)
        (fsAtomicB C ℓ encT (idOf o) B0) lam 1 tStar qep tL par b (A o),
        redCKAAuthDFPaperBucket_fsAtomicB_eq_lFS (dhScheme Dh) (rootPRNG C.F encPt) C ℓ encT
        (idOf o) lam B0 q 1 qep tL par (Nat.le_refl _) (A o) q (hqA o) (Nat.le_refl q) (hshA o)]
  rw [hBr true, hBr false]

theorem compileCkaDFAtomic_paperBucket_advantage {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (tStar qep q : ℕ) (tL : Option ℕ) (par : Bool)
    (A : CryptoGames.SM.Construction.DeliverForge.AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart ×
      Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hqA : CryptoGames.SM.Construction.DeliverForge.MakesAtMostQueriesDF A q)
      (hshA : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    CryptoGames.CKA.advantage (dhScheme Dh) 1 tStar
      ((Computational.Proofs.SessionCostedFig8.DFProgBucketBounds.redCKAAuthDFPaperBucketAtomicProg Dh encPt C
      ℓ encT idOf lam qep q tL par).eval (fun _ => A) ()) =
    CryptoGames.CKA.advantage (dhScheme Dh) 1 tStar
      (CryptoGames.SM.Construction.DeliverForge.redCKAAuthDFPaperBucket (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par A) := by
  simpa only [CryptoVerification.E2E.Signed.advAvg, liftM_pure, pure_bind] using
    compileCkaDFAtomic_paperBucket_mix_advantage Dh encPt C ℓ hℓ encT (pure PUnit.unit) (fun _ =>
      idOf) lam tStar qep q tL par (fun _ => A) (fun _ => hqA) (fun _ => hshA)

end
end Computational.Proofs.HeadlineV1.Stage2BucketCKASwap

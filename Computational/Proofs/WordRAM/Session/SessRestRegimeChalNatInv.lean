/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase  -- proof-setup: allow-public-import dfHaltedT, dfStepHaltedC, simDeliverForgeInitHaltedC appear in exported signatures
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted  -- proof-setup: allow-public-import simHaltedT, simFig8HaltedInitC, simFig8HaltedRawStepC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef  -- proof-setup: allow-public-import CtNatLt60, F8ChalNatBase, F8ChalNatInv, DFChalNatInv appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8CapNat appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8AnsCap, fig8DFAnsCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import Q_sess, RAMWordWindow, liftSessReC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit  -- proof-setup: allow-public-import DFReach appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import F8Reach appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe  -- proof-setup: allow-public-import HonestSerLeF8, HonestSerLeDF appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fig8ChalAnsA_opCap, dfChalAnsA_opCap, sessOpAnsCap appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8Pres
import Computational.Proofs.WordRAM.Session.OuterDFSimSuppC
import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA
import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename
import ProofLib.Solvers

/-!
# Unified `#51` / `#52` Challenger-Nat Invariant Engine (`SessRestRegimeChalNatInv`, `#22`)

**Not trusted.** Consolidates the answer-aware `gsupp → SuppCA` bridge, shared mirror / chain /
key-schedule `SuppE`/`SuppCA` preservation lemmas, and closed `Extra := HonestSerLe ∧ ChalNatInv`
init/step theorems for both `#51` (`simFig8`) and `#52` (`simDeliverForge`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq healedByE leN maxN maxOptE minN otherE pGet pSet posEq posIdx
  posSender sendsInE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G SessG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp Env Expr GhostStT Iface Ops PK PlainT PtT
  SMTag SMTagDF Sig Ty U32 Var atomicSessionOps atomicSig e2eSessionCodec fig8CtT fig8SmIface
  fig8SmIfaceDF fig8StT lctT liftRen lpubT recvResultT smQT smRT smRrT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed liftC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp sessPureOp)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfHaltedT
  dfRecvArgTH dfSendArgTH dfSendStepHaltedC dfStepHaltedC simDeliverForgeInitHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfRecvInT
  dfRecvOutT dfStepT fwdAnswerC fwdEvalCKSC fwdEvictedE fwdHonestCE fwdHookC fwdMkCE
  fwdOnAcceptC fwdProbeC fwdScAcceptUpdateE fwdScAmbE singletonWk)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (dfSendCorrStateT simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfCorrStepC
  dfPostCorrStateE dfPostSendStateE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (kDecOutT kDecryptAtomicE
  knownSeedDecryptAtomicFastC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8HaltedInitC
  simFig8HaltedRawStepC simFig8HaltedSendHookC simFig8HaltedStepSendC simHaltedStepDispatchC
  simHaltedT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (fig8ReceiveAtomicE
  keptEvalAtomicE sentEvalAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT
  sentEntryT simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (eLet getChainDE ghostAcceptC
  listGetDConstE listSetAtConstE mAcceptE mAfterCorrFastE mB mChall mComp mCorrs mDeleteE
  mEpMgmtE mEpoch mIdx mInTransitE mLeakE mLeaks mMaxAcc mMk mSafeChE mTL mTrans mWin
  pushChainE revealSpkChainsE sOpPure scBase scSetBase srecPos ssAmb ssChains ssHonest ssMir ssMk
  ssPn ssPq ssSetAmb ssSetMirWin ssStopped ssUnackA unconsB)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (corrChainsUpdE corrSomeOutE
  simFig8StepCorrBody simFig8StepCorrC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNew (simFig8RecvNewSpec_of_fwd)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvNewCost (fwdHookInpT
  honestLookupE recvHookInpT recvHookOfBranchesC recvNewEvictedE recvNewInpT recvNewOfFwdC
  recvOutT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSame (simFig8FwdHookSpec
  simFig8RecvSameSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepRecvSameCost (evalCKInpT
  evalCKSAtomicC fwdAnsInpT fwhToAnsInp mkCE onAccBase onAccQ onAccT onAccW onAcceptInpT
  onAcceptPureAtomicC onAnswerInpT onAnswerPureAtomicC semFwdAnswerAtomicC semFwdHookAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (scPostSendAtomicE
  simSendQueryC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (renComp_eq_renameM)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (CtNatLt60 DFChalNatInv F8ChalNatBase
  F8ChalNatInv HonestCtNatLt60 honestCtNatLt60_cons)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (ptStbl sessBaseIface sessPtIface
  sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (wireEval_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFReach)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8Reach)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerF8Pres
  (simFig8HaltedInitC_honestSerLe simFig8HaltedRawStepC_honestSerLe)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeDF HonestSerLeF8
  honestSerLe_nil)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppC (gsupp_liftE_sub_suppE
  gsupp_liftSessReC_sub_suppC gsupp_withBaseSmp sessReSampFn_support_sub'
  wireEval_dropSamplePtC)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA (SuppCA suppC_of_suppCA)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCARename (suppCA_callSub1C
  suppCA_callSub2C suppCA_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppC SuppE
  suppE_eq_eval_of_qFree suppE_eval_of_qFree)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap fig8ChalAnsA_opCap
  sessOpAnsCap)

namespace Computational.Proofs.WordRAM.Session.SessRestRegimeChalNatInv

/-! ## §1. Answer-Aware `gsupp → SuppCA` Bridge & `#51`/`#52` Answer Guards -/

section Engine

private theorem suppE_eq {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    {tbl : OpQTbl O T'} {Γ : List (Ty S₀)} {t : Ty S₀} {e : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : SuppE tbl e ρ v) (hqf : qFree tbl e = true := by rfl) : v = e.eval ρ :=
  suppE_eq_eval_of_qFree tbl e ρ hqf h

private theorem wireEval_wk1_eq' {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a t : Ty S₀} (c : Comp O I₀ Γ t) (x : a.denote)
    (ρ : Env Γ) : wireEval (Comp.wk1 (a := a) c) (.cons x ρ) = wireEval c ρ :=
  wireEval_renameM c _ ρ (.cons x ρ) (fun _ _ => rfl)

private theorem wireEval_rn1_eq' {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b t : Ty S₀} (c : Comp O I₀ (a :: Γ) t)
    (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    wireEval (c.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (.cons x (.cons y ρ)) =
      wireEval c (.cons x ρ) :=
  wireEval_renameM c _ (.cons x ρ) (.cons x (.cons y ρ)) (fun ⦃_⦄ w => by cases w <;> rfl)

private theorem gsupp_liftC_sub_suppCA {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') (A₀ : AnsPred (withOpQ I E tbl stbl)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) {v : t.denote},
      v ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftC I E tbl stbl c) ρ) →
      SuppCA tbl (fun g x y => A₀ (.inr (.inr g)) x y) c ρ v
  | _, _, .ret e, ρ, _, hv => gsupp_liftE_sub_suppE I E tbl stbl A₀ e ρ hv
  | _, _, .bind c k, ρ, _, hv => by
      dsimp only [liftC, wireEval] at hv; obtain ⟨vc, hvc, hv⟩ := mem_gsupp_bind hv
      exact ⟨vc, gsupp_liftC_sub_suppCA I E tbl stbl A₀ c ρ hvc,
        gsupp_liftC_sub_suppCA I E tbl stbl A₀ k (.cons vc ρ) hv⟩
  | _, _, .ite b c d, ρ, _, hv => by
      dsimp only [liftC] at hv; by_cases hqf : qFree tbl b = true
      · rw [hqf] at hv; simp only [↓reduceIte, wireEval] at hv
        refine ⟨b.eval ρ, suppE_eval_of_qFree tbl b ρ hqf, ?_⟩
        split_ifs at hv ⊢ <;> exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ _ ρ hv
      · rw [Bool.eq_false_iff.mpr hqf] at hv; simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨vb, hvb, hv⟩ := mem_gsupp_bind hv
        refine ⟨vb, gsupp_liftE_sub_suppE I E tbl stbl A₀ b ρ hvb, ?_⟩
        cases vb <;> (
          simp only [Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          rw [wireEval_wk1_eq'] at hv; exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ _ ρ hv)
  | _, _, .caseOpt e n s, ρ, _, hv => by
      dsimp only [liftC] at hv; by_cases hqf : qFree tbl e = true
      · rw [hqf] at hv; simp only [↓reduceIte, wireEval] at hv
        refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ hqf, ?_⟩
        cases hOpt : e.eval ρ <;> rw [hOpt] at hv <;> exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ _ _ hv
      · rw [Bool.eq_false_iff.mpr hqf] at hv; simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, gsupp_liftE_sub_suppE I E tbl stbl A₀ e ρ hve, ?_⟩
        cases ve with
        | none =>
            simp only [Expr.eval, Env.get] at hv; rw [wireEval_wk1_eq'] at hv
            exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ _ _ hv
        | some _ =>
            simp only [Expr.eval, Env.get] at hv; rw [wireEval_rn1_eq'] at hv
            exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ _ _ hv
  | _, _, .caseSum e l r, ρ, _, hv => by
      dsimp only [liftC] at hv; by_cases hqf : qFree tbl e = true
      · rw [hqf] at hv; simp only [↓reduceIte, wireEval] at hv
        refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ hqf, ?_⟩
        cases hSum : e.eval ρ <;> rw [hSum] at hv <;> exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ _ _ hv
      · rw [Bool.eq_false_iff.mpr hqf] at hv; simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, gsupp_liftE_sub_suppE I E tbl stbl A₀ e ρ hve, ?_⟩
        cases ve <;> (
          simp only [Expr.eval, Env.get] at hv
          rw [wireEval_rn1_eq'] at hv
          exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ _ _ hv)
  | _, _, .query g e, ρ, _, hv => by
      dsimp only [liftC] at hv; by_cases hqf : qFree tbl e = true
      · rw [hqf] at hv; simp only [↓reduceIte, wireEval] at hv
        exact ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ hqf,
          gsupp_query_inr_subset A₀ (.inr (.inr g)) (e.eval ρ) hv⟩
      · rw [Bool.eq_false_iff.mpr hqf] at hv; simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        exact ⟨ve, gsupp_liftE_sub_suppE I E tbl stbl A₀ e ρ hve,
          gsupp_query_inr_subset A₀ (.inr (.inr g)) ve hv⟩
  | _, _, .sample _ _, _, _, _ | _, _, .iter _ _ _, _, _, _
  | _, _, .findM _ _ _, _, _, _ | _, _, .anyM _ _ _, _, _, _ | _, _, .mapM _ _ _, _, _, _
  | _, _, .consumeFirstM _ _ _ _, _, _, _ | _, _, .foldM _ _ _ _, _, _, _ => trivial

private theorem gsupp_liftSessReC_sub_suppCA {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
    (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp _ A (wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ)) :
    SuppCA (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (fun g x y => A (.inr (.inr g)) x y) c ρ v := by
  have h1 := gsupp_reSampC_subset (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    (fun s x => sessReSampFn_support_sub' hw0 s x) A _ ρ hv
  erw [wireEval_dropSamplePtC] at h1
  exact gsupp_liftC_sub_suppCA (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) A c ρ
    (Eq.mp (congrArg (v ∈ ·) (gsupp_withBaseSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      A _)) h1)

private theorem fig8CapNat_succ_eq : fig8CapNat + 1 = 2 ^ 60 := by decide

private def F8Qa {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (capTag : SMTag → ℕ) (capNat : ℕ) :
    (g : (withAtomicSmp (fig8SmIface ℓ Pt)).Tag) →
      ((withAtomicSmp (fig8SmIface ℓ Pt)).dom g).denote →
      ((withAtomicSmp (fig8SmIface ℓ Pt)).cod g).denote → Prop :=
  fun g x y => Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.fig8ChalAnsA_at (C := C)
    (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w 0 capTag
    capNat (.inr (.inr g)) x y

private def DFQa {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ) :
    (g : (withAtomicSmp (fig8SmIfaceDF ℓ Pt)).Tag) →
      ((withAtomicSmp (fig8SmIfaceDF ℓ Pt)).dom g).denote →
      ((withAtomicSmp (fig8SmIfaceDF ℓ Pt)).cod g).denote → Prop :=
  fun g x y => dfChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) w 0 capTag capNat (.inr (.inr g)) x y

end Engine

/-! ## §2. Shared `SuppE` / `SuppCA` Helpers for Mirror, Chains, `mEpMgmtE`, & Key Schedule -/

section SharedHelpers

variable {ℓ : ℕ} {Pt : Type} {O' : Ops (atomicSig ℓ Pt)} {ι' : Type} {T' : OracleSpec ι'}

private theorem mem_foldr_cons_init {α : Type} (xs init : List α) {z : α}
    (hz : z ∈ xs.foldr (fun x acc => x :: acc) init) : z ∈ xs ∨ z ∈ init := by
  induction xs with
  | nil => exact Or.inr hz
  | cons x xs ih =>
      rcases List.mem_cons.mp hz with rfl | hr
      · exact Or.inl List.mem_cons_self
      · exact (ih hr).imp (List.mem_cons_of_mem _) id

private theorem mem_foldr_filter_local {α : Type} (p : α → List α → Bool) (xs : List α) {z : α}
    (hz : z ∈ xs.foldr (fun x acc => if p x acc then acc else x :: acc) []) : z ∈ xs := by
  induction xs with
  | nil => nomatch hz
  | cons x xs ih =>
      dsimp only [List.foldr] at hz; split_ifs at hz
      · exact List.mem_cons_of_mem _ (ih hz)
      · rcases List.mem_cons.mp hz with rfl | hr <;>
          [exact List.mem_cons_self; exact List.mem_cons_of_mem _ (ih hr)]

private theorem foldr_uncons_mem {t : Ty (atomicSig ℓ Pt)}
    (f : t.denote → (Ty.opt (.prod t (.list t))).denote → (Ty.opt (.prod t (.list t))).denote)
    (hf0 : ∀ x, f x none = some (x, [])) (hfs : ∀ x q, f x (some q) = some (x, q.1 :: q.2))
    (l : List t.denote) {p : (Ty.prod t (.list t)).denote} (h : l.foldr f none = some p) :
    p.1 ∈ l ∧ ∀ z ∈ p.2, z ∈ l := by
  induction l generalizing p with
  | nil => nomatch h
  | cons x xs ih =>
      dsimp only [List.foldr] at h; cases hxs : xs.foldr f none with
      | none => rw [hxs, hf0] at h; cases h; exact ⟨List.mem_cons_self, fun _ hz => nomatch hz⟩
      | some q =>
          rw [hxs, hfs] at h; cases h; obtain ⟨hq1, hq2⟩ := ih hxs
          exact ⟨List.mem_cons_self, fun z hz => List.mem_cons_of_mem _
            ((List.mem_cons.mp hz).elim (· ▸ hq1) (hq2 z))⟩

private theorem suppE_unconsB_some (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (K : ℕ) (xs : Expr O' Γ (.list t)) {ρ : Env Γ}
    {p : (Ty.prod t (.list t)).denote}
    (hq : qFree tbl xs = true) (hv : SuppE tbl (unconsB K xs) ρ (some p)) :
    p.1 ∈ xs.eval ρ ∧ ∀ z ∈ p.2, z ∈ xs.eval ρ := by
  have heq := suppE_eq_eval_of_qFree tbl (unconsB K xs) ρ (by dsimp only [unconsB, qFree]; rw [hq]; rfl) hv
  dsimp only [unconsB, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at heq
  obtain ⟨h1, h2⟩ := foldr_uncons_mem _ (fun _ => rfl) (fun _ _ => rfl) ((xs.eval ρ).take K) heq.symm
  exact ⟨List.mem_of_mem_take h1, fun z hz => List.mem_of_mem_take (h2 z hz)⟩

private theorem suppE_pushChainE (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    (csE : Expr O' Γ (.list (ghostChainT ℓ Pt))) (gE : Expr O' Γ (ghostChainT ℓ Pt))
    {ρ : Env Γ} {csOut : List (ghostChainT ℓ Pt).denote}
    (hv : SuppE tbl (pushChainE csE gE) ρ csOut) :
    ∃ (cs : List (ghostChainT ℓ Pt).denote) (g : (ghostChainT ℓ Pt).denote),
      SuppE tbl csE ρ cs ∧ SuppE tbl gE ρ g ∧ ∀ z ∈ csOut, z ∈ cs ∨ z = g := by
  obtain ⟨_, ⟨cs, g, hcs, hg, rfl⟩, vc, _, hbr⟩ := hv
  let cs1E : Expr O' (.prod (.list (ghostChainT ℓ Pt)) (ghostChainT ℓ Pt) :: Γ)
      (.list (ghostChainT ℓ Pt)) :=
    Expr.foldrB 5 (.fst .v0) (.cons (.snd .v0) .nil) (.cons .v0 .v1)
  let ρc := Env.cons (t := .prod (.list (ghostChainT ℓ Pt)) (ghostChainT ℓ Pt)) (cs, g) ρ
  have hcs1 : ∀ z ∈ cs1E.eval ρc, z ∈ cs ∨ z = g := fun z hz => by
    dsimp only [cs1E, ρc, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hz
    exact (mem_foldr_cons_init _ _ hz).imp List.mem_of_mem_take List.mem_singleton.mp
  refine ⟨cs, g, hcs, hg, ?_⟩
  cases vc
  · rw [suppE_eq hbr]; exact hcs1
  · obtain ⟨vunc, hvunc, hopt⟩ := hbr; cases vunc with
    | none => rw [hopt]; intro _ hz; nomatch hz
    | some p =>
        obtain ⟨_, hp2⟩ := suppE_unconsB_some tbl 6 cs1E rfl hvunc
        rw [suppE_eq hopt]; exact fun z hz => hcs1 z (hp2 z hz)

private theorem suppE_listGetDConstE (tbl : OpQTbl O' T') {t : Ty (atomicSig ℓ Pt)} :
    ∀ (fuel : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
      (xs : Expr O' Γ (.list t)) (idx : Expr O' Γ .nat) (defVal : Expr O' Γ t)
      {ρ : Env Γ} {v : t.denote},
      SuppE tbl (listGetDConstE fuel xs idx defVal) ρ v →
      (∃ l : List t.denote, SuppE tbl xs ρ l ∧ v ∈ l) ∨ SuppE tbl defVal ρ v
  | 0, _, _, _, _, _, _, hv => Or.inr hv
  | fuel + 1, _, xs, idx, defVal, _, _, hv => by
      obtain ⟨_, ⟨l, _, hl, ⟨_, _, _, hdef, rfl⟩, rfl⟩, vunc, hvunc, hopt⟩ := hv
      cases vunc with
      | none => rw [suppE_eq hopt]; exact Or.inr hdef
      | some p =>
          obtain ⟨hp1, hp2⟩ := suppE_unconsB_some tbl (fuel + 1) (.fst .v0) rfl hvunc
          dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hp1 hp2
          obtain ⟨vc, _, hbr⟩ := hopt; cases vc
          · rcases suppE_listGetDConstE tbl fuel (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1))
                (.snd (.snd .v1)) hbr with ⟨_, hp', hmem⟩ | hp'
            · rw [suppE_eq hp'] at hmem; exact Or.inl ⟨l, hl, hp2 _ hmem⟩
            · rw [suppE_eq hp']; exact Or.inr hdef
          · rw [suppE_eq hbr]; exact Or.inl ⟨l, hl, hp1⟩

/-- Pure `qFree` specialization of `listGetDConstE` (`SimDelivForgeQPred52`). -/
theorem qFree_listGetDConstE (tbl : OpQTbl O' T') {t : Ty (atomicSig ℓ Pt)} :
    ∀ (fuel : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
      {xs : Expr O' Γ (.list t)} {idx : Expr O' Γ .nat} {defVal : Expr O' Γ t},
      qFree tbl xs = true → qFree tbl idx = true → qFree tbl defVal = true →
      qFree tbl (listGetDConstE fuel xs idx defVal) = true
  | 0, _, _, _, _, _, _, hd => hd
  | fuel + 1, Γ, _, _, _, hxs, hidx, hd => by
      have hrec := qFree_listGetDConstE tbl fuel (t := t)
        (Γ := .prod t (.list t) :: .prod (.list t) (.prod .nat t) :: Γ)
        (xs := .snd .v0) (idx := .sub (.fst (.snd .v1)) (.nat 1)) (defVal := .snd (.snd .v1)) rfl rfl rfl
      dsimp only [listGetDConstE, eLet, unconsB, Expr.v0, Expr.v1, qFree] at hrec ⊢
      simp only [hxs, hidx, hd, hrec, Bool.and_true]

/-- Evaluation membership/default lemma for `listGetDConstE` (`SimDelivForgeQPred52`). -/
theorem listGetDConstE_mem_or_eq {t : Ty (atomicSig ℓ Pt)} :
    ∀ (fuel : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} (xs : Expr O' Γ (.list t))
      (idx : Expr O' Γ .nat) (defVal : Expr O' Γ t) (ρ : Env Γ),
      (listGetDConstE fuel xs idx defVal).eval ρ ∈ xs.eval ρ ∨
        (listGetDConstE fuel xs idx defVal).eval ρ = defVal.eval ρ
  | 0, _, _, _, _, _ => Or.inr rfl
  | fuel + 1, Γ, xs, idx, defVal, ρ => by
      let Γ0 := .prod (.list t) (.prod .nat t) :: Γ
      let ρ0 : Env Γ0 := .cons (xs.eval ρ, (idx.eval ρ, defVal.eval ρ)) ρ
      have heval : (listGetDConstE (fuel + 1) xs idx defVal).eval ρ =
          (Expr.caseOpt (unconsB (fuel + 1) (.fst .v0)) (.snd (.snd .v0))
            (.ite (.eqN (.fst (.snd .v1)) (.nat 0)) (.fst .v0)
              (listGetDConstE fuel (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1))
                (.snd (.snd .v1))))).eval ρ0 := rfl
      rw [heval]; dsimp only [Expr.eval]
      cases hunc : (unconsB (O' := O') (t := t) (fuel + 1) (.fst .v0)).eval ρ0 with
      | none => exact Or.inr rfl
      | some ht =>
          have hmem := foldr_uncons_mem (t := t) _ (fun _ => rfl) (fun _ _ => rfl)
            ((xs.eval ρ).take (fuel + 1)) hunc
          change (if (idx.eval ρ == 0) = true then ht.1 else _) ∈ _ ∨
            (if (idx.eval ρ == 0) = true then ht.1 else _) = _
          split_ifs
          · exact Or.inl (List.mem_of_mem_take hmem.1)
          · exact (listGetDConstE_mem_or_eq fuel (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1))
              (.snd (.snd .v1)) (.cons (t := .prod t (.list t)) ht ρ0)).imp
              (fun hm => List.mem_of_mem_take (hmem.2 _ hm)) id

private theorem qFree_listSetAtConstE (tbl : OpQTbl O' T') {t : Ty (atomicSig ℓ Pt)} :
    ∀ (fuel : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
      (xs : Expr O' Γ (.list t)) (idx : Expr O' Γ .nat) (val : Expr O' Γ t),
      qFree tbl xs = true → qFree tbl idx = true → qFree tbl val = true →
      qFree tbl (listSetAtConstE fuel xs idx val) = true
  | 0, _, _, _, _, hxs, _, _ => hxs
  | fuel + 1, Γ, _, _, _, hxs, hidx, hval => by
      have ih := qFree_listSetAtConstE tbl fuel
        (Γ := .prod t (.list t) :: .prod (.list t) (.prod .nat t) :: Γ)
        (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1)) (.snd (.snd .v1)) rfl rfl rfl
      dsimp only [listSetAtConstE, eLet, unconsB, qFree]; rw [hxs, hidx, hval, ih]; rfl

private theorem suppE_listSetAtConstE (tbl : OpQTbl O' T') {t : Ty (atomicSig ℓ Pt)} :
    ∀ (fuel : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
      (xs : Expr O' Γ (.list t)) (idx : Expr O' Γ .nat) (val : Expr O' Γ t)
      {ρ : Env Γ} {outL : List t.denote},
      qFree tbl xs = true → qFree tbl idx = true → qFree tbl val = true →
      SuppE tbl (listSetAtConstE fuel xs idx val) ρ outL →
      ∀ z ∈ outL, z ∈ xs.eval ρ ∨ z = val.eval ρ
  | 0, _, xs, _, _, ρ, _, hxs, _, _, hv, _, hz =>
      Or.inl (suppE_eq_eval_of_qFree tbl xs ρ hxs hv ▸ hz)
  | fuel + 1, Γ, xs, idx, val, ρ, _, hxs, _, hval, hv, z, hz => by
      obtain ⟨_, ⟨l, _, hlE, ⟨vidx, vval, _, hvalE, rfl⟩, rfl⟩, vunc, hvunc, hopt⟩ := hv
      have hlEq := suppE_eq_eval_of_qFree tbl xs ρ hxs hlE
      have hvEq := suppE_eq_eval_of_qFree tbl val ρ hval hvalE
      cases vunc with
      | none => rw [hopt] at hz; nomatch hz
      | some p =>
          obtain ⟨hp1, hp2⟩ := suppE_unconsB_some tbl (fuel + 1) (.fst .v0) rfl hvunc
          dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hp1 hp2
          let ρs := Env.cons (t := .prod t (.list t)) p
            (Env.cons (t := .prod (.list t) (.prod .nat t)) (l, (vidx, vval)) ρ)
          obtain ⟨vc, _, hbr⟩ := hopt; cases vc
          · let tailE : Expr O' (.prod t (.list t) :: .prod (.list t) (.prod .nat t) :: Γ) (.list t) :=
              listSetAtConstE fuel (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1)) (.snd (.snd .v1))
            have hqRec := qFree_listSetAtConstE tbl fuel
              (Γ := .prod t (.list t) :: .prod (.list t) (.prod .nat t) :: Γ)
              (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1)) (.snd (.snd .v1)) rfl rfl rfl
            rw [suppE_eq_eval_of_qFree tbl (.cons (.fst .v0) tailE) ρs
              (by dsimp only [qFree, Expr.v0]; rw [hqRec]; rfl) hbr] at hz
            dsimp only [ρs, Expr.eval, Expr.v0, Env.get_cons_zero] at hz
            rcases List.mem_cons.mp hz with rfl | hrest
            · exact Or.inl (hlEq ▸ hp1)
            · rcases suppE_listSetAtConstE tbl fuel (.snd .v0) (.sub (.fst (.snd .v1)) (.nat 1))
                (.snd (.snd .v1)) (ρ := ρs) rfl rfl rfl
                (suppE_eval_of_qFree tbl tailE ρs hqRec) z hrest with hm | hev
              · exact Or.inl (hlEq ▸ hp2 z hm)
              · exact Or.inr (hvEq ▸ hev)
          · rw [suppE_eq hbr] at hz
            rcases List.mem_cons.mp hz with rfl | hrest <;>
              [exact Or.inr hvEq; exact Or.inl (hlEq ▸ hp2 z hrest)]

private theorem ghostAcceptC_suppCA_epoch {ι : Type} {T : OracleSpec ι}
    {I' : Iface (atomicSig ℓ Pt) T} (tbl : OpQTbl O' T')
    (Qa : (g : I'.Tag) → (I'.dom g).denote → (I'.cod g).denote → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} (gE : Expr O' Γ (ghostChainT ℓ Pt))
    (iE : Expr O' Γ .nat) {ρ : Env Γ} {gOut : (ghostChainT ℓ Pt).denote}
    (hv : SuppCA tbl Qa (ghostAcceptC I' gE iE) ρ gOut) :
    ∃ vg : (ghostChainT ℓ Pt).denote, SuppE tbl gE ρ vg ∧ gOut.2.1 = vg.2.1 := by
  obtain ⟨_, ⟨vg, _, hgE, _, rfl⟩, vc, _, hbr⟩ := hv
  cases vc <;> (obtain ⟨_, _, _, _, _, hp, rfl⟩ := hbr; rw [suppE_eq hp]; exact ⟨vg, hgE, rfl⟩)

private theorem suppE_pGet (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {mE : Expr O' Γ (.prod t t)} {pE : Expr O' Γ .bool}
    {ρ : Env Γ} {out : t.denote} (hv : SuppE tbl (pGet mE pE) ρ out) :
    ∃ vm : (Ty.prod t t).denote, SuppE tbl mE ρ vm ∧ (out = vm.1 ∨ out = vm.2) := by
  obtain ⟨_, ⟨vm, _, hm, _, rfl⟩, vc, _, hbr⟩ := hv
  cases vc <;> (rw [suppE_eq hbr]; first | exact ⟨vm, hm, Or.inl rfl⟩ | exact ⟨vm, hm, Or.inr rfl⟩)

private theorem suppE_pSet (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {mE : Expr O' Γ (.prod t t)} {pE : Expr O' Γ .bool}
    {vE : Expr O' Γ t} {ρ : Env Γ} {out : (Ty.prod t t).denote}
    (hv : SuppE tbl (pSet mE pE vE) ρ out) :
    ∃ (vm : (Ty.prod t t).denote) (vv : t.denote),
      SuppE tbl mE ρ vm ∧ SuppE tbl vE ρ vv ∧ (out = (vv, vm.2) ∨ out = (vm.1, vv)) := by
  obtain ⟨_, ⟨vm, _, hm, ⟨_, vv, _, hv0, rfl⟩, rfl⟩, vc, _, hbr⟩ := hv
  cases vc <;> (rw [suppE_eq hbr]; first | exact ⟨vm, vv, hm, hv0, Or.inl rfl⟩ | exact ⟨vm, vv, hm, hv0, Or.inr rfl⟩)

private theorem suppE_maxN (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {aE bE : Expr O' Γ .nat} {ρ : Env Γ} {out : ℕ} (hv : SuppE tbl (maxN aE bE) ρ out) :
    ∃ va vb : ℕ, SuppE tbl aE ρ va ∧ SuppE tbl bE ρ vb ∧ (out = va ∨ out = vb) := by
  obtain ⟨_, ⟨va, vb, ha, hb, rfl⟩, vc, _, hbr⟩ := hv
  cases vc <;> (rw [suppE_eq hbr]; first | exact ⟨va, vb, ha, hb, Or.inl rfl⟩ | exact ⟨va, vb, ha, hb, Or.inr rfl⟩)

private theorem suppE_ssMk (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {mir pq pn ua hon ch am st} {ρ : Env Γ} {b : (simBaseT ℓ Pt).denote}
    (hv : SuppE tbl (ssMk mir pq pn ua hon ch am st) ρ b) :
    SuppE tbl mir ρ b.1 ∧ SuppE tbl hon ρ b.2.2.2.2.1 ∧ SuppE tbl ch ρ b.2.2.2.2.2.1 := by
  obtain ⟨_, _, hmir, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, hhon, ⟨_, _, hch, _, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv
  exact ⟨hmir, hhon, hch⟩

private theorem suppE_mMk (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {b win ep idx tL trs chall comp ma leaks corrs} {ρ : Env Γ} {m : (simMirT ℓ Pt).denote}
    (hv : SuppE tbl (mMk b win ep idx tL trs chall comp ma leaks corrs) ρ m) :
    SuppE tbl ep ρ m.2.2.1 ∧ SuppE tbl trs ρ m.2.2.2.2.2.1 := by
  obtain ⟨_, _, _, ⟨_, _, _, ⟨_, _, hep, ⟨_, _, _, ⟨_, _, _, ⟨_, _, htrs, _, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv
  exact ⟨hep, htrs⟩

private theorem suppE_ssMir (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {sE : Expr O' Γ (simBaseT ℓ Pt)} {ρ : Env Γ} {m : (simMirT ℓ Pt).denote}
    (hv : SuppE tbl (ssMir sE) ρ m) : ∃ s, SuppE tbl sE ρ s ∧ m = s.1 := by
  obtain ⟨s, hs, rfl⟩ := hv; exact ⟨s, hs, rfl⟩

private theorem suppE_ssHonest (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {sE : Expr O' Γ (simBaseT ℓ Pt)} {ρ : Env Γ}
    {hon : (Ty.list (.prod (B (ℓ := ℓ) (Pt := Pt) 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)))).denote}
    (hv : SuppE tbl (ssHonest sE) ρ hon) : ∃ s, SuppE tbl sE ρ s ∧ hon = s.2.2.2.2.1 := by
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv; exact ⟨s, hs, rfl⟩

private theorem suppE_ssChains (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {sE : Expr O' Γ (simBaseT ℓ Pt)} {ρ : Env Γ}
    {ch : (Ty.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))).denote}
    (hv : SuppE tbl (ssChains sE) ρ ch) : ∃ s, SuppE tbl sE ρ s ∧ ch = s.2.2.2.2.2.1 := by
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv; exact ⟨s, hs, rfl⟩

private theorem suppE_mEpoch (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {mE : Expr O' Γ (simMirT ℓ Pt)} {ρ : Env Γ} {ep : ℕ × ℕ}
    (hv : SuppE tbl (mEpoch mE) ρ ep) : ∃ m, SuppE tbl mE ρ m ∧ ep = m.2.2.1 := by
  obtain ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩ := hv; exact ⟨m, hm, rfl⟩

private theorem suppE_mTrans (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {mE : Expr O' Γ (simMirT ℓ Pt)} {ρ : Env Γ} {trs : List (simRecT ℓ Pt).denote}
    (hv : SuppE tbl (mTrans mE) ρ trs) : ∃ m, SuppE tbl mE ρ m ∧ trs = m.2.2.2.2.2.1 := by
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hv; exact ⟨m, hm, rfl⟩

private theorem suppE_ssSetMirWin_f8ChalNat [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {qep : ℕ} {sE : Expr O' Γ (simBaseT ℓ Pt)} {ρ : Env Γ}
    {b : (simBaseT ℓ Pt).denote} (hv : SuppE tbl (ssSetMirWin sE) ρ b)
    (hInp : ∀ s, SuppE tbl sE ρ s → F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep s) :
    F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep b := by
  obtain ⟨s, hs, hbody⟩ := hv; obtain ⟨hmir, hhon, hch⟩ := suppE_ssMk tbl hbody
  obtain ⟨_, ⟨m0, _, hm0, _, rfl⟩, hmBody⟩ := hmir; obtain ⟨hep, htrs⟩ := suppE_mMk tbl hmBody
  dsimp only [F8ChalNatBase]
  rw [suppE_eq hep, suppE_eq htrs, suppE_eq hm0, suppE_eq hhon, suppE_eq hch]
  exact hInp s hs

private theorem suppE_ssSetAmb [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {sE : Expr O' Γ (simBaseT ℓ Pt)} {aE : Expr O' Γ .nat}
    {ρ : Env Γ} {b : (simBaseT ℓ Pt).denote} (hv : SuppE tbl (ssSetAmb sE aE) ρ b) :
    ∃ s : (simBaseT ℓ Pt).denote, SuppE tbl sE ρ s ∧
      b.1 = s.1 ∧ b.2.2.2.2.1 = s.2.2.2.2.1 ∧ b.2.2.2.2.2.1 = s.2.2.2.2.2.1 := by
  obtain ⟨_, ⟨s, _, hs, _, rfl⟩, hbody⟩ := hv
  obtain ⟨hmir, hhon, hch⟩ := suppE_ssMk tbl hbody
  exact ⟨s, hs, suppE_eq hmir, suppE_eq hhon, suppE_eq hch⟩

private theorem suppE_scSetBase [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {sCE : Expr O' Γ (simFullT ℓ Pt)}
    {bE : Expr O' Γ (simBaseT ℓ Pt)} {ρ : Env Γ} {sC : (simFullT ℓ Pt).denote}
    (hv : SuppE tbl (scSetBase sCE bE) ρ sC) :
    ∃ b : (simBaseT ℓ Pt).denote, SuppE tbl bE ρ b ∧ sC.1 = b := by
  obtain ⟨_, ⟨_, b, _, hb, rfl⟩, _, _, hp, _, rfl⟩ := hv; rw [suppE_eq hp]; exact ⟨b, hb, rfl⟩

private theorem suppE_mAcceptE [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (Lq qep : ℕ) {mE : Expr O' Γ (simMirT ℓ Pt)}
    {qE : Expr O' Γ .bool} {posE : Expr O' Γ (.prod .bool (.prod .nat .nat))} {ρ : Env Γ}
    {mOut : (simMirT ℓ Pt).denote} (hv : SuppE tbl (mAcceptE Lq mE qE posE) ρ mOut)
    (hm : ∀ m0 : (simMirT ℓ Pt).denote, SuppE tbl mE ρ m0 →
      (m0.2.2.1.1 ≤ qep + 1 ∧ m0.2.2.1.2 ≤ qep + 1) ∧ ∀ r ∈ m0.2.2.2.2.2.1, r.1.2.1 ≤ qep)
    (hpos : ∀ vp : Bool × ℕ × ℕ, SuppE tbl posE ρ vp → vp.2.1 ≤ qep + 1) :
    (mOut.2.2.1.1 ≤ qep + 1 ∧ mOut.2.2.1.2 ≤ qep + 1) ∧ ∀ r ∈ mOut.2.2.2.2.2.1, r.1.2.1 ≤ qep := by
  obtain ⟨_, ⟨mDel, _, hmDel, ⟨_, vpos, _, hvpos, rfl⟩, rfl⟩, hbody⟩ := hv
  obtain ⟨m0, hm0, hDelEp, hDelSub⟩ : ∃ m0, SuppE tbl mE ρ m0 ∧
      mDel.2.2.1 = m0.2.2.1 ∧ ∀ r ∈ mDel.2.2.2.2.2.1, r ∈ m0.2.2.2.2.2.1 := by
    obtain ⟨_, ⟨m0, vp, hm0, _, rfl⟩, hbd⟩ := hmDel; obtain ⟨hep, htrs⟩ := suppE_mMk tbl hbd
    let foldE : Expr O' (.prod (simMirT ℓ Pt) (.prod .bool (.prod .nat .nat)) :: Γ)
        (.list (simRecT ℓ Pt)) :=
      Expr.foldrB Lq (mTrans (.fst .v0)) .nil (.ite (posEq (srecPos .v0) (.snd .v2)) .v1 (.cons .v0 .v1))
    have htrsEq := suppE_eq_eval_of_qFree tbl foldE (.cons (m0, vp) ρ) rfl htrs
    refine ⟨m0, hm0, suppE_eq hep, fun r hr => ?_⟩
    rw [htrsEq] at hr; dsimp only [foldE, Expr.eval, mTrans, Expr.v0, Expr.v1, Env.get] at hr
    exact List.mem_of_mem_take (mem_foldr_filter_local _ _ hr)
  obtain ⟨⟨hEA, hEB⟩, hTr⟩ := hm m0 hm0; have hvposLe := hpos vpos hvpos
  obtain ⟨hep, htrs⟩ := suppE_mMk tbl hbody
  have htrsEq : mOut.2.2.2.2.2.1 = mDel.2.2.2.2.2.1 := suppE_eq htrs
  obtain ⟨vm, vmax, hvm, hvmax, hepCases⟩ := suppE_pSet tbl hep
  have hvmEq : vm = mDel.2.2.1 := suppE_eq hvm
  obtain ⟨va, vb, hva, hvb, hmaxCases⟩ := suppE_maxN tbl hvmax
  obtain ⟨vm', hvm', hpgetCases⟩ := suppE_pGet tbl hva
  have hvm'Eq : vm' = mDel.2.2.1 := suppE_eq hvm'; have hvbEq : vb = vpos.2.1 := suppE_eq hvb
  have hvaLe : va ≤ qep + 1 := by
    rw [hvm'Eq, hDelEp] at hpgetCases; rcases hpgetCases with rfl | rfl <;> assumption
  have hvmaxLe : vmax ≤ qep + 1 := by rcases hmaxCases with rfl | rfl <;> [exact hvaLe; exact hvbEq ▸ hvposLe]
  refine ⟨?_, fun r hr => hTr r (hDelSub r (htrsEq ▸ hr))⟩
  rw [hvmEq, hDelEp] at hepCases
  rcases hepCases with h | h <;> rw [h] <;> [exact ⟨hvmaxLe, hEB⟩; exact ⟨hEA, hvmaxLe⟩]

private theorem suppE_ssAcceptUpdate_f8ChalNat [DecidableEq Pt] [Zero Pt] (tbl : OpQTbl O' T')
    {Γ : List (Ty (atomicSig ℓ Pt))} (Lq qep : ℕ) {sE : Expr O' Γ (simBaseT ℓ Pt)}
    {qE : Expr O' Γ .bool} {posE : Expr O' Γ (.prod .bool (.prod .nat .nat))}
    {csE : Expr O' Γ (.list (ghostChainT ℓ Pt))} {pq'E : Expr O' Γ (B 32)} {ρ : Env Γ}
    {bOut : (simBaseT ℓ Pt).denote}
    (hv : SuppE tbl (ssMk (mAcceptE Lq (ssMir sE) qE posE) (pSet (ssPq sE) qE pq'E)
      (ssPn sE) (.and (ssUnackA sE) qE) (ssHonest sE) (pSet (ssChains sE) qE csE)
      (ssAmb sE) (ssStopped sE)) ρ bOut)
    (hBase : ∀ s, SuppE tbl sE ρ s → F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep s)
    (hpos : ∀ vp, SuppE tbl posE ρ vp → vp.2.1 ≤ qep + 1)
    (hcs : ∀ cs, SuppE tbl csE ρ cs → ∀ g ∈ cs, g.2.1 < 2 ^ 60) :
    F8ChalNatBase (ℓ := ℓ) (Pt := Pt) qep bOut := by
  obtain ⟨hmir, hhon, hch⟩ := suppE_ssMk tbl hv
  obtain ⟨hEp, hTr⟩ := suppE_mAcceptE tbl Lq qep hmir
    (fun _ hm0 => by obtain ⟨s, hs, rfl⟩ := suppE_ssMir tbl hm0; exact ⟨(hBase s hs).1, (hBase s hs).2.1⟩) hpos
  obtain ⟨sH, hsH, hhonEq⟩ := suppE_ssHonest tbl hhon
  obtain ⟨vch, vcs, hvch, hvcs, hchCases⟩ := suppE_pSet tbl hch
  obtain ⟨sC, hsC, hvchEq⟩ := suppE_ssChains tbl hvch
  obtain ⟨_, _, hCA, hCB, _⟩ := hBase sC hsC; rw [hvchEq] at hchCases
  rcases hchCases with h | h <;>
    [exact ⟨hEp, hTr, h ▸ hcs vcs hvcs, h ▸ hCB, hhonEq ▸ (hBase sH hsH).2.2.2.2⟩;
     exact ⟨hEp, hTr, h ▸ hCA, h ▸ hcs vcs hvcs, hhonEq ▸ (hBase sH hsH).2.2.2.2⟩]

private theorem suppE_getChainDE_epoch_lt60 (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {qep : ℕ} (bE : Expr O' Γ (simBaseT ℓ Pt)) (qBE : Expr O' Γ .bool) (ciE : Expr O' Γ .nat)
    {ρ : Env Γ} {g : (ghostChainT ℓ Pt).denote}
    (hb : ∀ b, SuppE tbl bE ρ b → F8ChalNatBase qep b)
    (hv : SuppE tbl (getChainDE (pGet (ssChains bE) qBE) ciE) ρ g) : g.2.1 < 2 ^ 60 := by
  rcases suppE_listGetDConstE tbl 5 _ _ _ hv with ⟨vcs, hvcs, hmem⟩ | hdef
  · obtain ⟨vch, hvch, hside⟩ := suppE_pGet tbl hvcs
    obtain ⟨b, hb0, rfl⟩ := suppE_ssChains tbl hvch
    rcases hside with rfl | rfl <;> [exact (hb b hb0).2.2.1 g hmem; exact (hb b hb0).2.2.2.1 g hmem]
  · rw [suppE_eq hdef]; exact Nat.two_pow_pos 60

private def MirPostEpMgmt (qep : ℕ) (qB : Bool) (s₁ : (simMirT ℓ Pt).denote) : Prop :=
  (s₁.2.2.1.1 ≤ qep + 1 ∧ s₁.2.2.1.2 ≤ qep + 1) ∧
  (if qB then s₁.2.2.1.2 else s₁.2.2.1.1) ≤ qep ∧ (∀ r ∈ s₁.2.2.2.2.2.1, r.1.2.1 ≤ qep)

private theorem qFree_mEpMgmtE (tbl : OpQTbl O' T') (qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : Expr O' Γ (simMirT ℓ Pt)) (p bad : Expr O' Γ .bool)
    (hs : qFree tbl s = true) (hp : qFree tbl p = true) (hbad : qFree tbl bad = true) :
    qFree tbl (mEpMgmtE qep s p bad) = true := by
  simp [mEpMgmtE, mLeakE, mSafeChE, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
    mMaxAcc, mLeaks, mCorrs, eLet, sendsInE, healedByE, maxOptE, leN, maxN, pGet, pSet, qFree,
    Expr.v0, Expr.v1, hs, hp, hbad]

private theorem mirPostEpMgmt_of_suppE (tbl : OpQTbl O' T') (qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {s : Expr O' Γ (simMirT ℓ Pt)} {p bad : Expr O' Γ .bool}
    {ρ : Env Γ} {s₁ : (simMirT ℓ Pt).denote}
    (hsupp : SuppE tbl (mEpMgmtE qep s p bad) ρ (some s₁))
    (hs : qFree tbl s = true) (hp : qFree tbl p = true) (hbad : qFree tbl bad = true)
    (hEp : (s.eval ρ).2.2.1.1 ≤ qep + 1 ∧ (s.eval ρ).2.2.1.2 ≤ qep + 1)
    (hTr : ∀ r ∈ (s.eval ρ).2.2.2.2.2.1, r.1.2.1 ≤ qep) :
    MirPostEpMgmt (ℓ := ℓ) (Pt := Pt) qep (p.eval ρ) s₁ := by
  have hep := (suppE_eq_eval_of_qFree tbl _ ρ (qFree_mEpMgmtE tbl qep s p bad hs hp hbad) hsupp).symm
  let Γ0 : List (Ty (atomicSig ℓ Pt)) := .prod (simMirT ℓ Pt) (.prod .bool .bool) :: Γ
  let s0 : Expr O' Γ0 (simMirT ℓ Pt) := .fst .v0
  let p0 : Expr O' Γ0 .bool := .fst (.snd .v0)
  let bad0 : Expr O' Γ0 .bool := .snd (.snd .v0)
  let epNext : Expr O' Γ0 .nat := .add (pGet (mEpoch s0) p0) (.nat 1)
  let updMir : Expr O' (simMirT ℓ Pt :: Γ0) (simMirT ℓ Pt) :=
    mMk (mB .v0) (mWin .v0)
      (pSet (mEpoch .v0) (.fst (.snd .v1)) (.add (pGet (mEpoch .v0) (.fst (.snd .v1))) (.nat 1)))
      (pSet (mIdx .v0) (.fst (.snd .v1)) (.nat 0))
      (mTL .v0) (mTrans .v0) (mChall .v0) (mComp .v0) (mMaxAcc .v0) (mLeaks .v0) (mCorrs .v0)
  change (Expr.ite (sendsInE p0 epNext)
      (.ite (.lt (.nat qep) epNext) .none
        (eLet (.ite (.and bad0 (.not (mSafeChE s0 p0))) (mLeakE s0 epNext) s0) (.some updMir)))
      (.ite (.lt (.nat qep) (pGet (mEpoch s0) p0)) .none (.some s0))).eval
      (.cons (s.eval ρ, (p.eval ρ, bad.eval ρ)) ρ) = some s₁ at hep
  generalize s.eval ρ = mir at hEp hTr hep; generalize p.eval ρ = qB at hep ⊢
  generalize bad.eval ρ = badB at hep; let ρ0 : Env Γ0 := .cons (mir, (qB, badB)) ρ
  change (Expr.ite (sendsInE p0 epNext)
      (.ite (.lt (.nat qep) epNext) .none
        (eLet (.ite (.and bad0 (.not (mSafeChE s0 p0))) (mLeakE s0 epNext) s0) (.some updMir)))
      (.ite (.lt (.nat qep) (pGet (mEpoch s0) p0)) .none (.some s0))).eval ρ0 = some s₁ at hep
  have hGetEp : (pGet (mEpoch s0) p0).eval ρ0 = (if qB = true then mir.2.2.1.2 else mir.2.2.1.1) := by
    dsimp only [ρ0, s0, p0, pGet, mEpoch, Expr.eval, Expr.v0, Env.get]; cases qB <;> rfl
  cases hSend : (sendsInE p0 epNext).eval ρ0
  · simp only [Expr.eval, hSend, Bool.false_eq_true, ↓reduceIte, hGetEp] at hep
    by_cases hLt : qep < (if qB = true then mir.2.2.1.2 else mir.2.2.1.1)
    · simp only [decide_eq_true hLt, ↓reduceIte] at hep; nomatch hep
    · simp only [decide_eq_false hLt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hep
      subst hep; cases qB <;> exact ⟨hEp, Nat.not_lt.mp hLt, hTr⟩
  · have hEpNext : epNext.eval ρ0 = (if qB = true then mir.2.2.1.2 else mir.2.2.1.1) + 1 := by
      change (pGet (mEpoch s0) p0).eval ρ0 + 1 = _; rw [hGetEp]
    simp only [Expr.eval, eLet, hSend, ↓reduceIte, hEpNext] at hep
    by_cases hLt : qep < (if qB = true then mir.2.2.1.2 else mir.2.2.1.1) + 1
    · simp only [decide_eq_true hLt, ↓reduceIte] at hep; nomatch hep
    · simp only [decide_eq_false hLt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hep
      let sL : (simMirT ℓ Pt).denote :=
        if (bad0.eval ρ0 && !(mSafeChE s0 p0).eval ρ0) = true then (mLeakE s0 epNext).eval ρ0
        else s0.eval ρ0
      have hsLEp : sL.2.2.1 = mir.2.2.1 := by dsimp only [sL]; split_ifs <;> rfl
      have hsLTr : sL.2.2.2.2.2.1 = mir.2.2.2.2.2.1 := by dsimp only [sL]; split_ifs <;> rfl
      rw [← hep]; change MirPostEpMgmt qep qB (updMir.eval (.cons sL ρ0))
      have hEpoch' : (updMir.eval (.cons sL ρ0)).2.2.1 =
          (if qB = true then (mir.2.2.1.1, mir.2.2.1.2 + 1) else (mir.2.2.1.1 + 1, mir.2.2.1.2)) := by
        simp only [updMir, ρ0, mMk, pSet, pGet, mEpoch, Expr.eval, Expr.v0, Expr.v1,
          Env.get_cons_zero, Env.get_cons_succ, hsLEp]; cases qB <;> rfl
      have hTr' : (updMir.eval (.cons sL ρ0)).2.2.2.2.2.1 = mir.2.2.2.2.2.1 := hsLTr
      dsimp only [MirPostEpMgmt]; cases qB <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hLt hEpoch' ⊢; rw [hEpoch', hTr']
         first | exact ⟨⟨Nat.le_succ_of_le (Nat.not_lt.mp hLt), hEp.2⟩, Nat.not_lt.mp hLt, hTr⟩
               | exact ⟨⟨hEp.1, Nat.le_succ_of_le (Nat.not_lt.mp hLt)⟩, Nat.not_lt.mp hLt, hTr⟩)

private theorem suppE_revealSpkChainsE_nat (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {csE : Expr O' Γ (.list (ghostChainT ℓ Pt))} {pkE : Expr O' Γ (PK (ℓ := ℓ) (Pt := Pt))}
    {ρ : Env Γ} {c1 : (Ty.list (ghostChainT ℓ Pt)).denote}
    (h1 : SuppE tbl (revealSpkChainsE csE pkE) ρ c1) (hqf : qFree tbl csE = true)
    (hA : ∀ g ∈ csE.eval ρ, g.2.1 < 2 ^ 60) : ∀ g ∈ c1, g.2.1 < 2 ^ 60 := by
  obtain ⟨_, ⟨vcs, _, hcs, _, rfl⟩, hmap⟩ := h1
  rw [suppE_eq_eval_of_qFree tbl _ _ hqf hcs] at hmap; rw [suppE_eq hmap]
  intro g hg; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
  have hx' := hA x (List.mem_of_mem_take hx); rcases x with ⟨k, _⟩; cases k <;> exact hx'

private theorem suppE_mAfterCorrFastE_nat (tbl : OpQTbl O' T') {Γ : List (Ty (atomicSig ℓ Pt))}
    {Lq : ℕ} {sE : Expr O' Γ (simMirT ℓ Pt)} {pE : Expr O' Γ .bool} {ρ : Env Γ}
    {vm : (simMirT ℓ Pt).denote} (hv : SuppE tbl (mAfterCorrFastE Lq sE pE) ρ vm)
    (hqf : qFree tbl sE = true) :
    vm.2.2.1 = (sE.eval ρ).2.2.1 ∧ vm.2.2.2.2.2.1 = (sE.eval ρ).2.2.2.2.2.1 := by
  obtain ⟨_, ⟨m₀, _, hm₀, _, rfl⟩, _, _, hmk⟩ := hv
  rw [suppE_eq_eval_of_qFree tbl _ _ hqf hm₀] at hmk
  obtain ⟨hep, htr⟩ := suppE_mMk tbl hmk; exact ⟨suppE_eq hep, suppE_eq htr⟩

private theorem suppCA_renComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (tbl : OpQTbl O T')
    (Qa : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → Prop)
    {Γ Δ : List (Ty S₀)} (f : ∀ {u}, Var Γ u → Var Δ u) {t : Ty S₀} (c : Comp O I Γ t)
    {ρ₁ : Env Γ} {ρ₂ : Env Δ} (hf : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (f v) = ρ₁.get v)
    {v : t.denote} (hv : SuppCA tbl Qa (renComp f c) ρ₂ v) : SuppCA tbl Qa c ρ₁ v := by
  rw [renComp_eq_renameM] at hv; exact suppCA_renameM tbl Qa c hf hv

private theorem f8ChalNat_of_init_base {qep : ℕ} {b : (simBaseT ℓ Pt).denote}
    (h1 : b.1.2.2.1 = (0, 0)) (h2 : b.1.2.2.2.2.2.1 = [])
    (h3 : b.2.2.2.2.1 = []) (h4 : b.2.2.2.2.2.1 = ([(none, (0, (0, [])))], [])) :
    F8ChalNatBase qep b := by
  dsimp only [F8ChalNatBase]; rw [h1, h2, h3, h4]
  refine ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ h => absurd h List.not_mem_nil, fun g hg => ?_,
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  rcases List.mem_singleton.mp hg with rfl; exact Nat.two_pow_pos 60

private theorem not_decide_false {p : Prop} [Decidable p] (h : false = !decide p) : p := by
  cases hp : decide p <;> [rw [hp] at h; exact of_decide_eq_true hp]; cases h

end SharedHelpers

section SharedKeySchedule

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ι' : Type} {T' : OracleSpec ι'}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

private theorem suppE_fig8ReceiveAtomicE_epoch_le (tbl : OpQTbl AOps T')
    (idA idB : IdentityKey) (B0 B_cap : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (stE : Expr AOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt)))
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    {ρ : Env Γ} {stOut : (fig8StT (ℓ := ℓ) (Pt := Pt)).denote} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppE tbl (fig8ReceiveAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB B0 B_cap stE cE) ρ (some (stOut, r))) :
    ∃ vc : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, SuppE tbl cE ρ vc ∧ r.1 ≤ vc.1.1 := by
  obtain ⟨_, ⟨_, vc, _, hvc, rfl⟩, vb, _, hite⟩ := hv; cases vb
  · obtain ⟨_ | _, _, hopt1⟩ := hite; cases hopt1
    obtain ⟨_ | _, _, hopt2⟩ := hopt1; cases hopt2
    obtain ⟨_ | _, _, hopt3⟩ := hopt2; cases hopt3
    obtain ⟨_, ⟨_, _, _, ⟨vtOut, _, hvtOut, _, rfl⟩, rfl⟩, hsome⟩ := hopt3
    injection hsome with hpair; injection hpair with _ hrEq; subst hrEq
    refine ⟨vc, hvc, ?_⟩; rw [suppE_eq hvtOut]
    change (if decide (vc.1.1 < B_cap) = true then vc.1.1 else B_cap) ≤ vc.1.1
    cases hlt : decide (vc.1.1 < B_cap)
    · exact Nat.le_of_not_lt (of_decide_eq_false hlt)
    · exact le_rfl
  · cases hite

private theorem suppE_keptEvalAtomicE_epoch_le (tbl : OpQTbl AOps T')
    (idA idB : IdentityKey) (T B_cap : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr AOps Γ (keptT ℓ Pt)) (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    {ρ : Env Γ} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppE tbl (keptEvalAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB T B_cap kE cE) ρ (some (some r))) :
    ∃ vc : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, SuppE tbl cE ρ vc ∧ r.1 ≤ vc.1.1 := by
  obtain ⟨_, ⟨_, vc, _, hvc, rfl⟩, vfull?, _, hopt1⟩ := hv; cases vfull? with
  | none =>
      obtain ⟨_ | _, _, hopt2⟩ := hopt1; cases hopt2
      obtain ⟨_, ⟨vfs?, _, hopt3⟩, hsomeO⟩ := hopt2; injection hsomeO with hI; subst hI
      cases vfs? with | none => cases hopt3 | some _ => ?_
      obtain ⟨_, ⟨_, _, hp2, _, rfl⟩, hsomeI⟩ := hopt3; have h2 := suppE_eq hp2; subst h2
      injection hsomeI with hrEq; subst hrEq; exact ⟨vc, hvc, le_rfl⟩
  | some _ =>
      obtain ⟨_, ⟨vf8?, hf8, hopt2⟩, hsomeO⟩ := hopt1; injection hsomeO with hI; subst hI
      cases vf8? with | none => cases hopt2 | some _ => ?_
      obtain ⟨_, hvf8, hsomeI⟩ := hopt2; have h2 := suppE_eq hvf8; subst h2
      injection hsomeI with hrEq; subst hrEq
      obtain ⟨_, hp1, hle⟩ := suppE_fig8ReceiveAtomicE_epoch_le tbl idA idB T B_cap _ _ hf8
      rw [suppE_eq hp1] at hle; exact ⟨vc, hvc, hle⟩

private theorem suppE_sentEvalAtomicE_epoch_le (tbl : OpQTbl AOps T')
    (idA idB : IdentityKey) (L B_cap : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (sentE : Expr AOps Γ (.list (sentEntryT ℓ Pt)))
    (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) {ρ : Env Γ} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppE tbl (sentEvalAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L B_cap sentE cE c'E) ρ (some (some r))) :
    ∃ vc' : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, SuppE tbl c'E ρ vc' ∧ r.1 ≤ vc'.1.1 := by
  obtain ⟨_, ⟨_, _, _, ⟨_, vc', _, hvc', rfl⟩, rfl⟩, _ | _, _, hopt1⟩ := hv; cases hopt1
  obtain ⟨_, ⟨vfs?, _, hopt2⟩, hsomeO⟩ := hopt1; injection hsomeO with hI; subst hI
  cases vfs? with | none => cases hopt2 | some _ => ?_
  obtain ⟨_, ⟨_, _, hp2, _, rfl⟩, hsomeI⟩ := hopt2; have h2 := suppE_eq hp2; subst h2
  injection hsomeI with hrEq; subst hrEq; exact ⟨vc', hvc', le_rfl⟩

private theorem suppE_kDecryptAtomicE_epoch_le (tbl : OpQTbl AOps T')
    (idA idB : IdentityKey) (B_cap : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B (ℓ := ℓ) (Pt := Pt) 32))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (seedE : Expr AOps Γ (B (ℓ := ℓ) (Pt := Pt) 32))
    {ρ : Env Γ} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppE tbl (kDecryptAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB B_cap qBE wE c'E seedE) ρ (some r)) :
    ∃ vc' : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, SuppE tbl c'E ρ vc' ∧ r.1 ≤ vc'.1.1 := by
  obtain ⟨_, ⟨_, _, _, ⟨_, _, _, ⟨vc', _, hvc', _, rfl⟩, rfl⟩, rfl⟩, _, _, _ | _, _, hopt1⟩ := hv
  · cases hopt1
  · obtain ⟨_ | _, _, hopt2⟩ := hopt1; cases hopt2
    obtain ⟨_, ⟨vt, _, hvt, _, rfl⟩, hsome⟩ := hopt2; injection hsome with hrEq; subst hrEq
    refine ⟨vc', hvc', ?_⟩; rw [suppE_eq hvt]
    change (if (!decide (B_cap < vc'.1.1)) = true then vc'.1.1 else B_cap) ≤ vc'.1.1
    cases hlt : decide (B_cap < vc'.1.1)
    · exact le_rfl
    · exact Nat.le_of_lt (of_decide_eq_true hlt)

private theorem suppCA_knownSeedDecryptAtomicFastC_epoch_le [SampleableType Pt]
    (tbl : OpQTbl AOps T') {ι : Type} {T_i : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T_i)
    (Qa : (g : I'.Tag) → (I'.dom g).denote → (I'.cod g).denote → Prop)
    (idA idB : IdentityKey) (L Kc B_cap : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (snapsE : Expr AOps Γ (.list (snapT ℓ Pt))) (qBE : Expr AOps Γ .bool) (tE : Expr AOps Γ .nat)
    (wE : Expr AOps Γ (B (ℓ := ℓ) (Pt := Pt) 32))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) {ρ : Env Γ} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppCA tbl Qa (knownSeedDecryptAtomicFastC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L Kc B_cap I' snapsE qBE tE wE c'E)
      ρ (some (some r))) :
    ∃ vc' : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, SuppE tbl c'E ρ vc' ∧ r.1 ≤ vc'.1.1 := by
  obtain ⟨_, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, vc', _, hvc', rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    _, _, _ | _, _, hcase⟩ := hv; cases hcase
  obtain ⟨_, hkdec, hsomeO⟩ := hcase; injection hsomeO with hI; subst hI
  obtain ⟨_, hp2, hle⟩ := suppE_kDecryptAtomicE_epoch_le tbl idA idB B_cap _ _ _ _ hkdec
  rw [suppE_eq hp2] at hle; exact ⟨vc', hvc', hle⟩

end SharedKeySchedule

/-! ## §3. `#51` (`simFig8`) `F8ChalNatInv` & `f8Extra` Preservation -/

section Fig8Pres

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "FTbl" => sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
local notation "FQ" capTag:max => F8Qa (ℓ := ℓ) C K Dh encPt encT decT lam w capTag fig8CapNat

omit [BitCodec Pt] [Inhabited Pt] in
private theorem f8ChalNatInv_initSuppC (qep : ℕ) (ρ : Env [Ty.unit]) :
    ∀ v, SuppC FTbl (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam) ρ v →
      F8ChalNatInv qep v.2 := by
  intro v hv
  obtain ⟨_, _, _, _, _, ⟨vs, _, hs, _, rfl⟩, rfl⟩ := hv
  obtain ⟨_, _, vb, _, hb, _, rfl⟩ := hs
  obtain ⟨hm, hhon, hch⟩ := suppE_ssMk FTbl hb
  exact f8ChalNat_of_init_base (congrArg (·.2.2.1) (suppE_eq hm))
    (congrArg (·.2.2.2.2.2.1) (suppE_eq hm)) (suppE_eq hhon) (suppE_eq hch)

omit [BitCodec Pt] [Inhabited Pt] in
private theorem f8ChalNatBase_corr (idA idB : IdentityKey) (q qep : ℕ)
    (x : (simFullT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hI : F8ChalNatBase qep x.1) :
    ∀ v, SuppC FTbl (simFig8StepCorrC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB q)
        (.cons x (.cons qv .nil)) v → F8ChalNatBase qep v.2.1 := by
  intro v ⟨v1, _, h1⟩; cases v1 with
  | inl _ => rw [suppE_eq h1]; exact hI
  | inr _ =>
    obtain ⟨v2, _, h2⟩ := h1; cases v2 with
    | inl _ => rw [suppE_eq h2]; exact hI
    | inr _ =>
      obtain ⟨v3, _, h3⟩ := h2; cases v3 with
      | inl _ => rw [suppE_eq h3]; exact hI
      | inr _ =>
        obtain ⟨v4, _, h4⟩ := h3; cases v4 with
        | inl _ => rw [suppE_eq h4]; exact hI
        | inr _ =>
          obtain ⟨_, ⟨s₀, _, hs₀, _, rfl⟩, vb, _, hbr⟩ := h4; have : s₀ = x := hs₀; subst this
          cases vb
          · obtain ⟨vst?, _, ve, hve, hopt⟩ := hbr; cases hve; cases vst? with
            | none => rw [suppE_eq hopt]; exact hI
            | some _ =>
                obtain ⟨_, ⟨_, _, hp, _, rfl⟩, vch, hch, _, _, hret⟩ := hopt
                rw [suppE_eq hp] at hch hret; obtain ⟨hEp, hTr, hCA, hCB, hHon⟩ := hI
                have ⟨hchA, hchB⟩ : (∀ g ∈ vch.1, g.2.1 < 2 ^ 60) ∧ (∀ g ∈ vch.2, g.2.1 < 2 ^ 60) := by
                  obtain ⟨_, ⟨_, _, hp0, _, rfl⟩, vc, _, hite⟩ := hch; rw [suppE_eq hp0] at hite
                  cases vc
                  · rw [suppE_eq hite]; exact ⟨hCA, hCB⟩
                  · obtain ⟨ve2, _, hcs⟩ := hite; cases ve2 with
                    | inl _ => rw [suppE_eq hcs]; exact ⟨hCA, hCB⟩
                    | inr _ =>
                        obtain ⟨c1, c2, hc1, hc2, rfl⟩ := hcs; rw [suppE_eq hc2]
                        exact ⟨suppE_revealSpkChainsE_nat FTbl hc1 rfl hCA, hCB⟩
                obtain ⟨_, _, _, ⟨vb', _, hb', _, rfl⟩, rfl⟩ := hret
                obtain ⟨hm, hhon, hch'⟩ := suppE_ssMk FTbl hb'
                obtain ⟨hmEp, hmTr⟩ := suppE_mAfterCorrFastE_nat FTbl hm rfl
                dsimp only [F8ChalNatBase]; rw [hmEp, hmTr, suppE_eq hhon, suppE_eq hch']
                exact ⟨hEp, hTr, hchA, hchB, hHon⟩
          · rw [suppE_eq hbr]; exact hI

private theorem f8ChalNat_sendArm (idA idB : IdentityKey) (capTag : SMTag → ℕ) (qep q : ℕ)
    (s : (simHaltedT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hN : F8ChalNatBase qep s.1.1) {v}
    (hv : SuppCA FTbl (FQ capTag)
      (simFig8HaltedStepSendC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB qep q)
      (.cons s (.cons qv .nil)) v) : F8ChalNatBase qep v.2.1.1 := by
  dsimp only [simFig8HaltedStepSendC] at hv
  obtain ⟨ve, -, hv⟩ := hv; cases ve with
  | none => rw [suppE_eq hv]; exact hN
  | some u =>
      obtain ⟨vc, hvc, hv⟩ := hv; rw [suppE_eq hv]; dsimp only [simFig8HaltedSendHookC] at hvc
      obtain ⟨_, ⟨st, _, hst0, ⟨qB, _, _, ⟨_, _, _, ⟨_, _, _, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
        vb1, -, hvc⟩ := hvc; cases hst0; cases vb1
      · obtain ⟨ve1, hve1, hvc⟩ := hvc; cases ve1 with
        | none => rw [suppE_eq hvc]; exact hN
        | some s₁ =>
            have hMir := mirPostEpMgmt_of_suppE FTbl qep hve1 rfl rfl rfl hN.1 hN.2.1
            obtain ⟨vb2, -, hvc⟩ := hvc; cases vb2
            · obtain ⟨_, -, _, -, vb3, -, hvc⟩ := hvc; cases vb3
              · obtain ⟨_, -, _, -, optPub, -, _, hvePub, hvc⟩ := hvc; cases hvePub
                cases optPub with
                | none => rw [suppE_eq hvc]; exact hN
                | some _ =>
                    obtain ⟨vcOpt, hsq, _, hveCt, hvc⟩ := hvc; cases hveCt; cases vcOpt with
                    | none => rw [suppE_eq hvc]; exact hN
                    | some c =>
                        have hCt : CtNatLt60 (ℓ := ℓ) (Pt := Pt) c := by
                          dsimp only [simSendQueryC, SuppCA] at hsq
                          obtain ⟨_, -, ve2, -, hbr⟩ := hsq
                          cases ve2 <;> (
                            obtain ⟨_, -, ⟨-, -, ⟨hc1, -⟩, ⟨hc2, -⟩⟩⟩ := hbr
                            exact ⟨fig8CapNat_succ_eq ▸ hc1, fig8CapNat_succ_eq ▸ hc2⟩)
                        obtain ⟨wsC, hwsC, hvc⟩ := hvc; rw [suppE_eq hvc]
                        obtain ⟨_, harg, _, -, _, -, _, _, -, ⟨vb', _, hbase', -, rfl⟩, rfl⟩ := hwsC
                        rw [suppE_eq harg] at hbase'; rw [suppE_eq hbase']
                        refine ⟨hMir.1, ?_, hN.2.2.1, hN.2.2.2.1, honestCtNatLt60_cons hCt hN.2.2.2.2⟩
                        intro r hr; rcases List.mem_cons.mp hr with rfl | hr
                        · dsimp only [pGet, mEpoch, Expr.eval, Expr.v0, Expr.v2, Env.get]
                          cases qB <;> exact hMir.2.1
                        · exact hMir.2.2 r hr
              · rw [suppE_eq hvc]; exact hN
            · rw [suppE_eq hvc]; exact hN
      · rw [suppE_eq hvc]; exact hN

private theorem suppCA_evalCKSAtomicC_epoch_le (capTag : SMTag → ℕ)
    (idA idB : IdentityKey) (L B_cap T Kc : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr AOps Γ (evalCKInpT ℓ Pt)) {ρ : Env Γ} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppCA FTbl (FQ capTag) (evalCKSAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) idA idB L B_cap T Kc inpE) ρ (some (some r))) :
    ∃ x : (evalCKInpT ℓ Pt).denote, SuppE FTbl inpE ρ x ∧ r.1 ≤ x.2.2.2.2.1.1 := by
  obtain ⟨x, hx, vpred?, hpred, hcase⟩ := hv; cases vpred? with
  | none =>
      obtain ⟨_, hp0, hle⟩ := suppCA_knownSeedDecryptAtomicFastC_epoch_le FTbl (fig8SmIface ℓ Pt)
        (FQ capTag) idA idB L Kc B_cap _ _ _ _ _ hcase
      rw [suppE_eq hp0] at hle; exact ⟨x, hx, hle⟩
  | some _ =>
      obtain ⟨_, hv0, hsomeO⟩ := hcase; cases hv0; injection hsomeO with hI; subst hI
      obtain ⟨vk?, hkept, hor⟩ := hpred; cases vk? with
      | none =>
          obtain ⟨_, hp0, hle⟩ := suppE_sentEvalAtomicE_epoch_le FTbl idA idB L B_cap _ _ _ hor
          rw [suppE_eq hp0] at hle; exact ⟨x, hx, hle⟩
      | some _ =>
          obtain ⟨_, hvk0, hsomeK⟩ := hor; cases hvk0; injection hsomeK with hvk; subst hvk
          obtain ⟨_, hp0, hle⟩ := suppE_keptEvalAtomicE_epoch_le FTbl idA idB T B_cap _ _ hkept
          rw [suppE_eq hp0] at hle; exact ⟨x, hx, hle⟩

private theorem suppCA_onAcceptPureAtomicC_f8ChalNat (capTag : SMTag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (L qep : ℕ) (inpE : Expr AOps Γ (onAcceptInpT ℓ Pt))
    {ρ : Env Γ} {out : (Ty.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)).denote}
    (hv : SuppCA FTbl (FQ capTag) (onAcceptPureAtomicC (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) L qep inpE) ρ out)
    (hInp : ∀ x : (onAcceptInpT ℓ Pt).denote, SuppE FTbl inpE ρ x →
      F8ChalNatBase qep x.1 ∧ x.2.2.2.2.1 < 2 ^ 60) :
    F8ChalNatBase qep out.2 := by
  obtain ⟨x, hx, cs0, hcs, hbody⟩ := hv; obtain ⟨hBase, ht60⟩ := hInp x hx
  have hOldCs : ∀ cs : List (ghostChainT ℓ Pt).denote,
      (cs = x.1.2.2.2.2.2.1.1 ∨ cs = x.1.2.2.2.2.2.1.2) → ∀ g ∈ cs, g.2.1 < 2 ^ 60 := by
    rintro cs (rfl | rfl) <;> [exact hBase.2.2.1; exact hBase.2.2.2.1]
  have hcs60 : ∀ g ∈ cs0, g.2.1 < 2 ^ 60 := by
    obtain ⟨vci?, _, hciBr⟩ := hcs; cases vci? with
    | none =>
        obtain ⟨g', hg', hpush⟩ := hciBr
        obtain ⟨_, hp, hg'Ep⟩ := ghostAcceptC_suppCA_epoch FTbl (FQ capTag) _ _ hg'
        rw [suppE_eq hp] at hg'Ep; have hg'60 : g'.2.1 < 2 ^ 60 := hg'Ep ▸ ht60
        obtain ⟨cs, _, hcsGet, hgPush, hmemPush⟩ := suppE_pushChainE FTbl _ _ hpush; cases hgPush
        obtain ⟨_, hvch, hchSide⟩ := suppE_pGet FTbl hcsGet
        obtain ⟨_, hbaseEq, hvchEq⟩ := suppE_ssChains FTbl hvch
        rw [suppE_eq hbaseEq] at hvchEq; rw [hvchEq] at hchSide
        exact fun z hz => (hmemPush z hz).elim (hOldCs cs hchSide z) (· ▸ hg'60)
    | some _ =>
        obtain ⟨_, ⟨cs, _, hcsGet, ⟨_, _, _, _, rfl⟩, rfl⟩, g', hg', hset⟩ := hciBr
        obtain ⟨_, hvch, hchSide⟩ := suppE_pGet FTbl hcsGet
        obtain ⟨_, hbaseEq, hvchEq⟩ := suppE_ssChains FTbl hvch
        rw [suppE_eq hbaseEq] at hvchEq; rw [hvchEq] at hchSide
        obtain ⟨vg, hvg, hg'Ep⟩ := ghostAcceptC_suppCA_epoch FTbl (FQ capTag) _ _ hg'
        have hg'60 : g'.2.1 < 2 ^ 60 := by
          rw [hg'Ep]
          rcases suppE_listGetDConstE FTbl 5 (.fst .v0) (.fst (.snd .v0))
              (.pair .none (.pair (.nat 0) (.pair (.nat 0) .nil))) hvg with ⟨_, hp0', hmem⟩ | hdef
          · rw [suppE_eq hp0'] at hmem; exact hOldCs cs hchSide vg hmem
          · rw [suppE_eq hdef]; exact Nat.two_pow_pos 60
        exact fun z hz => (suppE_listSetAtConstE FTbl 5 (.fst .v1) (.fst (.snd .v1)) .v0
          rfl rfl rfl hset z hz).elim (hOldCs cs hchSide z) (· ▸ hg'60)
  let ρ₂ := Env.cons (t := .list (ghostChainT ℓ Pt)) cs0 (.cons x ρ)
  obtain ⟨vdel, _, hdel⟩ := hbody; cases vdel
  · obtain ⟨vlt, hvlt, hlt⟩ := hdel
    have hvltEq := suppE_eq_eval_of_qFree FTbl (.lt (.nat (qep + 1)) (onAccT .v1)) ρ₂ rfl hvlt
    cases vlt
    · have htLe : x.2.2.2.2.1 ≤ qep + 1 := Nat.not_lt.mp (of_decide_eq_false hvltEq.symm)
      obtain ⟨vtriv, _, htriv⟩ := hlt; cases vtriv
      · obtain ⟨_, _, _, hbOut, rfl⟩ := htriv
        exact suppE_ssSetMirWin_f8ChalNat FTbl hbOut fun _ h => by rw [suppE_eq h]; exact hBase
      · obtain ⟨_, _, _, hbOut, rfl⟩ := htriv
        exact suppE_ssAcceptUpdate_f8ChalNat FTbl L qep hbOut
          (fun _ h => by rw [suppE_eq h]; exact hBase)
          (fun _ h => by rw [suppE_eq h]; exact htLe)
          (fun _ h => by rw [suppE_eq h]; exact hcs60)
    · rw [suppE_eq hlt]; exact hBase
  · obtain ⟨vtr, hvtr, hopt⟩ := hdel
    let inTrE : Expr AOps (.list (ghostChainT ℓ Pt) :: onAcceptInpT ℓ Pt :: Γ) (.opt (simRecT ℓ Pt)) :=
      mInTransitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) L (ssMir (onAccBase .v1)) (otherE (onAccQ .v1)) (onAccW .v1)
    have hvtrEq := suppE_eq_eval_of_qFree FTbl inTrE ρ₂ rfl hvtr
    cases vtr with
    | none => rw [suppE_eq hopt]; exact hBase
    | some r0 =>
        have hr0Mem : r0 ∈ x.1.1.2.2.2.2.2.1 := by
          dsimp only [inTrE, ρ₂, mInTransitE, eLet, ssMir, mTrans, onAccBase, onAccQ, onAccW,
            Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hvtrEq
          exact List.mem_of_mem_take (List.mem_of_find?_eq_some hvtrEq.symm)
        obtain ⟨_, _, _, hbOut, rfl⟩ := hopt
        exact suppE_ssAcceptUpdate_f8ChalNat FTbl L qep hbOut
          (fun _ h => by rw [suppE_eq h]; exact hBase)
          (fun _ h => by rw [suppE_eq h]; exact Nat.le_trans (hBase.2.1 r0 hr0Mem) (Nat.le_succ qep))
          (fun _ h => by rw [suppE_eq h]; exact hcs60)

private theorem suppCA_semFwdAnswerAtomicC_f8ChalNat (idA idB : IdentityKey) (capTag : SMTag → ℕ)
    (L qep T : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} (inpE : Expr AOps Γ (fwdAnsInpT ℓ Pt))
    {ρ : Env Γ} {out : (recvOutT ℓ Pt).denote}
    (hxInv : ∀ x, SuppE FTbl inpE ρ x → F8ChalNatBase qep x.1.1)
    (hv : SuppCA FTbl (FQ capTag) (semFwdAnswerAtomicC (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB L qep T inpE) ρ out) :
    F8ChalNatBase qep out.2.1 := by
  obtain ⟨x, hx, vres?, hq, ansOut, hans, hret⟩ := hv; have hBaseX := hxInv x hx
  have hRes60 : ∀ acc, vres? = some (.inr acc) → acc.1 < 2 ^ 60 := by
    rintro acc rfl; obtain ⟨vb, _, hbr⟩ := hq
    cases vb <;> (obtain ⟨_, _, hQa⟩ := hbr; exact fig8CapNat_succ_eq ▸ hQa.2.2.1)
  have hBaseAns : F8ChalNatBase qep ansOut.2 := by
    obtain ⟨y, hy, vres2?, hvres2?, hopt⟩ := hans
    rw [suppE_eq hy] at hvres2? hopt; rw [suppE_eq hvres2?] at hopt; cases vres? with
    | none => rw [suppE_eq hopt]; exact hBaseX
    | some r =>
        obtain ⟨_, hvsum, hsum⟩ := hopt; cases hvsum; cases r with
        | inl _ => rw [suppE_eq hsum]; exact hBaseX
        | inr acc =>
            exact suppCA_onAcceptPureAtomicC_f8ChalNat capTag L qep _ hsum
              fun _ hz => by rw [suppE_eq hz]; exact ⟨hBaseX, hRes60 acc rfl⟩
  obtain ⟨_, _, _, ⟨_, _, hpOut, _, rfl⟩, rfl⟩ := hret; rw [suppE_eq hpOut]; exact hBaseAns

private theorem suppCA_semFwdHookAtomicC_f8ChalNat (idA idB : IdentityKey) (capTag : SMTag → ℕ)
    (L qep B_cap T Kc : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (inpE : Expr AOps Γ (fwdHookInpT ℓ Pt)) {ρ : Env Γ} {out : (recvOutT ℓ Pt).denote}
    (hxInv : ∀ x, SuppE FTbl inpE ρ x → F8ChalNatBase qep x.1.1 ∧
      ∀ c, x.2.2.2.2.2.2.2.1 = some c → x.2.2.2.2.2.2.2.2.1.1 < 2 ^ 60)
    (hv : SuppCA FTbl (FQ capTag) (semFwdHookAtomicC (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB L qep B_cap T Kc inpE)
      ρ out) : F8ChalNatBase qep out.2.1 := by
  obtain ⟨x, hx, vhon?, hhonEq, hopt⟩ := hv; have hvhonEq : vhon? = x.2.2.2.2.2.2.2.1 := suppE_eq hhonEq
  obtain ⟨hBaseX, hC'X⟩ := hxInv x hx; cases vhon? with
  | none =>
      exact suppCA_semFwdAnswerAtomicC_f8ChalNat idA idB capTag L qep T (fwhToAnsInp .v0)
        (fun _ h => by rw [suppE_eq h]; exact hBaseX) hopt
  | some hc =>
      have hc'60 := hC'X hc hvhonEq.symm; obtain ⟨vb, _, hbr⟩ := hopt; cases vb
      · exact suppCA_semFwdAnswerAtomicC_f8ChalNat idA idB capTag L qep T (fwhToAnsInp .v1)
          (fun _ h => by rw [suppE_eq h]; exact hBaseX) hbr
      · obtain ⟨vcks?, hcks, _, hcksOptEq, hcase⟩ := hbr; cases hcksOptEq; cases vcks? with
        | none => rw [suppE_eq hcase]; exact hBaseX
        | some r? =>
            obtain ⟨xr, hxr, vr?, hrEq, hoptR⟩ := hcase
            rw [suppE_eq hxr] at hrEq hoptR; rw [suppE_eq hrEq] at hoptR; cases r? with
            | none => rw [suppE_eq hoptR]; exact hBaseX
            | some r =>
                have hr60 : r.1 < 2 ^ 60 := by
                  obtain ⟨_, hpC', hle⟩ := suppCA_evalCKSAtomicC_epoch_le capTag idA idB L B_cap T Kc _ hcks
                  rw [suppE_eq hpC'] at hle; exact Nat.lt_of_le_of_lt hle hc'60
                obtain ⟨vdl?, _, _, hdlEq, hdl⟩ := hoptR; cases hdlEq; cases vdl? with
                | none => rw [suppE_eq hdl]; exact hBaseX
                | some vrr =>
                    obtain ⟨_, hsumEq, hsum⟩ := hdl; cases hsumEq; cases vrr with
                    | inl _ => rw [suppE_eq hsum]; exact hBaseX
                    | inr _ =>
                        obtain ⟨accOut, hacc, hret⟩ := hsum
                        have hBaseAcc := suppCA_onAcceptPureAtomicC_f8ChalNat capTag L qep _ hacc
                          fun _ hy => by rw [suppE_eq hy]; exact ⟨hBaseX, hr60⟩
                        obtain ⟨_, _, _, ⟨_, _, hpOut, _, rfl⟩, rfl⟩ := hret
                        rw [suppE_eq hpOut]; exact hBaseAcc

private theorem f8ChalNat_recvArm {n qep q : ℕ} (idA idB : IdentityKey)
    (s : (simHaltedT ℓ Pt).denote) (hInv : F8ChalNatBase (min qep (q + 4)) s.1.1)
    (x : (recvHookInpT ℓ Pt).denote) (v : (recvOutT ℓ Pt).denote) (hxEq : x.1 = s.1)
    (hv : SuppCA FTbl (FQ (fig8AnsCap ℓ q n))
      (let fwdSpec := simFig8FwdHookSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
         (min qep (q + 4)) q
       let sameSpec := simFig8RecvSameSpec (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
         (min qep (q + 4)) q
       let newSpec := simFig8RecvNewSpec_of_fwd C K Dh encPt encT decT lam
         idA idB (min qep (q + 4)) q fwdSpec.comp fwdSpec.hq fwdSpec.hcost fwdSpec.hdesc fwdSpec.heval
       recvHookOfBranchesC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
         (decT := decT) (lam := lam) idA idB q sameSpec.comp newSpec.comp)
      (.cons x .nil) v) : F8ChalNatBase (min qep (q + 4)) v.2.1 := by
  have hBase : F8ChalNatBase (min qep (q + 4)) x.1.1 := hxEq ▸ hInv
  let qep' := min qep (q + 4)
  obtain ⟨vref, _, href⟩ := hv; cases vref
  · obtain ⟨vp?, _, _, hvp0, hparse⟩ := href; cases hvp0; cases vp? with
    | none => rw [suppE_eq hparse]; exact hBase
    | some _ =>
        obtain ⟨vhon?, hhon, vci?, _, hci⟩ := hparse
        have hHon60 : ∀ hc, vhon? = some hc → CtNatLt60 (ℓ := ℓ) (Pt := Pt) hc := by
          rintro hc rfl
          obtain ⟨_, hpair, vfind, hfind, hopt⟩ := hhon; rw [suppE_eq hpair] at hfind hopt
          cases vfind with | none => cases hopt | some wc => ?_
          have hcEq := suppE_eq hopt; injection hcEq with hcEq'; rw [hcEq']
          have hfindEq := suppE_eq hfind
          dsimp only [Expr.eval, ssHonest, scBase, Expr.v0, Env.get_cons_zero] at hfindEq
          exact hBase.2.2.2.2 wc (List.mem_of_mem_take (List.mem_of_find?_eq_some hfindEq.symm))
        cases vci? with
        | none =>
            obtain ⟨y, hy, hcall⟩ := suppCA_callSub1C FTbl (FQ (fig8AnsCap ℓ q n)) _ _ hci
            have hy1 : y.1 = x.1 := by obtain ⟨_, _, hpSC, _, rfl⟩ := hy; exact suppE_eq hpSC
            have hyHon : y.2.2.2.2.2 = vhon? := by
              obtain ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, hhon0, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy
              exact suppE_eq hhon0
            obtain ⟨ver, _, her⟩ := hcall; cases ver
            · obtain ⟨sCAmb, hsCAmb, vrng, _, hrng⟩ := her
              have hBaseAmb : F8ChalNatBase qep' sCAmb.1 := by
                obtain ⟨_, hp, vc, _, hbr⟩ := hsCAmb; rw [suppE_eq hp] at hbr; cases vc
                · rw [suppE_eq hbr]; dsimp only [Expr.eval, Expr.v0, Env.get]; exact hy1 ▸ hBase
                · obtain ⟨b, hb, hbEq⟩ := suppE_scSetBase FTbl hbr
                  obtain ⟨_, hp1, hm, hh, hc⟩ := suppE_ssSetAmb FTbl hb
                  rw [suppE_eq hp1] at hm hh hc
                  dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero, scBase] at hm hh hc
                  rw [hy1] at hm hh hc; rw [hbEq]
                  exact ⟨hm ▸ hBase.1, hm ▸ hBase.2.1, hc ▸ hBase.2.2.1, hc ▸ hBase.2.2.2.1, hh ▸ hBase.2.2.2.2⟩
              cases vrng
              · obtain ⟨vt?, _, ht?⟩ := hrng; cases vt? with
                | none => rw [suppE_eq ht?]; exact hBaseAmb
                | some t0 =>
                    let ρ₂ := Env.cons (t := PtT (ℓ := ℓ) (Pt := Pt)) t0 (.cons sCAmb (.cons y .nil))
                    obtain ⟨vep, _, hep⟩ := ht?; cases vep
                    · obtain ⟨yf, hyf, hfc⟩ := suppCA_callSub1C FTbl (FQ (fig8AnsCap ℓ q n)) _ _ hep
                      obtain ⟨_, _, hysC, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _,
                        ⟨_, _, _, ⟨yHon, yC', hyHon, hyC', rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
                        rfl⟩, rfl⟩ := hyf; cases hysC
                      refine suppCA_semFwdHookAtomicC_f8ChalNat idA idB (fig8AnsCap ℓ q n) q qep'
                        (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) .v0 (fun _ hz => ?_) hfc
                      subst hz; refine ⟨hBaseAmb, fun c hc => ?_⟩; subst hc
                      obtain ⟨vev1, hvev1, hbrHon⟩ := hyHon; have hvev1Eq := suppE_eq hvev1; cases vev1
                      · have hcInp : some c = y.2.2.2.2.2 := suppE_eq hbrHon
                        have hc60 : c.1.1 < 2 ^ 60 := (hHon60 c (hyHon ▸ hcInp).symm).1
                        have hep1Lt : (Expr.add (pGet (mEpoch (ssMir (scBase (.fst .v2))))
                            (.fst (.snd .v2))) (.nat 1) : Expr AOps _ .nat).eval ρ₂ < 2 ^ 60 := by
                          dsimp only [recvNewEvictedE, eLet, Expr.eval, Expr.v0, Expr.v1, Expr.v2,
                            Env.get_cons_zero, Env.get_cons_succ, ρ₂] at hvev1Eq ⊢
                          rw [← hcInp] at hvev1Eq; exact (not_decide_false hvev1Eq) ▸ hc60
                        obtain ⟨vev2, _, hbrC'⟩ := hyC'; cases vev2
                        · obtain ⟨_, ⟨vhonMk, _, hvhonMk, ⟨_, _, ⟨vep1Mk, _, hvep1Mk, _, rfl⟩, _,
                            rfl⟩, rfl⟩, _, hpOpt, hoptMk⟩ := hbrC'
                          rw [suppE_eq hpOpt, suppE_eq hvhonMk] at hoptMk
                          dsimp only [Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] at hoptMk
                          rw [← hcInp] at hoptMk
                          obtain ⟨vsalt, _, hbrSalt⟩ := hoptMk; cases vsalt
                          · obtain ⟨_, rfl, rfl⟩ := hbrSalt; rw [suppE_eq hvep1Mk]; exact hep1Lt
                          · cases hbrSalt; exact hc60
                        · obtain ⟨_, _, ⟨_, _, hvep1, _, rfl⟩, _, rfl⟩ := hbrC'
                          rw [suppE_eq hvep1]; exact hep1Lt
                      · cases hbrHon
                    · rw [suppE_eq hep]; exact hBaseAmb
              · rw [suppE_eq hrng]; exact hBaseAmb
            · rw [suppE_eq her]; change F8ChalNatBase _ y.1.1; exact hy1 ▸ hBase
        | some _ =>
            obtain ⟨y, hy, hcall⟩ := suppCA_callSub1C FTbl (FQ (fig8AnsCap ℓ q n)) _ _ hci
            rw [suppE_eq hy] at hcall; obtain ⟨_, hys, vrej, _, hbr⟩ := hcall; subst hys; cases vrej
            · refine suppCA_semFwdHookAtomicC_f8ChalNat idA idB (fig8AnsCap ℓ q n) q qep'
                (2 ^ 32 + q + 2) (50000 * q) (25001 * q + 25000) _ (fun _ hy' => ?_) hbr
              obtain ⟨_, _, hpSC, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _,
                ⟨_, _, _, ⟨_, _, _, hmkC, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy'
              rw [suppE_eq hpSC]; refine ⟨hBase, fun _ _ => ?_⟩
              obtain ⟨_, ⟨vhon?, _, hvhon, ⟨_, _, ⟨vt, _, hvt, _, rfl⟩, _, rfl⟩, rfl⟩,
                _, hp0, hcase⟩ := hmkC; rw [suppE_eq hp0] at hcase
              have ht60 : vt < 2 ^ 60 := by
                obtain ⟨_, ⟨_, hg, rfl⟩, rfl⟩ := hvt
                exact suppE_getChainDE_epoch_lt60 (qep := qep') FTbl _ _ _
                  (fun _ hb => by rw [suppE_eq hb]; exact hBase) hg
              cases vhon? with
              | none => rw [suppE_eq hcase]; exact ht60
              | some hc =>
                  obtain ⟨vb, _, hbr2⟩ := hcase; cases vb
                  · rw [suppE_eq hbr2]; exact ht60
                  · cases hbr2; exact (hHon60 hc (suppE_eq hvhon).symm).1
            · rw [suppE_eq hbr]; exact hBase
  · rw [suppE_eq href]; exact hBase

/-- The `#51` `Extra` instance: `HonestSerLeF8` together with a companion invariant `N`. -/
@[expose] def f8Extra (N : (simHaltedT ℓ Pt).denote → Prop) (s : (simHaltedT ℓ Pt).denote) : Prop :=
  HonestSerLeF8 s ∧ N s

private theorem f8ChalNat_rawStepSuppCA {n qep q : ℕ} (idA idB : IdentityKey)
    (s : (simHaltedT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hInv : F8ChalNatInv (min qep (q + 4)) s) {v}
    (hA : SuppCA FTbl (FQ (fig8AnsCap ℓ q n))
      (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q)
      (.cons s (.cons qv .nil)) v) : F8ChalNatInv (min qep (q + 4)) v.2 := by
  obtain ⟨ve, -, hbr⟩ := hA; cases ve with
  | none =>
      obtain ⟨vb, -, hb⟩ := hbr; cases vb
      · obtain ⟨vc, hc, hret⟩ := hb
        obtain ⟨vs, vq, hvs, hvq, hcall⟩ := suppCA_callSub2C _ _ _ _ _ hc
        rw [suppE_eq hvs, suppE_eq hvq] at hcall; rw [suppE_eq hret]
        exact f8ChalNatBase_corr idA idB q (min qep (q + 4)) s.1 _ hInv vc (suppC_of_suppCA _ _ _ _ hcall)
      · exact f8ChalNat_sendArm idA idB (fig8AnsCap ℓ q n) (min qep (q + 4)) q s _ hInv hb
  | some _ =>
      obtain ⟨_, -, vr, hr, hret⟩ := hbr
      obtain ⟨_, hvs, hcall⟩ := suppCA_callSub1C _ _ _ _ hr
      rw [suppE_eq hvs] at hcall
      obtain ⟨_, _, -, ⟨_, _, hvr', -, rfl⟩, hvEq⟩ := hret
      rw [hvEq, suppE_eq hvr']
      exact f8ChalNat_recvArm idA idB s hInv _ vr rfl hcall

private theorem liftSessReC_eq_dfLift {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    liftSessReC C K Dh encPt encT decT lam I hw0 c =
      Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift.liftSessReC
        C K Dh encPt encT decT lam I hw0 c := rfl

section
attribute [local irreducible] wireEval liftSessReC
  Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift.liftSessReC
  gsupp SuppC SuppCA simFig8HaltedInitC simFig8HaltedRawStepC

/-- Closed `#51` `hExtraInit` at `Extra := f8Extra (F8ChalNatInv (min qep (q + 4)))`. -/
theorem f8Extra51_hExtraInit {n qep q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ v ∈ gsupp (reSampI
          (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
        (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
          (pos_of_ramWordWindow hWin)
          (simFig8HaltedInitC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)) (.cons () .nil)),
      f8Extra (F8ChalNatInv (min qep (q + 4))) v.2 := by
  intro v hv; rw [liftSessReC_eq_dfLift] at hv
  exact ⟨simFig8HaltedInitC_honestSerLe (pos_of_ramWordWindow hWin) C K Dh encPt encT decT lam _ _ v hv,
    f8ChalNatInv_initSuppC (min qep (q + 4)) _ v
      (gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) _ _ _ _ hv)⟩

/-- Closed `#51` `hExtraStep` at `Extra := f8Extra (F8ChalNatInv (min qep (q + 4)))`. -/
theorem f8Extra51_hExtraStep {n qep q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (simHaltedT ℓ Pt).denote),
      k < q → F8Reach ℓ q (k + 1) s → f8Extra (F8ChalNatInv (min qep (q + 4))) s →
      ∀ t, Q_sess ℓ n t →
      ∀ v ∈ gsupp (reSampI
            (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
            (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
              (pos_of_ramWordWindow hWin)))
          (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
            (pos_of_ramWordWindow hWin)
            (simFig8HaltedRawStepC (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
              (min qep (q + 4)) q))
            (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        f8Extra (F8ChalNatInv (min qep (q + 4))) v.2 := by
  intro idA idB _ s _ _ hEx t _ v hv
  have hA := gsupp_liftSessReC_sub_suppCA C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    (pos_of_ramWordWindow hWin) _ _ _ hv
  rw [liftSessReC_eq_dfLift] at hv
  exact ⟨simFig8HaltedRawStepC_honestSerLe (pos_of_ramWordWindow hWin) C K idA idB Dh encPt encT
      decT lam (min qep (q + 4)) q _ (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) hEx.1 v hv,
    f8ChalNat_rawStepSuppCA idA idB s _ hEx.2 hA⟩

end
end Fig8Pres

/-! ## §4. `#52` (`simDeliverForge`) `DFChalNatInv` & `dfExtra` Preservation -/

section DFPres

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "DFTbl" => sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
local notation "DFQ" capTag:max => DFQa (ℓ := ℓ) C K Dh encPt encT decT lam w capTag fig8CapNat

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dfInitHaltedC_honestAndChalNat_suppC (qep : ℕ) (ρ : Env [Ty.unit]) :
    ∀ v, SuppC DFTbl (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam)
        ρ v → HonestSerLeDF v.2 ∧ DFChalNatInv qep v.2 := by
  intro v hv
  obtain ⟨_, -, _, _, -, ⟨_, _, ⟨vsc, vex, hvsc, hvex, rfl⟩, _, rfl⟩, rfl⟩ := hv
  have hex' : vex = [] := suppE_eq hvex; subst hex'
  obtain ⟨vb, _, hb, -, rfl⟩ := hvsc; obtain ⟨hm, hhon, hch⟩ := suppE_ssMk DFTbl hb
  have hhon' := suppE_eq hhon
  exact ⟨by dsimp only [HonestSerLeDF, OuterDFSimHonestSerLe.HonestSerLeBase]; rw [hhon']; exact honestSerLe_nil,
    f8ChalNat_of_init_base (congrArg (·.2.2.1) (suppE_eq hm))
      (congrArg (·.2.2.2.2.2.1) (suppE_eq hm)) hhon' (suppE_eq hch), fun _ h => nomatch h⟩

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dfChalNat_corrArm (idA idB : IdentityKey) (qep q : ℕ) (qB : Bool)
    (s : (dfHaltedT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hInv : DFChalNatInv qep s) {vc}
    (hv : SuppC DFTbl ((simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).corrC
      (.fst (.var (.succ (.succ .zero)))) (.var .zero))
      (Env.cons qB (Env.cons (t := .sum (dfRecvArgTH ℓ Pt) .bool) (Sum.inr qB)
        (.cons s (.cons qv .nil)))) vc) :
    F8ChalNatBase qep vc.2.1.1 ∧ (∀ c ∈ vc.2.2, CtNatLt60 c) := by
  obtain ⟨_, hp, vb, _, hbr⟩ := hv; rw [suppE_eq hp] at hbr; cases vb
  · obtain ⟨vst?, _, ve, hve, hopt⟩ := hbr; cases hve; cases vst? with
    | none => rw [suppE_eq hopt]; exact hInv
    | some _ =>
        obtain ⟨_, hp1, vch, hch, _, _, hpair⟩ := hopt; rw [suppE_eq hp1] at hch hpair
        obtain ⟨⟨hEA, hEB⟩, hTr, hCA, hCB, hHon⟩ := hInv.1
        have ⟨hchA, hchB⟩ : (∀ g ∈ vch.1, g.2.1 < 2 ^ 60) ∧ (∀ g ∈ vch.2, g.2.1 < 2 ^ 60) := by
          obtain ⟨vc2, _, hite⟩ := hch; cases vc2
          · rw [suppE_eq hite]; exact ⟨hCA, hCB⟩
          · obtain ⟨ve2, _, hcs⟩ := hite; cases ve2 with
            | inl _ => rw [suppE_eq hcs]; exact ⟨hCA, hCB⟩
            | inr _ =>
                obtain ⟨c1, c2, h1, h2, rfl⟩ := hcs; rw [suppE_eq h2]
                exact ⟨suppE_revealSpkChainsE_nat DFTbl h1 rfl hCA, hCB⟩
        obtain ⟨_, _, _, ⟨vsC', vex', hsC', hex', rfl⟩, rfl⟩ := hpair; rw [suppE_eq hex']
        obtain ⟨vb', _, hb', _, rfl⟩ := hsC'; obtain ⟨hm, hhon, hch'⟩ := suppE_ssMk DFTbl hb'
        obtain ⟨hmEp, hmTr⟩ := suppE_mAfterCorrFastE_nat DFTbl hm rfl
        dsimp only [F8ChalNatBase]; rw [hmEp, hmTr, suppE_eq hhon, suppE_eq hch']
        exact ⟨⟨⟨hEA, hEB⟩, hTr, hchA, hchB, hHon⟩, hInv.2⟩
  · rw [suppE_eq hbr]; exact hInv

private theorem dfChalNat_sendArm (idA idB : IdentityKey) (capTag : SMTagDF → ℕ) (qep q : ℕ)
    (arg : (dfSendArgTH ℓ Pt).denote) (s : (dfHaltedT ℓ Pt).denote)
    (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote) (hInv : DFChalNatInv qep s) {v}
    (hv : SuppCA DFTbl (DFQ capTag)
      (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB qep q (.var (.succ .zero))
        (.fst (.var .zero)) (.fst (.snd (.var .zero)))
        (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.snd (.var .zero)))))
      (.cons arg (.cons s (.cons qv .nil))) v) : DFChalNatInv qep v.2 := by
  obtain ⟨_, hp, vb0, _, hbr0⟩ := hv; rw [suppE_eq hp] at hbr0; cases vb0
  · obtain ⟨veEp, hEp, hbrEp⟩ := hbr0; cases veEp with
    | none => rw [suppE_eq hbrEp]; exact hInv
    | some s₁ =>
        have hMir := mirPostEpMgmt_of_suppE DFTbl qep hEp rfl rfl rfl hInv.1.1 hInv.1.2.1
        obtain ⟨vb1, _, hbr1⟩ := hbrEp; cases vb1
        · obtain ⟨_, _, _, _, vb2, _, hbr2⟩ := hbr1; cases vb2
          · obtain ⟨_, _, _, _, optPub, _, _, hvePub, hbrPub⟩ := hbr2; cases hvePub
            cases optPub with
            | none => rw [suppE_eq hbrPub]; exact hInv
            | some _ =>
                obtain ⟨res8, hqChal, _, hveRes, hbrRes⟩ := hbrPub; cases hveRes; cases res8 with
                | none => rw [suppE_eq hbrRes]; exact hInv
                | some c =>
                    have hCt : CtNatLt60 (ℓ := ℓ) (Pt := Pt) c := by
                      obtain ⟨vch, _, hqBr⟩ := hqChal
                      cases vch <;> (
                        obtain ⟨_, _, hQa⟩ := hqBr
                        exact ⟨fig8CapNat_succ_eq ▸ hQa.2.2.1.1, fig8CapNat_succ_eq ▸ hQa.2.2.2.1⟩)
                    obtain ⟨_, hpost, _, _, _, hret, rfl⟩ := hbrRes; rw [suppE_eq hret]
                    obtain ⟨_, harg, vw, _, _, _, _, ⟨vsC', vex', hsC', hex', rfl⟩, rfl⟩ := hpost
                    rw [suppE_eq harg] at hsC' hex'; rw [suppE_eq hex']
                    obtain ⟨vb', _, hb', _, rfl⟩ := hsC'; obtain ⟨hm, hhon, hch⟩ := suppE_ssMk DFTbl hb'
                    dsimp only [DFChalNatInv, F8ChalNatBase, Expr.eval, Expr.v0, Expr.v1,
                      Env.get_cons_zero, Env.get_cons_succ]
                    rw [suppE_eq hhon, suppE_eq hch, suppE_eq hm]
                    refine ⟨⟨hMir.1, ?_, hInv.1.2.2.1, hInv.1.2.2.2.1,
                      honestCtNatLt60_cons hCt hInv.1.2.2.2.2⟩, fun c' hc' =>
                      (List.mem_cons.mp hc').elim (· ▸ hCt) (hInv.2 c')⟩
                    intro r hr; rcases List.mem_cons.mp hr with rfl | hr
                    · dsimp only [pGet, mEpoch, Expr.eval, Expr.v0, Expr.v1, Env.get]
                      cases arg.1 <;> exact hMir.2.1
                    · exact hMir.2.2 r hr
          · rw [suppE_eq hbr2]; exact hInv
        · rw [suppE_eq hbr1]; exact hInv
  · rw [suppE_eq hbr0]; exact hInv

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] in
private theorem suppE_fwdScAmbE_f8ChalNat {Γ : List (Ty (atomicSig ℓ Pt))} {qep : ℕ}
    {sCE : Expr AOps Γ (simFullT ℓ Pt)} {qBE : Expr AOps Γ .bool} {ρ : Env Γ}
    {sC : (simFullT ℓ Pt).denote}
    (hv : SuppE DFTbl (fwdScAmbE C K Dh encPt encT decT lam sCE qBE) ρ sC)
    (hInp : ∀ s0, SuppE DFTbl sCE ρ s0 → F8ChalNatBase qep s0.1) : F8ChalNatBase qep sC.1 := by
  obtain ⟨_, ⟨s0, _, hs0, _, rfl⟩, vc, _, hbr⟩ := hv
  obtain ⟨hEp, hTr, hCA, hCB, hHon⟩ := hInp s0 hs0; cases vc
  · rw [suppE_eq hbr]; exact ⟨hEp, hTr, hCA, hCB, hHon⟩
  · obtain ⟨b, hb, hbEq⟩ := suppE_scSetBase DFTbl hbr
    obtain ⟨_, hp, hm, hh, hc⟩ := suppE_ssSetAmb DFTbl hb; rw [suppE_eq hp] at hm hh hc; rw [hbEq]
    exact ⟨hm ▸ hEp, hm ▸ hTr, hc ▸ hCA, hc ▸ hCB, hh ▸ hHon⟩

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] in
private theorem suppE_fwdHonestCE_lt60 {Γ : List (Ty (atomicSig ℓ Pt))} (Lq : ℕ)
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    {ρ : Env Γ} {c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hv : SuppE DFTbl (fwdHonestCE C K Dh encPt encT decT lam Lq sE qBE wE) ρ (some c))
    (hHon : ∀ s, SuppE DFTbl sE ρ s → HonestCtNatLt60 (ℓ := ℓ) (Pt := Pt) s.2.2.2.2.1) :
    CtNatLt60 c := by
  obtain ⟨_, ⟨vs, _, hvs, ⟨vq, vw, _, _, rfl⟩, rfl⟩, vfind, hfind, hopt⟩ := hv
  cases vfind with | none => cases hopt | some wc => ?_
  have hcEq := suppE_eq hopt; injection hcEq with hcEq'; rw [hcEq']
  have hfindEq := suppE_eq hfind
  exact hHon vs hvs wc (List.mem_of_mem_take (List.mem_of_find?_eq_some hfindEq.symm))

omit [BitCodec Pt] [Inhabited Pt] [SampleableType Pt] in
private theorem suppE_fwdMkCE_epoch_lt60 {Γ : List (Ty (atomicSig ℓ Pt))}
    (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))) (tE : Expr AOps Γ .nat)
    (T?E : Expr AOps Γ (.opt (PtT (ℓ := ℓ) (Pt := Pt))))
    (lctE : Expr AOps Γ (lctT (ℓ := ℓ) (Pt := Pt))) {ρ : Env Γ}
    {c' : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hv : SuppE DFTbl (fwdMkCE C K Dh encPt encT decT lam honestCE tE T?E lctE) ρ c')
    (hhon : ∀ vhon?, SuppE DFTbl honestCE ρ vhon? → ∀ hc, vhon? = some hc → hc.1.1 < 2 ^ 60)
    (ht : ∀ vt, SuppE DFTbl tE ρ vt → vt < 2 ^ 60) : c'.1.1 < 2 ^ 60 := by
  obtain ⟨_, ⟨vhon?, _, hvhon, ⟨vt, _, hvt, _, rfl⟩, rfl⟩, _, hp0, hcase⟩ := hv
  rw [suppE_eq hp0] at hcase; cases vhon? with
  | none => rw [suppE_eq hcase]; exact ht vt hvt
  | some hc =>
      obtain ⟨vb, _, hbr⟩ := hcase; cases vb
      · rw [suppE_eq hbr]; exact ht vt hvt
      · rw [suppE_eq hbr]; exact hhon (some hc) hvhon hc rfl

private theorem suppCA_fwdProbeC_eq (capTag : SMTagDF → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (Lq : ℕ) (qBE : Expr AOps Γ .bool) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (exE : Expr AOps Γ (.list (fig8CtT (ℓ := ℓ) (Pt := Pt)))) {ρ : Env Γ}
    {exOut : List (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hv : SuppCA DFTbl (DFQ capTag) (fwdProbeC C K Dh encPt encT decT lam Lq qBE c'E exE) ρ exOut) :
    ∃ vex, SuppE DFTbl exE ρ vex ∧ exOut = vex := by
  obtain ⟨_, ⟨_, _, _, ⟨_, vex, _, hvex, rfl⟩, rfl⟩, vfind?, _, hopt⟩ := hv
  cases vfind? with
  | none => rw [suppE_eq hopt]; exact ⟨vex, hvex, rfl⟩
  | some _ => obtain ⟨_, _, hp⟩ := hopt; rw [suppE_eq hp]; exact ⟨vex, hvex, rfl⟩

private theorem suppCA_fwdOnAcceptC_f8ChalNat (capTag : SMTagDF → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qep Lq : ℕ)
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (ci?E : Expr AOps Γ (.opt .nat))
    (pkE : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt))) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool) (tE iE : Expr AOps Γ .nat)
    (mE : Expr AOps Γ (PlainT (ℓ := ℓ) (Pt := Pt))) (pq'E : Expr AOps Γ (B 32)) {ρ : Env Γ}
    {out : (Ty.prod (.opt (smRrT (ℓ := ℓ) (Pt := Pt) (PlainT (ℓ := ℓ) (Pt := Pt))))
      (simBaseT ℓ Pt)).denote}
    (hv : SuppCA DFTbl (DFQ capTag)
      (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq sE ci?E pkE qBE wE isDelE tE iE mE pq'E)
      ρ out)
    (hBase : ∀ s, SuppE DFTbl sE ρ s → F8ChalNatBase qep s)
    (ht60 : ∀ vt, SuppE DFTbl tE ρ vt → vt < 2 ^ 60) : F8ChalNatBase qep out.2 := by
  obtain ⟨_, ⟨vs, _, hvs, ⟨vci?, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨vt, _, hvt,
    ⟨_, _, _, ⟨_, _, _, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, vcs, hcs, hfin⟩ := hv
  have hBaseS := hBase vs hvs; have hvt60 := ht60 vt hvt
  have hOldCs : ∀ cs : List (ghostChainT ℓ Pt).denote,
      (cs = vs.2.2.2.2.2.1.1 ∨ cs = vs.2.2.2.2.2.1.2) → ∀ g ∈ cs, g.2.1 < 2 ^ 60 := by
    rintro cs (rfl | rfl) <;> [exact hBaseS.2.2.1; exact hBaseS.2.2.2.1]
  have hcs60 : ∀ g ∈ vcs, g.2.1 < 2 ^ 60 := by
    obtain ⟨_, hpCi, hciBr⟩ := hcs; rw [suppE_eq hpCi] at hciBr; cases vci? with
    | none =>
        obtain ⟨g', hg', hpush⟩ := hciBr
        obtain ⟨_, hpT, hg'Ep⟩ := ghostAcceptC_suppCA_epoch DFTbl (DFQ capTag) _ _ hg'
        rw [suppE_eq hpT] at hg'Ep; have hg'60 : g'.2.1 < 2 ^ 60 := hg'Ep ▸ hvt60
        obtain ⟨cs, _, hcsGet, hgPush, hmemPush⟩ := suppE_pushChainE DFTbl _ _ hpush; cases hgPush
        obtain ⟨_, hvch, hchSide⟩ := suppE_pGet DFTbl hcsGet
        obtain ⟨_, hpS, hvchEq⟩ := suppE_ssChains DFTbl hvch
        rw [suppE_eq hpS] at hvchEq; rw [hvchEq] at hchSide
        exact fun z hz => (hmemPush z hz).elim (hOldCs cs hchSide z) (· ▸ hg'60)
    | some _ =>
        obtain ⟨_, ⟨cs, _, hcsGet, ⟨_, _, _, _, rfl⟩, rfl⟩, g', hg', hset⟩ := hciBr
        obtain ⟨_, hvch, hchSide⟩ := suppE_pGet DFTbl hcsGet
        obtain ⟨_, hpS, hvchEq⟩ := suppE_ssChains DFTbl hvch
        rw [suppE_eq hpS] at hvchEq; rw [hvchEq] at hchSide
        obtain ⟨vg, hvg, hg'Ep⟩ := ghostAcceptC_suppCA_epoch DFTbl (DFQ capTag) _ _ hg'
        have hg'60 : g'.2.1 < 2 ^ 60 := by
          rw [hg'Ep]
          rcases suppE_listGetDConstE DFTbl 5 (.fst .v0) (.fst (.snd .v0))
              (.pair .none (.pair (.nat 0) (.pair (.nat 0) .nil))) hvg with ⟨_, hp, hmem⟩ | hdef
          · rw [suppE_eq hp] at hmem; exact hOldCs cs hchSide vg hmem
          · rw [suppE_eq hdef]; exact Nat.two_pow_pos 60
        exact fun z hz => (suppE_listSetAtConstE DFTbl 5 (.fst .v1) (.fst (.snd .v1)) .v0
          rfl rfl rfl hset z hz).elim (hOldCs cs hchSide z) (· ▸ hg'60)
  obtain ⟨_, hargFin, vdel, _, hdel⟩ := hfin; rw [suppE_eq hargFin] at hdel; cases vdel
  · obtain ⟨vlt, hvlt, hlt⟩ := hdel; have hvltEq := suppE_eq hvlt
    dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero, Env.get_cons_succ] at hvltEq; cases vlt
    · have htLe : vt ≤ qep + 1 := Nat.not_lt.mp (of_decide_eq_false hvltEq.symm)
      obtain ⟨vtriv, _, htriv⟩ := hlt; cases vtriv
      · obtain ⟨_, _, _, hbOut, rfl⟩ := htriv
        exact suppE_ssSetMirWin_f8ChalNat DFTbl hbOut fun _ h => by rw [suppE_eq h]; exact hBaseS
      · obtain ⟨_, _, _, hbOut, rfl⟩ := htriv
        exact suppE_ssAcceptUpdate_f8ChalNat DFTbl Lq qep hbOut
          (fun _ h => by rw [suppE_eq h]; exact hBaseS)
          (fun _ h => by rw [suppE_eq h]; exact htLe)
          (fun _ h => by rw [suppE_eq h]; exact hcs60)
    · rw [suppE_eq hlt]; exact hBaseS
  · obtain ⟨vtr, hvtr, hopt⟩ := hdel; have hvtrEq := suppE_eq hvtr; cases vtr with
    | none => rw [suppE_eq hopt]; exact hBaseS
    | some r0 =>
        have hr0Mem : r0 ∈ vs.1.2.2.2.2.2.1 := by
          dsimp only [mInTransitE, eLet, ssMir, mTrans, Expr.eval, Expr.v0, Expr.v1,
            Env.get_cons_zero, Env.get_cons_succ] at hvtrEq
          exact List.mem_of_mem_take (List.mem_of_find?_eq_some hvtrEq.symm)
        obtain ⟨_, _, _, hbOut, rfl⟩ := hopt
        exact suppE_ssAcceptUpdate_f8ChalNat DFTbl Lq qep hbOut
          (fun _ h => by rw [suppE_eq h]; exact hBaseS)
          (fun _ h => by rw [suppE_eq h]; exact Nat.le_trans (hBaseS.2.1 r0 hr0Mem) (Nat.le_succ qep))
          (fun _ h => by rw [suppE_eq h]; exact hcs60)

private theorem suppCA_fwdEvalCKSC_epoch_le (capTag : SMTagDF → ℕ) (idA idB : IdentityKey)
    (Lq T Kc B_cap : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} (sCE : Expr AOps Γ (simFullT ℓ Pt))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) {ρ : Env Γ} {r : (kDecOutT ℓ Pt).denote}
    (hv : SuppCA DFTbl (DFQ capTag)
      (fwdEvalCKSC C K idA idB Dh encPt encT decT lam Lq T Kc B_cap sCE qBE wE cE c'E)
      ρ (some (some r))) :
    ∃ vc' : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote, SuppE DFTbl c'E ρ vc' ∧ r.1 ≤ vc'.1.1 := by
  obtain ⟨_, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, vc', _, hvc', rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    vpred?, hpred, hcase⟩ := hv
  cases vpred? with
  | none =>
      obtain ⟨_, hp0, hle⟩ := suppCA_knownSeedDecryptAtomicFastC_epoch_le DFTbl (fig8SmIfaceDF ℓ Pt)
        (DFQ capTag) idA idB Lq Kc B_cap _ _ _ _ _ hcase
      rw [suppE_eq hp0] at hle; exact ⟨vc', hvc', hle⟩
  | some _ =>
      obtain ⟨_, hv0, hsomeO⟩ := hcase; cases hv0; injection hsomeO with hI; subst hI
      obtain ⟨_, ⟨vk?, _, hkept, hsent, rfl⟩, _, hpOpt, hor⟩ := hpred; rw [suppE_eq hpOpt] at hor
      cases vk? with
      | none =>
          have hEq := suppE_eq hor
          dsimp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hEq; rw [← hEq] at hsent
          obtain ⟨_, hp0, hle⟩ := suppE_sentEvalAtomicE_epoch_le DFTbl idA idB Lq B_cap _ _ _ hsent
          rw [suppE_eq hp0] at hle; exact ⟨vc', hvc', hle⟩
      | some _ =>
          obtain ⟨_, hvk0, hsomeK⟩ := hor; cases hvk0; injection hsomeK with hvk; subst hvk
          obtain ⟨_, hp0, hle⟩ := suppE_keptEvalAtomicE_epoch_le DFTbl idA idB T B_cap _ _ hkept
          rw [suppE_eq hp0] at hle; exact ⟨vc', hvc', hle⟩

private theorem suppCA_fwdAnswerC_nat (capTag : SMTagDF → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (idA idB : IdentityKey) (qep Lq T : ℕ) (stE : Expr AOps Γ (dfStepT ℓ Pt))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool)
    (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt)))
    (pq'E : Expr AOps Γ (B 32)) (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) {ρ : Env Γ}
    {out : (dfRecvOutT ℓ Pt).denote}
    (hv : SuppCA DFTbl (DFQ capTag)
      (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE isDelE ci?E pkE pq'E c'E)
      ρ out)
    (hst : ∀ vst, SuppE DFTbl stE ρ vst → F8ChalNatBase qep vst.1.1 ∧ ∀ c ∈ vst.2, CtNatLt60 c) :
    F8ChalNatBase qep out.2.1.1 ∧ (∀ c ∈ out.2.2, CtNatLt60 c) := by
  obtain ⟨_, ⟨vst, _, hvst, _, rfl⟩, vans?, hq, _, hvopt, hcaseOpt⟩ := hv
  obtain ⟨hBase, hEx⟩ := hst vst hvst; cases hvopt; cases vans? with
  | none => rw [suppE_eq hcaseOpt]; exact ⟨hBase, hEx⟩
  | some vrr =>
      obtain ⟨_, hvsum, hcaseSum⟩ := hcaseOpt; cases hvsum; cases vrr with
      | inl _ => rw [suppE_eq hcaseSum]; exact ⟨hBase, hEx⟩
      | inr acc =>
          have hAcc60 : acc.1 < 2 ^ 60 := by
            rcases acc with ⟨_, _, _⟩; obtain ⟨vb, _, hbr⟩ := hq
            cases vb <;> (obtain ⟨_, _, hQa⟩ := hbr; exact fig8CapNat_succ_eq ▸ hQa.2.2.1)
          obtain ⟨accOut, hacc, hret⟩ := hcaseSum
          have hBaseAcc := suppCA_fwdOnAcceptC_f8ChalNat capTag qep Lq _ _ _ _ _ _ _ _ _ _ hacc
            (fun _ h => by rw [suppE_eq h]; exact hBase) (fun _ h => by rw [suppE_eq h]; exact hAcc60)
          obtain ⟨_, _, _, ⟨_, _, hsCOut, hpEx, rfl⟩, rfl⟩ := hret; rw [suppE_eq hpEx]
          obtain ⟨_, ⟨_, _, _, ⟨_, _, hpB, _, rfl⟩, rfl⟩, _, _, hp0, _, rfl⟩ := hsCOut
          rw [suppE_eq hp0, suppE_eq hpB]; exact ⟨hBaseAcc, hEx⟩

private theorem suppCA_fwdHookC_nat (capTag : SMTagDF → ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (idA idB : IdentityKey) (qep q : ℕ) (stE : Expr AOps Γ (dfStepT ℓ Pt))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool)
    (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ (PK (ℓ := ℓ) (Pt := Pt)))
    (pq'E : Expr AOps Γ (B 32)) (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) {ρ : Env Γ} {out : (dfRecvOutT ℓ Pt).denote}
    (hv : SuppCA DFTbl (DFQ capTag)
      (fwdHookC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E honestCE c'E)
      ρ out)
    (hst : ∀ vst, SuppE DFTbl stE ρ vst → F8ChalNatBase qep vst.1.1 ∧ ∀ c ∈ vst.2, CtNatLt60 c)
    (hc' : ∀ vhc vc', SuppE DFTbl honestCE ρ (some vhc) → SuppE DFTbl c'E ρ vc' → vc'.1.1 < 2 ^ 60) :
    F8ChalNatBase qep out.2.1.1 ∧ (∀ c ∈ out.2.2, CtNatLt60 c) := by
  obtain ⟨_, ⟨vst, _, hvst, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _,
    ⟨vhc?, vc', hvhc?, hvc', rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    _, hpHc, hcaseHc⟩ := hv
  rw [suppE_eq hpHc] at hcaseHc; obtain ⟨hBase, hEx⟩ := hst vst hvst; cases vhc? with
  | none =>
      exact suppCA_fwdAnswerC_nat capTag idA idB qep q (50000 * q) _ _ _ _ _ _ _ _ hcaseHc
        (fun _ h => by rw [suppE_eq h]; exact ⟨hBase, hEx⟩)
  | some vhc =>
      have hvc'60 := hc' vhc vc' hvhc? hvc'; obtain ⟨vb, _, hbr⟩ := hcaseHc; cases vb
      · exact suppCA_fwdAnswerC_nat capTag idA idB qep q (50000 * q) _ _ _ _ _ _ _ _ hbr
          (fun _ h => by rw [suppE_eq h]; exact ⟨hBase, hEx⟩)
      · obtain ⟨vcks?, hcks, _, hvcksOpt, hcaseCks⟩ := hbr; cases hvcksOpt; cases vcks? with
        | none =>
            obtain ⟨_, hprobe, hret⟩ := hcaseCks
            obtain ⟨_, hpEx0, rfl⟩ := suppCA_fwdProbeC_eq capTag q _ _ _ hprobe
            have h1 := suppE_eq hpEx0; subst h1; rw [suppE_eq hret]; exact ⟨hBase, hEx⟩
        | some r? =>
            obtain ⟨_, hargR, _, hpR, hcaseR⟩ := hcaseCks
            rw [suppE_eq hargR] at hpR hcaseR; rw [suppE_eq hpR] at hcaseR; cases r? with
            | none => rw [suppE_eq hcaseR]; exact ⟨hBase, hEx⟩
            | some r_kdec =>
                have hrLt : r_kdec.1 < 2 ^ 60 := by
                  obtain ⟨_, hpC', hle⟩ := suppCA_fwdEvalCKSC_epoch_le capTag idA idB q
                    (50000 * q) (25001 * q + 25000) (2 ^ 32) _ _ _ _ _ hcks
                  rw [suppE_eq hpC'] at hle; exact Nat.lt_of_le_of_lt hle hvc'60
                obtain ⟨vdl?, _, _, hvdlOpt, hcaseDl⟩ := hcaseR; cases hvdlOpt; cases vdl? with
                | none => rw [suppE_eq hcaseDl]; exact ⟨hBase, hEx⟩
                | some vrr =>
                    obtain ⟨_, hvsum, hcaseSum⟩ := hcaseDl; cases hvsum; cases vrr with
                    | inl _ => rw [suppE_eq hcaseSum]; exact ⟨hBase, hEx⟩
                    | inr _ =>
                        obtain ⟨accOut, hacc, hret⟩ := hcaseSum
                        have hBaseAcc := suppCA_fwdOnAcceptC_f8ChalNat capTag qep q
                          _ _ _ _ _ _ _ _ _ _ hacc (fun _ h => by rw [suppE_eq h]; exact hBase)
                          (fun _ h => by rw [suppE_eq h]; exact hrLt)
                        obtain ⟨_, _, _, ⟨_, _, hsCOut, hpEx, rfl⟩, rfl⟩ := hret; rw [suppE_eq hpEx]
                        obtain ⟨_, ⟨_, _, _, ⟨_, _, hpB, _, rfl⟩, rfl⟩, _, _, hp0, _, rfl⟩ := hsCOut
                        rw [suppE_eq hp0, suppE_eq hpB]; exact ⟨hBaseAcc, hEx⟩

private theorem dfChalNat_recvHook (capTag : SMTagDF → ℕ) (idA idB : IdentityKey) (qep q : ℕ)
    (inp : (dfRecvInT ℓ Pt).denote) (vr : (dfRecvOutT ℓ Pt).denote)
    (hBase : F8ChalNatBase qep inp.1.1.1) (hEx : ∀ c ∈ inp.1.2, CtNatLt60 c)
    (hv : SuppCA DFTbl (DFQ capTag) (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q)
      (.cons inp .nil) vr) : F8ChalNatBase qep vr.2.1.1 ∧ (∀ c ∈ vr.2.2, CtNatLt60 c) := by
  obtain ⟨vref, _, href⟩ := hv; cases vref
  · obtain ⟨vp?, _, _, hvp0, hparse⟩ := href; cases hvp0; cases vp? with
    | none => rw [suppE_eq hparse]; exact ⟨hBase, hEx⟩
    | some _ =>
        obtain ⟨vci?, _, hci⟩ := hparse; cases vci? with
        | none =>
            obtain ⟨y, hy, hwk⟩ := hci
            have hcall := suppCA_renComp DFTbl (DFQ capTag) singletonWk _ (ρ₁ := .cons y .nil)
              (fun _ v => by cases v with | zero => rfl | succ v' => nomatch v') hwk
            obtain ⟨_, _, hpSt, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, yhc?, _, hyhc?, rfl⟩,
              rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy; rw [suppE_eq hpSt] at hcall
            have hHon : ∀ hc, yhc? = some hc → hc.1.1 < 2 ^ 60 := fun hc hEq =>
              (suppE_fwdHonestCE_lt60 q _ _ _ (hEq ▸ hyhc?)
                (fun _ h => by rw [suppE_eq h]; exact hBase.2.2.2.2)).1
            obtain ⟨vb1, _, hbr1⟩ := hcall; cases vb1
            · obtain ⟨vb2, _, hbr2⟩ := hbr1; cases vb2
              · obtain ⟨vb3, _, hbr3⟩ := hbr2; cases vb3
                · obtain ⟨vT?, _, hcaseT⟩ := hbr3
                  have hAmb : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {ρ' : Env Γ'} {sCOut sCE qBE},
                      SuppE DFTbl (fwdScAmbE C K Dh encPt encT decT lam sCE qBE) ρ' sCOut →
                      (∀ s0, SuppE DFTbl sCE ρ' s0 → s0 = inp.1.1) → F8ChalNatBase qep sCOut.1 :=
                    fun h hs => suppE_fwdScAmbE_f8ChalNat h fun _ h0 => hs _ h0 ▸ hBase
                  cases vT? with
                  | none =>
                      obtain ⟨_, _, _, ⟨_, _, hsCOut, hpEx, rfl⟩, rfl⟩ := hcaseT; rw [suppE_eq hpEx]
                      exact ⟨hAmb hsCOut fun _ h => suppE_eq h, hEx⟩
                  | some _ =>
                      obtain ⟨vev, hvev, hbrEv⟩ := hcaseT; cases vev
                      · refine suppCA_fwdHookC_nat capTag idA idB qep q _ _ _ _ _ _ _ _ _ hbrEv
                          (fun _ h => by
                            obtain ⟨_, _, hsCOut, hpEx, rfl⟩ := h; rw [suppE_eq hpEx]
                            exact ⟨hAmb hsCOut fun _ h => suppE_eq h, hEx⟩) fun vhc vc' hvhc hvc' => ?_
                        have hEqHc : some vhc = yhc? := suppE_eq hvhc
                        have hvhc60 : vhc.1.1 < 2 ^ 60 := hHon vhc hEqHc.symm
                        have hvevEq := suppE_eq hvev
                        exact suppE_fwdMkCE_epoch_lt60 _ _ _ _ hvc'
                          (fun _ h hc hhc => hHon hc ((suppE_eq h).symm.trans hhc)) fun _ hvt => by
                            rw [suppE_eq hvt]; subst hEqHc
                            dsimp only [fwdEvictedE, eLet, pGet, mEpoch, ssMir, scBase,
                              Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hvevEq ⊢
                            exact (not_decide_false hvevEq) ▸ hvhc60
                      · obtain ⟨_, ⟨_, _, ⟨_, _, hsCOut, hpEx, rfl⟩, _, rfl⟩, vb, _, hbr⟩ := hbrEv
                        rw [suppE_eq hpEx] at hbr
                        have hBaseAmb := hAmb hsCOut fun _ h => suppE_eq h
                        cases vb
                        · exact suppCA_fwdAnswerC_nat capTag idA idB qep q (50000 * q) _ _ _ _ _ _ _ _ hbr
                            (fun _ h => by rw [suppE_eq h]; exact ⟨hBaseAmb, hEx⟩)
                        · obtain ⟨_, hprobe, hret⟩ := hbr
                          obtain ⟨_, hpEx0, rfl⟩ := suppCA_fwdProbeC_eq capTag q _ _ _ hprobe
                          have h1 := suppE_eq hpEx0; subst h1; rw [suppE_eq hret]; exact ⟨hBaseAmb, hEx⟩
                · obtain ⟨_, _, _, ⟨_, _, hsCOut, hpEx, rfl⟩, rfl⟩ := hbr3; rw [suppE_eq hpEx]
                  exact ⟨suppE_fwdScAmbE_f8ChalNat hsCOut fun _ h => by rw [suppE_eq h]; exact hBase, hEx⟩
              · rw [suppE_eq hbr2]; exact ⟨hBase, hEx⟩
            · rw [suppE_eq hbr1]; exact ⟨hBase, hEx⟩
        | some _ =>
            obtain ⟨y, hy, hwk⟩ := hci
            have hcall := suppCA_renComp DFTbl (DFQ capTag) singletonWk _ (ρ₁ := .cons y .nil)
              (fun _ v => by cases v with | zero => rfl | succ v' => nomatch v') hwk
            obtain ⟨_, _, hpSt, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _,
              ⟨yhc?, _, hyhc?, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hy; rw [suppE_eq hpSt] at hcall
            have hHon : ∀ hc, yhc? = some hc → hc.1.1 < 2 ^ 60 := fun hc hEq =>
              (suppE_fwdHonestCE_lt60 q _ _ _ (hEq ▸ hyhc?)
                (fun _ h => by rw [suppE_eq h]; exact hBase.2.2.2.2)).1
            obtain ⟨vrej, _, hbr⟩ := hcall; cases vrej
            · exact suppCA_fwdHookC_nat capTag idA idB qep q _ _ _ _ _ _ _ _ _ hbr
                (fun _ h => by rw [suppE_eq h]; exact ⟨hBase, hEx⟩)
                (fun _ _ _ hvc' => suppE_fwdMkCE_epoch_lt60 _ _ _ _ hvc'
                  (fun _ h hc hhc => hHon hc ((suppE_eq h).symm.trans hhc)) fun _ h => by
                    obtain ⟨_, ⟨_, hg, rfl⟩, rfl⟩ := h
                    exact suppE_getChainDE_epoch_lt60 DFTbl (qep := qep) _ _ _
                      (fun _ h' => by rw [suppE_eq h']; exact hBase) hg)
            · rw [suppE_eq hbr]; exact ⟨hBase, hEx⟩
  · rw [suppE_eq href]; exact ⟨hBase, hEx⟩

/-- The `#52` `Extra` instance: `HonestSerLeDF` together with a companion invariant `N`. -/
@[expose] def dfExtra (N : (dfHaltedT ℓ Pt).denote → Prop) (s : (dfHaltedT ℓ Pt).denote) : Prop :=
  HonestSerLeDF s ∧ N s

/-- Closed `#52` `hExtraInit` at `dfExtra (DFChalNatInv qep')`. -/
theorem dfExtra_chalNat_init {n q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep' : ℕ) :
    ∀ v ∈ gsupp (reSampI
          (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
          (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
            (pos_of_ramWordWindow hWin)))
        (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
        (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
          (pos_of_ramWordWindow hWin)
          (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam))
          (.cons () .nil)),
      dfExtra (DFChalNatInv qep') v.2 :=
  fun v hv => dfInitHaltedC_honestAndChalNat_suppC qep' _ v
    (gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) _ _ _ _ hv)

private theorem dfChalNat_stepSuppCA {n qep q : ℕ} (idA idB : IdentityKey)
    (s : (dfHaltedT ℓ Pt).denote) (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote)
    (hInv : DFChalNatInv (min qep (q + 4)) s) {v}
    (hA : SuppCA DFTbl (DFQ (fig8DFAnsCap ℓ q n))
      (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q)
      (.cons s (.cons qv .nil)) v) : DFChalNatInv (min qep (q + 4)) v.2 := by
  obtain ⟨ve, _, hbr⟩ := hA; cases ve with
  | inl x => exact dfChalNat_sendArm idA idB (fig8DFAnsCap ℓ q n) (min qep (q + 4)) q x s _ hInv hbr
  | inr _ =>
      obtain ⟨ve2, hve2, hbr2⟩ := hbr
      dsimp only [SuppE, Env.get] at hve2; subst hve2; cases ve2 with
      | inl y =>
          obtain ⟨_, -, vr, ⟨_, hpair, hwk⟩, _, _, -, hret, hvEq⟩ := hbr2
          obtain ⟨v1, _, hv1, _, rfl⟩ := hret
          rw [suppE_eq hpair] at hwk; rw [hvEq, suppE_eq hv1]
          exact dfChalNat_recvHook (fig8DFAnsCap ℓ q n) idA idB (min qep (q + 4)) q (s.1, y) vr
            hInv.1 hInv.2 (suppCA_renameM _ _ _ (fun _ w => by cases w with | zero => rfl | succ w' => nomatch w') hwk)
      | inr qB =>
          obtain ⟨vc, hcorr, _, _, -, hret, hvEq⟩ := hbr2; rw [hvEq, suppE_eq hret]
          exact dfChalNat_corrArm idA idB (min qep (q + 4)) q qB s _ hInv (suppC_of_suppCA _ _ _ _ hcorr)

section
attribute [local irreducible] wireEval liftSessReC gsupp SuppCA dfStepHaltedC

/-- Closed `#52` `hExtraStep` at `dfExtra (DFChalNatInv (min qep (q + 4)))`. -/
theorem dfExtra_chalNat_step {n qep q : ℕ} (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hHonStep : ∀ (idA idB : IdentityKey) (s : (dfHaltedT ℓ Pt).denote)
      (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote), HonestSerLeDF s →
      ∀ v ∈ gsupp (reSampI
            (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
            (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
              (pos_of_ramWordWindow hWin)))
          (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
            (pos_of_ramWordWindow hWin)
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
            (.cons s (.cons qv .nil))), HonestSerLeDF v.2) :
    ∀ (idA idB : IdentityKey) (k : ℕ) (s : (dfHaltedT ℓ Pt).denote),
      k < q → DFReach ℓ q (k + 1) s → dfExtra (DFChalNatInv (min qep (q + 4))) s →
      ∀ (t : (SessG ℓ).Domain), Q_sess ℓ n t →
      ∀ v ∈ gsupp (reSampI
            (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
            (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
              (pos_of_ramWordWindow hWin)))
          (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
            (pos_of_ramWordWindow hWin)
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
            (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        dfExtra (DFChalNatInv (min qep (q + 4))) v.2 := by
  intro idA idB _ s _ _ hEx t _ v hv
  have hA := gsupp_liftSessReC_sub_suppCA C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    (pos_of_ramWordWindow hWin) _ _ _ hv
  exact ⟨hHonStep idA idB s _ hEx.1 v hv, dfChalNat_stepSuppCA idA idB s _ hEx.2 hA⟩

end
end DFPres

end Computational.Proofs.WordRAM.Session.SessRestRegimeChalNatInv

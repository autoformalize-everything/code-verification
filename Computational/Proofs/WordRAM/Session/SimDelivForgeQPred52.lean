/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase  -- proof-setup: allow-public-import dfHaltedT, dfStepHaltedC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import sessFig8DFQPred appears in exported signatures
public import Computational.Proofs.WordRAM.Session.DFChalNatInvStep  -- proof-setup: allow-public-import dfExtra appears in exported signatures
public import Computational.Proofs.WordRAM.Session.F8ChalNatInvDef  -- proof-setup: allow-public-import DFChalNatInv appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8CapNat appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fig8SmDFWireBij appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8DFAnsCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import Q_sess, RAMWordWindow, liftSessReC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit  -- proof-setup: allow-public-import DFReach appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe  -- proof-setup: allow-public-import HonestSerLeDF appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import dfChalAnsA_opCap, sessOpAnsCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessRestRegimeSimQPred  -- proof-setup: allow-public-import sessChalQPred appears in exported signatures
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import sessionWireMin, sessionRAMTimeMax appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift
import Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFSendHalted
import Computational.Proofs.WordRAM.Session.OuterDFSimQPredDF
import Computational.Proofs.WordRAM.Session.OuterDFSimSuppC
import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore
import Computational.Proofs.WordRAM.Session.SessRestRegimeChalNatInv
import ProofLib.Solvers

/-!
# `#52` `hStepQPred` and `DFChalNatInv` Step Assembly (`SimDelivForgeQPred52`)

**Not trusted** (`Computational/Proofs/` only). Proves `#52` (`SimDeliverForge`) per-step
`compQFit` for `sessChalQPred (fig8SmDFWireBij ℓ Pt) (sessFig8DFQPred ℓ n)` (`dfStepHaltedC_qpred`)
and delegates `dfExtra_chalNat_step` to `SessRestRegimeChalNatInv`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq orE pGet sendsInE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG SessG sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (B BV256 BV512 Comp Env Expr Iface Ops PK PlainT PtT SMTagDF Sig Ty U32 Var
  atomicSessionOps atomicSig e2eSessionCodec fig8CtT fig8SmIfaceDF lctT smQT)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp spqrRecvAtomicC
  spqrSendAtomicC wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailBadHalted (honestExchangeFailsPolyC
  issue1275FixEsPolyC swapChunk64StepC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE
  kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (classifySmQEH
  dfDrawRcOptC dfDrawRqC dfHaltedT dfRecvArgTH dfSendArgTH dfSendStepHaltedC dfStepHaltedC
  nextKemCandPolyC smRRecvPackEH stepKemFailSendPolyC wkTop1CompH)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd (dfRecvHookC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost (dfRecvNewInT
  dfRecvSameInT dfStepT fwdAmbCondE fwdAnswerC fwdEvalCKSC fwdEvictC fwdHonestCE fwdHookC fwdMkCE
  fwdOnAcceptC fwdProbeC fwdRecvDispatchC fwdRecvNewC fwdRecvSameC fwdResyncC fwdScAmbE singletonWk)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (candFinishIterC chainSeedIterC
  kDecOutT knownSeedBAtomicFastC knownSeedDecryptAtomicFastC lctSaltEqAtomicE lctSaltEqOfLctAtomicE
  parseBodyE parseOutT parseRecvAtomicC parseRecvRawAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT simBaseT simFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (anyChainKeyNoneE eLet
  eraseFirstNatC getChainDE ghostAcceptC listGetDConstE mEpoch mInWinE modifyChainAcceptC sOpPure
  scBase scKept scMk scSent scSetBase scSnaps ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq
  ssSetAmb ssStopped ssUnackA)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap (mkPubAtomicC)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed guardQ liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_findML_mem mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (renComp_eq_renameM)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (sessChalQDom)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (fig8DFNatFit60 sessFig8DFQPred
  sessQueryMaxF8 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.DFChalNatInvStep (dfExtra)
open Computational.Proofs.WordRAM.Session.F8ChalNatInvDef (CtNatLt60 DFChalNatInv F8ChalNatBase
  HonestCtNatLt60)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (ptStbl sessBaseIface sessPtIface
  sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (Q_sess liftSessReC valFitsW_smQenc)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFReach dfReach_valFitsW)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC_renameM liftSessReE)
open Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerLe (HonestSerLeDF)
open Computational.Proofs.WordRAM.Session.OuterDFSimQFitDFSendHalted (dfStepHaltedC_send_qfitN)
open Computational.Proofs.WordRAM.Session.OuterDFSimQPredDF (compQFit_and
  compQFit_liftSessReC_caseSum2 compQFit_liftSessReC_of_queriesIn_gen
  dfStepHaltedC_compQFit_minQep liftTagSet ramWidthOK_mono_qep')
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppC (gsupp_liftSessReC_sub_suppC
  gsupp_withBaseSmp sessReSampFn_support_sub' wireEval_dropSamplePtC)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppC liftE_of_qFree'
  suppE_eq_eval_of_qFree)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SessRestRegimeChalNatInv (listGetDConstE_mem_or_eq
  qFree_listGetDConstE)
open Computational.Proofs.WordRAM.Session.SessRestRegimeSimQPred (compQFit_congr compQFit_renameM
  liftSessReC_bind_qpred liftSessReC_bind_uncond_qpred liftSessReC_caseOpt_gsupp_qpred
  liftSessReC_caseOpt_qFree_qpred liftSessReC_ite_qpred_uncond liftSessReC_qpred_of_queriesIn_false
  liftSessReC_query_qFree_qpred liftSessReC_ret_bind_qFree_qpred liftSessReE_qpred
  qFree_findChainIdxE queriesIn_liftCompEmpty_loc queriesIn_parseRecvAtomicC queriesIn_renComp_loc
  queriesIn_renameM_loc sessChalQPred)

namespace Computational.Proofs.WordRAM.Session.SimDelivForgeQPred52

/-! ## §1. DF Receive-Arm `fig8DFNatFit60` Walk -/

section DFRecvNatFit

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "DFI" => withAtomicSmp (fig8SmIfaceDF ℓ Pt)
local notation "DFTbl" => sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
local notation "DFJ" hw0:max =>
  reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
local notation "DFQFit" A:max hw0:max c:max ρ:max =>
  compQFit A (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) fig8DFNatFit60)
    (OuterDFSimDFSOKLift.liftSessReC (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) hw0 c) ρ

omit [BitCodec Pt] in
private theorem queriesIn_fwdEvalCKSC (idA idB : IdentityKey) (Lq T Kc B_cap : ℕ)
    (U : SMTagDF → Prop) {Γ : List (Ty ASig)} (sCE : Expr AOps Γ _) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) (cE c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) :
    QueriesIn (I := DFI) U
      (fwdEvalCKSC C K idA idB Dh encPt encT decT lam Lq T Kc B_cap sCE qBE wE cE c'E) := by
  dsimp only [fwdEvalCKSC, knownSeedDecryptAtomicFastC, knownSeedBAtomicFastC, candFinishIterC,
    chainSeedIterC, QueriesIn]
  exact ⟨trivial, ⟨trivial, ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩

omit [BitCodec Pt] in
private theorem queriesIn_fwdOnAcceptC (qep Lq : ℕ) (U : SMTagDF → Prop) {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ _) (ci?E : Expr AOps Γ _) (pkE : Expr AOps Γ _) (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool) (tE iE : Expr AOps Γ .nat)
    (mE : Expr AOps Γ _) (pq'E : Expr AOps Γ (B 32)) :
    QueriesIn (I := DFI) U
      (fwdOnAcceptC C K Dh encPt encT decT lam qep Lq sE ci?E pkE qBE wE isDelE tE iE mE pq'E) := by
  dsimp only [fwdOnAcceptC, modifyChainAcceptC, ghostAcceptC, eraseFirstNatC, QueriesIn]
  exact ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩,
    ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩

omit [BitCodec Pt] in
private theorem suppC_parseRecvAtomicC_lct_lt60 {Bc : ℕ} (idA idB : IdentityKey)
    {Γ : List (Ty ASig)} {qBE : Expr AOps Γ .bool} {pqE wE : Expr AOps Γ (B 32)} {ρ : Env Γ}
    {parsed : (parseOutT ℓ Pt).denote}
    (h : SuppC DFTbl (parseRecvAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) DFI idA idB Bc qBE pqE wE) ρ (some parsed)) :
    parsed.2.2.2.2.1 < 2 ^ 60 := by
  dsimp only [parseRecvAtomicC, parseRecvRawAtomicC, SuppC] at h
  rcases h with ⟨_, -, vb1, -, h1⟩; cases vb1
  · rcases h1 with ⟨_ | sp, -, h2⟩
    · exact nomatch h2
    · rcases h2 with ⟨vb2, -, h3⟩; cases vb2
      · rcases h3 with ⟨_, -, _ | _, -, h4⟩
        · exact nomatch h4
        · rcases h4 with ⟨vp, hvp, hEq⟩; cases Option.some.inj hEq.symm
          dsimp only [parseBodyE] at hvp
          rcases hvp with ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨_, _, -, ⟨_, _, hvc, -, rfl⟩, rfl⟩, rfl⟩,
            rfl⟩, rfl⟩
          rw [suppE_eq_eval_of_qFree DFTbl _ _ rfl hvc]
          change sp.1.2.2.1.toNat + 1 < 2 ^ 60; have := sp.1.2.2.1.isLt; bound_solve
      · exact nomatch h3
  · exact nomatch h1

private theorem dfFindB_gsupp_mem {hw0 : 0 < w} {A : AnsPred (DFJ hw0)} {Kf : ℕ}
    {Γ : List (Ty ASig)} {a : Ty ASig} {l : Expr AOps Γ (.list a)} {p : Expr AOps (a :: Γ) .bool}
    (hql : qFree DFTbl l = true) {ρ : Env Γ} {v : a.denote}
    (hv : some v ∈ gsupp (DFJ hw0) A (wireEval (liftSessReE (W := Fig8DFG Pt ℓ) C K Dh encPt encT
      decT lam (fig8SmIfaceDF ℓ Pt) hw0 (.findB Kf l p)) ρ)) : v ∈ l.eval ρ := by
  have h1 := gsupp_reSampC_subset (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
    (fig8SmIfaceDF ℓ Pt) w hw0) (fun s x => sessReSampFn_support_sub' hw0 s x) A _ ρ hv
  erw [wireEval_dropSamplePtC] at h1
  let PtI := sessPtIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
  have h2 : some v ∈ gsupp PtI A (wireEval (liftE DFI
      (TEmbed.mid (sessPrimSpec ℓ Pt) (Fig8DFG Pt ℓ)) DFTbl
      (ptStbl ℓ Pt (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt)) (.findB Kf l p)) ρ) :=
    Eq.mp (congrArg (some v ∈ ·) (gsupp_withBaseSmp PtI A _)) h1
  by_cases hqf : qFree DFTbl (.findB Kf l p) = true
  · rw [liftE_of_qFree' _ _ _ _ _ hqf] at h2
    exact List.mem_of_mem_take (List.mem_of_find?_eq_some (mem_gsupp_pure h2).symm)
  · rw [liftE, guardQ, Bool.eq_false_iff.mpr hqf] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at h2
    obtain ⟨vl, hvl, hfind⟩ := mem_gsupp_bind h2
    rw [liftE_of_qFree' _ _ _ _ l hql] at hvl; cases (mem_gsupp_pure hvl).symm
    exact List.mem_of_mem_take (gsupp_findML_mem (I := PtI) A _ ((l.eval ρ).take Kf) v hfind)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem dfNatFit_dl (qB : Bool) (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (hc : CtNatLt60 c) : fig8DFNatFit60 ((fig8SmDFWireBij ℓ Pt).toQ .dl (qB, c)) := by
  rcases c with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; exact hc

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem dfNatFit_ij (qB : Bool) (c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (hc : CtNatLt60 c) : fig8DFNatFit60 ((fig8SmDFWireBij ℓ Pt).toQ .ij (qB, c)) := by
  rcases c with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; exact hc

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem dfNatFit_df (qB : Bool) (c1 c2 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (hc1 : CtNatLt60 c1) (hc2 : CtNatLt60 c2) :
    fig8DFNatFit60 ((fig8SmDFWireBij ℓ Pt).toQ .df (qB, (c1, c2))) := by
  rcases c1 with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; rcases c2 with ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; exact ⟨hc1, hc2⟩

section Walk

attribute [local irreducible] liftSessReC compQFit sessChalQPred

private theorem dfE {hw0 : 0 < w} (A : AnsPred (DFJ hw0)) {Γ : List (Ty ASig)} {t : Ty ASig}
    (e : Expr AOps Γ t) (ρ : Env Γ) : DFQFit A hw0 (.ret e) ρ :=
  liftSessReE_qpred (fig8SmDFWireBij ℓ Pt) A e ρ

private theorem dfNoQ {hw0 : 0 < w} (A : AnsPred (DFJ hw0)) {Γ : List (Ty ASig)} {t : Ty ASig}
    (c : Comp AOps DFI Γ t) (hq : QueriesIn (fun _ => False) c) (ρ : Env Γ) :
    DFQFit A hw0 c ρ :=
  liftSessReC_qpred_of_queriesIn_false (fig8SmDFWireBij ℓ Pt) A c hq ρ

private theorem dfBind {hw0 : 0 < w} {A : AnsPred (DFJ hw0)} {Γ : List (Ty ASig)} {a t : Ty ASig}
    {c : Comp AOps DFI Γ a} {k : Comp AOps DFI (a :: Γ) t} {ρ : Env Γ}
    (hc : DFQFit A hw0 c ρ) (hk : ∀ v, DFQFit A hw0 k (.cons v ρ)) :
    DFQFit A hw0 (.bind c k) ρ :=
  liftSessReC_bind_uncond_qpred (fig8SmDFWireBij ℓ Pt) hc hk

private theorem dfRetBind {hw0 : 0 < w} {A : AnsPred (DFJ hw0)} {Γ : List (Ty ASig)} {a t : Ty ASig}
    {e : Expr AOps Γ a} {k : Comp AOps DFI (a :: Γ) t} {ρ : Env Γ}
    (hq : qFree DFTbl e = true) (hk : DFQFit A hw0 k (.cons (e.eval ρ) ρ)) :
    DFQFit A hw0 (.bind (.ret e) k) ρ :=
  liftSessReC_ret_bind_qFree_qpred (fig8SmDFWireBij ℓ Pt) hq hk

private theorem dfIte {hw0 : 0 < w} {A : AnsPred (DFJ hw0)} {Γ : List (Ty ASig)} {t : Ty ASig}
    {b : Expr AOps Γ .bool} {c d : Comp AOps DFI Γ t} {ρ : Env Γ}
    (hc : DFQFit A hw0 c ρ) (hd : DFQFit A hw0 d ρ) : DFQFit A hw0 (.ite b c d) ρ :=
  liftSessReC_ite_qpred_uncond (fig8SmDFWireBij ℓ Pt) hc hd

private theorem dfCaseOpt {hw0 : 0 < w} {A : AnsPred (DFJ hw0)} {Γ : List (Ty ASig)}
    {a t : Ty ASig} {e : Expr AOps Γ (.opt a)} {n : Comp AOps DFI Γ t}
    {s : Comp AOps DFI (a :: Γ) t} {ρ : Env Γ} (hq : qFree DFTbl e = true)
    (hn : e.eval ρ = none → DFQFit A hw0 n ρ)
    (hs : ∀ x, e.eval ρ = some x → DFQFit A hw0 s (.cons x ρ)) :
    DFQFit A hw0 (.caseOpt e n s) ρ :=
  liftSessReC_caseOpt_qFree_qpred (fig8SmDFWireBij ℓ Pt) hq hn hs

private theorem dfQuery {hw0 : 0 < w} {A : AnsPred (DFJ hw0)} {Γ : List (Ty ASig)}
    {g : SMTagDF} {e : Expr AOps Γ ((fig8SmIfaceDF ℓ Pt).dom g)} {ρ : Env Γ}
    (hq : qFree DFTbl e = true) (hpred : fig8DFNatFit60 ((fig8SmDFWireBij ℓ Pt).toQ g (e.eval ρ))) :
    DFQFit A hw0 (.query (I := DFI) g e) ρ :=
  liftSessReC_query_qFree_qpred (fig8SmDFWireBij ℓ Pt) hq hpred

private theorem fwdProbeC_natFit {hw0 : 0 < w} {Lq : ℕ} (A : AnsPred (DFJ hw0))
    {Γ : List (Ty ASig)} (qBE : Expr AOps Γ .bool)
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (exE : Expr AOps Γ (.list (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (hqQ : qFree DFTbl qBE = true) (hqC : qFree DFTbl c'E = true) (hqEx : qFree DFTbl exE = true)
    (ρ : Env Γ) (hc' : CtNatLt60 (c'E.eval ρ)) (hEx : ∀ c ∈ exE.eval ρ, CtNatLt60 c) :
    DFQFit A hw0 (fwdProbeC C K Dh encPt encT decT lam Lq qBE c'E exE) ρ := by
  dsimp only [fwdProbeC]
  refine dfRetBind (by simp only [qFree, hqQ, hqC, hqEx, Bool.true_and]) ?_
  generalize hvp : (Expr.pair qBE (.pair c'E exE)).eval ρ = vp
  have hvpC : vp.2.1 = c'E.eval ρ := congrArg (fun z => z.2.1) hvp.symm
  have hvpEx : vp.2.2 = exE.eval ρ := congrArg (fun z => z.2.2) hvp.symm
  refine liftSessReC_caseOpt_gsupp_qpred (fig8SmDFWireBij ℓ Pt) A (dfE A _ _) fun c1 hc1 => ?_
  have hc1In : c1 ∈ vp.2.2 := dfFindB_gsupp_mem rfl hc1
  rw [hvpEx] at hc1In
  exact dfBind (dfQuery rfl (dfNatFit_df vp.1 c1 vp.2.1 (hEx c1 hc1In) (hvpC ▸ hc')))
    fun _ => dfE A _ _

private theorem fwdResyncC_natFit {hw0 : 0 < w} {qep Lq T : ℕ} (idA idB : IdentityKey)
    (A : AnsPred (DFJ hw0)) {Γ : List (Ty ASig)} (stE : Expr AOps Γ (dfStepT ℓ Pt))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (ci?E : Expr AOps Γ (.opt .nat))
    (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (cE : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (rE : Expr AOps Γ (.opt (kDecOutT ℓ Pt)))
    (hqTup : qFree DFTbl
      (.pair stE (.pair qBE (.pair wE (.pair ci?E (.pair pkE (.pair pq'E (.pair cE rE))))))) = true)
    (ρ : Env Γ) (hc0 : CtNatLt60 (cE.eval ρ)) :
    DFQFit A hw0
      (fwdResyncC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE ci?E pkE pq'E cE rE) ρ := by
  dsimp only [fwdResyncC]
  exact dfRetBind hqTup (dfCaseOpt rfl (fun _ => dfE A _ _) fun _ _ =>
    dfBind (dfQuery rfl (dfNatFit_dl _ _ hc0)) fun _ =>
      dfNoQ A _ (by
        dsimp only [QueriesIn]
        exact ⟨trivial, trivial, queriesIn_fwdOnAcceptC _ _ _ _ _ _ _ _ _ _ _ _ _, trivial⟩) _)

private theorem fwdAnswerC_natFit {hw0 : 0 < w} {qep Lq T : ℕ} (idA idB : IdentityKey)
    (A : AnsPred (DFJ hw0)) {Γ : List (Ty ASig)} (stE : Expr AOps Γ (dfStepT ℓ Pt))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool)
    (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hqTup : qFree DFTbl
      (.pair stE (.pair qBE (.pair wE (.pair isDelE (.pair ci?E (.pair pkE (.pair pq'E c'E))))))) = true)
    (ρ : Env Γ) (hc' : CtNatLt60 (c'E.eval ρ)) :
    DFQFit A hw0
      (fwdAnswerC C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE isDelE ci?E pkE pq'E c'E) ρ := by
  dsimp only [fwdAnswerC]
  exact dfRetBind hqTup (dfBind
    (dfIte (dfQuery rfl (dfNatFit_dl _ _ hc')) (dfQuery rfl (dfNatFit_ij _ _ hc')))
    fun _ => dfNoQ A _ (by
      dsimp only [QueriesIn]
      exact ⟨trivial, trivial, queriesIn_fwdOnAcceptC _ _ _ _ _ _ _ _ _ _ _ _ _, trivial⟩) _)

private theorem fwdHookC_natFit {hw0 : 0 < w} {qep q : ℕ} (idA idB : IdentityKey)
    (A : AnsPred (DFJ hw0)) {Γ : List (Ty ASig)} (stE : Expr AOps Γ (dfStepT ℓ Pt))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (isDelE : Expr AOps Γ .bool)
    (ci?E : Expr AOps Γ (.opt .nat)) (pkE : Expr AOps Γ PK) (pq'E : Expr AOps Γ (B 32))
    (honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
    (c'E : Expr AOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hqSt : qFree DFTbl stE = true) (hqQ : qFree DFTbl qBE = true) (hqW : qFree DFTbl wE = true)
    (hqDel : qFree DFTbl isDelE = true) (hqCi : qFree DFTbl ci?E = true)
    (hqPk : qFree DFTbl pkE = true) (hqPq : qFree DFTbl pq'E = true)
    (hqHon : qFree DFTbl honestCE = true) (hqC : qFree DFTbl c'E = true)
    (ρ : Env Γ) (hHon : ∀ c0, honestCE.eval ρ = some c0 → CtNatLt60 c0)
    (hc' : CtNatLt60 (c'E.eval ρ)) (hEx : ∀ c ∈ (stE.eval ρ).2, CtNatLt60 c) :
    DFQFit A hw0
      (fwdHookC C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E honestCE c'E)
      ρ := by
  dsimp only [fwdHookC]
  exact dfRetBind
    (by simp only [qFree, hqSt, hqQ, hqW, hqDel, hqCi, hqPk, hqPq, hqHon, hqC, Bool.true_and])
    (dfCaseOpt rfl (fun _ => fwdAnswerC_natFit idA idB A _ _ _ _ _ _ _ _ rfl _ hc') fun c0 hc0 =>
      dfIte (dfBind (dfNoQ A _ (queriesIn_fwdEvalCKSC idA idB _ _ _ _ _ _ _ _ _ _) _) fun _ =>
        dfCaseOpt rfl
          (fun _ => dfBind (fwdProbeC_natFit A _ _ _ rfl rfl rfl _ hc' hEx) fun _ => dfE A _ _)
          (fun _ _ => fwdResyncC_natFit idA idB A _ _ _ _ _ _ _ _ rfl _ (hHon c0 hc0)))
        (fwdAnswerC_natFit idA idB A _ _ _ _ _ _ _ _ rfl _ hc'))

omit [BitCodec Pt] [SampleableType Pt] in
private theorem fwdMkCE_ctNatLt60 {Γ : List (Ty ASig)}
    {honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))} {tE : Expr AOps Γ .nat}
    {T?E : Expr AOps Γ (.opt PtT)} {lctE : Expr AOps Γ (lctT (ℓ := ℓ) (Pt := Pt))} {ρ : Env Γ}
    (hHon : ∀ c0, honestCE.eval ρ = some c0 → CtNatLt60 c0) (ht : tE.eval ρ < 2 ^ 60)
    (hlct : (lctE.eval ρ).1 < 2 ^ 60) :
    CtNatLt60 ((fwdMkCE C K Dh encPt encT decT lam honestCE tE T?E lctE).eval ρ) := by
  have hIte : ∀ (b : Bool) {a c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote},
      CtNatLt60 a → CtNatLt60 c → CtNatLt60 (if b = true then a else c) :=
    fun b _ _ ha hc => by cases b <;> assumption
  simp only [fwdMkCE, eLet, Expr.v0, Expr.v1, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
  cases hopt : honestCE.eval ρ with
  | none => exact ⟨ht, hlct⟩
  | some c0 => exact hIte _ (hHon c0 hopt) ⟨ht, hlct⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_fwdMkCE {Γ : List (Ty ASig)}
    {honestCE : Expr AOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))} {tE : Expr AOps Γ .nat}
    {T?E : Expr AOps Γ (.opt PtT)} {lctE : Expr AOps Γ (lctT (ℓ := ℓ) (Pt := Pt))}
    (hh : qFree DFTbl honestCE = true) (ht : qFree DFTbl tE = true)
    (hT : qFree DFTbl T?E = true) (hl : qFree DFTbl lctE = true) :
    qFree DFTbl (fwdMkCE C K Dh encPt encT decT lam honestCE tE T?E lctE) = true := by
  dsimp only [fwdMkCE, eLet, lctSaltEqOfLctAtomicE, lctSaltEqAtomicE, sOpPure, Expr.v0, Expr.v1, qFree]
  simp only [hh, ht, hT, hl, Bool.true_and, Bool.and_true]; rfl

private theorem fwdRecvNewC_natFit {hw0 : 0 < w} {qep' q : ℕ} (idA idB : IdentityKey)
    (hqep60 : qep' + 2 < 2 ^ 60) (A : AnsPred (DFJ hw0))
    (inp : (dfRecvNewInT ℓ Pt).denote) (hBase : F8ChalNatBase qep' inp.1.1.1)
    (hEx : ∀ c ∈ inp.1.2, CtNatLt60 c) (hLct : inp.2.2.2.2.1.2.2.2.2.1 < 2 ^ 60)
    (hHon : ∀ c0, inp.2.2.2.2.2 = some c0 → CtNatLt60 c0) :
    DFQFit A hw0 (fwdRecvNewC C K idA idB Dh encPt encT decT lam qep' q) (.cons inp .nil) := by
  have hEpLe : (if inp.2.1 = true then inp.1.1.1.1.2.2.1.2 else inp.1.1.1.1.2.2.1.1) ≤ qep' + 1 := by
    cases inp.2.1 <;> [exact hBase.1.1; exact hBase.1.2]
  have hNextLt : (if inp.2.1 = true then inp.1.1.1.1.2.2.1.2 else inp.1.1.1.1.2.2.1.1) + 1 < 2 ^ 60 :=
    lt_of_le_of_lt (Nat.add_le_add_right hEpLe 1) hqep60
  have hqAmb : qFree DFTbl (fwdScAmbE (Γ := PtT :: [dfRecvNewInT ℓ Pt])
      C K Dh encPt encT decT lam (.fst (.fst .v1)) (.fst (.snd .v1))) = true := by
    dsimp only [fwdScAmbE, fwdAmbCondE, eLet, orE, mInWinE, sendsInE, mEpoch, anyChainKeyNoneE,
      pGet, scBase, scSetBase, scMk, scKept, scSent, scSnaps, ssMir, ssChains, ssAmb, ssSetAmb,
      ssMk, ssPq, ssPn, ssUnackA, ssHonest, ssStopped, Expr.v0, Expr.v1, qFree]; rfl
  have hqStAmb : qFree DFTbl (Expr.pair (Γ := PtT :: [dfRecvNewInT ℓ Pt])
      (fwdScAmbE C K Dh encPt encT decT lam (.fst (.fst .v1)) (.fst (.snd .v1)))
      (.snd (.fst .v1))) = true := by
    dsimp only [qFree]; rw [hqAmb]; rfl
  dsimp only [fwdRecvNewC]
  refine dfIte (dfE A _ _) (dfIte (dfE A _ _) (dfIte (dfE A _ _)
    (dfCaseOpt rfl (fun _ => dfE A _ _) fun _ _ => dfIte ?_ ?_)))
  · dsimp only [fwdEvictC]
    exact dfRetBind (by dsimp only [qFree]; rw [hqAmb]; rfl)
      (dfIte (dfBind (fwdProbeC_natFit A _ _ _ rfl rfl rfl _ ⟨hNextLt, hLct⟩ hEx) fun _ => dfE A _ _)
        (fwdAnswerC_natFit idA idB A _ _ _ _ _ _ _ _ rfl _ ⟨hNextLt, hLct⟩))
  · exact fwdHookC_natFit idA idB A _ _ _ _ _ _ _ _ _ hqStAmb rfl rfl rfl rfl rfl rfl rfl
      (qFree_fwdMkCE rfl rfl rfl rfl) _ hHon (fwdMkCE_ctNatLt60 hHon hNextLt hLct) hEx

private theorem fwdRecvSameC_natFit {hw0 : 0 < w} {qep' q : ℕ} (idA idB : IdentityKey)
    (A : AnsPred (DFJ hw0)) (inp : (dfRecvSameInT ℓ Pt).denote)
    (hBase : F8ChalNatBase qep' inp.1.1.1) (hEx : ∀ c ∈ inp.1.2, CtNatLt60 c)
    (hLct : inp.2.2.2.2.1.2.2.2.2.1 < 2 ^ 60)
    (hHon : ∀ c0, inp.2.2.2.2.2.1 = some c0 → CtNatLt60 c0) :
    DFQFit A hw0 (fwdRecvSameC C K idA idB Dh encPt encT decT lam qep' q) (.cons inp .nil) := by
  dsimp only [fwdRecvSameC]; refine dfIte (dfE A _ _) ?_
  have hcsLt : ∀ gc ∈ (pGet (O' := AOps) (ssChains (scBase (.fst (.fst .v0))))
      (.fst (.snd .v0))).eval (.cons inp .nil), gc.2.1 < 2 ^ 60 := by
    change ∀ gc : (ghostChainT ℓ Pt).denote,
      gc ∈ (if inp.2.1 = true then inp.1.1.1.2.2.2.2.2.1.2 else inp.1.1.1.2.2.2.2.2.1.1) →
        gc.2.1 < 2 ^ 60
    cases inp.2.1 <;> [exact hBase.2.2.1; exact hBase.2.2.2.1]
  have hgLt : ((getChainDE (O' := AOps) (pGet (ssChains (scBase (.fst (.fst .v0)))) (.fst (.snd .v0)))
      (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))).eval (.cons inp .nil)).2.1 < 2 ^ 60 := by
    rcases listGetDConstE_mem_or_eq 5
      (pGet (O' := AOps) (ssChains (scBase (.fst (.fst .v0)))) (.fst (.snd .v0)))
      (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))
      (.pair .none (.pair (.nat 0) (.pair (.nat 0) .nil))) (.cons inp .nil) with hmem | heq
    · exact hcsLt _ hmem
    · change ((listGetDConstE (O' := AOps) 5
        (pGet (ssChains (scBase (.fst (.fst .v0)))) (.fst (.snd .v0)))
        (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))
        (.pair .none (.pair (.nat 0) (.pair (.nat 0) .nil)))).eval (.cons inp .nil)).2.1 < 2 ^ 60
      rw [heq]; exact Nat.two_pow_pos 60
  exact fwdHookC_natFit idA idB A _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
    (qFree_fwdMkCE rfl (by dsimp only [getChainDE, qFree]; exact qFree_listGetDConstE _ 5 rfl rfl rfl)
      rfl rfl) _ hHon (fwdMkCE_ctNatLt60 hHon hgLt hLct) hEx

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_fwdHonestCE {q : ℕ} {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (hs : qFree DFTbl sE = true) (hq : qFree DFTbl qBE = true) (hw : qFree DFTbl wE = true) :
    qFree DFTbl (fwdHonestCE C K Dh encPt encT decT lam q sE qBE wE) = true := by
  dsimp only [fwdHonestCE, eLet, ssHonest, sOpPure, boolEq, Expr.v0, Expr.v1, qFree]
  simp only [hs, hq, hw, Bool.true_and, Bool.and_true]; rfl

omit [BitCodec Pt] [SampleableType Pt] in
private theorem fwdHonestCE_eval_ctNatLt60 {q : ℕ} {Γ : List (Ty ASig)}
    (sE : Expr AOps Γ (simBaseT ℓ Pt)) (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32))
    (ρ : Env Γ) (c0 : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (hc0 : (fwdHonestCE C K Dh encPt encT decT lam q sE qBE wE).eval ρ = some c0)
    (hHon : HonestCtNatLt60 (sE.eval ρ).2.2.2.2.1) : CtNatLt60 c0 := by
  dsimp only [fwdHonestCE, eLet, ssHonest, Expr.v0, Expr.eval, Env.get] at hc0
  generalize hf : List.find? _ _ = fopt at hc0
  cases fopt with
  | none => exact nomatch hc0
  | some wc =>
      dsimp only [] at hc0; injection hc0 with hc0'; rw [← hc0']
      exact hHon wc (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))

private theorem dfQFit_renComp_singletonWk {hw0 : 0 < w} (A : AnsPred (DFJ hw0))
    {Γ : List (Ty ASig)} {a t : Ty ASig} {c : Comp AOps (fig8SmIfaceDF ℓ Pt) [a] t}
    {x : a.denote} {ρ : Env Γ} (hc : DFQFit A hw0 c (.cons x .nil)) :
    DFQFit A hw0 (renComp singletonWk c) (.cons x ρ) := by
  rw [renComp_eq_renameM singletonWk c]
  exact compQFit_congr (liftSessReC_renameM (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
    (fig8SmIfaceDF ℓ Pt) hw0 _ c)
    ((compQFit_renameM A _ _ _ (.cons x .nil) (.cons x ρ)
      (fun _ v => by cases v with | zero => rfl | succ v' => exact nomatch v')).mpr hc)

section RecvHookIrred

attribute [local irreducible] fwdRecvNewC fwdRecvSameC parseRecvAtomicC fwdHonestCE
  wireEval gsupp

private theorem dfRecvHookC_natFit {hw0 : 0 < w} {qep' q : ℕ} (idA idB : IdentityKey)
    (hqep60 : qep' + 2 < 2 ^ 60) (A : AnsPred (DFJ hw0))
    (st : (dfStepT ℓ Pt).denote) (y : (dfRecvArgTH ℓ Pt).denote)
    (hBase : F8ChalNatBase qep' st.1.1) (hEx : ∀ c ∈ st.2, CtNatLt60 c) :
    DFQFit A hw0 (dfRecvHookC C K idA idB Dh encPt encT decT lam qep' q) (.cons (st, y) .nil) := by
  dsimp only [dfRecvHookC, fwdRecvDispatchC]; refine dfIte (dfE A _ _) ?_
  refine liftSessReC_bind_qpred (fig8SmDFWireBij ℓ Pt)
    (dfNoQ A _ (queriesIn_parseRecvAtomicC _ _ idA idB (2 ^ 32) _ _ _) _) fun parseOpt hparseG => ?_
  have hSupp := gsupp_liftSessReC_sub_suppC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 A _ _
    hparseG
  refine dfCaseOpt rfl (fun _ => dfE A _ _) fun parsed hpOpt => ?_
  have hLct : parsed.2.2.2.2.1 < 2 ^ 60 :=
    suppC_parseRecvAtomicC_lct_lt60 idA idB ((show parseOpt = some parsed from hpOpt) ▸ hSupp)
  refine dfCaseOpt (qFree_findChainIdxE rfl rfl)
    (fun _ => dfRetBind (by dsimp only [qFree]; rw [qFree_fwdHonestCE _ _ _ rfl rfl rfl]; rfl)
      (dfQFit_renComp_singletonWk A (fwdRecvNewC_natFit idA idB hqep60 A _ hBase hEx hLct
        (fun c0 hc0 => fwdHonestCE_eval_ctNatLt60 _ _ _ _ c0 hc0 hBase.2.2.2.2))))
    (fun _ _ => dfRetBind (by dsimp only [qFree]; rw [qFree_fwdHonestCE _ _ _ rfl rfl rfl]; rfl)
      (dfQFit_renComp_singletonWk A (fwdRecvSameC_natFit idA idB A _ hBase hEx hLct
        (fun c0 hc0 => fwdHonestCE_eval_ctNatLt60 _ _ _ _ c0 hc0 hBase.2.2.2.2))))

end RecvHookIrred

end Walk

end DFRecvNatFit

/-! ## §2. Static Tag-Set Certificates & `#52` `dfStepHaltedC_qpred` / `dfExtra_chalNat_step` -/

private def dfSendFitAndNatFit {Pt : Type} [BitCodec Pt] (ℓ : ℕ)
    (q : (Fig8DFG Pt ℓ).Domain) : Prop :=
  (match q with
    | .inl (.inl (.inl (.inl _))) => (BitCodec.encode q).length ≤ sessSendMaxF8 ℓ
    | _ => True) ∧
  fig8DFNatFit60 q

section StaticTags

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "DFI" => withAtomicSmp (fig8SmIfaceDF ℓ Pt)

private theorem queriesIn_dfSendStepHaltedC (idA idB : IdentityKey) (qep q : ℕ)
    {Γ : List (Ty ASig)} (stHaltedE : Expr AOps Γ (dfHaltedT ℓ Pt)) (qE : Expr AOps Γ .bool)
    (m0E : Expr AOps Γ _) (chalE : Expr AOps Γ _) (rE : Expr AOps Γ _) :
    QueriesIn (I := DFI) (fun g => g = SMTagDF.tr ∨ g = SMTagDF.ch)
      (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) idA idB qep q stHaltedE qE m0E chalE rE) := by
  have hKem : ∀ {Δ} (tE : Expr AOps Δ _) (qE' : Expr AOps Δ .bool) (rE' : Expr AOps Δ BV512),
      QueriesIn (I := DFI) (fun g => g = SMTagDF.tr ∨ g = SMTagDF.ch)
        (stepKemFailSendPolyC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) q (I := DFI) tE qE' rE') := fun _ _ _ => by
    dsimp only [stepKemFailSendPolyC, nextKemCandPolyC, honestExchangeFailsPolyC,
      issue1275FixEsPolyC, swapChunk64StepC, QueriesIn]
    exact ⟨trivial, ⟨trivial, ⟨⟨trivial, ⟨⟨trivial, trivial, trivial, ⟨trivial, trivial,
      ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩,
      trivial⟩, trivial⟩
  have hPub : ∀ {Δ} (inpE : Expr AOps Δ _),
      QueriesIn (I := DFI) (fun g => g = SMTagDF.tr ∨ g = SMTagDF.ch)
        (mkPubAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
          (lam := lam) DFI inpE) := fun _ => by
    dsimp only [mkPubAtomicC, spqrSendAtomicC, wk1Comp, QueriesIn]
    exact ⟨trivial, ⟨trivial, queriesIn_renComp_loc _ (queriesIn_liftCompEmpty_loc _ _)⟩, trivial⟩
  dsimp only [dfSendStepHaltedC, dfDrawRqC, dfDrawRcOptC, QueriesIn]
  exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial⟩, hKem _ _ _, trivial,
    ⟨trivial, trivial, trivial⟩, trivial, hPub _, trivial, ⟨Or.inl rfl, Or.inr rfl⟩, trivial,
    trivial⟩

private theorem queriesIn_dfRecvHookC (idA idB : IdentityKey) (qep q : ℕ) :
    QueriesIn (I := DFI) (fun g => g ≠ SMTagDF.tr ∧ g ≠ SMTagDF.ch)
      (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q) := by
  let U : SMTagDF → Prop := fun g => g ≠ SMTagDF.tr ∧ g ≠ SMTagDF.ch
  have hDf : U .df := ⟨by decide, by decide⟩
  have hDl : U .dl := ⟨by decide, by decide⟩
  have hIj : U .ij := ⟨by decide, by decide⟩
  have hAns : ∀ {Δ} Lq T stE qBE wE isDelE ci?E pkE pq'E c'E, QueriesIn (I := DFI) U
      (fwdAnswerC (Γ := Δ) C K idA idB Dh encPt encT decT lam qep Lq T stE qBE wE isDelE ci?E pkE pq'E c'E) :=
    fun _ _ _ _ _ _ _ _ _ _ =>
      ⟨trivial, ⟨hDl, hIj⟩, trivial, trivial, queriesIn_fwdOnAcceptC qep _ U _ _ _ _ _ _ _ _ _ _, trivial⟩
  have hHook : ∀ {Δ} stE qBE wE isDelE ci?E pkE pq'E hcE c'E, QueriesIn (I := DFI) U
      (fwdHookC (Γ := Δ) C K idA idB Dh encPt encT decT lam qep q stE qBE wE isDelE ci?E pkE pq'E hcE c'E) :=
    fun _ _ _ _ _ _ _ _ _ =>
      ⟨trivial, hAns _ _ _ _ _ _ _ _ _ _, ⟨queriesIn_fwdEvalCKSC idA idB _ _ _ _ U _ _ _ _ _,
        ⟨⟨trivial, trivial, hDf, trivial⟩, trivial⟩, ⟨trivial, trivial, hDl, trivial, trivial,
          queriesIn_fwdOnAcceptC qep _ U _ _ _ _ _ _ _ _ _ _, trivial⟩⟩,
        hAns _ _ _ _ _ _ _ _ _ _⟩
  dsimp only [dfRecvHookC, fwdRecvDispatchC, QueriesIn]
  exact ⟨trivial, queriesIn_parseRecvAtomicC DFI U idA idB _ _ _ _, trivial,
    ⟨trivial, queriesIn_renComp_loc (I := DFI) U (by
      dsimp only [fwdRecvNewC, fwdEvictC, QueriesIn]
      exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, ⟨⟨trivial, trivial, hDf, trivial⟩, trivial⟩,
        hAns _ _ _ _ _ _ _ _ _ _⟩, hHook _ _ _ _ _ _ _ _ _⟩)⟩,
    ⟨trivial, queriesIn_renComp_loc (I := DFI) U (by
      dsimp only [fwdRecvSameC, QueriesIn]; exact ⟨trivial, hHook _ _ _ _ _ _ _ _ _⟩)⟩⟩

end StaticTags

section AssembleHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "DFBase" =>
  sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "DFJ'" hw0:max =>
  reSampI DFBase (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
local notation "DFQP" =>
  sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
    (lam := lam) (fig8SmDFWireBij ℓ Pt)

omit [BitCodec Pt] [SampleableType Pt] in
private theorem valFitsW_classifySmQEH_inl
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {s : (dfHaltedT ℓ Pt).denote} {qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote}
    {x : (dfSendArgTH ℓ Pt).denote} (hqv : ValFitsW w enc (smQT (ℓ := ℓ) (Pt := Pt)) qv)
    (hx : (classifySmQEH (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (.var (.succ .zero))).eval (.cons s (.cons qv .nil)) = .inl x) :
    ValFitsW w enc (dfSendArgTH ℓ Pt) x := by
  rcases qv with ⟨_, _, _⟩ | (⟨_, _, _, _⟩ | (_ | (_ | _))) <;>
    first | (injection hx with hx'; subst hx'; exact ⟨hqv.1, hqv.2.1, trivial, hqv.2.2⟩)
          | (injection hx with hx'; subst hx'; exact ⟨hqv.1, hqv.2.1, hqv.2.2.1, hqv.2.2.2⟩)
          | cases hx

private theorem sessChalQPred_df_of_dom_and_aux {n : ℕ} :
    ∀ g x,
      sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n) g x →
      DFQP (dfSendFitAndNatFit ℓ) g x → DFQP (sessFig8DFQPred ℓ n) g x
  | .inl _, _, _, _ | .inr (.inl _), _, _, _ => trivial
  | .inr (.inr g₀), x, hDom, ⟨hSend, hNat⟩ => by
      dsimp only [sessChalQPred, sessFig8DFQPred]; refine ⟨?_, hNat⟩
      rcases hq : (fig8SmDFWireBij ℓ Pt).toQ g₀ x with ((((_ | _) | _) | _) | _) | _ <;>
        (dsimp only [sessChalQDom] at hDom; rw [hq] at hSend hDom; first | exact hSend | exact hDom)

private abbrev dfRecvArmC (idA idB : IdentityKey) (qep' q : ℕ) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt)
      [dfRecvArgTH ℓ Pt, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
      (.prod (ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) (ReductionDsl.GhostStT (ℓ := ℓ) (Pt := Pt)))
        (dfHaltedT ℓ Pt)) :=
  .bind (.ret (findRevHonestIdxE q (ssHonest (scBase (.fst (.fst (.var (.succ (.succ .zero)))))))
      (.fst (.var .zero)) (.fst (.snd (.var .zero)))))
    (.bind
      (.bind (.ret (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ .zero))))
        (wkTop1CompH (dfRecvHookC C K idA idB Dh encPt encT decT lam qep' q)))
      (.ret (.pair (smRRecvPackEH (.fst (.var .zero)))
        (.pair (.snd (.var .zero))
          (.ite (.snd (.snd (.var (.succ (.succ .zero)))))
            (kemOnDeliverPostAtomicE q (.fst (.var (.succ (.succ .zero))))
              (.var (.succ .zero)) (.fst (.var .zero))
              (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
            (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))))

section RecvArmIrred

attribute [local irreducible] liftSessReC OuterDFSimDFSOKLift.liftSessReC
  compQFit sessChalQPred dfRecvHookC

private theorem dfRecvArm_natFit [Inhabited Pt] {n qep' q : ℕ} (hWin : RAMWordWindow w)
    (hqep60 : qep' + 2 < 2 ^ 60) (idA idB : IdentityKey)
    (s : (dfHaltedT ℓ Pt).denote) (hInv : DFChalNatInv qep' s)
    (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote) (y : (dfRecvArgTH ℓ Pt).denote) :
    let hw0 := pos_of_ramWordWindow hWin
    let Ans : AnsPred (DFJ' hw0) := dfChalAnsA_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w
      (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    compQFit (I := DFJ' hw0) Ans (DFQP fig8DFNatFit60)
      (OuterDFSimDFSOKLift.liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfRecvArmC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
          (lam := lam) idA idB qep' q))
      (.cons y (.cons (t := .sum (dfRecvArgTH ℓ Pt) .bool) (Sum.inl y) (.cons s (.cons qv .nil)))) := by
  intro hw0 Ans
  refine dfBind (dfE Ans _ _) fun _ => dfBind ?_ fun _ => dfE Ans _ _
  refine dfRetBind rfl ?_; dsimp only [wkTop1CompH]
  exact compQFit_congr (liftSessReC_renameM (W := Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
    (fig8SmIfaceDF ℓ Pt) hw0 _ _)
    ((compQFit_renameM Ans _ _ _ (.cons (s.1, y) .nil) _
      (fun _ v => by cases v with | zero => rfl | succ v' => exact nomatch v')).mpr
      (dfRecvHookC_natFit idA idB hqep60 Ans s.1 y hInv.1 hInv.2))

end RecvArmIrred

omit [BitCodec Pt] in
private theorem queriesIn_dfRecvArm (idA idB : IdentityKey) (qep' q : ℕ) :
    QueriesIn (I := fig8SmIfaceDF ℓ Pt) (fun g₀ : SMTagDF => g₀ ≠ .tr ∧ g₀ ≠ .ch)
      (dfRecvArmC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) idA idB qep' q) :=
  ⟨trivial, ⟨trivial, (queriesIn_renameM_loc _ _ _).mpr (queriesIn_dfRecvHookC idA idB qep' q)⟩, trivial⟩

omit [BitCodec Pt] in
private theorem queriesIn_dfCorrArm (idA idB : IdentityKey) (qep' q : ℕ) :
    let sc := simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep' q
    QueriesIn (I := fig8SmIfaceDF ℓ Pt) (fun g => g = SMTagDF.cr)
      (Γ := [.bool, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)])
      (.bind (sc.corrC (.fst (.var (.succ (.succ .zero)))) (.var .zero))
        (.ret (.pair (.fst (.var .zero))
          (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ (.succ .zero))))))))) :=
  ⟨⟨trivial, trivial, rfl, trivial, trivial⟩, trivial⟩

private theorem dfSendFitAndNatFit_of_tr_or_ch :
    ∀ (g : (DFBase).Tag) (x' : ((DFBase).dom g).denote),
      sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessSendMaxF8 ℓ) g x' →
      liftTagSet (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (fun g₀ : SMTagDF => g₀ = .tr ∨ g₀ = .ch) g →
      DFQP (dfSendFitAndNatFit ℓ) g x'
  | .inl _, _, _, _ | .inr (.inl _), _, _, _ => trivial
  | .inr (.inr _), x', hD, .inl rfl => by rcases x' with ⟨_, ⟨⟨_, _⟩, _⟩⟩; exact ⟨hD, trivial⟩
  | .inr (.inr _), x', hD, .inr rfl => by
      rcases x' with ⟨_, ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨hD, trivial⟩

private theorem dfSendFitAndNatFit_of_not_tr_ch :
    ∀ (g : (DFBase).Tag) (x' : ((DFBase).dom g).denote),
      DFQP fig8DFNatFit60 g x' →
      liftTagSet (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (fun g₀ : SMTagDF => g₀ ≠ .tr ∧ g₀ ≠ .ch) g →
      DFQP (dfSendFitAndNatFit ℓ) g x'
  | .inl _, _, _, _ | .inr (.inl _), _, _, _ => trivial
  | .inr (.inr .tr), _, _, hg => absurd rfl hg.1
  | .inr (.inr .ch), _, _, hg => absurd rfl hg.2
  | .inr (.inr .dl), ⟨_, _⟩, hN, _ | .inr (.inr .ij), ⟨_, _⟩, hN, _
  | .inr (.inr .cr), _, hN, _ | .inr (.inr .df), ⟨_, ⟨_, _⟩⟩, hN, _ => ⟨trivial, hN⟩

private theorem dfSendFitAndNatFit_of_cr :
    ∀ (g : (DFBase).Tag) (x' : ((DFBase).dom g).denote),
      liftTagSet (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (fun g₀ : SMTagDF => g₀ = .cr) g →
      DFQP (dfSendFitAndNatFit ℓ) g x'
  | .inl _, _, _ | .inr (.inl _), _, _ => trivial
  | .inr (.inr _), _, rfl => ⟨trivial, trivial⟩

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_classifySmQEH {ιW : Type} {W : OracleSpec ιW} :
    qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (classifySmQEH (O' := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (Γ := [dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]) (.var (.succ .zero))) = true := rfl

private theorem compQFit_of_dfsokLift (hw0 : 0 < w) (A : AnsPred (DFJ' hw0))
    (Qd : ∀ g : (DFBase).Tag, ((DFBase).dom g).denote → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t) (ρ : Env Γ)
    (h : compQFit A Qd (OuterDFSimDFSOKLift.liftSessReC C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) hw0 c) ρ) :
    compQFit A Qd (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c) ρ := h

private theorem compQFit_bridge_dom {n : ℕ} (hw0 : 0 < w) (A : AnsPred (DFJ' hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t) (ρ : Env Γ)
    (h : compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt)
      (Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8 ℓ n))
      (OuterDFSimDFSOKLift.liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c) ρ) :
    compQFit A (sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessQueryMaxF8 ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c) ρ := h

end AssembleHelpers

section AssembleIrred

attribute [local irreducible] liftSessReC OuterDFSimDFSOKLift.liftSessReC
  classifySmQEH dfSendStepHaltedC dfRecvHookC simDeliverForgeSendCorrSpec
  findRevHonestIdxE kemOnDeliverPostAtomicE compQFit sessChalQDom sessChalQPred

/-- **Closed `#52` `hStepQPred` certificate (`dfStepHaltedC_qpred`)** across
`liftSessReC … (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q)`. -/
theorem dfStepHaltedC_qpred {ℓ w n qep q k : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPtF : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hnMin : sessionWireMin ≤ n) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hk : k < q) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqep : Fits w (qep + 1))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (inp : (SessG ℓ).Domain) (hQ : Q_sess ℓ n inp)
    (s : (dfHaltedT ℓ Pt).denote) (hReach : DFReach ℓ q (k + 1) s) (hHon : HonestSerLeDF s)
    (hInv : DFChalNatInv (min qep (q + 4)) s) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)
    compQFit (I := J)
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
      (sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (sessFig8DFQPred ℓ n))
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)) := by
  intro hw0 J
  let Ans : AnsPred J := dfChalAnsA_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
  have hDom := compQFit_bridge_dom hw0 Ans _ _
    (dfStepHaltedC_compQFit_minQep hWin hLawfulPt hPtF hnMin hℓ hq32 hk hW hqep
      C K idA idB Dh encPt encT decT lam inp hQ s hReach hHon)
  refine compQFit_and Ans (sessChalQPred_df_of_dom_and_aux (n := n)) _ _ hDom ?_
  refine compQFit_of_dfsokLift hw0 Ans _ _ _ ?_
  refine compQFit_liftSessReC_caseSum2 C K Dh encPt encT decT lam hw0 Ans
    (sessChalQPred (fig8SmDFWireBij ℓ Pt) (dfSendFitAndNatFit ℓ)) _ _ _ _
    (qFree_classifySmQEH (W := Fig8DFG Pt ℓ)) _ ?_ ?_ ?_
  · intro x hx
    obtain ⟨kPt, hkPtLe, hkPtEq⟩ := hPtF
    have hρFit : EnvFitsW w (aEnc ℓ Pt)
        (.cons x (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil))) :=
      ⟨valFitsW_classifySmQEH_inl (valFitsW_smQenc hWin.1 hℓ hW inp hQ) hx,
       dfReach_valFitsW hWin.1 hℓ hq32 (Nat.succ_le_of_lt hk) hReach,
       valFitsW_smQenc hWin.1 hℓ hW inp hQ, trivial⟩
    have hSendDom := dfStepHaltedC_send_qfitN (N := sessSendMaxF8 ℓ) hWin
      (fun p => (hkPtEq p).trans_le hkPtLe) hℓ hq32 (Nat.succ_pos k) (Nat.succ_le_of_lt hk)
      (ramWidthOK_mono_qep' (Nat.min_le_left qep (q + 4)) hW)
      (fits_mono (Nat.add_le_add_right (Nat.min_le_left qep (q + 4)) 1) hqep)
      (by dsimp only [sessSendMaxF8]; bound_solve) C K idA idB Dh encPt encT decT lam
      (P := fun ρ' => ρ' = .cons x (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc inp) .nil)))
      (fun ρ' hp' => by subst hp'; exact hReach) _ rfl hρFit
    exact compQFit_and Ans dfSendFitAndNatFit_of_tr_or_ch _ _ hSendDom
      (compQFit_liftSessReC_of_queriesIn_gen C K Dh encPt encT decT lam hw0 Ans _ _
        (fun _ _ h => h) _ (queriesIn_dfSendStepHaltedC idA idB (min qep (q + 4)) q _ _ _ _ _) _)
  · intro y _
    exact compQFit_and Ans dfSendFitAndNatFit_of_not_tr_ch _ _
      (dfRecvArm_natFit (n := n) hWin
        (lt_of_le_of_lt (Nat.add_le_add_right (Nat.min_le_right qep (q + 4)) 2) (by bound_solve))
        idA idB s hInv ((e2eSessionCodec ℓ Pt).qenc inp) y)
      (compQFit_liftSessReC_of_queriesIn_gen C K Dh encPt encT decT lam hw0 Ans _
        (fun g₀ : SMTagDF => g₀ ≠ .tr ∧ g₀ ≠ .ch) (fun _ _ h => h) _
        (queriesIn_dfRecvArm idA idB (min qep (q + 4)) q) _)
  · intro _ _
    exact compQFit_liftSessReC_of_queriesIn_gen C K Dh encPt encT decT lam hw0 Ans _
      (fun g => g = SMTagDF.cr) dfSendFitAndNatFit_of_cr _
      (queriesIn_dfCorrArm idA idB (min qep (q + 4)) q) _

end AssembleIrred

/-- **Closed `#52` `hExtraStep` for `dfExtra (DFChalNatInv (min qep (q + 4)))`**, delegating to
`SessRestRegimeChalNatInv`. -/
theorem dfExtra_chalNat_step {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hHonStep : ∀ (idA idB : IdentityKey) (s : (dfHaltedT ℓ Pt).denote)
      (qv : (smQT (ℓ := ℓ) (Pt := Pt)).denote),
      HonestSerLeDF s →
      ∀ v ∈ gsupp (reSampI
            (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
            (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
              (pos_of_ramWordWindow hWin)))
          (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
          (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
            (pos_of_ramWordWindow hWin)
            (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q))
            (.cons s (.cons qv .nil))),
        HonestSerLeDF v.2) :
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
        dfExtra (DFChalNatInv (min qep (q + 4))) v.2 :=
  SessRestRegimeChalNatInv.dfExtra_chalNat_step hWin C K Dh encPt encT decT lam hHonStep

end Computational.Proofs.WordRAM.Session.SimDelivForgeQPred52

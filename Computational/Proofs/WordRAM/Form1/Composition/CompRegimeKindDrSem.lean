/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.DrSessionSimRecv  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.DrSessionSimSend  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.SpqrSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.SpqrSimRecv  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.SpqrSimSend  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Unified Kind DR / Step Semantic Support Certificates (`CompRegimeKindDrSem`)

Untrusted, proofs only. Consolidates all 10 `Ext=0` DR/step support modules:
`HaltedKindDrTrSem`, `HaltedKindDrRecvSem`, `HaltedKindDrRecvTailSem`, `HaltedKindDrSendSem`,
`HaltedKindDrTrFinishSem`, `HaltedKindDrTrChReach`, `HaltedKindReachSplit`,
`HaltedKindPrepGhostSem`, `HaltedKindStepTrackWF`, and `HaltedKindSendArmAns`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Primitives QueryBudget Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open _root_.CryptoGames.SM (otherE pGet pSet posTy sendsInE)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (B BV256 BV512 Comp Env Expr GhostStT Ops PlainT Sig Ty U32 Var
  atomicBaseSamplers atomicE2EOps atomicSig drRecvChainT drSenderChainT e2eKeyIndTargetIface
  ghostJoinEval ghostPartsT ghostSplitEval recvResultT smRT)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy
  liftTy_denote_eq liftVal liftVal_heq liftVar renComp wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (e2eEmbed
  initKemFailSessionTrackE initKemFailTrackE initV1BraidStE kemCoinsT kemOnDeliverPostE
  kemSentEntryT kemTrackT stepKemFailDeliverE stepKemFailSendC stepKemFailSendPairC
  stepPostKemSendE trMk)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drDlArmC drIjArmC drRecvOutT e2eGsTy)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eAfterCorrAllowedE
  e2eEpMgmtE e2eGsB e2eGsEpoch e2eGsIdx e2eGsMk e2eGsSetWin e2eGsSt e2eLeakE e2eRecPos e2eRecTy
  e2eRecordE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (gpCEps gpEp gpIsB gpLocId gpMk gpPend
  gpPrevCtr gpRcs gpRemId gpRk gpSc gpVer sessionVersionEffE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drChainActiveT drRatchetMidT drReceiveC
  drRecvChainSetupE drRecvConsumeC drRecvFinishE drRecvPreE)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC drSendPostE drSendPreE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListGetOptE emptyTargetE2EIface
  liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps mkHaltedDrStepOps)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmRT prepLocalSmCtxTy
  prepLocalSmE2EE prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted dlCoreUnlifted
  dummyR1E dummyR2E dummyR3E dummySmQE e2eDlArgT e2eR1T e2eR2T e2eR3T e2eTTop haltedDrCrArmC
  haltedDrDlArmC haltedDrIjArmC haltedDrRecvTailC ijCoreUnlifted smRecvTailTy wk5Ren wk6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC
  haltedDrChStepC haltedDrTrArmC sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drSendInOracleCtx
  drSendStageCallC drTrSendStageC e2eChInTy e2eCoinsBadT e2eOracleSendCtx e2eSendCallInTy
  e2eTrInTy wkSend6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (kemOnDeliverPostAtomicE sessHTy
  stepKemFailSendAtomicC)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listGetOptE)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy packSmRespEnc)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (stepAIface)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.SpqrSimRecv (spqrRecvComp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrSendComp)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length ofCapAndNat)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostJoinEval_wfW_and_fits
  ghostSnapPartsShpW ghostSnapWFW_sat_parts)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach
  ghostSnapWFW_mono kindSessHShp kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp
  isPure_liftE2E liftPureAtomicExpr liftPureAtomicOp lowerKindE_caseSum_nq mkPureOp
  pureifyExpr_liftE2EExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stOps trackE trkCtx)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (CSuppNF CSuppNF.bind
  CSuppNF.caseSum KESuppNF KESuppNF.and KESuppNF.caseOpt KESuppNF.conseq KESuppNF.fst
  KESuppNF.ite KESuppNF.letE KESuppNF.none KESuppNF.of_qFree KESuppNF.pair KESuppNF.snd
  KESuppNF.some KESuppNF.tabledOp_ans KESuppNF.true_post KSuppNF KSuppNF.and KSuppNF.appLiftC
  KSuppNF.bind KSuppNF.caseOpt KSuppNF.caseSum_pure KSuppNF.conseq KSuppNF.ite KSuppNF.renComp
  KSuppNF.ret KSuppNF.true_post KSuppNF.wk1Comp env_eta_cons eval_mem_supp_of_qFree
  eval_v0_envHd kESuppNF_iff_cSuppNF liftE2ECoinComp_renComp liftE2ECoinComp_wk1Comp
  mem_supp_of_qFree)

/-! ## §1. Core Value-Level Facts, Abbrevs, & `KindReach` Split -/

abbrev drIe (ℓ : ℕ) := stepAIface ℓ (emptyTargetE2EIface ℓ)
abbrev drOO (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
abbrev drHooks (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  spqrDslHooks ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
abbrev liftDrC (S : Setup) (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (c : Comp (drOO ℓ MP) (drIe ℓ) Γ t) :
    Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t) :=
  liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl c
abbrev bLen (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (x : (Ty.base (S := atomicSig ℓ Pt) (.bytes 32 : (atomicSig ℓ Pt).Base)).denote) : ℕ :=
  (aEnc ℓ Pt (.bytes 32) x).length

@[expose, reducible] def drRcShpK (ℓ : ℕ) (Pt : Type) :
    Shp (drRecvChainT (ℓ := ℓ) (Pt := Pt)) :=
  ((2, 256), (((1, 256), (1, 32)), (2000, ((1, 256), (1, 32)))))

@[expose] def DrMidWFK (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (epMax1 : ℕ)
    (mid : (liftTy (Pt := Pt) (drRatchetMidT ℓ)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) mid.2.2.2.1 ∧
  mid.2.2.2.2.1 ≤ epMax1 ∧ mid.2.2.2.2.2.1 ≤ epMax1 ∧
  Sat (aEnc ℓ Pt) (.list .nat) (5, epMax1) mid.2.2.2.2.2.2

@[expose] def PqTightK (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (x : (Ty.base (S := atomicSig ℓ Pt) (.bytes 32 : (atomicSig ℓ Pt).Base)).denote) : Prop :=
  Sat (aEnc ℓ Pt) (.base (.bytes 32 : (atomicSig ℓ Pt).Base)) (11000, 9 * 352000 + 1) x

@[expose] def GsWFW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (k : ℕ) (gs : (gsAtomicTy ℓ Pt).denote) :
    Prop :=
  GhostSnapWFW k gs.1.1 ∧ GhostSnapWFW k gs.1.2

@[expose] def TrV1OK {ℓ : ℕ} {Pt : Type} (tr : (kemTrackT ℓ Pt).denote) : Prop :=
  tr.2.2.1.1.length ≤ 2 ^ 17 ∧ tr.2.2.1.2.length ≤ 2 ^ 17

@[expose] def ShTrackWF (ℓ : ℕ) {Pt : Type} (sh : (sessHTy ℓ Pt).denote) : Prop :=
  TrV1OK sh.1 ∧ ∀ e ∈ sh.2, e.1.length ≤ 2 * ℓ + 130000

abbrev SessCl5 {ℓ : ℕ} {Pt : Type} (sh : (sessHTy ℓ Pt).denote) : Prop :=
  ShTrackWF ℓ sh

@[expose] def RecvAnsWF {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (k : ℕ)
    (a : (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))).denote) : Prop :=
  (∀ t i mm, a.2.1 = some (.inr (t, (i, mm))) → t ≤ k + 1 ∧ i ≤ 2 ^ 32) ∧
    ∀ g, a.2.2 = some g → GhostSnapWFW k g

@[expose] def RecvTailPost (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (y : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
      (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))).denote) : Prop :=
  RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2.1 ∧ ShTrackWF ℓ y.2.2

@[expose] def kindDrvShpK (S : Setup) (ℓ nIO k : ℕ) {Pt : Type} : Shp (drvTy S ℓ Pt) :=
  let small := fun (t : Ty (atomicSig ℓ Pt)) => kindUniformShp 500 (2 ^ 17) k (2 ^ 32) t
  let sendEntryShp : Shp (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eMirrorSendEntryTy S ℓ)) :=
    (small _, (kindUniformShp (nIO + 500) (nIO + 2 ^ 17) k (2 ^ 32) _, small _))
  let gsShp : Shp (liftTy (Pt := Pt) (e2eGsTy ℓ)) :=
    kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) k (k + 2 ^ 32) _
  let instEntryShp : Shp (liftTy (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eModelInstTy S ℓ)) :=
    (small _, (small _, (small _, (small _, (small _, gsShp)))))
  (((k, small _), ((k, small _), ((k, small _), (k, sendEntryShp)))),
   ((k, small _), (((k, small _), (k, small _)),
     ((k, instEntryShp), ((k, small _), (kindUniformShp 500 (2 ^ 17) 0 0 _, ((), ())))))))

@[expose] def kindReachShp (S : Setup) (ℓ nIO k : ℕ) {Pt : Type} :
    Shp (Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) :=
  (kindDrvShpK S ℓ nIO k, (k, kindSessHShp ℓ k))

@[expose] def KindReachSem (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} (m : ℕ) (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  let k := qTot - m
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  m ≤ qTot ∧
    (∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2, GhostSnapWFW k gs.1.1 ∧ GhostSnapWFW k gs.1.2) ∧
    (s.1.2.2.2.1.length ≤ nInst + 1 ∧ s.1.2.2.2.2.1.length ≤ nInst + 1 ∧ s.2.length ≤ nInst + 1) ∧
    (∀ sh ∈ s.2, ShTrackWF ℓ sh)

@[expose] def KindAnsSemSm (ℓ : ℕ) {Pt : Type} (qTot m : ℕ) (a : (atomicSmRT ℓ Pt).denote) : Prop :=
  (∀ t i mm, a.2.1 = some (.inr (t, (i, mm))) → t ≤ qTot + 1 ∧ i ≤ 2 ^ 32) ∧
    (∀ g, a.2.2 = some g → GhostSnapWFW (qTot - m) g)

theorem sat_list_min_iff {S₀ : Sig} (enc : (b : S₀.Base) → S₀.den b → List Bool) (t : Ty S₀)
    (a k : ℕ) (sh : Shp t) (l : List t.denote) :
    Sat enc (.list t) (min a k, sh) l ↔ Sat enc (.list t) (k, sh) l ∧ l.length ≤ a := by
  simp only [Sat, le_min_iff]
  exact ⟨fun h => ⟨⟨h.1.2, h.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1⟩, h.1.2⟩⟩

theorem kindReach_iff (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) :
    KindReach S ℓ nIO b qStart qTot m s ↔
      Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) s ∧
        KindReachSem S ℓ b qStart qTot m s := by
  constructor
  · rintro ⟨hm, ⟨hA, hE, hF, ⟨hIl, hI⟩, ⟨hMl, hM⟩, hK⟩, hgs, ⟨hSl, hS⟩, htr⟩
    exact ⟨⟨⟨hA, hE, hF, ⟨(le_min_iff.1 hIl).2, hI⟩, ⟨(le_min_iff.1 hMl).2, hM⟩, hK⟩,
        ⟨(le_min_iff.1 hSl).2, hS⟩⟩,
      hm, hgs, ⟨(le_min_iff.1 hIl).1, (le_min_iff.1 hMl).1, (le_min_iff.1 hSl).1⟩, htr⟩
  · rintro ⟨⟨⟨hA, hE, hF, ⟨hIl, hI⟩, ⟨hMl, hM⟩, hK⟩, ⟨hSl, hS⟩⟩, hm, hgs, ⟨hIn, hMn, hSn⟩, htr⟩
    exact ⟨hm, ⟨hA, hE, hF, ⟨le_min_iff.2 ⟨hIn, hIl⟩, hI⟩, ⟨le_min_iff.2 ⟨hMn, hMl⟩, hM⟩, hK⟩,
      hgs, ⟨le_min_iff.2 ⟨hSn, hSl⟩, hS⟩, htr⟩

section CoreFacts
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem bytes_len_le_of_sat {s₁ cap : ℕ} (bs : (B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (h : Sat (aEnc ℓ Pt) (B (ℓ := ℓ) (Pt := Pt) 32) (s₁, cap) bs) : 9 * bs.length + 1 ≤ cap := by
  have h2 : (aEnc ℓ Pt (.bytes 32) bs).length ≤ cap := h.2; rwa [aEnc_bytes_length] at h2

theorem sat_cap_some_fst_bytes {t₁ t₂ : Ty (atomicSig ℓ Pt)} {cap : ℕ}
    {y : (Ty.prod t₁ (.opt (.prod (B (ℓ := ℓ) (Pt := Pt) 32) t₂))).denote}
    (h : Sat (aEnc ℓ Pt) _ (ofCapAndNat cap 0 _) y) {v₁ : (B (ℓ := ℓ) (Pt := Pt) 32).denote}
    {r : t₂.denote} (hy : y.2 = some (v₁, r)) : 9 * v₁.length + 1 ≤ cap := by
  obtain ⟨_, _⟩ := y; dsimp only at hy; subst hy; exact bytes_len_le_of_sat (s₁ := cap + 2) v₁ h.2.1

theorem v1_len_le_of_cap20 {v₁ : Bytes} (h : 9 * v₁.length + 1 ≤ 2 ^ 20) : v₁.length ≤ 2 ^ 17 := by omega
theorem wire_len_le_of_msgEncodeCap {w : Bytes} (h : 9 * w.length + 1 ≤ 18 * ℓ + 8192) :
    w.length ≤ 2 * ℓ + 130000 := by omega

theorem sat_bv256_anyK (x : BitVec 256) : Sat (aEnc ℓ Pt) (BV256 (ℓ := ℓ) (Pt := Pt)) (1, 256) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 256; rw [encode_bv_length]⟩

theorem sat_u32_anyK (x : BitVec 32) : Sat (aEnc ℓ Pt) (U32 (ℓ := ℓ) (Pt := Pt)) (1, 32) x :=
  ⟨le_rfl, by change (BitCodec.encode x).length ≤ 32; rw [encode_bv_length]⟩

private theorem sat_opt_sc (sc' : Option (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) (.opt (drSenderChainT (ℓ := ℓ) (Pt := Pt)))
      (((2, 256), (1, 256)), ((1, 256), (1, 32))) sc' := by
  rcases sc' with _ | ⟨⟨pub, priv⟩, ⟨ck, idx⟩⟩
  · exact trivial
  · exact ⟨⟨⟨le_rfl, by change (BitCodec.encode pub).length ≤ 256; rw [pk_len]⟩,
      sat_bv256_anyK priv⟩, sat_bv256_anyK ck, sat_u32_anyK idx⟩

theorem ghostSnapWFW_join_send {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) {g : GhostState Bytes}
    (hg : GhostSnapWFW k g) {isB ver locId remId? rk prevCtr pend ep cEps sc? rcs pqSt}
    (hsplit : ghostSplitEval (ℓ := ℓ) (Pt := Pt) g =
      (isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt))
    (ep' : ℕ) (hep' : ep' ≤ k + 1) (sc' : Option (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (pq : (B (ℓ := ℓ) (Pt := Pt) 32).denote) (hpq : pq.length ≤ 352000) :
    GhostSnapWFW (k + 1) (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (isB, ver, locId, remId?, rk, prevCtr, pend, ep', cEps, sc', rcs, pq)) := by
  have hs := ghostSnapWFW_sat_parts (ℓ := ℓ) (Pt := Pt) hg; rw [hsplit] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, ⟨hcl, hce⟩, -, h11, -⟩ := hs
  refine (ghostJoinEval_wfW_and_fits (w := 64) le_rfl (by decide) hk ?_).1
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hep', ⟨hcl, fun e he => (hce e he).trans (Nat.le_succ k)⟩,
    sat_opt_sc sc', h11, by show (pq.length + 32 - 1) / 32 ≤ 11000; omega,
    by show (aEnc ℓ Pt (.bytes 32) pq).length ≤ 9 * 352000 + 1; rw [aEnc_bytes_length]; omega⟩

theorem drRecvJoin_wfW {epMax : ℕ} (hep : epMax + 1 ≤ 2 ^ 144)
    (p : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hp : Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) p)
    (mid : (liftTy (Pt := Pt) (drRatchetMidT ℓ)).denote) (hmid : DrMidWFK ℓ Pt (epMax + 1) mid)
    (rcs : (Ty.list (drRecvChainT (ℓ := ℓ) (Pt := Pt))).denote)
    (hrcs : Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) rcs)
    (pq : (Ty.base (S := atomicSig ℓ Pt) (.bytes 32 : (atomicSig ℓ Pt).Base)).denote)
    (hpq : PqTightK ℓ Pt pq) :
    GhostSnapWFW (epMax + 1) (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, mid.1, mid.2.1, false, mid.2.2.2.2.1,
        mid.2.2.2.2.2.2, mid.2.2.1, rcs, pq)) := by
  refine (ghostJoinEval_wfW_and_fits (w := 64) le_rfl (by decide) hep ?_).1
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, sat_bv256_anyK _, sat_u32_anyK _, trivial,
    hmid.2.1, hmid.2.2.2, sat_opt_sc mid.2.2.1, hrcs, hpq⟩
end CoreFacts

@[expose] def noOpE {S₀ : Sig} {O : Ops S₀} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noOpE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => noOpE a && noOpE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => noOpE a && noOpE b && noOpE c

theorem noOpE_exprOps {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : noOpE e = true) : ExprOps P e := by
  induction e with | op _ _ => cases h | _ => simp_all [noOpE, ExprOps]

theorem qFree_lift_noOp {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (drOO ℓ MP) Γ t) (h : noOpE e = true) :
    qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (liftE2EExpr (Pt := Pt) e) = true := by
  induction e with | op _ _ => cases h | _ => simp_all [noOpE, liftE2EExpr, qFree]

theorem env_get_zero {S₀ : Sig} {Γ : List (Ty S₀)} {t : Ty S₀} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl
theorem env_get_succ {S₀ : Sig} {Γ : List (Ty S₀)} {t u : Ty S₀} (x : u.denote) (ρ : Env Γ)
    (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl
theorem ite_some {α : Type} {c : Bool} {a b : Option α} {x : α}
    (h : (if c = true then a else b) = some x) : a = some x ∨ b = some x := by
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at h <;> [exact Or.inr h; exact Or.inl h]
theorem eval_lift_letE_pair {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} {a b c : Ty (e2eSig ℓ)}
    (ea : Expr (drOO ℓ MP) Γ a) (eb : Expr (drOO ℓ MP) Γ b)
    (body : Expr (drOO ℓ MP) (.prod a b :: Γ) c) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (.letE (.pair ea eb) body)).eval ρ =
      (liftE2EExpr (Pt := Pt) body).eval
        (.cons (t := liftTy (Pt := Pt) (.prod a b))
          ((liftE2EExpr (Pt := Pt) ea).eval ρ, (liftE2EExpr (Pt := Pt) eb).eval ρ) ρ) := rfl

theorem get_wk6Ren {S₀ : Sig} {a b c d e f : Ty S₀} {Γ : List (Ty S₀)}
    (va : a.denote) (vb : b.denote) (vc : c.denote) (vd : d.denote) (ve : e.denote)
    (vf : f.denote) (ρ : Env Γ) : ∀ ⦃u⦄ (v : Var [a, b, c, d, e, f] u),
      (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve (.cons vf ρ)))))).get (wk6Ren v) =
        (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve (.cons vf .nil)))))).get v
  | _, .zero | _, .succ .zero | _, .succ (.succ .zero) | _, .succ (.succ (.succ .zero))
  | _, .succ (.succ (.succ (.succ .zero))) | _, .succ (.succ (.succ (.succ (.succ .zero)))) => rfl

theorem get_wk5Ren {S₀ : Sig} {a b c d e : Ty S₀} {Γ : List (Ty S₀)}
    (va : a.denote) (vb : b.denote) (vc : c.denote) (vd : d.denote) (ve : e.denote) (ρ : Env Γ) :
    ∀ ⦃u⦄ (v : Var [a, b, c, d, e] u),
      (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve ρ))))).get (wk5Ren v) =
        (Env.cons va (.cons vb (.cons vc (.cons vd (.cons ve .nil))))).get v
  | _, .zero | _, .succ .zero | _, .succ (.succ .zero) | _, .succ (.succ (.succ .zero))
  | _, .succ (.succ (.succ (.succ .zero))) => rfl

/-! ## §2. Shared `foldr_opt_mem` & `prepLocalSmE2EE` Ghost-State Extraction -/

private theorem foldr_opt_mem {α β : Type} (f : α → β → β) (g : β → Option α) (init : β)
    (hinit : g init = none) (hf : ∀ x acc, g (f x acc) = some x ∨ g (f x acc) = g acc) :
    ∀ (xs : List α) (y : α), g (xs.foldr f init) = some y → y ∈ xs
  | [], _, h => by simp only [List.foldr_nil, hinit] at h; cases h
  | x :: xs, y, h => by
    rw [List.foldr_cons] at h
    rcases hf x (xs.foldr f init) with hx | hx <;> rw [hx] at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (foldr_opt_mem f g init hinit hf xs y h)

private theorem ite_some_or {α : Type} (c : Prop) [Decidable c] (y : α) (a : Option α) :
    (if c then some y else a) = some y ∨ (if c then some y else a) = a := by
  by_cases hc : c <;> simp [hc]

theorem listGetOptE_eval_mem {ℓ : ℕ} {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))}
    {t : Ty (e2eSig ℓ)} (N : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (ρ : Env Γ)
    {x : t.denote} (h : (listGetOptE N lE iE).eval ρ = some x) : x ∈ lE.eval ρ :=
  List.mem_of_mem_take (foldr_opt_mem _ Prod.snd _ rfl (fun _ _ => ite_some_or _ _ _) _ x h)

private theorem atomicListGetOptE_eval_mem {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (N : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (ρ : Env Γ) {x : t.denote}
    (h : (atomicListGetOptE N lE iE).eval ρ = some x) : x ∈ lE.eval ρ :=
  List.mem_of_mem_take (foldr_opt_mem _ Prod.snd _ rfl (fun _ _ => ite_some_or _ _ _) _ x h)

section PrepGhost
variable {S : Setup} {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem ite_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : (Expr.ite c a b).eval ρ = v) : a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h; split_ifs at h <;> [exact Or.inl h; exact Or.inr h]

private theorem caseOpt_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)}
    {o : Expr O Γ (.opt t)} {n : Expr O Γ u} {sE : Expr O (t :: Γ) u} {ρ : Env Γ} {v : u.denote}
    (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => exact Or.inl (by simpa only [Expr.eval, ho] using h)
  | some y => exact Or.inr ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

private theorem prepLocalSmE2EE_eval_inr_mem (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote)
    (p : (Ty.prod (e2eGsTy ℓ) (.prod CryptoVerification.E2E.Costed.smQT (prepLocalSmCtxTy S ℓ))).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inr p) :
    p.2.2.1 ∈ x.1.2.2.2.1 ∧ p.2.2.1.2.2.2.2.2 = some p.1 := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, hd, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases ite_inv h with h | h; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, hg, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · exact (Sum.inl_ne_inr h).elim
  obtain rfl := Sum.inr.inj h; exact ⟨listGetOptE_eval_mem _ _ _ _ hd, hg⟩

private theorem prepLocalSmE2EE_eval_inl_ans (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote)
    (p : (Ty.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
      (e2eDrvStateTy S ℓ)).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl p) :
    p.1 = packSmRespEnc (ℓ := ℓ) (none, none, none) := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h; · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; rfl
  rcases ite_inv h with h | h; · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; rfl
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; rfl
  exact (Sum.inr_ne_inl h).elim

private def unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y
private theorem liftVal_unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

variable (ops : HaltedDrStepOps ℓ Pt P C K decT encT)

theorem appLiftPrep_inr_mem {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ) (pa : (liftTy (Pt := Pt)
      (Ty.prod (e2eGsTy ℓ) (.prod CryptoVerification.E2E.Costed.smQT (prepLocalSmCtxTy S ℓ)))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inr pa) :
    pa.2.2.1 ∈ (argE.eval ρ).1.2.2.2.1 ∧ pa.2.2.1.2.2.2.2.2 = some pa.1 := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [ops.appLiftE_eval _ argE ρ (unliftVal (argE.eval ρ)) hx.symm] at h; rw [← hx]
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h ⊢
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) with
  | inl _ => rw [hr] at h; cases h
  | inr p =>
    rw [hr] at h; obtain rfl := Sum.inr.inj h
    obtain ⟨hmem, hg⟩ := prepLocalSmE2EE_eval_inr_mem qStart nCorr nPrins x p hr
    obtain ⟨_, _, ⟨_, _, _, _, _, _⟩, _⟩ := p; obtain ⟨⟨_, _, _, _, _⟩, _⟩ := x
    dsimp only at hmem hg; subst hg; exact ⟨List.mem_map_of_mem hmem, rfl⟩

theorem appLiftPrep_inl_ans {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ) (pa : (liftTy (Pt := Pt)
      (Ty.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
        (e2eDrvStateTy S ℓ))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inl pa) :
    pa.1 = (none, (none, none)) := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [ops.appLiftE_eval _ argE ρ (unliftVal (argE.eval ρ)) hx.symm] at h
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) with
  | inr _ => rw [hr] at h; cases h
  | inl p =>
    rw [hr] at h; obtain rfl := Sum.inl.inj h
    have h1 := prepLocalSmE2EE_eval_inl_ans qStart nCorr nPrins x p hr
    obtain ⟨_, _⟩ := p; dsimp only at h1; subst h1; rfl

theorem appLiftPrep_inl_ansSem {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ) (pa : (liftTy (Pt := Pt)
      (Ty.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
        (e2eDrvStateTy S ℓ))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inl pa)
    (qTot m : ℕ) : KindAnsSemSm ℓ qTot m (Pt := Pt) pa.1 := by
  have h1 := appLiftPrep_inl_ans ops qStart nCorr nPrins argE ρ pa h
  exact ⟨fun _ _ _ ht => (by rw [h1] at ht; cases ht), fun _ hg => by rw [h1] at hg; cases hg⟩

theorem appLiftPrep_inr_ghostWFW {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ) (pa : (liftTy (Pt := Pt)
      (Ty.prod (e2eGsTy ℓ) (.prod CryptoVerification.E2E.Costed.smQT (prepLocalSmCtxTy S ℓ)))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inr pa)
    (b : QueryBudget) (qS qTot m : ℕ) (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote)
    (hs : (argE.eval ρ).1 = s.1) (hR : KindReachSem S ℓ b qS qTot m s) :
    GhostSnapWFW (qTot - m) pa.1.1.1 ∧ GhostSnapWFW (qTot - m) pa.1.1.2 := by
  obtain ⟨hmem, hg⟩ := appLiftPrep_inr_mem ops qStart nCorr nPrins argE ρ pa h
  rw [hs] at hmem; exact hR.2.1 _ hmem pa.1 hg
end PrepGhost

/-! ## §3. Stage Statements (`DrReceiveSemNF`, `DrRecvTailReachNF`, `DrSendWireHyp`) -/

section Stmts
open CryptoVerification.E2E.Costed renaming
  B → cB, BV256 → cBV256, GhostStT → cGhostStT, IdKey → cIdKey, PK → cPK, PlainT → cPlainT,
  U32 → cU32, BV512 → cBV512, drRecvChainT → cDrRcT, ghostPartsT → cGhostPartsT

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
set_option hygiene false in
local notation "ET" => Ty (e2eSig ℓ)

@[expose] def DrReceiveSemNF (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw)) : Prop :=
  ∀ (epMax W_c : ℕ), epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List ET) (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ (.prod cGhostStT (.prod (cB 32) cBV256))),
    KESuppNF S ℓ MP w hw A P (liftE2EExpr e) (fun _ x => GhostSnapWFW epMax x.1 ∧ bLen ℓ Pt x.2.1 ≤ W_c) →
    KSuppNF S ℓ MP w hw A P (liftDrC S ℓ MP (drReceiveC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v → GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)

@[expose] def DrRecvPreSemNF (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw)) : Prop :=
  ∀ (epMax W_c : ℕ), epMax ≤ 2 ^ 144 →
  ∀ (Γ : List ET) (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (gE : Expr (drOO ℓ MP) Γ cGhostStT) (cE : Expr (drOO ℓ MP) Γ (cB 32)),
    KESuppNF S ℓ MP w hw A P (liftE2EExpr gE) (fun _ g => GhostSnapWFW epMax g) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr cE) (fun _ c => bLen ℓ Pt c ≤ W_c) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr (drRecvPreE gE cE))
      (fun _ y => ∀ v, y = some v → Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) v.1 ∧
        bLen ℓ Pt v.2.2.2.2.1 ≤ W_c ∧ bLen ℓ Pt v.2.2.2.2.2 ≤ W_c)

@[expose] def DrRecvChainSetupSemNF (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw)) : Prop :=
  ∀ (epMax : ℕ), epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List ET) (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (partsE : Expr (drOO ℓ MP) Γ cGhostPartsT) (theirE : Expr (drOO ℓ MP) Γ cPK)
    (rcCoinsE : Expr (drOO ℓ MP) Γ cBV256),
    KESuppNF S ℓ MP w hw A P (liftE2EExpr partsE) (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) p) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr theirE) (fun _ _ => True) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr rcCoinsE) (fun _ _ => True) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr (drRecvChainSetupE partsE theirE rcCoinsE))
      (fun _ y => ∀ v, y = some v → DrMidWFK ℓ Pt (epMax + 1) v.1 ∧ v.2.2.length ≤ 2000)

@[expose] def DrRecvConsumeSemNF (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw)) : Prop :=
  ∀ (Γ : List ET) (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (theirE : Expr (drOO ℓ MP) Γ cPK) (msgCtrE : Expr (drOO ℓ MP) Γ cU32)
    (rcs1E : Expr (drOO ℓ MP) Γ (.list cDrRcT)) (activeE : Expr (drOO ℓ MP) Γ (drChainActiveT ℓ)),
    KESuppNF S ℓ MP w hw A P (liftE2EExpr theirE) (fun _ _ => True) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr msgCtrE) (fun _ _ => True) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr rcs1E) (fun _ rcs => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) rcs) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr activeE) (fun _ act => act.2.length ≤ 2000) →
    KSuppNF S ℓ MP w hw A P (liftDrC S ℓ MP (drRecvConsumeC (drIe ℓ) theirE msgCtrE rcs1E activeE))
      (fun _ y => ∀ p, y = some p → Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) p.2)

@[expose] def DrSpqrRecvSemNF (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw)) : Prop :=
  ∀ (Γ : List ET) (P : Env (liftCtx (Pt := Pt) Γ) → Prop) (e : Expr (drOO ℓ MP) Γ (.prod (cB 32) (cB 32))),
    KESuppNF S ℓ MP w hw A P (liftE2EExpr e) (fun _ x => bLen ℓ Pt x.1 ≤ 2 ^ 25) →
    KSuppNF S ℓ MP w hw A P (liftDrC S ℓ MP (spqrRecvComp (drIe ℓ) e)) (fun _ y => ∀ v, y = some v → PqTightK ℓ Pt v.1)

@[expose] def DrRecvFinishSemNF (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw)) : Prop :=
  ∀ (epMax W_c : ℕ), epMax + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List ET) (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (cE : Expr (drOO ℓ MP) Γ (cB 32)) (partsE : Expr (drOO ℓ MP) Γ cGhostPartsT)
    (remIdE : Expr (drOO ℓ MP) Γ cIdKey) (msgCtrE : Expr (drOO ℓ MP) Γ cU32)
    (msgCtE : Expr (drOO ℓ MP) Γ (cB 32)) (midE : Expr (drOO ℓ MP) Γ (drRatchetMidT ℓ))
    (consOutE : Expr (drOO ℓ MP) Γ (.prod (.prod cBV256 cU32) (.list cDrRcT)))
    (pqOutE : Expr (drOO ℓ MP) Γ (.prod (cB 32) (.opt cBV256))),
    KESuppNF S ℓ MP w hw A P (liftE2EExpr cE) (fun _ c => bLen ℓ Pt c ≤ W_c) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr partsE) (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) p) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr msgCtE) (fun _ ct => bLen ℓ Pt ct ≤ W_c) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr midE) (fun _ m => DrMidWFK ℓ Pt (epMax + 1) m) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr consOutE) (fun _ co => Sat (aEnc ℓ Pt) (.list drRecvChainT) (5, drRcShpK ℓ Pt) co.2) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr pqOutE) (fun _ pq => PqTightK ℓ Pt pq.1) →
    KESuppNF S ℓ MP w hw A P (liftE2EExpr (drRecvFinishE cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE))
      (fun _ y => ∀ v, y = some v → GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32)

@[expose] def DrSendWireHyp (hw : 0 < w) (A : AnsPred (compKindIface S ℓ Pt MP w hw)) : Prop :=
  ∀ {Γ : List ET} (P : Env (liftCtx (Pt := Pt) Γ) → Prop)
    (e : Expr (drOO ℓ MP) Γ (.prod cGhostStT (.prod cPlainT cBV512))),
    KSuppNF S ℓ MP w hw A P (liftDrC S ℓ MP (drSendC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => y.2.length ≤ 2 * ℓ + 130000)

@[expose] def DrRecvTailReachNF (hWin : RAMWordWindow w) (cap : ℕ) : Prop :=
  ∀ (k q qep : ℕ), k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (tailE : Expr KO Γ (smRecvTailTy ℓ Pt)),
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P gsE (fun _ gs => GsWFW k gs) →
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P shE (fun _ sh => ShTrackWF ℓ sh) →
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE) (fun _ y => RecvTailPost ℓ k y)
end Stmts

/-! ## §4. `KSuppNF` Helpers, Receive Tail, Send Stage, & Transmit/Challenge Arms -/

section DrProofs
open CryptoVerification.E2E.Costed renaming
  B → cB, BV256 → cBV256, BV512 → cBV512, GhostStT → cGhostStT, IdKey → cIdKey, PlainT → cPlainT,
  drSenderChainT → cDrScT, ghostPartsT → cGhostPartsT

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

set_option hygiene false in
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
set_option hygiene false in
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt
set_option hygiene false in
local notation "AT" => Ty (atomicSig ℓ Pt)
set_option hygiene false in
local notation "SMR" => smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))

private theorem gsWFW_succ {k : ℕ} {gs : (gsAtomicTy ℓ Pt).denote} (h : GsWFW k gs) :
    GsWFW (k + 1) gs := ⟨ghostSnapWFW_mono (Nat.le_succ k) h.1, ghostSnapWFW_mono (Nat.le_succ k) h.2⟩
private theorem recvAnsWF_none {k : ℕ} : RecvAnsWF (ℓ := ℓ) (Pt := Pt) k (none, (none, none)) :=
  ⟨(fun _ _ _ h => nomatch h), (fun _ h => nomatch h)⟩
private theorem recvAnsWF_rej {k : ℕ} : RecvAnsWF (ℓ := ℓ) (Pt := Pt) k (none, (some (.inl ()), none)) :=
  ⟨(fun _ _ _ h => by cases h), (fun _ h => nomatch h)⟩
private theorem recvAnsWF_acc {k t i : ℕ} {mm : Option (PlainT (ℓ := ℓ) (Pt := Pt)).denote}
    (ht : t ≤ k + 1) (hi : i ≤ 2 ^ 32) :
    RecvAnsWF (ℓ := ℓ) (Pt := Pt) k (none, (some (.inr (t, (i, mm))), none)) :=
  ⟨(fun _ _ _ h => by injection h with h1; injection h1 with h2; rcases h2 with ⟨rfl, rfl, -⟩; exact ⟨ht, hi⟩),
   (fun _ h => nomatch h)⟩
private theorem recvAnsWF_corr {k : ℕ} {g : (GhostStT (ℓ := ℓ) (Pt := Pt)).denote}
    (hg : GhostSnapWFW k g) : RecvAnsWF (ℓ := ℓ) (Pt := Pt) k (none, (none, some g)) :=
  ⟨(fun _ _ _ h => nomatch h), (fun _ h => by cases h; exact hg)⟩

omit [BitCodec Pt] in
private theorem eval_liftE2EExpr_inl {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (drOO ℓ MP) Γ t) (hp : ExprOps IsInlE2EOp e) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) e).eval ρ = (liftPureAtomicExpr (Pt := Pt) e hp).eval ρ := by
  rw [← pureifyExpr_eval _ (isPure_liftE2E e hp), pureifyExpr_liftE2EExpr e hp]

omit [BitCodec Pt] in
theorem epMgmt_st {Γ : List (Ty (e2eSig ℓ))} (Δ qep : ℕ) (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ))
    (p bad : Expr (drOO ℓ MP) Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ)) (s1 : (gsAtomicTy ℓ Pt).denote)
    (h : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep s p bad)).eval ρ = some s1) :
    s1.1 = ((liftE2EExpr (Pt := Pt) s).eval ρ).1 := by
  unfold e2eEpMgmtE at h; dsimp only [liftE2EExpr, Expr.eval] at h
  rcases ite_some h with h | h <;> rcases ite_some h with h | h
  · cases h
  · obtain rfl := Option.some.inj h.symm
    dsimp only [e2eGsMk, e2eGsSt, liftE2EExpr, Expr.eval, Expr.v0, liftVar, env_get_zero]
    have hif : ∀ (c : Bool) (a b : (gsAtomicTy ℓ Pt).denote),
        a.1 = ((liftE2EExpr (Pt := Pt) s).eval ρ).1 →
        b.1 = ((liftE2EExpr (Pt := Pt) s).eval ρ).1 →
        (if c = true then a else b).1 = ((liftE2EExpr (Pt := Pt) s).eval ρ).1 :=
      fun c a b ha hb => by cases c <;> [exact hb; exact ha]
    exact hif _ _ _ (by dsimp only [e2eLeakE, e2eGsMk, e2eGsSt, liftE2EExpr, Expr.eval, Expr.v0,
      Expr.v1, liftVar, env_get_zero, env_get_succ]) rfl
  · cases h
  · obtain rfl := Option.some.inj h.symm; rfl

private theorem gsWFW_accept {k q : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (pE : Expr (drOO ℓ MP) Γ .bool)
    (stE : Expr (drOO ℓ MP) Γ cGhostStT) (posE : Expr (drOO ℓ MP) Γ posTy)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hs : GsWFW k ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    (hst : GhostSnapWFW (k + 1) ((liftE2EExpr (Pt := Pt) stE).eval ρ)) :
    GsWFW (k + 1) ((liftE2EExpr (Pt := Pt) (e2eAcceptE q sE pE stE posE)).eval ρ) := by
  unfold e2eAcceptE
  dsimp only [e2eGsMk, e2eGsSt, pSet, liftE2EExpr, Expr.eval, Expr.v0, liftVar, env_get_zero, GsWFW]
  by_cases hp : (liftE2EExpr (Pt := Pt) pE).eval ρ = true <;> simp only [hp, ↓reduceIte]
  · exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hs.1, hst⟩
  · exact ⟨hst, ghostSnapWFW_mono (Nat.le_succ k) hs.2⟩

private theorem gsWFW_setWin {k : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (wE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hs : GsWFW k ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsWFW (k + 1) ((liftE2EExpr (Pt := Pt) (e2eGsSetWin sE wE)).eval ρ) := by
  unfold e2eGsSetWin
  dsimp only [e2eGsMk, e2eGsSt, liftE2EExpr, Expr.eval, Expr.v0, liftVar, env_get_zero]
  exact gsWFW_succ hs

private theorem gsWFW_afterCorr {k : ℕ} {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (pE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (hs : GsWFW k ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsWFW (k + 1) ((liftE2EExpr (Pt := Pt) (e2eAfterCorrAllowedE sE pE)).eval ρ) := by
  unfold e2eAfterCorrAllowedE e2eLeakE
  dsimp only [e2eGsMk, e2eGsSt, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, liftVar,
    env_get_zero, env_get_succ]
  exact gsWFW_succ hs

private abbrev recTopTy (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (e2eGsTy ℓ) (.prod .bool (.prod cGhostStT (.prod posTy (.prod cPlainT (.prod (cB 32) .bool)))))
private abbrev gsRestTy (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  match e2eGsTy ℓ with | .prod _ b => b | _ => .unit

private theorem record_gs {k : ℕ} {Γ : List (Ty (e2eSig ℓ))} (q Δ : ℕ)
    (s : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (p : Expr (drOO ℓ MP) Γ .bool)
    (st' : Expr (drOO ℓ MP) Γ cGhostStT) (pos : Expr (drOO ℓ MP) Γ posTy)
    (msg : Expr (drOO ℓ MP) Γ cPlainT) (ct2 : Expr (drOO ℓ MP) Γ (cB 32))
    (ch : Expr (drOO ℓ MP) Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : GsWFW k ((liftE2EExpr (Pt := Pt) s).eval ρ))
    (hst : GhostSnapWFW (k + 1) ((liftE2EExpr (Pt := Pt) st').eval ρ)) :
    GsWFW (k + 1) ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ s p st' pos msg ct2 ch)).eval ρ) := by
  have hshape : ∃ (T : Expr (drOO ℓ MP) Γ (.prod posTy (.prod cPlainT (.prod (cB 32) .bool))))
      (Y : Expr (drOO ℓ MP) (recTopTy ℓ :: Γ) (.prod .bool .bool))
      (R : Expr (drOO ℓ MP) (.prod .bool .bool :: recTopTy ℓ :: Γ) (gsRestTy ℓ)),
      e2eRecordE q Δ s p st' pos msg ct2 ch =
        .letE (.pair s (.pair p (.pair st' T)))
          (.letE Y (.pair (pSet (.fst (.fst .v1)) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))) R)) := ⟨_, _, _, rfl⟩
  obtain ⟨T, Y, R, h⟩ := hshape; rw [h]
  dsimp only [liftE2EExpr, pSet, Expr.eval, Expr.v0, Expr.v1, liftVar, env_get_zero, env_get_succ, GsWFW]
  cases (liftE2EExpr (Pt := Pt) p).eval ρ
  · exact ⟨hst, ghostSnapWFW_mono (Nat.le_succ k) hs.2⟩
  · exact ⟨ghostSnapWFW_mono (Nat.le_succ k) hs.1, hst⟩

section AnyAns
variable {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

set_option hygiene false in
local notation "KS" => KSuppNF S ℓ MP w hw A
set_option hygiene false in
local notation "KES" => KESuppNF S ℓ MP w hw A

theorem ksBindT {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {c : Comp KO KI Γ a}
    {k : Comp KO KI (a :: Γ) b} {R : Env Γ → b.denote → Prop}
    (hk : KS (fun ρ' => P (envTl ρ')) k (fun ρ' y => R (envTl ρ') y)) : KS P (.bind c k) R :=
  KSuppNF.bind (KSuppNF.true_post c) (hk.conseq (fun _ h => h.1) fun _ _ _ h => h)

theorem ksIteT {Γ : List AT} {t : AT} {P : Env Γ → Prop} {b : Expr KO Γ .bool}
    {c d : Comp KO KI Γ t} {R : Env Γ → t.denote → Prop} (hc : KS P c R) (hd : KS P d R) :
    KS P (.ite b c d) R :=
  KSuppNF.ite (KESuppNF.true_post b) (hc.conseq (fun _ h => h.1) fun _ _ _ h => h)
    (hd.conseq (fun _ h => h.1) fun _ _ _ h => h)

theorem ksCaseOptT {Γ : List AT} {a t : AT} {P : Env Γ → Prop} {e : Expr KO Γ (.opt a)}
    {n : Comp KO KI Γ t} {s : Comp KO KI (a :: Γ) t} {R : Env Γ → t.denote → Prop}
    (hn : KS P n R) (hs : KS (fun ρ' => P (envTl ρ')) s (fun ρ' y => R (envTl ρ') y)) :
    KS P (.caseOpt e n s) R :=
  KSuppNF.caseOpt (KESuppNF.true_post e) (hn.conseq (fun _ h => h.1) fun _ _ _ h => h)
    (hs.conseq (fun _ h => h.1) fun _ _ _ h => h)

theorem ksRetNone {Γ : List AT} {a : AT} {P : Env Γ → Prop} {R : Env Γ → a.denote → Prop} :
    KS P (.ret (.none : Expr KO Γ (.opt a))) (fun ρ o => ∀ v, o = some v → R ρ v) :=
  KSuppNF.ret (KESuppNF.none fun _ _ _ hv => nomatch hv)

theorem kePairL {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {ea : Expr KO Γ a} {eb : Expr KO Γ b}
    {Ra : Env Γ → a.denote → Prop} (ha : KES P ea Ra) : KES P (.pair ea eb) (fun ρ z => Ra ρ z.1) :=
  KESuppNF.pair ha (KESuppNF.true_post eb) fun _ _ _ _ h _ => h

theorem kePairR {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {ea : Expr KO Γ a} {eb : Expr KO Γ b}
    {Rb : Env Γ → b.denote → Prop} (hb : KES P eb Rb) : KES P (.pair ea eb) (fun ρ z => Rb ρ z.2) :=
  KESuppNF.pair (KESuppNF.true_post ea) hb fun _ _ _ _ _ h => h

theorem kePairAnd {Γ : List AT} {a b : AT} {P : Env Γ → Prop} {ea : Expr KO Γ a} {eb : Expr KO Γ b}
    {Ra : Env Γ → a.denote → Prop} {Rb : Env Γ → b.denote → Prop} (ha : KES P ea Ra) (hb : KES P eb Rb) :
    KES P (.pair ea eb) (fun ρ z => Ra ρ z.1 ∧ Rb ρ z.2) :=
  KESuppNF.pair ha hb fun _ _ _ _ h1 h2 => ⟨h1, h2⟩

theorem keCaseOptT {Γ : List AT} {a t : AT} {P : Env Γ → Prop} {ee : Expr KO Γ (.opt a)}
    {en : Expr KO Γ t} {es : Expr KO (a :: Γ) t} {R : Env Γ → t.denote → Prop}
    (hn : KES P en R) (hs : KES (fun ρ' => P (envTl ρ')) es (fun ρ' y => R (envTl ρ') y)) :
    KES P (.caseOpt ee en es) R :=
  KESuppNF.caseOpt (KESuppNF.true_post ee) (hn.conseq (fun _ h => h.1) fun _ _ _ h => h)
    (hs.conseq (fun _ h => h.1) fun _ _ _ h => h)

theorem KESuppNF.caseSum {Γ : List AT} {a b t : AT} {P : Env Γ → Prop}
    {ee : Expr KO Γ (.sum a b)} {el : Expr KO (a :: Γ) t} {er : Expr KO (b :: Γ) t}
    {Re : Env Γ → (Ty.sum a b).denote → Prop} {R : Env Γ → t.denote → Prop} (he : KES P ee Re)
    (hl : KES (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (.inl (envHd ρ'))) el (fun ρ' y => R (envTl ρ') y))
    (hr : KES (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (.inr (envHd ρ'))) er (fun ρ' y => R (envTl ρ') y)) :
    KES P (.caseSum ee el er) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.caseSum ee el er) = true
  · intro ρ hP y hy
    obtain ⟨⟨hqe, hql⟩, hqr⟩ := (Bool.and_eq_true_iff.1 hq).imp Bool.and_eq_true_iff.1 id
    rw [mem_supp_of_qFree hq hy]
    have hRe := he ρ hP _ (eval_mem_supp_of_qFree hqe ρ)
    rcases hee : ee.eval ρ with x | x <;> rw [hee] at hRe
    · rw [show (Expr.caseSum ee el er).eval ρ = el.eval (.cons x ρ) by simp only [Expr.eval, hee]]
      exact hl (.cons x ρ) ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hql _)
    · rw [show (Expr.caseSum ee el er).eval ρ = er.eval (.cons x ρ) by simp only [Expr.eval, hee]]
      exact hr (.cons x ρ) ⟨hP, hRe⟩ _ (eval_mem_supp_of_qFree hqr _)
  · refine kESuppNF_iff_cSuppNF.2 ?_
    rw [lowerKindE_caseSum_nq S ℓ MP w hw ee el er (Bool.eq_false_iff.2 hq)]
    exact CSuppNF.bind (kESuppNF_iff_cSuppNF.1 he) (CSuppNF.caseSum
      ((kESuppNF_iff_cSuppNF.1 hl).wkUnder.conseq
        (fun _ hp => ⟨hp.1.1, (eval_v0_envHd _ ▸ hp.2) ▸ hp.1.2⟩) fun _ _ _ h => h)
      ((kESuppNF_iff_cSuppNF.1 hr).wkUnder.conseq
        (fun _ hp => ⟨hp.1.1, (eval_v0_envHd _ ▸ hp.2) ▸ hp.1.2⟩) fun _ _ _ h => h))

theorem keCaseSumT {Γ : List AT} {a b t : AT} {P : Env Γ → Prop} {ee : Expr KO Γ (.sum a b)}
    {el : Expr KO (a :: Γ) t} {er : Expr KO (b :: Γ) t} {R : Env Γ → t.denote → Prop}
    (hl : KES (fun ρ' => P (envTl ρ')) el (fun ρ' y => R (envTl ρ') y))
    (hr : KES (fun ρ' => P (envTl ρ')) er (fun ρ' y => R (envTl ρ') y)) : KES P (.caseSum ee el er) R :=
  KESuppNF.caseSum (KESuppNF.true_post ee) (hl.conseq (fun _ h => h.1) fun _ _ _ h => h)
    (hr.conseq (fun _ h => h.1) fun _ _ _ h => h)

theorem recv_reachNF (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) {epMax : ℕ} (hep : epMax + 1 ≤ 2 ^ 144)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ (.prod cGhostStT (.prod (cB 32) cBV256)))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (liftE2EExpr (Pt := Pt) e) = true)
    (hg : ∀ ρ, P ρ → GhostSnapWFW epMax ((liftE2EExpr (Pt := Pt) e).eval ρ).1) :
    KS P (liftDrC S ℓ MP (drReceiveC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v → GhostSnapWFW (epMax + 1) v.1 ∧ v.2.1 ≤ epMax + 1 ∧ v.2.2.1 ≤ 2 ^ 32) :=
  fun ρ0 hp => hRecv epMax (bLen ℓ Pt ((liftE2EExpr (Pt := Pt) e).eval ρ0).2.1) hep Γ
    (fun ρ => ρ = ρ0) e (KESuppNF.of_qFree hq fun ρ hρ => by subst hρ; exact ⟨hg ρ hp, le_rfl⟩) ρ0 rfl

theorem runCore6_ksupp {argT : Ty (e2eSig ℓ)} {Γ : List AT} {P : Env Γ → Prop}
    {Pgs : (gsAtomicTy ℓ Pt).denote → Prop} {R : (Ty.prod SMR (gsAtomicTy ℓ Pt)).denote → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (argE : Expr KO Γ (liftTy (Pt := Pt) argT))
    (core : Comp KO KI (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
      (.prod SMR (gsAtomicTy ℓ Pt)))
    (hgs : KES P gsE (fun _ g => Pgs g))
    (hCore : KS (fun (ρ6 : Env (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])) =>
        Pgs (envHd (envTl (envTl (envTl (envTl ρ6))))).1) core (fun _ y => R y)) :
    KS P (.bind (.ret (.pair gsE argE)) (.bind (.ret (.pair (.fst .v0) (dummySmQE (ℓ := ℓ) (Pt := Pt))))
      (.bind (.ret .v0) (.bind (.ret (dummyR1E (ℓ := ℓ) (Pt := Pt)))
        (.bind (.ret (dummyR2E (ℓ := ℓ) (Pt := Pt))) (.bind (.ret (dummyR3E (ℓ := ℓ) (Pt := Pt)))
          (.bind (.ret (.snd .v5)) (renComp wk6Ren core)))))))) (fun _ y => R y) :=
  KSuppNF.bind (kePairL hgs) (KSuppNF.bind (kePairL (KESuppNF.of_qFree (R := fun _ g => Pgs g)
    rfl fun ρ h => by rw [env_eta_cons ρ]; exact h.2)) (KSuppNF.bind (KESuppNF.of_qFree
    (R := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => Pgs x.1) rfl fun ρ h => by
    rw [env_eta_cons ρ]; exact h.2) (ksBindT (ksBindT (ksBindT (ksBindT
      (KSuppNF.renComp wk6Ren hCore fun
        | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 ρRest))))), ⟨_, h3⟩ =>
          ⟨_, h3, get_wk6Ren b r3 r2 r1 a2 a1 ρRest, fun _ hy => hy⟩)))))))

theorem runCore5_ksupp {Γ : List AT} {P : Env Γ → Prop}
    {Pgs : (gsAtomicTy ℓ Pt).denote → Prop} {R : (Ty.prod SMR (gsAtomicTy ℓ Pt)).denote → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (argE : Expr KO Γ (.prod .bool (B 32)))
    (core : Comp KO KI (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
      (.prod SMR (gsAtomicTy ℓ Pt)))
    (hgs : KES P gsE (fun _ g => Pgs g))
    (hCore : KS (fun (ρ5 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])) =>
        Pgs (envHd (envTl (envTl (envTl ρ5)))).1) core (fun _ y => R y)) :
    KS P (.bind (.ret (.pair gsE argE)) (.bind (.ret (.pair (.fst .v0) (dummySmQE (ℓ := ℓ) (Pt := Pt))))
      (.bind (.ret .v0) (.bind (.ret (dummyR1E (ℓ := ℓ) (Pt := Pt)))
        (.bind (.ret (dummyR2E (ℓ := ℓ) (Pt := Pt)))
          (.bind (.ret (.snd .v4)) (renComp wk5Ren core))))))) (fun _ y => R y) :=
  KSuppNF.bind (kePairL hgs) (KSuppNF.bind (kePairL (KESuppNF.of_qFree (R := fun _ g => Pgs g)
    rfl fun ρ h => by rw [env_eta_cons ρ]; exact h.2)) (KSuppNF.bind (KESuppNF.of_qFree
    (R := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => Pgs x.1) rfl fun ρ h => by
    rw [env_eta_cons ρ]; exact h.2) (ksBindT (ksBindT (ksBindT
      (KSuppNF.renComp wk5Ren hCore fun
        | .cons d (.cons r2 (.cons r1 (.cons a2 (.cons a1 ρRest)))), ⟨_, h3⟩ =>
          ⟨_, h3, get_wk5Ren d r2 r1 a2 a1 ρRest, fun _ hy => hy⟩))))))

private theorem arm6_reachNF {argT : Ty (e2eSig ℓ)} {k : ℕ} {Γ : List AT} {P : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (liftTy (Pt := Pt) argT))
    (core : Comp KO KI (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
      (.prod SMR (gsAtomicTy ℓ Pt)))
    (hgs : KES P gsE (fun _ g => GsWFW k g)) (hsh : KES P shE (fun _ sh => ShTrackWF ℓ sh))
    (hCore : KS (fun (ρ6 : Env (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])) =>
        GsWFW k (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      core (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2)) :
    KS P (.bind (.ret (.pair gsE (.pair shE argE)))
      (.bind (.bind (.ret (.pair (.fst .v0) (.snd (.snd .v0))))
        (.bind (.ret (.pair (.fst .v0) (dummySmQE (ℓ := ℓ) (Pt := Pt))))
          (.bind (.ret .v0) (.bind (.ret (dummyR1E (ℓ := ℓ) (Pt := Pt)))
            (.bind (.ret (dummyR2E (ℓ := ℓ) (Pt := Pt))) (.bind (.ret (dummyR3E (ℓ := ℓ) (Pt := Pt)))
              (.bind (.ret (.snd .v5)) (renComp wk6Ren core))))))))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.fst (.snd .v1)))))))
      (fun _ y => RecvTailPost ℓ k y) :=
  KSuppNF.bind (kePairAnd hgs (kePairL hsh))
    (KSuppNF.bind (runCore6_ksupp (argT := argT) _ _ _
        (KESuppNF.of_qFree rfl fun ρ h => by rw [env_eta_cons ρ]; exact h.2.1) hCore)
      (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), ⟨⟨_, hx⟩, hy⟩ => ⟨hy.1, hy.2, hx.2⟩))

private theorem crCore_reachNF (k q : ℕ) :
    KS (fun ρ6 : Env (liftCtx (Pt := Pt) [.bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsWFW k (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp KI rfl (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2) := by
  dsimp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) => GsWFW k x.1)
    (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), h => h) ?_
  refine ksIteT (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx⟩ => ⟨recvAnsWF_none, gsWFW_succ hx⟩)
    (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ h => ?_)
  let Γc : List (Ty (e2eSig ℓ)) :=
    [.prod (e2eGsTy ℓ) .bool, .bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]
  have hgs : GsWFW k ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γc) (.fst .v0)).eval ρ) := by
    rw [env_eta_cons ρ]; exact h.2
  refine ⟨?_, gsWFW_afterCorr (MP := MP) (Γ := Γc) (.fst .v0) (.snd .v0) ρ hgs⟩
  rcases ρ with _ | ⟨⟨⟨⟨_, _⟩, _⟩, p⟩, _⟩; cases p <;> [exact recvAnsWF_corr h.2.1; exact recvAnsWF_corr h.2.2]

private theorem ijCore_reachNF (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) (k q qep : ℕ) (hk : k + 1 ≤ 2 ^ 144) :
    KS (fun ρ6 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsWFW k (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp KI rfl (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep))
      (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2) := by
  dsimp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
      GsWFW k x.1)
    (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), h => h) ?_
  refine ksIteT (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx⟩ => ⟨recvAnsWF_none, gsWFW_succ hx⟩) (ksBindT ?_)
  refine KSuppNF.bind (recv_reachNF hRecv hk (Γ := [cBV256, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ),
      e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) _ rfl fun
      | .cons _ (.cons ⟨⟨⟨_, _⟩, _⟩, p, _⟩ _), ⟨_, hx⟩ => by cases p <;> [exact hx.1; exact hx.2]) ?_
  refine KSuppNF.caseOpt (Re := fun _ (o : Option ((GhostStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × ℕ ×
        (PlainT (ℓ := ℓ) (Pt := Pt)).denote)) => ∀ v, o = some v → GhostSnapWFW (k + 1) v.1 ∧ v.2.1 ≤ k + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (KESuppNF.of_qFree rfl fun | .cons _ _, h => h.2)
    (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => ⟨recvAnsWF_rej, gsWFW_succ hx⟩) ?_
  let Γi : List (Ty (e2eSig ℓ)) :=
    [.prod cGhostStT (.prod .nat (.prod .nat cPlainT)), drRecvOutT ℓ, cBV256,
     .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]
  refine ksIteT (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => ⟨recvAnsWF_rej, gsWFW_succ hx⟩)
    (ksIteT (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ h => by
        have hv := h.2 (envHd ρ) rfl
        have hgs : GsWFW k ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γi) (.fst .v3)).eval ρ) := by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact h.1.1.2
        have hst : GhostSnapWFW (k + 1) ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C)
            (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γi) (.fst .v0)).eval ρ) := by
          cases ρ; exact hv.1
        refine ⟨by cases ρ; exact recvAnsWF_acc hv.2.1 hv.2.2,
          gsWFW_accept (MP := MP) (q := q) (Γ := Γi) (.fst .v3) (.fst (.snd .v3)) (.fst .v0)
            (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))) ρ hgs hst⟩)
      (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ h => by
        have hgs : GsWFW k ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γi) (.fst .v3)).eval ρ) := by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact h.1.1.2
        exact ⟨recvAnsWF_rej, gsWFW_setWin (MP := MP) (Γ := Γi) (.fst .v3) (.bool true) ρ hgs⟩))

private theorem dlCore_reachNF (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) (k q : ℕ) (hk : k + 1 ≤ 2 ^ 144) :
    KS (fun ρ5 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsWFW k (envHd (envTl (envTl (envTl ρ5)))).1)
      (liftE2ECoinComp KI rfl (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => RecvAnsWF k y.1 ∧ GsWFW (k + 1) y.2) := by
  dsimp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
      GsWFW k x.1)
    (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))), h => h) ?_
  refine ksIteT (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx⟩ => ⟨recvAnsWF_none, gsWFW_succ hx⟩) ?_
  refine ksCaseOptT (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx⟩ => ⟨recvAnsWF_none, gsWFW_succ hx⟩) (ksBindT ?_)
  refine KSuppNF.bind (recv_reachNF hRecv hk (Γ := [cBV256, e2eRecTy ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ),
      e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) _ rfl fun
      | .cons _ (.cons _ (.cons ⟨⟨⟨_, _⟩, _⟩, p, _⟩ _)), ⟨_, hx⟩ => by cases p <;> [exact hx.1; exact hx.2]) ?_
  let Γd : List (Ty (e2eSig ℓ)) :=
    [.prod cGhostStT (.prod .nat (.prod .nat cPlainT)), drRecvOutT ℓ, cBV256, e2eRecTy ℓ,
     .prod (e2eGsTy ℓ) (e2eDlArgT ℓ), e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]
  refine KSuppNF.caseOpt (Re := fun _ (o : Option ((GhostStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × ℕ ×
        (PlainT (ℓ := ℓ) (Pt := Pt)).denote)) => ∀ v, o = some v → GhostSnapWFW (k + 1) v.1 ∧ v.2.1 ≤ k + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (KESuppNF.of_qFree rfl fun | .cons _ _, h => h.2)
    (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => ⟨recvAnsWF_rej, gsWFW_succ hx⟩)
    (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ h => by
      have hv := h.2 (envHd ρ) rfl
      have hgs : GsWFW k ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γd) (.fst .v4)).eval ρ) := by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact h.1.1.2
      have hst : GhostSnapWFW (k + 1) ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γd) (.fst .v0)).eval ρ) := by
        cases ρ; exact hv.1
      exact ⟨by cases ρ; exact recvAnsWF_acc hv.2.1 hv.2.2,
        gsWFW_accept (MP := MP) (q := q) (Γ := Γd) (.fst .v4) (.fst (.snd .v4)) (.fst .v0) (e2eRecPos .v3) ρ hgs hst⟩)

private theorem spqrSend_pq {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ (.prod (cB 32) cBV512)) :
    KS P (liftDrC S ℓ MP (spqrSendComp (drIe ℓ) e)) (fun _ y => ∀ v, y = some v → v.1.length ≤ 352000) := by
  refine ksBindT (ksCaseOptT ksRetNone (ksCaseOptT ?_ (ksBindT (ksCaseOptT ksRetNone
    (ksBindT (ksCaseOptT ksRetNone ?_))))))
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ _ hv => ?_); cases hv
    rw [eval_liftE2EExpr_inl _ (by simp [ExprOps, IsInlE2EOp, e2ePureOp])]
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp]; exact Nat.zero_le _
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ _ hv => ?_); cases hv
    rw [eval_liftE2EExpr_inl _ (by simp [ExprOps, IsInlE2EOp, e2ePureOp, Expr.v0, Expr.v2, Expr.v5])]
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp]
    exact List.length_take_le (32 * 11000) _

private theorem drSendPost_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (gE : Expr (drOO ℓ MP) Γ cGhostStT)
    (mE : Expr (drOO ℓ MP) Γ cPlainT) (partsE : Expr (drOO ℓ MP) Γ cGhostPartsT)
    (scE : Expr (drOO ℓ MP) Γ cDrScT) (remIdE : Expr (drOO ℓ MP) Γ cIdKey)
    (pqOutE : Expr (drOO ℓ MP) Γ (.prod (cB 32) (.prod (.opt cBV256) (cB 32))))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt) (.pair (.pair gE mE) (.pair partsE (.pair scE (.pair remIdE pqOutE))))) = true)
    (h : ∀ ρ, P ρ → GhostSnapWFW k ((liftE2EExpr (Pt := Pt) gE).eval ρ) ∧
      ghostSplitEval (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) gE).eval ρ) = (liftE2EExpr (Pt := Pt) partsE).eval ρ ∧
      ((liftE2EExpr (Pt := Pt) pqOutE).eval ρ).1.length ≤ 352000) :
    KES P (liftE2EExpr (Pt := Pt) (drSendPostE gE mE partsE scE remIdE pqOutE))
      (fun _ y => GhostSnapWFW (k + 1) y.1) := by
  refine KESuppNF.letE (Ra := fun _ (x : (liftTy (Pt := Pt) (.prod (.prod cGhostStT cPlainT)
      (.prod cGhostPartsT (.prod cDrScT (.prod cIdKey (.prod (cB 32) (.prod (.opt cBV256) (cB 32)))))))).denote) =>
      GhostSnapWFW k x.1.1 ∧ ghostSplitEval (ℓ := ℓ) (Pt := Pt) x.1.1 = x.2.1 ∧ x.2.2.2.2.1.length ≤ 352000)
    (KESuppNF.of_qFree hq fun ρ hP => h ρ hP) ?_
  refine keCaseOptT (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hg, _, _⟩ => ghostSnapWFW_mono (Nat.le_succ k) hg) ?_
  refine KESuppNF.letE (Ra := fun _ _ => True) (KESuppNF.true_post _)
    (kePairL (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), ⟨⟨_, hg, hs, hpq⟩, _⟩ => ?_))
  rw [eval_liftE2EExpr_inl _ (by simp [ExprOps, IsInlE2EOp, e2ePureOp, gpMk, gpIsB, gpVer, gpLocId,
    gpRemId, gpRk, gpPrevCtr, gpPend, gpEp, gpCEps, gpRcs, sendsInE, Expr.v0, Expr.v1, Expr.v2])]
  simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp, gpMk, gpIsB, gpVer,
    gpLocId, gpRemId, gpRk, gpPrevCtr, gpPend, gpEp, gpCEps, gpRcs, sendsInE, Expr.v0, Expr.v1,
    Expr.v2, liftVar, Env.get]
  simp only [envHd, envTl] at hg hs hpq
  have hsp := ghostSnapWFW_sat_parts (ℓ := ℓ) (Pt := Pt) hg; rw [hs] at hsp
  exact ghostSnapWFW_join_send hk hg hs _
    (Nat.le_trans (by split_ifs <;> omega) (Nat.succ_le_succ hsp.2.2.2.2.2.2.2.1)) _ _ hpq

theorem drSend_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (e : Expr (drOO ℓ MP) Γ (.prod cGhostStT (.prod cPlainT cBV512)))
    (he : KES P (liftE2EExpr e) (fun _ x => GhostSnapWFW k x.1)) :
    KS P (liftDrC S ℓ MP (drSendC (drHooks ℓ MP) (drIe ℓ) e)) (fun _ y => GhostSnapWFW (k + 1) y.1) := by
  refine KSuppNF.bind (KSuppNF.ret he) ?_
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (liftTy (Pt := Pt) (.prod cGhostStT (.prod cPlainT cBV512)) ::
        liftCtx (Pt := Pt) Γ)) (o : Option (liftTy (Pt := Pt) (.prod cGhostPartsT (.prod cDrScT cIdKey))).denote) =>
      ∀ v, o = some v → ghostSplitEval (ℓ := ℓ) (Pt := Pt) (envHd ρ).1 = v.1) ?_
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨⟨_, hg⟩, _⟩ => ghostSnapWFW_mono (Nat.le_succ k) hg)) ?_
  · refine KESuppNF.of_qFree rfl fun ρ _ _ hv => ?_
    rw [eval_liftE2EExpr_inl _ (by simp [ExprOps, IsInlE2EOp, e2ePureOp, gpSc, gpVer, gpRemId,
      sessionVersionEffE, drSendPreE, Expr.v0, Expr.v1, Expr.v2])] at hv
    rcases ρ with _ | ⟨x, ρ⟩
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp, gpSc, gpVer,
      gpRemId, sessionVersionEffE, drSendPreE, Expr.v0, Expr.v1, Expr.v2, liftVar, Env.get, envHd] at hv ⊢
    split at hv <;> (try split_ifs at hv) <;> (try split at hv) <;> (try cases hv) <;> rfl
  refine KSuppNF.bind (Ra := fun _ (y : Option (liftTy (Pt := Pt) (.prod (cB 32) (.prod (.opt cBV256) (cB 32)))).denote) =>
      ∀ v, y = some v → v.1.length ≤ 352000)
    (by simp only [drHooks, spqrDslHooks]
        exact spqrSend_pq (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) (A := A)
          (Γ := .prod cGhostPartsT (.prod cDrScT cIdKey) :: .prod cGhostStT (.prod cPlainT cBV512) :: Γ) _) ?_
  refine KSuppNF.caseOpt (Re := fun _ (o : Option (liftTy (Pt := Pt) (.prod (cB 32) (.prod (.opt cBV256) (cB 32)))).denote) =>
      ∀ v, o = some v → v.1.length ≤ 352000)
    (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hR⟩ => hR)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨⟨_, hg⟩, _⟩, _⟩, _⟩ => ghostSnapWFW_mono (Nat.le_succ k) hg)) ?_
  exact KSuppNF.ret (drSendPost_ghost (Γ := .prod (cB 32) (.prod (.opt cBV256) (cB 32)) ::
      .opt (.prod (cB 32) (.prod (.opt cBV256) (cB 32))) :: .prod cGhostPartsT (.prod cDrScT cIdKey) ::
      .prod cGhostStT (.prod cPlainT cBV512) :: Γ) hk _ _ _ _ _ _ rfl fun
    | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨_, hg⟩, hs⟩, _⟩, hpq⟩ => ⟨hg, hs _ rfl, hpq _ rfl⟩)

private theorem trMk_v1 {Γ : List AT} {P : Env Γ → Prop}
    (e : Expr KO Γ _root_.ReductionDsl.U64) (c : Expr KO Γ (kemCoinsT ℓ Pt))
    (st : Expr KO Γ (.prod (B 32) (B 32))) (sb : Expr KO Γ (.list (kemSentEntryT ℓ Pt)))
    (sc : Expr KO Γ (.prod (.tbl .nat) (.tbl .nat)))
    (cd : Expr KO Γ (.opt (.prod BV512 BV256)))
    (hst : KES P st (fun _ s => s.1.length ≤ 2 ^ 17 ∧ s.2.length ≤ 2 ^ 17)) :
    KES P (trMk e c st sb sc cd) (fun _ y => TrV1OK y) :=
  kePairR (kePairR (kePairL hst))

theorem drSendStageCall_wire (hwire : DrSendWireHyp S ℓ Pt MP w hw A) {P : Env _ → Prop} :
    KS P (liftE2ECoinComp KI rfl (drSendStageCallC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
      (fun _ y => y.2.length ≤ 2 * ℓ + 130000) := by
  unfold drSendStageCallC; iterate 6 refine ksBindT ?_
  rw [liftE2ECoinComp_renComp _ rfl _ wkSend6Ren wkSend6Ren fun v => by
    rcases v with _ | _ | _ | _ | _ | _ | v <;> first | rfl | exact nomatch v]
  refine KSuppNF.renComp wkSend6Ren (P := fun _ => True)
    (R := fun _ (y : (liftTy (Pt := Pt) (.prod cGhostStT (cB 32))).denote) => y.2.length ≤ 2 * ℓ + 130000)
    (by unfold drSendInOracleCtx; exact hwire (Γ := e2eOracleSendCtx ℓ) (fun _ => True) _) fun
    | .cons a (.cons b (.cons c (.cons d (.cons e (.cons f _))))), _ =>
      ⟨.cons a (.cons b (.cons c (.cons d (.cons e (.cons f .nil))))), trivial,
        (fun _ v => by rcases v with _ | _ | _ | _ | _ | _ | v <;> first | rfl | exact nomatch v),
        fun _ h => h⟩

theorem drTrSendStage_wire (hwire : DrSendWireHyp S ℓ Pt MP w hw A) (q Δ qep : ℕ) {P : Env _ → Prop} :
    KS P (liftE2ECoinComp KI rfl (drTrSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      (fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000) := by
  unfold drTrSendStageC
  refine ksIteT ksRetNone (ksBindT (ksCaseOptT ksRetNone (ksBindT ?_)))
  refine KSuppNF.bind (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod cGhostStT (cB 32))).denote) =>
      y.2.length ≤ 2 * ℓ + 130000)
    (by rw [liftE2ECoinComp_wk1Comp _ rfl]
        exact (KSuppNF.wk1Comp (drSendStageCall_wire (P := fun _ => True) hwire)).conseq
          (fun _ _ => trivial) (fun _ _ _ h => h))
    (KESuppNF.of_qFree rfl fun | .cons _ _, hp, _, hv => by cases hv; exact hp.2)

theorem drChSendStage_wire (hwire : DrSendWireHyp S ℓ Pt MP w hw A) (q Δ qep : ℕ) {P : Env _ → Prop} :
    KS P (liftE2ECoinComp KI rfl (drChSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q Δ qep))
      (fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000) := by
  unfold drChSendStageC
  refine ksIteT ksRetNone (ksBindT (ksCaseOptT ksRetNone (ksIteT ksRetNone (ksBindT ?_))))
  refine KSuppNF.bind (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod cGhostStT (cB 32))).denote) =>
      y.2.length ≤ 2 * ℓ + 130000)
    (by rw [liftE2ECoinComp_wk1Comp _ rfl]
        exact (KSuppNF.wk1Comp (drSendStageCall_wire (P := fun _ => True) hwire)).conseq
          (fun _ _ => trivial) (fun _ _ _ h => h))
    (KESuppNF.of_qFree rfl fun | .cons _ _, hp, _, hv => by cases hv; exact hp.2)

private theorem drSendStageCall_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) :
    KS (fun (ρ : Env (liftCtx (Pt := Pt) [e2eSendCallInTy ℓ])) => GsWFW k (envHd ρ).1)
      (liftE2ECoinComp KI rfl (drSendStageCallC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
      (fun _ y => GhostSnapWFW (k + 1) y.1) := by
  unfold drSendStageCallC
  iterate 5 refine ksBindT ?_
  refine KSuppNF.bind (Ra := fun _ (g : (gsAtomicTy ℓ Pt).denote) => GsWFW k g)
    (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))), hp => hp) ?_
  rw [liftE2ECoinComp_renComp _ rfl _ wkSend6Ren wkSend6Ren fun v => by
    rcases v with _ | _ | _ | _ | _ | _ | v <;> first | rfl | nomatch v]
  refine KSuppNF.renComp wkSend6Ren (P := fun ρ6 => GsWFW k (envHd ρ6))
    (R := fun _ (y : (liftTy (Pt := Pt) (.prod cGhostStT (cB 32))).denote) => GhostSnapWFW (k + 1) y.1)
    (drSend_ghost (Γ := e2eOracleSendCtx ℓ) hk _ (KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨c, _⟩⟩⟩
      dsimp only [pGet, e2eGsSt, liftE2EExpr, Expr.eval, Expr.v0, Expr.v2, liftVar, env_get_zero, env_get_succ]
      by_cases hc : c.2.1 = true <;> simp only [hc, ↓reduceIte] <;> [exact hp.2; exact hp.1])) fun
    | .cons a (.cons b (.cons c (.cons d (.cons e (.cons f _))))), hp =>
      ⟨.cons a (.cons b (.cons c (.cons d (.cons e (.cons f .nil))))), hp.2,
        (fun _ v => by rcases v with _ | _ | _ | _ | _ | _ | v <;> first | rfl | nomatch v),
        fun _ h => h⟩

private theorem drSendStage_tail_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q Δ : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) (e2eGsTy ℓ :: Γ)) → Prop}
    (hP : ∀ ρ, P ρ → GsWFW k (envHd ρ)) (argE : Expr (drOO ℓ MP) (e2eGsTy ℓ :: Γ) (e2eSendCallInTy ℓ))
    (hqArg : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (liftE2EExpr (Pt := Pt) argE) = true)
    (harg : ∀ ρ, P ρ → ((liftE2EExpr (Pt := Pt) argE).eval ρ).1 = envHd ρ)
    (pE : Expr (drOO ℓ MP) (.prod cGhostStT (cB 32) :: e2eSendCallInTy ℓ :: e2eGsTy ℓ :: Γ) .bool)
    (posE : Expr (drOO ℓ MP) _ posTy) (msgE : Expr (drOO ℓ MP) _ cPlainT)
    (chE : Expr (drOO ℓ MP) _ .bool) (coinsE : Expr (drOO ℓ MP) _ cBV512)
    (hqOut : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt) (.some (.pair coinsE (.pair (.snd .v0)
        (e2eRecordE q Δ .v2 pE (.fst .v0) posE msgE (.snd .v0) chE))))) = true) :
    KS P (liftE2ECoinComp KI rfl (.bind (.ret argE)
      (.bind (wk1Comp (drSendStageCallC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT))
        (.ret (.some (.pair coinsE (.pair (.snd .v0)
          (e2eRecordE q Δ .v2 pE (.fst .v0) posE msgE (.snd .v0) chE))))))))
      (fun _ o => ∀ v, o = some v → GsWFW (k + 1) v.2.2) := by
  refine KSuppNF.bind (Ra := fun _ (x : (liftTy (Pt := Pt) (e2eSendCallInTy ℓ)).denote) => GsWFW k x.1)
    (KESuppNF.of_qFree hqArg fun ρ hp => by rw [harg ρ hp]; exact hP ρ hp) ?_
  refine KSuppNF.bind (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod cGhostStT (cB 32))).denote) =>
      GhostSnapWFW (k + 1) y.1)
    (by rw [liftE2ECoinComp_wk1Comp _ rfl]
        exact (KSuppNF.wk1Comp (drSendStageCall_ghost hk)).conseq (fun | .cons _ _, hp => hp.2) fun _ _ _ h => h)
    (KESuppNF.of_qFree hqOut fun
      | .cons _ (.cons _ (.cons _ _)), hp, _, hv => by
        obtain rfl := (Option.some.inj hv).symm; exact record_gs _ _ _ _ _ _ _ _ _ _ (hP _ hp.1.1) hp.2)

private theorem finishHaltedSendBody_gs {k q : ℕ} {Δctx : List AT}
    {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ → GsWFW k (envHd ρ).2.1 ∧ ∀ v, (envHd ρ).1 = some v → GsWFW k v.2.2) :
    KS Pre (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) KI q (Δctx := Δctx)) (fun _ y => GsWFW k y.2.1) := by
  unfold finishHaltedSendBodyC
  exact KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun | .cons _ _, _ => rfl)
    (KESuppNF.of_qFree rfl fun | .cons _ _, hp => (hPre _ hp.1).1)
    (ksBindT (ksIteT
      (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), hp => (hPre _ hp.1).1)
      (KESuppNF.of_qFree rfl fun | .cons _ (.cons v (.cons _ _)), hp => (hPre _ hp.1).2 v hp.2.symm)))

private theorem haltedSendArm_ghost {k : ℕ} (q : ℕ) {inRest : Ty (e2eSig ℓ)} {argRest : AT}
    {Γ : List AT} {Pre : Env Γ → Prop}
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool argRest))
    (inE : Expr KO (.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool argRest)) :: Γ)
      (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) inRest)))
    (hqIn : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) inE = true)
    (hinFst : ∀ ρ, (inE.eval ρ).1 = (envHd ρ).1)
    (stageC : Comp (drOO ℓ MP) (drIe ℓ) [.prod (e2eGsTy ℓ) inRest] (.opt (.prod cBV512 (.prod (cB 32) (e2eGsTy ℓ)))))
    (hStage : KS (fun (ρ : Env [liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) inRest)]) => GsWFW k (envHd ρ).1)
      (liftE2ECoinComp KI rfl stageC) (fun _ o => ∀ v, o = some v → GsWFW (k + 1) v.2.2))
    (hgs : KES Pre gsE (fun _ g => GsWFW k g)) :
    KS Pre (.bind (.ret (.pair gsE (.pair shE argE)))
      (.bind (appLiftC KI rfl stageC inE)
        (.bind (.ret (.pair .v0 (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))))
          (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
            (encT := MP.sp.encT) KI q)))) (fun _ y => GsWFW (k + 1) y.2.1) :=
  KSuppNF.bind (kePairL hgs)
    (KSuppNF.bind (Ra := fun _ o => ∀ v, o = some v → GsWFW (k + 1) v.2.2)
      (KSuppNF.appLiftC (Ra := fun _ (z : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) inRest)).denote) => GsWFW k z.1)
        (KESuppNF.of_qFree hqIn fun | .cons _ _, hp => by rw [hinFst]; exact hp.2)
        (hStage.conseq (fun _ ⟨_, _, h⟩ => h) fun _ _ _ h => h) (fun _ _ _ _ _ h => h))
      (KSuppNF.bind (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
          GsWFW (k + 1) j.2.1 ∧ ∀ v, j.1 = some v → GsWFW (k + 1) v.2.2)
        (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), hp => ⟨gsWFW_succ hp.1.2, hp.2⟩)
        (finishHaltedSendBody_gs (q := q) fun | .cons _ _, hp => hp.2)))

private theorem epMgmt_gsWFW {R : Ty (e2eSig ℓ)} (k qep : ℕ) :
    KES (fun ρ : Env (liftCtx (Pt := Pt) [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]) =>
        GsWFW k (envHd (envTl ρ)).1)
      (liftE2EExpr (Pt := Pt) (e2eEpMgmtE (O' := drOO ℓ MP)
        (Γ := [e2eCoinsBadT ℓ, .prod (e2eGsTy ℓ) (.prod .bool R)]) (2 + 1) qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)))
      (fun _ o => ∀ s1, o = some s1 → GsWFW k s1) :=
  KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun
    | .cons _ (.cons _ _), hp, _, h => by
      have hst := epMgmt_st (2 + 1) qep _ _ _ _ _ h; unfold GsWFW; rw [hst]; exact hp

private theorem finishHaltedSendBodyC_ans_none {Δ : List AT} {P : Env (sendJoinedTy ℓ Pt :: Δ) → Prop} (q : ℕ) :
    KS P (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) KI q (Δctx := Δ)) (fun _ y => y.1.2 = (none, none)) := by
  unfold finishHaltedSendBodyC
  refine ksCaseOptT (KSuppNF.ret (kePairL (Ra := fun _ (a : (SMR).denote) => a.2 = (none, none))
      (KESuppNF.of_qFree rfl fun _ _ => rfl)))
    (ksBindT (ksIteT (KSuppNF.ret (kePairL (Ra := fun _ (a : (SMR).denote) => a.2 = (none, none))
        (KESuppNF.of_qFree rfl fun _ _ => rfl)))
      (KSuppNF.ret (kePairL (Ra := fun _ (a : (SMR).denote) => a.2 = (none, none))
        (KESuppNF.of_qFree rfl fun _ _ => rfl)))))

theorem trArmC_ans_none {Γ : List AT} {P : Env Γ → Prop} (q qep : ℕ)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool (.prod PlainT (.opt BV512)))) :
    KS P ((stOps (Pt := Pt) ℓ MP).trArmC KI rfl q qep gsE shE argE) (fun _ y => y.1.2 = (none, none)) := by
  show KS P (haltedDrTrArmC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
    (encT := MP.sp.encT) KI rfl q (2 + 1) qep gsE shE argE) _
  unfold haltedDrTrArmC; iterate 3 refine ksBindT ?_
  exact finishHaltedSendBodyC_ans_none (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) (A := A) q

theorem chArmC_ans_none {Γ : List AT} {P : Env Γ → Prop} (q qep : ℕ)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (argE : Expr KO Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))) :
    KS P ((stOps (Pt := Pt) ℓ MP).chArmC KI rfl q qep gsE shE argE) (fun _ y => y.1.2 = (none, none)) := by
  show KS P (haltedDrChArmC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
    (encT := MP.sp.encT) KI rfl q (2 + 1) qep gsE shE argE) _
  unfold haltedDrChArmC; iterate 3 refine ksBindT ?_
  exact finishHaltedSendBodyC_ans_none (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) (A := A) q
end AnyAns

section AnsPredArms
variable {cap : ℕ} [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w)

set_option hygiene false in
local notation "KA" => compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap
set_option hygiene false in
local notation "KSA" => KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
set_option hygiene false in
local notation "KESA" => KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)

private theorem drSendPost_wire {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ cGhostStT) (mE : Expr (drOO ℓ MP) Γ cPlainT)
    (partsE : Expr (drOO ℓ MP) Γ cGhostPartsT) (scE : Expr (drOO ℓ MP) Γ cDrScT)
    (remIdE : Expr (drOO ℓ MP) Γ cIdKey)
    (pqOutE : Expr (drOO ℓ MP) Γ (.prod (cB 32) (.prod (.opt cBV256) (cB 32)))) :
    KESA P (liftE2EExpr (Pt := Pt) (drSendPostE gE mE partsE scE remIdE pqOutE))
      (fun _ y => y.2.length ≤ 2 * ℓ + 130000) := by
  refine KESuppNF.letE (Ra := fun _ _ => True) (KESuppNF.true_post _) (keCaseOptT ?_
    (KESuppNF.letE (Ra := fun _ _ => True) (KESuppNF.true_post _)
      (kePairR (Rb := fun _ (y : (liftTy (Pt := Pt) (cB 32)).denote) => y.length ≤ 2 * ℓ + 130000)
        (KESuppNF.tabledOp_ans hWin (.inr (.inr (.inl .signalMsgEncode))) rfl _ (by trivial)
          (KESuppNF.true_post _) fun _ _ _ _ y hy =>
            wire_len_le_of_msgEncodeCap (bytes_len_le_of_sat (ℓ := ℓ) (Pt := Pt) y (hy rfl).2)))))
  refine KESuppNF.of_qFree rfl fun _ _ => ?_
  rw [eval_liftE2EExpr_inl _ (by simp [ExprOps, IsInlE2EOp, e2ePureOp, Expr.v0])]
  simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp]; exact Nat.zero_le _

theorem drSend_wire {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ (.prod cGhostStT (.prod cPlainT cBV512))) :
    KSA P (liftDrC S ℓ MP (drSendC (drHooks ℓ MP) (drIe ℓ) e)) (fun _ y => y.2.length ≤ 2 * ℓ + 130000) := by
  refine ksBindT (ksCaseOptT ?_ (ksBindT (ksCaseOptT ?_ (KSuppNF.ret (drSendPost_wire hWin
    (Γ := .prod (cB 32) (.prod (.opt cBV256) (cB 32)) :: .opt (.prod (cB 32) (.prod (.opt cBV256) (cB 32))) ::
      .prod cGhostPartsT (.prod cDrScT cIdKey) :: .prod cGhostStT (.prod cPlainT cBV512) :: Γ) _ _ _ _ _ _)))))
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => ?_)
    rw [eval_liftE2EExpr_inl _ (by simp [ExprOps, IsInlE2EOp, e2ePureOp, Expr.v0])]
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp]; exact Nat.zero_le _
  · refine KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => ?_)
    rw [eval_liftE2EExpr_inl _ (by simp [ExprOps, IsInlE2EOp, e2ePureOp, Expr.v2])]
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp]; exact Nat.zero_le _

private theorem kemOnDeliverPost_v1 (L : ℕ) {Γ : List AT} {Pre : Env Γ → Prop}
    (qBE : Expr KO Γ .bool) (jOptE : Expr KO Γ (.opt .nat))
    (rrOptE : Expr KO Γ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))) (trE : Expr KO Γ (kemTrackT ℓ Pt))
    (htr : KESA Pre trE (fun _ tr => TrV1OK tr)) :
    KESA Pre (kemOnDeliverPostAtomicE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) L qBE jOptE rrOptE trE) (fun _ y => TrV1OK y) := by
  unfold kemOnDeliverPostAtomicE kemOnDeliverPostE
  refine KESuppNF.letE (kePairR (kePairR (kePairR htr)))
    (keCaseOptT (KESuppNF.of_qFree rfl fun | .cons _ _, hp => hp.2)
      (keCaseSumT (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), hp => hp.2)
        (keCaseOptT (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), hp => hp.2) ?_)))
  unfold stepKemFailDeliverE
  refine KESuppNF.letE (kePairL (KESuppNF.of_qFree (R := fun _ tr => TrV1OK tr) rfl fun
      | .cons _ (.cons _ (.cons _ (.cons _ _))), hp => hp.2))
    (keCaseOptT (KESuppNF.of_qFree rfl fun | .cons _ _, hp => hp.2) ?_)
  refine KESuppNF.caseOpt (Re := fun _ (o : Option (_ × (B (ℓ := ℓ) (Pt := Pt) 32).denote)) =>
      ∀ x v₁, o = some (x, v₁) → 9 * v₁.length + 1 ≤ 2 ^ 20)
    (KESuppNF.snd (KESuppNF.snd (KESuppNF.tabledOp_ans hWin _ rfl _ (by exact trivial) (KESuppNF.true_post _)
      fun _ _ _ _ y hy _ v₁ hv => by
        obtain ⟨_, _, y₃⟩ := y; dsimp only at hv; subst hv
        exact bytes_len_le_of_sat (s₁ := 2 ^ 20 + 2) v₁ (hy rfl).2.2.2.2)))
    (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), hp => hp.1.2)
    (KESuppNF.of_qFree rfl fun
      | .cons ⟨x', v⟩ (.cons _ (.cons ⟨⟨_, _, ⟨_, _⟩, _⟩, qb, _⟩ _)), ⟨⟨_, h⟩, hv⟩ => by
        have hv' := v1_len_le_of_cap20 (hv x' v rfl); cases qb <;> [exact ⟨hv', h.2⟩; exact ⟨h.1, hv'⟩])

theorem drRecvTailReachNF (hRecv : DrReceiveSemNF S ℓ Pt MP w (hwPos hWin) KA) :
    DrRecvTailReachNF S ℓ Pt MP w hWin cap := by
  intro k q qep hk Γ P gsE shE tailE hgs hsh; unfold haltedDrRecvTailC
  refine KSuppNF.bind (kePairL (kePairAnd hgs hsh))
    (KSuppNF.caseSum_pure (.snd .v0) (by simp [ExprOps, Expr.v0]) ?_
      (KSuppNF.caseSum_pure .v0 (by simp [ExprOps, Expr.v0])
        (arm6_reachNF (argT := e2eDlArgT ℓ) _ _ _ _
          (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => hx.1)
          (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => hx.2)
          (ijCore_reachNF hRecv k q qep hk))
        (arm6_reachNF (argT := .bool) _ _ _ _
          (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => hx.1)
          (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => hx.2)
          (crCore_reachNF k q))))
  unfold haltedDrDlArmC
  refine KSuppNF.bind (kePairAnd
      (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), ⟨⟨_, hx⟩, _⟩ => hx.1)
      (kePairL (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), ⟨⟨_, hx⟩, _⟩ => hx.2)))
    (ksBindT (KSuppNF.bind (runCore5_ksupp _ _ _
        (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), ⟨_, hx⟩ => hx.1) (dlCore_reachNF hRecv k q hk))
      (KSuppNF.ret (kePairAnd (Ra := fun _ a => RecvAnsWF k a)
        (Rb := fun _ (b : (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)).denote) => GsWFW (k + 1) b.1 ∧ ShTrackWF ℓ b.2)
        (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hy⟩ => hy.1)
        (kePairAnd (Ra := fun _ g => GsWFW (k + 1) g) (Rb := fun _ sh => ShTrackWF ℓ sh)
          (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hy⟩ => hy.2)
          (KESuppNF.pair (Ra := fun _ tr => TrV1OK tr)
            (Rb := fun _ ws => ∀ e ∈ ws, e.1.length ≤ 2 * ℓ + 130000)
            (kemOnDeliverPost_v1 hWin q _ _ _ _
              (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), ⟨⟨_, hx⟩, _⟩ => hx.2.1))
            (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), ⟨⟨_, hx⟩, _⟩ => hx.2.2)
            fun _ _ _ _ h1 h2 => ⟨h1, h2⟩))))))

private theorem stepPostKemSend_v1 (q : ℕ) {Γ : List AT} {Pre : Env Γ → Prop}
    (trE : Expr KO Γ (kemTrackT ℓ Pt)) (qBE : Expr KO Γ .bool) (rqE : Expr KO Γ BV512)
    (candE : Expr KO Γ (.opt (.prod BV512 BV256))) (htr : KESA Pre trE (fun _ tr => TrV1OK tr)) :
    KESA Pre (stepPostKemSendE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q trE qBE rqE candE)
      (fun _ y => TrV1OK y.1 ∧ TrV1OK y.2) := by
  unfold stepPostKemSendE
  refine KESuppNF.letE (kePairL htr) (KESuppNF.caseOpt
    (Re := fun _ (o : Option ((B (ℓ := ℓ) (Pt := Pt) 32).denote × _)) => ∀ v₁ r, o = some (v₁, r) → 9 * v₁.length + 1 ≤ 2 ^ 20)
    (KESuppNF.snd (KESuppNF.tabledOp_ans hWin _ rfl _ (by exact trivial) (KESuppNF.true_post _)
      fun _ _ _ _ _ hy _ _ hv => sat_cap_some_fst_bytes (hy rfl).2 hv))
    (kePairAnd (trMk_v1 _ _ _ _ _ _ (KESuppNF.of_qFree rfl fun | .cons _ _, hp => hp.1.2))
      (trMk_v1 _ _ _ _ _ _ (KESuppNF.of_qFree rfl fun | .cons _ _, hp => hp.1.2)))
    (kePairAnd (trMk_v1 _ _ _ _ _ _ (KESuppNF.of_qFree rfl fun
        | .cons v (.cons ⟨_, qb, _, _⟩ _), hp => by
          have hv := v1_len_le_of_cap20 (hp.2 v.1 v.2 rfl); cases qb <;> [exact ⟨hv, hp.1.2.2⟩; exact ⟨hp.1.2.1, hv⟩]))
      (trMk_v1 _ _ _ _ _ _ (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), hp => hp.1.2))))

private theorem stepKemFailSend_v1 (q : ℕ) {Γ : List AT} {Pre : Env Γ → Prop}
    (trE : Expr KO Γ (kemTrackT ℓ Pt)) (qBE : Expr KO Γ .bool) (rqE : Expr KO Γ BV512)
    (htr : KESA Pre trE (fun _ tr => TrV1OK tr)) :
    KSA Pre (stepKemFailSendAtomicC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) q (I := KI) trE qBE rqE) (fun _ y => TrV1OK y.2) := by
  unfold stepKemFailSendAtomicC stepKemFailSendC stepKemFailSendPairC
  exact KSuppNF.bind (Ra := fun _ (y : (Ty.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)).denote) => TrV1OK y.1 ∧ TrV1OK y.2)
    (KSuppNF.bind (KSuppNF.ret (kePairL htr))
      (ksBindT (KSuppNF.ret (stepPostKemSend_v1 hWin q _ _ _ _
        (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), hp => hp.2)))))
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun
      | .cons ⟨⟨_, _, _, _, _, none⟩, _⟩ _, hp => hp.2.1
      | .cons ⟨⟨_, _, _, _, _, some _⟩, _⟩ _, hp => hp.2.2))

theorem finishHaltedSendBody_cl5 (q : ℕ) {Δctx : List AT} {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ → SessCl5 (envHd ρ).2.2.1 ∧ ∀ v, (envHd ρ).1 = some v → v.2.1.length ≤ 2 * ℓ + 130000) :
    KSA Pre (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
      (encT := MP.sp.encT) KI q (Δctx := Δctx)) (fun _ y => SessCl5 y.2.2) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun | .cons _ _, _ => rfl)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun | .cons _ _, hp => (hPre _ hp.1).1))
    (KSuppNF.bind (stepKemFailSend_v1 hWin q _ _ _
        (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), hp => (hPre _ hp.1).1.1))
      (ksIteT (KSuppNF.ret (KESuppNF.of_qFree rfl fun
          | .cons _ (.cons _ (.cons _ _)), hp => ⟨hp.2, (hPre _ hp.1.1).1.2⟩))
        (KSuppNF.ret (KESuppNF.of_qFree rfl fun
          | .cons _ (.cons v (.cons _ _)), ⟨⟨hx, hvx⟩, hy⟩ => by
            obtain ⟨hcl, hw⟩ := hPre _ hx
            exact ⟨hy, fun e he => (List.mem_cons.1 he).elim (fun h => h ▸ hw v hvx.symm) (hcl.2 e)⟩))))

private theorem haltedSendArm_cl5 {inRest : Ty (e2eSig ℓ)} {argRest : AT} {Γ : List AT}
    {Pre : Env Γ → Prop} (q : ℕ) (gsE : Expr KO Γ (gsAtomicTy ℓ Pt))
    (shE : Expr KO Γ (sessHTy ℓ Pt)) (argE : Expr KO Γ (.prod .bool argRest))
    (inE : Expr KO (.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool argRest)) :: Γ)
      (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) inRest)))
    (stageC : Comp (drOO ℓ MP) (drIe ℓ) [.prod (e2eGsTy ℓ) inRest]
      (.opt (.prod cBV512 (.prod (cB 32) (e2eGsTy ℓ)))))
    (hStage : KSA (fun _ => True) (liftE2ECoinComp KI rfl stageC)
      (fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000))
    (hsh : KESA Pre shE (fun _ sh => SessCl5 sh)) :
    KSA Pre (.bind (.ret (.pair gsE (.pair shE argE)))
      (.bind (appLiftC KI rfl stageC inE)
        (.bind (.ret (.pair .v0 (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))))
          (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
            (encT := MP.sp.encT) KI q)))) (fun _ y => SessCl5 y.2.2) :=
  KSuppNF.bind (kePairR (kePairL hsh))
    (KSuppNF.bind (Ra := fun _ o => ∀ v, o = some v → v.2.1.length ≤ 2 * ℓ + 130000)
      (KSuppNF.appLiftC (Ra := fun _ _ => True) (KSuppNF.true_post _)
        (hStage.conseq (fun _ _ => trivial) fun _ _ _ h => h) fun _ _ _ _ _ h => h)
      (KSuppNF.bind (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
          SessCl5 j.2.2.1 ∧ ∀ v, j.1 = some v → v.2.1.length ≤ 2 * ℓ + 130000)
        (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), hp => ⟨hp.1.2, hp.2⟩)
        (finishHaltedSendBody_cl5 hWin q fun | .cons _ _, hp => hp.2)))

theorem haltedDrTrStep_gs_cl5 {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q qep : ℕ) {Γ : List AT}
    {Pre : Env Γ → Prop} (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (trArg : Expr KO Γ (.prod .bool (.prod PlainT (.opt BV512))))
    (hgs : KESA Pre gsE (fun _ g => GsWFW k g)) (hsh : KESA Pre shE (fun _ sh => SessCl5 sh)) :
    KSA Pre ((haltedDrStepOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).trArmC KI rfl q qep gsE shE trArg)
      (fun _ y => GsWFW (k + 1) y.2.1 ∧ SessCl5 y.2.2) := by
  refine KSuppNF.and ?_ (haltedSendArm_cl5 hWin q gsE shE trArg _ _
    (drTrSendStage_wire (fun P e => drSend_wire hWin (cap := cap) (P := P) e) q (2 + 1) qep) hsh)
  refine haltedSendArm_ghost q gsE shE trArg _ rfl (fun | .cons _ _ => rfl) _ ?_ hgs
  unfold drTrSendStageC
  refine ksIteT ksRetNone (ksBindT (KSuppNF.caseOpt (epMgmt_gsWFW k qep) ksRetNone ?_))
  exact drSendStage_tail_ghost (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin)
    (A := KA) (Γ := [e2eCoinsBadT ℓ, e2eTrInTy ℓ]) hk q (2 + 1) (fun | .cons _ _, hp => hp.2 _ rfl)
    (.pair .v0 (.pair (.fst (.snd .v2)) (.pair (.fst (.snd (.snd .v2))) (.fst .v1))))
    rfl (fun | .cons _ _, _ => rfl) (.fst (.snd .v4))
    (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
      (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
    (.fst (.snd (.snd .v4))) (.bool false) (.fst .v3) (qFree_lift_noOp _ rfl)

theorem haltedDrChStep_gs_cl5 {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q qep : ℕ) {Γ : List AT}
    {Pre : Env Γ → Prop} (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (chArg : Expr KO Γ (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512)))))
    (hgs : KESA Pre gsE (fun _ g => GsWFW k g)) (hsh : KESA Pre shE (fun _ sh => SessCl5 sh)) :
    KSA Pre ((haltedDrStepOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).chArmC KI rfl q qep gsE shE chArg)
      (fun _ y => GsWFW (k + 1) y.2.1 ∧ SessCl5 y.2.2) := by
  refine KSuppNF.and ?_ (haltedSendArm_cl5 hWin q gsE shE chArg _ _
    (drChSendStage_wire (fun P e => drSend_wire hWin (cap := cap) (P := P) e) q (2 + 1) qep) hsh)
  refine haltedSendArm_ghost q gsE shE chArg _ rfl (fun | .cons _ _ => rfl) _ ?_ hgs
  unfold drChSendStageC
  refine ksIteT ksRetNone (ksBindT (KSuppNF.caseOpt (epMgmt_gsWFW k qep) ksRetNone (ksIteT ksRetNone ?_)))
  exact drSendStage_tail_ghost (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin)
    (A := KA) (Γ := [e2eCoinsBadT ℓ, e2eChInTy ℓ]) hk q (2 + 1) (fun | .cons _ _, hp => hp.2 _ rfl)
    (.pair .v0 (.pair (.fst (.snd .v2)) (.pair (.ite (e2eGsB (.fst .v2))
      (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2)))) (.fst .v1))))
    rfl (fun | .cons _ _, _ => rfl) (.fst (.snd .v4))
    (.pair (.fst (.snd .v4)) (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4)))
      (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1))))
    (.ite (e2eGsB (.fst .v4)) (.fst (.snd (.snd (.snd .v4)))) (.fst (.snd (.snd .v4))))
    (.bool true) (.fst .v3) (qFree_lift_noOp _ rfl)

private theorem initV1BraidSt_len (isAlice : Bool) {Γ : List AT} (P : Env Γ → Prop)
    (pqrKeyE : Expr KO Γ BV256) :
    KESA P (initV1BraidStE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) isAlice pqrKeyE)
      (fun _ v => v.length ≤ 2 ^ 17) := by
  unfold initV1BraidStE
  exact KESuppNF.caseOpt (Re := fun _ (o : Option (Option (B (ℓ := ℓ) (Pt := Pt) 32).denote)) =>
      ∀ v₁, o = some (some v₁) → 9 * v₁.length + 1 ≤ 2 ^ 20)
    (KESuppNF.snd (KESuppNF.tabledOp_ans hWin _ rfl _ (by exact trivial) (KESuppNF.true_post _)
      fun _ _ _ _ y hy v₁ hv => by obtain ⟨_, _⟩ := y; dsimp only at hv; subst hv; exact bytes_len_le_of_sat (s₁ := 2 ^ 20 + 2) v₁ (hy rfl).2.2))
    (KESuppNF.of_qFree rfl fun _ _ => Nat.zero_le _)
    (KESuppNF.of_qFree rfl fun | .cons none _, _ => Nat.zero_le _ | .cons (some v) _, ⟨_, hv⟩ => v1_len_le_of_cap20 (hv v rfl))

private theorem initKemFailSessionTrack_shTrackWF {Γ : List AT} (P : Env Γ → Prop) (pqrKeyE : Expr KO Γ BV256) :
    KESA P (initKemFailSessionTrackE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) pqrKeyE)
      (fun _ sh => ShTrackWF ℓ sh) := by
  unfold initKemFailSessionTrackE initKemFailTrackE
  exact KESuppNF.pair (Rb := fun _ l => l = [])
    (KESuppNF.letE (Ra := fun _ _ => True) (KESuppNF.true_post _)
      (kePairR (kePairR (kePairL (kePairAnd (initV1BraidSt_len hWin true _ _) (initV1BraidSt_len hWin false _ _))))))
    (KESuppNF.of_qFree rfl fun _ _ => rfl)
    fun _ _ _ _ hx hy => by subst hy; exact ⟨hx, fun _ he => nomatch he⟩
end AnsPredArms

theorem trackE_shTrackWF {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (b : QueryBudget) (qSt : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))) (P : Env (trkCtx S ℓ Pt Γ') → Prop)
    (hSess : ∀ act po top ρ, P (.cons act (.cons po (.cons top ρ))) → ∀ sh ∈ top.1.2, ShTrackWF ℓ sh) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      P (trackE (S := S) (MP := MP) Γ' b qSt) (fun _ sh => ShTrackWF ℓ sh) := by
  unfold trackE
  exact KESuppNF.caseOpt (Re := fun _ o => ∀ sh, o = some sh → ShTrackWF ℓ sh)
    (KESuppNF.of_qFree rfl fun
      | .cons act (.cons po (.cons top ρ)), hP, sh, hsh =>
        hSess act po top ρ hP sh (atomicListGetOptE_eval_mem _ _ _ _ hsh))
    (initKemFailSessionTrack_shTrackWF (S := S) (MP := MP) (cap := cap) hWin _ _)
    (KESuppNF.of_qFree rfl fun | .cons sh _, ⟨_, h⟩ => h sh rfl)
end DrProofs

end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem

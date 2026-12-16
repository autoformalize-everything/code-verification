/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PrefixHeadroom`, `prefixReachShp`, etc. in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
-- proof-setup: allow-public-import (`MPrimGuardOn`, `PSuppNF`, `PrefixStateSem`, `KindGsInv`, `lowerPrefixC`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
-- proof-setup: allow-public-import (`compFitsW` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Spec
-- proof-setup: allow-public-import (`sEnc` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
-- proof-setup: allow-public-import (`gsShpK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp
-- proof-setup: allow-public-import (`prefixQTot` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.LocalSessionStep
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindArms
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindH7Asm
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Local DR Session Step Word-Fit & Walker Shape for `#67` (`HaltedPrefixReachSOKDDr`, Track A)

Supplies the local halted DR session step (`haltedStepLocalSmGenC`) for Track A (0 `maxHeartbeats`):
1. Query-free `compFitsW` transfer across `SameOpComp` (`lowerKindC` → `lowerPrefixOpC`).
2. Tight unconditional `compFitsW` (`haltedStepLocalSmGenC_prefix_compFitsW_tight`, `four_qTot_add_five_le_144`).
3. Tight walker shape preservation (`GsTight`, `haltedStepLocalSmGenC_prefixReachShp_tight`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDDr

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWordWindow ShortAnsAt)
open _root_.MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open _root_.SignalPqxdh (QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.SM (posTy)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetByKindN bhE2ECostBudgetMin
  bhE2ECostBudgetSplit)
open CryptoVerification.E2E.Abstract (sessionAnsSlack sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.Costed renaming B → e2eB, BV512 → e2eBV512, GhostStT → e2eGhostStT,
  PlainT → e2ePlainT, hdrT → e2eHdrT, sidT → e2eSidT
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicE2EOps atomicSig e2eKeyIndTargetIface
  e2eSessionTargetIface foldML iterM)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drDlArmC drIjArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eAfterCorrAllowedE
  e2eDeleteE e2eEpMgmtE e2eGsChall e2eGsComp e2eGsCorrs e2eGsLeaks e2eGsMk e2eGsSetWin e2eGsTrans
  e2eGsTy e2eLeakE e2eRecordE)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (e2eInstMetaTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListSetE emptyTargetE2EIface
  liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC mkHaltedDrStepOps)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC appLiftE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (chArgAtomicTy finishLocalSmE2EE
  finishLocalSmInTy prepLocalSmE2EE prepLocalSmInTy trArgAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted dlCoreUnlifted
  dummyR1E dummyR2E dummyR3E dummySmQE e2eDlArgT e2eR1T e2eR2T e2eR3T e2eTTop gsAtomicTy
  haltedDrCrArmC haltedDrDlArmC haltedDrIjArmC haltedDrRecvTailC ijCoreUnlifted runLiftedCrCore
  runLiftedDlCore runLiftedIjCore smRecvTailTy wk5Ren wk6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC
  haltedDrTrArmC sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drTrSendStageC
  e2eChInTy e2eTrInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (honestWireEntryT sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget
  onlineClampedBudget_q_total_le)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftExpr liftTy
  liftVal liftVar renComp wk1Expr_eval)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred e2eOpGuardCap)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindArms (chArmKCOK17 crArmBudget17
  ijArmBudget17 recvTailBudget sendArmHandleBudget spqrQryOK_negInit_xq17_sharp trArmKCOK_17_cap17)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (GsTransWF KindGsInv
  RecvTailCtLe stepQepC tag_recvTailCtLe_of_prep_inr)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (GsWFW ShTrackWF
  appLiftPrep_inr_mem get_wk6Ren)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindH7Asm (SmQCtLe dlArmBudget17
  getOpt_keok initTrackZero_keok keok_finRetE negInitBudget17 prepB prepLocalSm_gen_keok qenc_idx_le
  recvTailKCOK_xq17 recvTail_ctLe_of_qenc smQCtLe_of_qenc trackK)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (ArmShpIn KemTailShp
  SessArmOK StepShpPre appLiftPrep_inr_meta_mem armShpIn_of_stepArmPre atomicListSetE_sub chArmShp
  finishHaltedSendBody_shShp finish_eval_facts gsShpK kemOnDeliverPost_tailShp kemTailShp_mono
  prepLocalSmE2EE_eval_inl_st recvTailShp_full sat_kindSessHShp_of_tail_and_wf
  sat_kindSessHShp_succ trArmShp trackE_shp trackE_shp_step)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF KSuppNF kSupp_of_nf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC pureifyComp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK compKindQueryCode17
  ghostSnapWFW_mono kindSessHShp kindSessHShp_le kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO StepArmPre armCtx finRetE
  inlRetE nInstOf prepE stOps stepArmPre_cons stepCtx stepGenC_KSuppNF_of_arms stepOutT tagE topE
  topT trackE trkCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (prefixQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (compFitsW_compUnInl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp (PrefixHeadroom)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (PSuppNF lowerPrefixOpC
  prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixStateSem
  prefixDrvWalkShp prefixDrvWalkShp_le prefixReachShp prefixReachShp_le prefixSessHWalkShp
  prefixSessHWalkShp_le prefixUniformShp prefixUniformShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (MPrimGuardOn SameKeySessNoQ
  SameOpComp gsupp_sameOpComp_subset haltedStepLocalSm_prefixSmSem kindOpIface liftVal_unliftVal
  pSuppNF_of_kSuppNF_sameKeySessNoQ sameKeySessNoQ_haltedStepLocalSmGenC
  sameOpComp_lower_of_sameKeySessNoQ unliftVal)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixLiftIface)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl compFitsW_inlR_iff
  mem_gsupp_bind_iff)

/-! ## §1. `compFitsW` Transfer Across `SameOpComp` (`lowerKindC` → `lowerPrefixOpC`) -/

section CompFitsWTransfer

private theorem shortAnsAt_sum_inl_iff {ιP ι₁ ι₂ : Type}
    {P : OracleSpec ιP} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec P.Domain] [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : P.Domain, P.Range q)]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
    [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    (C : ℕ) (pq : P.Domain) (r : P.Range pq) :
    ShortAnsAt (P + W₁) (fun _ => C) (.inl pq) r ↔ ShortAnsAt (P + W₂) (fun _ => C) (.inl pq) r :=
  Iff.rfl

private theorem mprimGuardOn_imp_compKindAnsPred {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    (o : (KO ℓ MP).Op)
    (hoK : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hoP : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true)
    (x : ((KO ℓ MP).dom o).denote)
    (yK : (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get hoK).raw).denote)
    (yP : (((modelRawTbl ℓ Pt (SessG ℓ) MP o).get hoP).raw).denote)
    (hy : HEq yK yP) (hAp : A (.inl (.inl ⟨o, hoP⟩)) x yP) :
    compKindAnsPred S ℓ Pt MP w hw0 capK (.inl (.inl ⟨o, hoK⟩)) x yK := by
  intro hnh; have hSp := hA o hoP x yP hAp hnh
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact nomatch hoK
  all_goals cases eq_of_heq hy; exact (shortAnsAt_sum_inl_iff (e2eOpGuardCap ℓ _) _ _).1 hSp

private theorem compFitsW_castComp_iff {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (A₀ : AnsPred I₀)
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (c : Comp O₀ I₀ Γ t₁) (ρ : Env Γ) :
    compFitsW w enc A₀ (castComp h c) ρ ↔ compFitsW w enc A₀ c ρ := by cases h; rfl

private theorem valFitsW_cast_eq {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (x : t₁.denote) :
    ValFitsW w enc t₂ (cast (congrArg Ty.denote h) x) ↔ ValFitsW w enc t₁ x := by cases h; rfl

private theorem gsupp_iterM_sameOpComp_subset {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {bK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) (t :: Γ) t}
    {bP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) (t :: Γ) t}
    (hb : SameOpComp bK bP) (ρ : Env Γ) :
    ∀ (j : ℕ) (a : t.denote),
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (iterM (fun x => wireEval bP (.cons x ρ)) j a) ⊆
      gsupp (kindOpIface S ℓ Pt MP w hw0) (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK))
        (iterM (fun x => wireEval bK (.cons x ρ)) j a)
  | 0, _, _, hv => by simpa [iterM, gsupp] using hv
  | j + 1, a, v, hv => by
      rw [iterM_succ_right, mem_gsupp_bind_iff] at hv ⊢
      obtain ⟨x, hx, hv'⟩ := hv
      exact ⟨x, gsupp_iterM_sameOpComp_subset capK hA hb ρ j a hx,
        gsupp_sameOpComp_subset capK hA hb (.cons x ρ) hv'⟩

private theorem gsupp_foldML_sameOpComp_subset {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {fK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) (a :: b :: Γ) b}
    {fP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) (a :: b :: Γ) b}
    (hf : SameOpComp fK fP) (ρ : Env Γ) :
    ∀ (xs : List a.denote) (z : b.denote),
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (foldML (fun x acc => wireEval fP (.cons x (.cons acc ρ))) z xs) ⊆
      gsupp (kindOpIface S ℓ Pt MP w hw0) (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK))
        (foldML (fun x acc => wireEval fK (.cons x (.cons acc ρ))) z xs)
  | [], _, _, hv => by simpa [foldML, gsupp] using hv
  | x :: xs, z, v, hv => by
      dsimp only [foldML] at hv ⊢; rw [mem_gsupp_bind_iff] at hv ⊢
      obtain ⟨acc', hacc', hv'⟩ := hv
      exact ⟨acc', gsupp_sameOpComp_subset capK hA hf (.cons x (.cons z ρ)) hacc',
        gsupp_foldML_sameOpComp_subset capK hA hf ρ xs acc' hv'⟩

private theorem compFitsW_sameOpComp {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) Γ t}
    {cP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) Γ t}
    (h : SameOpComp cK cP) (ρ : Env Γ)
    (hf : compFitsW w (@sEnc (atomicSig ℓ Pt) _)
      (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK)) cK ρ) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A) cP ρ := by
  induction h with
  | ret _ | sample _ _ => exact hf
  | query_op o hoK hoP hK hP e =>
      have hf' := (compFitsW_castComp_iff (I₀ := kindOpIface S ℓ Pt MP w hw0) w _ _ hK
        (Comp.query (I := kindOpIface S ℓ Pt MP w hw0) (.inl ⟨o, hoK⟩) e) ρ).1 hf
      refine (compFitsW_castComp_iff (I₀ := prefixOpIface ℓ Pt MP w hw0) w _ _ hP
        (Comp.query (I := prefixOpIface ℓ Pt MP w hw0) (.inl ⟨o, hoP⟩) e) ρ).2
        ⟨hf'.1, fun yP hyP => ?_⟩
      have hEqRaw : ((modelRawTbl ℓ Pt (SessG ℓ) MP o).get hoP).raw =
          ((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get hoK).raw := hP.trans hK.symm
      let yK : (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get hoK).raw).denote :=
        cast (congrArg Ty.denote hEqRaw) yP
      have hvK := hf'.2 yK (mprimGuardOn_imp_compKindAnsPred capK hA o hoK hoP (e.eval ρ) yK yP
        (cast_heq _ yP) hyP)
      change ValFitsW w (@sEnc (atomicSig ℓ Pt) _) _ yP
      rw [← show cast (congrArg Ty.denote hEqRaw.symm) yK = yP from cast_cast _ _ _]
      exact (valFitsW_cast_eq w (@sEnc (atomicSig ℓ Pt) _) hEqRaw.symm yK).2 hvK
  | bind h1 _ ih1 ih2 =>
      refine ⟨ih1 ρ hf.1, fun x hx => ?_⟩
      have hxK := gsupp_sameOpComp_subset capK hA h1 ρ hx
      exact ⟨(hf.2 x hxK).1, ih2 (.cons x ρ) (hf.2 x hxK).2⟩
  | ite b _ _ ih1 ih2 =>
      refine ⟨hf.1, ?_⟩; dsimp only [compFitsW] at hf ⊢
      cases hb : b.eval ρ
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hf ⊢; exact ih2 ρ hf.2
      · simp only [hb, ↓reduceIte] at hf ⊢; exact ih1 ρ hf.2
  | caseOpt e _ _ ih1 ih2 =>
      refine ⟨hf.1, ?_⟩; dsimp only [compFitsW] at hf ⊢
      cases he : e.eval ρ with
      | none => simpa only [he] using ih1 ρ (by simpa only [he] using hf.2)
      | some x => simpa only [he] using ih2 (.cons x ρ) (by simpa only [he] using hf.2)
  | caseSum e _ _ ih1 ih2 =>
      refine ⟨hf.1, ?_⟩; dsimp only [compFitsW] at hf ⊢
      cases he : e.eval ρ with
      | inl x => simpa only [he] using ih1 (.cons x ρ) (by simpa only [he] using hf.2)
      | inr y => simpa only [he] using ih2 (.cons y ρ) (by simpa only [he] using hf.2)
  | iter n e hb ih =>
      refine ⟨hf.1, hf.2.1, fun j hj a ha => ?_⟩
      have haK := gsupp_iterM_sameOpComp_subset capK hA hb ρ j (e.eval ρ) ha
      exact ⟨(hf.2.2 j hj a haK).1, ih (.cons a ρ) (hf.2.2 j hj a haK).2⟩
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      exact ⟨hf.1, hf.2.1, fun x hx => ih (.cons x ρ) (hf.2.2 x hx)⟩
  | consumeFirstM _ _ _ _ ih =>
      exact ⟨hf.1, hf.2.1, fun x hx => ⟨ih (.cons x ρ) (hf.2.2 x hx).1, (hf.2.2 x hx).2⟩⟩
  | foldM _ l z hfsub ih =>
      refine ⟨hf.1, hf.2.1, hf.2.2.1, fun j hj x hx acc hacc => ?_⟩
      have haccK := gsupp_foldML_sameOpComp_subset capK hA hfsub ρ ((l.eval ρ).take j) (z.eval ρ) hacc
      exact ⟨(hf.2.2.2 j hj x hx acc haccK).1, ih (.cons x (.cons acc ρ)) (hf.2.2.2 j hj x hx acc haccK).2⟩

private theorem compFitsW_lowerPrefixOpC_of_lowerKindC {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {cP : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    (hSame : SameKeySessNoQ cK cP) (ρ : Env Γ)
    (hf : compFitsW w (@sEnc (atomicSig ℓ Pt) _)
      (compKindAnsPred S ℓ Pt MP w hw0 capK) (lowerKindC S ℓ MP w hw0 cK) ρ) :
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A) (lowerPrefixOpC ℓ Pt MP w hw0 cP) ρ := by
  dsimp only [lowerKindC, pureifyComp] at hf
  rw [compFitsW_compUnInl, compFitsW_compUnInl, compFitsW_inlR_iff] at hf
  exact compFitsW_sameOpComp capK hA (sameOpComp_lower_of_sameKeySessNoQ hSame) ρ hf

end CompFitsWTransfer

/-! ## §2. Tight `compFitsW` & Arithmetic Headroom for `haltedStepLocalSmGenC` -/

section StepCompFitsW

private theorem pow2_div_succ_mono : ∀ d : ℕ, d ≤ 192 → 193 * 2 ^ (192 - d) ≤ (193 - d) * 2 ^ 192
  | 0, _ => le_rfl
  | d + 1, hd => by
      have ih := pow2_div_succ_mono d (Nat.le_of_succ_le hd)
      have hpow : 2 ^ (192 - d) = 2 * 2 ^ (192 - (d + 1)) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow] at ih
      have h2 : 193 - d ≤ 2 * (193 - (d + 1)) := by omega
      have := ih.trans (Nat.mul_le_mul_right (2 ^ 192) h2); omega

private theorem headroom_mul193 {M K s w : ℕ} (hw192 : w ≤ 192)
    (hlt : (2 * (M + K) + s + 1) * (w + 1) < 2 ^ w) : 193 * (2 * (M + K)) < 2 ^ 192 := by
  have h1 : 193 * 2 ^ w ≤ (w + 1) * 2 ^ 192 := by
    have := pow2_div_succ_mono (192 - w) (Nat.sub_le _ _)
    rwa [show 192 - (192 - w) = w by omega, show 193 - (192 - w) = w + 1 by omega] at this
  have h2 : (193 * (2 * (M + K))) * (w + 1) < (2 ^ 192) * (w + 1) := by
    have := Nat.mul_lt_mul_of_pos_left hlt (by decide : 0 < 193)
    have hle : (193 * (2 * (M + K))) * (w + 1) ≤ 193 * ((2 * (M + K) + s + 1) * (w + 1)) := by
      have h' : 2 * (M + K) ≤ 2 * (M + K) + s + 1 := by omega
      calc (193 * (2 * (M + K))) * (w + 1)
          = 193 * (2 * (M + K) * (w + 1)) := by rw [Nat.mul_assoc]
        _ ≤ 193 * ((2 * (M + K) + s + 1) * (w + 1)) :=
            Nat.mul_le_mul_left 193 (Nat.mul_le_mul_right (w + 1) h')
    calc (193 * (2 * (M + K))) * (w + 1) < 193 * 2 ^ w := lt_of_le_of_lt hle this
      _ ≤ (w + 1) * 2 ^ 192 := h1
      _ = 2 ^ 192 * (w + 1) := Nat.mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_right h2

/-- **Unconditional `4 * qTot + 5 ≤ 2 ^ 144`** from `PrefixHeadroom` across `64 ≤ w ≤ 192`. -/
theorem four_qTot_add_five_le_144 {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt) :
    4 * prefixQTot b qStart qs + 5 ≤ 2 ^ 144 := by
  unfold prefixQTot
  set qDR := ∑ i ∈ Finset.range qStart, qs i
  set Q := b.q_total + qStart + qDR + 1
  set M := modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n)
  set K := modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)
  have h193 : 193 * (2 * (M + K)) < 2 ^ 192 := headroom_mul193 H.hw192 H.hW_lt
  suffices hQ : Q < 2 ^ 142 by
    have : 2 ^ 144 = 4 * 2 ^ 142 := by norm_num
    omega
  have hN28 : 2 ^ 28 ≤ sessionIOBound ℓ qep n + 1 := by
    simp only [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]; omega
  have hQN : Q * 2 ^ 28 ≤ Q * (sessionIOBound ℓ qep n + 1) := Nat.mul_le_mul_left _ hN28
  have hmfj : _root_.CryptoGames.LibsignalSession.maxForwardJumps = 25000 := rfl
  have h25k : ∀ a, 25001 ≤ a + _root_.CryptoGames.LibsignalSession.maxForwardJumps + ℓ + 1 :=
    fun a => by rw [hmfj]; omega
  have hM0 : 2 ^ 16 * bhE2ECostBudgetMin S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ +
      1024 * (Q * (sessionIOBound ℓ qep n + 1)) ≤ M := by
    simp only [M, modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0, Q, qDR]
    exact Nat.le_add_right _ _
  have hK0 : 2 ^ 16 * bhE2ECostBudgetByKindN S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ +
      1024 * (Q * (sessionIOBound ℓ qep n + 1)) ≤ K := by
    simp only [K, modelRAMTimeByKind, ramTime, ramTimeK, ramQueryIOK, ramTime0, Q, qDR]
    exact Nat.le_add_right _ _
  have hFinish : Q * 2 ^ 50 ≤ 193 * (2 * (M + K)) → Q < 2 ^ 142 := fun h => by
    have hlt : Q * 2 ^ 50 < 2 ^ 142 * 2 ^ 50 := by
      have hpow : 2 ^ 142 * 2 ^ 50 = (2 : ℕ) ^ 192 := by norm_num
      rw [hpow]; exact lt_of_le_of_lt h h193
    exact Nat.lt_of_mul_lt_mul_right hlt
  rcases le_total
      (bhE2ECostBudget S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ)
      (bhE2ECostBudgetSplit S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ)
      with hMin | hMin
  · have hM : 2 ^ 16 * bhE2ECostBudget S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ +
        1024 * (Q * (sessionIOBound ℓ qep n + 1)) ≤ M := by
      simpa only [bhE2ECostBudgetMin, Nat.min_eq_left hMin] using hM0
    have hC1 : 2 ^ 10 * Q * 25001 ≤
        bhE2ECostBudget S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ := by
      simp only [bhE2ECostBudget, Q]
      exact le_trans (Nat.mul_le_mul_left _ (h25k _)) (Nat.le_add_right _ _)
    have hC2 : 2 ^ 10 * Q * b.q_total ≤
        bhE2ECostBudget S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ := by
      simp only [bhE2ECostBudget, Q]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
    rcases le_or_gt (10 ^ 10) b.q_total with hBig | hSmall
    · refine hFinish ?_
      have hQB : Q * 10 ^ 10 ≤ Q * b.q_total := Nat.mul_le_mul_left _ hBig
      have h10 : (2 : ℕ) ^ 10 = 1024 := by norm_num
      have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
      have h26 : (2 : ℕ) ^ 26 = 65536 * 1024 := by norm_num
      have hMC : 2 ^ 26 * (Q * 10 ^ 10) ≤ M := by
        have h1 := Nat.mul_le_mul_left 1024 hQB
        rw [h10] at hC2; rw [h16] at hM; rw [h26]; linarith
      have hcoef : 2 ^ 50 ≤ 193 * (2 * (2 ^ 26 * 10 ^ 10)) := by norm_num
      calc Q * 2 ^ 50 ≤ Q * (193 * (2 * (2 ^ 26 * 10 ^ 10))) := Nat.mul_le_mul_left Q hcoef
        _ = 193 * (2 * (2 ^ 26 * (Q * 10 ^ 10))) := by ring
        _ ≤ 193 * (2 * (M + K)) := Nat.mul_le_mul_left 193 (Nat.mul_le_mul_left 2 (Nat.le_add_right_of_le hMC))
    · set Qon := min b.q_on b.q_total + qStart + qDR
      have hCk : 2 ^ 10 * (Qon + 1) * 25001 ≤
          bhE2ECostBudgetByKindN S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ := by
        unfold bhE2ECostBudgetByKindN; dsimp only [Qon]
        exact le_trans (le_trans (Nat.mul_le_mul_left _ (h25k _)) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
      by_cases hQsm : Q ≤ 2 * 10 ^ 10
      · exact lt_of_le_of_lt hQsm (by norm_num)
      · refine hFinish ?_
        have hQonGe : Q ≤ 2 * (Qon + 1) := by omega
        have h2MK : 2 ^ 26 * 25001 * (3 * Q) + 2 ^ 39 * (2 * Q) ≤ 2 * (M + K) := by
          have h1 := Nat.mul_le_mul_left (2 ^ 16) hC1
          have h2 := Nat.mul_le_mul_left (2 ^ 16) hCk
          have : (2 : ℕ) ^ 39 = 2048 * 2 ^ 28 := by norm_num
          have : (2 : ℕ) ^ 26 = 2 ^ 16 * 2 ^ 10 := by norm_num
          linarith
        have hcoef : 2 ^ 50 ≤ 193 * (2 ^ 26 * 25001 * 3 + 2 ^ 39 * 2) := by norm_num
        calc Q * 2 ^ 50 ≤ Q * (193 * (2 ^ 26 * 25001 * 3 + 2 ^ 39 * 2)) := Nat.mul_le_mul_left Q hcoef
          _ = 193 * (2 ^ 26 * 25001 * (3 * Q) + 2 ^ 39 * (2 * Q)) := by ring
          _ ≤ 193 * (2 * (M + K)) := Nat.mul_le_mul_left 193 h2MK
  · have hM : 2 ^ 16 * bhE2ECostBudgetSplit S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ +
        1024 * (Q * (sessionIOBound ℓ qep n + 1)) ≤ M := by
      simpa only [bhE2ECostBudgetMin, Nat.min_eq_right hMin] using hM0
    have hC1 : 2 ^ 11 * Q * 25001 ≤
        bhE2ECostBudgetSplit S b qStart qDR (Finset.sup (Finset.range qStart) qs) qep ℓ := by
      simp only [bhE2ECostBudgetSplit, Q]
      exact le_trans (Nat.mul_le_mul_left _ (h25k _)) (Nat.le_add_right _ _)
    refine hFinish ?_
    have hMK : 2 ^ 27 * 25001 * Q + 2 ^ 39 * Q ≤ M + K := by
      have h1 := Nat.mul_le_mul_left (2 ^ 16) hC1
      have : (2 : ℕ) ^ 39 = 2048 * 2 ^ 28 := by norm_num
      have : (2 : ℕ) ^ 27 = 2 ^ 16 * 2 ^ 11 := by norm_num
      linarith
    have hcoef : 2 ^ 50 ≤ 193 * (2 * (2 ^ 27 * 25001 + 2 ^ 39)) := by norm_num
    calc Q * 2 ^ 50 ≤ Q * (193 * (2 * (2 ^ 27 * 25001 + 2 ^ 39))) := Nat.mul_le_mul_left Q hcoef
      _ = 193 * (2 * (2 ^ 27 * 25001 * Q + 2 ^ 39 * Q)) := by ring
      _ ≤ 193 * (2 * (M + K)) := Nat.mul_le_mul_left 193 (Nat.mul_le_mul_left 2 hMK)

private theorem prefixUniformShp_eq_kindUniformShp {S₀ : Sig} (wC bC lC nC : ℕ) :
    ∀ t : Ty S₀, prefixUniformShp wC bC lC nC t = kindUniformShp wC bC lC nC t
  | .unit | .bool | .nat | .base _ => rfl
  | .prod a b | .sum a b =>
      Prod.ext (prefixUniformShp_eq_kindUniformShp wC bC lC nC a)
        (prefixUniformShp_eq_kindUniformShp wC bC lC nC b)
  | .opt a | .tbl a => prefixUniformShp_eq_kindUniformShp wC bC lC nC a
  | .list a => Prod.ext rfl (prefixUniformShp_eq_kindUniformShp wC bC lC nC a)

private theorem prefixSessHWalkShp_eq_kindSessHShp (ℓ u : ℕ) {Pt : Type} :
    prefixSessHWalkShp (Pt := Pt) ℓ u = kindSessHShp (Pt := Pt) ℓ (2 * u) :=
  Prod.ext (prefixUniformShp_eq_kindUniformShp _ _ _ _ _) rfl

/-- Tighter per-instance ghost-state shape invariant (`gsShpK ℓ Pt (2 * u)` on every live `gs`),
allowing `k := 2 * u` (where `2 * u + 1 ≤ 4 * qTot + 5 ≤ 2 ^ 144` holds unconditionally for all
`64 ≤ w ≤ 192`). -/
@[expose] def GsTight (S : Setup) (ℓ u : ℕ) {Pt : Type} [BitCodec Pt]
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  ∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
    Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (2 * u)) gs

theorem gsShpK_le (ℓ : ℕ) (Pt : Type) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    Shp.Le (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k₁) (gsShpK ℓ Pt k₂) := by
  unfold gsShpK
  rw [← prefixUniformShp_eq_kindUniformShp, ← prefixUniformShp_eq_kindUniformShp]
  exact prefixUniformShp_le le_rfl le_rfl hk (by omega) _

theorem gsTight_mono {S : Setup} {ℓ u₁ u₂ : ℕ} {Pt : Type} [BitCodec Pt] (hu : u₁ ≤ u₂)
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : GsTight S ℓ u₁ s) : GsTight S ℓ u₂ s :=
  fun d hd gs hg => sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (by omega)) (h d hd gs hg)

private theorem stepShpPre_of_prefixReach {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart u : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) s)
    (hSem : PrefixStateSem S ℓ b qStart u s) (hGsK : GsTight S ℓ u s) :
    StepShpPre S ℓ Pt (2 * u) s := by
  obtain ⟨-, hgs, -, hsh⟩ := hSem
  refine ⟨fun d hd gs hg => ⟨hGsK d hd gs hg,
      ⟨ghostSnapWFW_mono (by omega) (hgs d hd gs hg).1,
       ghostSnapWFW_mono (by omega) (hgs d hd gs hg).2⟩⟩,
    fun sh h => ⟨?_, hsh sh h⟩⟩
  have hsh0 := hShp.2.2 sh h; dsimp only [prefixReachShp] at hsh0
  rwa [prefixSessHWalkShp_eq_kindSessHShp] at hsh0

private theorem env_get_zero_a {ℓ : ℕ} {Pt : Type} {a : Ty (atomicSig ℓ Pt)}
    {Δ : List (Ty (atomicSig ℓ Pt))} (x : a.denote) (ρ : Env Δ) :
    (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ_a {ℓ : ℕ} {Pt : Type} {a b : Ty (atomicSig ℓ Pt)}
    {Δ : List (Ty (atomicSig ℓ Pt))} (x : a.denote) (ρ : Env Δ) (v : Var Δ b) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

private def isNoListTy {ℓ : ℕ} {Pt : Type} : Ty (atomicSig ℓ Pt) → Bool
  | .base _ | .unit | .bool | .nat => true
  | .list _ => false
  | .opt t | .tbl t => isNoListTy t
  | .prod t u | .sum t u => isNoListTy t && isNoListTy u

private theorem prefixUniformShp_noList_eq {ℓ wC bC l₁ l₂ nC : ℕ} {Pt : Type} :
    ∀ (t : Ty (atomicSig ℓ Pt)), isNoListTy t = true →
      prefixUniformShp wC bC l₁ nC t = prefixUniformShp wC bC l₂ nC t
  | .base _, _ | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt t, h | .tbl t, h => prefixUniformShp_noList_eq t h
  | .prod t u, h | .sum t u, h =>
      Prod.ext (prefixUniformShp_noList_eq t (Bool.and_eq_true_iff.1 h).1)
        (prefixUniformShp_noList_eq u (Bool.and_eq_true_iff.1 h).2)
  | .list _, h => Bool.noConfusion h

private theorem drvWalk_inst_sat_sid_hdr {S : Setup} {ℓ nIO u : ℕ} {Pt : Type} [BitCodec Pt]
    {σ : (drvTy S ℓ Pt).denote} (hσ : Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (prefixDrvWalkShp S ℓ nIO u) σ) :
    (∀ pe ∈ σ.1.1, Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pe.2) ∧
    ∀ d ∈ σ.2.2.2.1,
      Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (e2eSidT S)) (kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _) d.1 ∧
      Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) e2eHdrT) (kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _) d.2.1 := by
  have hEq : ∀ (t : Ty (atomicSig ℓ Pt)), isNoListTy t = true →
      prefixUniformShp 500 (2 ^ 17) (2 * u) (2 ^ 32) t = kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) t :=
    fun t ht => (prefixUniformShp_noList_eq t ht).trans (prefixUniformShp_eq_kindUniformShp _ _ _ _ t)
  refine ⟨fun pe hpe => (hσ.1.1.2 pe hpe).2, fun d hd => ?_⟩
  have hdSat := hσ.2.2.2.1.2 d hd
  rw [← hEq _ rfl, ← hEq _ rfl]; exact ⟨hdSat.1, hdSat.2.1⟩

/-- **Unconditional tight `compFitsW` for `haltedStepLocalSmGenC`** (`k := 2 * u`, ZERO extra
numeric hypotheses across `64 ≤ w ≤ 192`, consuming `GsTight S ℓ u`). -/
theorem haltedStepLocalSmGenC_prefix_compFitsW_tight {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hA : MPrimGuardOn A)
    {u : ℕ} (hu : u ≤ 2 * prefixQTot b qStart qs + 2)
    {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ : Env (stepCtx S ℓ Pt Γ'))
    (hEnv : EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) ρ)
    (hShp : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ (sessionIOBound ℓ qep n) u) (ρ.get (.succ .zero)))
    (hSem : PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)))
    (hGs : KindGsInv S ℓ (ρ.get (.succ .zero))) (hTight : GsTight S ℓ u (ρ.get (.succ .zero)))
    (hQ : ∃ t : (BhG S ℓ).Domain,
      (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n ∧
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρ.get .zero)) :
    let qInst := Finset.sup (Finset.range qStart) qs
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) (AnsPred.inl A)
      (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
        (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
          (onlineClampedBudget b) qStart qInst qep (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0)))
      ρ := by
  intro qInst
  let _ : DecidableEq Pt := Classical.decEq Pt
  let k := 2 * u
  let qc := compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
  let Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop := fun _ _ => True
  let nIO := sessionIOBound ℓ qep n
  have hk1 : k + 1 ≤ 2 ^ 144 := by have := four_qTot_add_five_le_144 H; omega
  have hS : SetupFits32 S := ⟨H.hS_id, H.hS_recv, H.hS_opk, H.hS_noopk, H.hS_sopk, H.hS_snoopk⟩
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (H.hPt512 p).trans (by decide)
  have hFqOn : Fits w (onlineClampedBudget b).q_total :=
    H.fits_linear (by have := onlineClampedBudget_q_total_le b; omega)
  have hFitIdx : ∀ idx : ℕ, idx ≤ 2 ^ (w - 2) →
      Fits w (nInstOf S (onlineClampedBudget b) qStart + 1 + idx) := fun idx hidx => by
    have hK : nInstOf S (onlineClampedBudget b) qStart ≤ qStart := Nat.min_le_left _ _
    have h4 : 2 ^ w = 2 ^ (w - 2) * 4 := by
      have := hWin.1; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have hF' : 2 ^ 39 * (qStart + 2) < 2 ^ (w - 2) * 4 := by
      rw [← h4]; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) H.hqTot_w
    unfold Fits; rw [h4]; generalize 2 ^ (w - 2) = a at hF' hidx ⊢; omega
  have hFqArm : Fits w (qInst + stepQepC qInst qep + k + 2 ^ 34) := H.fits_linear (by
    have := H.hqInst_le; have : stepQepC qInst qep ≤ qInst + 4 := Nat.min_le_right _ _
    have hu' : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2 := hu; omega)
  have hFw : Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23)) := by
    have h1 := H.fits_opIo (io := nIO + 4 * ℓ + 2 ^ 23 - 1) (by have := H.hnIO_18; dsimp only [nIO]; omega)
    rwa [show (nIO + 4 * ℓ + 2 ^ 23 - 1) + 1 = nIO + 4 * ℓ + 2 ^ 23 by omega] at h1
  let PStep : Env (stepCtx S ℓ Pt Γ') → Prop := fun ρs =>
    Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) (ρs.get (.succ .zero)) ∧
    PrefixStateSem S ℓ b qStart u (ρs.get (.succ .zero)) ∧
    KindGsInv S ℓ (ρs.get (.succ .zero)) ∧ GsTight S ℓ u (ρs.get (.succ .zero)) ∧
    ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO ∧
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρs.get .zero)
  have hShpPre : ∀ ρs : Env (stepCtx S ℓ Pt Γ'), PStep ρs → StepShpPre S ℓ Pt k (envHd (envTl ρs)) :=
    fun ρs hp => by rcases ρs with _ | ⟨_, _ | ⟨_, _⟩⟩; exact stepShpPre_of_prefixReach hp.1 hp.2.1 hp.2.2.2.1
  have hTrA := trArmKCOK_17_cap17 S ℓ Pt MP w hWin hℓ hPt768
  have hChA := chArmKCOK17 S ℓ Pt MP w hWin (2 ^ 17) (by omega) (by decide) hPt768
  have hRtA := recvTailKCOK_xq17 S ℓ Pt MP w hWin (2 ^ 17) (by omega) le_rfl hPt768
  have hKCOK : ∃ B, KCOK S ℓ w (2 ^ 17) MP hWin qc Q_dom PStep
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
        (onlineClampedBudget b) qStart qInst qep (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))
      (fun _ _ => True) B := by
    let Bsend := sendArmHandleBudget ℓ qInst (stepQepC qInst qep)
    let Brecv := recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ qInst (stepQepC qInst qep) nIO
    let Barm := max Bsend Brecv
    let Bbody := (0 + (2 * negInitBudget17 + trackK)) + ((0 + (0 + Barm)) + 0)
    refine ⟨0 + ((0 + prepB b nIO) + (0 + Bbody)), ?_⟩
    refine HaltedKindDrSimSOKD.KCOK.bind (Qa := fun ρs y => y = (topE (MP := MP) Γ').eval ρs)
      (Bc := 0) (Bk := (0 + prepB b nIO) + (0 + Bbody))
      (HaltedKindDrSimSOKD.KCOK.ret (CompRegimeKindCore.KEOK.struct (B := 0) _ rfl fun _ _ => rfl)) ?_
    refine HaltedKindDrSimSOKD.KCOK.bind
      (Qa := fun ρ2 y => y = (prepE (MP := MP) Γ' (onlineClampedBudget b) qStart).eval ρ2)
      (Bc := 0 + prepB b nIO) (Bk := 0 + Bbody)
      (HaltedKindDrSimSOKD.KCOK.ret (HaltedKindDrSimSOKD.KEOK.appLiftE (Ba := 0) (Bf := prepB b nIO)
        (a := prepLocalSmInTy S ℓ)
        (Qa := fun ρ2 x =>
          x = ((.pair (.fst (.fst .v0)) (.snd .v0)) :
            Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ))).eval ρ2 ∧
          Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (prefixDrvWalkShp S ℓ nIO u) x.1 ∧
          x.2.1 ≤ 2 ^ (w - 2) ∧ SmQCtLe ℓ Pt nIO x.2.2)
        (Qb := fun ρ1 y => y = (liftE2EExpr (Pt := Pt) (prepLocalSmE2EE (S := S) (P := MP.P) (C := MP.sp.C)
          (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
          (nInstOf S (onlineClampedBudget b) qStart) (onlineClampedBudget b).q_total
          (onlineClampedBudget b).q_total)).eval ρ1)
        (CompRegimeKindCore.KEOK.struct (B := 0) _ rfl fun ρ2 hp2 => by
          rcases ρ2 with _ | ⟨top, ρs⟩; obtain ⟨hP, htop⟩ := hp2
          dsimp only [envHd_cons, envTl_cons] at hP htop; subst htop
          obtain ⟨hReach, -, -, -, t, ht, hq⟩ := hP; exact ⟨rfl, hReach.1, qenc_idx_le hq, smQCtLe_of_qenc ht hq⟩)
        (HaltedKindDrSimSOKD.KEOK.conseq (prepLocalSm_gen_keok (MP := MP) (hWin := hWin) (qc := qc) (Q_dom := Q_dom)
            hS b qStart nIO (DrvP := Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (prefixDrvWalkShp S ℓ nIO u))
            (fun _ => drvWalk_inst_sat_sid_hdr) hPt768 hℓ hFqOn hFitIdx hFw)
          (fun ρ1 h1 _ => by rcases ρ1 with _ | ⟨_, _⟩; exact h1.choose_spec.2.2)
          (fun _ _ _ _ hy => hy) le_rfl)
        fun ρ2 _ _ _ hQa hQb => by
          dsimp only [prepE, stOps, haltedDrStepOps, mkHaltedDrStepOps, appLiftE, Expr.eval]
          rw [hQa.1] at hQb; rw [wk1Expr_eval]; rcases ρ2 with _ | ⟨_, _⟩; exact hQb)) ?_
    refine HaltedKindDrSimSOKD.KCOK.caseSum_pure (by trivial) (Qe := fun ρ3 y => envHd ρ3 = y)
      (Be := 0) (Bbody := Bbody)
      (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial) (fun ρ3 _ _ => by rcases ρ3 with _ | ⟨_, _⟩; rfl)
        fun _ _ _ => le_rfl)
      (HaltedKindDrSimSOKD.KCOK.ret (CompRegimeKindCore.KEOK.struct (B := Bbody) _ rfl fun _ _ => trivial)) ?_
    refine HaltedKindDrSimSOKD.KCOK.bind (Qa := fun _ sh => SessArmOK ℓ k sh)
      (Bc := 0 + (2 * negInitBudget17 + trackK)) (Bk := (0 + (0 + Barm)) + 0)
      (HaltedKindDrSimSOKD.KCOK.ret ?_) ?_
    · have hTrk : KEOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
          (fun ρ3 : Env (trkCtx S ℓ Pt Γ') =>
            ((PStep (envTl (envTl (envTl ρ3))) ∧
              envHd (envTl (envTl ρ3)) = (topE (MP := MP) Γ').eval (envTl (envTl (envTl ρ3)))) ∧
              envHd (envTl ρ3) = (prepE (MP := MP) Γ' (onlineClampedBudget b) qStart).eval (envTl (envTl ρ3))) ∧
              envHd (envTl ρ3) = .inr (envHd ρ3))
          (trackE (MP := MP) Γ' (onlineClampedBudget b) qStart) (fun _ _ => True)
          (0 + (2 * negInitBudget17 + trackK)) :=
        KEOK.caseOpt (Q := fun _ _ => True) (Bbody := 2 * negInitBudget17 + trackK)
          (getOpt_keok (nInstOf S (onlineClampedBudget b) qStart) _ _ rfl rfl fun ρ3 hp3 => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨top, ρs⟩⟩⟩
            obtain ⟨⟨⟨hP, htop⟩, _⟩, _⟩ := hp3
            dsimp only [envHd_cons, envTl_cons] at hP htop
            subst htop; exact hFitIdx _ (qenc_idx_le hP.2.2.2.2.choose_spec.2))
          (HaltedKindDrSimSOKD.KEOK.conseq (initTrackZero_keok hℓ (by decide)
              (spqrQryOK_negInit_xq17_sharp S ℓ w Pt MP hWin) (by decide))
            (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) le_rfl)
          (CompRegimeKindCore.KEOK.struct _ rfl fun _ _ => trivial)
      exact HaltedKindDrSimSOKD.KEOK.conseq
        (CompRegimeKindFsSem.KEOK.post_and_ksupp hTrk
          (kSupp_of_nf (trackE_shp_step (MP := MP) (cap := 2 ^ 17) hWin (onlineClampedBudget b) qStart k PStep hShpPre)))
        (fun _ h _ => h) (fun _ _ _ _ h => h.2) le_rfl
    refine HaltedKindDrSimSOKD.KCOK.bind (Qa := fun _ _ => True) (Bc := 0 + (0 + Barm)) (Bk := 0) ?_
      (HaltedKindDrSimSOKD.KCOK.ret (keok_finRetE (onlineClampedBudget b) qStart fun ρ5 hp5 => by
        rcases ρ5 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨top, ρs⟩⟩⟩⟩⟩
        obtain ⟨⟨⟨⟨⟨hP, htop⟩, _⟩, _⟩, _⟩, _⟩ := hp5
        dsimp only [envHd_cons, envTl_cons] at hP htop
        subst htop; exact hFitIdx _ (qenc_idx_le hP.2.2.2.2.choose_spec.2)))
    refine HaltedKindDrSimSOKD.KCOK.caseSum_pure (by trivial) (Qe := fun ρ4 y => (tagE (MP := MP) Γ').eval ρ4 = y)
      (Be := 0) (Bbody := 0 + Barm)
      (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial) (fun _ _ _ => rfl) fun _ _ _ => le_rfl) ?_ ?_
    · refine HaltedKindDrSimSOKD.KCOK.conseq (hTrA k qInst (stepQepC qInst qep) le_rfl hk1 hFqArm
        _ _ (.fst .v2) .v1 .v0 0 (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial)
          (fun ρ5 h5 _ => by
            rcases ρ5 with _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ3⟩⟩⟩
            exact armShpIn_of_stepArmPre (MP := MP) (onlineClampedBudget b) qStart k PStep hShpPre (.cons sh (.cons act ρ3)) h5.1)
          fun _ _ _ => le_rfl))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (by dsimp only [Barm, Bsend]; omega)
    refine HaltedKindDrSimSOKD.KCOK.caseSum_pure (by trivial) (Qe := fun ρ5 y => envHd ρ5 = y)
      (Be := 0) (Bbody := Barm)
      (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial) (fun ρ5 _ _ => by rcases ρ5 with _ | ⟨_, _⟩; rfl)
        fun _ _ _ => le_rfl) ?_ ?_
    · refine HaltedKindDrSimSOKD.KCOK.conseq (hChA k qInst (stepQepC qInst qep) le_rfl hk1 hFqArm
        _ _ (.fst .v3) .v2 .v0 0 (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial)
          (fun ρ6 h6 _ => by
            rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ3⟩⟩⟩⟩
            exact armShpIn_of_stepArmPre (MP := MP) (onlineClampedBudget b) qStart k PStep hShpPre (.cons sh (.cons act ρ3)) h6.1.1)
          fun _ _ _ => le_rfl))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (by dsimp only [Barm, Bsend]; omega)
    · refine HaltedKindDrSimSOKD.KCOK.conseq (hRtA k qInst (stepQepC qInst qep) nIO le_rfl hk1
        (by unfold Fits at hFqArm ⊢; omega) hFw _ _ (.fst .v3) .v2 .v0 0
        (KEOK.pure _ (by trivial) (fun _ _ _ => by trivial)
          (fun ρ6 h6 _ => by
            rcases ρ6 with _ | ⟨tl, _ | ⟨tg, _ | ⟨sh, _ | ⟨act, ρ3⟩⟩⟩⟩
            obtain ⟨⟨hApre, htag⟩, htl⟩ := h6
            have h1 := armShpIn_of_stepArmPre (MP := MP) (onlineClampedBudget b) qStart k PStep hShpPre (.cons sh (.cons act ρ3)) hApre
            rcases ρ3 with _ | ⟨po, _ | ⟨top, ρs⟩⟩
            obtain ⟨hP, htop, hpo, hinr, -⟩ :=
              (stepArmPre_cons (MP := MP) PStep (fun _ sh => SessArmOK ℓ k sh) (onlineClampedBudget b) qStart sh act po top ρs).1 hApre
            have h2 : GsTransWF ℓ act.1 := by
              obtain ⟨hmem, hgsOpt⟩ := appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ _ act (hpo.symm.trans hinr)
              subst htop; rcases ρs with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP.2.2.1 _ hmem act.1 hgsOpt
            have h3 : RecvTailCtLe ℓ Pt nIO tl := by
              obtain ⟨_, _, _, _, t, ht, hq⟩ := hP; subst htop
              have hact : act.2.1 = .inr (.inr tl) := by
                have htg : act.2.1 = .inr tg := htag; have htl' : tg = .inr tl := htl; rw [htg, htl']
              refine tag_recvTailCtLe_of_prep_inr (onlineClampedBudget b) qStart ρs act (hpo.symm.trans hinr) nIO (fun tail0 h0 => ?_) tl hact
              obtain ⟨hd1, hd2⟩ := recvTail_ctLe_of_qenc t ht (by rw [hq, ← h0])
              rcases tail0 with x | x | x; exact hd1 x rfl; exact hd2 x rfl; trivial
            exact ⟨h1, h2, h3⟩)
          fun _ _ _ => le_rfl))
        (fun _ h _ => h) (fun _ _ _ _ h => h) (by dsimp only [Barm, Brecv]; omega)
  obtain ⟨_, hK⟩ := hKCOK
  exact compFitsW_lowerPrefixOpC_of_lowerKindC (2 ^ 17) hA
    (sameKeySessNoQ_haltedStepLocalSmGenC (onlineClampedBudget b) qStart qInst qep
      (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))
    ρ (hK.sok.fits ρ ⟨hShp, hSem, hGs, hTight, hQ⟩ hEnv)

end StepCompFitsW

/-! ## §3. Walker Shape `Sat (prefixReachShp S ℓ nIO (u + 1))` for `haltedStepLocalSmGenC` -/

section StepWalkerShp

private def GsListLenLe {ℓ : ℕ} {Pt : Type} (L : ℕ) (gs : (gsAtomicTy ℓ Pt).denote) : Prop :=
  gs.2.2.2.2.2.2.1.length ≤ L ∧ gs.2.2.2.2.2.2.2.1.length ≤ L ∧ gs.2.2.2.2.2.2.2.2.1.length ≤ L ∧
  gs.2.2.2.2.2.2.2.2.2.2.1.length ≤ L ∧ gs.2.2.2.2.2.2.2.2.2.2.2.length ≤ L

private abbrev GsEpLen {ℓ : ℕ} {Pt : Type} (L : ℕ) (gs : (gsAtomicTy ℓ Pt).denote) : Prop :=
  gs.2.2.2.2.2.2.1.length ≤ L ∧ gs.2.2.2.2.2.2.2.1.length ≤ L ∧ gs.2.2.2.2.2.2.2.2.1.length ≤ L ∧
  gs.2.2.2.2.2.2.2.2.2.2.1.length ≤ L + 1 ∧ gs.2.2.2.2.2.2.2.2.2.2.2.length ≤ L

private theorem gsListLenLe_mono {ℓ : ℕ} {Pt : Type} {L₁ L₂ : ℕ} (h : L₁ ≤ L₂)
    {gs : (gsAtomicTy ℓ Pt).denote} (hgs : GsListLenLe L₁ gs) : GsListLenLe L₂ gs :=
  ⟨hgs.1.trans h, hgs.2.1.trans h, hgs.2.2.1.trans h, hgs.2.2.2.1.trans h, hgs.2.2.2.2.trans h⟩

private theorem gsListLenLe_of_prefixGs {ℓ u : ℕ} {Pt : Type} [BitCodec Pt]
    {gs : (gsAtomicTy ℓ Pt).denote}
    (h : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt)
      (prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * u) (4 * u + 4 + 2 ^ 32) _) gs) :
    GsListLenLe (2 * u) gs :=
  ⟨h.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.2.2.1.1,
   h.2.2.2.2.2.2.2.2.2.2.1.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem sat_prefixGs_of_gsShpK_and_len {ℓ u : ℕ} {Pt : Type} [BitCodec Pt]
    {gs : (gsAtomicTy ℓ Pt).denote}
    (hShp : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (2 * u + 1)) gs)
    (hLen : GsListLenLe (2 * (u + 1)) gs) :
    Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt)
      (prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * (u + 1)) (4 * (u + 1) + 4 + 2 ^ 32) _) gs := by
  have hShp' : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt)
      (prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * u + 1) (4 * (u + 1) + 4 + 2 ^ 32) _) gs := by
    unfold gsShpK at hShp; rw [← prefixUniformShp_eq_kindUniformShp] at hShp
    exact sat_mono (aEnc ℓ Pt) _ _ _ _ (prefixUniformShp_le le_rfl le_rfl le_rfl (by omega) _) hShp
  rcases gs with ⟨st, b, win, ep, idx, tL, trs, chall, comp, mx, leaks, corrs⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hShp'
  exact ⟨h1, h2, h3, h4, h5, h6, ⟨hLen.1, h7.2⟩, ⟨hLen.2.1, h8.2⟩, ⟨hLen.2.2.1, h9.2⟩,
    h10, ⟨hLen.2.2.2.1, h11.2⟩, ⟨hLen.2.2.2.2, h12.2⟩⟩

private theorem foldr_ite_cons_len_le {α : Type} (p : α → List α → Bool) :
    ∀ xs : List α, (xs.foldr (fun x acc => if p x acc = true then x :: acc else acc) []).length ≤ xs.length
  | [] => le_rfl
  | _ :: xs => by
      dsimp only [List.foldr]; split_ifs
      · exact Nat.succ_le_succ (foldr_ite_cons_len_le p xs)
      · exact (foldr_ite_cons_len_le p xs).trans (Nat.le_succ _)

private theorem eq_some_of_ite {α : Type} {c : Prop} [Decidable c] {a b : Option α} {x : α}
    (h : (if c then a else b) = some x) : (c ∧ a = some x) ∨ (¬ c ∧ b = some x) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · exact Or.inl ⟨hc, h⟩
  · exact Or.inr ⟨hc, h⟩

private theorem length_ite_cons_le {α : Type} {c : Prop} [Decidable c] {a : α} {xs : List α} {L : ℕ}
    (h : xs.length ≤ L) : (if c then a :: xs else xs).length ≤ L + 1 := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact Nat.succ_le_succ h
  · exact h.trans (Nat.le_succ _)

private theorem length_ite_else_cons_le {α : Type} {c : Prop} [Decidable c] {a : α} {xs : List α}
    {L : ℕ} (h : xs.length ≤ L) : (if c then xs else a :: xs).length ≤ L + 1 := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact h.trans (Nat.le_succ _)
  · exact Nat.succ_le_succ h

private theorem gsEpLen_ite {ℓ L : ℕ} {Pt : Type} {c : Prop} [Decidable c]
    {a b : (gsAtomicTy ℓ Pt).denote} (ha : GsEpLen L a) (hb : GsEpLen L b) :
    GsEpLen L (if c then a else b) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> [exact ha; exact hb]

private theorem e2eEpMgmtE_len {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} (Δ qep : ℕ)
    (sE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eGsTy ℓ))
    (pE bE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {L : ℕ}
    (h : GsListLenLe L ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    (s1 : (gsAtomicTy ℓ Pt).denote)
    (hs1 : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep sE pE bE)).eval ρ = some s1) :
    GsEpLen L s1 := by
  simp only [e2eEpMgmtE, e2eLeakE, e2eGsMk, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsLeaks,
    e2eGsCorrs, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, liftVar, env_get_zero_a, env_get_succ_a] at hs1
  dsimp only [GsListLenLe] at h
  rcases eq_some_of_ite hs1 with ⟨_, hs2⟩ | ⟨_, hs2⟩ <;>
    rcases eq_some_of_ite hs2 with ⟨_, hnone⟩ | ⟨_, hsome⟩
  · cases hnone
  · obtain rfl := Option.some.inj hsome
    exact gsEpLen_ite ⟨h.1, h.2.1, h.2.2.1, Nat.succ_le_succ h.2.2.2.1, h.2.2.2.2⟩
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (Nat.le_succ _), h.2.2.2.2⟩
  · cases hnone
  · obtain rfl := Option.some.inj hsome
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans (Nat.le_succ _), h.2.2.2.2⟩

private theorem e2eRecordE_len {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} (q Δ : ℕ)
    (sE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eGsTy ℓ))
    (pE : Expr _ Γ .bool) (st'E : Expr _ Γ e2eGhostStT) (posE : Expr _ Γ posTy)
    (msgE : Expr _ Γ e2ePlainT) (ctE : Expr _ Γ (e2eB 32)) (chE : Expr _ Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {L : ℕ}
    (h : GsEpLen L ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsListLenLe (L + 1) ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ sE pE st'E posE msgE ctE chE)).eval ρ) := by
  simp only [GsListLenLe, e2eRecordE, e2eGsMk, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsLeaks,
    e2eGsCorrs, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, liftVar, env_get_zero_a, env_get_succ_a]
  refine ⟨?_, length_ite_cons_le h.2.1, length_ite_else_cons_le h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.trans (Nat.le_succ _)⟩
  simp only [List.length_cons, List.length_map, List.length_take]
  exact Nat.succ_le_succ ((Nat.min_le_right _ _).trans h.1)

private theorem e2eAcceptE_len {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (e2eSig ℓ))} (q : ℕ)
    (sE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eGsTy ℓ))
    (pE : Expr _ Γ .bool) (st'E : Expr _ Γ e2eGhostStT) (posE : Expr _ Γ posTy)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) {L : ℕ}
    (h : GsListLenLe L ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    GsListLenLe L ((liftE2EExpr (Pt := Pt) (e2eAcceptE q sE pE st'E posE)).eval ρ) := by
  dsimp only [GsListLenLe] at h
  dsimp only [GsListLenLe, e2eAcceptE, e2eDeleteE, e2eGsMk, e2eGsTrans, e2eGsChall, e2eGsComp,
    e2eGsLeaks, e2eGsCorrs, liftE2EExpr, liftExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, liftVar]
  refine ⟨?_, ?_, ?_, h.2.2.2.1, h.2.2.2.2⟩
  · exact (foldr_ite_cons_len_le _ _).trans (by simp only [List.length_take]; exact (Nat.min_le_right _ _).trans h.1)
  · exact (foldr_ite_cons_len_le _ _).trans (by simp only [List.length_take]; exact (Nat.min_le_right _ _).trans h.2.1)
  · exact (foldr_ite_cons_len_le _ _).trans (by simp only [List.length_take]; exact (Nat.min_le_right _ _).trans h.2.2.1)

section ArmLenWalk

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)

local notation "KA" => compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap
local notation "KNF" => KSuppNF S ℓ MP w (hwPos hWin) KA
local notation "KENF" => KESuppNF S ℓ MP w (hwPos hWin) KA

private theorem kT {Δ t} (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Δ t) (Q : Env Δ → Prop) :
    KNF Q c (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem kET {Δ t} (e : Expr (KO ℓ MP) Δ t) (Q : Env Δ → Prop) :
    KENF Q e (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem arm_bind_pair {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {u : ℕ} {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)}
    {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)} {argE : Expr (KO ℓ MP) Γ a}
    (hgs : KENF P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KENF P shE (fun _ sh => SessArmOK ℓ (2 * u) sh)) :
    KENF P (.pair gsE (.pair shE argE))
      (fun _ x => GsListLenLe (2 * u) x.1 ∧ SessArmOK ℓ (2 * u) x.2.1) :=
  KESuppNF.pair hgs (KESuppNF.pair (R := fun _ p => SessArmOK ℓ (2 * u) p.1) hsh (kET hWin _ _) fun _ _ _ _ h _ => h)
    fun _ _ _ _ h1 h2 => ⟨h1, h2⟩

private theorem finishSendBody_len_and_sh [Inhabited Pt] [Zero Pt] (q u : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env (sendJoinedTy ℓ Pt :: Γ) → Prop}
    (hP : ∀ ρ, P ρ → (∀ v, (envHd ρ).1 = some v → GsListLenLe (2 * u + 1) v.2.2) ∧
      GsListLenLe (2 * u) (envHd ρ).2.1 ∧ SessArmOK ℓ (2 * u) (envHd ρ).2.2.1) :
    KNF P (finishHaltedSendBodyC (e2eKeyIndTargetIface S ℓ Pt) q)
      (fun _ y => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  refine KSuppNF.and ?_ (finishHaltedSendBody_shShp hWin q (2 * u) fun ρ hp => (hP ρ hp).2.2)
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Γ)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun ρ _ => by cases ρ; rfl)
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact gsListLenLe_mono (Nat.le_succ _) (hP _ hp.1).2.1)
    (KSuppNF.bind (Ra := fun _ _ => True) (kT hWin _ _)
      (KSuppNF.ite (Rb := fun _ _ => True) (kET hWin _ _)
        (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact gsListLenLe_mono (Nat.le_succ _) (hP _ hp.1.1.1).2.1)
        (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨v, _ | ⟨_, _⟩⟩⟩; exact (hP _ hp.1.1.1).1 v hp.1.1.2.symm)))

private theorem sendArm_len_and_sh [Inhabited Pt] [Zero Pt] (q u : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {argRest : Ty (e2eSig ℓ)}
    {P : Env Γ → Prop} {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)}
    {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)} {argE : Expr (KO ℓ MP) Γ (.prod .bool (liftTy (Pt := Pt) argRest))}
    (stageC : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (emptyTargetE2EIface ℓ) [.prod (e2eGsTy ℓ) (.prod .bool argRest)]
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux.e2eSendStageOutTy ℓ))
    (hStage : KNF (fun ρ : Env [liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool argRest))] => GsListLenLe (2 * u) (envHd ρ).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl stageC)
      (fun _ o => ∀ v, o = some v → GsListLenLe (2 * u + 1) v.2.2))
    (hgs : KENF P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KENF P shE (fun _ sh => SessArmOK ℓ (2 * u) sh)) :
    KNF P
      (.bind (.ret (.pair gsE (.pair shE argE)))
        (.bind (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl stageC (.pair (.fst .v0) (.snd (.snd .v0))))
          (.bind (.ret (.pair .v0 (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))))
            (finishHaltedSendBodyC (e2eKeyIndTargetIface S ℓ Pt) q))))
      (fun _ (y : (stepOutT ℓ Pt).denote) => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  refine KSuppNF.bind (arm_bind_pair hWin hgs hsh) ?_
  have hS : KNF (fun ρ : Env (.prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool (liftTy (Pt := Pt) argRest))) :: Γ) =>
        GsListLenLe (2 * u) (envHd ρ).1 ∧ SessArmOK ℓ (2 * u) (envHd ρ).2.1)
      (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl stageC (.pair (.fst .v0) (.snd (.snd .v0))))
      (fun _ o => ∀ v, o = some v → GsListLenLe (2 * u + 1) v.2.2) :=
    KSuppNF.appLiftC
      (Ra := fun _ (x : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool argRest))).denote) =>
        GsListLenLe (2 * u) x.1)
      (Rb := fun _ o => ∀ v, o = some v → GsListLenLe (2 * u + 1) v.2.2)
      (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.1)
      (hStage.conseq (fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.choose_spec.2) fun _ _ _ h => h)
      fun _ _ _ _ _ h => h
  refine KSuppNF.bind (hS.conseq (fun _ hp => hp.2) fun _ _ _ h => h) ?_
  refine KSuppNF.bind
    (Ra := fun _ (z : (sendJoinedTy ℓ Pt).denote) =>
      (∀ v, z.1 = some v → GsListLenLe (2 * u + 1) v.2.2) ∧ GsListLenLe (2 * u) z.2.1 ∧ SessArmOK ℓ (2 * u) z.2.2.1)
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.2, hp.1.2.1, hp.1.2.2⟩)
    (finishSendBody_len_and_sh hWin q u fun _ hp => hp.2)

private theorem trArm_len_and_sh [Inhabited Pt] [Zero Pt] (q qep u : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)} {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {argE : Expr (KO ℓ MP) Γ (trArgAtomicTy ℓ Pt)}
    (hgs : KENF P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KENF P shE (fun _ sh => SessArmOK ℓ (2 * u) sh)) :
    KNF P (haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  refine sendArm_len_and_sh hWin q u
    (drTrSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep) ?_ hgs hsh
  unfold drTrSendStageC; simp only [liftE2ECoinComp]
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET hWin _ _) (KESuppNF.of_qFree rfl fun _ _ _ hv => by cases hv) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT hWin _ _) ?_
  refine KSuppNF.caseOpt (Re := fun _ (o : Option (gsAtomicTy ℓ Pt).denote) => ∀ s1, o = some s1 → GsEpLen (2 * u) s1)
    (KESuppNF.of_qFree rfl fun ρ hp s1 hs1 =>
      e2eEpMgmtE_len (Γ := [.prod e2eBV512 .bool, e2eTrInTy ℓ]) (2 + 1) qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)
        ρ (by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.1) s1 hs1)
    (KESuppNF.of_qFree rfl fun _ _ _ hv => by cases hv) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT hWin _ _) (KSuppNF.bind (Ra := fun _ _ => True) (kT hWin _ _) ?_)
  refine KESuppNF.of_qFree rfl fun ρ hp v hv => ?_
  obtain rfl := Option.some.inj hv
  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨s1, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  exact e2eRecordE_len (q := q) (Δ := 2 + 1) _ _ _ _ _ _ _ _ (hp.1.1.2 s1 rfl)

private theorem chArm_len_and_sh [Inhabited Pt] [Zero Pt] (q qep u : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)} {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {argE : Expr (KO ℓ MP) Γ (chArgAtomicTy ℓ Pt)}
    (hgs : KENF P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KENF P shE (fun _ sh => SessArmOK ℓ (2 * u) sh)) :
    KNF P (haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)
      (fun _ y => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  refine sendArm_len_and_sh hWin q u
    (drChSendStageC (ℓ := ℓ) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep) ?_ hgs hsh
  unfold drChSendStageC; simp only [liftE2ECoinComp]
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET hWin _ _) (KESuppNF.of_qFree rfl fun _ _ _ hv => by cases hv) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT hWin _ _) ?_
  refine KSuppNF.caseOpt (Re := fun _ (o : Option (gsAtomicTy ℓ Pt).denote) => ∀ s1, o = some s1 → GsEpLen (2 * u) s1)
    (KESuppNF.of_qFree rfl fun ρ hp s1 hs1 =>
      e2eEpMgmtE_len (Γ := [.prod e2eBV512 .bool, e2eChInTy ℓ]) (2 + 1) qep (.fst .v1) (.fst (.snd .v1)) (.snd .v0)
        ρ (by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.1) s1 hs1)
    (KESuppNF.of_qFree rfl fun _ _ _ hv => by cases hv) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET hWin _ _) (KESuppNF.of_qFree rfl fun _ _ _ hv => by cases hv) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT hWin _ _) (KSuppNF.bind (Ra := fun _ _ => True) (kT hWin _ _) ?_)
  refine KESuppNF.of_qFree rfl fun ρ hp v hv => ?_
  obtain rfl := Option.some.inj hv
  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨s1, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  exact e2eRecordE_len (q := q) (Δ := 2 + 1) _ _ _ _ _ _ _ _ (hp.1.1.1.2 s1 rfl)

private theorem dlArm_len_and_sh (q u : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)} {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {argE : Expr (KO ℓ MP) Γ (.prod .bool (_root_.ReductionDsl.B 32))}
    (hgs : KENF P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KENF P shE (fun _ sh => SessArmOK ℓ (2 * u) sh)) :
    KNF P (haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  have hDlCore : KNF
      (fun ρ5 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsListLenLe (2 * u) (envHd (envTl (envTl (envTl ρ5)))).1)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => GsListLenLe (2 * u + 1) y.2) := by
    simp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
    refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
        GsListLenLe (2 * u) x.1)
      (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp) ?_
    refine KSuppNF.ite (Rb := fun _ _ => True) (kET hWin _ _)
      (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact gsListLenLe_mono (Nat.le_succ _) hp.1.2) ?_
    refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _ _)
      (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact gsListLenLe_mono (Nat.le_succ _) hp.1.1.2) ?_
    refine KSuppNF.bind (Ra := fun _ _ => True) (kT hWin _ _) (KSuppNF.bind (Ra := fun _ _ => True) (kT hWin _ _) ?_)
    refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _ _)
      (KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact gsListLenLe_mono (Nat.le_succ _) hp.1.1.1.1.1.2)
      (KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨v, _ | ⟨_, _ | ⟨_, _ | ⟨r, _ | ⟨x, ρ0⟩⟩⟩⟩⟩
        exact gsListLenLe_mono (Nat.le_succ _)
          (e2eAcceptE_len q (.fst .v4) (.fst (.snd .v4)) (.fst .v0) _
            (.cons v (.cons _ (.cons _ (.cons r (.cons x ρ0))))) hp.1.1.1.1.1.2))
  unfold haltedDrDlArmC
  refine KSuppNF.bind (arm_bind_pair hWin hgs hsh) (KSuppNF.bind (Ra := fun _ _ => True) (kET hWin _ _) ?_)
  refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT) (gsAtomicTy ℓ Pt)).denote) =>
      GsListLenLe (2 * u + 1) y.2) ?_ ?_
  · unfold runLiftedDlCore
    refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
      (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.2.1) ?_
    refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
      (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.2) ?_
    refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
      (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.2) ?_
    refine KSuppNF.bind (Ra := fun _ _ => True) (kET hWin _ _) (KSuppNF.bind (Ra := fun _ _ => True) (kET hWin _ _)
      (KSuppNF.bind (Ra := fun _ _ => True) (kET hWin _ _) (KSuppNF.renComp wk5Ren hDlCore fun ρ' hp => ?_)))
    rcases ρ' with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _⟩⟩⟩⟩⟩
    exact ⟨.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 .nil)))), hp.1.1.1.2,
      (fun _ v => by rcases v with _ | _ | _ | _ | _ | v <;> first | rfl | exact nomatch v), fun _ hy => hy⟩
  · refine KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := fun _ (p : (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)).denote) =>
        GsListLenLe (2 * u + 1) p.1 ∧
        (ShTrackWF ℓ p.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) p.2))
      (kET hWin _ _)
      (KESuppNF.pair (Ra := fun _ gs => GsListLenLe (2 * u + 1) gs)
        (Rb := fun _ sh => ShTrackWF ℓ sh → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) sh)
        (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.2)
        (KESuppNF.pair (Ra := fun _ tr' => KemTailShp ℓ (2 * u) tr')
          (Rb := fun _ (hwL : List (honestWireEntryT ℓ Pt).denote) => hwL.length ≤ 2 * u)
          (kemOnDeliverPost_tailShp q (2 * u) _ _ _ _
            (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.1.1.2.2.1.1.2.2.2))
          (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.1.1.2.2.1.2.1)
          fun _ _ _ _ htail hhwLen hwf => sat_kindSessHShp_of_tail_and_wf (kemTailShp_mono (Nat.le_succ _) htail)
            (hhwLen.trans (Nat.le_succ _)) hwf)
        fun _ _ _ _ h1 h2 => ⟨h1, h2⟩)
      fun _ _ _ _ _ h => h

private theorem recvWk6_len_and_sh (u : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {argT : Ty (e2eSig ℓ)} {P : Env Γ → Prop}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)} {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) argT)}
    {coreC : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt)
      (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ])
      (.prod (_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT) (gsAtomicTy ℓ Pt))}
    (hCore : KNF
      (fun ρ6 : Env (liftCtx (Pt := Pt) [argT, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        GsListLenLe (2 * u) (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      coreC (fun _ y => GsListLenLe (2 * u + 1) y.2))
    (hgs : KENF P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KENF P shE (fun _ sh => SessArmOK ℓ (2 * u) sh)) :
    KNF P
      (.bind (.ret (.pair gsE (.pair shE argE)))
        (.bind
          (.bind (.ret (.pair (.fst .v0) (.snd (.snd .v0))))
            (.bind (.ret (.pair (.fst .v0) dummySmQE))
              (.bind (.ret .v0)
                (.bind (.ret dummyR1E)
                  (.bind (.ret dummyR2E)
                    (.bind (.ret dummyR3E)
                      (.bind (.ret (.snd .v5)) (renComp wk6Ren coreC))))))))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.fst (.snd .v1)))))))
      (fun _ (y : (stepOutT ℓ Pt).denote) => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  refine KSuppNF.bind (arm_bind_pair hWin hgs hsh) ?_
  refine KSuppNF.bind
    (Ra := fun _ (y : (Ty.prod (_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT) (gsAtomicTy ℓ Pt)).denote) =>
      GsListLenLe (2 * u + 1) y.2) ?_
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.2, fun _ => sat_kindSessHShp_succ hp.1.2.2.1⟩)
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.2.1) ?_
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.2) ?_
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) _).denote) => GsListLenLe (2 * u) x.1)
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact hp.2) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kET hWin _ _) (KSuppNF.bind (Ra := fun _ _ => True) (kET hWin _ _)
    (KSuppNF.bind (Ra := fun _ _ => True) (kET hWin _ _) (KSuppNF.bind (Ra := fun _ _ => True) (kET hWin _ _)
      (KSuppNF.renComp wk6Ren hCore fun ρ' hp => by
        match ρ', hp with
        | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
            ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩ =>
          exact ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))), h3,
            get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩))))

private theorem ijArm_len_and_sh (q qep u : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)} {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {argE : Expr (KO ℓ MP) Γ (.prod .bool (_root_.ReductionDsl.B 32))}
    (hgs : KENF P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KENF P shE (fun _ sh => SessArmOK ℓ (2 * u) sh)) :
    KNF P (haltedDrIjArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  unfold haltedDrIjArmC runLiftedIjCore
  refine recvWk6_len_and_sh hWin (argT := e2eDlArgT ℓ) u ?_ hgs hsh
  simp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
      GsListLenLe (2 * u) x.1)
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hp) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET hWin _ _)
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact gsListLenLe_mono (Nat.le_succ _) hp.1.2) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT hWin _ _) (KSuppNF.bind (Ra := fun _ _ => True) (kT hWin _ _) ?_)
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET hWin _ _)
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact gsListLenLe_mono (Nat.le_succ _) hp.1.1.1.1.2) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET hWin _ _)
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact gsListLenLe_mono (Nat.le_succ _) hp.1.1.1.1.1.2) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET hWin _ _)
    (KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨v, _ | ⟨r1, _ | ⟨r2, _ | ⟨x, ρ0⟩⟩⟩⟩
      exact gsListLenLe_mono (Nat.le_succ _)
        (e2eAcceptE_len q (.fst .v3) (.fst (.snd .v3)) (.fst .v0) _
          (.cons v (.cons r1 (.cons r2 (.cons x ρ0)))) hp.1.1.1.1.1.1.2))
    (KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
      dsimp only [e2eGsSetWin, e2eGsMk, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsLeaks, e2eGsCorrs,
        liftE2EExpr, Expr.eval, Expr.v0, Expr.v3, Env.get, liftVar]
      exact gsListLenLe_mono (Nat.le_succ _) hp.1.1.1.1.1.1.2)

private theorem crArm_len_and_sh (q u : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)} {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {argE : Expr (KO ℓ MP) Γ .bool}
    (hgs : KENF P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KENF P shE (fun _ sh => SessArmOK ℓ (2 * u) sh)) :
    KNF P (haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)
      (fun _ y => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  unfold haltedDrCrArmC runLiftedCrCore
  refine recvWk6_len_and_sh hWin (argT := .bool) u ?_ hgs hsh
  simp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) => GsListLenLe (2 * u) x.1)
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hp) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET hWin _ _)
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _⟩; exact gsListLenLe_mono (Nat.le_succ _) hp.1.2)
    (KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨⟨gs, p⟩, _⟩
      dsimp only [GsListLenLe, e2eAfterCorrAllowedE, e2eLeakE, e2eGsMk, e2eGsTrans, e2eGsChall,
        e2eGsComp, e2eGsLeaks, e2eGsCorrs, liftE2EExpr, liftExpr, Expr.eval, Expr.v0, Expr.v1, Env.get, liftVar]
      exact ⟨hp.1.2.1.trans (Nat.le_succ _), hp.1.2.2.1.trans (Nat.le_succ _),
        hp.1.2.2.2.1.trans (Nat.le_succ _), Nat.succ_le_succ hp.1.2.2.2.2.1, Nat.succ_le_succ hp.1.2.2.2.2.2⟩)

private theorem recvTail_len_and_sh [Inhabited Pt] [Zero Pt] (q qep u : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)} {shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt)}
    {tailE : Expr (KO ℓ MP) Γ (smRecvTailTy ℓ Pt)}
    (hgs : KENF P gsE (fun _ gs => GsListLenLe (2 * u) gs))
    (hsh : KENF P shE (fun _ sh => SessArmOK ℓ (2 * u) sh))
    (htail : KENF P tailE (fun _ _ => True)) :
    KNF P (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ (y : (stepOutT ℓ Pt).denote) => GsListLenLe (2 * u + 1) y.2.1 ∧
        (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (2 * u + 1)) y.2.2)) := by
  unfold haltedDrRecvTailC
  refine KSuppNF.bind (Ra := fun _ (z : (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt)).denote) =>
      GsListLenLe (2 * u) z.1.1 ∧ SessArmOK ℓ (2 * u) z.1.2)
    (KESuppNF.pair (Ra := fun _ (z : (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)).denote) =>
        GsListLenLe (2 * u) z.1 ∧ SessArmOK ℓ (2 * u) z.2)
      (Rb := fun _ _ => True) (KESuppNF.pair hgs hsh fun _ _ _ _ h1 h2 => ⟨h1, h2⟩)
      htail fun _ _ _ _ h1 _ => h1) ?_
  refine KSuppNF.caseSum_pure (.snd .v0) (by simp [ExprOps, Expr.v0])
    (dlArm_len_and_sh hWin q u
      (KESuppNF.of_qFree rfl fun ρ8 hp8 => by rcases ρ8 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp8.1.2.1)
      (KESuppNF.of_qFree rfl fun ρ8 hp8 => by rcases ρ8 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp8.1.2.2))
    (KSuppNF.caseSum_pure .v0 (by simp [ExprOps, Expr.v0])
      (ijArm_len_and_sh hWin q qep u
        (KESuppNF.of_qFree rfl fun ρ9 hp9 => by rcases ρ9 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp9.1.1.2.1)
        (KESuppNF.of_qFree rfl fun ρ9 hp9 => by rcases ρ9 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp9.1.1.2.2))
      (crArm_len_and_sh hWin q u
        (KESuppNF.of_qFree rfl fun ρ9 hp9 => by rcases ρ9 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp9.1.1.2.1)
        (KESuppNF.of_qFree rfl fun ρ9 hp9 => by rcases ρ9 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp9.1.1.2.2)))

end ArmLenWalk

private theorem sat_metas_prefix {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (u : ℕ) (sh : Shp (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)))
    (metas ms : List (e2eInstMetaTy S ℓ).denote)
    (hlen : ms.length ≤ metas.length)
    (hmem : ∀ z ∈ ms, z ∈ metas ∨ ∃ im ∈ metas, z = (true, (true, im.2.2)))
    (hs : Sat (aEnc ℓ Pt) (.list (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)))
      (u, sh) (liftVal (Pt := Pt) (t := .list _) metas)) :
    Sat (aEnc ℓ Pt) (.list (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)))
      (u, sh) (liftVal (Pt := Pt) (t := .list _) ms) := by
  obtain ⟨hl, he⟩ := hs; simp only [liftVal, List.length_map] at hl he ⊢
  refine ⟨by simpa only [List.length_map] using hlen.trans hl, fun z hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  rcases hmem y hy with h | ⟨im, him, rfl⟩
  · exact he _ (List.mem_map_of_mem h)
  · exact ⟨trivial, trivial, (he _ (List.mem_map_of_mem him)).2.2⟩

private theorem inlRetE_prefixReachShp {S : Setup} {ℓ nIO u : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt : ℕ)
    (ans po top) (ρ : Env (stepCtx S ℓ Pt Γ'))
    (hσ : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) (ρ.get (.succ .zero)))
    (hGsK : GsTight S ℓ u (ρ.get (.succ .zero)))
    (htop : top = (topE (MP := MP) Γ').eval ρ)
    (hpo : po = (prepE (MP := MP) Γ' b qSt).eval (.cons top ρ)) (hinl : po = .inl ans) :
    Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (u + 1))
        ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).2 ∧
      GsTight S ℓ (u + 1) ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).2 := by
  subst htop; have hPrep := hpo.symm.trans hinl
  let argE : Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)) :=
    .pair (.fst (.fst .v0)) (.snd .v0)
  let ρ1 : Env (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') := .cons ((topE (MP := MP) Γ').eval ρ) ρ
  have hx := liftVal_unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) (argE.eval ρ1)
  have hPrep' : ((stOps ℓ MP).appLiftE (prepLocalSmE2EE (S := S) (nInstOf S b qSt) b.q_total b.q_total) argE).eval ρ1 = .inl ans := hPrep
  rw [(stOps ℓ MP).appLiftE_eval _ argE ρ1 _ hx.symm] at hPrep'
  have hσ1 : Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (prefixDrvWalkShp S ℓ nIO u)
      (liftVal (Pt := Pt) (unliftVal (t := prepLocalSmInTy S ℓ) (argE.eval ρ1))).1 := by rw [hx]; exact hσ.1
  have hGsK1 : ∀ d ∈ (liftVal (Pt := Pt) (unliftVal (t := prepLocalSmInTy S ℓ) (argE.eval ρ1))).1.2.2.2.1,
      ∀ gs ∈ d.2.2.2.2.2, Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (2 * u)) gs := by rw [hx]; exact hGsK
  generalize unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) (argE.eval ρ1) = x at hPrep' hσ1 hGsK1
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (nInstOf S b qSt) b.q_total b.q_total).eval (.cons x .nil) with
  | inr p => rw [hr] at hPrep'; cases hPrep'
  | inl p =>
    rw [hr] at hPrep'; have hp : liftVal (Pt := Pt) p = ans := Sum.inl.inj hPrep'; subst hp
    obtain ⟨ms, hst, hlen, hmem⟩ := prepLocalSmE2EE_eval_inl_st (nInstOf S b qSt) b.q_total b.q_total x p hr
    obtain ⟨a, st⟩ := p; obtain ⟨⟨b0, cp, adv, insts, metas, tail⟩, rest⟩ := x
    dsimp only at hst hlen hmem; subst hst; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hσ1
    exact ⟨sat_mono (aEnc ℓ Pt) _ _ _ _ (prefixReachShp_le S ℓ nIO (Nat.le_succ u))
        ⟨⟨h1, h2, h3, h4, sat_metas_prefix u _ metas ms hlen hmem h5, h6⟩, hσ.2⟩,
      fun d hd gs hg => sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (by omega)) (hGsK1 d hd gs hg)⟩

private theorem finRetE_prefixReachShp {S : Setup} {ℓ nIO u : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {Γ' : List (Ty (atomicSig ℓ Pt))} (b bSem : QueryBudget) (qSt : ℕ)
    (y : (stepOutT ℓ Pt).denote) (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (hσ : Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) ((envTl (envTl (envTl (envTl ρ4)))).get (.succ .zero)))
    (hGsK : GsTight S ℓ u ((envTl (envTl (envTl (envTl ρ4)))).get (.succ .zero)))
    (htop : envHd (envTl (envTl (envTl ρ4))) = (topE (MP := MP) Γ').eval (envTl (envTl (envTl (envTl ρ4)))))
    (hpo : envHd (envTl (envTl ρ4)) = (prepE (MP := MP) Γ' b qSt).eval (envTl (envTl (envTl ρ4))))
    (hinr : envHd (envTl (envTl ρ4)) = .inr (envHd (envTl ρ4)))
    (hSemOut : PrefixStateSem S ℓ bSem qSt (u + 1) ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).2)
    (hGsImpl : GsWFW (2 * u + 1) y.2.1 →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt)
        (prefixUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * (u + 1)) (4 * (u + 1) + 4 + 2 ^ 32) _) y.2.1 ∧
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (2 * (u + 1))) y.2.1)
    (hShImpl : ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) (sessHTy ℓ Pt) (prefixSessHWalkShp ℓ (u + 1)) y.2.2) :
    Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (u + 1)) ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).2 ∧
      GsTight S ℓ (u + 1) ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).2 := by
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  dsimp only [envHd_cons, envTl_cons] at hσ hGsK htop hpo hinr; subst htop
  obtain ⟨-, hgsOut, -, hshOut⟩ := hSemOut; have hPrep := hpo.symm.trans hinr
  have hDmem := (appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ _ act hPrep).1
  have hMmem := appLiftPrep_inr_meta_mem (stOps ℓ MP) _ _ _ _ _ act hPrep
  have hσ1 := sat_mono (aEnc ℓ Pt) _ _ _ _ (prefixDrvWalkShp_le S ℓ nIO (Nat.le_succ u)) hσ.1
  let ρ5 : Env (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') :=
    .cons y (.cons sh (.cons act (.cons po (.cons ((topE (MP := MP) Γ').eval ρ) ρ))))
  have hSess1 : Sat (aEnc ℓ Pt) (.list (sessHTy ℓ Pt)) (u + 1, prefixSessHWalkShp ℓ (u + 1))
      ((atomicListSetE (O := KO ℓ MP) (nInstOf S b qSt) (.snd (.fst .v4)) (.fst (.snd .v4)) (.snd (.snd .v0))).eval ρ5) := by
    obtain ⟨hl, hsub⟩ := atomicListSetE_sub (O := KO ℓ MP) (nInstOf S b qSt) (.snd (.fst .v4)) (.fst (.snd .v4)) (.snd (.snd .v0)) ρ5
    refine ⟨hl.trans (hσ.2.1.trans (Nat.le_succ u)), fun z hz => ?_⟩
    rcases hsub z hz with hz | rfl
    · exact sat_mono (aEnc ℓ Pt) _ _ _ z (prefixSessHWalkShp_le ℓ (Nat.le_succ u)) (hσ.2.2 z hz)
    · exact hShImpl (hshOut y.2.2 hz)
  let argE : Expr (KO ℓ MP) (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') (liftTy (Pt := Pt) (finishLocalSmInTy S ℓ)) :=
    .pair (.fst (.fst .v4)) (.pair (.fst (.snd .v4))
      (.pair (.snd (.snd .v2)) (.pair (.fst (.snd .v2)) (.pair (.fst .v0) (.fst (.snd .v0))))))
  have hx := liftVal_unliftVal (Pt := Pt) (t := finishLocalSmInTy S ℓ) (argE.eval ρ5)
  change ∀ d ∈ (((stOps ℓ MP).appLiftE (finishLocalSmE2EE (S := S) (nInstOf S b qSt)) argE).eval ρ5).2.2.2.1,
    ∀ gs ∈ d.2.2.2.2.2, GsWFW (u + 1) gs at hgsOut
  suffices hMain :
      Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (prefixDrvWalkShp S ℓ nIO (u + 1))
        (((stOps ℓ MP).appLiftE (finishLocalSmE2EE (S := S) (nInstOf S b qSt)) argE).eval ρ5) ∧
      ∀ d ∈ (((stOps ℓ MP).appLiftE (finishLocalSmE2EE (S := S) (nInstOf S b qSt)) argE).eval ρ5).2.2.2.1,
        ∀ gs ∈ d.2.2.2.2.2, Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (2 * (u + 1))) gs from
    ⟨⟨hMain.1, hSess1⟩, hMain.2⟩
  rw [(stOps ℓ MP).appLiftE_eval _ argE ρ5 _ hx.symm] at hgsOut ⊢
  set x := unliftVal (Pt := Pt) (t := finishLocalSmInTy S ℓ) (argE.eval ρ5)
  generalize hres : (finishLocalSmE2EE (S := S) (nInstOf S b qSt)).eval (.cons x .nil) = res at hgsOut ⊢
  obtain ⟨h1, h2, h3, h6, ⟨hIl, hI⟩, ⟨hMl, hM⟩⟩ := finish_eval_facts (nInstOf S b qSt) x res hres
  have hx1 : liftVal (Pt := Pt) x.1 = (ρ.get (.succ .zero)).1 := congrArg Prod.fst hx
  have hxD : liftVal (Pt := Pt) x.2.2.1.1 = act.2.2.1 := congrArg (fun q => q.2.2.1.1) hx
  have hxM : liftVal (Pt := Pt) x.2.2.1.2.1 = act.2.2.2.1 := congrArg (fun q => q.2.2.1.2.1) hx
  have hxG : liftVal (Pt := Pt) x.2.2.2.2.2 = y.2.1 := congrArg (fun q => q.2.2.2.2.2) hx
  rcases res with ⟨r1, r2, r3, r4, r5, r6⟩; rcases x with ⟨⟨x1, x2, x3, x4, x5, x6⟩, xr⟩
  dsimp only at h1 h2 h3 h6 hIl hI hMl hM hx1 hxD hxM hxG
  have hmem4 : liftVal (Pt := Pt) x4 = (ρ.get (.succ .zero)).1.2.2.2.1 := congrArg (fun d => d.2.2.2.1) hx1
  have hmem5 : liftVal (Pt := Pt) x5 = (ρ.get (.succ .zero)).1.2.2.2.2.1 := congrArg (fun d => d.2.2.2.2.1) hx1
  rw [← hx1] at hσ1
  obtain ⟨hA, hCp, hAdv, ⟨hIl', hI'⟩, ⟨hMl', hM'⟩, hT⟩ := hσ1
  have hD_sat := hI' act.2.2.1 (by change act.2.2.1 ∈ liftVal (Pt := Pt) x4; rw [hmem4]; exact hDmem)
  have hM_sat := hM' act.2.2.2.1 (by change act.2.2.2.1 ∈ liftVal (Pt := Pt) x5; rw [hmem5]; exact hMmem)
  have hGwY : ∀ z ∈ liftVal (Pt := Pt) (t := .list _) r4, z.2.2.2.2.2 = some (liftVal (Pt := Pt) xr.2.2.2.2) →
      GsWFW (2 * u + 1) y.2.1 := fun z hz hze => by
    have hgw := hgsOut z hz (liftVal (Pt := Pt) xr.2.2.2.2) (by rw [hze, Option.mem_def])
    rw [← hxG]; exact ⟨ghostSnapWFW_mono (by omega) hgw.1, ghostSnapWFW_mono (by omega) hgw.2⟩
  refine ⟨⟨h1 ▸ hA, h2 ▸ hCp, h3 ▸ hAdv,
    ⟨by simpa only [liftVal, List.length_map] using hIl.trans (by simpa only [liftVal, List.length_map] using hIl'), fun z hz => ?_⟩,
    ⟨by simpa only [liftVal, List.length_map] using hMl.trans (by simpa only [liftVal, List.length_map] using hMl'), fun z hz => ?_⟩,
    h6 ▸ hT⟩, fun z hz gs hgs => ?_⟩
  · have hz0 := hz; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hz
    rcases hI w0 hw0 with hw0 | rfl
    · exact hI' _ (List.mem_map.2 ⟨w0, hw0, rfl⟩)
    · have hD' : Sat (aEnc ℓ Pt) _ (prefixDrvWalkShp S ℓ nIO (u + 1)).2.2.2.1.2 (liftVal (Pt := Pt) xr.2.1.1) := hxD.symm ▸ hD_sat
      exact ⟨hD'.1, hD'.2.1, hD'.2.2.1, hD'.2.2.2.1, hD'.2.2.2.2.1,
        by change Sat (aEnc ℓ Pt) (.opt (gsAtomicTy ℓ Pt)) _ (some (liftVal (Pt := Pt) xr.2.2.2.2)); rw [hxG]; exact (hGsImpl (hGwY _ hz0 rfl)).1⟩
  · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hz
    rcases hM w0 hw0 with hw0 | rfl | rfl
    · exact hM' _ (List.mem_map.2 ⟨w0, hw0, rfl⟩)
    · exact hxM.symm ▸ hM_sat
    · exact ⟨trivial, trivial, (show Sat (aEnc ℓ Pt) _ (prefixDrvWalkShp S ℓ nIO (u + 1)).2.2.2.2.1.2
        (liftVal (Pt := Pt) xr.2.1.2.1) from hxM.symm ▸ hM_sat).2.2⟩
  · have hz0 := hz; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hz
    rcases hI w0 hw0 with hw0 | rfl
    · exact sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (by omega))
        (hGsK _ (hmem4 ▸ List.mem_map.2 ⟨w0, hw0, rfl⟩) gs hgs)
    · rw [Option.mem_def] at hgs
      have hgsEq : gs = y.2.1 := (Option.some.inj hgs.symm).trans hxG; subst hgsEq
      exact (hGsImpl (hGwY _ hz0 rfl)).2

private theorem haltedStepLocalSmGenC_prefixReachShp_kSuppNF {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt) {u : ℕ} (hu : u ≤ 2 * prefixQTot b qStart qs + 2)
    {Γ' : List (Ty (atomicSig ℓ Pt))} (qInst nIO : ℕ) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
      (fun ρ : Env (stepCtx S ℓ Pt Γ') =>
        Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) (ρ.get (.succ .zero)) ∧
        PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)) ∧
        KindGsInv S ℓ (ρ.get (.succ .zero)) ∧ GsTight S ℓ u (ρ.get (.succ .zero)))
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
        (onlineClampedBudget b) qStart qInst qep (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))
      (fun _ y => PrefixStateSem S ℓ b qStart (u + 1) y.2 →
        Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (u + 1)) y.2 ∧ GsTight S ℓ (u + 1) y.2) := by
  let k := 2 * u
  have h144 := four_qTot_add_five_le_144 H
  let PPre : Env (stepCtx S ℓ Pt Γ') → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) (ρ.get (.succ .zero)) ∧
    PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)) ∧
    KindGsInv S ℓ (ρ.get (.succ .zero)) ∧ GsTight S ℓ u (ρ.get (.succ .zero))
  have hShp4 : ∀ ρ, PPre ρ → StepShpPre S ℓ Pt k (envHd (envTl ρ)) := fun ρ hp => by
    rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact stepShpPre_of_prefixReach hp.1 hp.2.1 hp.2.2.2
  let RT : Env (trkCtx S ℓ Pt Γ') → (sessHTy ℓ Pt).denote → Prop := fun _ sh => SessArmOK ℓ k sh
  let QA : Env (armCtx S ℓ Pt Γ') → (stepOutT ℓ Pt).denote → Prop := fun _ y =>
    (GsWFW (k + 1) y.2.1 → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) y.2.1) ∧
    GsListLenLe (2 * u + 1) y.2.1 ∧
    (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) (sessHTy ℓ Pt) (kindSessHShp ℓ (2 * u + 1)) y.2.2)
  have hGsLen : ∀ ρ4 : Env (armCtx S ℓ Pt Γ'),
      StepArmPre (MP := MP) PPre RT (onlineClampedBudget b) qStart ρ4 →
      GsListLenLe (2 * u) (envHd (envTl ρ4)).1 := fun ρ4 h4 => by
    rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
    obtain ⟨hP, htop, hpo, hinr, -⟩ := (stepArmPre_cons (MP := MP) PPre RT (onlineClampedBudget b) qStart sh act po top ρ).1 h4
    obtain ⟨hmem, hgsOpt⟩ := appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ _ act (hpo.symm.trans hinr)
    subst htop; have hd' := (hP.1.1.2.2.2.1.2 _ hmem).2.2.2.2.2; rw [hgsOpt] at hd'
    exact gsListLenLe_of_prefixGs hd'
  have hArm4 : ∀ ρ4 : Env (armCtx S ℓ Pt Γ'),
      StepArmPre (MP := MP) PPre RT (onlineClampedBudget b) qStart ρ4 →
      ArmShpIn ℓ k (envHd (envTl ρ4)).1 (envHd ρ4) := fun ρ4 h4 =>
    armShpIn_of_stepArmPre (MP := MP) (onlineClampedBudget b) qStart k PPre hShp4 ρ4 h4
  have hSh2 : ∀ ρ4 : Env (armCtx S ℓ Pt Γ'),
      StepArmPre (MP := MP) PPre RT (onlineClampedBudget b) qStart ρ4 →
      SessArmOK ℓ (2 * u) (envHd ρ4) := fun ρ4 h4 => by
    rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
    exact ((stepArmPre_cons _ _ _ _ _ _ _ _ _).1 h4).2.2.2.2
  refine stepGenC_KSuppNF_of_arms (onlineClampedBudget b) qStart qInst qep PPre _ RT QA
    (fun ans po top ρ hP htop hpo hinl _ => inlRetE_prefixReachShp _ _ ans po top ρ hP.1 hP.2.2.2 htop hpo hinl)
    (trackE_shp_step hWin (onlineClampedBudget b) qStart k PPre hShp4) ?_ ?_ ?_ ?_
  · refine (KSuppNF.and
      (trArmShp (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (hWin := hWin) (cap := 2 ^ 17)
        k qInst (min qep (qInst + 4)) le_rfl (by omega) _ _ (.fst .v2) .v1 .v0
        (KESuppNF.of_qFree rfl fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩; exact hArm4 (.cons sh (.cons act ρ2)) hp5.1))
      (trArm_len_and_sh hWin qInst (min qep (qInst + 4)) u
        (KESuppNF.of_qFree rfl fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩; exact hGsLen (.cons sh (.cons act ρ2)) hp5.1)
        (KESuppNF.of_qFree rfl fun ρ5 hp5 => by rcases ρ5 with _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩; exact hSh2 (.cons sh (.cons act ρ2)) hp5.1))).conseq
      (fun _ h => h) fun _ _ _ ⟨h1, h2⟩ => ⟨h1.1, h2.1, h2.2⟩
  · refine (KSuppNF.and
      (chArmShp (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (hWin := hWin) (cap := 2 ^ 17)
        k qInst (min qep (qInst + 4)) le_rfl (by omega) _ _ (.fst .v3) .v2 .v0
        (KESuppNF.of_qFree rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩; exact hArm4 (.cons sh (.cons act ρ2)) hp6.1.1))
      (chArm_len_and_sh hWin qInst (min qep (qInst + 4)) u
        (KESuppNF.of_qFree rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩; exact hGsLen (.cons sh (.cons act ρ2)) hp6.1.1)
        (KESuppNF.of_qFree rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩; exact hSh2 (.cons sh (.cons act ρ2)) hp6.1.1))).conseq
      (fun _ h => h) fun _ _ _ ⟨h1, h2⟩ => ⟨h1.1, h2.1, h2.2⟩
  · refine (KSuppNF.and
      (recvTailShp_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (hWin := hWin) (cap := 2 ^ 17)
        k qInst (min qep (qInst + 4)) le_rfl (by omega) _ _ (.fst .v3) .v2 .v0
        (KESuppNF.of_qFree rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩; exact hArm4 (.cons sh (.cons act ρ2)) hp6.1.1))
      (recvTail_len_and_sh hWin qInst (min qep (qInst + 4)) u
        (KESuppNF.of_qFree rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩; exact hGsLen (.cons sh (.cons act ρ2)) hp6.1.1)
        (KESuppNF.of_qFree rfl fun ρ6 hp6 => by rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩; exact hSh2 (.cons sh (.cons act ρ2)) hp6.1.1)
        (KESuppNF.of_qFree rfl fun _ _ => trivial))).conseq
      (fun _ h => h) fun _ _ _ ⟨h1, h2⟩ => ⟨h1.1, h2.1, h2.2⟩
  · intro y ρ4 h4 hQA hSemOut
    rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
    obtain ⟨hP, htop, hpo, hinr, -⟩ := (stepArmPre_cons _ _ _ _ sh act po top ρ).1 h4
    refine finRetE_prefixReachShp (onlineClampedBudget b) b qStart y
      (.cons sh (.cons act (.cons po (.cons top ρ)))) hP.1 hP.2.2.2 htop hpo hinr hSemOut
      (fun hgw => ⟨sat_prefixGs_of_gsShpK_and_len (hQA.1 hgw) (gsListLenLe_mono (by omega) hQA.2.1),
        sat_mono (aEnc ℓ Pt) _ _ _ _ (gsShpK_le ℓ Pt (by omega)) (hQA.1 hgw)⟩)
      fun hsh => by rw [prefixSessHWalkShp_eq_kindSessHShp]; exact sat_mono (aEnc ℓ Pt) _ _ _ _ (kindSessHShp_le ℓ (by omega)) (hQA.2.2 hsh)

attribute [local irreducible] haltedStepLocalSmGenC in
/-- **Unconditional tight walker shape preservation** (`prefixReachShp u ∧ GsTight u →
prefixReachShp (u + 1) ∧ GsTight (u + 1)`, ZERO extra numeric hypotheses across `64 ≤ w ≤ 192`). -/
theorem haltedStepLocalSmGenC_prefixReachShp_tight {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {S : Setup} {ℓ qep w n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hA : MPrimGuardOn A)
    {u : ℕ} (hu : u ≤ 2 * prefixQTot b qStart qs + 2)
    {Γ' : List (Ty (atomicSig ℓ Pt))} :
    let qInst := Finset.sup (Finset.range qStart) qs
    let nIO := sessionIOBound ℓ qep n
    PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun ρ : Env (stepCtx S ℓ Pt Γ') =>
        Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) (ρ.get (.succ .zero)) ∧
        PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)) ∧
        KindGsInv S ℓ (ρ.get (.succ .zero)) ∧ GsTight S ℓ u (ρ.get (.succ .zero)))
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
        (onlineClampedBudget b) qStart qInst qep (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))
      (fun _ y => Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO (u + 1)) y.2 ∧ GsTight S ℓ (u + 1) y.2) := by
  intro qInst nIO
  have h144 := four_qTot_add_five_le_144 H
  let PPre : Env (stepCtx S ℓ Pt Γ') → Prop := fun ρ =>
    Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) (ρ.get (.succ .zero)) ∧
    PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)) ∧
    KindGsInv S ℓ (ρ.get (.succ .zero)) ∧ GsTight S ℓ u (ρ.get (.succ .zero))
  have hSemStep := haltedStepLocalSm_prefixSmSem S ℓ MP qep w hWin hA b qStart qInst u (by omega)
    (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0) rfl rfl rfl (P := PPre)
    (fun _ hp => hp.2.1) (fun _ hp => hp.2.2.1)
  have hArmImpP := pSuppNF_of_kSuppNF_sameKeySessNoQ (2 ^ 17) hA
    (sameKeySessNoQ_haltedStepLocalSmGenC (onlineClampedBudget b) qStart qInst qep
      (Γ := stepCtx S ℓ Pt Γ') .v1 (.fst .v0) (.snd .v0))
    (haltedStepLocalSmGenC_prefixReachShp_kSuppNF MP hWin H hu qInst nIO)
  exact fun ρ hp y hy => hArmImpP ρ hp y hy (hSemStep ρ hp y hy).1

end StepWalkerShp

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDDr

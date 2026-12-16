/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Guard  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.WireBijIso  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group

/-!
# Session-Step Semantic & Answer Closers (`HaltedPrefixSmSem`)

Supplies the Track-B `PSuppNF` closers for both session-query branches of
`prefixHandlePreHalted` and `prefixHandlePostHalted`: query-free interface swap
(`SameKeySessNoQ` / `SameOpComp`), local halted DR step (`haltedStepLocalSmGenC`),
and promoted external session step (`extSmStepHaltedC`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum ramTime)
open _root_.MainSecurity.RAMBound (ramQueryIOK ramTime0 ramTimeK)
open _root_.SignalPqxdh (QueryBudget Setup keyIndSpec)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey maxForwardJumps)
open _root_.CryptoGames.SM (RecvResult)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit)
open CryptoVerification.E2E.Abstract (sessionAnsSlack sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.Costed (E2ESessionTag E2EUnifBase e2eOps e2eSig)
open CryptoVerification.E2E.Costed renaming smQT → e2eSmQT
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (B BV256 BV512 Comp Env Expr GhostStT Iface Ops Sig Ty UniformSamplerTag
  Var anyML atomicBaseSamplers atomicE2EOps atomicSig consumeFirstML e2eKeyIndTargetIface
  e2eSessionTargetIface findML foldML iterM liftRen mapML recvResultDec smQT smRT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drDlArmC drIjArmC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (emptyTargetE2EIface liftE2ECoinComp
  liftE2EExpr liftSampleComp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps haltedStepLocalSmGenC
  mkHaltedDrStepOps)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT atomicSmRT
  finishLocalSmE2EE finishLocalSmInTy prepLocalSmE2EE prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted dlCoreUnlifted
  e2eDlArgT e2eR1T e2eR2T e2eR3T e2eTTop haltedDrCrArmC haltedDrDlArmC haltedDrIjArmC
  haltedDrRecvTailC ijCoreUnlifted runLiftedCrCore runLiftedDlCore runLiftedIjCore smRecvTailTy
  wk5Ren wk6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC
  haltedDrTrArmC sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (prependHonestWireAtomicE sessHTy
  stepKemFailSendAtomicC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy extSmStepHaltedC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp lift1Comp liftSessionComp)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux renaming liftE2EExpr → liftE2EAux
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listSetE)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eInstMetaTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bindV caseOptV eLet letV v)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (bhE2EInstIkACorrE extSmStepC forwardExtSmC
  isBobAcceptSmRE)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (drvBase drvCorrPrins drvInstMeta drvInsts
  drvRevSpks drvSetInstMetaE imBobAccepted)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux renaming listGetOptE → startListGetOptE,
  listSetE → startListSetE
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy
  liftTy_denote_eq liftVal liftVal_heq liftVar renComp renExpr wk1Comp wk1Ren)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge renaming
  liftRen → liftRenASB
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (KemTrackOpEmbed
  honestExchangeFailsC issue1275FixEsC nextKemCandC swapChunk64StepC)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eAnsFwd e2eToP modelRawTbl
  modelRawTbl_isSome)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprimTightBudget)
open Computational.Proofs.WordRAM.Compile.CompIter (iterM_succ')
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn simulateQ_ansGuard_run)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (caseOpt_inv
  foldr_set_len_aux foldr_set_mem_aux ite_inv mem_gsupp_caseOpt_none mem_gsupp_caseOpt_some
  mem_gsupp_ite_false mem_gsupp_ite_true mem_gsupp_of_comp_eq mem_gsupp_wk1 qFree_renExpr)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred e2eOpGuardCap
  prefixLiftAnsPred prefixLiftAnsPred_of_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (GsTransWF KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (GsWFW KindAnsSemSm
  KindReachSem ShTrackWF appLiftPrep_inl_ans appLiftPrep_inr_mem chArmC_ans_none drRecvTailReachNF
  get_wk6Ren haltedDrChStep_gs_cl5 haltedDrTrStep_gs_cl5 trArmC_ans_none trackE_shTrackWF)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem (chArmGsTransWF
  crArmGsTransWF dlArmGsTransWF ijArmGsTransWF trArmGsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (get_wk5Ren gsWFW_sat_ghostSt)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF KESuppNF.of_qFree
  KESuppNF.pair KSuppNF KSuppNF.caseOpt KSuppNF.ite KSuppNF.renComp KSuppNF.ret)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (answersIn_restrictHonest_comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed (drReceiveSemNF_full)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (lowerKindC_renameM
  renComp_eq_renameM renExpr_eq_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (finRetE_eval_fst
  kindAnsSemSm_of_none kindAnsSemSm_of_recvAnsWF stepAns_inl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC pureifyComp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem (stepReach_fin stepReach_inl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO StepArmPre armCtx finRetE
  inlRetE nInstOf outT prepE prepOutAT stOps stepArmPre_cons stepCtx stepGenC_KSuppNF_of_arms
  stepOutT topE topT)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
  (prefixHandleAnsPost_guard_dflt prefixQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (CSuppNF PSuppNF
  compUnInl_wireEval liftE_eq_ret_of_qFree lowerPrefixOpC lowerPrefixOpC_bind
  lowerPrefixOpC_caseOpt_of_qFree lowerPrefixOpC_caseSum_of_qFree lowerPrefixOpC_ite_of_qFree
  lowerPrefixOpC_ret_of_qFree prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixAnsSemSm
  PrefixHandleAnsPost PrefixKeyLenInv PrefixStateSem prefixAnsShpSm prefixReachShp
  prefixReachShp_le prefixStateSem_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface e2eKeyIndTargetIfaceR hwPos
  isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionTargetIfaceR prefixLiftIface
  prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest SessHonestAns
  sessAnsWordWF_imp_bhAnsWordWFSat sessHonestAnsBudget)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionAnsFwd e2eSessionToQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (restrictHonest)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (vector_bv8_length)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons
  wireEval_renameM)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl gsupp_inlR_eq gsupp_wireCoins_eq
  mem_gsupp_bind_iff mem_gsupp_query_iff)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)

/-! ## §1. Query-Free Interface Swap (`SameKeySessNoQ` / `SameOpComp`, `KSuppNF` → `PSuppNF`) -/

section InterfaceSwap

/-- Inner `withOpQ` interface of `compKindIface S ℓ Pt MP w hw0` (before `Iface.addRest`). -/
abbrev kindOpIface (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) :
    Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + keyIndSpec S)) :=
  let I_rs := e2eKeyIndTargetIfaceR S ℓ Pt w hw0
  withOpQ I_rs (modelE ℓ Pt (keyIndSpec S)) (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl I_rs)

/-- Compositional `liftC ∘ reSampC` lowering onto `kindOpIface S ℓ Pt MP w hw0`. -/
@[expose] def lowerKindOpC (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) Γ t :=
  let I_rs := e2eKeyIndTargetIfaceR S ℓ Pt w hw0
  liftC I_rs (modelE ℓ Pt (keyIndSpec S)) (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl I_rs)
    (reSampC (atomicSampFn ℓ Pt w hw0) c)

theorem gsupp_lowerKindC_eq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t) (ρ : Env Γ) :
    gsupp (compKindIface S ℓ Pt MP w hw0) A (wireEval (lowerKindC S ℓ MP w hw0 c) ρ) =
      gsupp (kindOpIface S ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerKindOpC S ℓ Pt MP w hw0 c) ρ) := by
  dsimp only [lowerKindC, pureifyComp, lowerKindOpC]
  rw [compUnInl_wireEval, compUnInl_wireEval]
  exact gsupp_inlR_eq _ _ A _ ρ

/-- Active `MPrimG` answer guard condition on `A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)`. -/
@[expose] def MPrimGuardOn {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {w : ℕ} {hw0 : 0 < w} (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) : Prop :=
  ∀ (o : (KO ℓ MP).Op) (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true)
    (x : ((KO ℓ MP).dom o).denote)
    (y : (((modelRawTbl ℓ Pt (SessG ℓ) MP o).get ho).raw).denote),
    A (.inl (.inl ⟨o, ho⟩)) x y →
      isNonHmacE2EOp o = true →
        ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => e2eOpGuardCap ℓ o)
          ((prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl ⟨o, ho⟩)) x)
          ((prefixWireBij ℓ Pt MP w hw0).ansFwd (.inl (.inl ⟨o, ho⟩)) x y)

theorem mprimGuardOn_prefixLiftAnsPred (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (capM capS : ℕ) :
    MPrimGuardOn (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) :=
  fun _ _ _ _ h => h

/-- Pullback of `MPrimSessHonest ℓ` along `prefixWireBij` onto `prefixLiftIface`. -/
@[expose] def prefixHonestAnsPred (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    AnsPred (prefixLiftIface ℓ Pt MP w hw0) :=
  fun g x y =>
    MPrimSessHonest ℓ ((prefixWireBij ℓ Pt MP w hw0).toQ g x)
      ((prefixWireBij ℓ Pt MP w hw0).ansFwd g x y)

private theorem shortAnsAt_sum_inl_iff {ιP ι₁ ι₂ : Type}
    {P : OracleSpec ιP} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec P.Domain] [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : P.Domain, P.Range q)]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    (C : ℕ) (pq : P.Domain) (r : P.Range pq) :
    ShortAnsAt (P + W₁) (fun _ => C) (.inl pq) r ↔
      ShortAnsAt (P + W₂) (fun _ => C) (.inl pq) r :=
  Iff.rfl

theorem mprimGuardOn_prefixHonestAnsPred (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    MPrimGuardOn (prefixHonestAnsPred ℓ Pt MP w hw0) := by
  intro o ho x y hA
  have hShort :
      ShortAnsAt (MPrimG ℓ Pt + SessG ℓ)
        (ansBudgetSum (mprimTightBudget ℓ) (fun _ => 18 * ℓ + 2 ^ 26))
        ((prefixWireBij ℓ Pt MP w hw0).toQ (.inl (.inl ⟨o, ho⟩)) x)
        ((prefixWireBij ℓ Pt MP w hw0).ansFwd (.inl (.inl ⟨o, ho⟩)) x y) := by
    let pq := e2eToP ℓ Pt (SessG ℓ) MP (e2eSessionTargetIfaceR ℓ Pt w hw0) (.inl ⟨o, ho⟩) x
    let r := e2eAnsFwd ℓ Pt (SessG ℓ) MP (e2eSessionTargetIfaceR ℓ Pt w hw0) (.inl ⟨o, ho⟩) x y
    have hP : ShortAnsAt (MPrimG ℓ Pt) (mprimTightBudget ℓ) pq r := hA
    unfold ShortAnsAt at hP ⊢; dsimp only [ansBudgetSum]
    change (false :: BitCodec.encode (⟨pq, r⟩ : Σ q', (MPrimG ℓ Pt).Range q')).length ≤
      (false :: BitCodec.encode pq).length + mprimTightBudget ℓ pq
    simp only [List.length_cons]; omega
  exact prefixLiftAnsPred_of_shortAnsAt MP hw0 (capM := 9 * ℓ + 2 ^ 23)
    (capS := 18 * ℓ + 2 ^ 26) (bSess := 18 * ℓ + 2 ^ 26) le_rfl le_rfl
    (.inl (.inl ⟨o, ho⟩)) x y hShort trivial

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
  intro hnh
  have hSp := hA o hoP x yP hAp hnh
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact nomatch hoK
  all_goals cases eq_of_heq hy; exact (shortAnsAt_sum_inl_iff (e2eOpGuardCap ℓ _) _ _).1 hSp

private theorem qFree_sess_eq_kind (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (KO ℓ MP) Γ t),
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      simp only [qFree, modelRawTbl_isSome, qFree_sess_eq_kind S ℓ Pt MP a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => qFree_sess_eq_kind S ℓ Pt MP a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      simp only [qFree, qFree_sess_eq_kind S ℓ Pt MP a, qFree_sess_eq_kind S ℓ Pt MP b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      simp only [qFree, qFree_sess_eq_kind S ℓ Pt MP a, qFree_sess_eq_kind S ℓ Pt MP b,
        qFree_sess_eq_kind S ℓ Pt MP c]

/-- Structural correspondence between `kindOpIface` and `prefixOpIface` computations whose `.query`
nodes are exclusively tabled primitive ops `.inl ⟨o, ho⟩`. -/
inductive SameOpComp {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {w : ℕ} {hw0 : 0 < w} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)},
      Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) Γ t →
      Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) Γ t → Prop
  | ret {Γ t} (e : Expr (KO ℓ MP) Γ t) : SameOpComp (.ret e) (.ret e)
  | sample {Γ} (s : (atomicBaseSamplers ℓ Pt).Samp)
      (e : Expr (KO ℓ MP) Γ ((atomicBaseSamplers ℓ Pt).sDom s)) :
      SameOpComp (t := (atomicBaseSamplers ℓ Pt).sTy s)
        (Comp.sample (I := kindOpIface S ℓ Pt MP w hw0) s e)
        (Comp.sample (I := prefixOpIface ℓ Pt MP w hw0) s e)
  | query_op {Γ t} (o : (KO ℓ MP).Op)
      (hoK : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
      (hoP : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true)
      (hK : ((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get hoK).raw = t)
      (hP : ((modelRawTbl ℓ Pt (SessG ℓ) MP o).get hoP).raw = t)
      (e : Expr (KO ℓ MP) Γ ((KO ℓ MP).dom o)) :
      SameOpComp
        (castComp hK (Comp.query (I := kindOpIface S ℓ Pt MP w hw0) (.inl ⟨o, hoK⟩) e))
        (castComp hP (Comp.query (I := prefixOpIface ℓ Pt MP w hw0) (.inl ⟨o, hoP⟩) e))
  | bind {Γ a b} {cK cP kK kP} :
      SameOpComp (Γ := Γ) (t := a) cK cP → SameOpComp (Γ := a :: Γ) (t := b) kK kP →
      SameOpComp (.bind cK kK) (.bind cP kP)
  | ite {Γ t} (b : Expr (KO ℓ MP) Γ .bool) {cK cP dK dP} :
      SameOpComp (Γ := Γ) (t := t) cK cP → SameOpComp (Γ := Γ) (t := t) dK dP →
      SameOpComp (.ite b cK dK) (.ite b cP dP)
  | caseOpt {Γ a t} (e : Expr (KO ℓ MP) Γ (.opt a)) {nK nP sK sP} :
      SameOpComp (Γ := Γ) (t := t) nK nP → SameOpComp (Γ := a :: Γ) (t := t) sK sP →
      SameOpComp (.caseOpt e nK sK) (.caseOpt e nP sP)
  | caseSum {Γ a b t} (e : Expr (KO ℓ MP) Γ (.sum a b)) {lK lP rK rP} :
      SameOpComp (Γ := a :: Γ) (t := t) lK lP → SameOpComp (Γ := b :: Γ) (t := t) rK rP →
      SameOpComp (.caseSum e lK rK) (.caseSum e lP rP)
  | iter {Γ t} (n : ℕ) (e : Expr (KO ℓ MP) Γ t) {bK bP} :
      SameOpComp (Γ := t :: Γ) (t := t) bK bP → SameOpComp (.iter n e bK) (.iter n e bP)
  | findM {Γ a} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {pK pP} :
      SameOpComp (Γ := a :: Γ) (t := .bool) pK pP → SameOpComp (.findM K l pK) (.findM K l pP)
  | anyM {Γ a} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {pK pP} :
      SameOpComp (Γ := a :: Γ) (t := .bool) pK pP → SameOpComp (.anyM K l pK) (.anyM K l pP)
  | mapM {Γ a b} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {fK fP} :
      SameOpComp (Γ := a :: Γ) (t := b) fK fP → SameOpComp (.mapM K l fK) (.mapM K l fP)
  | consumeFirstM {Γ a} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {pK pP}
      (mk : Expr (KO ℓ MP) (a :: Γ) a) :
      SameOpComp (Γ := a :: Γ) (t := .bool) pK pP →
      SameOpComp (.consumeFirstM K l pK mk) (.consumeFirstM K l pP mk)
  | foldM {Γ a b} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) (z : Expr (KO ℓ MP) Γ b) {fK fP} :
      SameOpComp (Γ := a :: b :: Γ) (t := b) fK fP →
      SameOpComp (.foldM K l z fK) (.foldM K l z fP)

theorem SameOpComp.renameM {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) Γ t}
    {cP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) Γ t}
    (h : SameOpComp cK cP) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    SameOpComp (cK.renameM ξ) (cP.renameM ξ) := by
  induction h generalizing Δ with
  | ret e => exact .ret _
  | sample s e => exact .sample s _
  | query_op o hoK hoP hK hP e =>
      have h1 :
          (castComp hK (Comp.query (I := kindOpIface S ℓ Pt MP w hw0) (.inl ⟨o, hoK⟩) e)).renameM ξ =
            castComp hK (Comp.query (I := kindOpIface S ℓ Pt MP w hw0) (.inl ⟨o, hoK⟩) (e.renameM ξ)) := by
        cases hK; rfl
      have h2 :
          (castComp hP (Comp.query (I := prefixOpIface ℓ Pt MP w hw0) (.inl ⟨o, hoP⟩) e)).renameM ξ =
            castComp hP (Comp.query (I := prefixOpIface ℓ Pt MP w hw0) (.inl ⟨o, hoP⟩) (e.renameM ξ)) := by
        cases hP; rfl
      exact h1.symm ▸ h2.symm ▸ .query_op o hoK hoP hK hP (e.renameM ξ)
  | bind _ _ ih1 ih2 => exact .bind (ih1 ξ) (ih2 (liftRen ξ))
  | ite _ _ _ ih1 ih2 => exact .ite _ (ih1 ξ) (ih2 ξ)
  | caseOpt _ _ _ ih1 ih2 => exact .caseOpt _ (ih1 ξ) (ih2 (liftRen ξ))
  | caseSum _ _ _ ih1 ih2 => exact .caseSum _ (ih1 (liftRen ξ)) (ih2 (liftRen ξ))
  | iter n _ _ ih => exact .iter n _ (ih (liftRen ξ))
  | findM K _ _ ih => exact .findM K _ (ih (liftRen ξ))
  | anyM K _ _ ih => exact .anyM K _ (ih (liftRen ξ))
  | mapM K _ _ ih => exact .mapM K _ (ih (liftRen ξ))
  | consumeFirstM K _ _ _ ih => exact .consumeFirstM K _ _ (ih (liftRen ξ))
  | foldM K _ _ _ ih => exact .foldM K _ _ (ih (liftRen (liftRen ξ)))

private theorem sameOpComp_guardQ {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (KO ℓ MP) Γ t)
    {cK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) Γ t}
    {cP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) Γ t}
    (hc : SameOpComp cK cP) :
    SameOpComp (guardQ (modelRawTbl ℓ Pt (keyIndSpec S) MP) e cK)
      (guardQ (modelRawTbl ℓ Pt (SessG ℓ) MP) e cP) := by
  unfold guardQ; rw [qFree_sess_eq_kind S ℓ Pt MP e]; split_ifs
  · exact .ret e
  · exact hc

private theorem sameOpComp_tabled_op_tail {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (KO ℓ MP).Op)
    (hoK : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hoP : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true) :
    SameOpComp (Γ := (KO ℓ MP).dom o :: Γ) (t := (KO ℓ MP).cod o)
      (.bind (.query (I := kindOpIface S ℓ Pt MP w hw0) (.inl ⟨o, hoK⟩) (.var .zero))
        (.ret (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get hoK).postE Γ)))
      (.bind (.query (I := prefixOpIface ℓ Pt MP w hw0) (.inl ⟨o, hoP⟩) (.var .zero))
        (.ret (((modelRawTbl ℓ Pt (SessG ℓ) MP o).get hoP).postE Γ))) := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact nomatch hoK
  all_goals exact .bind (.query_op (MP := MP) _ hoK hoP rfl rfl (.var .zero)) (.ret _)

theorem sameOpComp_liftE (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (KO ℓ MP) Γ t),
      SameOpComp
        (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw0) (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl _) e)
        (liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) e)
  | _, _, .var v => .ret (.var v)
  | _, _, .unit => .ret .unit
  | _, _, .bool b => .ret (.bool b)
  | _, _, .nat n => .ret (.nat n)
  | _, _, .none => .ret .none
  | _, _, .nil => .ret .nil
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 a) (.ret _))
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 a)
        (.bind ((sameOpComp_liftE S ℓ Pt MP w hw0 b).renameM _) (.ret _)))
  | _, _, .ite c a b =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 c)
        (.ite (.var .zero) ((sameOpComp_liftE S ℓ Pt MP w hw0 a).renameM _)
          ((sameOpComp_liftE S ℓ Pt MP w hw0 b).renameM _)))
  | _, _, .caseOpt e n s =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 e)
        (.caseOpt (.var .zero) ((sameOpComp_liftE S ℓ Pt MP w hw0 n).renameM _)
          ((sameOpComp_liftE S ℓ Pt MP w hw0 s).renameM _)))
  | _, _, .caseSum e l r =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 e)
        (.caseSum (.var .zero) ((sameOpComp_liftE S ℓ Pt MP w hw0 l).renameM _)
          ((sameOpComp_liftE S ℓ Pt MP w hw0 r).renameM _)))
  | _, _, .letE e b =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 e)
        (sameOpComp_liftE S ℓ Pt MP w hw0 b))
  | _, _, .findB K l p =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 l)
        (.findM K (.var .zero) ((sameOpComp_liftE S ℓ Pt MP w hw0 p).renameM _)))
  | _, _, .anyB K l p =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 l)
        (.anyM K (.var .zero) ((sameOpComp_liftE S ℓ Pt MP w hw0 p).renameM _)))
  | _, _, .mapB K l f =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 l)
        (.mapM K (.var .zero) ((sameOpComp_liftE S ℓ Pt MP w hw0 f).renameM _)))
  | _, _, .foldrB K l z f =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 l)
        (.bind (.foldM K (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
          (.bind ((sameOpComp_liftE S ℓ Pt MP w hw0 z).renameM _)
            (.foldM K (.var (.succ .zero)) (.var .zero)
              ((sameOpComp_liftE S ℓ Pt MP w hw0 f).renameM _)))))
  | _, _, .tset m i a =>
      sameOpComp_guardQ _ (.bind (sameOpComp_liftE S ℓ Pt MP w hw0 m)
        (.bind ((sameOpComp_liftE S ℓ Pt MP w hw0 i).renameM _)
          (.bind ((sameOpComp_liftE S ℓ Pt MP w hw0 a).renameM _) (.ret _))))
  | _, _, .op o a => by
      have iha := sameOpComp_liftE S ℓ Pt MP w hw0 a
      dsimp only [liftE]
      by_cases hoK : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true
      · have hoP : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true := by
          rw [modelRawTbl_isSome] at hoK ⊢; exact hoK
        simp only [hoK, hoP, ↓reduceDIte]
        exact .bind iha (sameOpComp_tabled_op_tail o hoK hoP)
      · have hoKf : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = false := Bool.eq_false_iff.2 hoK
        have hoPf : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = false := by
          rw [modelRawTbl_isSome] at hoKf ⊢; exact hoKf
        simp only [hoKf, hoPf, Bool.false_eq_true, ↓reduceDIte]
        exact sameOpComp_guardQ _ (.bind iha (.ret _))

/-- Target-query-free structural identity between `e2eKeyIndTargetIface S ℓ Pt` and
`e2eSessionTargetIface ℓ Pt` computations (omitting `.query`). -/
inductive SameKeySessNoQ {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)},
      Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t →
      Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t → Prop
  | ret {Γ t} (e : Expr (KO ℓ MP) Γ t) : SameKeySessNoQ (.ret e) (.ret e)
  | sample {Γ} (s : (atomicBaseSamplers ℓ Pt).Samp)
      (e : Expr (KO ℓ MP) Γ ((atomicBaseSamplers ℓ Pt).sDom s)) :
      SameKeySessNoQ (t := (atomicBaseSamplers ℓ Pt).sTy s)
        (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) s e)
        (Comp.sample (I := e2eSessionTargetIface ℓ Pt) s e)
  | bind {Γ a b} {cK cP kK kP} :
      SameKeySessNoQ (Γ := Γ) (t := a) cK cP → SameKeySessNoQ (Γ := a :: Γ) (t := b) kK kP →
      SameKeySessNoQ (.bind cK kK) (.bind cP kP)
  | ite {Γ t} (b : Expr (KO ℓ MP) Γ .bool) {cK cP dK dP} :
      SameKeySessNoQ (Γ := Γ) (t := t) cK cP → SameKeySessNoQ (Γ := Γ) (t := t) dK dP →
      SameKeySessNoQ (.ite b cK dK) (.ite b cP dP)
  | caseOpt {Γ a t} (e : Expr (KO ℓ MP) Γ (.opt a)) {nK nP sK sP} :
      SameKeySessNoQ (Γ := Γ) (t := t) nK nP → SameKeySessNoQ (Γ := a :: Γ) (t := t) sK sP →
      SameKeySessNoQ (.caseOpt e nK sK) (.caseOpt e nP sP)
  | caseSum {Γ a b t} (e : Expr (KO ℓ MP) Γ (.sum a b)) {lK lP rK rP} :
      SameKeySessNoQ (Γ := a :: Γ) (t := t) lK lP → SameKeySessNoQ (Γ := b :: Γ) (t := t) rK rP →
      SameKeySessNoQ (.caseSum e lK rK) (.caseSum e lP rP)
  | iter {Γ t} (n : ℕ) (e : Expr (KO ℓ MP) Γ t) {bK bP} :
      SameKeySessNoQ (Γ := t :: Γ) (t := t) bK bP → SameKeySessNoQ (.iter n e bK) (.iter n e bP)
  | findM {Γ a} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {pK pP} :
      SameKeySessNoQ (Γ := a :: Γ) (t := .bool) pK pP → SameKeySessNoQ (.findM K l pK) (.findM K l pP)
  | anyM {Γ a} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {pK pP} :
      SameKeySessNoQ (Γ := a :: Γ) (t := .bool) pK pP → SameKeySessNoQ (.anyM K l pK) (.anyM K l pP)
  | mapM {Γ a b} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {fK fP} :
      SameKeySessNoQ (Γ := a :: Γ) (t := b) fK fP → SameKeySessNoQ (.mapM K l fK) (.mapM K l fP)
  | consumeFirstM {Γ a} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) {pK pP}
      (mk : Expr (KO ℓ MP) (a :: Γ) a) :
      SameKeySessNoQ (Γ := a :: Γ) (t := .bool) pK pP →
      SameKeySessNoQ (.consumeFirstM K l pK mk) (.consumeFirstM K l pP mk)
  | foldM {Γ a b} (K : ℕ) (l : Expr (KO ℓ MP) Γ (.list a)) (z : Expr (KO ℓ MP) Γ b) {fK fP} :
      SameKeySessNoQ (Γ := a :: b :: Γ) (t := b) fK fP →
      SameKeySessNoQ (.foldM K l z fK) (.foldM K l z fP)

theorem sameOpComp_lower_of_sameKeySessNoQ {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {cP : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    (h : SameKeySessNoQ cK cP) :
    SameOpComp (lowerKindOpC S ℓ Pt MP w hw0 cK) (lowerPrefixOpC ℓ Pt MP w hw0 cP) := by
  induction h with
  | ret e => exact sameOpComp_liftE S ℓ Pt MP w hw0 e
  | bind _ _ ih1 ih2 => exact .bind ih1 ih2
  | sample s e =>
      by_cases hqP : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true
      · have hqK : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true :=
          (qFree_sess_eq_kind S ℓ Pt MP e).symm.trans hqP
        have hLK : lowerKindOpC S ℓ Pt MP w hw0
            (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) s e) =
            Comp.sample (I := kindOpIface S ℓ Pt MP w hw0) s e := by
          dsimp only [lowerKindOpC, reSampC, liftC, noStbl, Option.isSome]
          exact (dite_eq_right_iff.2 fun h => absurd h Bool.false_ne_true).trans
            (ite_eq_left_iff.2 fun h => absurd hqK h)
        have hLP : lowerPrefixOpC ℓ Pt MP w hw0
            (Comp.sample (I := e2eSessionTargetIface ℓ Pt) s e) =
            Comp.sample (I := prefixOpIface ℓ Pt MP w hw0) s e := by
          dsimp only [lowerPrefixOpC, reSampC, liftC, noStbl, Option.isSome]
          exact (dite_eq_right_iff.2 fun h => absurd h Bool.false_ne_true).trans
            (ite_eq_left_iff.2 fun h => absurd hqP h)
        exact hLK.symm ▸ hLP.symm ▸ .sample s e
      · have hqK : ¬ qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) e = true :=
          fun h => hqP ((qFree_sess_eq_kind S ℓ Pt MP e).trans h)
        have hLK : lowerKindOpC S ℓ Pt MP w hw0
            (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) s e) =
            .bind (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw0) (modelE ℓ Pt (keyIndSpec S))
              (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl _) e)
              (Comp.sample (I := kindOpIface S ℓ Pt MP w hw0) s (.var .zero)) := by
          dsimp only [lowerKindOpC, reSampC, liftC, noStbl, Option.isSome]
          exact (dite_eq_right_iff.2 fun h => absurd h Bool.false_ne_true).trans
            (ite_eq_right_iff.2 fun h => absurd h hqK)
        have hLP : lowerPrefixOpC ℓ Pt MP w hw0
            (Comp.sample (I := e2eSessionTargetIface ℓ Pt) s e) =
            .bind (liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
              (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) e)
              (Comp.sample (I := prefixOpIface ℓ Pt MP w hw0) s (.var .zero)) := by
          dsimp only [lowerPrefixOpC, reSampC, liftC, noStbl, Option.isSome]
          exact (dite_eq_right_iff.2 fun h => absurd h Bool.false_ne_true).trans
            (ite_eq_right_iff.2 fun h => absurd h hqP)
        exact hLK.symm ▸ hLP.symm ▸ .bind (sameOpComp_liftE S ℓ Pt MP w hw0 e) (.sample s (.var .zero))
  | ite b _ _ ih1 ih2 =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP b]; split_ifs
      · exact .ite b ih1 ih2
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 b)
          (.ite (.var .zero) (ih1.renameM _) (ih2.renameM _))
  | caseOpt e _ _ ih1 ih2 =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP e]; split_ifs
      · exact .caseOpt e ih1 ih2
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 e)
          (.caseOpt (.var .zero) (ih1.renameM _) (ih2.renameM _))
  | caseSum e _ _ ih1 ih2 =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP e]; split_ifs
      · exact .caseSum e ih1 ih2
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 e)
          (.caseSum (.var .zero) (ih1.renameM _) (ih2.renameM _))
  | iter n e _ ih =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP e]; split_ifs
      · exact .iter n e ih
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 e) (.iter n (.var .zero) (ih.renameM _))
  | findM K l _ ih =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP l]; split_ifs
      · exact .findM K l ih
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 l) (.findM K (.var .zero) (ih.renameM _))
  | anyM K l _ ih =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP l]; split_ifs
      · exact .anyM K l ih
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 l) (.anyM K (.var .zero) (ih.renameM _))
  | mapM K l _ ih =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP l]; split_ifs
      · exact .mapM K l ih
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 l) (.mapM K (.var .zero) (ih.renameM _))
  | consumeFirstM K l mk _ ih =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP l, qFree_sess_eq_kind S ℓ Pt MP mk]; split_ifs
      · exact .consumeFirstM K l mk ih
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 l)
          (.bind (.mapM K (.var .zero)
              (.bind ((sameOpComp_liftE S ℓ Pt MP w hw0 mk).renameM _) (.ret _)))
            (.bind (.consumeFirstM K (.var .zero) _ (.bind (.ret _) (ih.renameM _))) (.ret _)))
  | foldM K l z _ ih =>
      dsimp only [lowerKindOpC, lowerPrefixOpC, reSampC, liftC]
      rw [qFree_sess_eq_kind S ℓ Pt MP l, qFree_sess_eq_kind S ℓ Pt MP z]; split_ifs
      · exact .foldM K l z ih
      · exact .bind (sameOpComp_liftE S ℓ Pt MP w hw0 l)
          (.bind ((sameOpComp_liftE S ℓ Pt MP w hw0 z).renameM _)
            (.foldM K (.var (.succ .zero)) (.var .zero) (ih.renameM _)))

private theorem mem_gsupp_castComp_iff {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {A₀ : AnsPred I₀} {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (h : t₁ = t₂) (c : Comp O₀ I₀ Γ t₁) (ρ : Env Γ) (y : t₂.denote) :
    y ∈ gsupp I₀ A₀ (wireEval (castComp h c) ρ) ↔
      (h.symm ▸ y) ∈ gsupp I₀ A₀ (wireEval c ρ) := by
  cases h; rfl

theorem gsupp_sameOpComp_subset {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (kindOpIface S ℓ Pt MP w hw0) Γ t}
    {cP : Comp (KO ℓ MP) (prefixOpIface ℓ Pt MP w hw0) Γ t}
    (h : SameOpComp cK cP) (ρ : Env Γ) :
    gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A) (wireEval cP ρ) ⊆
      gsupp (kindOpIface S ℓ Pt MP w hw0)
        (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK)) (wireEval cK ρ) := by
  induction h with
  | ret e => intro v hv; simpa [wireEval, gsupp] using hv
  | sample s e =>
      intro v hv
      have hP := gsupp_wireCoins_eq (I := prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        ((prefixOpIface ℓ Pt MP w hw0).smp.samp s (e.eval ρ))
      have hK := gsupp_wireCoins_eq (I := kindOpIface S ℓ Pt MP w hw0)
        (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK))
        ((kindOpIface S ℓ Pt MP w hw0).smp.samp s (e.eval ρ))
      exact Eq.mp (congrArg (v ∈ ·) (hP.trans hK.symm)) hv
  | query_op o hoK hoP hK hP e =>
      intro y hy
      let yP : (((modelRawTbl ℓ Pt (SessG ℓ) MP o).get hoP).raw).denote := hP.symm ▸ y
      let yK : (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get hoK).raw).denote := hK.symm ▸ y
      have hyA := (mem_gsupp_query_iff (AnsPred.inl A) (.inl ⟨o, hoP⟩) e ρ yP).1
        ((mem_gsupp_castComp_iff hP _ ρ y).1 hy)
      have hhyK : HEq yK y := by dsimp only [yK]; subst hK; rfl
      have hhyP : HEq yP y := by dsimp only [yP]; subst hP; rfl
      exact (mem_gsupp_castComp_iff hK _ ρ y).2
        ((mem_gsupp_query_iff (AnsPred.inl (compKindAnsPred S ℓ Pt MP w hw0 capK))
          (.inl ⟨o, hoK⟩) e ρ yK).2
          (mprimGuardOn_imp_compKindAnsPred capK hA o hoK hoP (e.eval ρ) yK yP
            (hhyK.trans hhyP.symm) hyA))
  | bind _ _ ih1 ih2 =>
      intro v hv; dsimp only [wireEval] at hv ⊢; rw [mem_gsupp_bind_iff] at hv ⊢
      obtain ⟨x, hx, hv'⟩ := hv; exact ⟨x, ih1 ρ hx, ih2 (.cons x ρ) hv'⟩
  | ite b _ _ ih1 ih2 =>
      dsimp only [wireEval]; cases b.eval ρ; exact ih2 ρ; exact ih1 ρ
  | caseOpt e _ _ ih1 ih2 =>
      dsimp only [wireEval]; cases e.eval ρ with
      | none => exact ih1 ρ
      | some x => exact ih2 (.cons x ρ)
  | caseSum e _ _ ih1 ih2 =>
      dsimp only [wireEval]; cases e.eval ρ with
      | inl x => exact ih1 (.cons x ρ)
      | inr x => exact ih2 (.cons x ρ)
  | iter n e _ ih =>
      dsimp only [wireEval]; generalize e.eval ρ = a
      induction n generalizing a with
      | zero => intro v hv; simpa [iterM, gsupp] using hv
      | succ k ihk =>
          intro v hv; rw [iterM_succ', mem_gsupp_bind_iff] at hv ⊢
          obtain ⟨x, hx, hv'⟩ := hv; exact ⟨x, ihk a hx, ih (.cons x ρ) hv'⟩
  | findM K l _ ih =>
      dsimp only [wireEval]; induction (l.eval ρ).take K with
      | nil => intro v hv; simpa [findML, gsupp] using hv
      | cons x xs ihxs =>
          intro v hv; dsimp only [findML] at hv ⊢; rw [mem_gsupp_bind_iff] at hv ⊢
          obtain ⟨b, hb, hv'⟩ := hv; refine ⟨b, ih (.cons x ρ) hb, ?_⟩
          cases b; exact ihxs hv'; simpa [gsupp] using hv'
  | anyM K l _ ih =>
      dsimp only [wireEval]; induction (l.eval ρ).take K with
      | nil => intro v hv; simpa [anyML, gsupp] using hv
      | cons x xs ihxs =>
          intro v hv; dsimp only [anyML] at hv ⊢; rw [mem_gsupp_bind_iff] at hv ⊢
          obtain ⟨b, hb, hv'⟩ := hv; refine ⟨b, ih (.cons x ρ) hb, ?_⟩
          cases b; exact ihxs hv'; simpa [gsupp] using hv'
  | mapM K l _ ih =>
      dsimp only [wireEval]; induction (l.eval ρ).take K with
      | nil => intro v hv; simpa [mapML, gsupp] using hv
      | cons x xs ihxs =>
          intro v hv; dsimp only [mapML] at hv ⊢; rw [mem_gsupp_bind_iff] at hv ⊢
          obtain ⟨y, hy, hv1⟩ := hv; rw [mem_gsupp_bind_iff] at hv1
          obtain ⟨ys, hys, hv2⟩ := hv1
          exact ⟨y, ih (.cons x ρ) hy, mem_gsupp_bind_iff.2 ⟨ys, ihxs hys, by simpa [gsupp] using hv2⟩⟩
  | consumeFirstM K l mk _ ih =>
      dsimp only [wireEval]; induction (l.eval ρ).take K with
      | nil => intro v hv; simpa [consumeFirstML, gsupp] using hv
      | cons x xs ihxs =>
          intro v hv; dsimp only [consumeFirstML] at hv ⊢; rw [mem_gsupp_bind_iff] at hv ⊢
          obtain ⟨b, hb, hv'⟩ := hv; refine ⟨b, ih (.cons x ρ) hb, ?_⟩
          cases b
          · change v ∈ gsupp _ _ (consumeFirstML _ _ xs >>= _) at hv' ⊢
            obtain ⟨z, hz, hv2⟩ := mem_gsupp_bind_iff.1 hv'
            exact mem_gsupp_bind_iff.2 ⟨z, ihxs hz, by simpa [gsupp] using hv2⟩
          · simpa [gsupp] using hv'
  | foldM K l z _ ih =>
      dsimp only [wireEval]; generalize z.eval ρ = acc
      induction (l.eval ρ).take K generalizing acc with
      | nil => intro v hv; simpa [foldML, gsupp] using hv
      | cons x xs ihxs =>
          intro v hv; dsimp only [foldML] at hv ⊢; rw [mem_gsupp_bind_iff] at hv ⊢
          obtain ⟨acc', hacc', hv'⟩ := hv
          exact ⟨acc', ih (.cons x (.cons acc ρ)) hacc', ihxs acc' hv'⟩

/-- **One-shot `KSuppNF` → `PSuppNF` interface-swap theorem** for target-query-free computations. -/
theorem pSuppNF_of_kSuppNF_sameKeySessNoQ {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w} (capK : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hA : MPrimGuardOn A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cK : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {cP : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    {R : Env Γ → t.denote → Prop}
    (hSame : SameKeySessNoQ cK cP)
    (hK : KSuppNF S ℓ MP w hw0 (compKindAnsPred S ℓ Pt MP w hw0 capK) P cK R) :
    PSuppNF ℓ Pt MP w hw0 A P cP R := by
  intro ρ hP y hy
  have hyK := gsupp_sameOpComp_subset capK hA (sameOpComp_lower_of_sameKeySessNoQ hSame) ρ hy
  rw [← gsupp_lowerKindC_eq] at hyK
  exact hK ρ hP y hyK

theorem SameKeySessNoQ.renComp {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cK : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    {cP : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    (h : SameKeySessNoQ cK cP) (ξ : ∀ {u}, Var Γ u → Var Δ u) :
    SameKeySessNoQ (renComp ξ cK) (renComp ξ cP) := by
  induction h generalizing Δ with
  | ret _ => exact .ret _
  | sample s _ => exact .sample s _
  | bind _ _ ih1 ih2 => exact .bind (ih1 ξ) (ih2 _)
  | ite _ _ _ ih1 ih2 => exact .ite _ (ih1 ξ) (ih2 ξ)
  | caseOpt _ _ _ ih1 ih2 => exact .caseOpt _ (ih1 ξ) (ih2 _)
  | caseSum _ _ _ ih1 ih2 => exact .caseSum _ (ih1 _) (ih2 _)
  | iter n _ _ ih => exact .iter n _ (ih _)
  | findM K _ _ ih => exact .findM K _ (ih _)
  | anyM K _ _ ih => exact .anyM K _ (ih _)
  | mapM K _ _ ih => exact .mapM K _ (ih _)
  | consumeFirstM K _ _ _ ih => exact .consumeFirstM K _ _ (ih _)
  | foldM K _ _ _ ih => exact .foldM K _ _ (ih _)

private theorem sameKeySessNoQ_liftE2ECoinComp {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ (emptyTargetE2EIface ℓ)) Γ t),
      SameKeySessNoQ
        (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl c)
        (liftE2ECoinComp (e2eSessionTargetIface ℓ Pt) rfl c)
  | _, _, .ret _ => .ret _
  | _, _, .bind c k => .bind (sameKeySessNoQ_liftE2ECoinComp c) (sameKeySessNoQ_liftE2ECoinComp k)
  | _, _, .ite _ t f => .ite _ (sameKeySessNoQ_liftE2ECoinComp t) (sameKeySessNoQ_liftE2ECoinComp f)
  | _, _, .caseOpt _ n s =>
      .caseOpt _ (sameKeySessNoQ_liftE2ECoinComp n) (sameKeySessNoQ_liftE2ECoinComp s)
  | _, _, .caseSum _ l r =>
      .caseSum _ (sameKeySessNoQ_liftE2ECoinComp l) (sameKeySessNoQ_liftE2ECoinComp r)
  | _, _, .query q _ => nomatch q
  | _, _, .sample s a => by rcases s with _ | _ | (_ | _) <;> exact .sample _ (liftE2EExpr a)
  | _, _, .iter K _ step => .iter K _ (sameKeySessNoQ_liftE2ECoinComp step)
  | _, _, .findM K _ p => .findM K _ (sameKeySessNoQ_liftE2ECoinComp p)
  | _, _, .anyM K _ p => .anyM K _ (sameKeySessNoQ_liftE2ECoinComp p)
  | _, _, .mapM K _ f => .mapM K _ (sameKeySessNoQ_liftE2ECoinComp f)
  | _, _, .consumeFirstM K _ p _ => .consumeFirstM K _ _ (sameKeySessNoQ_liftE2ECoinComp p)
  | _, _, .foldM K _ _ step => .foldM K _ _ (sameKeySessNoQ_liftE2ECoinComp step)

private theorem sameKeySessNoQ_appLiftC {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt} {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b)
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a)) :
    SameKeySessNoQ
      (appLiftC (e2eKeyIndTargetIface S ℓ Pt) rfl c argE)
      (appLiftC (e2eSessionTargetIface ℓ Pt) rfl c argE) :=
  .bind (.ret argE) ((sameKeySessNoQ_liftE2ECoinComp c).renComp _)

/-- Full syntactic query-freedom & structural correspondence of `haltedStepLocalSmGenC` between
`e2eKeyIndTargetIface S ℓ Pt` and `e2eSessionTargetIface ℓ Pt`. -/
theorem sameKeySessNoQ_haltedStepLocalSmGenC {S : Setup} {ℓ : ℕ} {Pt : Type}
    {MP : ModelPrimArgs ℓ Pt} (b : QueryBudget) (qSt qI qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (KO ℓ MP) Γ .nat)
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt)) :
    SameKeySessNoQ
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl b qSt qI qep
        σHE idxE sqE)
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl b qSt qI qep
        σHE idxE sqE) := by
  dsimp only [haltedStepLocalSmGenC, stOps, haltedDrStepOps,
    mkHaltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrStepC,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChStepC,
    haltedDrTrArmC, haltedDrChArmC, finishHaltedSendBodyC, stepKemFailSendAtomicC,
    nextKemCandC, honestExchangeFailsC, issue1275FixEsC, swapChunk64StepC,
    haltedDrRecvTailC, haltedDrDlArmC, haltedDrIjArmC, haltedDrCrArmC,
    runLiftedDlCore, runLiftedIjCore, runLiftedCrCore]
  repeat
    first
    | exact .ret _
    | exact sameKeySessNoQ_appLiftC _ _
    | (apply SameKeySessNoQ.renComp; exact sameKeySessNoQ_liftE2ECoinComp _)
    | refine .bind ?_ ?_
    | refine .ite _ ?_ ?_
    | refine .caseOpt _ ?_ ?_
    | refine .caseSum _ ?_ ?_
    | refine .iter _ _ ?_

end InterfaceSwap

/-! ## §2. `haltedStepLocalSmGenC` Semantic, `KindGsInv`, & `PrefixHandleAnsPost` Closers -/

section LocalDrStep

section DrvTailEq

variable {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

@[expose] def unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

theorem liftVal_unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

private theorem prepLocalSmE2EE_inl_insts_tail (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote)
    (p : (Ty.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
      (e2eDrvStateTy S ℓ)).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl p) :
    p.2.2.2.2.1 = x.1.2.2.2.1 ∧ p.2.2.2.2.2.2 = x.1.2.2.2.2.2 := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h; · obtain rfl := Sum.inl.inj h; exact ⟨rfl, rfl⟩
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; exact ⟨rfl, rfl⟩
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; exact ⟨rfl, rfl⟩
  rcases ite_inv h with h | h; · obtain rfl := Sum.inl.inj h; exact ⟨rfl, rfl⟩
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; exact ⟨rfl, rfl⟩
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; exact ⟨rfl, rfl⟩
  exact (Sum.inr_ne_inl h).elim

private theorem appLiftPrep_inl_insts_tail (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt)
      (Ty.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
        (e2eDrvStateTy S ℓ))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inl pa) :
    pa.2.2.2.2.1 = (argE.eval ρ).1.2.2.2.1 ∧ pa.2.2.2.2.2.2 = (argE.eval ρ).1.2.2.2.2.2 := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [ops.appLiftE_eval _ argE ρ _ hx.symm] at h
  rw [← hx]
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h ⊢
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) with
  | inr p => rw [hr] at h; cases h
  | inl p =>
      rw [hr] at h
      obtain rfl := Sum.inl.inj h
      obtain ⟨hi, ht⟩ := prepLocalSmE2EE_inl_insts_tail qStart nCorr nPrins x p hr
      obtain ⟨_, _, _, _, insts, _, rest⟩ := p
      obtain ⟨⟨_, _, _, _, insts', _, rest'⟩, _⟩ := x
      dsimp only at hi ht; subst hi; subst ht; exact ⟨rfl, rfl⟩

private theorem appLiftFinish_tail (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (finishLocalSmInTy S ℓ)))
    (ρ : Env Γ) :
    ((ops.appLiftE (finishLocalSmE2EE (S := S) qStart) argE).eval ρ).2.2.2.2.2 =
      (argE.eval ρ).1.2.2.2.2.2 := by
  have hx := (liftVal_unliftVal (Pt := Pt) (argE.eval ρ)).symm
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at hx
  rw [ops.appLiftE_eval (finishLocalSmE2EE (S := S) qStart) argE ρ x hx, hx]
  have hf : ((finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart).eval (.cons x .nil)).2.2.2.2.2 = x.1.2.2.2.2.2 := rfl
  generalize (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) qStart).eval (.cons x .nil) = s' at hf ⊢
  obtain ⟨_, _, _, _, _, rest⟩ := s'
  obtain ⟨⟨_, _, _, _, _, rest'⟩, _⟩ := x
  dsimp only at hf; subst hf; rfl

end DrvTailEq

section SmAnsShape

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

private theorem kT_loc {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (c : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem kET_loc {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (KO ℓ MP) Γ t) :
    KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem finishHaltedSendBody_wire_mem (q : ℕ) {Δctx : List (Ty (atomicSig ℓ Pt))}
    {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop} :
    KSuppNF S ℓ MP w hw A Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) (e2eKeyIndTargetIface S ℓ Pt) q (Δctx := Δctx))
      (fun _ y => ∀ ct, y.1.1 = some ct → ∃ pB, (ct, pB) ∈ y.2.2.2) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET_loc _)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ _ h => nomatch h)) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _)
    (KSuppNF.ite (Rb := fun _ _ => True) (kET_loc _)
      (KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ _ h => nomatch h))
      (KSuppNF.ret (KESuppNF.of_qFree rfl fun ρ _ ct hct => ?_)))
  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩
  dsimp only [prependHonestWireAtomicE,
    Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase.prependHonestWireE,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.smRWireAtomicE, Expr.eval, Expr.v0,
    Expr.v1, Expr.v2, Env.get] at hct ⊢
  obtain rfl := Option.some.inj hct
  exact ⟨x.2.2.2, List.mem_cons_self⟩

private theorem trArm_wire_mem (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ _) :
    KSuppNF S ℓ MP w hw A P
      ((stOps ℓ MP).trArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => ∀ ct, y.1.1 = some ct → ∃ pB, (ct, pB) ∈ y.2.2.2) :=
  KSuppNF.bind (kT_loc _) (KSuppNF.bind (kT_loc _) (KSuppNF.bind (kT_loc _)
    (finishHaltedSendBody_wire_mem q)))

private theorem chArm_wire_mem (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ _) :
    KSuppNF S ℓ MP w hw A P
      ((stOps ℓ MP).chArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)
      (fun _ y => ∀ ct, y.1.1 = some ct → ∃ pB, (ct, pB) ∈ y.2.2.2) :=
  KSuppNF.bind (kT_loc _) (KSuppNF.bind (kT_loc _) (KSuppNF.bind (kT_loc _)
    (finishHaltedSendBody_wire_mem q)))

private theorem dlCore_wire_none (q : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun _ : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) => True)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q)) (fun _ y => y.1.1 = none) := by
  simp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  exact KSuppNF.bind (kT_loc _) (KSuppNF.ite (kET_loc _) (KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl))
    (KSuppNF.caseOpt (kET_loc _) (KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl))
      (KSuppNF.bind (kT_loc _) (KSuppNF.bind (kT_loc _)
        (KSuppNF.caseOpt (kET_loc _) (KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl))
          (KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl)))))))

private theorem ijCore_wire_none (q qep : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun _ : Env (liftCtx (Pt := Pt)
        [e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) => True)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep)) (fun _ y => y.1.1 = none) := by
  simp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  exact KSuppNF.bind (kT_loc _) (KSuppNF.ite (kET_loc _) (KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl))
    (KSuppNF.bind (kT_loc _) (KSuppNF.bind (kT_loc _) (KSuppNF.caseOpt (kET_loc _)
      (KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl))
      (KSuppNF.ite (kET_loc _) (KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl))
        (KSuppNF.ite (kET_loc _) (KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl))
          (KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl))))))))

private theorem crCore_wire_none (q : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun _ : Env (liftCtx (Pt := Pt)
        [.bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) => True)
      (liftE2ECoinComp (e2eKeyIndTargetIface S ℓ Pt) rfl
        (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q)) (fun _ y => y.1.1 = none) := by
  simp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  exact KSuppNF.bind (kT_loc _) (KSuppNF.ite (kET_loc _) (KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl))
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun _ _ => rfl)))

private theorem recvTail_wire_none (q qep : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (tailE : Expr (KO ℓ MP) Γ _) :
    KSuppNF S ℓ MP w hw A P
      ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ y => y.1.1 = none) := by
  change KSuppNF S ℓ MP w hw A P
    (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE) _
  unfold haltedDrRecvTailC
  refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _)
    (KSuppNF.caseSum_pure _ (by trivial) ?_ (KSuppNF.caseSum_pure _ (by trivial) ?_ ?_))
  · unfold haltedDrDlArmC runLiftedDlCore
    refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _)
      (KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _)
        (KSuppNF.bind (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt) (gsAtomicTy ℓ Pt)).denote) =>
            y.1.1 = none) ?_
          (KSuppNF.ret (KESuppNF.pair (Ra := fun _ (a : (atomicSmRT ℓ Pt).denote) => a.1 = none)
            (Rb := fun _ _ => True)
            (KESuppNF.of_qFree rfl fun | .cons _ _, hp => hp.2) (kET_loc _)
            fun _ _ _ _ h1 _ => h1))))
    iterate 6 refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
    exact KSuppNF.renComp wk5Ren (dlCore_wire_none q) fun ρ' _ =>
      ⟨.cons (envHd ρ') (.cons (envHd (envTl ρ')) (.cons (envHd (envTl (envTl ρ')))
        (.cons (envHd (envTl (envTl (envTl ρ'))))
          (.cons (envHd (envTl (envTl (envTl (envTl ρ'))))) .nil)))),
        trivial, get_wk5Ren ρ', fun _ hy => hy⟩
  · unfold haltedDrIjArmC runLiftedIjCore
    refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _)
      (KSuppNF.bind (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt) (gsAtomicTy ℓ Pt)).denote) =>
          y.1.1 = none) ?_ (KSuppNF.ret (KESuppNF.of_qFree rfl fun | .cons _ _, hp => hp.2)))
    iterate 7 refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
    exact KSuppNF.renComp wk6Ren (ijCore_wire_none q qep) fun
      | .cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 ρrest))))), _ =>
        ⟨.cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil))))),
          trivial, get_wk6Ren a0 a1 a2 a3 a4 a5 ρrest, fun _ hy => hy⟩
  · unfold haltedDrCrArmC runLiftedCrCore
    refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _)
      (KSuppNF.bind (Ra := fun _ (y : (Ty.prod (atomicSmRT ℓ Pt) (gsAtomicTy ℓ Pt)).denote) =>
          y.1.1 = none) ?_ (KSuppNF.ret (KESuppNF.of_qFree rfl fun | .cons _ _, hp => hp.2)))
    iterate 7 refine KSuppNF.bind (Ra := fun _ _ => True) (kT_loc _) ?_
    exact KSuppNF.renComp wk6Ren (crCore_wire_none q) fun
      | .cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 ρrest))))), _ =>
        ⟨.cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil))))),
          trivial, get_wk6Ren a0 a1 a2 a3 a4 a5 ρrest, fun _ hy => hy⟩

/-- Derives `Sat (aEnc ℓ Pt) _ (prefixAnsShpSm ℓ u) a` from `PrefixAnsSemSm ℓ u a` and
`∀ ct, a.1 = some ct → ct.length ≤ 2 * ℓ + 130000` whenever `u ≤ 2 ^ 144`. -/
theorem sat_prefixAnsShpSm_of_sem {u : ℕ} (hu : u ≤ 2 ^ 144)
    {a : (atomicSmRT ℓ Pt).denote}
    (hwire : ∀ ct, a.1 = some ct → ct.length ≤ 2 * ℓ + 130000)
    (hsem : PrefixAnsSemSm ℓ u a) :
    Sat (aEnc ℓ Pt) (atomicSmRT ℓ Pt) (prefixAnsShpSm ℓ u) a := by
  rcases a with ⟨wOpt, rOpt, gOpt⟩
  have e21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
  have e25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rcases wOpt with _ | ct
    · trivial
    · have hct := hwire ct rfl
      refine ⟨by change (ct.length + 32 - 1) / 32 ≤ 2 * ℓ + 2 ^ 21; omega, ?_⟩
      change (aEnc ℓ Pt (.bytes 32) ct).length ≤ 9 * (2 * ℓ + 2 ^ 21) + 1
      rw [aEnc_bytes_length]; omega
  · rcases rOpt with _ | (⟨⟩ | ⟨t, i, mOpt⟩)
    · trivial
    · trivial
    · obtain ⟨ht, hi⟩ := hsem.1 t i mOpt rfl
      refine ⟨Nat.le_trans ht (Nat.add_le_add_left (by decide : 1 ≤ 2 ^ 32) u),
        Nat.le_trans hi (Nat.le_add_left (2 ^ 32) u), ?_⟩
      rcases mOpt with _ | m
      · trivial
      · refine ⟨by change ℓ / 32 + 1 ≤ 2 * ℓ + 2 ^ 21; omega, ?_⟩
        change (aEnc ℓ Pt .plain m).length ≤ 18 * ℓ + 2 ^ 25
        have hm : (aEnc ℓ Pt .plain m).length = 8 * ℓ := vector_bv8_length (n := ℓ) m
        rw [hm]; omega
  · rcases gOpt with _ | g
    · trivial
    · exact gsWFW_sat_ghostSt hu (hsem.2 g rfl)

end SmAnsShape

section ConjunctiveWalk

private theorem foldr_set_mem_list {α : Type} (L i : ℕ) (val : α) :
    ∀ (xs : List α) {y : α},
      y ∈ (xs.foldr (fun x (acc : ℕ × List α) =>
        (acc.1 + 1, (if decide (acc.1 + 1 + i = L) then val else x) :: acc.2))
        (0, [])).2 → y = val ∨ y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
      simp only [List.foldr_cons, List.mem_cons] at h
      rcases h with h | h
      · split_ifs at h
        · exact Or.inl h
        · subst h; exact Or.inr List.mem_cons_self
      · rcases foldr_set_mem_list L i val xs h with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hmem)

private theorem kindGsInv_fin {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qStart : ℕ)
    {P : Env (stepCtx S ℓ Pt Γ') → Prop} {RT : Env _ → (sessHTy ℓ Pt).denote → Prop}
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (ρ.get (.succ .zero)))
    (y : (stepOutT ℓ Pt).denote) (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (h4 : StepArmPre (MP := MP) P RT (onlineClampedBudget b) qStart ρ4)
    (hgs' : GsTransWF ℓ y.2.1) :
    KindGsInv S ℓ
      ((finRetE (MP := MP) Γ' (onlineClampedBudget b) qStart).eval (.cons y ρ4)).2 := by
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨hPρ, htop, -, -, -⟩ :=
    (stepArmPre_cons P RT (onlineClampedBudget b) qStart sh act po top ρ).1 h4
  have htop1 : top.1 = ρ.get (.succ .zero) := by rw [htop]; rfl
  set nInst := nInstOf S (onlineClampedBudget b) qStart
  let argE : Expr (KO ℓ MP) (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ')
      (liftTy (Pt := Pt) (finishLocalSmInTy S ℓ)) :=
    .pair (.fst (.fst .v4)) (.pair (.fst (.snd .v4)) (.pair (.snd (.snd .v2))
      (.pair (.fst (.snd .v2)) (.pair (.fst .v0) (.fst (.snd .v0))))))
  let ρ5 := Env.cons y (.cons sh (.cons act (.cons po (.cons top ρ))))
  have hx := (liftVal_unliftVal (Pt := Pt) (argE.eval ρ5)).symm
  intro da hda gs hgs_mem
  change da ∈ (((stOps ℓ MP).appLiftE (finishLocalSmE2EE (S := S) nInst) argE).eval ρ5).2.2.2.1 at hda
  rw [(stOps ℓ MP).appLiftE_eval (finishLocalSmE2EE (S := S) nInst) argE ρ5 _ hx] at hda
  generalize unliftVal (Pt := Pt) (argE.eval ρ5) = x at hx hda
  have hmem : ∀ d' ∈ ((finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) nInst).eval
      (.cons x .nil)).2.2.2.1, d'.2.2.2.2.2 = some x.2.2.2.2.2 ∨ d' ∈ x.1.2.2.2.1 := by
    intro d' hd'
    dsimp only [finishLocalSmE2EE, listSetE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      Env.get] at hd'
    rcases foldr_set_mem_list x.1.2.2.2.1.length x.2.1 _ (x.1.2.2.2.1.take nInst) hd' with
      rfl | hin
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_take hin)
  generalize (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) nInst).eval (.cons x .nil) = s' at hda hmem
  obtain ⟨_, _, _, insts, _, _⟩ := s'
  obtain ⟨⟨_, _, _, insts', _, _⟩, _, _, _, _, gs'0⟩ := x
  rcases List.mem_map.1 hda with ⟨d', hd', rfl⟩
  rcases hmem d' hd' with hnew | hold
  · obtain ⟨_, _, _, _, _, d6⟩ := d'; dsimp only at hnew; subst hnew
    have hgsEq : liftVal (Pt := Pt) gs'0 = y.2.1 := (congrArg (fun z => z.2.2.2.2.2) hx).symm
    cases hgs_mem; rwa [hgsEq]
  · have h1 : (argE.eval ρ5).1 = (ρ.get (.succ .zero)).1 := by change top.1.1 = _; rw [htop1]
    have h2 : List.map (liftVal (Pt := Pt)) insts' = (argE.eval ρ5).1.2.2.2.1 :=
      (congrArg (fun z => z.1.2.2.2.1) hx).symm
    exact hGs ρ hPρ _ (by rw [← h1, ← h2]; exact List.mem_map_of_mem hold) gs hgs_mem

private theorem recvTail_gsTransWF {Pt : Type} [BitCodec Pt] [Zero Pt] {S : Setup} {ℓ : ℕ}
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} (hWin : RAMWordWindow w) (cap q qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (tailE : Expr (KO ℓ MP) Γ (smRecvTailTy ℓ Pt))
    (hgs : ∀ ρ, P ρ → GsTransWF ℓ (gsE.eval ρ))
    (hqfG : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) gsE = true)
    (hqfS : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) shE = true) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ y => GsTransWF ℓ y.2.1) := by
  change KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
    (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE) _
  unfold haltedDrRecvTailC
  have hqp : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (Expr.pair gsE shE) = true := by
    simp only [qFree, hqfG, hqfS, Bool.and_self]
  refine KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))
        (smRecvTailTy ℓ Pt)).denote) => GsTransWF ℓ x.1.1)
    (KSuppNF.ret (KESuppNF.pair
      (Ra := fun _ (p : (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)).denote) => GsTransWF ℓ p.1)
      (Rb := fun _ _ => True) (KESuppNF.of_qFree hqp hgs) (fun _ _ _ _ => trivial)
      fun _ _ _ _ h _ => h)) ?_
  refine KSuppNF.caseSum_pure _ (by trivial)
    (dlArmGsTransWF (hWin := hWin) (cap := cap) q .v0
      (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), hp => hp.1.2))
    (KSuppNF.caseSum_pure _ (by trivial)
      (ijArmGsTransWF (hWin := hWin) (cap := cap) q qep .v0
        (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), hp => hp.1.1.2))
      (crArmGsTransWF (hWin := hWin) (cap := cap) q .v0
        (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ (.cons _ _)), hp => hp.1.1.2)))

private theorem armPre_facts {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qStart u : ℕ)
    {P : Env (stepCtx S ℓ Pt Γ') → Prop}
    (hSem : ∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)))
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (ρ.get (.succ .zero)))
    {ρ4 : Env (armCtx S ℓ Pt Γ')}
    (h4 : StepArmPre (MP := MP) P (fun _ sh => ShTrackWF ℓ sh) (onlineClampedBudget b) qStart ρ4) :
    GsWFW u (envHd (envTl ρ4)).1 ∧ ShTrackWF ℓ (envHd ρ4) ∧
      GsTransWF ℓ (envHd (envTl ρ4)).1 := by
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨hPρ, htop, hpo, hinr, hsh⟩ :=
    (stepArmPre_cons P (fun _ sh => ShTrackWF ℓ sh) (onlineClampedBudget b) qStart
      sh act po top ρ).1 h4
  rw [hinr] at hpo
  have hs : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
      Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
      (ρ.get (.succ .zero)).1 := by change top.1.1 = _; rw [htop]; rfl
  have hKR : KindReachSem S ℓ b qStart (u + 1) 1 (ρ.get (.succ .zero)) :=
    ⟨by omega, by simpa only [Nat.add_sub_cancel] using (hSem ρ hPρ).2.1,
      (hSem ρ hPρ).2.2.1, (hSem ρ hPρ).2.2.2⟩
  have hg := CompRegimeKindDrSem.appLiftPrep_inr_ghostWFW (stOps ℓ MP) _ _ _ _
    (.cons top ρ) act hpo.symm b qStart (u + 1) 1 (ρ.get (.succ .zero)) hs hKR
  obtain ⟨hmem, hslot⟩ := appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ (.cons top ρ) act hpo.symm
  rw [hs] at hmem
  exact ⟨Nat.add_sub_cancel u 1 ▸ hg, hsh, hGs ρ hPρ act.2.2.1 hmem act.1 hslot⟩

/-- **Conjunctive Kind-side `KSuppNF` walk** of `haltedStepLocalSmGenC` at `onlineClampedBudget b`:
advances `PrefixStateSem` (`u → u + 1`), preserves `KindGsInv S ℓ`, preserves the non-instance
driver tail `y.2.1.2.2.2.2.2 = s.1.2.2.2.2.2`, and proves full `PrefixHandleAnsPost ℓ (u + 1) (.inr y.1)`. -/
theorem stepLocalSm_kind_KSuppNF {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qInst u : ℕ) (hu : u + 1 ≤ 2 ^ 144)
    {Γ' : List (Ty (atomicSig ℓ Pt))}
    {P : Env (stepCtx S ℓ Pt Γ') → Prop}
    (hSem : ∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u (ρ.get (.succ .zero)))
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (ρ.get (.succ .zero))) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)) P
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
        (onlineClampedBudget b) qStart qInst qep (Γ := stepCtx S ℓ Pt Γ')
        .v1 (.fst .v0) (.snd .v0))
      (fun ρ y =>
        PrefixStateSem S ℓ b qStart (u + 1) y.2 ∧
        KindGsInv S ℓ y.2 ∧
        PrefixHandleAnsPost ℓ (u + 1) (.inr y.1) ∧
        y.2.1.2.2.2.2.2 = (ρ.get (.succ .zero)).1.2.2.2.2.2) := by
  set bOn := onlineClampedBudget b
  have hP_kind : ∀ ρ, P ρ → 0 < u + 1 ∧ KindReachSem S ℓ b qStart (u + 1) 1 (ρ.get (.succ .zero)) :=
    fun ρ h => ⟨Nat.succ_pos u, by omega, by simpa only [Nat.add_sub_cancel] using (hSem ρ h).2.1,
      (hSem ρ h).2.2.1, (hSem ρ h).2.2.2⟩
  have hRecv := drReceiveSemNF_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w)
    (hw := hwPos hWin) (A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17))
  have hSendPost : ∀ {y : (stepOutT ℓ Pt).denote},
      y.1.2 = (none, none) ∧
      (∀ ct, y.1.1 = some ct → ∃ pB, (ct, pB) ∈ y.2.2.2) ∧
      (GsWFW (u + 1) y.2.1 ∧ CompRegimeKindDrSem.SessCl5 y.2.2) ∧ GsTransWF ℓ y.2.1 →
      KindAnsSemSm ℓ (u + 1) 0 y.1 ∧ (∀ ct, y.1.1 = some ct → ct.length ≤ 2 * ℓ + 130000) ∧
        GsWFW (u + 1) y.2.1 ∧ GsTransWF ℓ y.2.1 ∧ ShTrackWF ℓ y.2.2 :=
    fun ⟨hAns, hWireM, ⟨hGs', hSh'⟩, hTrWF⟩ =>
      ⟨kindAnsSemSm_of_none hAns,
        fun ct hct => let ⟨pB, hpB⟩ := hWireM ct hct; hSh'.2 (ct, pB) hpB,
        hGs', hTrWF, ⟨hSh'.1, hSh'.2⟩⟩
  refine stepGenC_KSuppNF_of_arms (MP := MP) (hw := hwPos hWin)
    (A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)) bOn qStart qInst qep P
    (fun ρ y => PrefixStateSem S ℓ b qStart (u + 1) y.2 ∧ KindGsInv S ℓ y.2 ∧
      PrefixHandleAnsPost ℓ (u + 1) (.inr y.1) ∧
      y.2.1.2.2.2.2.2 = (ρ.get (.succ .zero)).1.2.2.2.2.2)
    (fun _ sh => ShTrackWF ℓ sh)
    (fun _ y => KindAnsSemSm ℓ (u + 1) 0 y.1 ∧
      (∀ ct, y.1.1 = some ct → ct.length ≤ 2 * ℓ + 130000) ∧
      GsWFW (u + 1) y.2.1 ∧ GsTransWF ℓ y.2.1 ∧ ShTrackWF ℓ y.2.2)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro ans po top ρ hP htop hpo hinl
    have hKR := stepReach_inl (MP := MP) b qStart (u + 1) 0 ans po top ρ
      (Nat.succ_pos u) (hP_kind ρ hP).2 htop hpo hinl
    have hKA := stepAns_inl (MP := MP) bOn qStart (u + 1) 0 P ans po top ρ hP htop hpo hinl
    rw [hinl] at hpo
    have hIT := appLiftPrep_inl_insts_tail (stOps ℓ MP) (nInstOf S bOn qStart) bOn.q_total
      bOn.q_total _ (.cons top ρ) ans hpo.symm
    have harg : (((Expr.pair (.fst (.fst .v0)) (.snd .v0) :
        Expr (KO ℓ MP) (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') _).eval (.cons top ρ))).1 =
        (ρ.get (.succ .zero)).1 := by change top.1.1 = _; rw [htop]; rfl
    rw [harg] at hIT
    have hAnsNone := appLiftPrep_inl_ans (stOps ℓ MP) (nInstOf S bOn qStart) bOn.q_total bOn.q_total
      _ (.cons top ρ) ans hpo.symm
    have hAnsSem : PrefixAnsSemSm ℓ (u + 1)
        ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).1 := by
      simpa only [PrefixAnsSemSm, KindAnsSemSm, Nat.sub_zero] using hKA
    exact ⟨⟨by change PrefixKeyLenInv ans.2.2.2.2.2.2.1; rw [congrArg Prod.fst hIT.2]; exact (hSem ρ hP).1,
        by simpa only [Nat.sub_zero] using hKR.2.1, hKR.2.2.1, hKR.2.2.2⟩,
      fun d hd => by change d ∈ ans.2.2.2.2.1 at hd; rw [hIT.1] at hd; exact hGs ρ hP d hd,
      ⟨sat_prefixAnsShpSm_of_sem hu (fun ct hct => by change ans.1.1 = some ct at hct; rw [hAnsNone] at hct; cases hct) hAnsSem,
        hAnsSem⟩,
      hIT.2⟩
  · refine trackE_shTrackWF S ℓ MP w hWin (2 ^ 17) bOn qStart Γ' _ fun act po top ρ h => ?_
    simp only [envHd_cons, envTl_cons] at h
    have htop1 : top.1 = ρ.get (.succ .zero) := by rw [h.1.1.2]; rfl
    rw [htop1]; exact (hSem ρ h.1.1.1).2.2.2
  · refine (KSuppNF.and (trArmC_ans_none qInst (min qep (qInst + 4)) (.fst .v2) .v1 .v0)
      (KSuppNF.and (trArm_wire_mem qInst (min qep (qInst + 4)) (.fst .v2) .v1 .v0)
        (KSuppNF.and
          (haltedDrTrStep_gs_cl5 (k := u) hWin hu qInst (min qep (qInst + 4)) (.fst .v2) .v1 .v0
            (KESuppNF.of_qFree rfl fun ρ5 h => by
              rcases ρ5 with _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩
              exact (armPre_facts b qStart u hSem hGs h.1).1)
            (KESuppNF.of_qFree rfl fun ρ5 h => by
              rcases ρ5 with _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩
              have hsh := (armPre_facts b qStart u hSem hGs h.1).2.1
              exact ⟨hsh.1, hsh.2⟩))
          (trArmGsTransWF (hWin := hWin) (cap := 2 ^ 17) qInst (min qep (qInst + 4)) .v0
            (KESuppNF.of_qFree rfl fun ρ5 h => by
              rcases ρ5 with _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩
              exact (armPre_facts b qStart u hSem hGs h.1).2.2))))).conseq
      (fun _ h => h) fun _ _ _ hy => hSendPost hy
  · refine (KSuppNF.and (chArmC_ans_none qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0)
      (KSuppNF.and (chArm_wire_mem qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0)
        (KSuppNF.and
          (haltedDrChStep_gs_cl5 (k := u) hWin hu qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0
            (KESuppNF.of_qFree rfl fun ρ6 h => by
              rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
              exact (armPre_facts b qStart u hSem hGs h.1.1).1)
            (KESuppNF.of_qFree rfl fun ρ6 h => by
              rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
              have hsh := (armPre_facts b qStart u hSem hGs h.1.1).2.1
              exact ⟨hsh.1, hsh.2⟩))
          (chArmGsTransWF (hWin := hWin) (cap := 2 ^ 17) qInst (min qep (qInst + 4)) .v0
            (KESuppNF.of_qFree rfl fun ρ6 h => by
              rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
              exact (armPre_facts b qStart u hSem hGs h.1.1).2.2))))).conseq
      (fun _ h => h) fun _ _ _ hy => hSendPost hy
  · refine (KSuppNF.and (recvTail_wire_none qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0)
      (KSuppNF.and
        (drRecvTailReachNF (hWin := hWin) hRecv u qInst (min qep (qInst + 4)) hu _ _
          (.fst .v3) .v2 .v0
          (KESuppNF.of_qFree rfl fun ρ6 h => by
            rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
            exact (armPre_facts b qStart u hSem hGs h.1.1).1)
          (KESuppNF.of_qFree rfl fun ρ6 h => by
            rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
            exact (armPre_facts b qStart u hSem hGs h.1.1).2.1))
        (recvTail_gsTransWF hWin (2 ^ 17) qInst (min qep (qInst + 4)) (.fst .v3) .v2 .v0
          (fun ρ6 h => by
            rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨sh, _ | ⟨act, ρ2⟩⟩⟩⟩
            exact (armPre_facts b qStart u hSem hGs h.1.1).2.2) rfl rfl))).conseq
      (fun _ h => h) fun _ y _ ⟨hNone, ⟨hRecvA, hGs', hSh'⟩, hTrWF⟩ =>
        ⟨kindAnsSemSm_of_recvAnsWF (qTot := u + 1) (m := 0) (Nat.le_succ u) hRecvA,
          (fun ct hct => by change y.1.1 = some ct at hct; rw [hNone] at hct; cases hct),
          hGs', hTrWF, hSh'⟩
  · intro y ρ4 h4 ⟨hAnsSemK, hWire, hGs', hTrWF, hSh'⟩
    have hKR := stepReach_fin (MP := MP) b qStart (u + 1) 0 hP_kind y ρ4 h4
      (by simpa only [Nat.add_sub_cancel] using hGs') hSh'
    rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
    obtain ⟨hPρ, htop, -, -, -⟩ :=
      (stepArmPre_cons P (fun _ sh => ShTrackWF ℓ sh) bOn qStart sh act po top ρ).1 h4
    have hTail :
        ((finRetE (MP := MP) Γ' bOn qStart).eval
          (.cons y (.cons sh (.cons act (.cons po (.cons top ρ)))))).2.1.2.2.2.2.2 =
        (ρ.get (.succ .zero)).1.2.2.2.2.2 := by
      have ht := appLiftFinish_tail (stOps ℓ MP) (nInstOf S bOn qStart)
        (.pair (.fst (.fst .v4)) (.pair (.fst (.snd .v4)) (.pair (.snd (.snd .v2))
          (.pair (.fst (.snd .v2)) (.pair (.fst .v0) (.fst (.snd .v0)))))))
        (.cons y (.cons sh (.cons act (.cons po (.cons top ρ)))))
      exact ht.trans (congrArg (fun z => z.2.2.2.2.2) (show top.1.1 = (ρ.get (.succ .zero)).1 by rw [htop]; rfl))
    have hAnsSemP : PrefixAnsSemSm ℓ (u + 1) y.1 := by
      simpa only [PrefixAnsSemSm, KindAnsSemSm, Nat.sub_zero] using hAnsSemK
    refine ⟨⟨by rw [congrArg Prod.fst hTail]; exact (hSem ρ hPρ).1,
        by simpa only [Nat.sub_zero] using hKR.2.1, hKR.2.2.1, hKR.2.2.2⟩,
      kindGsInv_fin (MP := MP) b qStart hGs y _ h4 hTrWF, ?_, hTail⟩
    rw [finRetE_eval_fst]
    exact ⟨sat_prefixAnsShpSm_of_sem hu hWire hAnsSemP, hAnsSemP⟩

private theorem liftRen_comp {S₀ : Sig} {Γ Δ Ξ : List (Ty S₀)} {a : Ty S₀}
    (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftRen g (liftRen f v)) =
      liftRen (fun ⦃_⦄ v => g (f v)) := by
  funext _ v; cases v <;> rfl

private theorem expr_renameM_renameM {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ Δ Ξ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
      (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u),
      (e.renameM f).renameM g = e.renameM (fun ⦃_⦄ v => g (f v)) := by
  intro Γ Δ Ξ t e
  induction e generalizing Δ Ξ <;> intro f g <;> simp only [Expr.renameM, liftRen_comp, *]

private theorem comp_renameM_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ Δ Ξ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t)
      (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u),
      (c.renameM f).renameM g = c.renameM (fun ⦃_⦄ v => g (f v)) := by
  intro Γ Δ Ξ t c
  induction c generalizing Δ Ξ <;> intro f g <;>
    simp only [Comp.renameM, expr_renameM_renameM, liftRen_comp, *]

private theorem appLiftE_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {a b : Ty (e2eSig ℓ)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (f : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] b)
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a)) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((stOps ℓ MP).appLiftE f argE).renameM ξ = (stOps ℓ MP).appLiftE f (argE.renameM ξ) := by
  change Expr.letE (argE.renameM ξ)
      ((renExpr wk1Ren (liftE2EExpr (Pt := Pt) f)).renameM (liftRen ξ)) =
    Expr.letE (argE.renameM ξ) (renExpr wk1Ren (liftE2EExpr (Pt := Pt) f))
  rw [renExpr_eq_renameM, renExpr_eq_renameM, expr_renameM_renameM]
  exact congrArg (Expr.letE (argE.renameM ξ)) (congrArg (Expr.renameM · (liftE2EExpr (Pt := Pt) f))
    (by funext _ v; rcases v with _ | v; rfl; cases v))

private theorem appLiftC_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) {a b : Ty (e2eSig ℓ)}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b)
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a)) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (appLiftC I hsmp c argE).renameM ξ = appLiftC I hsmp c (argE.renameM ξ) := by
  change Comp.bind (.ret (argE.renameM ξ))
      ((renComp wk1Ren (liftE2ECoinComp (Pt := Pt) I hsmp c)).renameM (liftRen ξ)) =
    Comp.bind (.ret (argE.renameM ξ)) (renComp wk1Ren (liftE2ECoinComp (Pt := Pt) I hsmp c))
  rw [renComp_eq_renameM, renComp_eq_renameM, comp_renameM_renameM]
  exact congrArg (Comp.bind (.ret (argE.renameM ξ)))
    (congrArg (Comp.renameM · (liftE2ECoinComp (Pt := Pt) I hsmp c))
      (by funext _ v; rcases v with _ | v; rfl; cases v))

private theorem wk5Comp_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {a b c d e : Ty S₀} {Γ' Δ' : List (Ty S₀)} {t : Ty S₀}
    (k : Comp O I [a, b, c, d, e] t) (ζ : ∀ ⦃u⦄, Var Γ' u → Var Δ' u) :
    (renComp (wk5Ren (Γ := Γ')) k).renameM
      (liftRen (liftRen (liftRen (liftRen (liftRen ζ))))) = renComp (wk5Ren (Γ := Δ')) k := by
  rw [renComp_eq_renameM, renComp_eq_renameM, comp_renameM_renameM]
  refine congrArg (Comp.renameM · k) ?_
  funext _ v; rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v⟩⟩⟩⟩ <;> first | rfl | exact nomatch v

private theorem wk6Comp_renameM {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {a b c d e f : Ty S₀} {Γ' Δ' : List (Ty S₀)} {t : Ty S₀}
    (k : Comp O I [a, b, c, d, e, f] t) (ζ : ∀ ⦃u⦄, Var Γ' u → Var Δ' u) :
    (renComp (wk6Ren (Γ := Γ')) k).renameM
      (liftRen (liftRen (liftRen (liftRen (liftRen (liftRen ζ)))))) =
    renComp (wk6Ren (Γ := Δ')) k := by
  rw [renComp_eq_renameM, renComp_eq_renameM, comp_renameM_renameM]
  refine congrArg (Comp.renameM · k) ?_
  funext _ v; rcases v with _ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | ⟨_ | v⟩⟩⟩⟩⟩ <;> first | rfl | exact nomatch v

private def stepBodyK (S : Setup) (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart qInst qep : ℕ) (Δ : List (Ty (atomicSig ℓ Pt))) :
    Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) (topT S ℓ Pt :: Δ) (outT S ℓ Pt) :=
  let nInst := nInstOf S b qStart
  let qepC := min qep (qInst + 4)
  .bind (.ret ((stOps ℓ MP).appLiftE (prepLocalSmE2EE (S := S) nInst b.q_total b.q_total)
      (.pair (.fst (.fst .v0)) (.snd .v0))))
    (.caseSum .v0
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd (.fst .v2)))))
      (.bind (.ret (.caseOpt
          ((stOps ℓ MP).listGetOptE nInst (.snd (.fst .v2)) (.fst (.snd .v2)))
          (stOps ℓ MP).initTrackZeroE .v0))
        (.bind
          (.caseSum (.fst (.snd .v1))
            ((stOps ℓ MP).trArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst qepC (.fst .v2) .v1 .v0)
            (.caseSum .v0
              ((stOps ℓ MP).chArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst qepC (.fst .v3) .v2 .v0)
              ((stOps ℓ MP).recvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl qInst qepC
                (.fst .v3) .v2 .v0)))
          (.ret (.pair (.fst .v0)
            (.pair ((stOps ℓ MP).appLiftE (finishLocalSmE2EE (S := S) nInst)
                (.pair (.fst (.fst .v4)) (.pair (.fst (.snd .v4)) (.pair (.snd (.snd .v2))
                  (.pair (.fst (.snd .v2)) (.pair (.fst .v0) (.fst (.snd .v0))))))))
              ((stOps ℓ MP).listSetE nInst (.snd (.fst .v4)) (.fst (.snd .v4))
                (.snd (.snd .v0)))))))))

private theorem trArmC_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ) {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ _) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((stOps ℓ MP).trArmC I hsmp q qep gsE shE argE).renameM ξ =
      (stOps ℓ MP).trArmC I hsmp q qep (gsE.renameM ξ) (shE.renameM ξ) (argE.renameM ξ) := by
  dsimp only [stOps, haltedDrStepOps,
    mkHaltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrStepC, haltedDrTrArmC]
  simp only [Comp.renameM, Expr.renameM, appLiftC_renameM]; rfl

private theorem chArmC_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ) {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (argE : Expr (KO ℓ MP) Γ _) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((stOps ℓ MP).chArmC I hsmp q qep gsE shE argE).renameM ξ =
      (stOps ℓ MP).chArmC I hsmp q qep (gsE.renameM ξ) (shE.renameM ξ) (argE.renameM ξ) := by
  dsimp only [stOps, haltedDrStepOps,
    mkHaltedDrStepOps,
    Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChStepC, haltedDrChArmC]
  simp only [Comp.renameM, Expr.renameM, appLiftC_renameM]; rfl

private theorem recvTailC_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (hsmp : I.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ) {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    (gsE : Expr (KO ℓ MP) Γ (gsAtomicTy ℓ Pt)) (shE : Expr (KO ℓ MP) Γ (sessHTy ℓ Pt))
    (tailE : Expr (KO ℓ MP) Γ (smRecvTailTy ℓ Pt)) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ((stOps ℓ MP).recvTailC I hsmp q qep gsE shE tailE).renameM ξ =
      (stOps ℓ MP).recvTailC I hsmp q qep (gsE.renameM ξ) (shE.renameM ξ) (tailE.renameM ξ) := by
  dsimp only [stOps, haltedDrStepOps,
    mkHaltedDrStepOps, haltedDrRecvTailC,
    haltedDrDlArmC, haltedDrIjArmC, haltedDrCrArmC, runLiftedDlCore, runLiftedIjCore,
    runLiftedCrCore]
  simp only [Comp.renameM, Expr.renameM, wk5Comp_renameM, wk6Comp_renameM]; rfl

private theorem stepBodyK_renameM {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart qInst qep : ℕ)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (stepBodyK S ℓ Pt MP b qStart qInst qep Γ).renameM (liftRen ξ) =
      stepBodyK S ℓ Pt MP b qStart qInst qep Δ := by
  dsimp only [stepBodyK]
  simp only [Comp.renameM, Expr.renameM, appLiftE_renameM, trArmC_renameM, chArmC_renameM,
    recvTailC_renameM]
  rfl

private theorem gsupp_stepLocalSm_kind_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qInst qep : ℕ) {Δ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Δ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (KO ℓ MP) Δ .nat) (sqE : Expr (KO ℓ MP) Δ (atomicSmQT ℓ Pt))
    (hqfS : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) σHE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) idxE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) sqE = true)
    (ρ : Env Δ) (tVal : (topT S ℓ Pt).denote)
    (htVal : (σHE.eval ρ, (idxE.eval ρ, sqE.eval ρ)) = tVal) :
    gsupp (compKindIface S ℓ Pt MP w hw0) A
      (wireEval (lowerKindC S ℓ MP w hw0
        (haltedStepLocalSmGenC (stOps ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) rfl
          b qStart qInst qep σHE idxE sqE)) ρ) =
    gsupp (compKindIface S ℓ Pt MP w hw0) A
      (wireEval (lowerKindC S ℓ MP w hw0
        (stepBodyK S ℓ Pt MP b qStart qInst qep [])) (.cons tVal .nil)) := by
  have hqTop : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.pair σHE (.pair idxE sqE)) = true := by
    simp only [qFree, hqfS, hqfI, hqfQ, Bool.and_self]
  change gsupp (compKindIface S ℓ Pt MP w hw0) A
      (wireEval (lowerKindC S ℓ MP w hw0
        (.bind (.ret (.pair σHE (.pair idxE sqE)))
          (stepBodyK S ℓ Pt MP b qStart qInst qep Δ))) ρ) = _
  rw [gsupp_lowerKindC_eq]
  have hOp : lowerKindOpC S ℓ Pt MP w hw0
      (.bind (.ret (.pair σHE (.pair idxE sqE))) (stepBodyK S ℓ Pt MP b qStart qInst qep Δ)) =
    .bind (.ret (.pair σHE (.pair idxE sqE)))
      (lowerKindOpC S ℓ Pt MP w hw0 (stepBodyK S ℓ Pt MP b qStart qInst qep Δ)) := by
    dsimp only [lowerKindOpC, reSampC, liftC]; rw [liftE_eq_ret_of_qFree _ _ _ _ _ hqTop]
  rw [hOp]; dsimp only [wireEval]; rw [pure_bind, ← gsupp_lowerKindC_eq]
  let ξ₀ : ∀ ⦃u⦄, Var ([] : List (Ty (atomicSig ℓ Pt))) u → Var Δ u := fun ⦃_⦄ v => nomatch v
  rw [← stepBodyK_renameM S ℓ MP b qStart qInst qep ξ₀, lowerKindC_renameM]
  exact congrArg (gsupp (compKindIface S ℓ Pt MP w hw0) A)
    (wireEval_renameM (lowerKindC S ℓ MP w hw0 (stepBodyK S ℓ Pt MP b qStart qInst qep []))
      (liftRen ξ₀) (.cons tVal .nil) (.cons ((Expr.pair σHE (.pair idxE sqE)).eval ρ) ρ)
      (fun _ v => by rcases v with _ | v; exact htVal; exact nomatch v))

private theorem kSuppNF_of_gsupp_eq {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P₁ : Env Γ₁ → Prop} {P₂ : Env Γ₂ → Prop}
    {c₁ : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ₁ t}
    {c₂ : Comp (KO ℓ MP) (e2eKeyIndTargetIface S ℓ Pt) Γ₂ t}
    {R₁ : Env Γ₁ → t.denote → Prop} {R₂ : Env Γ₂ → t.denote → Prop}
    (h₁ : KSuppNF S ℓ MP w hw A P₁ c₁ R₁) (f : Env Γ₂ → Env Γ₁) (hP : ∀ ρ, P₂ ρ → P₁ (f ρ))
    (hGs : ∀ ρ, gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c₂) ρ) =
      gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindC S ℓ MP w hw c₁) (f ρ)))
    (hR : ∀ ρ y, P₂ ρ → R₁ (f ρ) y → R₂ ρ y) : KSuppNF S ℓ MP w hw A P₂ c₂ R₂ :=
  fun ρ hp y hy => hR ρ y hp (h₁ (f ρ) (hP ρ hp) y (Eq.mp (congrArg (y ∈ ·) (hGs ρ)) hy))

/-- **`PSuppNF` closer for `haltedStepLocalSmGenC` on `e2eSessionTargetIface ℓ Pt`**. -/
theorem haltedStepLocalSm_prefixSmSem {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hA : MPrimGuardOn A)
    (b : QueryBudget) (qStart qInst u : ℕ) (hu : u + 1 ≤ 2 ^ 144)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (KO ℓ MP) Γ .nat)
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true)
    {P : Env Γ → Prop}
    (hSem : ∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u (σHE.eval ρ))
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (σHE.eval ρ)) :
    PSuppNF ℓ Pt MP w (hwPos hWin) A P
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
        (onlineClampedBudget b) qStart qInst qep σHE idxE sqE)
      (fun ρ y =>
        PrefixStateSem S ℓ b qStart (u + 1) y.2 ∧
        KindGsInv S ℓ y.2 ∧
        PrefixHandleAnsPost ℓ (u + 1) (.inr y.1) ∧
        y.2.1.2.2.2.2.2 = (σHE.eval ρ).1.2.2.2.2.2) :=
  pSuppNF_of_kSuppNF_sameKeySessNoQ (2 ^ 17) hA
    (sameKeySessNoQ_haltedStepLocalSmGenC (onlineClampedBudget b) qStart qInst qep σHE idxE sqE)
    (kSuppNF_of_gsupp_eq
      (stepLocalSm_kind_KSuppNF S ℓ MP qep w hWin b qStart qInst u hu (Γ' := Γ)
        (P := fun ρs : Env (stepCtx S ℓ Pt Γ) =>
          PrefixStateSem S ℓ b qStart u (ρs.get (.succ .zero)) ∧
          KindGsInv S ℓ (ρs.get (.succ .zero)))
        (fun _ h => h.1) (fun _ h => h.2))
      (fun ρ => .cons (idxE.eval ρ, sqE.eval ρ) (.cons (σHE.eval ρ) ρ))
      (fun ρ hP => ⟨hSem ρ hP, hGs ρ hP⟩)
      (fun ρ =>
        (gsupp_stepLocalSm_kind_eq S ℓ MP w (hwPos hWin)
          (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)) (onlineClampedBudget b) qStart qInst qep
          σHE idxE sqE ((qFree_sess_eq_kind S ℓ Pt MP σHE).symm.trans hqfS)
          ((qFree_sess_eq_kind S ℓ Pt MP idxE).symm.trans hqfI)
          ((qFree_sess_eq_kind S ℓ Pt MP sqE).symm.trans hqfQ) ρ _ rfl).trans
          (gsupp_stepLocalSm_kind_eq S ℓ MP w (hwPos hWin)
            (compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)) (onlineClampedBudget b) qStart qInst qep
            (Δ := stepCtx S ℓ Pt Γ) .v1 (.fst .v0) (.snd .v0) rfl rfl rfl
            (.cons (idxE.eval ρ, sqE.eval ρ) (.cons (σHE.eval ρ) ρ)) _ rfl).symm)
      (fun _ _ _ h => h))

/-- **Unconditional Stage-1 + Stage-2 `2 ^ 144` ceiling**: `RAMWordWindow w` (`64 ≤ w ≤ 192`) and
`RAMWidthOK` alone imply `2 * prefixQTot b qStart qs + 2 ≤ 2 ^ 144` with zero extra hypotheses. -/
theorem two_prefixQTot_add_two_le_144 (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    2 * prefixQTot b qStart qs + 2 ≤ 2 ^ 144 := by
  unfold prefixQTot
  set Q := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1
  set N := sessionIOBound ℓ qep n + 1
  have hN28 : 2 ^ 28 ≤ N := by
    simp only [N, sessionIOBound, sessionGameAnsBound, sessionAnsSlack]; omega
  have hcost : 2 ^ 10 * Q * 25001 ≤
      bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ := by
    have hmfj : maxForwardJumps = 25000 := rfl
    refine Nat.le_min.mpr ⟨?_, ?_⟩
    · simp only [bhE2ECostBudget, Q]; rw [hmfj]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
    · simp only [bhE2ECostBudgetSplit, Q]; rw [hmfj]
      exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (by omega))
        (Nat.le_add_right _ _)
  have hM : 2 ^ 16 * bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ + 1024 * (Q * N) ≤
      modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0, Q, N]; exact Nat.le_add_right _ _
  have hK : 1024 * (Q * N) ≤ modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTimeByKind, ramTime, ramQueryIOK, Q, N]; exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (Nat.mul_ne_zero (by omega) (by omega))).mp (Nat.lt_of_succ_le hW)
  have hQN : Q * 2 ^ 28 ≤ Q * N := Nat.mul_le_mul_left _ hN28
  have e28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  have e10 : (2 : ℕ) ^ 10 = 1024 := by norm_num
  have e16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have e144 : (2 : ℕ) ^ 144 = 22300745198530623141535718272648361505980416 := by norm_num
  rw [e28] at hQN; rw [e10] at hcost; rw [e16] at hM; rw [e144]
  by_cases hwEq : w = 192
  · subst hwEq
    have e192 : (2 : ℕ) ^ 192 = 6277101735386680763835789423207666416102355444464034512896 := by norm_num
    rw [e192] at hlt; omega
  · have hw191 : w ≤ 191 := by have := hWin.2; omega
    have hPow : 2 ^ w ≤ (2 : ℕ) ^ 191 := Nat.pow_le_pow_right (by norm_num) hw191
    have e191 : (2 : ℕ) ^ 191 = 3138550867693340381917894711603833208051177722232017256448 := by norm_num
    have h65 : (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) * 65 ≤
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) +
        sessionIOBound ℓ qep n + 1) * (w + 1) :=
      Nat.mul_le_mul (by omega) (by have := hWin.1; omega)
    rw [e191] at hPow; omega

end ConjunctiveWalk

end LocalDrStep

/-! ## §3. Promoted External Session Step (`extSmStepHaltedC`) State, Shape, & Honest-Response Closers -/

section ExtSmStep

/-- Honest `SessG ℓ` answer assumption on `A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)`. -/
@[expose] def PrefixSessHonestAns {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {w : ℕ} {hw0 : 0 < w} (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) : Prop :=
  ∀ (g : _root_.ReductionDsl.E2ESessionTag)
    (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote)
    (y : ((e2eSessionTargetIface ℓ Pt).cod g).denote),
    A (.inl (.inr (.inr g))) x y →
      SessHonestAns ℓ (e2eSessionToQ ℓ Pt g x) (e2eSessionAnsFwd ℓ Pt g x y)

theorem prefixSessHonestAns_prefixHonestAnsPred (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    PrefixSessHonestAns (prefixHonestAnsPred ℓ Pt MP w hw0) :=
  fun _ _ _ h => h

/-- Output invariant of `extSmStepHaltedC` on the driver state `s1'`. -/
@[expose] def ExtSmDrvPost {S : Setup} {ℓ : ℕ} {Pt : Type}
    (s0 s1 : (drvTy S ℓ Pt).denote) : Prop :=
  s1.1 = s0.1 ∧ s1.2.1 = s0.2.1 ∧ s1.2.2.1 = s0.2.2.1 ∧
  s1.2.2.2.1 = s0.2.2.2.1 ∧ s1.2.2.2.2.2 = s0.2.2.2.2.2 ∧
  (s1.2.2.2.2.1 = s0.2.2.2.2.1 ∨
    (s1.2.2.2.2.1.length ≤ s0.2.2.2.2.1.length ∧
      ∀ m' ∈ s1.2.2.2.2.1, m' ∈ s0.2.2.2.2.1 ∨ ∃ m0 ∈ s0.2.2.2.2.1, m'.2.2 = m0.2.2))

theorem extSmDrvPost_refl {S : Setup} {ℓ : ℕ} {Pt : Type}
    (s0 : (drvTy S ℓ Pt).denote) : ExtSmDrvPost s0 s0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩

/-- `ExtSmDrvPost` preserves `PrefixStateSem` (`u → u'`), `KindGsInv`, and full `prefixReachShp`
shape `Sat` (`u → u'`). -/
theorem extSmDrvPost_preserves {S : Setup} {ℓ nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {b : QueryBudget} {qStart u u' : ℕ} (hu : u ≤ u')
    {s : (PrefixExecSigmaTy S ℓ Pt).denote} {s1' : (drvTy S ℓ Pt).denote}
    (hPost : ExtSmDrvPost s.1 s1') :
    (PrefixStateSem S ℓ b qStart u s → PrefixStateSem S ℓ b qStart u' (s1', s.2)) ∧
    (KindGsInv S ℓ s → KindGsInv S ℓ (s1', s.2)) ∧
    (Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u) s →
      Sat (aEnc ℓ Pt) _ (prefixReachShp S ℓ nIO u') (s1', s.2)) := by
  obtain ⟨hb0, hcp, hadv, hinsts, htail, hmetas⟩ := hPost
  have hdrv : s1'.2.2.2.2.2.1 = s.1.2.2.2.2.2.1 := congrArg Prod.fst htail
  refine ⟨fun hSem => ?_, fun hGs => by unfold KindGsInv at hGs ⊢; dsimp only at hGs ⊢; rwa [hinsts],
    fun hShp => ?_⟩
  · obtain ⟨hkl, hgs, ⟨hIl, hMl, hSl⟩, htr⟩ := prefixStateSem_mono hu hSem
    refine ⟨by rwa [hdrv], by rw [hinsts]; exact hgs, ⟨by rw [hinsts]; exact hIl, ?_, hSl⟩, htr⟩
    rcases hmetas with hEq | ⟨hlen, -⟩; rwa [hEq]; exact hlen.trans hMl
  · have hShp' := sat_mono (aEnc ℓ Pt) (PrefixExecSigmaTy S ℓ Pt) _ _ s
      (prefixReachShp_le S ℓ nIO hu) hShp
    refine ⟨⟨by rw [hb0]; exact hShp'.1.1, by rw [hcp]; exact hShp'.1.2.1,
      by rw [hadv]; exact hShp'.1.2.2.1, by rw [hinsts]; exact hShp'.1.2.2.2.1, ?_,
      by rw [hdrv]; exact hShp'.1.2.2.2.2.2.1, trivial, trivial⟩, hShp'.2⟩
    rcases hmetas with hEq | ⟨hlen, hmem⟩
    · rw [hEq]; exact hShp'.1.2.2.2.2.1
    · refine ⟨hlen.trans hShp'.1.2.2.2.2.1.1, fun m' hm' => ?_⟩
      rcases hmem m' hm' with hm0 | ⟨m0, hm0, hmEq⟩
      · exact hShp'.1.2.2.2.2.1.2 m' hm0
      · exact ⟨trivial, trivial, hmEq ▸ (hShp'.1.2.2.2.2.1.2 m0 hm0).2.2⟩

/-- Expression-level `PSuppNF` (`lowerPrefixOpC ... (.ret e)`). -/
@[expose] def PESuppNF (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop) (e : Expr (KO ℓ MP) Γ t) (R : Env Γ → t.denote → Prop) : Prop :=
  PSuppNF ℓ Pt MP w hw0 A P (.ret e) R

theorem eval_mem_pesupp_of_qFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (KO ℓ MP) Γ t) (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true) (ρ : Env Γ) :
    e.eval ρ ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 (.ret e)) ρ) := by
  rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 e hq]; simp [wireEval, gsupp]

theorem pesupp_any {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (KO ℓ MP) Γ t) :
    PESuppNF ℓ Pt MP w hw0 A P e (fun _ _ => True) :=
  fun _ _ _ _ => trivial

theorem pesupp_conseq {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P P' : Env Γ → Prop} {e : Expr (KO ℓ MP) Γ t}
    {R R' : Env Γ → t.denote → Prop}
    (h : PESuppNF ℓ Pt MP w hw0 A P e R)
    (hP : ∀ ρ, P' ρ → P ρ) (hR : ∀ ρ y, P' ρ → R ρ y → R' ρ y) :
    PESuppNF ℓ Pt MP w hw0 A P' e R' :=
  CSuppNF.conseq h hP hR

theorem psupp_bind {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ a}
    {k : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : PSuppNF ℓ Pt MP w hw0 A P c Ra)
    (hk : PSuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k
      (fun ρ' y => R (envTl ρ') y)) :
    PSuppNF ℓ Pt MP w hw0 A P (.bind c k) R := by
  unfold PSuppNF; rw [lowerPrefixOpC_bind]; exact CSuppNF.bind hc hk

theorem pesupp_of_qFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr (KO ℓ MP) Γ t} {R : Env Γ → t.denote → Prop}
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    (h : ∀ ρ, P ρ → R ρ (e.eval ρ)) :
    PESuppNF ℓ Pt MP w hw0 A P e R := by
  intro ρ hP y hy
  rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 e hq] at hy
  rw [mem_gsupp_pure hy]; exact h ρ hP

theorem pesupp_pair {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : Expr (KO ℓ MP) Γ a} {eb : Expr (KO ℓ MP) Γ b}
    {Ra : Env Γ → a.denote → Prop} {Rb : Env Γ → b.denote → Prop}
    (ha : PESuppNF ℓ Pt MP w hw0 A P ea Ra) (hb : PESuppNF ℓ Pt MP w hw0 A P eb Rb) :
    PESuppNF ℓ Pt MP w hw0 A P (.pair ea eb) (fun ρ p => Ra ρ p.1 ∧ Rb ρ p.2) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hq
    exact pesupp_of_qFree hq fun ρ hP =>
      ⟨ha ρ hP _ (eval_mem_pesupp_of_qFree A ea hqa ρ),
        hb ρ hP _ (eval_mem_pesupp_of_qFree A eb hqb ρ)⟩
  · intro ρ hP y hy
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.ret (.pair ea eb)) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret ea))
          (.bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret eb)).wk1
            (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
      dsimp only [lowerPrefixOpC, reSampC, liftC, liftE, guardQ]
      simp only [Bool.eq_false_iff.2 hq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨xa, hxa, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    obtain ⟨xb, hxb, hy2⟩ := mem_gsupp_bind hy1
    rw [mem_gsupp_pure hy2]
    exact ⟨ha ρ hP xa hxa, hb ρ hP xb (mem_gsupp_wk1 hxb)⟩

section PrivPfxComb

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
  {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}

private theorem pesupp_letE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : Expr (KO ℓ MP) Γ a} {eb : Expr (KO ℓ MP) (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (ha : PESuppNF ℓ Pt MP w hw0 A P ea Ra)
    (hb : PESuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) eb
      (fun ρ' y => R (envTl ρ') y)) :
    PESuppNF ℓ Pt MP w hw0 A P (.letE ea eb) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.letE ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hq
    exact pesupp_of_qFree hq fun ρ hP => hb (.cons (ea.eval ρ) ρ)
      ⟨hP, ha ρ hP _ (eval_mem_pesupp_of_qFree A ea hqa ρ)⟩ _
      (eval_mem_pesupp_of_qFree A eb hqb (.cons (ea.eval ρ) ρ))
  · intro ρ hP y hy
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.ret (.letE ea eb)) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret ea))
          (lowerPrefixOpC ℓ Pt MP w hw0 (.ret eb)) := by
      dsimp only [lowerPrefixOpC, reSampC, liftC, liftE, guardQ]
      simp only [Bool.eq_false_iff.2 hq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨xa, hxa, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    exact hb (.cons xa ρ) ⟨hP, ha ρ hP xa hxa⟩ y hy1

private theorem pesupp_ite_any {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (ec : Expr (KO ℓ MP) Γ .bool) {ea eb : Expr (KO ℓ MP) Γ t}
    {R : Env Γ → t.denote → Prop}
    (ha : PESuppNF ℓ Pt MP w hw0 A P ea R) (hb : PESuppNF ℓ Pt MP w hw0 A P eb R) :
    PESuppNF ℓ Pt MP w hw0 A P (.ite ec ea eb) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.ite ec ea eb) = true
  · obtain ⟨hqc_a, hqb⟩ := Bool.and_eq_true_iff.1 hq
    obtain ⟨_, hqa⟩ := Bool.and_eq_true_iff.1 hqc_a
    refine pesupp_of_qFree hq fun ρ hP => ?_
    change R ρ (if ec.eval ρ then ea.eval ρ else eb.eval ρ)
    cases ec.eval ρ
    · exact hb ρ hP _ (eval_mem_pesupp_of_qFree A eb hqb ρ)
    · exact ha ρ hP _ (eval_mem_pesupp_of_qFree A ea hqa ρ)
  · intro ρ hP y hy
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.ret (.ite ec ea eb)) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret ec))
          (.ite (.var .zero) (lowerPrefixOpC ℓ Pt MP w hw0 (.ret ea)).wk1
            (lowerPrefixOpC ℓ Pt MP w hw0 (.ret eb)).wk1) := by
      dsimp only [lowerPrefixOpC, reSampC, liftC, liftE, guardQ]
      simp only [Bool.eq_false_iff.2 hq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨cVal, _, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    cases cVal; exact hb ρ hP y (mem_gsupp_ite_false hy1); exact ha ρ hP y (mem_gsupp_ite_true hy1)

private theorem psupp_ite_any {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (b : Expr (KO ℓ MP) Γ .bool)
    {c d : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t} {R : Env Γ → t.denote → Prop}
    (hc : PSuppNF ℓ Pt MP w hw0 A P c R) (hd : PSuppNF ℓ Pt MP w hw0 A P d R) :
    PSuppNF ℓ Pt MP w hw0 A P (.ite b c d) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) b = true
  · intro ρ hP y hy
    exact (CSuppNF.ite (hc.conseq (fun _ h => h.1) (fun _ _ _ h => h))
      (hd.conseq (fun _ h => h.1) (fun _ _ _ h => h))) ρ hP y
      (mem_gsupp_of_comp_eq (lowerPrefixOpC_ite_of_qFree ℓ Pt MP w hw0 b c d hq) hy)
  · intro ρ hP y hy
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.ite b c d) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret b))
          (.ite (.var .zero) (lowerPrefixOpC ℓ Pt MP w hw0 c).wk1
            (lowerPrefixOpC ℓ Pt MP w hw0 d).wk1) := by
      dsimp only [lowerPrefixOpC, reSampC, liftC]
      simp only [Bool.eq_false_iff.2 hq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨bVal, _, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    cases bVal; exact hd ρ hP y (mem_gsupp_ite_false hy1); exact hc ρ hP y (mem_gsupp_ite_true hy1)

theorem psupp_caseOpt_any {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (KO ℓ MP) Γ (.opt a))
    {n : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    {s : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) t}
    {Re : Env Γ → Option a.denote → Prop} {R : Env Γ → t.denote → Prop}
    (he : PESuppNF ℓ Pt MP w hw0 A P e Re)
    (hn : PSuppNF ℓ Pt MP w hw0 A (fun ρ => P ρ ∧ Re ρ none) n R)
    (hs : PSuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) s
      (fun ρ' y => R (envTl ρ') y)) :
    PSuppNF ℓ Pt MP w hw0 A P (.caseOpt e n s) R := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true
  · intro ρ hP y hy
    have hRe := he ρ hP _ (eval_mem_pesupp_of_qFree A e hq ρ)
    have hy' := mem_gsupp_of_comp_eq (lowerPrefixOpC_caseOpt_of_qFree ℓ Pt MP w hw0 e n s hq) hy
    dsimp only [wireEval] at hy'
    rcases hEv : e.eval ρ with _ | x
    · rw [hEv] at hRe hy'; exact hn ρ ⟨hP, hRe⟩ y hy'
    · rw [hEv] at hRe hy'; exact hs (.cons x ρ) ⟨hP, hRe⟩ y hy'
  · intro ρ hP y hy
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.caseOpt e n s) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret e))
          (.caseOpt (.var .zero) (lowerPrefixOpC ℓ Pt MP w hw0 n).wk1
            ((lowerPrefixOpC ℓ Pt MP w hw0 s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      dsimp only [lowerPrefixOpC, reSampC, liftC]
      simp only [Bool.eq_false_iff.2 hq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨optVal, hopt, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    rcases optVal with _ | x
    · exact hn ρ ⟨hP, he ρ hP _ hopt⟩ y (mem_gsupp_caseOpt_none hy1)
    · exact hs (.cons x ρ) ⟨hP, he ρ hP _ hopt⟩ y (mem_gsupp_caseOpt_some hy1)

private theorem lowerPrefixOpC_query_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))}
    (g : _root_.ReductionDsl.E2ESessionTag)
    (e : Expr (KO ℓ MP) Γ ((e2eSessionTargetIface ℓ Pt).dom g))
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true) :
    lowerPrefixOpC ℓ Pt MP w hw0 (.query g e) =
      .query (I := prefixOpIface ℓ Pt MP w hw0) (.inr (.inr g)) e := by
  dsimp only [lowerPrefixOpC, reSampC, liftC]; exact ite_eq_left_iff.2 fun h => absurd hq h

end PrivPfxComb

private theorem foldr_get_mem {α : Type} (idx total : ℕ) :
    ∀ (xs : List α) {y : α},
      (xs.foldr (fun x (acc : ℕ × Option α) =>
        (acc.1 + 1, if decide (idx + (acc.1 + 1) = total) then some x else acc.2))
        (0, none)).2 = some y → y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, y, h => by
      simp only [List.foldr_cons] at h
      split_ifs at h
      · obtain rfl := Option.some.inj h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (foldr_get_mem idx total xs h)

/-- Prefix-side `e2eOps → atomicE2EOps` expression lifter (`HaltedPrefixSubprogsAux.liftE2EExpr`). -/
abbrev liftPfxExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) :
    Expr (atomicE2EOps ℓ P C K decT encT) (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t) :=
  liftE2EAux (Pt := Pt) e

private abbrev wk1RenAt {S₀ : Sig} (a : Ty S₀) (Γ : List (Ty S₀)) :
    ∀ {u}, Var [a] u → Var (a :: Γ) u := @wk1Ren S₀ a Γ

private abbrev bLiftRenAt {S₀ : Sig} (τ : Ty S₀) {Γ₁ Γ₂ : List (Ty S₀)}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) : ∀ {u}, Var (τ :: Γ₁) u → Var (τ :: Γ₂) u :=
  @liftRenASB S₀ Γ₁ Γ₂ τ f

private theorem listGetOpt_drvInstMeta_qFree_and_mem {S : Setup} {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} (K : ℕ)
    {Γ₀ : List (Ty (e2eSig ℓ))} {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₀) u → Var Γ' u)
    (σ0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ (e2eDrvStateTy S ℓ))
    (k0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ .nat)
    (hσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) σ0) = true)
    (hk : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) k0) = true) :
    let getE := renExpr ξ (liftPfxExpr (Pt := Pt)
      (startListGetOptE K (drvInstMeta σ0) k0))
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) getE = true ∧
      ∀ (ρ' : Env Γ') (im : (liftTy (Pt := Pt) (e2eInstMetaTy S ℓ)).denote),
        getE.eval ρ' = some im →
        im ∈ ((renExpr ξ (liftPfxExpr (Pt := Pt) σ0)).eval ρ').2.2.2.2.1 := by
  intro getE
  have hσ' : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (renExpr ξ (liftPfxExpr (Pt := Pt) σ0)) = true :=
    (qFree_renExpr _ ξ _).trans hσ
  have hk' : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (renExpr ξ (liftPfxExpr (Pt := Pt) k0)) = true :=
    (qFree_renExpr _ ξ _).trans hk
  refine ⟨?_, fun ρ' im him => ?_⟩
  · dsimp only [getE, liftPfxExpr, startListGetOptE,
      drvInstMeta, eLet, v, Ext.wk, Ext.refl, Expr.v0, Expr.v1, Expr.v2,
      liftE2EAux, renExpr]
    simp only [qFree, hσ', hk']; rfl
  · dsimp only [getE, liftPfxExpr, startListGetOptE,
      drvInstMeta, eLet, v, Ext.wk, Ext.refl, Expr.v0, Expr.v1, Expr.v2,
      liftE2EAux, liftVar, renExpr,
      liftRenASB,
      Expr.eval, Env.get] at him
    exact List.mem_of_mem_take (foldr_get_mem _ _ _ him)

private theorem pesupp_drvSetInstMeta_listSet {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (K : ℕ)
    {Γ₀ : List (Ty (e2eSig ℓ))} {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₀) u → Var Γ' u)
    (σ0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ (e2eDrvStateTy S ℓ))
    (k0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ .nat)
    (val0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ (e2eInstMetaTy S ℓ))
    {P : Env Γ' → Prop}
    (hσ0 : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) σ0) = true)
    (hk0 : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) k0) = true)
    (hVal : PESuppNF ℓ Pt MP w hw0 A P (renExpr ξ (liftPfxExpr (Pt := Pt) val0))
      (fun ρ' vVal =>
        ∃ m0 ∈ ((renExpr ξ (liftPfxExpr (Pt := Pt) σ0)).eval ρ').2.2.2.2.1, vVal.2.2 = m0.2.2)) :
    PESuppNF ℓ Pt MP w hw0 A P
      (renExpr ξ (liftPfxExpr (Pt := Pt)
        (drvSetInstMetaE σ0
          (startListSetE K (drvInstMeta σ0) k0 val0))))
      (fun ρ' s1 => ExtSmDrvPost ((renExpr ξ (liftPfxExpr (Pt := Pt) σ0)).eval ρ') s1) := by
  have hσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (renExpr ξ (liftPfxExpr (Pt := Pt) σ0)) = true :=
    (qFree_renExpr _ ξ _).trans hσ0
  have hk : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (renExpr ξ (liftPfxExpr (Pt := Pt) k0)) = true :=
    (qFree_renExpr _ ξ _).trans hk0
  let σA := renExpr ξ (liftPfxExpr (Pt := Pt) σ0)
  have hSet : PESuppNF ℓ Pt MP w hw0 A P
      (renExpr ξ (liftPfxExpr (Pt := Pt)
        (startListSetE K (drvInstMeta σ0) k0 val0)))
      (fun ρ' ms => ms.length ≤ (σA.eval ρ').2.2.2.2.1.length ∧
        ∀ m' ∈ ms, m' ∈ (σA.eval ρ').2.2.2.2.1 ∨
          ∃ m0 ∈ (σA.eval ρ').2.2.2.2.1, m'.2.2 = m0.2.2) := by
    dsimp only [liftPfxExpr, startListSetE, drvInstMeta,
      eLet, v, Ext.wk, Ext.refl, Expr.v0, Expr.v1, Expr.v2,
      liftE2EAux, liftVar, renExpr,
      liftRenASB]
    refine pesupp_letE
      (pesupp_pair (pesupp_of_qFree hσ fun _ _ => rfl)
        (pesupp_pair (pesupp_of_qFree hk fun _ _ => rfl)
          (pesupp_pair hVal (pesupp_of_qFree hσ fun _ _ => rfl))))
      (pesupp_of_qFree rfl fun ρ₁ ⟨_, hEqL, _, ⟨m0, hm0, hValEq⟩, _⟩ => ?_)
    rcases ρ₁ with _ | ⟨⟨ms0, idx, vVal, tot⟩, ρ'⟩
    simp only [envHd_cons, envTl_cons] at hEqL hm0 hValEq ⊢; subst hEqL
    dsimp only [Expr.eval, Env.get,
      liftRenASB]
    refine ⟨(foldr_set_len_aux idx tot vVal ((σA.eval ρ').2.2.2.2.1.take K)).trans_le
        (by simp), fun m' hm' => ?_⟩
    rcases foldr_set_mem_aux idx tot vVal ((σA.eval ρ').2.2.2.2.1.take K) hm' with rfl | hmem
    · exact Or.inr ⟨m0, hm0, hValEq⟩
    · exact Or.inl (List.mem_of_mem_take hmem)
  dsimp only [liftPfxExpr, drvSetInstMetaE, drvBase, drvCorrPrins, drvRevSpks, drvInsts, eLet, v,
    Ext.wk, Ext.refl, liftE2EAux, liftVar,
    renExpr, liftRenASB]
  refine pesupp_letE (pesupp_pair (pesupp_of_qFree hσ fun _ _ => rfl) hSet)
    (pesupp_of_qFree rfl fun ρ₁ ⟨_, hEqS, hLen, hMem⟩ => ?_)
  rcases ρ₁ with _ | ⟨⟨s0, ms⟩, ρ'⟩
  simp only [envHd_cons, envTl_cons] at hEqS hLen hMem ⊢; subst hEqS
  exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨hLen, hMem⟩⟩

/-- Output invariant of `forwardExtSmC` (and `(none, (none, none))`) under `PrefixSessHonestAns`. -/
@[expose] def ExtSmRespHonest (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (r : (atomicSmRT ℓ Pt).denote) : Prop :=
  (BitCodec.encode r.1).length ≤ 18 * ℓ + 2 ^ 26 ∧
  ((BitCodec.encode (r.2.1.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))).length ≤ 8 * ℓ + 1024 ∧
    ∀ t0 i0 m0,
      r.2.1.map (recvResultDec (ℓ := ℓ) (Pt := Pt)) = some (RecvResult.accepted t0 i0 m0) →
        t0 < 2 ^ 32 ∧ i0 < 2 ^ 33) ∧
  ((BitCodec.encode r.2.2).length ≤ 18 * ℓ + 2 ^ 26 ∧
    ∀ g0, r.2.2 = some g0 →
      g0.epoch < 2 ^ 32 ∧ g0.chainEpochs.length < 2 ^ 32 ∧ ∀ e ∈ g0.chainEpochs, e < 2 ^ 32)

theorem extSmRespHonest_none (ℓ : ℕ) {Pt : Type} [BitCodec Pt] :
    ExtSmRespHonest ℓ (Pt := Pt) (none, (none, none)) :=
  ⟨by change ([false] : List Bool).length ≤ _; simp,
   ⟨by change ([false] : List Bool).length ≤ _; simp, fun _ _ _ h => nomatch h⟩,
   ⟨by change ([false] : List Bool).length ≤ _; simp, fun _ h => nomatch h⟩⟩

private theorem shortAnsAt_inl_inv {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {C : ℕ} {q : S₁.Domain} {y : S₁.Range q} (h : ShortAnsAt (S₁ + S₂) (fun _ => C) (.inl q) y) :
    ShortAnsAt S₁ (fun _ => C) q y := by
  unfold ShortAnsAt at h ⊢; simp only [BitCodec.encode, List.length_cons] at h ⊢; omega

private theorem shortAnsAt_inr_inv {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {C : ℕ} {q : S₂.Domain} {y : S₂.Range q} (h : ShortAnsAt (S₁ + S₂) (fun _ => C) (.inr q) y) :
    ShortAnsAt S₂ (fun _ => C) q y := by
  unfold ShortAnsAt at h ⊢; simp only [BitCodec.encode, List.length_cons] at h ⊢; omega

private theorem shortAnsAt_single_len {Q R : Type} [BitCodec Q] [BitCodec R]
    {C : ℕ} {q : Q} {y : R} (h : ShortAnsAt (Q →ₒ R) (fun _ => C) q y) :
    (BitCodec.encode y).length ≤ C := by
  unfold ShortAnsAt at h; dsimp only at h
  change (BitCodec.encode q ++ BitCodec.encode y).length ≤ (BitCodec.encode q).length + C at h
  rw [List.length_append] at h; omega

private theorem psupp_fwd_arm {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {w : ℕ} {hw0 : 0 < w} {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    (hHon : PrefixSessHonestAns A) {Γ : List (Ty (atomicSig ℓ Pt))}
    (g : _root_.ReductionDsl.E2ESessionTag)
    {P : Env (((e2eSessionTargetIface ℓ Pt).dom g) :: Γ) → Prop}
    (retE : Expr (KO ℓ MP) (((e2eSessionTargetIface ℓ Pt).cod g) ::
        ((e2eSessionTargetIface ℓ Pt).dom g) :: Γ) (atomicSmRT ℓ Pt))
    (hqR : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) retE = true)
    (hPost : ∀ (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote)
      (y : ((e2eSessionTargetIface ℓ Pt).cod g).denote) (ρ : Env Γ),
      SessHonestAns ℓ (e2eSessionToQ ℓ Pt g x) (e2eSessionAnsFwd ℓ Pt g x y) →
      ExtSmRespHonest ℓ (retE.eval (.cons y (.cons x ρ)))) :
    CSuppNF (AnsPred.inl A) P
      (lowerPrefixOpC ℓ Pt MP w hw0 (.bind (.query g (.var .zero)) (.ret retE)))
      (fun _ sr => ExtSmRespHonest ℓ sr) := by
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree g _ rfl,
    lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 retE hqR]
  exact CSuppNF.bind
    (Ra := fun ρ1 y =>
      SessHonestAns ℓ (e2eSessionToQ ℓ Pt g (envHd ρ1)) (e2eSessionAnsFwd ℓ Pt g (envHd ρ1) y))
    (CSuppNF.query _ _ fun | .cons x _, _, y, hy => hHon g x y hy)
    (CSuppNF.ret _ fun | .cons y (.cons x ρ), ⟨_, hS⟩ => hPost x y ρ hS)

private theorem liftSessionComp_forwardExtSmC_eq {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ₀ : List (Ty (e2eSig ℓ))}
    (sq0 : Expr (e2eOps ℓ P C K decT encT) Γ₀ e2eSmQT) :
    liftSessionComp (Pt := Pt) (forwardExtSmC sq0) =
      .caseSum (liftPfxExpr (Pt := Pt) sq0)
        (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .tr (.var .zero))
          (.ret (.pair (.var .zero) (.pair .none .none))))
        (.caseSum (.var .zero)
          (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .ch (.var .zero))
            (.ret (.pair (.var .zero) (.pair .none .none))))
          (.caseSum (.var .zero)
            (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .dl (.var .zero))
              (.ret (.pair .none (.pair (.var .zero) .none))))
            (.caseSum (.var .zero)
              (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .ij (.var .zero))
                (.ret (.pair .none (.pair (.var .zero) .none))))
              (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .cr (.var .zero))
                (.ret (.pair .none (.pair .none (.var .zero)))))))) := rfl

private theorem psupp_forwardExtSm_honest {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hHon : PrefixSessHonestAns A)
    {Γ₀ : List (Ty (e2eSig ℓ))} {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₀) u → Var Γ' u)
    (sq0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀
      e2eSmQT)
    (hsq0 : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) sq0) = true)
    {P : Env Γ' → Prop} :
    PSuppNF ℓ Pt MP w hw0 A P
      (renComp ξ (liftSessionComp (Pt := Pt) (forwardExtSmC sq0)))
      (fun _ sr => ExtSmRespHonest ℓ sr) := by
  have hsq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (renExpr ξ (liftPfxExpr (Pt := Pt) sq0)) = true :=
    (qFree_renExpr _ ξ _).trans hsq0
  have hNone := extSmRespHonest_none ℓ (Pt := Pt)
  rw [liftSessionComp_forwardExtSmC_eq]
  dsimp only [renComp, renExpr,
    liftRenASB]
  unfold PSuppNF
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ hsq]
  refine CSuppNF.caseSum (psupp_fwd_arm hHon .tr _ rfl fun _ _ _ hS =>
      ⟨shortAnsAt_single_len (shortAnsAt_inl_inv (shortAnsAt_inl_inv (shortAnsAt_inl_inv
        (shortAnsAt_inl_inv hS.1)))), hNone.2⟩) ?_
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
  refine CSuppNF.caseSum (psupp_fwd_arm hHon .ch _ rfl fun _ _ _ hS =>
      ⟨shortAnsAt_single_len (shortAnsAt_inr_inv (shortAnsAt_inl_inv (shortAnsAt_inl_inv
        (shortAnsAt_inl_inv hS.1)))), hNone.2⟩) ?_
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
  refine CSuppNF.caseSum (psupp_fwd_arm hHon .dl _ rfl fun _ _ _ hS =>
      ⟨hNone.1, ⟨shortAnsAt_single_len (shortAnsAt_inr_inv (shortAnsAt_inl_inv
        (shortAnsAt_inl_inv hS.1))), hS.2⟩, hNone.2.2⟩) ?_
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
  exact CSuppNF.caseSum
    (psupp_fwd_arm hHon .ij _ rfl fun _ _ _ hS =>
      ⟨hNone.1, ⟨shortAnsAt_single_len (shortAnsAt_inr_inv (shortAnsAt_inl_inv hS.1)), hS.2⟩,
        hNone.2.2⟩)
    (psupp_fwd_arm hHon .cr _ rfl fun _ _ _ hS =>
      ⟨hNone.1, hNone.2.1, ⟨shortAnsAt_single_len (shortAnsAt_inr_inv hS.1), hS.2⟩⟩)

/-- Parametric conjunctive `PSuppNF` walk of `extSmStepHaltedC`. -/
theorem extSmStepHaltedC_psupp_gen {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    (b_step : QueryBudget) (nInst_step : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (KO ℓ MP) Γ .nat)
    (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt))
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt))
    (hqfK : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kE = true)
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true)
    {P : Env Γ → Prop}
    {Q_resp : (atomicSmRT ℓ Pt).denote → Prop}
    (hNone : Q_resp (none, (none, none)))
    (hFwd : ∀ {Γ₀ : List (Ty (e2eSig ℓ))} {Γ' : List (Ty (atomicSig ℓ Pt))}
      (ξ : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₀) u → Var Γ' u)
      (sq0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀
        e2eSmQT),
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) sq0) = true →
      ∀ {P' : Env Γ' → Prop},
        PSuppNF ℓ Pt MP w hw0 A P'
          (renComp ξ (liftSessionComp (Pt := Pt) (forwardExtSmC sq0)))
          (fun _ sr => Q_resp sr)) :
    PSuppNF ℓ Pt MP w hw0 A P
      (extSmStepHaltedC b_step nInst_step kE σE sqE)
      (fun ρ y => Q_resp y.1 ∧ ExtSmDrvPost (σE.eval ρ) y.2) := by
  have hqfArg : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair kE (.pair σE sqE)) = true := by
    simp only [qFree, hqfK, hqfS, hqfQ, Bool.and_self]
  dsimp only [extSmStepHaltedC, lift1Comp, wk1Comp, extSmStepC, letV, bindV, caseOptV,
    liftSessionComp, renComp]
  unfold PSuppNF
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ hqfArg]
  refine CSuppNF.bind
    (Ra := fun ρ (vArg : (Ty.prod .nat (.prod (drvTy S ℓ Pt) (atomicSmQT ℓ Pt))).denote) =>
      vArg.2.1 = σE.eval ρ) (CSuppNF.ret _ fun _ _ => rfl) ?_
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
  refine CSuppNF.bind
    (Ra := fun ρ1 (vp : (Ty.prod .nat (.prod (drvTy S ℓ Pt) (atomicSmQT ℓ Pt))).denote) =>
      vp.2.1 = σE.eval (envTl ρ1))
    (CSuppNF.ret _ fun ρ1 ⟨_, hEq⟩ => by rcases ρ1 with _ | ⟨⟨_, _, _⟩, _⟩; exact hEq) ?_
  refine psupp_ite_any _
    (pesupp_of_qFree rfl fun ρ2 ⟨_, hEq⟩ => ⟨hNone, by
      rcases ρ2 with _ | ⟨⟨_, _, _⟩, _ | ⟨_, _⟩⟩
      simp only [envHd_cons, envTl_cons] at hEq ⊢; subst hEq; exact extSmDrvPost_refl _⟩) ?_
  refine psupp_caseOpt_any _ (pesupp_any _)
    (pesupp_of_qFree rfl fun ρ2 ⟨⟨_, hEq⟩, _⟩ => ⟨hNone, by
      rcases ρ2 with _ | ⟨⟨_, _, _⟩, _ | ⟨_, _⟩⟩
      simp only [envHd_cons, envTl_cons] at hEq ⊢; subst hEq; exact extSmDrvPost_refl _⟩) ?_
  let τp0 : Ty (e2eSig ℓ) := .prod .nat (.prod (e2eDrvStateTy S ℓ) e2eSmQT)
  let τd0 : Ty (e2eSig ℓ) := e2eModelInstTy S ℓ
  let τim0 : Ty (e2eSig ℓ) := e2eInstMetaTy S ℓ
  let τsq0 : Ty (e2eSig ℓ) := e2eSmQT
  let τsr0 : Ty (e2eSig ℓ) := CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT
  let tp := liftTy (Pt := Pt) τp0; let td := liftTy (Pt := Pt) τd0
  let tim := liftTy (Pt := Pt) τim0; let tsq := liftTy (Pt := Pt) τsq0
  let tsr := liftTy (Pt := Pt) τsr0
  let ξ1 : ∀ {u}, Var [tp, tp] u → Var (tp :: tp :: Γ) u := bLiftRenAt tp (wk1RenAt tp Γ)
  let ξ2 : ∀ {u}, Var (liftCtx (Pt := Pt) [τd0, τp0, τp0]) u → Var (td :: tp :: tp :: Γ) u :=
    bLiftRenAt td ξ1
  let ξ3 : ∀ {u}, Var (liftCtx (Pt := Pt) [τim0, τd0, τp0, τp0]) u →
      Var (tim :: td :: tp :: tp :: Γ) u := bLiftRenAt tim ξ2
  let ξ4 : ∀ {u}, Var (liftCtx (Pt := Pt) [τsq0, τim0, τd0, τp0, τp0]) u →
      Var (tsq :: tim :: td :: tp :: tp :: Γ) u := bLiftRenAt tsq ξ3
  let ξ5 : ∀ {u}, Var (liftCtx (Pt := Pt) [τsr0, τsq0, τim0, τd0, τp0, τp0]) u →
      Var (tsr :: tsq :: tim :: td :: tp :: tp :: Γ) u := bLiftRenAt tsr ξ4
  obtain ⟨hGetQF, hGetMem⟩ := listGetOpt_drvInstMeta_qFree_and_mem
    (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) nInst_step
    (Γ₀ := [τd0, τp0, τp0]) (Γ' := td :: tp :: tp :: Γ) ξ2
    (.fst (.snd (.var (.succ .zero)))) (.fst (.var (.succ .zero))) rfl rfl
  refine psupp_caseOpt_any _ (pesupp_of_qFree hGetQF fun _ _ => rfl)
    (pesupp_of_qFree rfl fun ρ3 ⟨⟨⟨_, hEq⟩, _⟩, _⟩ => ⟨hNone, by
      rcases ρ3 with _ | ⟨_, _ | ⟨⟨_, _, _⟩, _ | ⟨_, _⟩⟩⟩
      simp only [envHd_cons, envTl_cons] at hEq ⊢; subst hEq; exact extSmDrvPost_refl _⟩) ?_
  refine psupp_ite_any _ ?_ ?_
  · refine pesupp_conseq (pesupp_pair (pesupp_of_qFree rfl fun _ _ => hNone)
      (pesupp_drvSetInstMeta_listSet nInst_step
        (Γ₀ := [τim0, τd0, τp0, τp0]) (Γ' := tim :: td :: tp :: tp :: Γ) ξ3
        (.fst (.snd (.var (.succ (.succ .zero))))) (.fst (.var (.succ (.succ .zero))))
        (.pair (.bool true) (.pair (.bool true) (.snd (.snd (.var .zero))))) rfl rfl
        (pesupp_of_qFree rfl fun ρ4 ⟨_, hOpt⟩ => by
          rcases ρ4 with _ | ⟨im, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _ | ⟨_, _⟩⟩⟩⟩
          exact ⟨im, hGetMem _ im hOpt, rfl⟩)))
      (fun _ h => h) fun ρ4 _ ⟨⟨⟨_, hEq⟩, _⟩, _⟩ hy => by
        rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _ | ⟨_, _⟩⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at hEq ⊢
        dsimp only [ξ3, ξ2, ξ1, liftPfxExpr,
          liftE2EAux, liftVar, renExpr,
          bLiftRenAt, wk1RenAt,
          liftRenASB, wk1Ren,
          Expr.eval, Env.get] at hy
        subst hEq; exact hy
  · refine psupp_caseOpt_any _ (pesupp_any _)
      (pesupp_of_qFree rfl fun ρ4 ⟨⟨⟨⟨_, hEq⟩, _⟩, _⟩, _⟩ => ⟨hNone, by
        rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _ | ⟨_, _⟩⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at hEq ⊢; subst hEq; exact extSmDrvPost_refl _⟩) ?_
    refine psupp_bind (Ra := fun _ sr => Q_resp sr)
      (hFwd (Γ₀ := [τsq0, τim0, τd0, τp0, τp0]) (Γ' := tsq :: tim :: td :: tp :: tp :: Γ)
        ξ4 (.var .zero) rfl) ?_
    refine pesupp_conseq (pesupp_pair
      (pesupp_of_qFree (R := fun _ y => Q_resp y) rfl fun ρ6 ⟨_, hQr⟩ => by
        rcases ρ6 with _ | ⟨_, _⟩; exact hQr)
      (pesupp_drvSetInstMeta_listSet nInst_step
        (Γ₀ := [τsr0, τsq0, τim0, τd0, τp0, τp0])
        (Γ' := tsr :: tsq :: tim :: td :: tp :: tp :: Γ) ξ5
        (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
        (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
        (.ite (.and (.not (imBobAccepted (.var (.succ (.succ .zero)))))
            (isBobAcceptSmRE (.var (.succ .zero)) (.var .zero)))
          (.pair (.bool true) (.pair (bhE2EInstIkACorrE b_step.q_total b_step.q_total
              (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
              (.var (.succ (.succ (.succ .zero)))))
            (.snd (.snd (.var (.succ (.succ .zero)))))))
          (.var (.succ (.succ .zero)))) rfl rfl
        (pesupp_ite_any _
          (pesupp_conseq (pesupp_pair (pesupp_of_qFree (R := fun _ _ => True) rfl fun _ _ => trivial)
            (pesupp_pair (pesupp_any _)
              (pesupp_of_qFree
                (R := fun (ρ6 : Env (tsr :: tsq :: tim :: td :: tp :: tp :: Γ)) z =>
                  z = (renExpr ξ5 (liftPfxExpr (Pt := Pt) (Γ := [τsr0, τsq0, τim0, τd0, τp0, τp0])
                    (.snd (.snd (.var (.succ (.succ .zero))))))).eval ρ6) rfl fun _ _ => rfl)))
            (fun _ h => h) fun ρ6 _ ⟨⟨⟨_, hOpt⟩, _⟩, _⟩ ⟨_, _, h22⟩ => by
              rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨im, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
              exact ⟨im, hGetMem _ im hOpt, h22⟩)
          (pesupp_of_qFree rfl fun ρ6 ⟨⟨⟨_, hOpt⟩, _⟩, _⟩ => by
            rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨im, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
            exact ⟨im, hGetMem _ im hOpt, rfl⟩))))
      (fun _ h => h) fun ρ6 _ ⟨⟨⟨⟨⟨_, hEq⟩, _⟩, _⟩, _⟩, _⟩ hy => by
        rcases ρ6 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
        simp only [envHd_cons, envTl_cons] at hEq ⊢
        dsimp only [ξ5, ξ4, ξ3, ξ2, ξ1, liftPfxExpr,
          liftE2EAux, liftVar, renExpr,
          bLiftRenAt, wk1RenAt,
          liftRenASB, wk1Ren,
          Expr.eval, Env.get] at hy
        subst hEq; exact hy

/-- **Unconditional `ExtSmDrvPost` closer on `extSmStepHaltedC`**. -/
theorem extSmStepHaltedC_drvPost {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (b_step : QueryBudget) (nInst_step : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (KO ℓ MP) Γ .nat) (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt))
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt))
    (hqfK : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kE = true)
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true) {P : Env Γ → Prop} :
    PSuppNF ℓ Pt MP w hw0 A P (extSmStepHaltedC b_step nInst_step kE σE sqE)
      (fun ρ y => ExtSmDrvPost (σE.eval ρ) y.2) :=
  (extSmStepHaltedC_psupp_gen (A := A) (Q_resp := fun _ => True) b_step nInst_step kE σE sqE
    hqfK hqfS hqfQ trivial (fun _ _ _ _ _ _ _ _ => trivial)).conseq
    (fun _ h => h) fun _ _ _ hy => hy.2

private theorem shortAns_add_inl_bh {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {nAns : ℕ} {q : S₁.Domain} {a : S₁.Range q} (h : ShortAnsAt S₁ (fun _ => nAns) q a) :
    ShortAnsAt (S₁ + S₂) (fun _ => nAns) (.inl q) a := by
  unfold ShortAnsAt at h ⊢; simp only [BitCodec.encode, List.length_cons] at h ⊢; omega

private theorem shortAns_add_inr_bh {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    [BitCodec S₁.Domain] [BitCodec S₂.Domain]
    [BitCodec (Σ q : S₁.Domain, S₁.Range q)] [BitCodec (Σ q : S₂.Domain, S₂.Range q)]
    {nAns : ℕ} {q : S₂.Domain} {a : S₂.Range q} (h : ShortAnsAt S₂ (fun _ => nAns) q a) :
    ShortAnsAt (S₁ + S₂) (fun _ => nAns) (.inr q) a := by
  unfold ShortAnsAt at h ⊢; simp only [BitCodec.encode, List.length_cons] at h ⊢; omega

private theorem shortAns_single_bh {Q R : Type} [BitCodec Q] [BitCodec R]
    {nAns : ℕ} (q : Q) {a : R} (ha : (BitCodec.encode a).length ≤ nAns) :
    ShortAnsAt (Q →ₒ R) (fun _ => nAns) q a := by
  unfold ShortAnsAt; dsimp only
  change (BitCodec.encode q ++ BitCodec.encode a).length ≤ (BitCodec.encode q).length + nAns
  rw [List.length_append]; omega

private theorem sm_lift_bh {S : Setup} {ℓ : ℕ} (sid : ℕ)
    (smq : (SessG ℓ).Domain) (r : (SessG ℓ).Range smq) {cap : ℕ}
    (hCap : cap ≤ bhAnsBudgetTight S ℓ (.inr ⟨sid, smq⟩))
    (h : ShortAnsAt (SessG ℓ) (fun _ => cap) smq r) :
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) (.inr ⟨sid, smq⟩) r := by
  unfold ShortAnsAt at h ⊢; dsimp only at h ⊢
  change (true :: (BitCodec.encode sid ++ BitCodec.encode (⟨smq, r⟩ : Σ q', (SessG ℓ).Range q'))).length ≤
    (true :: (BitCodec.encode sid ++ BitCodec.encode smq)).length + _
  simp only [List.length_cons, List.length_append]; omega

/-- **Per-value codec bridge for `ExtSmRespHonest`**. -/
theorem bhAns_of_extSmRespHonest {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w)
    (t : (BhG S ℓ).Domain) (r : (atomicSmRT ℓ Pt).denote) (hr : ExtSmRespHonest ℓ r) :
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
        ((e2eTargetGameCodecSat S ℓ Pt w).rdec t (.inr r)) ∧
      BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t (.inr r)) := by
  rcases t with (kq | ctl) | ⟨sid, smq⟩
  · exact ⟨shortAns_add_inl_bh (shortAns_add_inl_bh (shortAns_single_bh kq
      (prefixHandleAnsPost_guard_dflt ℓ (Pt := Pt) 0))), trivial⟩
  · exact ⟨shortAns_add_inl_bh (shortAns_add_inr_bh (shortAns_single_bh ctl
      (by change ([false] : List Bool).length ≤ 2 ^ 17; decide))), fun _ h => nomatch h⟩
  · obtain ⟨hwL, ⟨hrrL, hrrW⟩, ⟨hstL, hstW⟩⟩ := hr
    rcases smq with (((qTr | qCh) | qDl) | qIj) | qCr
    · exact ⟨sm_lift_bh sid _ _ le_rfl (shortAns_add_inl_bh (shortAns_add_inl_bh (shortAns_add_inl_bh
        (shortAns_add_inl_bh (shortAns_single_bh qTr hwL))))), trivial⟩
    · exact ⟨sm_lift_bh sid _ _ le_rfl (shortAns_add_inl_bh (shortAns_add_inl_bh (shortAns_add_inl_bh
        (shortAns_add_inr_bh (shortAns_single_bh qCh hwL))))), trivial⟩
    · exact ⟨sm_lift_bh sid _ _ le_rfl (shortAns_add_inl_bh (shortAns_add_inl_bh (shortAns_add_inr_bh
        (shortAns_single_bh qDl hrrL)))),
        sessAnsWordWF_imp_bhAnsWordWFSat hWin.1 S ℓ sid (.inl (.inl (.inr qDl))) _ hrrW⟩
    · exact ⟨sm_lift_bh sid _ _ le_rfl (shortAns_add_inl_bh (shortAns_add_inr_bh
        (shortAns_single_bh qIj hrrL))),
        sessAnsWordWF_imp_bhAnsWordWFSat hWin.1 S ℓ sid (.inl (.inr qIj)) _ hrrW⟩
    · have hid : r.2.2.map id = r.2.2 := by cases r.2.2 <;> rfl
      refine ⟨sm_lift_bh sid _ _ le_rfl (shortAns_add_inr_bh (shortAns_single_bh qCr ?_)),
        sessAnsWordWF_imp_bhAnsWordWFSat hWin.1 S ℓ sid (.inr qCr) _ ?_⟩
      · change (BitCodec.encode (r.2.2.map id)).length ≤ 18 * ℓ + 2 ^ 26; rwa [hid]
      · change ∀ g0, r.2.2.map id = some g0 → _; rw [hid]; exact hstW

/-- **Honest-response `PSuppNF` closer on `extSmStepHaltedC`** under `PrefixSessHonestAns A`. -/
theorem extSmStepHaltedC_honest_resp {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hHon : PrefixSessHonestAns A)
    (t : (BhG S ℓ).Domain) (b_step : QueryBudget) (nInst_step : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (KO ℓ MP) Γ .nat) (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt))
    (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt))
    (hqfK : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kE = true)
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true)
    (hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true) {P : Env Γ → Prop} :
    PSuppNF ℓ Pt MP w (hwPos hWin) A P (extSmStepHaltedC b_step nInst_step kE σE sqE)
      (fun _ y =>
        ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
          ((e2eTargetGameCodecSat S ℓ Pt w).rdec t (.inr y.1)) ∧
        BhAnsWordWFSat w S ℓ t
          ((e2eTargetGameCodecSat S ℓ Pt w).rdec t (.inr y.1))) :=
  (extSmStepHaltedC_psupp_gen (A := A) (Q_resp := ExtSmRespHonest ℓ) b_step nInst_step kE σE sqE
    hqfK hqfS hqfQ (extSmRespHonest_none ℓ)
    (fun ξ sq0 hsq => psupp_forwardExtSm_honest hHon ξ sq0 hsq)).conseq
    (fun _ h => h) fun _ y _ hy => bhAns_of_extSmRespHonest S ℓ w hWin t y.1 hy.1

private theorem mem_support_of_mem_support_simulateQ {ι₁ ι₂ : Type}
    {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (impl : QueryImpl S₁ (OracleComp S₂)) {β : Type} (mx : OracleComp S₁ β) :
    support (simulateQ impl mx) ⊆ support mx := by
  induction mx using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q k ih =>
      intro b hb
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        mem_support_bind_iff] at hb
      obtain ⟨u, _, hb'⟩ := hb
      simp only [support_bind, support_query, Set.mem_iUnion, Set.mem_univ, exists_const]
      exact ⟨u, ih u hb'⟩

/-- **Generic `AnswersIn` → `gsupp` support bridge**. -/
theorem support_simulateQ_subset_gsupp_of_answersIn {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp spec'))
    {A : AnsPred I} (hA : AnswersIn impl A) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    support (simulateQ impl oa) ⊆ gsupp I A oa := by
  intro v hv
  have hSome : some v ∈ support (some <$> simulateQ impl oa) := by
    simp only [support_map, Set.mem_image]; exact ⟨v, hv, rfl⟩
  rw [← simulateQ_ansGuard_run impl A hA oa] at hSome
  exact mem_support_of_mem_support_simulateQ impl _ hSome

/-- **`restrictHonest (MPrimSessHonest ℓ)` → `gsupp ... prefixHonestAnsPred` bridge**. -/
theorem mem_gsupp_prefixHonestAnsPred_of_support_restrictHonest
    (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec (prefixLiftIface ℓ Pt MP w hw0)) α) :
    let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
    support (simulateQ
        (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ eW.impl) oa) ⊆
      gsupp (prefixLiftIface ℓ Pt MP w hw0) (prefixHonestAnsPred ℓ Pt MP w hw0) oa := by
  intro eW
  refine support_simulateQ_subset_gsupp_of_answersIn _
    (answersIn_restrictHonest_comp eW (MPrimSessHonest ℓ)
      (prefixHonestAnsPred ℓ Pt MP w hw0) fun g x a ha => ?_) oa
  exact Eq.mp (congrArg (MPrimSessHonest ℓ ((prefixWireBij ℓ Pt MP w hw0).toQ g x) ·)
    ((prefixWireBij ℓ Pt MP w hw0).fwd_back g x a).symm) ha

end ExtSmStep

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem

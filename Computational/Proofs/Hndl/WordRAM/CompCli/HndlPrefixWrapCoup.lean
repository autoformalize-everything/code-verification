/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.M4ReductionsIface -- proof-setup: allow-public-import BhTargetAdvPerInstanceBounded appears in public signature
public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import bhHndlPrefixRedWithSessionTracked, TargetFsGuarded, pqxdhKeyIndImpl1KeyHndl appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlBhGoodAns appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapProg -- proof-setup: allow-public-import hndlPrefixWrapTransducer and HndlPrefixCompiledPack appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import eqOnAnsPred appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessHonestAns appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import bankSz appears in public signatures
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapCoup1
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets
import Computational.Proofs.LibsignalCli.MainHaltedDefs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# End-to-End Honest Kernel Coupling for `hndlPrefixWrapTransducer` (`HndlPrefixWrapCoup`)

Bridges the shallow HNDL session-tracked prefix reduction
`bhHndlPrefixRedWithSessionTracked (kemFailCoreTracker C.F K) P (pqxdhKeyIndImpl1KeyHndl S P) ... k`
on `B_A` directly to `Rw_hndl.{eval1Kernel, eval2Kernel}` (`hndlPrefixWrapTransducer`) on any
`B_raw` agreeing with `B_A` under `eqOnAnsPred (hndlBhGoodAns w S ℓ b qStart)` by combining
`HndlPrefixWrapCoup1` (Steps 1–2) with direct honest-phase coupling (Step 4) and `B_A ↔ B_raw`
transport (Step 5), exporting `hndlPrefixWrap_kernel_coupling_closed`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapCoup

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMTransducerMid RAMWordWindow ShortAnsAt TwoStageRAMTransducer
  ansBudgetSum evalRAMPhase runRAMHandleLoop runRAMStage1Loop stepFuel)
open _root_.ReductionDsl (Comp E2ESessionTag Env Expr GhostStT Iface Mid TwoStageCostedReduction Ty
  atomicE2EOps atomicPureOps atomicSig boolToParty e2eSessionTargetIface keyIndQenc partyToBool
  prefixCtxT runFuel sidV smQT smQenc smRT)
open _root_.CryptoGames (Party)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes SessAdv bhModelSmDefault configRefuseEarlyBobCorr
  e2eTargetGameCodec paramsIdsWithSpqr sessionSchemeFixedSpk stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessGA mprimAnsBudget
  sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG modelCls prefixWire)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps prefixSubprogramsHalted
  redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (drvTy haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (prepLocalSmE2EE prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (promoteSlotKHaltedC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp castExpr liftE2EExpr
  liftE2EExpr_eval liftSessionComp liftSessionTag sessHTy)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext bindV caseOptV caseSumV eCaseOpt eCaseSum eLet
  hdrEkA hdrIkA hdrKemCt hdrOpkId hdrPqId hdrSpkId isSomeE letV optMapE)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (drvHaltedTy prefixHandlePostHalted
  prefixHandlePreHalted prefixKiStepHaltedC_queries prefixRedHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval (e2eTargetGameCodec_rdec_atomicGameRespEnc)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (extSmStepC filterDeliverE
  filterInjectE filterSmQueryE forwardExtSmC mkDeliverSmQE mkInjectSmQE)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (bhDrvSessionInitPrinE bhInitRegIdE hdrEqE
  imBobAccepted miHdr miSid optPu32EqE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftEnv liftTy liftVal
  liftVar renExpr wk1Comp)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listGetOptE)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval TEmbed guardQ liftC liftE
  qFree simulateQ_liftC_eval withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRawTbl e2eRest modelRawTbl sim_ansOK_raw)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt mprim_tightShortAnsAt)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.Hndl.CompCli.Defs (TargetFsGuarded bhHndlPrefixRedWithSessionTracked
  pqxdhKeyIndImpl1KeyHndl)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (bhAnsBudgetTight_le_hndlBhAnsBudget
  hndlBhAnsBudget hndlBhGoodAns)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile (HndlPrefixCompiledPack
  hndlPrefixDelta hndlPrefixInv1 hndlPrefixInv2 hndlPrefixInvP hndlPrefixReach1 hndlPrefixReach2
  hndlPrefixReachP hndlPrefixTransducer hndlPrefixInv1_step_down hndlPrefixInv2_step_down
  hndlPrefixReach1_step_down hndlPrefixReach2_step_down)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs (hndlPrefixRedRaw)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds (hndlPrefixRedGuarded
  hndlPrefixRedGuarded_chDone_congr hndlPrefixRedGuarded_finish_eval
  hndlPrefixRedGuarded_handlePost_congr hndlPrefixRedGuarded_handlePre_congr
  hndlPrefixRedGuarded_init_congr hndlPrefixRedGuarded_resume_congr)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard (RAMDataFits ramDataFits_empty)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec
  (fst_mem_support_of_mem_support_trackCorrFlag isNonCorrSessDomain isSessDomain trackCorrFlag
    trackCorrFlagStep trackCorrFlag_bind trackCorrFlag_map trackCorrFlag_pure)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh (extractDhSecretsResp revDhPostProg
  revDhPostProg_spec revDhPreProg revDhPreProg_spec)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapCoup1 (dhSecretsGameRespE2EE
  env_get_succ env_get_zero hndlPrefixRedSemantic hndlPrefixRedSemanticGuarded
  hndlPrefixRedSemanticGuarded_eval1_and_eval2_eq hndlPrefixRedSemantic_stage12_eq_bhHndl
  hndlQEncBundle32OkE2EE hndlQEncBundle32OkE2EE_eval_eq_pure isRevealDhSecretsE2EE
  isRevealDhSecretsE2EE_eval isRevealDhSecretsQ isRevealDhSecretsQ_eq_false
  isRevealDhSecretsQ_revDh prefixSubsHndl rdec_dhSecretsGameRespE2EE
  reSampR2_hndlPrefixRedSemanticGuarded_deq)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapProg (hndlPrefixWrapTransducer
  hndlPrefixWrap_honest_phases proj12 proj12_touched)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (encInRevDhBits_len encode_revDh_bh s7)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono exprOpsB
  exprOps_of_exprOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG phaseOKG_coup)
open Computational.Proofs.WordRAM.Compile.Compiled (gsupp_of_simulateQ)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (queries_reSampC reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup optionT_lift_inj simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight
  deqOnAnsPred eqOnAnsPred restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp isPure_liftE2E)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO stOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound (targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNat_inOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi.Internal
  (liftVal_unliftVal unliftVal unliftVal_liftVal unliftVal_prod_fst unliftVal_prod_snd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling.Internal
  (liftVal_list_length)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (guardPurePrefixRed2
  haltedPurePrefixRed2Guarded qEncBundle32OkPureE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (liftC_renameM
  reSampC_renameM renComp_eq_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (gsupp_liftPureRed2_handlePre
  liftE_eq_ret_of_qFree lowerPrefixOpC lowerPrefixOpC_bind lowerPrefixOpC_caseOpt_of_qFree
  lowerPrefixOpC_caseSum_of_qFree lowerPrefixOpC_ite_of_qFree lowerPrefixOpC_ret_of_qFree
  prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos modelTblOK_modelRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  e2eSessionTargetIfaceR fwdU_e2eSessionTargetIfaceR_wQ liftPureRed2 prefixLiftIface prefixWireBij)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (fwdU_withOpQ_isQueryBoundP_zero
  liftC_queries_wOrig wOrig)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (wQ)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest
  SessHonestAns)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (sessNoneDflt
  sessNoneDflt_honest)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compUnInl_eval)
open Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
  (gameRTrackHalted_deq_of_honestBound)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap
  (advGameBounded_of_bhTargetAdvPerInstanceBounded isQueryBoundP_restrictAnsPred_of_deqOnAnsPred)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst (MPrimSessHonestBoth
  bhGA_encode_sigma_eq gameRTrackHalted_deq_of_bothHonest midToRes
  mprimSessHonestBoth_imp_honest mprimSessHonestBoth_imp_short post_of_stepAt_evalRAMPhase
  sessHonestAns_nonempty support_restrictAnsPred_mono)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso evalRAMPhase_transport)

/-! ## §4. Step 4 — Direct Honest-Phase Coupling `reSampR2 hndlPrefixRedSemanticGuarded` ↔ `Rw_hndl` -/

section Step4Coupling

private theorem mem_support_of_mem_support_simulateQ {ι₁ ι₂ : Type}
    {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂} {α : Type}
    (impl : QueryImpl W₁ (OracleComp W₂)) (c : OracleComp W₁ α) {y : α}
    (hy : y ∈ support (simulateQ impl c)) : y ∈ support c := by
  induction c using OracleComp.inductionOn with
  | pure a => simpa using hy
  | query_bind q mx ih =>
      rw [simulateQ_query_bind, mem_support_bind_iff] at hy
      rcases hy with ⟨r, _, hmr⟩
      rw [mem_support_bind_iff]
      exact ⟨r, mem_support_query q r, ih r hmr⟩

private theorem coup_lift_margins {ι : Type} {W : OracleSpec ι} {α β : Type} {R : α → β → Prop}
    {x : OracleComp W α} {y : OracleComp W β}
    (h : Coup R (OptionT.lift x) (OptionT.lift y)) :
    ∃ J : OptionT (OracleComp W) (α × β),
      Option.map Prod.fst <$> J.run = some <$> x ∧
      Option.map Prod.snd <$> J.run = some <$> y ∧
      ∀ p, some p ∈ support J.run → R p.1 p.2 := by
  obtain ⟨J, hJ1, hJ2, hJS⟩ := h
  exact ⟨J, by simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ1,
    by simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ2, hJS⟩

private theorem optionT_lift_eq_map_some {ι : Type} {W : OracleSpec ι} {α : Type}
    (x : OracleComp W α) : (x >>= fun a => pure (some a)) = some <$> x := by
  rw [map_eq_bind_pure_comp]; rfl

private theorem mem_support_of_map_some {ι : Type} {W : OracleSpec ι} {α β : Type}
    {m : OracleComp W (Option α)} {x : OracleComp W β} {f : α → β} {p : α}
    (hm : Option.map f <$> m = some <$> x) (hp : some p ∈ support m) : f p ∈ support x := by
  have hmem : some (f p) ∈ support (some <$> x) := by
    rw [← hm, support_map]; exact Set.mem_image_of_mem _ hp
  rw [support_map, Set.mem_image] at hmem
  rcases hmem with ⟨a, ha, hEq⟩
  exact Option.some.inj hEq ▸ ha

/-- Generic `Coup` transport through any `simulateQ fImpl` (preserving `OptionT.lift`). -/
private theorem coup_simulateQ {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    {α β : Type} {R : α → β → Prop}
    (fImpl : QueryImpl W₁ (OracleComp W₂))
    {x : OracleComp W₁ α} {y : OracleComp W₁ β}
    (h : Coup R (OptionT.lift x) (OptionT.lift y)) :
    Coup R (OptionT.lift (simulateQ fImpl x)) (OptionT.lift (simulateQ fImpl y)) := by
  obtain ⟨J, h1, h2, hJS⟩ := coup_lift_margins h
  have hM : ∀ {γ : Type} {z : OracleComp W₁ γ} (f : α × β → γ),
      Option.map f <$> J.run = some <$> z →
      f <$> OptionT.mk (simulateQ fImpl J.run) = OptionT.lift (simulateQ fImpl z) := by
    intro γ z f hf
    apply OptionT.ext
    simp only [OptionT.run_map, OptionT.run_mk, OptionT.run_lift, optionT_lift_eq_map_some,
      ← simulateQ_map]
    exact congrArg (simulateQ fImpl) hf
  exact ⟨OptionT.mk (simulateQ fImpl J.run), hM Prod.fst h1, hM Prod.snd h2,
    fun p hp => hJS p (mem_support_of_mem_support_simulateQ fImpl J.run hp)⟩

/-- Extract `EvalDistEq` (`=ᵈ`) for `ProbComp` binds directly from a `Coup` on `OptionT.lift`. -/
private theorem evalDistEq_bind_of_coup {α β : Type} {R : α → β → Prop}
    {x : ProbComp α} {y : ProbComp β}
    (h : Coup R (OptionT.lift x) (OptionT.lift y))
    (f : α → ProbComp Bool) (g : β → ProbComp Bool)
    (hfg : ∀ a b, R a b → f a =ᵈ g b) :
    (x >>= f) =ᵈ (y >>= g) := by
  obtain ⟨J, h1, h2, hJS⟩ := coup_lift_margins h
  have hSide : ∀ {γ : Type} (z : ProbComp γ) (k : γ → ProbComp Bool) (proj : α × β → γ),
      Option.map proj <$> J.run = some <$> z →
      (z >>= k) = (J.run >>= fun o => Option.elim o (pure false) (fun p => k (proj p))) := by
    intro γ z k proj hp
    have h0 : (z >>= k) = ((some <$> z) >>= fun o => Option.elim o (pure false) k) := by
      rw [bind_map_left]; rfl
    rw [h0, ← hp, bind_map_left]
    exact bind_congr fun o => by cases o <;> rfl
  rw [hSide x f Prod.fst h1, hSide y g Prod.snd h2]
  let : MeasurableSpace Bool := ⊤
  refine evalDistEq_iff_evalDist_eq.mpr
    (OracleComp.evalDist_bind_congr_of_support J.run _ _ fun o ho => ?_)
  cases o with
  | none => rfl
  | some p => exact (hfg p.1 p.2 (hJS p ho)).evalDist_eq

/-- Support witness from `Coup` on `OptionT.lift` (right → left). -/
private theorem exists_left_of_coup_lift {ι : Type} {W : OracleSpec ι}
    {α β : Type} {R : α → β → Prop} {x : OracleComp W α} {y : OracleComp W β}
    (h : Coup R (OptionT.lift x) (OptionT.lift y)) {b : β} (hb : b ∈ support y) :
    ∃ a ∈ support x, R a b := by
  obtain ⟨J, h1, h2, hJS⟩ := coup_lift_margins h
  have hmem : some b ∈ support (Option.map Prod.snd <$> J.run) := by
    rw [h2, support_map]; exact Set.mem_image_of_mem _ hb
  rw [support_map, Set.mem_image] at hmem
  rcases hmem with ⟨_ | p, ho, hEq⟩
  · cases hEq
  · cases hEq; exact ⟨p.1, mem_support_of_map_some h1 ho, hJS p ho⟩

private theorem coup_symm {ι : Type} {W : OracleSpec ι} {α β : Type} {R : α → β → Prop}
    {x : OptionT (OracleComp W) α} {y : OptionT (OracleComp W) β} (h : Coup R x y) :
    Coup (fun b a => R a b) y x := by
  obtain ⟨J, h1, h2, hs⟩ := h
  refine ⟨Prod.swap <$> J, by rw [Functor.map_map]; exact h2, by rw [Functor.map_map]; exact h1, ?_⟩
  intro p hp
  simp only [OptionT.run_map, support_map, Set.mem_image] at hp
  rcases hp with ⟨_ | q, ho, hEq⟩
  · cases hEq
  · cases hEq; exact hs q ho

private theorem coup_mono {ι : Type} {W : OracleSpec ι} {α β : Type} {R R' : α → β → Prop}
    {x : OptionT (OracleComp W) α} {y : OptionT (OracleComp W) β}
    (h : Coup R x y) (hImp : ∀ a b, R a b → R' a b) : Coup R' x y :=
  let ⟨J, h1, h2, hs⟩ := h; ⟨J, h1, h2, fun p hp => hImp p.1 p.2 (hs p hp)⟩

private theorem coup_eq_right {ι : Type} {W : OracleSpec ι} {α β : Type} {R : α → β → Prop}
    {x : OptionT (OracleComp W) α} {y y' : OptionT (OracleComp W) β}
    (h : Coup R x y) (heq : y = y') : Coup R x y' := heq ▸ h

private theorem coup_of_eq_right {ι : Type} {W : OracleSpec ι} {α β : Type} {R : α → β → Prop}
    {x : OptionT (OracleComp W) α} {y y' : OptionT (OracleComp W) β}
    (heq : y' = y) (h : Coup R x y) : Coup R x y' := heq.symm ▸ h

private theorem coup_of_eq_both {ι : Type} {W : OracleSpec ι} {α β : Type} {R : α → β → Prop}
    {x x' : OptionT (OracleComp W) α} {y y' : OptionT (OracleComp W) β}
    (hx : x' = x) (hy : y' = y) (h : Coup R x y) : Coup R x' y' := hx.symm ▸ hy.symm ▸ h

private theorem coup_strengthen_left {ι : Type} {W : OracleSpec ι} {α β : Type}
    {R : α → β → Prop} {P : α → Prop} {x : OracleComp W α} {y : OracleComp W β}
    (h : Coup R (OptionT.lift x) (OptionT.lift y)) (hP : ∀ a ∈ support x, P a) :
    Coup (fun a b => P a ∧ R a b) (OptionT.lift x) (OptionT.lift y) := by
  obtain ⟨J, h1, h2, hJR⟩ := coup_lift_margins h
  refine ⟨J, ?_, ?_, fun p hp => ⟨hP p.1 (mem_support_of_map_some h1 hp), hJR p hp⟩⟩ <;>
    (apply OptionT.ext; simpa [OptionT.run_map, OptionT.run_lift, optionT_lift_eq_map_some] using ‹_›)

private theorem coup_strengthen_right {ι : Type} {W : OracleSpec ι} {α β : Type}
    {R : α → β → Prop} {Q : β → Prop} {x : OracleComp W α} {y : OracleComp W β}
    (h : Coup R (OptionT.lift x) (OptionT.lift y)) (hQ : ∀ b ∈ support y, Q b) :
    Coup (fun a b => R a b ∧ Q b) (OptionT.lift x) (OptionT.lift y) :=
  coup_mono (coup_symm (coup_strengthen_left (coup_symm h) hQ)) fun _ _ h' => ⟨h'.2, h'.1⟩

private theorem exists_right_of_coup_lift {ι : Type} {W : OracleSpec ι}
    {α β : Type} {R : α → β → Prop} {x : OracleComp W α} {y : OracleComp W β}
    (h : Coup R (OptionT.lift x) (OptionT.lift y)) {a : α} (ha : a ∈ support x) :
    ∃ b ∈ support y, R a b :=
  exists_left_of_coup_lift (coup_symm h) ha

private theorem construct_query_bind_spec {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (hp : α → β)
    (hq : ∀ (t : spec.Domain), (spec.Range t → OracleComp spec α) → (spec.Range t → β) → β)
    (t : spec.Domain) (mx : spec.Range t → OracleComp spec α) :
    OracleComp.construct (C := fun _ => β) hp hq
      ((query (spec := spec) t : OracleComp spec (spec.Range t)) >>= mx) =
    hq t mx (fun u => OracleComp.construct (C := fun _ => β) hp hq (mx u)) :=
  OracleComp.construct_query_bind (C := fun _ => β) t mx hp hq

private theorem simulateQ_query_loc {ι : Type} {W : OracleSpec.{0, 0} ι}
    {m : Type → Type} [Monad m] [LawfulMonad m] (so : QueryImpl W m) (t : W.Domain) :
    simulateQ so (query (spec := W) t) = so t := by
  simp [OracleSpec.query]

private theorem dite_pos_cls {p : Prop} {α : Type*} {a : p → α} {b : ¬ p → α} (h : p) :
    @dite α p (Classical.propDecidable p) a b = a h := by
  cases Classical.propDecidable p with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-! ### Shared context bundles & short reducible operators -/

private abbrev MpSess (ℓ : ℕ) (Pt : Type) := MPrimGA ℓ Pt + SessGA ℓ
private abbrev resHon {Pt : Type} [BitCodec Pt] (ℓ : ℕ) :=
  restrictAnsPred (spec := MpSess ℓ Pt) (MPrimSessHonestBoth (Pt := Pt) ℓ)
private abbrev resSess (ℓ : ℕ) := restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)
private abbrev resBh (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :=
  restrictAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)
private abbrev evPhase {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w : ℕ) {r : ℕ}
    (p : RAMProgram r) (fuel : ℕ) (snap : RAMSnapshot r) (bs : List Bool) :=
  evalRAMPhase (spec := MpSess ℓ Pt) w RAMMacros.none p fuel snap bs
private abbrev e2eDrvTy (S : Setup) (ℓ : ℕ) := Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ
private abbrev e2eInstTy (S : Setup) (ℓ : ℕ) := Computational.Proofs.E2E.Dsl.M3Interfaces.e2eModelInstTy S ℓ
private abbrev e2eMetaTy (S : Setup) (ℓ : ℕ) := Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ
private abbrev e2eSmQT (ℓ : ℕ) := CryptoVerification.E2E.Costed.smQT (ℓ := ℓ)
private abbrev e2eSmRT (ℓ : ℕ) := CryptoVerification.E2E.Costed.smRT (ℓ := ℓ) CryptoVerification.E2E.Costed.GhostStT
private abbrev E2ESig := CryptoVerification.E2E.Costed.e2eSig
private abbrev smQencC := @CryptoVerification.E2E.Costed.smQenc
private abbrev SmSpec (ℓ : ℕ) := _root_.CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
private abbrev e2eOpsMP {Pt : Type} (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) :=
  CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
private abbrev extArgTy (S : Setup) (ℓ : ℕ) := Ty.prod .nat (.prod (e2eDrvTy S ℓ) (e2eSmQT ℓ))
private abbrev extBodyC {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (nInst qTot : ℕ) :=
  liftSessionComp (Pt := Pt) (extSmStepC (S := S) (ℓ := ℓ) (Pt := Pt)
    (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
    (Γ := [extArgTy S ℓ]) nInst qTot qTot (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))

section WithPt

variable {Pt : Type}

section FullPt1
variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

/-- Real-`MPrim` evaluation `QueryImpl` mapping `specAnsPred (MpSess ℓ Pt) (MPrimSessHonestBoth ℓ)`
into `OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ))`. -/
private def evalMPrimHonest {ℓ : ℕ} (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP_b : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP_b.P)
    (hSpqr : SpqrOutBounded MP_b.P) :
    QueryImpl (unifSpec + specAnsPred (MpSess ℓ Pt) (MPrimSessHonestBoth ℓ))
      (OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)))
  | .inl u => OracleSpec.query (spec := unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) (.inl u)
  | .inr (.inl (.inl p)) =>
      let c := SignalPqxdh.primImpl MP_b.P p
      have hFitT := mprim_tightShortAnsAt ℓ Pt hPtLe MP_b hP hSpqr
      have hFitS := mprim_shortAnsAt ℓ Pt hPtLe MP_b hP hSpqr
      liftM ((fun x : Subtype (MonadAttach.CanReturn c) =>
        (⟨x.1, ⟨hFitT (.inl p) x.1 x.2, hFitS (.inl p) x.1 x.2⟩⟩ :
          { a // MPrimSessHonestBoth (Pt := Pt) ℓ (.inl (.inl p)) a })) <$> MonadAttach.attach c)
  | .inr (.inl (.inr p)) =>
      let c := SessionPrim.sessPrimImpl ℓ Pt
        MP_b.sP.C MP_b.sP.K MP_b.sP.Dh MP_b.sP.encPt MP_b.sP.encT MP_b.sP.decT MP_b.sP.lam p
      have hFitT := mprim_tightShortAnsAt ℓ Pt hPtLe MP_b hP hSpqr
      have hFitS := mprim_shortAnsAt ℓ Pt hPtLe MP_b hP hSpqr
      liftM ((fun x : Subtype (MonadAttach.CanReturn c) =>
        (⟨x.1, ⟨hFitT (.inr p) x.1 x.2, hFitS (.inr p) x.1 x.2⟩⟩ :
          { a // MPrimSessHonestBoth (Pt := Pt) ℓ (.inl (.inr p)) a })) <$> MonadAttach.attach c)
  | .inr (.inr sq) =>
      (OracleSpec.query (spec := unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) (.inr sq) :
        OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ))
          { a : (SessGA ℓ).Range sq // SessHonestAns ℓ sq a })

omit [Inhabited Pt] in
private theorem evalMPrimHonest_compose_restrictAnsPred {ℓ : ℕ}
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (MP_b : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP_b.P) (hSpqr : SpqrOutBounded MP_b.P) :
    evalMPrimHonest hPtLe MP_b hP hSpqr ∘ₛ resHon ℓ =
      resSess ℓ ∘ₛ simMPrimAdv ℓ Pt MP_b (SessGA ℓ) := by
  have hLiftProb : ∀ {α : Type} (c : ProbComp α),
      simulateQ (resSess ℓ) (liftM c : OracleComp (unifSpec + SessGA ℓ) α) =
        (liftM c : OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) α) := by
    intro α c
    induction c using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind _ _ ih => rw [liftM_bind, simulateQ_bind]; exact bind_congr ih
  have hMapLift : ∀ {α β : Type} (f : α → β) (c : ProbComp α),
      f <$> (liftM c : OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) α) =
        (liftM (f <$> c) : OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) β) := by
    intro α β f c
    induction c using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind _ _ _ => simp [map_eq_bind_pure_comp, bind_assoc]
  funext t
  rcases t with u | ((p | p) | sq)
  · simp only [QueryImpl.compose, restrictAnsPred, simMPrimAdv]
    rw [simulateQ_query_loc, simulateQ_query_loc]; simp [evalMPrimHonest, resSess, restrictAnsPred, OracleSpec.query]
  · simp only [QueryImpl.compose, restrictAnsPred, simMPrimAdv]
    rw [simulateQ_map, simulateQ_query_loc]; dsimp only [evalMPrimHonest]
    rw [hLiftProb, hMapLift, Functor.map_map]
    change liftM (Subtype.val <$> MonadAttach.attach (SignalPqxdh.primImpl MP_b.P p)) = _
    rw [WeaklyLawfulMonadAttach.map_attach]
  · simp only [QueryImpl.compose, restrictAnsPred, simMPrimAdv]
    rw [simulateQ_map, simulateQ_query_loc]; dsimp only [evalMPrimHonest]
    rw [hLiftProb, hMapLift, Functor.map_map]
    let c := SessionPrim.sessPrimImpl ℓ Pt
      MP_b.sP.C MP_b.sP.K MP_b.sP.Dh MP_b.sP.encPt MP_b.sP.encT MP_b.sP.decT MP_b.sP.lam p
    change liftM (Subtype.val <$> MonadAttach.attach c) = _
    rw [WeaklyLawfulMonadAttach.map_attach]
  · simp only [QueryImpl.compose, restrictAnsPred, simMPrimAdv]
    rw [simulateQ_map, simulateQ_query_loc, simulateQ_query_loc]; simp [evalMPrimHonest, resSess, restrictAnsPred, OracleSpec.query]; rfl

end FullPt1

private theorem simMPrimAdv_eq_mpSim [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ} (MP_b : ModelPrimBundle ℓ Pt) :
    simMPrimAdv ℓ Pt MP_b (SessGA ℓ) = (mpArgsOfBundle MP_b).sim (SessG ℓ) := by
  funext t; rcases t with u | ((p | p) | sq) <;> rfl

private theorem wireIso_prefixWireBij_impl_eq_wireBridge [BitCodec Pt] {ℓ w : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) :
    @WireIso.impl _ _ (wireSpec (prefixLiftIface ℓ Pt MP w hw0)) (MPrimG ℓ Pt + SessG ℓ)
        (prefixWireBij ℓ Pt MP w hw0).domCodec (prefixWireBij ℓ Pt MP w hw0).pairCodec _ _
        (WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)) =
      wireBridge (prefixLiftIface ℓ Pt MP w hw0) := by
  funext q; rcases q with u | ⟨g, x⟩
  · rfl
  · exact ((prefixWireBij ℓ Pt MP w hw0).bridge g x).symm

section FullPt2
variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

omit [Inhabited Pt] in
private theorem simMPrim_wireEval_eq {ℓ w : ℕ} {MP_b : ModelPrimBundle ℓ Pt} (hw0 : 0 < w)
    (hPtLe : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP_b.P) (hSpqr : SpqrOutBounded MP_b.P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt (mpArgsOfBundle MP_b) w hw0) Γ t)
    (ρ : Env Γ) :
    let e := WireIso.ofBij (prefixWireBij ℓ Pt (mpArgsOfBundle MP_b) w hw0)
    simulateQ (evalMPrimHonest hPtLe MP_b hP hSpqr) (simulateQ (resHon ℓ ∘ₛ e.impl) (wireEval cm ρ)) =
      simulateQ (resSess ℓ) (simulateQ ((mpArgsOfBundle MP_b).sim (SessG ℓ)) (cm.eval ρ)) := by
  intro e
  rw [QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose (evalMPrimHonest _ _ _ _),
    evalMPrimHonest_compose_restrictAnsPred hPtLe MP_b hP hSpqr,
    QueryImpl.simulateQ_compose, simMPrimAdv_eq_mpSim MP_b,
    wireIso_prefixWireBij_impl_eq_wireBridge (mpArgsOfBundle MP_b) hw0, wireBridge_sound]

end FullPt2

private def haltedPrefixSubs (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart : ℕ) :=
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  { subs0 with
    promoteSlotKC := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC nInst kE idxOptE σE
    promoteSlotKCost := fun _ => subs0.promoteSlotKCost nInst
    promoteSlotKSize := fun _ => subs0.promoteSlotKSize nInst
    promoteSlotKC_cost := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_cost nInst kE idxOptE σE
    promoteSlotKC_size := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_size nInst kE idxOptE σE
    promoteSlotKC_queries := fun _ {_} kE idxOptE σE w => subs0.promoteSlotKC_queries nInst kE idxOptE σE w }

section FullPt2b
variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

private structure WrapCtx (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] where
  S : Setup
  ℓ : ℕ
  MP : ModelPrimArgs ℓ Pt
  qep : ℕ
  w : ℕ
  n : ℕ
  hWin : RAMWordWindow w
  hLaw : LawfulBitCodec Pt
  hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw
  hP : CryptoWellFormedPrimitivesδ MP.P
  hSpqr : SpqrOutBounded MP.P
  b : QueryBudget
  qStart : ℕ
  qs : ℕ → ℕ
  k : ℕ

private abbrev WrapCtx.hw0 (c : WrapCtx Pt) : 0 < c.w := hwPos c.hWin
private abbrev WrapCtx.b_on (c : WrapCtx Pt) : QueryBudget := onlineClampedBudget c.b
private abbrev WrapCtx.qDR (c : WrapCtx Pt) : ℕ := ∑ i ∈ Finset.range c.qStart, c.qs i
private abbrev WrapCtx.qInst (c : WrapCtx Pt) : ℕ := Finset.sup (Finset.range c.qStart) c.qs
private abbrev WrapCtx.qTot (c : WrapCtx Pt) : ℕ := c.b.q_total + c.qStart + c.qDR
private abbrev WrapCtx.nInst (c : WrapCtx Pt) : ℕ :=
  min c.qStart (min (min c.b.q_on c.b.q_total) c.S.N_send_tot)
private abbrev WrapCtx.nIO (c : WrapCtx Pt) : ℕ := sessionIOBound c.ℓ c.qep c.n
private abbrev WrapCtx.nDh (c : WrapCtx Pt) : ℕ := min (min c.b.q_on c.b.q_total) c.S.N_dh
private abbrev WrapCtx.ws (c : WrapCtx Pt) := prefixWire c.S c.ℓ Pt
private abbrev WrapCtx.P_bh (c : WrapCtx Pt) := hndlBhGoodAns c.w c.S c.ℓ c.b c.qStart
private abbrev WrapCtx.P_hon (c : WrapCtx Pt) := MPrimSessHonestBoth (Pt := Pt) c.ℓ
private abbrev WrapCtx.Cd (c : WrapCtx Pt) := e2eTargetGameCodec c.S c.ℓ Pt
private abbrev WrapCtx.CdSat (c : WrapCtx Pt) := e2eTargetGameCodecSat c.S c.ℓ Pt c.w
private abbrev WrapCtx.iface (c : WrapCtx Pt) := prefixLiftIface c.ℓ Pt c.MP c.w c.hw0
private abbrev WrapCtx.qcs (c : WrapCtx Pt) :=
  prefixLiftQueryCodecSpecInst c.ℓ c.qep c.w c.n c.MP c.hWin c.hLaw c.hPtW c.hP c.hSpqr
private abbrev WrapCtx.eWire (c : WrapCtx Pt) := WireIso.ofBij (prefixWireBij c.ℓ Pt c.MP c.w c.hw0)
private abbrev WrapCtx.implHon (c : WrapCtx Pt) := resHon c.ℓ ∘ₛ c.eWire.impl
private abbrev WrapCtx.subs (c : WrapCtx Pt) := haltedPrefixSubs c.S c.ℓ c.MP c.b c.qStart
private abbrev WrapCtx.R (c : WrapCtx Pt) :=
  hndlPrefixTransducer c.S c.ℓ c.MP c.qep c.w c.n c.hWin c.hLaw c.hPtW c.hP c.hSpqr c.b c.qStart c.qs c.k
private abbrev WrapCtx.Rw (c : WrapCtx Pt) :=
  hndlPrefixWrapTransducer c.S c.ℓ c.MP c.qep c.w c.n c.hWin c.hLaw c.hPtW c.hP c.hSpqr c.b c.qStart c.qs c.k
private abbrev WrapCtx.Rp (c : WrapCtx Pt) :=
  hndlPrefixRedGuarded c.S c.ℓ c.MP c.qep c.w c.hw0 c.b c.qStart c.qDR c.qInst c.k
private abbrev WrapCtx.delta (c : WrapCtx Pt) :=
  hndlPrefixDelta c.S c.ℓ c.MP c.qep c.w c.n c.hWin c.b c.qStart c.qs c.k
private abbrev WrapCtx.inv1 (c : WrapCtx Pt) :=
  hndlPrefixInv1 c.S c.ℓ c.MP c.qep c.w c.n c.hWin c.b c.qStart c.qs c.k
private abbrev WrapCtx.inv2 (c : WrapCtx Pt) :=
  hndlPrefixInv2 c.S c.ℓ c.MP c.qep c.w c.n c.hWin c.b c.qStart c.qs c.k
private abbrev WrapCtx.invP (c : WrapCtx Pt) :=
  hndlPrefixInvP c.S c.ℓ c.MP c.qep c.w c.n c.hWin c.b c.qStart c.qs c.k
private abbrev WrapCtx.reach1 (c : WrapCtx Pt) :=
  hndlPrefixReach1 (Pt := Pt) c.S c.ℓ c.qep c.n c.b c.qStart c.qs c.k
private abbrev WrapCtx.reach2 (c : WrapCtx Pt) :=
  hndlPrefixReach2 (Pt := Pt) c.S c.ℓ c.qep c.n c.b c.qStart c.qs
private abbrev WrapCtx.reachP (c : WrapCtx Pt) :=
  hndlPrefixReachP (Pt := Pt) c.S c.ℓ c.qep c.n c.b c.qStart c.qs
private abbrev WrapCtx.ansChal (c : WrapCtx Pt) :=
  ansBudgetSum (mprimAnsBudget (Pt := Pt) c.ℓ) (fun _ : (SessGA c.ℓ).Domain => sessionGameAnsBound c.ℓ c.qep c.n)
private abbrev WrapCtx.p12 (c : WrapCtx Pt) (s : RAMSnapshot c.Rw.r) : RAMSnapshot numRegs := proj12 s
private abbrev WrapCtx.evR (c : WrapCtx Pt) {r : ℕ} (p : RAMProgram r) (fuel : ℕ)
    (snap : RAMSnapshot r) (bs : List Bool) :=
  simulateQ (resHon c.ℓ) (evPhase (Pt := Pt) c.w p fuel snap bs)
private abbrev WrapCtx.evB (c : WrapCtx Pt) (oa : OracleComp (unifSpec + BhG c.S c.ℓ) Bool) :=
  simulateQ (resBh c.w c.S c.ℓ c.b c.qStart) oa
private abbrev WrapCtx.preF (c : WrapCtx Pt) (gq : (BhG c.S c.ℓ).Domain) :=
  stepFuel c.w c.R.tPre c.R.tPreK c.ws.game gq
private abbrev WrapCtx.postF (c : WrapCtx Pt) (gq : (BhG c.S c.ℓ).Domain) :=
  stepFuel c.w c.R.tPost c.R.tPostK c.ws.game gq
private abbrev WrapCtx.preFW (c : WrapCtx Pt) (gq : (BhG c.S c.ℓ).Domain) :=
  stepFuel c.w c.Rw.tPre c.Rw.tPreK c.ws.game gq
private abbrev WrapCtx.postFW (c : WrapCtx Pt) (gq : (BhG c.S c.ℓ).Domain) :=
  stepFuel c.w c.Rw.tPost c.Rw.tPostK c.ws.game gq
private abbrev WrapCtx.revPost (c : WrapCtx Pt) := revDhPostProg c.S c.ℓ c.w Pt (compNatFB c.nIO) c.nDh
private abbrev WrapCtx.revPre (c : WrapCtx Pt) := revDhPreProg c.S c.ℓ c.w Pt (compNatFB c.nIO) c.nDh
private abbrev WrapCtx.revDhAns (c : WrapCtx Pt) (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote) :=
  c.ws.game.decR (.inl (.inl .revealDhSecrets))
    (@BitCodec.encode ((BhG c.S c.ℓ).Range (.inl (.inl .revealDhSecrets)))
      (@OracleRangeCodec.codec _ (BhG c.S c.ℓ) _ (.inl (.inl .revealDhSecrets)))
      (extractDhSecretsResp c.S c.ℓ Pt c.nDh s))

private theorem WrapCtx.hLay (c : WrapCtx Pt) : LayoutOK (compNatFB c.nIO) (compNatHB c.nIO) 2 60 := by
  unfold LayoutOK compNatFB compNatHB; omega

private theorem WrapCtx.hHonSub (c : WrapCtx Pt) :
    ∀ q a, c.P_hon q a → ShortAnsAt (MpSess c.ℓ Pt) c.ansChal q a :=
  mprimSessHonestBoth_imp_short c.S

private theorem WrapCtx.answersIn (c : WrapCtx Pt) : AnswersIn c.implHon c.qcs.A := by
  intro g z y hy
  dsimp only [WrapCtx.implHon] at hy
  rw [QueryImpl.apply_compose, WireIso.impl_inr, simulateQ_map, simulateQ_query_loc] at hy
  simp only [restrictAnsPred, Functor.map_map, support_map, Set.mem_image] at hy
  obtain ⟨⟨a, ha⟩, _, rfl⟩ := hy
  exact c.qcs.honest_to_A_sessionIO c.hw0 g z a (mprimSessHonestBoth_imp_honest _ _ ha)

private theorem WrapCtx.supportWireEval (c : WrapCtx Pt) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec c.iface) α) (v : α)
    (hv : v ∈ support (simulateQ c.implHon oa)) :
    v ∈ gsupp c.iface c.qcs.A oa ∧
    v ∈ support (simulateQ (restrictHonest (spec := MPrimG c.ℓ Pt + SessG c.ℓ) (MPrimSessHonest c.ℓ) ∘ₛ c.eWire.impl) oa) := by
  refine ⟨gsupp_of_simulateQ c.implHon c.qcs.A c.answersIn oa hv, ?_⟩
  revert v hv
  induction oa using OracleComp.inductionOn with
  | pure a => intro v hv; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv; subst hv; simp
  | query_bind q mx ih =>
      intro v hv
      rw [simulateQ_query_bind, mem_support_bind_iff] at hv ⊢
      rcases q with u | q'
      · obtain ⟨r, _, hr⟩ := hv
        refine ⟨r, ?_, ih r v hr⟩
        change r ∈ support ((restrictHonest (spec := MPrimG c.ℓ Pt + SessG c.ℓ) (MPrimSessHonest c.ℓ) ∘ₛ c.eWire.impl) (.inl u))
        rw [QueryImpl.apply_compose, WireIso.impl_inl, simulateQ_query_loc]; simp [restrictHonest]; exact Set.mem_univ _
      · obtain ⟨y, hy, hv'⟩ := hv
        dsimp only [WrapCtx.implHon] at hy
        change y ∈ support ((resHon c.ℓ ∘ₛ c.eWire.impl) (.inr q')) at hy
        rw [QueryImpl.apply_compose, WireIso.impl_inr, simulateQ_map, simulateQ_query_loc] at hy
        simp only [restrictAnsPred, Functor.map_map, support_map] at hy
        obtain ⟨⟨a, ha⟩, _, rfl⟩ := hy
        refine ⟨c.eWire.ansBack q' a, ?_, ih _ v hv'⟩
        change c.eWire.ansBack q' a ∈ support ((restrictHonest (spec := MPrimG c.ℓ Pt + SessG c.ℓ) (MPrimSessHonest c.ℓ) ∘ₛ c.eWire.impl) (.inr q'))
        rw [QueryImpl.apply_compose, WireIso.impl_inr, simulateQ_map, simulateQ_query_loc]
        simp only [restrictHonest, Functor.map_map, support_map, Set.mem_image]
        exact ⟨⟨a, mprimSessHonestBoth_imp_honest _ _ ha⟩, by simp; exact Set.mem_univ _, rfl⟩

private theorem WrapCtx.supportPhaseOKG (c : WrapCtx Pt)
    {Γ : List (Ty (atomicSig c.ℓ Pt))} {t : Ty (atomicSig c.ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : Comp (atomicPureOps c.ℓ Pt) c.iface Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hPhase : PhaseOKG c.w RAMMacros.none (@sEnc (atomicSig c.ℓ Pt) _) c.qcs.A p fuel snap bs cm ρ m Rel)
    {pr : List Bool × RAMSnapshot numRegs}
    (hpr : pr ∈ support (simulateQ (resHon c.ℓ) (evPhase (Pt := Pt) c.w p fuel snap bs))) :
    ∃ v, v ∈ gsupp c.iface c.qcs.A (wireEval cm ρ) ∧
      v ∈ support (simulateQ (restrictHonest (spec := MPrimG c.ℓ Pt + SessG c.ℓ) (MPrimSessHonest c.ℓ) ∘ₛ c.eWire.impl)
        (wireEval cm ρ)) ∧ Rel pr (m v) := by
  have hCoup := phaseOKG_coup c.w RAMMacros.none (@sEnc (atomicSig c.ℓ Pt) _) _ p fuel snap bs cm ρ m Rel
    hPhase c.implHon c.answersIn
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hCoup
  have hpr' : pr ∈ support (simulateQ c.implHon
      (evalRAMPhase (spec := wireSpec c.iface) c.w RAMMacros.none p fuel snap bs)) := by
    dsimp only [evPhase] at hpr
    rw [evalRAMPhase_transport c.eWire] at hpr; simpa [WrapCtx.implHon, QueryImpl.simulateQ_compose] using hpr
  obtain ⟨mv, hmv, hRel⟩ := exists_right_of_coup_lift hCoup hpr'
  rw [simulateQ_map, support_map] at hmv
  obtain ⟨v, hv, rfl⟩ := hmv
  obtain ⟨hG, hH⟩ := c.supportWireEval (wireEval cm ρ) v hv
  exact ⟨v, hG, hH, hRel⟩

private theorem WrapCtx.supportPhaseOKGPred (c : WrapCtx Pt)
    {Γ : List (Ty (atomicSig c.ℓ Pt))} {t : Ty (atomicSig c.ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : Comp (atomicPureOps c.ℓ Pt) c.iface Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop} {Q : t.denote → Prop}
    (hPhase : PhaseOKG c.w RAMMacros.none (@sEnc (atomicSig c.ℓ Pt) _) c.qcs.A p fuel snap bs cm ρ m Rel)
    (hAll : ∀ z ∈ gsupp c.iface c.qcs.A (wireEval cm ρ), Q z)
    {pr : List Bool × RAMSnapshot numRegs}
    (hpr : pr ∈ support (simulateQ (resHon c.ℓ) (evPhase (Pt := Pt) c.w p fuel snap bs))) :
    ∃ v, Q v ∧ Rel pr (m v) :=
  let ⟨v, hvG, _, hRel⟩ := c.supportPhaseOKG hPhase hpr; ⟨v, hAll v hvG, hRel⟩

private structure WrapExecCtx (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] extends WrapCtx Pt where
  hℓ : ℓ < 10 ^ 6
  flip : Bool
  hwInst : toWrapCtx.nInst + 1 ≤ 2 ^ (w - 2)
  pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  hSR_bank : pack.S_R ≤ bankSz w
  hNE : ShortAnsNonemptyAt (MpSess ℓ Pt) toWrapCtx.ansChal
  hnDhIO : 290 * toWrapCtx.nDh ≤ toWrapCtx.nIO

private theorem WrapExecCtx.hFitNIO (c : WrapExecCtx Pt) : Fits c.w c.nIO :=
  lt_trans (by have h1 := c.pack.hHB_le; change c.nIO + 756000016 ≤ c.pack.S_R at h1; omega) c.pack.hFitsSR

private abbrev WrapExecCtx.honPh (c : WrapExecCtx Pt) :=
  hndlPrefixWrap_honest_phases c.S c.ℓ c.MP c.qep c.w c.n c.hWin c.hLaw c.hPtW c.hP c.hSpqr c.hℓ
    c.b c.qStart c.qs c.k c.flip c.pack c.hSR_bank c.hNE c.hnDhIO


private structure WrapBundleCtx (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] where
  S : Setup
  ℓ : ℕ
  MP_b : ModelPrimBundle ℓ Pt
  qep : ℕ
  w : ℕ
  n : ℕ
  hWin : RAMWordWindow w
  hLaw : LawfulBitCodec Pt
  hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw
  hP : CryptoWellFormedPrimitivesδ MP_b.P
  hSpqr : SpqrOutBounded MP_b.P
  b : QueryBudget
  qStart : ℕ
  qs : ℕ → ℕ
  k : ℕ
  flip : Bool
  pack : HndlPrefixCompiledPack S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  hNE : ShortAnsNonemptyAt (MpSess ℓ Pt)
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n))
  hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n
  hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2)

private abbrev WrapBundleCtx.ctx (cb : WrapBundleCtx Pt) : WrapCtx Pt :=
  { S := cb.S, ℓ := cb.ℓ, MP := mpArgsOfBundle cb.MP_b, qep := cb.qep, w := cb.w, n := cb.n,
    hWin := cb.hWin, hLaw := cb.hLaw, hPtW := cb.hPtW, hP := cb.hP, hSpqr := cb.hSpqr,
    b := cb.b, qStart := cb.qStart, qs := cb.qs, k := cb.k }

private abbrev WrapBundleCtx.hPtLe (cb : WrapBundleCtx Pt) :
    ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
  let ⟨_, hkw, hEq⟩ := cb.hPtW; fun x => (hEq x).le.trans hkw

private abbrev WrapBundleCtx.evM (cb : WrapBundleCtx Pt) :=
  evalMPrimHonest cb.hPtLe cb.MP_b cb.hP cb.hSpqr

private abbrev WrapBundleCtx.R_rs (cb : WrapBundleCtx Pt) :=
  reSampR2 (e2eSessionReSampFn cb.ℓ Pt cb.w cb.ctx.hw0)
    (hndlPrefixRedSemanticGuarded cb.S cb.ℓ cb.MP_b.P cb.MP_b.sP.C cb.MP_b.sP.K cb.qep
      cb.MP_b.sP.decT cb.MP_b.sP.encT cb.b cb.qStart cb.ctx.qDR cb.ctx.qInst cb.k)

private abbrev WrapBundleCtx.dhRespE (cb : WrapBundleCtx Pt) :=
  dhSecretsGameRespE2EE cb.S cb.ℓ cb.MP_b.P cb.MP_b.sP.C cb.MP_b.sP.K cb.MP_b.sP.decT cb.MP_b.sP.encT cb.ctx.nDh

private abbrev WrapBundleCtx.isRevE (cb : WrapBundleCtx Pt) :=
  isRevealDhSecretsE2EE cb.S cb.ℓ cb.MP_b.P cb.MP_b.sP.C cb.MP_b.sP.K cb.MP_b.sP.decT cb.MP_b.sP.encT
    (σ := PrefixExecSigmaTy cb.S cb.ℓ Pt)

private abbrev WrapBundleCtx.simAdv (cb : WrapBundleCtx Pt) :=
  simMPrimAdv cb.ℓ Pt cb.MP_b (SessGA cb.ℓ)
private abbrev WrapBundleCtx.rwEv2 (cb : WrapBundleCtx Pt) (m) :=
  simulateQ cb.simAdv (cb.ctx.Rw.eval2Kernel cb.w RAMMacros.none cb.ctx.ws m cb.flip cb.ctx.qTot)

private abbrev WrapBundleCtx.runTrack (cb : WrapBundleCtx Pt)
    (idA idB : IdentityKey) (s : BitVec 256) (X : SessAdv cb.ℓ) : ProbComp Bool :=
  Prod.fst <$> gameRTrackHalted sampledSessionPqrOf cb.MP_b.sP.C.F cb.MP_b.sP.K
    (sessionSchemeFixedSpk
      (paramsIdsWithSpqr cb.MP_b.sP.C (spqrV1SessionUniformCoins cb.MP_b.sP.C.F cb.MP_b.sP.K) idA idB) cb.ℓ s)
    3 cb.qep (configRefuseEarlyBobCorr cb.MP_b.sP.decT cb.MP_b.sP.encT) X

private theorem WrapBundleCtx.hFitNIO (cb : WrapBundleCtx Pt) : Fits cb.w cb.ctx.nIO :=
  lt_trans (by have h1 := cb.pack.hHB_le; change cb.ctx.nIO + 756000016 ≤ cb.pack.S_R at h1; omega)
    cb.pack.hFitsSR

/-- Unified wire-coupling transport to `simulateQ cb.evM (simulateQ (resHon cb.ℓ) (evPhase ...))`. -/
private theorem WrapBundleCtx.coupWire (cb : WrapBundleCtx Pt)
    {Γ : List (Ty (atomicSig cb.ℓ Pt))} {t : Ty (atomicSig cb.ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : Comp (atomicPureOps cb.ℓ Pt) cb.ctx.iface Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hC : Coup Rel
      (OptionT.lift (simulateQ cb.ctx.implHon (evalRAMPhase (spec := wireSpec cb.ctx.iface) cb.w RAMMacros.none p fuel snap bs)))
      (OptionT.lift (simulateQ cb.ctx.implHon (m <$> wireEval cm ρ)))) :
    Coup Rel
      (OptionT.lift (simulateQ cb.evM (simulateQ (resHon cb.ℓ) (evPhase (Pt := Pt) cb.w p fuel snap bs))))
      (OptionT.lift (m <$> simulateQ (resSess cb.ℓ) (simulateQ (cb.ctx.MP.sim (SessG cb.ℓ)) (cm.eval ρ)))) := by
  have hC' := coup_simulateQ cb.evM hC
  have hL : simulateQ cb.evM (simulateQ cb.ctx.implHon
      (evalRAMPhase (spec := wireSpec cb.ctx.iface) cb.w RAMMacros.none p fuel snap bs)) =
      simulateQ cb.evM (simulateQ (resHon cb.ℓ) (evPhase (Pt := Pt) cb.w p fuel snap bs)) := by
    dsimp only [WrapCtx.implHon, evPhase]
    rw [QueryImpl.simulateQ_compose, evalRAMPhase_transport cb.ctx.eWire]
  have hR : simulateQ cb.evM (simulateQ cb.ctx.implHon (m <$> wireEval cm ρ)) =
      m <$> simulateQ (resSess cb.ℓ) (simulateQ (cb.ctx.MP.sim (SessG cb.ℓ)) (cm.eval ρ)) := by
    rw [simulateQ_map, simulateQ_map, simMPrim_wireEval_eq cb.ctx.hw0 cb.hPtLe cb.hP cb.hSpqr cm ρ]
  rwa [hL, hR] at hC'

private theorem WrapBundleCtx.coupOKG (cb : WrapBundleCtx Pt)
    {Γ : List (Ty (atomicSig cb.ℓ Pt))} {t : Ty (atomicSig cb.ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : Comp (atomicPureOps cb.ℓ Pt) cb.ctx.iface Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hPhase : PhaseOKG cb.w RAMMacros.none (@sEnc (atomicSig cb.ℓ Pt) _) cb.ctx.qcs.A p fuel snap bs cm ρ m Rel) :
    Coup Rel
      (OptionT.lift (simulateQ cb.evM (simulateQ (resHon cb.ℓ) (evPhase (Pt := Pt) cb.w p fuel snap bs))))
      (OptionT.lift (m <$> simulateQ (resSess cb.ℓ) (simulateQ (cb.ctx.MP.sim (SessG cb.ℓ)) (cm.eval ρ)))) :=
  cb.coupWire <| by
    have hC := phaseOKG_coup cb.w RAMMacros.none (@sEnc (atomicSig cb.ℓ Pt) _) _ p fuel snap bs cm ρ m Rel
      hPhase cb.ctx.implHon cb.ctx.answersIn
    rwa [simulateQ_liftImpl, simulateQ_liftImpl] at hC

private theorem WrapBundleCtx.coupStrengthenGsupp (cb : WrapBundleCtx Pt)
    {Γ : List (Ty (atomicSig cb.ℓ Pt))} {t : Ty (atomicSig cb.ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : Comp (atomicPureOps cb.ℓ Pt) cb.ctx.iface Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop} {Q : β → Prop}
    (hC : Coup Rel
      (OptionT.lift (simulateQ cb.evM (simulateQ (resHon cb.ℓ) (evPhase (Pt := Pt) cb.w p fuel snap bs))))
      (OptionT.lift (m <$> simulateQ (resSess cb.ℓ) (simulateQ (cb.ctx.MP.sim (SessG cb.ℓ)) (cm.eval ρ)))))
    (hAll : ∀ z ∈ gsupp cb.ctx.iface cb.ctx.qcs.A (wireEval cm ρ), Q (m z)) :
    Coup (fun pr q => Rel pr q ∧ Q q)
      (OptionT.lift (simulateQ cb.evM (simulateQ (resHon cb.ℓ) (evPhase (Pt := Pt) cb.w p fuel snap bs))))
      (OptionT.lift (m <$> simulateQ (resSess cb.ℓ) (simulateQ (cb.ctx.MP.sim (SessG cb.ℓ)) (cm.eval ρ)))) :=
  coup_strengthen_right hC fun _ hq => by
    rw [support_map, Set.mem_image] at hq
    rcases hq with ⟨v, hv, rfl⟩
    rw [← simMPrim_wireEval_eq cb.ctx.hw0 cb.hPtLe cb.hP cb.hSpqr cm ρ] at hv
    exact hAll v (cb.ctx.supportWireEval (wireEval cm ρ) v (mem_support_of_mem_support_simulateQ _ _ hv)).1

private theorem WrapBundleCtx.coupOKGPred (cb : WrapBundleCtx Pt)
    {Γ : List (Ty (atomicSig cb.ℓ Pt))} {t : Ty (atomicSig cb.ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : Comp (atomicPureOps cb.ℓ Pt) cb.ctx.iface Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop} {Q : β → Prop}
    (hPhase : PhaseOKG cb.w RAMMacros.none (@sEnc (atomicSig cb.ℓ Pt) _) cb.ctx.qcs.A p fuel snap bs cm ρ m Rel)
    (hAll : ∀ z ∈ gsupp cb.ctx.iface cb.ctx.qcs.A (wireEval cm ρ), Q (m z)) :
    Coup (fun pr q => Rel pr q ∧ Q q)
      (OptionT.lift (simulateQ cb.evM (simulateQ (resHon cb.ℓ) (evPhase (Pt := Pt) cb.w p fuel snap bs))))
      (OptionT.lift (m <$> simulateQ (resSess cb.ℓ) (simulateQ (cb.ctx.MP.sim (SessG cb.ℓ)) (cm.eval ρ)))) :=
  cb.coupStrengthenGsupp (cb.coupOKG hPhase) hAll

private theorem WrapBundleCtx.coupOKPred (cb : WrapBundleCtx Pt)
    {Γ : List (Ty (atomicSig cb.ℓ Pt))} {t : Ty (atomicSig cb.ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : Comp (atomicPureOps cb.ℓ Pt) cb.ctx.iface Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop} {Q : β → Prop}
    (hPhase : PhaseOK cb.w RAMMacros.none (@sEnc (atomicSig cb.ℓ Pt) _) cb.ctx.qcs.A p fuel snap bs cm ρ m Rel)
    (hAll : ∀ z ∈ gsupp cb.ctx.iface cb.ctx.qcs.A (wireEval cm ρ), Q (m z)) :
    Coup (fun pr q => Rel pr q ∧ Q q)
      (OptionT.lift (simulateQ cb.evM (simulateQ (resHon cb.ℓ) (evPhase (Pt := Pt) cb.w p fuel snap bs))))
      (OptionT.lift (m <$> simulateQ (resSess cb.ℓ) (simulateQ (cb.ctx.MP.sim (SessG cb.ℓ)) (cm.eval ρ)))) :=
  cb.coupStrengthenGsupp (cb.coupWire <| by
    have hC := phaseOK_coup cb.w RAMMacros.none (@sEnc (atomicSig cb.ℓ Pt) _) _ p fuel snap bs cm ρ m Rel
      hPhase cb.ctx.implHon cb.ctx.answersIn
    rwa [simulateQ_liftImpl, simulateQ_liftImpl] at hC) hAll

end FullPt2b

/-- `insts.length ≤ nInst + 1` invariant for `qencSat` vs `qenc` equivalence on `.inr ⟨i, sq⟩`. -/
private def InstsLenLeHndl {S : Setup} {ℓ : ℕ} (nInst : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  s.1.2.2.2.1.length ≤ nInst + 1

private theorem instsLenLeHndl_of_reach1 [BitCodec Pt] {S : Setup} {ℓ qep n : ℕ} {b : QueryBudget} {qStart : ℕ}
    {qs : ℕ → ℕ} {k m : ℕ} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : hndlPrefixReach1 S ℓ qep n b qStart qs k m s) :
    InstsLenLeHndl (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) s := h.2.1.1.2.1

private theorem instsLenLeHndl_of_reach2 [BitCodec Pt] {S : Setup} {ℓ qep n : ℕ} {b : QueryBudget} {qStart : ℕ}
    {qs : ℕ → ℕ} {m : ℕ} {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : hndlPrefixReach2 S ℓ qep n b qStart qs m s) :
    InstsLenLeHndl (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) s := h.2.1.1.2.1

private theorem simulateQ_liftPureRed2_phases [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] {ℓ : ℕ} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction (KO ℓ MP) I G Cd rIn aIn aOut ch rIn2 out) :
    let Rp := liftPureRed2 MP R
    (∀ ρ : Env [rIn], simulateQ (MP.sim W) (Rp.init.eval ρ) = R.init.eval ρ) ∧
    (∀ ρ : Env [R.σ, Cd.Q], simulateQ (MP.sim W) (Rp.handlePre.eval ρ) = R.handlePre.eval ρ) ∧
    (∀ ρ : Env [R.σ, aOut], simulateQ (MP.sim W) (Rp.chDone.eval ρ) = R.chDone.eval ρ) ∧
    (∀ ρ : Env [R.σ, R.π, rIn2], simulateQ (MP.sim W) (Rp.resume.eval ρ) = R.resume.eval ρ) ∧
    (∀ ρ : Env [R.σ, Cd.Q], simulateQ (MP.sim W) (Rp.handlePost.eval ρ) = R.handlePost.eval ρ) ∧
    (∀ ρ : Env [R.σ, aOut, rIn2], simulateQ (MP.sim W) (Rp.finish.eval ρ) = R.finish.eval ρ) := by
  have hA := sim_ansOK_raw W MP I
  have hL : ∀ {Γ t} (c : Comp (KO ℓ MP) I Γ t) (ρ : Env Γ),
      simulateQ (MP.sim W) ((Comp.inlR _ (e2eRest ℓ Pt W)
        (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c)).eval ρ) = c.eval ρ := fun c ρ =>
    (congrArg (simulateQ (MP.sim W)) (Comp.inlR_eval (Rt := e2eRest ℓ Pt W) _ ρ)).trans
      (simulateQ_liftC_eval hA c ρ)
  exact ⟨fun ρ => (congrArg (simulateQ (MP.sim W)) ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.init ρ),
    fun ρ => (congrArg (simulateQ (MP.sim W)) ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.handlePre ρ),
    fun ρ => (congrArg (simulateQ (MP.sim W)) ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.chDone ρ),
    fun ρ => (congrArg (simulateQ (MP.sim W)) ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.resume ρ),
    fun ρ => (congrArg (simulateQ (MP.sim W)) ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.handlePost ρ),
    fun ρ => (congrArg (simulateQ (MP.sim W)) ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.finish ρ)⟩

section FullPt3
variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

private theorem simulateQ_guardPurePrefixRed2_phases (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + SessG ℓ)}
    (R : TwoStageCostedReduction (KO ℓ MP) I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (s : R.σ.denote) (q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) :
    let Rg := guardPurePrefixRed2 S ℓ w (liftPureRed2 MP R)
    simulateQ (MP.sim (SessG ℓ)) (Rg.handlePre.eval (.cons s (.cons q .nil))) =
      (if (qEncBundle32OkPureE S ℓ Pt (σ := R.σ)).eval (.cons s (.cons q .nil)) = true
       then R.handlePre.eval (.cons s (.cons q .nil))
       else pure (.inl (.inl (.inl (.inl ())), s))) ∧
    simulateQ (MP.sim (SessG ℓ)) (Rg.handlePost.eval (.cons s (.cons q .nil))) =
      (if (qEncBundle32OkPureE S ℓ Pt (σ := R.σ)).eval (.cons s (.cons q .nil)) = true
       then R.handlePost.eval (.cons s (.cons q .nil))
       else pure (.inl (.inl (.inl ())), s)) := by
  intro Rg
  obtain ⟨_, hpreL, _, _, hpostL, _⟩ := simulateQ_liftPureRed2_phases (W := SessG ℓ) (I := I) MP R
  have hStep : ∀ {α : Type} (c1 : OracleComp (unifSpec + SessG ℓ) α) (cL : OracleComp (unifSpec + MpSess ℓ Pt) α)
      (d : α), simulateQ (MP.sim (SessG ℓ)) cL = c1 →
      simulateQ (MP.sim (SessG ℓ))
        (if (qEncBundle32OkPureE S ℓ Pt (σ := R.σ)).eval (.cons s (.cons q .nil)) = true then cL else pure d) =
        (if (qEncBundle32OkPureE S ℓ Pt (σ := R.σ)).eval (.cons s (.cons q .nil)) = true then c1 else pure d) := by
    intro α c1 cL d hL
    cases (qEncBundle32OkPureE S ℓ Pt (σ := R.σ)).eval (.cons s (.cons q .nil))
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure]
    · simpa only [↓reduceIte] using hL
  exact ⟨hStep _ _ _ (hpreL (.cons s (.cons q .nil))), hStep _ _ _ (hpostL (.cons s (.cons q .nil)))⟩

private theorem WrapCtx.liftPrePost (c : WrapCtx Pt)
    (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote) (q : c.CdSat.Q.denote) :
    let f := e2eSessionReSampFn c.ℓ Pt c.w c.hw0
    let R_raw := hndlPrefixRedRaw c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K c.qep c.MP.sp.decT c.MP.sp.encT
      c.b c.qStart c.qDR c.qInst c.k
    simulateQ (c.MP.sim (SessG c.ℓ)) (c.Rp.handlePre.eval (.cons s (.cons q .nil))) =
      (if (hndlQEncBundle32OkE2EE c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K c.MP.sp.decT c.MP.sp.encT
            (σ := PrefixExecSigmaTy c.S c.ℓ Pt)).eval (.cons s (.cons q .nil)) = true
       then (reSampC f R_raw.handlePre).eval (.cons s (.cons q .nil))
       else pure (.inl (.inl (.inl (.inl ())), s))) ∧
    simulateQ (c.MP.sim (SessG c.ℓ)) (c.Rp.handlePost.eval (.cons s (.cons q .nil))) =
      (if (hndlQEncBundle32OkE2EE c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K c.MP.sp.decT c.MP.sp.encT
            (σ := PrefixExecSigmaTy c.S c.ℓ Pt)).eval (.cons s (.cons q .nil)) = true
       then (reSampC f R_raw.handlePost).eval (.cons s (.cons q .nil))
       else pure (.inl (.inl (.inl ())), s)) := by
  intro f R_raw
  let R0_sat := withCodec2Sat c.w (reSampR2 f
    ((redsHalted (Pt := Pt) c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K c.qep c.MP.sp.decT c.MP.sp.encT
      c.b c.qStart c.qDR c.qInst).prefixRed c.k))
  constructor <;> rw [hndlQEncBundle32OkE2EE_eval_eq_pure]
  · let PPre : ∀ σ π, Comp (atomicPureOps c.ℓ Pt) c.iface [σ, c.CdSat.Q]
        (.sum (.prod c.CdSat.R σ) (.prod (prefixCtxT (ℓ := c.ℓ) (Pt := Pt)) (.prod π σ))) → Prop :=
      fun σ π cp => ∀ (hσ : σ = R0_sat.σ) (hπ : π = R0_sat.π) (s' : R0_sat.σ.denote),
        simulateQ (c.MP.sim (SessG c.ℓ))
          ((hσ ▸ hπ ▸ cp : Comp (atomicPureOps c.ℓ Pt) c.iface [R0_sat.σ, c.CdSat.Q]
            (.sum (.prod c.CdSat.R R0_sat.σ) (.prod (prefixCtxT (ℓ := c.ℓ) (Pt := Pt)) (.prod R0_sat.π R0_sat.σ)))).eval
            (.cons s' (.cons q .nil))) =
        if (qEncBundle32OkPureE c.S c.ℓ Pt (σ := R0_sat.σ)).eval (.cons s' (.cons q .nil)) = true
        then R0_sat.handlePre.eval (.cons s' (.cons q .nil))
        else pure (.inl (.inl (.inl (.inl ())), s'))
    exact ((hndlPrefixRedGuarded_handlePre_congr c.S c.ℓ c.MP c.qep c.w c.hw0 c.b c.qStart c.qDR c.qInst c.k PPre).mpr
      fun hσ hπ s' => by
        cases Subsingleton.elim hσ rfl; cases Subsingleton.elim hπ rfl
        exact (simulateQ_guardPurePrefixRed2_phases c.S c.ℓ c.w c.MP R0_sat s' q).1) rfl rfl s
  · let PPost : ∀ σ, Comp (atomicPureOps c.ℓ Pt) c.iface [σ, c.CdSat.Q] (.prod c.CdSat.R σ) → Prop :=
      fun σ cp => ∀ (hσ : σ = R0_sat.σ) (s' : R0_sat.σ.denote),
        simulateQ (c.MP.sim (SessG c.ℓ))
          ((hσ ▸ cp : Comp (atomicPureOps c.ℓ Pt) c.iface [R0_sat.σ, c.CdSat.Q] (.prod c.CdSat.R R0_sat.σ)).eval
            (.cons s' (.cons q .nil))) =
        if (qEncBundle32OkPureE c.S c.ℓ Pt (σ := R0_sat.σ)).eval (.cons s' (.cons q .nil)) = true
        then R0_sat.handlePost.eval (.cons s' (.cons q .nil))
        else pure (.inl (.inl (.inl ())), s')
    exact ((hndlPrefixRedGuarded_handlePost_congr c.S c.ℓ c.MP c.qep c.w c.hw0 c.b c.qStart c.qDR c.qInst c.k PPost).mpr
      fun hσ s' => by
        cases Subsingleton.elim hσ rfl
        exact (simulateQ_guardPurePrefixRed2_phases c.S c.ℓ c.w c.MP R0_sat s' q).2) rfl s

end FullPt3

private theorem prepLocalSmE2EE_eval_ge (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (nInst qTot k : ℕ)
    (xIn : (prepLocalSmInTy S ℓ).denote) (hxLen : xIn.1.2.2.2.1.length ≤ k) (hx2 : xIn.2.1 = k) :
    (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) nInst qTot qTot).eval (.cons xIn .nil) =
    .inl ((none, (none, none)), xIn.1) := by
  have hGetNone : ∀ {α : Type} (m idx : ℕ), m ≤ idx → ∀ (xs : List α),
      (xs.foldr (fun x (acc : ℕ × Option α) =>
        (acc.1 + 1, if decide (acc.1 + 1 + idx = m) = true then some x else acc.2)) (0, none)).2 = none := by
    intro α m idx hmi xs
    induction xs with
    | nil => rfl
    | cons _ tl ih =>
        have hne : decide ((tl.foldr (fun x (acc : ℕ × Option α) =>
            (acc.1 + 1, if decide (acc.1 + 1 + idx = m) = true then some x else acc.2)) (0, none)).1 +
            1 + idx = m) = false := decide_eq_false (by omega)
        simp only [List.foldr, hne, Bool.false_eq_true, ↓reduceIte]; exact ih
  unfold prepLocalSmE2EE; simp only [Expr.eval, Expr.v0, env_get_zero]
  split_ifs
  · rfl
  · have hNone : (listGetOptE
        (O := e2eOpsMP ℓ MP) nInst (.fst (.snd (.snd (.snd (.fst (.var .zero))))))
        (.fst (.snd (.var .zero)))).eval (.cons xIn .nil) = none := by
      unfold listGetOptE
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, env_get_zero, env_get_succ]
      rw [hx2]; exact hGetNone xIn.1.2.2.2.1.length k hxLen (xIn.1.2.2.2.1.take nInst)
    rw [hNone]; rfl

private theorem appLiftE_prepLocalSm_ge (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (nInst qTot idx : ℕ) {ΓTail : List (Ty (atomicSig ℓ Pt))}
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (hidx : s.1.2.2.2.1.length ≤ idx)
    (sq : (SmSpec ℓ).Domain)
    (ρTail : Env ΓTail) :
    ((stOps ℓ MP).appLiftE (Γ := Ty.prod (PrefixExecSigmaTy S ℓ Pt) (.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))) :: ΓTail)
      (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) nInst qTot qTot)
      (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero)))).eval (.cons (s, (idx, smQenc sq)) ρTail) =
    .inl ((none, (none, none)), s.1) := by
  let xIn := unliftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) (s.1, (idx, smQenc sq))
  have hArgIn : (Expr.pair (.fst (.fst (.var .zero))) (.snd (.var .zero)) :
      Expr (KO ℓ MP) _ _).eval (.cons (s, (idx, smQenc sq)) ρTail) =
      liftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) xIn := by
    simp only [Expr.eval, env_get_zero]; exact (liftVal_unliftVal (t := prepLocalSmInTy S ℓ) _).symm
  have happ := (stOps ℓ MP).appLiftE_eval (prepLocalSmE2EE (S := S) nInst qTot qTot)
    (.pair (.fst (.fst .v0)) (.snd .v0)) (.cons (s, (idx, smQenc sq)) ρTail) xIn hArgIn
  have hxLen : xIn.1.2.2.2.1.length ≤ idx := by
    dsimp only [xIn, prepLocalSmInTy]
    rw [unliftVal_prod_fst, unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_prod_fst]
    have h := congrArg List.length (liftVal_unliftVal (Pt := Pt) (t := .list (e2eInstTy S ℓ)) s.1.2.2.2.1)
    rw [liftVal_list_length] at h; exact h.le.trans hidx
  have hx2 : xIn.2.1 = idx := by
    dsimp only [xIn, prepLocalSmInTy]; rw [unliftVal_prod_snd, unliftVal_prod_fst]
    exact unliftVal_liftVal (Pt := Pt) (t := .nat) idx
  have hx1 : liftVal (Pt := Pt) (t := e2eDrvTy S ℓ) xIn.1 = s.1 := by
    dsimp only [xIn, prepLocalSmInTy]; rw [unliftVal_prod_fst, liftVal_unliftVal]
  rw [prepLocalSmE2EE_eval_ge S ℓ MP nInst qTot idx xIn hxLen hx2] at happ
  exact happ.trans (by change Sum.inl ((none, (none, none)), liftVal (Pt := Pt) (t := e2eDrvTy S ℓ) xIn.1) = _; rw [hx1])

section FullPt4
variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

private theorem reSampC_haltedStepLocalSmC_ge_eval (c : WrapCtx Pt)
    (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
    (sq : (SmSpec c.ℓ).Domain)
    (idx : ℕ) (hidx : s.1.2.2.2.1.length ≤ idx) :
    let subs := prefixSubsHndl (Pt := Pt) c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K c.MP.sp.decT c.MP.sp.encT c.b_on c.qStart
    (reSampC (e2eSessionReSampFn c.ℓ Pt c.w c.hw0)
      (subs.haltedStepLocalSmC c.b_on c.qStart c.qInst c.qep .v1 (.fst .v0) (.snd .v0))).eval
      (.cons (idx, smQenc sq) (.cons s (.cons (t := c.Cd.Q) (Sum.inr (idx, smQenc sq)) .nil))) =
    pure (((none, (none, none)), s) : ((smRT GhostStT).prod (subs.drvTy.prod subs.sessHTy.list)).denote) := by
  intro subs
  dsimp only [subs, prefixSubsHndl, prefixSubprogramsHalted, haltedStepLocalSmGenC]
  simp only [reSampC, Comp.eval, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ, pure_bind]
  have happ := appLiftE_prepLocalSm_ge c.S c.ℓ c.MP (min c.qStart (min c.b_on.q_total c.S.N_send_tot))
    c.b_on.q_total idx s hidx sq (.cons (t := Ty.prod .nat (smQT (ℓ := c.ℓ) (Pt := Pt))) (idx, smQenc sq)
      (.cons s (.cons (t := c.Cd.Q) (Sum.inr (idx, smQenc sq)) .nil)))
  dsimp only [stOps] at happ; rw [happ]
  rfl

/-- On any state with `s.1.2.2.2.1.length ≤ nInst + 1` and `nInst + 1 ≤ 2 ^ (w - 2)`, `qencSat` and
`qenc` evaluate identically in `reSampC f (hndlPrefixRedSemanticGuarded.{handlePre, handlePost})`
for every non-`.revealDhSecrets` query `t`. -/
private theorem WrapBundleCtx.satQencEq (cb : WrapBundleCtx Pt)
    (s : (PrefixExecSigmaTy cb.S cb.ℓ Pt).denote) (t : (BhG cb.S cb.ℓ).Domain)
    (hLen : InstsLenLeHndl cb.ctx.nInst s) (hneRev : t ≠ .inl (.inl .revealDhSecrets)) :
    simulateQ (cb.ctx.MP.sim (SessG cb.ℓ))
        (cb.ctx.Rp.handlePre.eval (.cons s (.cons (cb.ctx.CdSat.qenc t) .nil))) =
      cb.R_rs.handlePre.eval (.cons s (.cons (cb.ctx.Cd.qenc t) .nil)) ∧
    simulateQ (cb.ctx.MP.sim (SessG cb.ℓ))
        (cb.ctx.Rp.handlePost.eval (.cons s (.cons (cb.ctx.CdSat.qenc t) .nil))) =
      cb.R_rs.handlePost.eval (.cons s (.cons (cb.ctx.Cd.qenc t) .nil)) := by
  let f := e2eSessionReSampFn cb.ℓ Pt cb.w cb.ctx.hw0
  let R_raw := hndlPrefixRedRaw cb.S cb.ℓ cb.MP_b.P cb.MP_b.sP.C cb.MP_b.sP.K cb.qep
    cb.MP_b.sP.decT cb.MP_b.sP.encT cb.b cb.qStart cb.ctx.qDR cb.ctx.qInst cb.k
  let b32E := hndlQEncBundle32OkE2EE cb.S cb.ℓ cb.MP_b.P cb.MP_b.sP.C cb.MP_b.sP.K cb.MP_b.sP.decT
    cb.MP_b.sP.encT (σ := PrefixExecSigmaTy cb.S cb.ℓ Pt)
  have hCondRev : cb.isRevE.eval (.cons s (.cons (cb.ctx.Cd.qenc t) .nil)) = false := by
    rw [isRevealDhSecretsE2EE_eval]; exact isRevealDhSecretsQ_eq_false hneRev
  obtain ⟨hLiftPre, hLiftPost⟩ := cb.ctx.liftPrePost s (cb.ctx.CdSat.qenc t)
  have hRs : cb.R_rs.handlePre.eval (.cons s (.cons (cb.ctx.Cd.qenc t) .nil)) =
      (if b32E.eval (.cons s (.cons (cb.ctx.Cd.qenc t) .nil)) = true
       then (reSampC f R_raw.handlePre).eval (.cons s (.cons (cb.ctx.Cd.qenc t) .nil))
       else pure (.inl (.inl (.inl (.inl ())), s))) ∧
      cb.R_rs.handlePost.eval (.cons s (.cons (cb.ctx.Cd.qenc t) .nil)) =
      (if b32E.eval (.cons s (.cons (cb.ctx.Cd.qenc t) .nil)) = true
       then (reSampC f R_raw.handlePost).eval (.cons s (.cons (cb.ctx.Cd.qenc t) .nil))
       else pure (.inl (.inl (.inl ())), s)) := by
    constructor <;> (change (if cb.isRevE.eval (.cons s (.cons (cb.ctx.Cd.qenc t) .nil)) = true then _ else _) = _; rw [hCondRev]; rfl)
  rw [hLiftPre, hLiftPost, hRs.1, hRs.2]
  rcases t with (kq | cq) | ⟨i, sq⟩
  · rw [e2eTargetGameCodecSat_qenc_inl]; exact ⟨rfl, rfl⟩
  · rw [e2eTargetGameCodecSat_qenc_inl]; exact ⟨rfl, rfl⟩
  · by_cases hi : i < 2 ^ (cb.w - 2)
    · rw [e2eTargetGameCodecSat_qenc_inr, Nat.min_eq_left (Nat.le_of_lt hi)]; exact ⟨rfl, rfl⟩
    · have hHw : cb.ctx.nInst + 1 ≤ 2 ^ (cb.w - 2) := cb.hwInst
      have hInstLen : s.1.2.2.2.1.length ≤ cb.ctx.nInst + 1 := hLen
      have hSm1 := reSampC_haltedStepLocalSmC_ge_eval cb.ctx s sq (min i (2 ^ (cb.w - 2))) (by omega)
      have hSm2 := reSampC_haltedStepLocalSmC_ge_eval cb.ctx s sq i (by omega)
      dsimp only [WrapBundleCtx.ctx, mpArgsOfBundle] at hSm1 hSm2
      have hne1 : decide (min i (2 ^ (cb.w - 2)) = min cb.k cb.ctx.nInst) = false :=
        decide_eq_false (by have := Nat.min_le_right cb.k cb.ctx.nInst; omega)
      have hne2 : decide (i = min cb.k cb.ctx.nInst) = false :=
        decide_eq_false (by have := Nat.min_le_right cb.k cb.ctx.nInst; omega)
      rw [e2eTargetGameCodecSat_qenc_inr]
      have hB32_2 : b32E.eval (.cons s (.cons (Sum.inr (i, smQenc sq)) .nil)) = true := rfl
      dsimp only [WrapBundleCtx.ctx, WrapCtx.Cd, WrapCtx.CdSat, mpArgsOfBundle]
      simp only [e2eTargetGameCodec, ReductionDsl.e2eGameCodec, hB32_2, ↓reduceIte]
      let subs := prefixSubsHndl (Pt := Pt) cb.S cb.ℓ cb.MP_b.P cb.MP_b.sP.C cb.MP_b.sP.K
        cb.MP_b.sP.decT cb.MP_b.sP.encT cb.ctx.b_on cb.qStart
      refine ⟨?_, ?_⟩
      · change ((reSampC f (subs.haltedStepLocalSmC cb.ctx.b_on cb.qStart cb.ctx.qInst cb.qep .v1 (.fst .v0) (.snd .v0))).eval
            (.cons (min i (2 ^ (cb.w - 2)), smQenc sq) (.cons s (.cons _ .nil))) >>= _) =
          ((reSampC f (subs.haltedStepLocalSmC cb.ctx.b_on cb.qStart cb.ctx.qInst cb.qep .v1 (.fst .v0) (.snd .v0))).eval
            (.cons (i, smQenc sq) (.cons s (.cons _ .nil))) >>= _)
        rw [hSm1, hSm2, pure_bind, pure_bind]; rfl
      · change (if decide (min i (2 ^ (cb.w - 2)) = min cb.k cb.ctx.nInst) = true then _
            else (reSampC f (subs.haltedStepLocalSmC cb.ctx.b_on cb.qStart cb.ctx.qInst cb.qep .v1 (.fst .v0) (.snd .v0))).eval
              (.cons (min i (2 ^ (cb.w - 2)), smQenc sq) (.cons s (.cons _ .nil))) >>= _) =
          (if decide (i = min cb.k cb.ctx.nInst) = true then _
            else (reSampC f (subs.haltedStepLocalSmC cb.ctx.b_on cb.qStart cb.ctx.qInst cb.qep .v1 (.fst .v0) (.snd .v0))).eval
              (.cons (i, smQenc sq) (.cons s (.cons _ .nil))) >>= _)
        rw [hne1, hne2]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hSm1, hSm2, pure_bind, pure_bind]; rfl

end FullPt4

/-- Per-session Forward-Secrecy corruption-map transition on a `BhG` query `gq` and answer `a`. -/
private def targetCorrNext {S : Setup} {ℓ : ℕ} (corr : ℕ → Bool)
    (gq : (BhG S ℓ).Domain) (a : (BhG S ℓ).Range gq) : ℕ → Bool :=
  match gq, a with
  | .inr ⟨i, .inr _⟩, some _ => Function.update corr i true
  | _, _ => corr

/-- Non-dependent Forward-Secrecy query guard: non-`corr` SM query on slot `i` requires `corr i = false`. -/
private def targetCorrOk {S : Setup} {ℓ : ℕ} (corr : ℕ → Bool) : (BhG S ℓ).Domain → Prop
  | .inr ⟨i, .inl _⟩ => corr i = false
  | _ => True

/-- Boundedness + Forward-Secrecy `TargetFsGuarded` + `nIO`-wire-fit predicate lifted to
`simulateQ (restrictAnsPred P_bh) oa`. -/
private def HndlAdvResBounded {S : Setup} {ℓ : ℕ}
    (P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop) (nIO : ℕ) :
    (ℕ → Bool) → ℕ → OracleComp (unifSpec + specAnsPred (BhG S ℓ) P_bh) Bool → Prop :=
  fun corr fuel X =>
    OracleComp.construct (fun _ _ _ => True)
      (fun q _ r c f => match q with
        | .inl _ => ∀ u, r u c f
        | .inr gq =>
            0 < f ∧ (BitCodec.encode gq).length ≤ nIO ∧ targetCorrOk c gq ∧
            ∀ a, r a (targetCorrNext c gq a.1) (f - 1))
      X corr fuel

private theorem hndlAdvResBounded_mono {S : Setup} {ℓ : ℕ}
    {P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop} {nIO : ℕ}
    {X : OracleComp (unifSpec + specAnsPred (BhG S ℓ) P_bh) Bool} :
    ∀ {corr : ℕ → Bool} {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      HndlAdvResBounded P_bh nIO corr m₁ X → HndlAdvResBounded P_bh nIO corr m₂ X := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; trivial
  | query_bind q mx ih =>
      intro corr m₁ m₂ hle hB
      dsimp only [HndlAdvResBounded, OracleComp.construct_query_bind] at hB ⊢
      rcases q with u | gq
      · exact fun v => ih v hle (hB v)
      · exact ⟨by have := hB.1; omega, hB.2.1, hB.2.2.1, fun a => ih a (by omega) (hB.2.2.2 a)⟩

private theorem hndlAdvResBounded_of_bounds {S : Setup} {ℓ : ℕ}
    (P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop) (nIO : ℕ)
    (B : OracleComp (unifSpec + BhG S ℓ) Bool) :
    ∀ {corr : ℕ → Bool} {m : ℕ},
      B.IsQueryBoundP (fun q => q.isRight = true) m → TargetFsGuarded corr B →
      AllGameQueriesFit nIO B →
      HndlAdvResBounded P_bh nIO corr m (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B) := by
  induction B using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; trivial
  | query_bind q mx ih =>
      intro corr m hQ hFS hF
      rw [isQueryBoundP_query_bind_iff] at hQ
      rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred]
        exact fun v => ih v (by simpa using hQ.2 v) (hFS v) (hF v)
      · have hPos : 0 < m := hQ.1.resolve_left (by simp)
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rcases gq with gqL | ⟨i, sqL | party⟩
        · exact ⟨hPos, hF.1, trivial, fun a => ih a.1 (by simpa using hQ.2 a.1) (hFS a.1) (hF.2 a.1)⟩
        · exact ⟨hPos, hF.1, hFS.1, fun a => ih a.1 (by simpa using hQ.2 a.1) (hFS.2 a.1) (hF.2 a.1)⟩
        · refine ⟨hPos, hF.1, trivial, fun a => ?_⟩
          rcases a with ⟨_ | st, ha⟩
          · exact ih none (by simpa using hQ.2 none) hFS.1 (hF.2 none)
          · exact ih (some st) (by simpa using hQ.2 (some st)) (hFS.2 st) (hF.2 (some st))

private theorem hndlAdvResBounded_unpack_inl {S : Setup} {ℓ : ℕ}
    {P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop} {nIO m : ℕ} {corr : ℕ → Bool}
    {u : unifSpec.Domain} {mx : unifSpec.Range u → OracleComp (unifSpec + BhG S ℓ) Bool}
    (h : HndlAdvResBounded P_bh nIO corr m (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh)
      (liftM (OracleSpec.query (spec := unifSpec + BhG S ℓ) (.inl u)) >>= mx))) :
    ∀ v, HndlAdvResBounded P_bh nIO corr m (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx v)) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred] at h; exact h

private theorem hndlAdvResBounded_unpack_inr {S : Setup} {ℓ : ℕ}
    {P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop} {nIO m : ℕ} {corr : ℕ → Bool}
    {gq : (BhG S ℓ).Domain} {mx : (BhG S ℓ).Range gq → OracleComp (unifSpec + BhG S ℓ) Bool}
    (h : HndlAdvResBounded P_bh nIO corr m (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh)
      (liftM (OracleSpec.query (spec := unifSpec + BhG S ℓ) (.inr gq)) >>= mx))) :
    0 < m ∧ (BitCodec.encode gq).length ≤ nIO ∧ targetCorrOk corr gq ∧
    ∀ a : { r : (BhG S ℓ).Range gq // P_bh gq r },
      HndlAdvResBounded P_bh nIO (targetCorrNext corr gq a.1) (m - 1)
        (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx a.1)) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
    map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h; exact h

/-- Domain predicate selecting `SessGA.corr` queries in `unifSpec + specAnsPred (MpSess ℓ Pt) P`. -/
private def isCorrSessDomain {ℓ : ℕ}
    {P : (q : (MpSess ℓ Pt).Domain) → (MpSess ℓ Pt).Range q → Prop} :
    (unifSpec + specAnsPred (MpSess ℓ Pt) P).Domain → Prop
  | .inr (.inr (.inr _)) => True
  | _ => False

private instance {ℓ : ℕ} {P : (q : (MpSess ℓ Pt).Domain) → (MpSess ℓ Pt).Range q → Prop} :
    DecidablePred (isCorrSessDomain (Pt := Pt) (ℓ := ℓ) (P := P))
  | .inr (.inr (.inr _)) => isTrue trivial
  | .inr (.inr (.inl _)) => isFalse id
  | .inr (.inl _) => isFalse id
  | .inl _ => isFalse id

private theorem trackCorrFlag_query_nonCorr {ℓ : ℕ}
    {P_ans : (q : (MpSess ℓ Pt).Domain) → (MpSess ℓ Pt).Range q → Prop} (initCorr : Bool)
    {q : (unifSpec + specAnsPred (MpSess ℓ Pt) P_ans).Domain} (hq : ¬ isCorrSessDomain (P := P_ans) q) :
    trackCorrFlag (P := P_ans) initCorr (liftM (OracleSpec.query q)) =
      liftM (OracleSpec.query q) >>= fun a => pure (a, initCorr) := by
  rcases q with u | (mp | (sq | party))
  · rfl
  · rfl
  · rfl
  · exact absurd trivial hq

/-- Single-query evaluation of `trackCorrFlag` on a `SessGA.corr` query. -/
private theorem trackCorrFlag_query_corr {ℓ : ℕ}
    {P_ans : (q : (MpSess ℓ Pt).Domain) → (MpSess ℓ Pt).Range q → Prop}
    (initCorr : Bool) (party : Party) :
    trackCorrFlag (P := P_ans) initCorr
      (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MpSess ℓ Pt) P_ans) (.inr (.inr (.inr party))))) =
    (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MpSess ℓ Pt) P_ans) (.inr (.inr (.inr party)))) >>=
      fun a => pure (a, if a.val.isSome then true else initCorr)) := by
  unfold trackCorrFlag; rw [simulateQ_spec_query]; dsimp only [trackCorrFlagStep]
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  refine bind_congr fun a => ?_
  by_cases ha : a.val.isSome
  · simp only [ha, ↓reduceIte, set, StateT.run_bind, StateT.run_pure]
    change (fun p => (a, p.2)) <$> (pure ((), true) : OracleComp _ _) = pure (a, true); exact map_pure _ _
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]

/-- Projecting the first component of `trackCorrFlag` recovers the original computation identically. -/
private theorem fst_map_trackCorrFlag {ℓ : ℕ}
    {P_ans : (q : (MpSess ℓ Pt).Domain) → (MpSess ℓ Pt).Range q → Prop} {α : Type} :
    ∀ {initCorr : Bool} (oa : OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) P_ans) α),
      Prod.fst <$> trackCorrFlag (P := P_ans) initCorr oa = oa := by
  intro initCorr oa
  induction oa using OracleComp.inductionOn generalizing initCorr with
  | pure a => simp [trackCorrFlag_pure]
  | query_bind q mx ih =>
      rw [trackCorrFlag_bind, map_bind]
      by_cases hCr : isCorrSessDomain (P := P_ans) q
      · rcases q with _ | (_ | (_ | party)) <;> try exact False.elim hCr
        rw [trackCorrFlag_query_corr, bind_assoc]; simp only [pure_bind]; exact bind_congr fun a => ih a
      · rw [trackCorrFlag_query_nonCorr initCorr hCr, bind_assoc]; simp only [pure_bind]
        exact bind_congr fun a => ih a

/-- Transport `Coup` on `OptionT.lift` across `trackCorrFlag`. -/
private theorem coup_trackCorrFlag {ℓ : ℕ}
    {P_ans : (q : (MpSess ℓ Pt).Domain) → (MpSess ℓ Pt).Range q → Prop}
    {α β : Type} {Rel : α → β → Prop}
    {x : OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) P_ans) α}
    {y : OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) P_ans) β}
    (initCorr : Bool) (h : Coup Rel (OptionT.lift x) (OptionT.lift y)) :
    Coup (fun p q => Rel p.1 q.1 ∧ p.2 = q.2)
      (OptionT.lift (trackCorrFlag (P := P_ans) initCorr x))
      (OptionT.lift (trackCorrFlag (P := P_ans) initCorr y)) := by
  obtain ⟨J, h1, h2, hJR⟩ := coup_lift_margins h
  let mkJ : Option (α × β) × Bool → Option ((α × Bool) × (β × Bool)) :=
    fun pb => pb.1.map (fun ab => ((ab.1, pb.2), (ab.2, pb.2)))
  have hM : ∀ {γ : Type} {z : OracleComp _ γ} (proj : α × β → γ)
      (proj' : (α × Bool) × (β × Bool) → γ × Bool),
      (∀ ab b, proj' ((ab.1, b), (ab.2, b)) = (proj ab, b)) →
      Option.map proj <$> J.run = some <$> z →
      proj' <$> OptionT.mk (mkJ <$> trackCorrFlag (P := P_ans) initCorr J.run) =
        OptionT.lift (trackCorrFlag (P := P_ans) initCorr z) := by
    intro γ z proj proj' hEqP hp
    apply OptionT.ext
    simp only [OptionT.run_map, OptionT.run_lift, OptionT.run_mk, Functor.map_map, optionT_lift_eq_map_some]
    have hComp : (Option.map proj' ∘ mkJ) =
        (fun p : Option γ × Bool => p.1.map (fun c => (c, p.2))) ∘ Prod.map (Option.map proj) id := by
      funext ⟨o, b⟩; cases o with | none => rfl | some ab => simp [mkJ, hEqP]
    change (Option.map proj' ∘ mkJ) <$> trackCorrFlag (P := P_ans) initCorr J.run = _
    have hMap : ((fun p : Option γ × Bool => p.1.map (fun c => (c, p.2))) ∘ Prod.map (Option.map proj) id) <$>
        trackCorrFlag (P := P_ans) initCorr J.run =
        (fun p : Option γ × Bool => p.1.map (fun c => (c, p.2))) <$>
          (Prod.map (Option.map proj) id <$> trackCorrFlag (P := P_ans) initCorr J.run) := by
      simp only [Functor.map_map]; rfl
    rw [hComp, hMap, ← trackCorrFlag_map, hp, trackCorrFlag_map, Functor.map_map]; rfl
  refine ⟨OptionT.mk (mkJ <$> trackCorrFlag (P := P_ans) initCorr J.run),
    hM Prod.fst Prod.fst (fun _ _ => rfl) h1, hM Prod.snd Prod.snd (fun _ _ => rfl) h2, ?_⟩
  intro p hp
  simp only [OptionT.run_mk, support_map, Set.mem_image] at hp
  obtain ⟨⟨_ | ab, c⟩, hoc, hEq⟩ := hp
  · cases hEq
  · simp only [mkJ, Option.map_some, Option.some.injEq] at hEq
    subst hEq; exact ⟨hJR ab (fst_mem_support_of_mem_support_trackCorrFlag hoc), rfl⟩

/-- Transfer `IsQueryBoundP` syntactically across any `Coup` on `OptionT.lift`. -/
private theorem isQueryBoundP_of_coup_lift_loc {ι : Type} {W : OracleSpec ι} {α β : Type}
    {Rel : α → β → Prop} {x : OracleComp W α} {y : OracleComp W β}
    {P : ι → Prop} [DecidablePred P] {q : ℕ}
    (hC : Coup Rel (OptionT.lift x) (OptionT.lift y)) :
    x.IsQueryBoundP P q ↔ y.IsQueryBoundP P q := by
  obtain ⟨J, h1, h2, _⟩ := coup_lift_margins hC
  rw [← OracleComp.isQueryBoundP_map_iff x Option.some q, ← h1,
    OracleComp.isQueryBoundP_map_iff J.run (Option.map Prod.fst) q,
    ← OracleComp.isQueryBoundP_map_iff J.run (Option.map Prod.snd) q, h2,
    OracleComp.isQueryBoundP_map_iff y Option.some q]

/-- Lift any query bound on `unifSpec + MpSess ℓ Pt` through `simulateQ (restrictAnsPred P_ans)`. -/
private theorem isQueryBoundP_simulateQ_restrictAnsPred_gen {ℓ : ℕ}
    {P_ans : ∀ q : (MpSess ℓ Pt).Domain, (MpSess ℓ Pt).Range q → Prop}
    (P_raw : (unifSpec + MpSess ℓ Pt).Domain → Prop) [DecidablePred P_raw]
    (P_res : (unifSpec + specAnsPred (MpSess ℓ Pt) P_ans).Domain → Prop) [DecidablePred P_res]
    (hInl : ∀ u, P_res (.inl u) ↔ P_raw (.inl u)) (hInr : ∀ q, P_res (.inr q) ↔ P_raw (.inr q))
    {α : Type} {X : OracleComp (unifSpec + MpSess ℓ Pt) α} {n : ℕ} (hX : X.IsQueryBoundP P_raw n) :
    (simulateQ (restrictAnsPred (spec := MpSess ℓ Pt) P_ans) X).IsQueryBoundP P_res n := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind q mx ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      have hq := (isQueryBoundP_query_bind_iff P_raw q mx n).mp hX
      rcases q with u | gq
      · change (liftM (OracleSpec.query (spec := unifSpec + specAnsPred _ P_ans) (.inl u)) >>=
          fun r => simulateQ (restrictAnsPred P_ans) (mx r)).IsQueryBoundP P_res n
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨hq.1.imp (hInl u).not.mpr id, fun r => ?_⟩
        by_cases hp : P_raw (.inl u) <;>
          simpa [hp, (hInl u).mpr, (hInl u).not.mpr] using ih r (by simpa [hp] using hq.2 r)
      · change ((Subtype.val <$> liftM (OracleSpec.query (spec := unifSpec + specAnsPred _ P_ans) (.inr gq))) >>=
          fun r => simulateQ (restrictAnsPred P_ans) (mx r)).IsQueryBoundP P_res n
        rw [bind_map_left, isQueryBoundP_query_bind_iff]
        refine ⟨hq.1.imp (hInr gq).not.mpr id, fun r => ?_⟩
        by_cases hp : P_raw (.inr gq) <;>
          simpa [hp, (hInr gq).mpr, (hInr gq).not.mpr] using ih r.1 (by simpa [hp] using hq.2 r.1)

/-- If `oa` issues zero `SessGA.corr` queries, `trackCorrFlag initCorr oa` never changes `initCorr`. -/
private theorem trackCorrFlag_eq_init_of_noCorr {ℓ : ℕ}
    {P_ans : (q : (MpSess ℓ Pt).Domain) → (MpSess ℓ Pt).Range q → Prop} {α : Type} (initCorr : Bool)
    {oa : OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) P_ans) α}
    (hNoCr : oa.IsQueryBoundP (isCorrSessDomain (Pt := Pt) (ℓ := ℓ) (P := P_ans)) 0) :
    trackCorrFlag (P := P_ans) initCorr oa = (fun a => (a, initCorr)) <$> oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [trackCorrFlag_pure]
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hNoCr
      have hNotCr : ¬ isCorrSessDomain (P := P_ans) q := hNoCr.1.resolve_right (by omega)
      rw [trackCorrFlag_bind, map_bind, trackCorrFlag_query_nonCorr initCorr hNotCr, bind_assoc]
      simp only [pure_bind]
      exact bind_congr fun a => ih a (by simpa [hNotCr] using hNoCr.2 a)

private theorem qFree_of_isPure_loc {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {ιW : Type} (W : OracleSpec ιW) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (KO ℓ MP) Γ t),
      ExprOps IsPureE2EOp e → qFree (modelRawTbl ℓ Pt W MP) e = true := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o _ iha =>
      intro h; rcases o with (_ | _) | _
      · dsimp only [qFree, modelRawTbl, e2eRawTbl]; exact iha h.2
      all_goals exact nomatch h.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact fun h => ih h
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2 | pair _ _ i1 i2
  | cons _ _ i1 i2 | take _ _ i1 i2 | appendL _ _ _ i1 i2 | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2
  | mapB _ _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2 =>
      intro h; dsimp only [qFree]; rw [i1 h.1, i2 h.2]; rfl
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3
  | foldrB _ _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 =>
      intro h; dsimp only [qFree]; rw [i1 h.1, i2 h.2.1, i3 h.2.2]; rfl

private theorem exprOps_renExpr_loc {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {P : O.Op → Prop} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, _root_.ReductionDsl.Var Γ₁ u → _root_.ReductionDsl.Var Γ₂ u) (e : Expr O Γ₁ t) :
    ExprOps P (renExpr f e) ↔ ExprOps P e := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => exact Iff.rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih f
  | op _ _ ih => exact and_congr Iff.rfl (ih f)
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2 | pair _ _ i1 i2
  | cons _ _ i1 i2 | take _ _ i1 i2 | appendL _ _ _ i1 i2 | tget _ _ i1 i2 =>
      exact and_congr (i1 f) (i2 f)
  | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2 | mapB _ _ _ i1 i2 | letE _ _ i1 i2 =>
      exact and_congr (i1 f) (i2 _)
  | ite _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 => exact and_congr (i1 f) (and_congr (i2 f) (i3 f))
  | caseOpt _ _ _ i1 i2 i3 => exact and_congr (i1 f) (and_congr (i2 f) (i3 _))
  | caseSum _ _ _ i1 i2 i3 => exact and_congr (i1 f) (and_congr (i2 _) (i3 _))
  | foldrB _ _ _ _ i1 i2 i3 => exact and_congr (i1 f) (and_congr (i2 f) (i3 _))

private def inlB_loc {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} : (e2eOpsMP ℓ MP).Op → Bool
  | .inl _ => true
  | .inr _ => false

private theorem isInl_prepLocalSmE2EE_loc {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt}
    (nInst q1 q2 : ℕ) :
    ExprOps IsInlE2EOp (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) nInst q1 q2) :=
  ExprOps.mono (fun o ho => by rcases o with _ | _ <;> simp_all [inlB_loc, IsInlE2EOp]) _
    (exprOps_of_exprOpsB (inlB_loc (MP := MP)) _ rfl)

private theorem isPure_appLiftE_loc {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt}
    {a b' : Ty (E2ESig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (f : Expr (e2eOpsMP ℓ MP) [a] b') (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a))
    (hf : ExprOps IsInlE2EOp f) (ha : ExprOps IsPureE2EOp argE) :
    ExprOps IsPureE2EOp ((stOps ℓ MP).appLiftE f argE) :=
  ⟨ha, (exprOps_renExpr_loc _ _).2 (isPure_liftE2E _ hf)⟩

private theorem exprOps_isInl_hdrEqE_loc {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (E2ESig ℓ))}
    (h1 h2 : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ _)
    (hh1 : ExprOps IsInlE2EOp h1) (hh2 : ExprOps IsInlE2EOp h2) :
    ExprOps IsInlE2EOp (hdrEqE h1 h2) := by
  unfold hdrEqE optPu32EqE
  simp [e2ePureOp, hdrIkA, hdrEkA, hdrSpkId, hdrOpkId,
    hdrPqId, hdrKemCt, eLet, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk,
    ExprOps, IsInlE2EOp, hh1, hh2]

private theorem exprOps_isInl_filterSmQueryE_loc {S : Setup} {ℓ : ℕ} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (E2ESig ℓ))}
    (dE imE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ _)
    (sqE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ (e2eSmQT ℓ))
    (hd : ExprOps IsInlE2EOp dE) (him : ExprOps IsInlE2EOp imE) (hsq : ExprOps IsInlE2EOp sqE) :
    ExprOps IsInlE2EOp (filterSmQueryE (S := S) (Pt := Pt) dE imE sqE) := by
  unfold filterSmQueryE filterDeliverE filterInjectE
  simp [mkDeliverSmQE, mkInjectSmQE, imBobAccepted, miSid, miHdr, bhInitRegIdE, bhDrvSessionInitPrinE,
    optMapE, isSomeE, eLet, eCaseSum, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk,
    e2ePureOp, ExprOps, IsInlE2EOp, hd, him, hsq]
  exact ⟨exprOps_isInl_hdrEqE_loc _ _ trivial trivial, exprOps_isInl_hdrEqE_loc _ _ trivial trivial⟩

/-- On any non-`corr` SM query, `filterSmQueryE` NEVER outputs `some (.inr (.inr (.inr (.inr _))))`. -/
private theorem filterSmQueryE_eval_nonCorr {S : Setup} {ℓ : ℕ} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (E2ESig ℓ))}
    (dE imE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ _)
    (sqE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ (e2eSmQT ℓ))
    (ρ : Env Γ)
    (sqL : (((Party × Plain ℓ × Option (BitVec 512) ⊕
      Party × Plain ℓ × Plain ℓ × Option (BitVec 512)) ⊕
      Party × Bytes) ⊕ Party × Bytes))
    (hsq : sqE.eval ρ = smQencC (St := GhostState Bytes) (.inl sqL)) :
    ∀ b : Bool, (filterSmQueryE (S := S) (Pt := Pt) dE imE sqE).eval ρ ≠
      some (.inr (.inr (.inr (.inr b)))) := by
  intro b
  unfold filterSmQueryE
  dsimp only [eLet, eCaseSum, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk,
    Expr.eval, env_get_zero, env_get_succ]
  rw [hsq]
  rcases sqL with ((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩
  · simp [smQencC, CryptoVerification.E2E.Costed.smQenc]
  · simp [smQencC, CryptoVerification.E2E.Costed.smQenc]
  · simp only [smQencC, CryptoVerification.E2E.Costed.smQenc]
    unfold filterDeliverE mkDeliverSmQE optMapE
    dsimp only [eLet, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk,
      Expr.eval, env_get_zero, env_get_succ]
    intro hEq; repeat (first | simp at hEq | split at hEq)
  · simp only [smQencC, CryptoVerification.E2E.Costed.smQenc]
    unfold filterInjectE mkInjectSmQE
    dsimp only [eLet, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk,
      Expr.eval, env_get_zero, env_get_succ]
    intro hEq; repeat (first | simp at hEq | split at hEq)

section BitPt1
variable [BitCodec Pt]

/-- Zero-`SessG`-query bound for any `lowerPrefixOpC c` whose source `c` has `queries 1 0 = 0`. -/
private theorem lowerPrefixOpC_noSessQ_of_queries_zero {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt)
    (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t) (ρ : Env Γ)
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) :
    ((lowerPrefixOpC ℓ Pt MP w hw0 c).eval ρ).IsQueryBoundP
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) 0 := by
  let I := e2eSessionTargetIfaceR ℓ Pt w hw0
  let cR := reSampC (e2eSessionReSampFn ℓ Pt w hw0) c
  let P : ℕ ⊕ ((_root_.SignalPqxdh.PrimQuery ⊕ _root_.SessionPrim.SessPrimQuery ℓ Pt) ⊕ (SessG ℓ).Domain) → Prop :=
    fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true
  have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  have hU0 : ∀ n, (I.fwdU n).IsQueryBoundP (fun i => P ((modelE ℓ Pt (SessG ℓ)).emb i)) 0 := fun n =>
    IsQueryBoundP.of_imp (fun i hi => by
      rcases i with _ | _ <;> simp [P, modelE, TEmbed.mid, modelCls, wQ] at hi ⊢)
      (fwdU_e2eSessionTargetIfaceR_wQ (bPt := inferInstance) ℓ Pt w hw0 n)
  have hwTag : ∀ g z, P ((withOpQ I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).enc g z) →
      1 ≤ wOrig I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) (fun _ => 1) g := by
    rintro (⟨o, ho⟩ | (⟨_, hs⟩ | g)) z hp
    · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp ho
      have hf := (htbl o io hio).2 z
      simp only [withOpQ, hio, Option.get_some, P] at hp; rw [hf] at hp; cases hp
    · cases hs
    · simp [wOrig]
  have hBnd := Comp.queryBound_eval P
    (wOrig I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) (fun _ => 1))
    (fun _ => 0) hwTag (fwdU_withOpQ_isQueryBoundP_zero P hU0)
    (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) cR) ρ
  refine hBnd.mono ?_
  have h1 := liftC_queries_wOrig (I := I) (Emb := modelE ℓ Pt (SessG ℓ))
    (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I) (fun _ => 1) cR
  have h2 : cR.queries (I := I) (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) :=
    queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) c
  omega

private theorem liftE_noSessQ {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (KO ℓ MP) Γ t) (ρ : Env Γ) :
    let I := e2eSessionTargetIfaceR ℓ Pt w hw0
    ((liftE I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) e).eval ρ).IsQueryBoundP
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) 0 :=
  lowerPrefixOpC_noSessQ_of_queries_zero MP hw0 (.ret e) ρ rfl

private theorem liftE_pair_fst_of_qFree {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e1 : Expr (KO ℓ MP) Γ a) (e2 : Expr (KO ℓ MP) Γ b)
    (hq1 : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e1 = true) (ρ : Env Γ) :
    let I := e2eSessionTargetIfaceR ℓ Pt w hw0
    ∀ p ∈ support ((liftE I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
        (.pair e1 e2)).eval ρ), p.1 = e1.eval ρ := by
  intro I p hp
  dsimp only [liftE, guardQ] at hp
  split_ifs at hp with hq
  · simp only [Comp.eval, Expr.eval, support_pure, Set.mem_singleton_iff] at hp; subst hp; rfl
  · rw [liftE_eq_ret_of_qFree _ _ _ _ e1 hq1] at hp
    simp only [Comp.eval, Expr.eval, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp; rfl

private theorem liftE_noSessDomain {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {P_ans : (q : (MpSess ℓ Pt).Domain) → (MpSess ℓ Pt).Range q → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (KO ℓ MP) Γ t) (ρ : Env Γ) :
    let I := e2eSessionTargetIfaceR ℓ Pt w hw0
    (simulateQ (restrictAnsPred (spec := MpSess ℓ Pt) P_ans)
      ((liftE I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) e).eval ρ)).IsQueryBoundP
      isSessDomain 0 :=
  isQueryBoundP_simulateQ_restrictAnsPred_gen (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) isSessDomain
    (fun _ => by simp [isSessDomain, modelCls])
    (fun q => by rcases q with _ | _ <;> simp [isSessDomain, modelCls]) (liftE_noSessQ MP hw0 e ρ)

private theorem lowerPrefixOpC_ite_closed {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {P_ans : (q : (MpSess ℓ Pt).Domain) → (MpSess ℓ Pt).Range q → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (Φ : OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) P_ans) t.denote → Prop)
    (hBind0 : ∀ {α : Type} (m₀ : OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) P_ans) α) k,
      m₀.IsQueryBoundP isSessDomain 0 → (∀ x, Φ (k x)) → Φ (m₀ >>= k))
    (b : Expr (KO ℓ MP) Γ .bool) (c d : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t) (ρ : Env Γ)
    (hc : Φ (simulateQ (restrictAnsPred P_ans) ((lowerPrefixOpC ℓ Pt MP w hw0 c).eval ρ)))
    (hd : Φ (simulateQ (restrictAnsPred P_ans) ((lowerPrefixOpC ℓ Pt MP w hw0 d).eval ρ))) :
    Φ (simulateQ (restrictAnsPred P_ans) ((lowerPrefixOpC ℓ Pt MP w hw0 (.ite b c d)).eval ρ)) := by
  dsimp only [lowerPrefixOpC, reSampC, liftC]
  split_ifs with hq
  · dsimp only [Comp.eval]; split_ifs <;> [exact hc; exact hd]
  · simp only [Comp.eval, simulateQ_bind]
    refine hBind0 _ _ (liftE_noSessDomain MP hw0 b ρ) fun bv => ?_
    cases bv
    · change Φ (simulateQ (restrictAnsPred P_ans) ((Comp.wk1 (lowerPrefixOpC ℓ Pt MP w hw0 d)).eval (.cons (t := .bool) false ρ)))
      have hR := Comp.renameM_eval (ρ₁ := ρ) (ρ₂ := .cons (t := .bool) false ρ)
        (lowerPrefixOpC ℓ Pt MP w hw0 d) (ξ := fun ⦃_⦄ v => v.succ) (fun ⦃_⦄ _ => rfl)
      rw [Comp.wk1, hR]; exact hd
    · change Φ (simulateQ (restrictAnsPred P_ans) ((Comp.wk1 (lowerPrefixOpC ℓ Pt MP w hw0 c)).eval (.cons (t := .bool) true ρ)))
      have hR := Comp.renameM_eval (ρ₁ := ρ) (ρ₂ := .cons (t := .bool) true ρ)
        (lowerPrefixOpC ℓ Pt MP w hw0 c) (ξ := fun ⦃_⦄ v => v.succ) (fun ⦃_⦄ _ => rfl)
      rw [Comp.wk1, hR]; exact hc

private theorem lowerPrefixOpC_caseOpt_closed {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {P_ans : (q : (MpSess ℓ Pt).Domain) → (MpSess ℓ Pt).Range q → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (Φ : OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) P_ans) t.denote → Prop)
    (hBind0 : ∀ {β : Type} (m₀ : OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) P_ans) β) k,
      m₀.IsQueryBoundP isSessDomain 0 → (∀ x, Φ (k x)) → Φ (m₀ >>= k))
    (e : Expr (KO ℓ MP) Γ (.opt a)) (n : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t)
    (s : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) t) (ρ : Env Γ)
    (hn : Φ (simulateQ (restrictAnsPred P_ans) ((lowerPrefixOpC ℓ Pt MP w hw0 n).eval ρ)))
    (hs : ∀ x : a.denote, Φ (simulateQ (restrictAnsPred P_ans) ((lowerPrefixOpC ℓ Pt MP w hw0 s).eval (.cons x ρ)))) :
    Φ (simulateQ (restrictAnsPred P_ans) ((lowerPrefixOpC ℓ Pt MP w hw0 (.caseOpt e n s)).eval ρ)) := by
  dsimp only [lowerPrefixOpC, reSampC, liftC]
  split_ifs with hq
  · dsimp only [Comp.eval]; cases e.eval ρ with | none => exact hn | some x => exact hs x
  · simp only [Comp.eval, simulateQ_bind]
    refine hBind0 _ _ (liftE_noSessDomain MP hw0 e ρ) fun ov => ?_
    cases ov with
    | none =>
        change Φ (simulateQ (restrictAnsPred P_ans) ((Comp.wk1 (lowerPrefixOpC ℓ Pt MP w hw0 n)).eval (.cons (t := .opt a) none ρ)))
        have hR := Comp.renameM_eval (ρ₁ := ρ) (ρ₂ := .cons (t := .opt a) none ρ)
          (lowerPrefixOpC ℓ Pt MP w hw0 n) (ξ := fun ⦃_⦄ v => v.succ) (fun ⦃_⦄ _ => rfl)
        rw [Comp.wk1, hR]; exact hn
    | some x =>
        change Φ (simulateQ (restrictAnsPred P_ans)
          ((Comp.renameM (ReductionDsl.liftRen fun ⦃_⦄ v => v.succ) (lowerPrefixOpC ℓ Pt MP w hw0 s)).eval
            (.cons x (.cons (t := .opt a) (some x) ρ))))
        rw [Comp.renameM_eval (ρ₁ := .cons x ρ) _ (fun ⦃_⦄ v => by cases v <;> rfl)]; exact hs x

end BitPt1

private theorem redsHalted_prefixRed_congr [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (c : WrapCtx Pt)
    (P : TwoStageCostedReduction (KO c.ℓ c.MP) (e2eSessionTargetIface c.ℓ Pt) (BhG c.S c.ℓ) c.Cd
      .unit .unit .bool (prefixCtxT (ℓ := c.ℓ) (Pt := Pt)) .bool .bool → Prop) :
    P ((redsHalted (Pt := Pt) c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K c.qep c.MP.sp.decT c.MP.sp.encT
      c.b c.qStart c.qDR c.qInst).prefixRed c.k) ↔
    P (prefixRedHalted c.subs c.b_on c.qStart c.qInst c.qep (min c.k c.nInst)) := Iff.rfl

private theorem guardPurePrefixRed2_handlePost_F [BitCodec Pt] {S : Setup} {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt)
    (hw0 : 0 < w)
    (R_orig : TwoStageCostedReduction (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (BhG S ℓ)
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote)
    (Q : ∀ (σ : Ty (atomicSig ℓ Pt)),
      OracleComp (unifSpec + MpSess ℓ Pt) ((e2eTargetGameCodecSat S ℓ Pt w).R.prod σ).denote → Prop)
    (hNone : ∀ s₀ : R_orig.σ.denote,
      Q R_orig.σ (pure ((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀)))
    (hLower : ∀ s₀ : R_orig.σ.denote,
      Q R_orig.σ ((lowerPrefixOpC ℓ Pt MP w hw0 R_orig.handlePost).eval (.cons s₀ (.cons qv .nil)))) :
    let RpG := guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))
    ∀ s₀ : RpG.σ.denote, Q RpG.σ (RpG.handlePost.eval (.cons s₀ (.cons qv .nil))) := by
  intro RpG s₀
  let Rp := liftPureRed2 (W := SessG ℓ) MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig))
  change Q R_orig.σ (if (qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true
    then Rp.handlePost.eval (.cons s₀ (.cons qv .nil))
    else pure ((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀))
  by_cases hOk : (qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true
  · simp only [hOk, ↓reduceIte]
    have hEv : Rp.handlePost.eval (.cons s₀ (.cons qv .nil)) =
        (lowerPrefixOpC ℓ Pt MP w hw0 R_orig.handlePost).eval (.cons s₀ (.cons qv .nil)) :=
      ((compUnInl_eval _ _ _).trans (compUnInl_eval _ _ _)).trans
        (Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ)) _ _)
    rw [hEv]; exact hLower s₀
  · simp only [hOk, Bool.false_eq_true, ↓reduceIte]; exact hNone s₀

private theorem hndlPrefixRedGuarded_handlePost_F [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (c : WrapCtx Pt) (qv : c.CdSat.Q.denote)
    (Q : ∀ (σ : Ty (atomicSig c.ℓ Pt)), OracleComp (unifSpec + MpSess c.ℓ Pt) (c.CdSat.R.prod σ).denote → Prop)
    (hNone : ∀ s₀ : (drvHaltedTy c.subs).denote, Q (drvHaltedTy c.subs) (pure ((.inl (.inl (.inl ())) : c.CdSat.R.denote), s₀)))
    (hLower : ∀ s₀ : (drvHaltedTy c.subs).denote,
      Q (drvHaltedTy c.subs) ((lowerPrefixOpC c.ℓ Pt c.MP c.w c.hw0
        (prefixHandlePostHalted c.subs c.b_on c.qStart c.qInst c.qep (min c.k c.nInst))).eval
        (.cons s₀ (.cons qv .nil)))) :
    ∀ s₀ : (PrefixExecSigmaTy c.S c.ℓ Pt).denote,
      Q (PrefixExecSigmaTy c.S c.ℓ Pt) (c.Rp.handlePost.eval (.cons s₀ (.cons qv .nil))) := by
  let F : ∀ σ, Comp (atomicPureOps c.ℓ Pt) c.iface [σ, c.CdSat.Q] (.prod c.CdSat.R σ) → Prop :=
    fun σ cp => ∀ s₀ : σ.denote, Q σ (cp.eval (.cons s₀ (.cons qv .nil)))
  refine (hndlPrefixRedGuarded_handlePost_congr c.S c.ℓ c.MP c.qep c.w c.hw0 c.b c.qStart c.qDR c.qInst c.k F).mpr ?_
  refine (redsHalted_prefixRed_congr c (fun R_orig =>
    let RpG := guardPurePrefixRed2 c.S c.ℓ c.w (liftPureRed2 (W := SessG c.ℓ) c.MP
      (withCodec2Sat c.w (reSampR2 (e2eSessionReSampFn c.ℓ Pt c.w c.hw0) R_orig)))
    F RpG.σ RpG.handlePost)).mpr ?_
  exact guardPurePrefixRed2_handlePost_F c.MP c.hw0
    (prefixRedHalted c.subs c.b_on c.qStart c.qInst c.qep (min c.k c.nInst)) qv Q hNone hLower

section InGsuppSec
variable {S : ReductionDsl.Sig} {ι : Type} {W : OracleSpec ι}

private structure InGsupp (I : Iface S W) (A : AnsPred I) {α : Type}
    (m : OracleComp (unifSpec + wireSpec I) α) (x : α) : Prop where
  mem : x ∈ gsupp I A m

private theorem InGsupp.bind_elim {I : Iface S W} {A : AnsPred I} {α β : Type}
    {mx : OracleComp (unifSpec + wireSpec I) α} {f : α → OracleComp (unifSpec + wireSpec I) β}
    {y : β} {P : Prop} (h : InGsupp I A (mx >>= f) y)
    (k : ∀ x, InGsupp I A mx x → InGsupp I A (f x) y → P) : P :=
  let ⟨x, hx, hy⟩ := mem_gsupp_bind h.mem; k x ⟨hx⟩ ⟨hy⟩

private theorem InGsupp.pure_eq {I : Iface S W} {A : AnsPred I} {α : Type} {x y : α}
    (h : InGsupp I A (pure x) y) : y = x := mem_gsupp_pure h.mem

private theorem InGsupp.bind_pure_inl_pair_inr_elim {I : Iface S W} {A : AnsPred I} {α β γ δ : Type}
    {mx : OracleComp (unifSpec + wireSpec I) (α × β)} {r : γ ⊕ α} {s : β} {P : Prop}
    (h : InGsupp I A (mx >>= fun x => pure (Sum.inl ((Sum.inr x.1, x.2))))
      (Sum.inl (r, s) : ((γ ⊕ α) × β) ⊕ δ))
    (k : ∀ a : α, InGsupp I A mx (a, s) → r = Sum.inr a → P) : P :=
  h.bind_elim fun x hx hy => by cases hy.pure_eq; exact k x.1 hx rfl

end InGsuppSec

private theorem guardPurePrefixRed2_handlePre_F [BitCodec Pt] {S : Setup} {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt)
    (hw0 : 0 < w)
    (R_orig : TwoStageCostedReduction (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (BhG S ℓ)
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote)
    (Q : ∀ (σ π : Ty (atomicSig ℓ Pt)), σ.denote →
      (((e2eTargetGameCodecSat S ℓ Pt w).R.prod σ).sum (prefixCtxT.prod (π.prod σ))).denote → Prop)
    (hNone : ∀ s₀ : R_orig.σ.denote,
      Q R_orig.σ R_orig.π s₀ (Sum.inl ((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀)))
    (hLower : ∀ (s₀ : R_orig.σ.denote)
        (z : (((e2eTargetGameCodecSat S ℓ Pt w).R.prod R_orig.σ).sum (prefixCtxT.prod (R_orig.π.prod R_orig.σ))).denote),
      InGsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R_orig.handlePre) (.cons s₀ (.cons qv .nil))) z →
      Q R_orig.σ R_orig.π s₀ z) :
    let RpG := guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))
    ∀ (s₀ : RpG.σ.denote)
      (z : (((e2eTargetGameCodecSat S ℓ Pt w).R.prod RpG.σ).sum (prefixCtxT.prod (RpG.π.prod RpG.σ))).denote),
      z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval RpG.handlePre (.cons s₀ (.cons qv .nil))) →
      Q RpG.σ RpG.π s₀ z := by
  intro RpG s₀ z hMem
  let R_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)
  let Rp := liftPureRed2 (W := SessG ℓ) MP R_sat
  change z ∈ gsupp _ A (if (qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true
    then wireEval Rp.handlePre (.cons s₀ (.cons qv .nil))
    else pure (Sum.inl ((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀))) at hMem
  by_cases hOk : (qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true
  · simp only [hOk, ↓reduceIte] at hMem
    exact hLower s₀ z ⟨(Set.ext_iff.mp (gsupp_liftPureRed2_handlePre MP R_sat A (.cons s₀ (.cons qv .nil))) z).mp hMem⟩
  · simp only [hOk, Bool.false_eq_true, ↓reduceIte] at hMem
    rw [mem_gsupp_pure hMem]; exact hNone s₀

private theorem haltedPurePrefixRed2Guarded_eq_loc [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (c : WrapCtx Pt) :
    haltedPurePrefixRed2Guarded c.S c.ℓ c.MP c.qep c.w c.hw0 c.b c.qStart c.qDR c.qInst c.k =
    guardPurePrefixRed2 c.S c.ℓ c.w (liftPureRed2 (W := SessG c.ℓ) c.MP
      (withCodec2Sat c.w (reSampR2 (e2eSessionReSampFn c.ℓ Pt c.w c.hw0)
        ((redsHalted (Pt := Pt) c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K c.qep c.MP.sp.decT c.MP.sp.encT
          c.b c.qStart c.qDR c.qInst).prefixRed c.k)))) := rfl

private theorem redsHalted_prefixRed_eq_loc [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (c : WrapCtx Pt) :
    (redsHalted (Pt := Pt) c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K c.qep c.MP.sp.decT c.MP.sp.encT
      c.b c.qStart c.qDR c.qInst).prefixRed c.k =
    prefixRedHalted c.subs c.b_on c.qStart c.qInst c.qep (min c.k c.nInst) := rfl

private theorem prefixRedHalted_handlePre_heq_loc [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (c : WrapCtx Pt) :
    HEq (prefixRedHalted c.subs c.b_on c.qStart c.qInst c.qep (min c.k c.nInst)).handlePre
      (prefixHandlePreHalted c.subs c.b_on c.qStart c.qInst c.qep (min c.k c.nInst)) := HEq.rfl

private def handlePreProp_loc [BitCodec Pt] {S : Setup} {ℓ w : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote)
    (Q : ∀ (σ π : Ty (atomicSig ℓ Pt)), σ.denote →
      (((e2eTargetGameCodecSat S ℓ Pt w).R.prod σ).sum (prefixCtxT.prod (π.prod σ))).denote → Prop)
    (σ π : Ty (atomicSig ℓ Pt))
    (cp : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ) (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod π σ)))) : Prop :=
  ∀ (s₀ : σ.denote) (z : (((e2eTargetGameCodecSat S ℓ Pt w).R.prod σ).sum (prefixCtxT.prod (π.prod σ))).denote),
    z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval cp (.cons s₀ (.cons qv .nil))) → Q σ π s₀ z

private theorem hndlPrefixRedGuarded_handlePre_step_loc [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (c : WrapCtx Pt)
    (F : ∀ (σ π : Ty (atomicSig c.ℓ Pt)),
      Comp (atomicPureOps c.ℓ Pt) c.iface [σ, c.CdSat.Q]
        (.sum (.prod c.CdSat.R σ) (.prod (prefixCtxT (ℓ := c.ℓ) (Pt := Pt)) (.prod π σ))) → Prop)
    (R_orig : TwoStageCostedReduction (KO c.ℓ c.MP) (e2eSessionTargetIface c.ℓ Pt) (BhG c.S c.ℓ) c.Cd
      .unit .unit .bool (prefixCtxT (ℓ := c.ℓ) (Pt := Pt)) .bool .bool)
    (hR : (redsHalted (Pt := Pt) c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K c.qep c.MP.sp.decT c.MP.sp.encT
      c.b c.qStart c.qDR c.qInst).prefixRed c.k = R_orig) :
    let RpG := guardPurePrefixRed2 c.S c.ℓ c.w (liftPureRed2 (W := SessG c.ℓ) c.MP
      (withCodec2Sat c.w (reSampR2 (e2eSessionReSampFn c.ℓ Pt c.w c.hw0) R_orig)))
    F RpG.σ RpG.π RpG.handlePre → F (PrefixExecSigmaTy c.S c.ℓ Pt) (.opt .nat) c.Rp.handlePre := by
  subst hR; intro RpG h
  refine (hndlPrefixRedGuarded_handlePre_congr c.S c.ℓ c.MP c.qep c.w c.hw0 c.b c.qStart c.qDR c.qInst c.k F).mpr ?_
  exact (congrArg (fun R : TwoStageCostedReduction (atomicPureOps c.ℓ Pt) c.iface (BhG c.S c.ℓ) c.CdSat
      .unit .unit .bool (prefixCtxT (ℓ := c.ℓ) (Pt := Pt)) .bool .bool => F R.σ R.π R.handlePre)
    (haltedPurePrefixRed2Guarded_eq_loc c)).mpr h

section
attribute [local irreducible] wireEval gsupp lowerPrefixOpC

private theorem guardPurePrefixRed2_handlePre_F_of_eq [BitCodec Pt] {S : Setup} {ℓ w : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (R_orig : TwoStageCostedReduction (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (BhG S ℓ)
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (σ₀ π₀ : Ty (atomicSig ℓ Pt))
    (c₀ : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) [σ₀, (e2eTargetGameCodec S ℓ Pt).Q]
      (.sum (.prod (e2eTargetGameCodec S ℓ Pt).R σ₀)
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod π₀ σ₀))))
    (hσ : R_orig.σ = σ₀) (hπ : R_orig.π = π₀) (hc : HEq R_orig.handlePre c₀)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote)
    (Q : ∀ (σ π : Ty (atomicSig ℓ Pt)), σ.denote →
      (((e2eTargetGameCodecSat S ℓ Pt w).R.prod σ).sum (prefixCtxT.prod (π.prod σ))).denote → Prop)
    (hNone : ∀ s₀ : σ₀.denote,
      Q σ₀ π₀ s₀ (Sum.inl ((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀)))
    (hLower : ∀ (s₀ : σ₀.denote)
        (z : (((e2eTargetGameCodecSat S ℓ Pt w).R.prod σ₀).sum (prefixCtxT.prod (π₀.prod σ₀))).denote),
      InGsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c₀) (.cons s₀ (.cons qv .nil))) z →
      Q σ₀ π₀ s₀ z) :
    let RpG := guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))
    handlePreProp_loc MP hw0 A qv Q RpG.σ RpG.π RpG.handlePre := by
  subst hσ; subst hπ; cases hc
  exact guardPurePrefixRed2_handlePre_F MP hw0 R_orig A qv Q hNone hLower

private theorem hndlPrefixRedGuarded_handlePre_InGsupp [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (c : WrapCtx Pt) (qv : c.CdSat.Q.denote)
    (Q : ∀ (σ π : Ty (atomicSig c.ℓ Pt)), σ.denote →
      ((c.CdSat.R.prod σ).sum (prefixCtxT.prod (π.prod σ))).denote → Prop)
    (hNone : ∀ s₀ : (drvHaltedTy c.subs).denote,
      Q (drvHaltedTy c.subs) (.opt .nat) s₀ (Sum.inl ((.inl (.inl (.inl ())) : c.CdSat.R.denote), s₀)))
    (hLower : ∀ (s₀ : (drvHaltedTy c.subs).denote)
        (z : ((c.CdSat.R.prod (drvHaltedTy c.subs)).sum (prefixCtxT.prod (Ty.nat.opt.prod (drvHaltedTy c.subs)))).denote),
      InGsupp (prefixOpIface c.ℓ Pt c.MP c.w c.hw0) (AnsPred.inl c.qcs.A)
        (wireEval (lowerPrefixOpC c.ℓ Pt c.MP c.w c.hw0
          (prefixHandlePreHalted c.subs c.b_on c.qStart c.qInst c.qep (min c.k c.nInst)))
          (.cons s₀ (.cons qv .nil))) z →
      Q (drvHaltedTy c.subs) (.opt .nat) s₀ z) :
    ∀ (s₀ : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
      (z : ((c.CdSat.R.prod (PrefixExecSigmaTy c.S c.ℓ Pt)).sum (prefixCtxT.prod (Ty.nat.opt.prod (PrefixExecSigmaTy c.S c.ℓ Pt)))).denote),
      z ∈ gsupp c.iface c.qcs.A (wireEval c.Rp.handlePre (.cons s₀ (.cons qv .nil))) →
      Q (PrefixExecSigmaTy c.S c.ℓ Pt) (.opt .nat) s₀ z := by
  let R0 := prefixRedHalted c.subs c.b_on c.qStart c.qInst c.qep (min c.k c.nInst)
  exact hndlPrefixRedGuarded_handlePre_step_loc c (handlePreProp_loc c.MP c.hw0 c.qcs.A qv Q) R0
    (redsHalted_prefixRed_eq_loc c)
    (guardPurePrefixRed2_handlePre_F_of_eq c.MP c.hw0 R0 _ _ _ rfl rfl
      (prefixRedHalted_handlePre_heq_loc c) c.qcs.A qv Q hNone hLower)

end

private def prefixInstsLen {S : Setup} {ℓ : ℕ} (s : (PrefixExecSigmaTy S ℓ Pt).denote) : ℕ :=
  s.1.2.2.2.1.length

private theorem haltedPrefixSubs_promoteSlotKC_eq [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (c : WrapCtx Pt) {Γ : List (Ty (atomicSig c.ℓ Pt))}
    (kE : Expr (KO c.ℓ c.MP) Γ .nat) (idxOptE : Expr (KO c.ℓ c.MP) Γ (.opt .nat))
    (σE : Expr (KO c.ℓ c.MP) Γ c.subs.drvTy) :
    c.subs.promoteSlotKC c.qStart kE idxOptE σE =
      .bind (.ret (.pair kE (.pair idxOptE σE)))
        (.ite (.lt (.fst .v0) (.nat c.nInst))
          (promoteSlotKHaltedC c.nInst (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
          (.ret (.inl (.pair (.fst (.snd .v0)) (.snd (.snd .v0)))))) := rfl

private theorem wk1Comp_lowerPrefixOpC_eval [BitCodec Pt] {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {a t : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) [a] t) (x : a.denote) (ρ : Env Γ) :
    (lowerPrefixOpC ℓ Pt MP w hw0 (wk1Comp c)).eval (.cons x ρ) =
    (lowerPrefixOpC ℓ Pt MP w hw0 c).eval (.cons x .nil) := by
  rw [wk1Comp, renComp_eq_renameM, lowerPrefixOpC, reSampC_renameM, liftC_renameM,
    Comp.renameM_eval (ρ₁ := .cons x .nil) _ (fun ⦃_⦄ v => by cases v with | zero => rfl | succ v' => cases v')]
  rfl

private theorem haltedPrefixSubs_extSmStepC_eval [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (c : WrapCtx Pt) {b' : QueryBudget} {qStart' : ℕ}
    {Γ : List (Ty (atomicSig c.ℓ Pt))} {kE : Expr (KO c.ℓ c.MP) Γ .nat}
    {drvE : Expr (KO c.ℓ c.MP) Γ c.subs.drvTy} {qE : Expr (KO c.ℓ c.MP) Γ (smQT (ℓ := c.ℓ) (Pt := Pt))}
    {ρ : Env Γ} (hqK : qFree (modelRawTbl c.ℓ Pt (SessG c.ℓ) c.MP) kE = true)
    (hqD : qFree (modelRawTbl c.ℓ Pt (SessG c.ℓ) c.MP) drvE = true)
    (hqQ : qFree (modelRawTbl c.ℓ Pt (SessG c.ℓ) c.MP) qE = true) :
    (lowerPrefixOpC c.ℓ Pt c.MP c.w c.hw0 (c.subs.extSmStepC b' qStart' kE drvE qE)).eval ρ =
    (lowerPrefixOpC c.ℓ Pt c.MP c.w c.hw0
      (extBodyC c.S c.ℓ c.MP (min qStart' (min b'.q_total c.S.N_send_tot)) b'.q_total)).eval
      (.cons (kE.eval ρ, (drvE.eval ρ, qE.eval ρ)) .nil) := by
  have hqP : qFree (modelRawTbl c.ℓ Pt (SessG c.ℓ) c.MP) (.pair kE (.pair drvE qE)) = true := by
    dsimp only [qFree]; rw [hqK, hqD, hqQ]; rfl
  change (lowerPrefixOpC c.ℓ Pt c.MP c.w c.hw0
    (.bind (.ret (.pair kE (.pair drvE qE)))
      (wk1Comp (extBodyC c.S c.ℓ c.MP (min qStart' (min b'.q_total c.S.N_send_tot)) b'.q_total)))).eval ρ = _
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ hqP]
  dsimp only [Comp.eval, Expr.eval]; rw [pure_bind]
  exact wk1Comp_lowerPrefixOpC_eval c.MP c.hw0 _ _ _

section BitPt2
variable [BitCodec Pt]

private theorem lowerPrefixOpC_ite_eqN_eval {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    {a b : Expr (KO ℓ MP) Γ .nat} {cT cF : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ τ}
    {ρ : Env Γ} (hqA : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) a = true)
    (hqB : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) b = true) :
    (lowerPrefixOpC ℓ Pt MP w hw0 (Comp.ite (.eqN a b) cT cF)).eval ρ =
    if a.eval ρ = b.eval ρ then (lowerPrefixOpC ℓ Pt MP w hw0 cT).eval ρ
    else (lowerPrefixOpC ℓ Pt MP w hw0 cF).eval ρ := by
  have hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (Expr.eqN a b) = true := by
    dsimp only [qFree]; rw [hqA, hqB]; rfl
  rw [lowerPrefixOpC_ite_of_qFree _ _ _ _ _ _ _ _ hq]; dsimp only [Comp.eval, Expr.eval]
  split_ifs <;> simp_all

private theorem lowerPrefixOpC_caseSum_v1_eval {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {σ Q1 Q2 τ : Ty (atomicSig ℓ Pt)}
    (cL : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (Q1 :: σ :: (.sum Q1 Q2) :: []) τ)
    (cR : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (Q2 :: σ :: (.sum Q1 Q2) :: []) τ)
    (s : σ.denote) (qv : (Ty.sum Q1 Q2).denote) :
    (lowerPrefixOpC ℓ Pt MP w hw0 (Comp.caseSum Expr.v1 cL cR)).eval (.cons s (.cons qv .nil)) =
    match qv with
    | .inl x => (lowerPrefixOpC ℓ Pt MP w hw0 cL).eval (.cons x (.cons s (.cons qv .nil)))
    | .inr y => (lowerPrefixOpC ℓ Pt MP w hw0 cR).eval (.cons y (.cons s (.cons qv .nil))) := by
  rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]; cases qv <;> rfl

private theorem lowerPrefixOpC_caseSum_v0_eval {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Q1 Q2 τ : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (cL : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (Q1 :: (.sum Q1 Q2) :: Γ) τ)
    (cR : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (Q2 :: (.sum Q1 Q2) :: Γ) τ)
    (x : (Ty.sum Q1 Q2).denote) (ρ : Env Γ) :
    (lowerPrefixOpC ℓ Pt MP w hw0 (Comp.caseSum Expr.v0 cL cR)).eval (.cons x ρ) =
    match x with
    | .inl a => (lowerPrefixOpC ℓ Pt MP w hw0 cL).eval (.cons a (.cons x ρ))
    | .inr b => (lowerPrefixOpC ℓ Pt MP w hw0 cR).eval (.cons b (.cons x ρ)) := by
  rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]; cases x <;> rfl

private theorem lowerPrefixOpC_caseSum_v1_wireEval {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {σ Q1 Q2 τ : Ty (atomicSig ℓ Pt)}
    (cL : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (Q1 :: σ :: (.sum Q1 Q2) :: []) τ)
    (cR : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (Q2 :: σ :: (.sum Q1 Q2) :: []) τ)
    (s : σ.denote) (qv : (Ty.sum Q1 Q2).denote) :
    wireEval (lowerPrefixOpC ℓ Pt MP w hw0 (Comp.caseSum Expr.v1 cL cR)) (.cons s (.cons qv .nil)) =
    match qv with
    | .inl x => wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cL) (.cons x (.cons s (.cons qv .nil)))
    | .inr y => wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cR) (.cons y (.cons s (.cons qv .nil))) := by
  rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]; cases qv <;> rfl

private theorem lowerPrefixOpC_caseSum_v0_wireEval {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Q1 Q2 τ : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (cL : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (Q1 :: (.sum Q1 Q2) :: Γ) τ)
    (cR : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (Q2 :: (.sum Q1 Q2) :: Γ) τ)
    (x : (Ty.sum Q1 Q2).denote) (ρ : Env Γ) :
    wireEval (lowerPrefixOpC ℓ Pt MP w hw0 (Comp.caseSum Expr.v0 cL cR)) (.cons x ρ) =
    match x with
    | .inl a => wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cL) (.cons a (.cons x ρ))
    | .inr b => wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cR) (.cons b (.cons x ρ)) := by
  rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]; cases x <;> rfl

end BitPt2

section FullPt5
variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

private theorem promoteSlotKC_nInst_inGsupp_inl (c : WrapCtx Pt) {Γ : List (Ty (atomicSig c.ℓ Pt))}
    (A : AnsPred (prefixOpIface c.ℓ Pt c.MP c.w c.hw0))
    (idxOptE : Expr (KO c.ℓ c.MP) Γ (.opt .nat)) (σE0 : Expr (KO c.ℓ c.MP) Γ (drvTy c.S c.ℓ Pt))
    (hqi : qFree (modelRawTbl c.ℓ Pt (SessG c.ℓ) c.MP) idxOptE = true)
    (hqσ : qFree (modelRawTbl c.ℓ Pt (SessG c.ℓ) c.MP) σE0 = true) (ρ : Env Γ)
    (vProm0 : (Ty.sum (.prod (.opt .nat) (drvTy c.S c.ℓ Pt))
      (.prod (prefixCtxT (ℓ := c.ℓ) (Pt := Pt)) (.prod (.opt .nat) (drvTy c.S c.ℓ Pt)))).denote)
    (hvProm0 : InGsupp (prefixOpIface c.ℓ Pt c.MP c.w c.hw0) A
      (wireEval (lowerPrefixOpC c.ℓ Pt c.MP c.w c.hw0
        (.bind (.ret (.pair (.nat c.nInst) (.pair idxOptE σE0)))
          (.ite (.lt (.fst .v0) (.nat c.nInst))
            (promoteSlotKHaltedC c.nInst (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
            (.ret (.inl (.pair (.fst (.snd .v0)) (.snd (.snd .v0)))))))) ρ) vProm0) :
    ∃ p0, vProm0 = .inl p0 := by
  have hqPair : qFree (modelRawTbl c.ℓ Pt (SessG c.ℓ) c.MP)
      (Expr.pair (.nat c.nInst) (.pair idxOptE σE0)) = true := by
    dsimp only [qFree]; rw [hqi, hqσ]; rfl
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ hqPair,
    lowerPrefixOpC_ite_of_qFree _ _ _ _ _ _ _ _ rfl, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl] at hvProm0
  dsimp only [wireEval] at hvProm0
  exact hvProm0.bind_elim fun p0 hp0 hp2' => by
    have hp0Eq := hp0.pure_eq; subst hp0Eq
    have hCond : (Expr.lt (.fst .v0) (.nat c.nInst) :
        Expr (KO c.ℓ c.MP) (Ty.prod .nat (.prod (.opt .nat) (drvTy c.S c.ℓ Pt)) :: _) .bool).eval
        (.cons ((Expr.pair (.nat c.nInst) (.pair idxOptE σE0)).eval ρ) ρ) = decide (c.nInst < c.nInst) := rfl
    rw [hCond, decide_eq_false (Nat.lt_irrefl c.nInst)] at hp2'
    simp only [Bool.false_eq_true, ↓reduceIte] at hp2'
    exact ⟨(idxOptE.eval ρ, σE0.eval ρ), hp2'.pure_eq⟩

private theorem haltedStepLocalSmC_corr_k_none (c : WrapCtx Pt)
    (A : AnsPred (prefixOpIface c.ℓ Pt c.MP c.w c.hw0))
    (s₁ : (PrefixExecSigmaTy c.S c.ℓ Pt).denote) (hLen1 : prefixInstsLen s₁ ≤ c.k)
    (party : Party) (rSm : (smRT GhostStT).denote)
    (s'' : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
    (hM' : InGsupp (prefixOpIface c.ℓ Pt c.MP c.w c.hw0) A
      (wireEval (lowerPrefixOpC c.ℓ Pt c.MP c.w c.hw0
        (haltedStepLocalSmGenC (stOps c.ℓ c.MP) (e2eSessionTargetIface c.ℓ Pt) rfl
          c.b_on c.qStart c.qInst c.qep .v1 (.fst .v0) (.snd .v0)))
        (.cons (c.k, smQenc (St := GhostState Bytes) (.inr party))
          (.cons s₁ (.cons (t := c.Cd.Q) (Sum.inr (c.k, smQenc (St := GhostState Bytes) (.inr party))) .nil))))
      ((rSm, s'') : (Ty.prod (smRT GhostStT) (PrefixExecSigmaTy c.S c.ℓ Pt)).denote)) :
    rSm.2.2 = none := by
  dsimp only [haltedStepLocalSmGenC] at hM'
  let ΓTop : List (Ty (atomicSig c.ℓ Pt)) :=
    [Ty.prod (PrefixExecSigmaTy c.S c.ℓ Pt) (.prod .nat (smQT (ℓ := c.ℓ) (Pt := Pt))),
     Ty.prod .nat (smQT (ℓ := c.ℓ) (Pt := Pt)), PrefixExecSigmaTy c.S c.ℓ Pt, c.Cd.Q]
  have hQPrep : qFree (modelRawTbl c.ℓ Pt (SessG c.ℓ) c.MP)
      ((stOps c.ℓ c.MP).appLiftE (Γ := ΓTop)
        (prepLocalSmE2EE (S := c.S) (ℓ := c.ℓ) (P := c.MP.P) (C := c.MP.sp.C) (K := c.MP.sp.K)
          (decT := c.MP.sp.decT) (encT := c.MP.sp.encT)
          (min c.qStart (min c.b_on.q_total c.S.N_send_tot)) c.b_on.q_total c.b_on.q_total)
        (.pair (.fst (.fst Expr.v0)) (.snd Expr.v0))) = true :=
    qFree_of_isPure_loc (SessG c.ℓ) _
      (isPure_appLiftE_loc _ _ (isInl_prepLocalSmE2EE_loc _ c.b_on.q_total c.b_on.q_total)
        (by simp [ExprOps, Expr.v0]))
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl,
    lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ hQPrep] at hM'
  dsimp only [wireEval, Expr.eval, Expr.v0, Expr.v1] at hM'
  exact hM'.bind_elim fun p0 hp0 hM2 => by
    have hp0Eq := hp0.pure_eq; rw [env_get_succ, env_get_zero, env_get_zero] at hp0Eq; subst hp0Eq
    exact hM2.bind_elim fun p1 hp1 hM3 => by
      have hp1Eq := hp1.pure_eq
      have happ := appLiftE_prepLocalSm_ge c.S c.ℓ c.MP (min c.qStart (min c.b_on.q_total c.S.N_send_tot))
        c.b_on.q_total c.k s₁ hLen1 (.inr party)
        (.cons (t := Ty.prod .nat (smQT (ℓ := c.ℓ) (Pt := Pt))) (c.k, smQenc (St := GhostState Bytes) (.inr party))
          (.cons s₁ (.cons (t := c.Cd.Q) (Sum.inr (c.k, smQenc (St := GhostState Bytes) (.inr party))) .nil)))
      rw [happ] at hp1Eq
      subst hp1Eq
      rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl] at hM3
      dsimp only [wireEval, Expr.eval, env_get_zero] at hM3
      rw [lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl] at hM3
      dsimp only [wireEval, Expr.eval, env_get_zero] at hM3
      cases hM3.pure_eq; rfl

/-- When `nInst ≤ k`, `c.Rp.handlePre` NEVER pauses (`z = .inr _` is unreachable in `gsupp`). -/
private theorem WrapCtx.r_handlePre_noPause_of_ge (c : WrapCtx Pt) (hk_ge : c.nInst ≤ c.k)
    (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote) (gq : (BhG c.S c.ℓ).Domain)
    (ch : (prefixCtxT (ℓ := c.ℓ) (Pt := Pt)).denote) (pv : (Ty.nat.opt (S := atomicSig c.ℓ Pt)).denote)
    (s' : (PrefixExecSigmaTy c.S c.ℓ Pt).denote) :
    Sum.inr (ch, pv, s') ∉ gsupp c.iface c.qcs.A
      (wireEval c.Rp.handlePre (.cons s (.cons (c.CdSat.qenc gq) .nil))) :=
  hndlPrefixRedGuarded_handlePre_InGsupp c (c.CdSat.qenc gq)
    (fun _ _ _ z => match z with | .inl _ => True | .inr _ => False) (fun _ => trivial)
    (fun s₁ z hM' => by
      rcases z with _ | ⟨ch', pv', s''⟩
      · trivial
      dsimp only [prefixHandlePreHalted] at hM'
      rcases gq with (kq | ctl) | ⟨i, sq⟩
      · rw [show c.CdSat.qenc (.inl (.inl kq)) = .inl (.inl (keyIndQenc kq)) by rw [e2eTargetGameCodecSat_qenc_inl],
          lowerPrefixOpC_caseSum_v1_wireEval] at hM'
        dsimp only at hM'; rw [lowerPrefixOpC_caseSum_v0_wireEval] at hM'
        dsimp only at hM'; rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl] at hM'
        dsimp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hM'
        exact hM'.bind_elim fun _ _ h' => by cases h'.pure_eq
      · cases ctl with | startDR sid =>
        rw [show c.CdSat.qenc (.inl (.inr (.startDR sid))) = .inl (.inr (sidV sid)) by
            rw [e2eTargetGameCodecSat_qenc_inl]; rfl,
          lowerPrefixOpC_caseSum_v1_wireEval] at hM'
        dsimp only at hM'; rw [lowerPrefixOpC_caseSum_v0_wireEval] at hM'
        dsimp only at hM'; rw [lowerPrefixOpC_bind, lowerPrefixOpC_bind] at hM'
        dsimp only [wireEval] at hM'
        exact hM'.bind_elim fun _ _ hM2 => hM2.bind_elim fun p2 hp2 hEq => by
          rw [Nat.min_eq_right hk_ge, haltedPrefixSubs_promoteSlotKC_eq] at hp2
          obtain ⟨p0, rfl⟩ := promoteSlotKC_nInst_inGsupp_inl c (AnsPred.inl c.qcs.A)
            (.fst .v0) (.fst (.snd .v0)) rfl rfl _ p2 hp2
          rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl] at hEq
          dsimp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hEq
          rw [lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl] at hEq
          dsimp only [wireEval, Expr.eval] at hEq; cases hEq.pure_eq
      · rw [e2eTargetGameCodecSat_qenc_inr, lowerPrefixOpC_caseSum_v1_wireEval] at hM'
        dsimp only at hM'; rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl] at hM'
        dsimp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hM'
        exact hM'.bind_elim fun _ _ h' => by cases h'.pure_eq)
    s (Sum.inr (ch, pv, s'))

private theorem wireEval_bind_loc {S₀ : ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀} {ι : Type} {W : OracleSpec ι}
    {I : Iface S₀ W} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (c₁ : Comp O I Γ a) (c₂ : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    wireEval (.bind c₁ c₂) ρ = (wireEval c₁ ρ >>= fun x => wireEval c₂ (.cons x ρ)) := rfl

private theorem wireEval_ret_loc {S₀ : ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀} {ι : Type} {W : OracleSpec ι}
    {I : Iface S₀ W} {Γ : List (Ty S₀)} {a : Ty S₀}
    (e : Expr O Γ a) (ρ : Env Γ) :
    wireEval (I := I) (.ret e) ρ = pure (e.eval ρ) := rfl

section
attribute [local irreducible] wireEval gsupp

/-- Stage-1 helper: if `corr c.k = false` before `gq`, and `c.Rp.handlePre` answered `.inl (r, s')`
while `s.1.2.2.2.1.length ≤ c.k`, then `corr c.k` remains `false` after `gq`. -/
private theorem WrapCtx.r_handlePre_corr_k_none (c : WrapCtx Pt) (hkLt : c.k < c.nInst)
    (hwInst : c.nInst + 1 ≤ 2 ^ (c.w - 2)) (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
    (hLen : prefixInstsLen s ≤ c.k) (gq : (BhG c.S c.ℓ).Domain)
    (party : Party) (hgq : gq = .inr ⟨c.k, .inr party⟩)
    (r : c.CdSat.R.denote) (s' : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
    (hMem : Sum.inl (r, s') ∈ gsupp c.iface c.qcs.A
      (wireEval c.Rp.handlePre (.cons s (.cons (c.CdSat.qenc gq) .nil)))) :
    c.CdSat.rdec (.inr ⟨c.k, .inr party⟩) r = none := by
  subst hgq
  let gq0 : (BhG c.S c.ℓ).Domain := .inr ⟨c.k, .inr party⟩
  exact hndlPrefixRedGuarded_handlePre_InGsupp c (c.CdSat.qenc gq0)
    (fun σ _ s₁ z =>
      (∃ hσ' : σ = PrefixExecSigmaTy c.S c.ℓ Pt, prefixInstsLen (hσ' ▸ s₁ : (PrefixExecSigmaTy c.S c.ℓ Pt).denote) ≤ c.k) →
      match z with | .inl (r', _) => c.CdSat.rdec gq0 r' = none | .inr _ => True)
    (fun _ _ => rfl)
    (fun s₁ z hM' ⟨hσ', hLen1⟩ => by
      rcases z with ⟨r', s''⟩ | _
      · have hMinK : min c.k (2 ^ (c.w - 2)) = c.k := Nat.min_eq_left (by omega)
        dsimp only [gq0, prefixHandlePreHalted] at hM' ⊢
        rw [e2eTargetGameCodecSat_qenc_inr, hMinK, lowerPrefixOpC_caseSum_v1_wireEval] at hM'
        dsimp only at hM'
        rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl] at hM'
        rw [wireEval_bind_loc] at hM'
        simp only [wireEval_ret_loc] at hM'
        dsimp only [Expr.eval, Expr.v0, env_get_zero] at hM'
        exact hM'.bind_pure_inl_pair_inr_elim fun rSm hSm hrEq => by
          subst hrEq
          have hσ_eq : hσ' = rfl := Subsingleton.elim _ _; subst hσ_eq
          change rSm.2.2.map id = none
          rw [haltedStepLocalSmC_corr_k_none c _ s₁ hLen1 party rSm s'' hSm]; rfl
      · trivial)
    s (Sum.inl (r, s')) hMem ⟨rfl, hLen⟩

end

private theorem WrapCtx.hkCorrNext_of_pre_gsupp (c : WrapCtx Pt) (hkLt : c.k < c.nInst)
    (hwInst : c.nInst + 1 ≤ 2 ^ (c.w - 2)) (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
    (hLenS : prefixInstsLen s ≤ c.k) (gq : (BhG c.S c.ℓ).Domain) (corr : ℕ → Bool)
    (hk_corr : corr c.k = false) (respBits : List Bool) (r : c.CdSat.R.denote)
    (s' : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
    (hDec : c.ws.game.decR gq respBits = c.CdSat.rdec gq r)
    (hvG : Sum.inl (r, s') ∈ gsupp c.iface c.qcs.A
      (wireEval c.Rp.handlePre (.cons s (.cons (c.CdSat.qenc gq) .nil)))) :
    (targetCorrNext corr gq (c.ws.game.decR gq respBits)) c.k = false := by
  cases hgq : gq with
  | inl _ => exact hk_corr
  | inr p =>
      rcases p with ⟨i, sq⟩
      cases sq with
      | inl _ => exact hk_corr
      | inr party =>
          by_cases hik : i = c.k
          · have hNone := c.r_handlePre_corr_k_none hkLt hwInst s hLenS gq party (by rw [hgq, hik]) r s' hvG
            subst hgq; subst hik; rw [hDec, hNone]; exact hk_corr
          · subst hgq
            cases c.ws.game.decR (.inr ⟨i, .inr party⟩) respBits with
            | none => exact hk_corr
            | some _ => dsimp only [targetCorrNext]; rw [Function.update_of_ne (Ne.symm hik)]; exact hk_corr

end FullPt5

section BitPt3
variable [BitCodec Pt]

private theorem hNoSessImpl_helper {ℓ : ℕ} {α : Type} {m : OracleComp (unifSpec + MpSess ℓ Pt) α}
    (hm0 : m.IsQueryBoundP (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) 0) :
    (simulateQ (resHon ℓ) m).IsQueryBoundP isNonCorrSessDomain 0 ∧
    (simulateQ (resHon ℓ) m).IsQueryBoundP (isCorrSessDomain (P := MPrimSessHonestBoth ℓ)) 0 := by
  have hSess0 : (simulateQ (resHon ℓ) m).IsQueryBoundP isSessDomain 0 :=
    isQueryBoundP_simulateQ_restrictAnsPred_gen _ isSessDomain
      (fun _ => by simp [isSessDomain, modelCls])
      (fun q => by rcases q with _ | _ <;> simp [isSessDomain, modelCls]) hm0
  exact ⟨isQueryBoundP_mono_pred hSess0 (fun q hq => by
      rcases q with _ | (_ | (_ | _)) <;> simp [isNonCorrSessDomain, isSessDomain] at hq ⊢) le_rfl,
    isQueryBoundP_mono_pred hSess0 (fun q hq => by
      rcases q with _ | (_ | (_ | _)) <;> simp [isCorrSessDomain, isSessDomain] at hq ⊢) le_rfl⟩

private theorem lowerPrefixOpC_sessQuery_var0_eval {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} (g : (e2eSessionTargetIface ℓ Pt).Tag)
    (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote) (ρ : Env Γ) :
    (lowerPrefixOpC ℓ Pt MP w hw0 (.query g (.var .zero))).eval (.cons x ρ) =
    liftM (OracleSpec.query (spec := unifSpec + MpSess ℓ Pt)
      ((modelE ℓ Pt (SessG ℓ)).emb ((e2eSessionTargetIface ℓ Pt).enc g x))) >>=
      fun r => pure ((e2eSessionTargetIface ℓ Pt).dec g x
        ((modelE ℓ Pt (SessG ℓ)).cast ((e2eSessionTargetIface ℓ Pt).enc g x) r)) := by
  simp only [lowerPrefixOpC, reSampC, liftC, qFree, ↓reduceIte, Comp.eval, Expr.eval, withOpQ, reSampI]; rfl

private theorem lowerPrefixOpC_queryBind_noCorr {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ' : List (Ty (atomicSig ℓ Pt))} {τ' : Ty (atomicSig ℓ Pt)} (g : (e2eSessionTargetIface ℓ Pt).Tag)
    (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote) (ρ' : Env Γ')
    (hx : ¬ isCorrSessDomain (P := MPrimSessHonestBoth (Pt := Pt) ℓ)
      ((modelE ℓ Pt (SessG ℓ)).emb ((e2eSessionTargetIface ℓ Pt).enc g x)))
    (eRet : Expr (KO ℓ MP) ((e2eSessionTargetIface ℓ Pt).cod g :: (e2eSessionTargetIface ℓ Pt).dom g :: Γ') τ')
    (hqR : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) eRet = true) :
    (simulateQ (resHon ℓ) ((lowerPrefixOpC ℓ Pt MP w hw0 (.bind (.query g (.var .zero)) (.ret eRet))).eval
      (.cons x ρ'))).IsQueryBoundP (isCorrSessDomain (P := MPrimSessHonestBoth (Pt := Pt) ℓ)) 0 := by
  let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
  rw [lowerPrefixOpC_bind]; simp only [Comp.eval, simulateQ_bind]
  refine (isQueryBoundP_bind (n := 0) (m := 0) ?_ fun a _ => ?_).mono (by omega)
  · rw [lowerPrefixOpC_sessQuery_var0_eval MP hw0 g x ρ', simulateQ_bind]
    refine (isQueryBoundP_bind (n := 0) (m := 0) ?_ (fun _ _ => by
      rw [simulateQ_pure]; exact OracleComp.isQueryBoundP_pure (isCorrSessDomain (P := P_hon)) _ 0)).mono (by omega)
    rcases hq : (modelE ℓ Pt (SessG ℓ)).emb ((e2eSessionTargetIface ℓ Pt).enc g x) with u | q'
    · rw [hq] at hx
      change OracleComp.IsQueryBoundP ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MpSess ℓ Pt) P_hon) (.inl u)) :
        OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) P_hon) _) >>= pure) (isCorrSessDomain (P := P_hon)) 0
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl hx, fun u => OracleComp.isQueryBoundP_pure (spec := unifSpec + specAnsPred (MpSess ℓ Pt) P_hon) (isCorrSessDomain (P := P_hon)) u 0⟩
    · rw [hq] at hx
      change OracleComp.IsQueryBoundP (Subtype.val <$>
        (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MpSess ℓ Pt) P_hon) (.inr q')) :
          OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) P_hon) _)) (isCorrSessDomain (P := P_hon)) 0
      rw [HndlPrefixFsGuardExec.isQueryBoundP_map_iff]
      change OracleComp.IsQueryBoundP ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MpSess ℓ Pt) P_hon) (.inr q')) :
        OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) P_hon) _) >>= pure) (isCorrSessDomain (P := P_hon)) 0
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl hx, fun u => OracleComp.isQueryBoundP_pure (spec := unifSpec + specAnsPred (MpSess ℓ Pt) P_hon) (isCorrSessDomain (P := P_hon)) u 0⟩
  · rw [lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ hqR]
    simp only [Comp.eval, simulateQ_pure]; exact OracleComp.isQueryBoundP_pure _ _ 0

private theorem simulateQ_lowerPrefixOpC_crQuery_var0 {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt)
    (hw0 : 0 < w) {Γ : List (Ty (atomicSig ℓ Pt))} (x : Bool) (ρ : Env Γ) :
    simulateQ (resHon ℓ) ((lowerPrefixOpC ℓ Pt MP w hw0 (.query E2ESessionTag.cr (.var .zero))).eval (.cons x ρ)) =
    Subtype.val <$> liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MpSess ℓ Pt) (MPrimSessHonestBoth ℓ))
      (.inr (.inr (.inr (boolToParty x))))) := by
  rw [lowerPrefixOpC_sessQuery_var0_eval MP hw0 E2ESessionTag.cr x ρ, simulateQ_bind]
  simp only [simulateQ_pure]
  change ((Subtype.val <$> (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MpSess ℓ Pt) (MPrimSessHonestBoth ℓ))
    (.inr (.inr (.inr (boolToParty x))))) : OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) (MPrimSessHonestBoth ℓ)) _)) >>= pure) = _
  rw [bind_pure]

end BitPt3

private theorem unliftVal_smQenc_eq [Zero Pt] {ℓ : ℕ}
    (sq : (SmSpec ℓ).Domain) :
    unliftVal (Pt := Pt) (t := e2eSmQT ℓ) (smQenc (St := GhostState Bytes) sq) =
    smQencC (St := GhostState Bytes) sq := by
  rcases sq with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;>
    simp [smQenc, smQencC, CryptoVerification.E2E.Costed.smQenc, unliftVal]

section ZeroBitPt
variable [Zero Pt] [BitCodec Pt]

/-- Shared preamble for `extSmStepC` closure proofs: peels the 4 outer guards and reduces the
`filterSmQueryE` dispatch onto `forwardExtSmC` + commit. -/
private theorem extSmStepC_closed_of_filter (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) (nInst qTot k' : ℕ) (drvV : (liftTy (Pt := Pt) (e2eDrvTy S ℓ)).denote)
    (sq : (SmSpec ℓ).Domain)
    (Φ : OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) (MPrimSessHonestBoth ℓ))
      (liftTy (Pt := Pt) (.prod (e2eSmRT ℓ) (e2eDrvTy S ℓ))).denote → Prop)
    (hBind0 : ∀ {β : Type} (m₀ : OracleComp (unifSpec + specAnsPred (MpSess ℓ Pt) (MPrimSessHonestBoth ℓ)) β) k,
      m₀.IsQueryBoundP isSessDomain 0 → (∀ x, Φ (k x)) → Φ (m₀ >>= k))
    (hRetNone : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} (e2 : Expr (KO ℓ MP) Γ' _) (ρ' : Env Γ'),
      Φ (simulateQ (resHon ℓ) ((lowerPrefixOpC ℓ Pt MP w hw0 (.ret (.pair (.pair .none (.pair .none .none)) e2))).eval ρ')))
    (hSome :
      let argV : (liftTy (Pt := Pt) (extArgTy S ℓ)).denote := (k', (drvV, smQenc (St := GhostState Bytes) sq))
      let ΓF : List (Ty (E2ESig ℓ)) :=
        [e2eMetaTy S ℓ, e2eInstTy S ℓ, extArgTy S ℓ, extArgTy S ℓ]
      ∀ (dVal : (liftTy (Pt := Pt) (e2eInstTy S ℓ)).denote)
        (imVal : (liftTy (Pt := Pt) (e2eMetaTy S ℓ)).denote) (sqE' : (e2eSmQT ℓ).denote),
        let ρE : Env ΓF := .cons (unliftVal (Pt := Pt) imVal)
          (.cons (unliftVal (Pt := Pt) dVal) (.cons (unliftVal (Pt := Pt) argV) (.cons (unliftVal (Pt := Pt) argV) .nil)))
        (filterSmQueryE (S := S) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT)
          (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero)))))).eval ρE = some sqE' →
        (Expr.snd (.snd (.var (.succ (.succ .zero)))) : Expr (e2eOpsMP ℓ MP) ΓF (e2eSmQT ℓ)).eval ρE =
          smQencC (St := GhostState Bytes) sq →
        let sq' := liftVal (Pt := Pt) (t := e2eSmQT ℓ) sqE'
        ∀ (eCommit : Expr (KO ℓ MP) (liftTy (Pt := Pt) (e2eSmRT ℓ) :: liftTy (Pt := Pt) (e2eSmQT ℓ) :: ΓF.map (liftTy (Pt := Pt)))
            (liftTy (Pt := Pt) (e2eDrvTy S ℓ))),
          Φ (simulateQ (resHon ℓ)
            ((lowerPrefixOpC ℓ Pt MP w hw0
              (liftSessionComp (Pt := Pt) (forwardExtSmC (ℓ := ℓ) (Pt := Pt)
                (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
                (Γ := e2eSmQT ℓ :: ΓF) (.var .zero)))).eval
              (.cons sq' (.cons imVal (.cons dVal (.cons argV (.cons argV .nil))))) >>= fun r =>
            (lowerPrefixOpC ℓ Pt MP w hw0 (.ret (.pair (.var .zero) eCommit))).eval
              (.cons r (.cons sq' (.cons imVal (.cons dVal (.cons argV (.cons argV .nil))))))))) :
    let argV : (liftTy (Pt := Pt) (extArgTy S ℓ)).denote := (k', (drvV, smQenc (St := GhostState Bytes) sq))
    Φ (simulateQ (resHon ℓ) ((lowerPrefixOpC ℓ Pt MP w hw0 (extBodyC S ℓ MP nInst qTot)).eval (.cons argV .nil))) := by
  intro argV
  dsimp only [extBodyC, extSmStepC, letV, caseOptV, bindV, liftSessionComp]
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl]
  dsimp only [Comp.eval, liftE2EExpr, liftVar, Expr.eval, Expr.v0, env_get_zero,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk]
  rw [pure_bind]
  refine lowerPrefixOpC_ite_closed MP hw0 Φ hBind0 _ _ _ _ (hRetNone _ _) ?_
  refine lowerPrefixOpC_caseOpt_closed MP hw0 Φ hBind0 _ _ _ _ (hRetNone _ _) fun dVal => ?_
  refine lowerPrefixOpC_caseOpt_closed MP hw0 Φ hBind0 _ _ _ _ (hRetNone _ _) fun imVal => ?_
  refine lowerPrefixOpC_ite_closed MP hw0 Φ hBind0 _ _ _ _ (hRetNone _ _) ?_
  let ΓF : List (Ty (E2ESig ℓ)) :=
    [e2eMetaTy S ℓ, e2eInstTy S ℓ, extArgTy S ℓ, extArgTy S ℓ]
  have hQFilt : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (liftE2EExpr (Pt := Pt) (Γ := ΓF) (filterSmQueryE (S := S) (Pt := Pt)
        (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero))))))) = true :=
    qFree_of_isPure_loc (SessG ℓ) _
      (isPure_liftE2E _ (exprOps_isInl_filterSmQueryE_loc (Γ := ΓF)
        (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero)))))
        (by dsimp [ExprOps]) (by dsimp [ExprOps]) (by dsimp [ExprOps])))
  rw [lowerPrefixOpC_caseOpt_of_qFree _ _ _ _ _ _ _ _ hQFilt]
  dsimp only [Comp.eval]
  have hArgEta : (argV.1, argV.2.1, argV.2.2) = argV := rfl
  rw [hArgEta]
  let ρE : Env ΓF := .cons (unliftVal (Pt := Pt) imVal)
    (.cons (unliftVal (Pt := Pt) dVal) (.cons (unliftVal (Pt := Pt) argV) (.cons (unliftVal (Pt := Pt) argV) .nil)))
  have hLiftρ : liftEnv (Pt := Pt) ρE = .cons imVal (.cons dVal (.cons argV (.cons argV .nil))) := by
    simp only [ρE, liftEnv, liftVal_unliftVal]
  have hEvE := liftE2EExpr_eval (Pt := Pt)
    (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
    (filterSmQueryE (S := S) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT)
      (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero)))))) ρE
  rw [hLiftρ] at hEvE
  cases hF : (filterSmQueryE (S := S) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT)
      (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero)))))).eval ρE with
  | none => rw [hEvE, hF]; exact hRetNone _ _
  | some sqE' =>
      rw [hEvE, hF, lowerPrefixOpC_bind]
      have hSqE : (Expr.snd (.snd (.var (.succ (.succ .zero)))) : Expr (e2eOpsMP ℓ MP) ΓF (e2eSmQT ℓ)).eval ρE =
          smQencC (St := GhostState Bytes) sq := by
        dsimp only [ρE, Expr.eval, env_get_zero, env_get_succ]
        rw [unliftVal_prod_snd, unliftVal_prod_snd]; exact unliftVal_smQenc_eq sq
      exact hSome dVal imVal sqE' hF hSqE _

private theorem extSmStepC_noCorr_eval (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) (nInst qTot k' : ℕ) (drvV : (liftTy (Pt := Pt) (e2eDrvTy S ℓ)).denote)
    (sqL : (((Party × Plain ℓ × Option (BitVec 512)) ⊕
        (Party × Plain ℓ × Plain ℓ × Option (BitVec 512))) ⊕
        (Party × Bytes)) ⊕ (Party × Bytes)) :
    let argV : (liftTy (Pt := Pt) (extArgTy S ℓ)).denote := (k', (drvV, smQenc (St := GhostState Bytes) (.inl sqL)))
    (simulateQ (resHon ℓ) ((lowerPrefixOpC ℓ Pt MP w hw0 (extBodyC S ℓ MP nInst qTot)).eval (.cons argV .nil))).IsQueryBoundP
      (isCorrSessDomain (P := MPrimSessHonestBoth ℓ)) 0 := by
  intro argV
  refine extSmStepC_closed_of_filter S ℓ MP w hw0 nInst qTot k' drvV (.inl sqL)
    (fun m => m.IsQueryBoundP (isCorrSessDomain (P := MPrimSessHonestBoth ℓ)) 0)
    (fun m₀ k hm0 hk => (isQueryBoundP_bind (isQueryBoundP_mono_pred hm0 (fun q hq => by
      rcases q with _ | (_ | (_ | _)) <;> simp [isCorrSessDomain, isSessDomain] at hq ⊢) le_rfl)
      (fun x _ => hk x)).mono (by omega))
    (fun _ ρ' => (hNoSessImpl_helper (liftE_noSessQ MP hw0 _ ρ')).2)
    (fun dVal imVal sqE' hF hSqE _ => ?_)
  rw [simulateQ_bind]
  refine (isQueryBoundP_bind (n := 0) (m := 0) ?_
    (fun _ _ => (hNoSessImpl_helper (liftE_noSessQ MP hw0 _ _)).2)).mono (by omega)
  dsimp only [forwardExtSmC, caseSumV, bindV, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk,
    liftSessionComp, castComp, castExpr, liftSessionTag, liftE2EExpr, liftVar]
  rcases sqE' with tr' | (ch' | (dl' | (ij' | cr')))
  · rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]; dsimp only [Comp.eval, Expr.eval, env_get_zero]
    exact lowerPrefixOpC_queryBind_noCorr MP hw0 E2ESessionTag.tr _ _
      (by simp [isCorrSessDomain, modelE, TEmbed.mid]) _ rfl
  · rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl, lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]
    dsimp only [Comp.eval, Expr.eval, env_get_zero]
    exact lowerPrefixOpC_queryBind_noCorr MP hw0 E2ESessionTag.ch _ _
      (by simp [isCorrSessDomain, modelE, TEmbed.mid]) _ rfl
  · repeat rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]
    dsimp only [Comp.eval, Expr.eval, env_get_zero]
    exact lowerPrefixOpC_queryBind_noCorr MP hw0 E2ESessionTag.dl _ _
      (by simp [isCorrSessDomain, modelE, TEmbed.mid]) _ rfl
  · repeat rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]
    dsimp only [Comp.eval, Expr.eval, env_get_zero]
    exact lowerPrefixOpC_queryBind_noCorr MP hw0 E2ESessionTag.ij _ _
      (by simp [isCorrSessDomain, modelE, TEmbed.mid]) _ rfl
  · exact False.elim (filterSmQueryE_eval_nonCorr (S := S)
      (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero))))) _ sqL hSqE cr' hF)

omit [Zero Pt] in
private theorem lowerPrefixOpC_ret_eval_loc
    (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (e : Expr (KO ℓ MP) Γ a) (ρ : Env Γ) :
    (lowerPrefixOpC ℓ Pt MP w hw0 (.ret e)).eval ρ =
      (liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0)) e).eval ρ := rfl

section
attribute [local irreducible] lowerPrefixOpC liftE simulateQ trackCorrFlag
  OracleComp.IsQueryBoundP restrictAnsPred

private theorem extSmStepC_corr_eval (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) (nInst qTot k' : ℕ) (initCorr : Bool)
    (drvV : (liftTy (Pt := Pt) (e2eDrvTy S ℓ)).denote) (party : Party) :
    let argV : (liftTy (Pt := Pt) (extArgTy S ℓ)).denote := (k', (drvV, smQenc (St := GhostState Bytes) (.inr party)))
    let mExt := simulateQ (resHon ℓ) ((lowerPrefixOpC ℓ Pt MP w hw0 (extBodyC S ℓ MP nInst qTot)).eval (.cons argV .nil))
    mExt.IsQueryBoundP isNonCorrSessDomain 0 ∧
    ∀ q ∈ support (trackCorrFlag (P := MPrimSessHonestBoth ℓ) initCorr mExt),
      q.2 = if q.1.1.2.2.isSome then true else initCorr := by
  intro argV mExt
  refine extSmStepC_closed_of_filter S ℓ MP w hw0 nInst qTot k' drvV (.inr party)
    (fun m => m.IsQueryBoundP isNonCorrSessDomain 0 ∧
      ∀ q ∈ support (trackCorrFlag (P := MPrimSessHonestBoth ℓ) initCorr m),
        q.2 = if q.1.1.2.2.isSome then true else initCorr)
    (fun m₀ k hm0 hk => by
      have hmNC : m₀.IsQueryBoundP isNonCorrSessDomain 0 := isQueryBoundP_mono_pred hm0 (fun q hq => by
        rcases q with _ | (_ | (_ | _)) <;> first | exact False.elim hq | trivial) le_rfl
      have hmCr : m₀.IsQueryBoundP (isCorrSessDomain (P := MPrimSessHonestBoth ℓ)) 0 :=
        isQueryBoundP_mono_pred hm0 (fun q hq => by
          rcases q with _ | (_ | (_ | _)) <;> first | exact False.elim hq | trivial) le_rfl
      refine ⟨(isQueryBoundP_bind (n := 0) (m := 0) hmNC (fun x _ => (hk x).1)).mono (by omega), fun q hq => ?_⟩
      rw [trackCorrFlag_bind, trackCorrFlag_eq_init_of_noCorr initCorr hmCr, bind_map_left, mem_support_bind_iff] at hq
      obtain ⟨x, _, hqx⟩ := hq; exact (hk x).2 q hqx)
    (fun e2 ρ' => by
      obtain ⟨hNC0, hCr0⟩ := hNoSessImpl_helper (liftE_noSessQ MP hw0 (.pair (.pair .none (.pair .none .none)) e2) ρ')
      rw [lowerPrefixOpC_ret_eval_loc]
      refine ⟨hNC0, fun q hq => ?_⟩
      rw [trackCorrFlag_eq_init_of_noCorr initCorr hCr0, support_map, Set.mem_image] at hq
      obtain ⟨r, hr, rfl⟩ := hq
      rw [liftE_pair_fst_of_qFree MP hw0 (.pair .none (.pair .none .none)) e2 rfl ρ' r
        (mem_support_of_mem_support_simulateQ _ _ hr)]; rfl)
    (fun dVal imVal sqE' hF hSqE eCommit => ?_)
  unfold filterSmQueryE at hF
  dsimp only [eLet, eCaseSum, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk, Expr.eval, env_get_zero, env_get_succ] at hF
  dsimp only [Expr.eval, env_get_zero, env_get_succ] at hSqE; rw [hSqE] at hF
  have hSqEq : sqE' = .inr (.inr (.inr (.inr (partyToBool party)))) := (Option.some.inj hF).symm
  subst hSqEq
  rw [simulateQ_bind]
  dsimp only [forwardExtSmC, caseSumV, bindV, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Ext.wk,
    liftSessionComp, castComp, castExpr, liftSessionTag, liftE2EExpr, liftVar, liftVal]
  rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl,
    lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl,
    lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl,
    lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]
  dsimp only [Comp.eval, Expr.eval, env_get_zero]
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl]
  dsimp only [Comp.eval, Expr.eval, env_get_zero]
  rw [simulateQ_bind]
  simp only [simulateQ_pure, bind_assoc, pure_bind]
  rw [simulateQ_lowerPrefixOpC_crQuery_var0 MP hw0 (partyToBool party), bind_map_left]
  refine ⟨?_, fun q hq => ?_⟩
  · rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp [isNonCorrSessDomain]), fun _ => ?_⟩
    rw [lowerPrefixOpC_ret_eval_loc]
    exact (hNoSessImpl_helper (liftE_noSessQ MP hw0 (.pair (.var .zero) _) _)).1
  · rw [trackCorrFlag_bind, trackCorrFlag_query_corr, bind_assoc, mem_support_bind_iff] at hq
    obtain ⟨a, _, hq2⟩ := hq
    rw [pure_bind] at hq2; dsimp only at hq2
    rw [lowerPrefixOpC_ret_eval_loc] at hq2
    rw [trackCorrFlag_eq_init_of_noCorr _ (hNoSessImpl_helper (liftE_noSessQ MP hw0 _ _)).2,
      support_map, Set.mem_image] at hq2
    obtain ⟨r, hr, rfl⟩ := hq2
    rw [liftE_pair_fst_of_qFree MP hw0 (.var .zero) _ rfl _ r (mem_support_of_mem_support_simulateQ _ _ hr)]; rfl

end

end ZeroBitPt

section FullPt6
variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]

section
attribute [local irreducible] wireEval gsupp
  Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.kiStepHaltedClampedC
  Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.localStartHaltedC
  Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.localStartHaltedClampedC
  Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC
  Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC
  Computational.Proofs.E2E.Dsl.StartAndExtSm.extSmStepC
  lowerPrefixOpC simulateQ trackCorrFlag OracleComp.IsQueryBoundP restrictAnsPred

private theorem WrapCtx.r_handlePost_fs_trackCorr_eqK (c : WrapCtx Pt)
    (s₀ : (drvHaltedTy c.subs).denote) (corr : ℕ → Bool)
    (sq : (SmSpec c.ℓ).Domain)
    (hCorrOk : targetCorrOk (S := c.S) corr (.inr ⟨c.k, sq⟩)) :
    let m := simulateQ (resHon c.ℓ) ((lowerPrefixOpC c.ℓ Pt c.MP c.w c.hw0
      (.bind (c.subs.extSmStepC c.b_on c.qStart (.nat c.k) (.fst .v1) (.snd .v0))
        (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))).eval
      ((.cons (c.k, smQenc sq) (.cons s₀ (.cons (Sum.inr (c.k, smQenc sq)) .nil)) :
        Env [Ty.prod .nat (smQT (ℓ := c.ℓ) (Pt := Pt)), drvHaltedTy c.subs, c.CdSat.Q])))
    (corr c.k = false ∨ m.IsQueryBoundP isNonCorrSessDomain 0) ∧
    ∀ p ∈ support (trackCorrFlag (P := MPrimSessHonestBoth c.ℓ) (corr c.k) m),
      p.2 = (targetCorrNext corr (.inr ⟨c.k, sq⟩) (c.CdSat.rdec (.inr ⟨c.k, sq⟩) p.1.1)) c.k := by
  let drvV : (liftTy (Pt := Pt) (e2eDrvTy c.S c.ℓ)).denote := s₀.1
  let postFn : (liftTy (Pt := Pt) (.prod (e2eSmRT c.ℓ) (e2eDrvTy c.S c.ℓ))).denote →
      (c.CdSat.R.prod (drvHaltedTy c.subs)).denote := fun x => (Sum.inr x.1, (x.2, s₀.2))
  let mExt := simulateQ (resHon c.ℓ) ((lowerPrefixOpC c.ℓ Pt c.MP c.w c.hw0
    (extBodyC c.S c.ℓ c.MP c.nInst c.b_on.q_total)).eval (.cons (c.k, (drvV, smQenc sq)) .nil))
  let ρPost : Env [Ty.prod .nat (smQT (ℓ := c.ℓ) (Pt := Pt)), drvHaltedTy c.subs, c.CdSat.Q] :=
    .cons (c.k, smQenc sq) (.cons s₀ (.cons (Sum.inr (c.k, smQenc sq)) .nil))
  have hSim : simulateQ (resHon c.ℓ) ((lowerPrefixOpC c.ℓ Pt c.MP c.w c.hw0
      (.bind (c.subs.extSmStepC c.b_on c.qStart (.nat c.k) (.fst .v1) (.snd .v0))
        (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))).eval ρPost) =
      postFn <$> mExt := by
    rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl]
    dsimp only [Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
    have hEq := haltedPrefixSubs_extSmStepC_eval c (b' := c.b_on) (qStart' := c.qStart)
      (kE := .nat c.k) (drvE := .fst .v1) (qE := .snd .v0) (ρ := ρPost) rfl rfl rfl
    dsimp only [ρPost, Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ] at hEq
    refine (congrArg (simulateQ (resHon c.ℓ))
      (congrArg (fun x => x >>= fun p => pure (postFn p)) hEq)).trans ?_
    rw [simulateQ_bind]; simp only [simulateQ_pure]; rw [map_eq_bind_pure_comp]; rfl
  let Φ (sq' : (SmSpec c.ℓ).Domain)
      (m : OracleComp (unifSpec + specAnsPred (MpSess c.ℓ Pt) c.P_hon) (c.CdSat.R.prod (drvHaltedTy c.subs)).denote) : Prop :=
    (corr c.k = false ∨ m.IsQueryBoundP isNonCorrSessDomain 0) ∧
    ∀ p ∈ support (trackCorrFlag (P := MPrimSessHonestBoth c.ℓ) (corr c.k) m),
      p.2 = (targetCorrNext corr (.inr ⟨c.k, sq'⟩) (c.CdSat.rdec (.inr ⟨c.k, sq'⟩) p.1.1)) c.k
  suffices h : Φ sq (postFn <$> mExt) from Eq.ndrec (motive := Φ sq) h hSim.symm
  have hPostNoCorr : ∀ (m : OracleComp (unifSpec + specAnsPred (MpSess c.ℓ Pt) c.P_hon)
      (liftTy (Pt := Pt) (.prod (e2eSmRT c.ℓ) (e2eDrvTy c.S c.ℓ))).denote)
      (sqL : _), targetCorrOk (S := c.S) corr (.inr ⟨c.k, .inl sqL⟩) →
      m.IsQueryBoundP (isCorrSessDomain (P := c.P_hon)) 0 → Φ (.inl sqL) (postFn <$> m) :=
    fun m sqL hOk hNoCr => ⟨Or.inl hOk, fun p hp => by
      rw [trackCorrFlag_map, trackCorrFlag_eq_init_of_noCorr (corr c.k) hNoCr,
        Functor.map_map, support_map, Set.mem_image] at hp
      obtain ⟨_, _, rfl⟩ := hp; rfl⟩
  have hPostCorr : ∀ (m : OracleComp (unifSpec + specAnsPred (MpSess c.ℓ Pt) c.P_hon)
      (liftTy (Pt := Pt) (.prod (e2eSmRT c.ℓ) (e2eDrvTy c.S c.ℓ))).denote)
      (party : Party),
      (m.IsQueryBoundP isNonCorrSessDomain 0 ∧
        ∀ q ∈ support (trackCorrFlag (P := MPrimSessHonestBoth c.ℓ) (corr c.k) m),
          q.2 = if q.1.1.2.2.isSome then true else corr c.k) → Φ (.inr party) (postFn <$> m) :=
    fun m party hCr => ⟨Or.inr (by rw [HndlPrefixFsGuardExec.isQueryBoundP_map_iff]; exact hCr.1), fun p hp => by
      rw [trackCorrFlag_map, support_map, Set.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hTarget : (targetCorrNext corr (.inr ⟨c.k, .inr party⟩) (c.CdSat.rdec (.inr ⟨c.k, .inr party⟩) (Sum.inr q.1.1))) c.k =
          if q.1.1.2.2.isSome then true else corr c.k := by
        change (targetCorrNext corr (.inr ⟨c.k, .inr party⟩) (q.1.1.2.2.map id)) c.k = _
        cases q.1.1.2.2 <;> simp [targetCorrNext]
      exact (hCr.2 q hq).trans hTarget.symm⟩
  rcases sq with sqL | party
  · exact hPostNoCorr mExt sqL hCorrOk (extSmStepC_noCorr_eval c.S c.ℓ c.MP c.w c.hw0 c.nInst c.b_on.q_total c.k drvV sqL)
  · exact hPostCorr mExt party (extSmStepC_corr_eval c.S c.ℓ c.MP c.w c.hw0 c.nInst c.b_on.q_total c.k (corr c.k) drvV party)

private theorem WrapCtx.r_handlePost_fs_trackCorr_mRp (c : WrapCtx Pt) (hk_lt : c.k < c.nInst)
    (hwInst : c.nInst + 1 ≤ 2 ^ (c.w - 2)) (gq : (BhG c.S c.ℓ).Domain)
    (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote) (corr : ℕ → Bool) (hCorrOk : targetCorrOk corr gq) :
    let mRp := simulateQ (resHon c.ℓ) (c.Rp.handlePost.eval (.cons s (.cons (c.CdSat.qenc gq) .nil)))
    (corr c.k = false ∨ mRp.IsQueryBoundP isNonCorrSessDomain 0) ∧
    ∀ p ∈ support (trackCorrFlag (P := c.P_hon) (corr c.k) mRp),
      p.2 = (targetCorrNext corr gq (c.CdSat.rdec gq p.1.1)) c.k := by
  intro mRp
  refine hndlPrefixRedGuarded_handlePost_F c (c.CdSat.qenc gq)
    (fun σ m =>
      let mC := simulateQ (resHon c.ℓ) m
      (corr c.k = false ∨ mC.IsQueryBoundP isNonCorrSessDomain 0) ∧
      ∀ p ∈ support (trackCorrFlag (P := c.P_hon) (corr c.k) mC),
        p.2 = (targetCorrNext corr gq (c.CdSat.rdec gq p.1.1)) c.k)
    (fun _ => by
      simp only [simulateQ_pure, trackCorrFlag_pure]
      refine ⟨Or.inr (OracleComp.isQueryBoundP_pure _ _ 0), fun p hp => ?_⟩
      rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
      rcases gq with _ | ⟨_, _ | _⟩ <;> rfl)
    (fun s₀ => ?_) s
  dsimp only
  have hCloseZeroC : ∀ {Γ₀ : List (Ty (atomicSig c.ℓ Pt))}
      {cp : Comp (KO c.ℓ c.MP) (e2eSessionTargetIface c.ℓ Pt) Γ₀ (c.Cd.R.prod (drvHaltedTy c.subs))}
      {ρ : Env Γ₀}, cp.queries (fun _ => 1) (fun _ => 0) = 0 →
      (∀ r : (c.Cd.R.prod (drvHaltedTy c.subs)).denote, (targetCorrNext corr gq (c.CdSat.rdec gq r.1)) c.k = corr c.k) →
      (corr c.k = false ∨ (simulateQ (resHon c.ℓ) ((lowerPrefixOpC c.ℓ Pt c.MP c.w c.hw0 cp).eval ρ)).IsQueryBoundP isNonCorrSessDomain 0) ∧
      ∀ p ∈ support (trackCorrFlag (P := c.P_hon) (corr c.k)
          (simulateQ (resHon c.ℓ) ((lowerPrefixOpC c.ℓ Pt c.MP c.w c.hw0 cp).eval ρ))),
        p.2 = (targetCorrNext corr gq (c.CdSat.rdec gq p.1.1)) c.k := fun hq hTC => by
    obtain ⟨hNC0, hCr0⟩ := hNoSessImpl_helper (lowerPrefixOpC_noSessQ_of_queries_zero c.MP c.hw0 _ _ hq)
    refine ⟨Or.inr hNC0, fun p hp => ?_⟩
    rw [trackCorrFlag_eq_init_of_noCorr (corr c.k) hCr0, support_map, Set.mem_image] at hp
    obtain ⟨r, _, rfl⟩ := hp; exact (hTC r).symm
  have hMinK : min c.k c.nInst = c.k := Nat.min_eq_left (le_of_lt hk_lt)
  dsimp only [prefixHandlePostHalted]
  rcases gq with (kq | ctl) | ⟨i, sq⟩
  · rw [show c.CdSat.qenc (.inl (.inl kq)) = .inl (.inl (keyIndQenc kq)) by rw [e2eTargetGameCodecSat_qenc_inl],
      lowerPrefixOpC_caseSum_v1_eval]; dsimp only
    rw [lowerPrefixOpC_caseSum_v0_eval]; dsimp only
    exact hCloseZeroC (prefixKiStepHaltedC_queries c.subs _ _ _ _) (fun _ => rfl)
  · cases ctl with | startDR sid =>
    rw [show c.CdSat.qenc (.inl (.inr (.startDR sid))) = .inl (.inr (sidV sid)) by
        rw [e2eTargetGameCodecSat_qenc_inl]; rfl, lowerPrefixOpC_caseSum_v1_eval]
    dsimp only; rw [lowerPrefixOpC_caseSum_v0_eval]; dsimp only
    exact hCloseZeroC (by simp only [Comp.queries, c.subs.localStartHaltedC_queries, Nat.add_zero]) (fun _ => rfl)
  · by_cases hik : i = c.k
    · subst hik
      rw [e2eTargetGameCodecSat_qenc_inr, Nat.min_eq_left (by omega : c.k ≤ 2 ^ (c.w - 2)),
        lowerPrefixOpC_caseSum_v1_eval]; dsimp only
      rw [lowerPrefixOpC_ite_eqN_eval c.MP c.hw0 rfl rfl]
      simp only [Expr.eval, Expr.v0, env_get_zero, hMinK, ↓reduceIte]
      exact c.r_handlePost_fs_trackCorr_eqK s₀ corr sq hCorrOk
    · have hNeSat : min i (2 ^ (c.w - 2)) ≠ min c.k c.nInst := by
        rw [hMinK]; intro hEq
        by_cases hi : i ≤ 2 ^ (c.w - 2)
        · rw [Nat.min_eq_left hi] at hEq; exact hik hEq
        · rw [Nat.min_eq_right (by omega)] at hEq; omega
      rw [e2eTargetGameCodecSat_qenc_inr, lowerPrefixOpC_caseSum_v1_eval]; dsimp only
      rw [lowerPrefixOpC_ite_eqN_eval c.MP c.hw0 rfl rfl]
      simp only [Expr.eval, Expr.v0, env_get_zero, hNeSat, ↓reduceIte]
      refine hCloseZeroC (by simp only [Comp.queries, c.subs.haltedStepLocalSmC_queries, Nat.add_zero]) fun r => ?_
      cases sq with
      | inl _ => rfl
      | inr _ =>
          cases c.CdSat.rdec (.inr ⟨i, .inr _⟩) r.1 with
          | none => rfl
          | some _ => dsimp only [targetCorrNext]; rw [Function.update_of_ne (Ne.symm hik)]

/-- **Stage-2 Forward-Secrecy & `trackCorrFlag` step theorem on `c.R.handlePostP`**. -/
private theorem WrapExecCtx.r_handlePost_fs_trackCorr (c : WrapExecCtx Pt) (hk_lt : c.k < c.nInst)
    (m' : ℕ) (gq : (BhG c.S c.ℓ).Domain) (snap0 : RAMSnapshot numRegs)
    (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote) (corr : ℕ → Bool)
    (hLen : (BitCodec.encode gq).length ≤ c.nIO) (hm : m' < c.qTot)
    (hI2 : c.inv2 (m' + 1) snap0 s) (hR2 : c.reach2 (m' + 1) s) (hCorrOk : targetCorrOk corr gq) :
    let mR := c.evR c.R.handlePostP (c.postF gq) snap0 (BitCodec.encode gq)
    (corr c.k = false ∨ mR.IsQueryBoundP isNonCorrSessDomain 0) ∧
    ∀ p ∈ support (trackCorrFlag (P := c.P_hon) (corr c.k) mR),
      p.2 = (targetCorrNext corr gq (c.ws.game.decR gq p.1.1)) c.k := by
  intro mR
  have hCoup := phaseOKG_coup c.w RAMMacros.none (@sEnc (atomicSig c.ℓ Pt) _) _ _ _ _ _ _ _ _ _
    (c.pack.hCoupPost m' gq snap0 s hLen hm hI2 hR2) c.implHon c.answersIn
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hCoup
  let snap0R : RAMSnapshot c.R.r := snap0
  have hLHS : mR = simulateQ c.implHon (evalRAMPhase (spec := wireSpec c.iface) c.w RAMMacros.none
      c.R.handlePostP (stepFuel c.w c.R.tPost c.R.tPostK c.ws.game gq) snap0R (BitCodec.encode gq)) := by
    change simulateQ (resHon c.ℓ) (evalRAMPhase (spec := MpSess c.ℓ Pt) c.w RAMMacros.none c.R.handlePostP (stepFuel c.w c.R.tPost c.R.tPostK c.ws.game gq) snap0R (BitCodec.encode gq)) = _
    rw [evalRAMPhase_transport c.eWire]; simp [WrapCtx.implHon, QueryImpl.simulateQ_compose]
  have hRHS : simulateQ c.implHon (wireEval c.Rp.handlePost (.cons s (.cons (c.CdSat.qenc gq) .nil))) =
      simulateQ (resHon c.ℓ) (c.Rp.handlePost.eval (.cons s (.cons (c.CdSat.qenc gq) .nil))) := by
    simp only [WrapCtx.implHon, QueryImpl.simulateQ_compose]
    rw [wireIso_prefixWireBij_impl_eq_wireBridge c.MP c.hw0, wireBridge_sound]
  have hGoal := c.toWrapCtx.r_handlePost_fs_trackCorr_mRp hk_lt c.hwInst gq s corr hCorrOk
  let _ : ∀ t : (BhGA c.S c.ℓ).Domain, BitCodec ((BhGA c.S c.ℓ).Range t) := _root_.MainSecurity.OracleRangeCodec.codec
  have hCoupR : Coup
      (fun p q => p.1 = BitCodec.encode (c.ws.game.decR gq p.1) ∧
        c.ws.game.decR gq p.1 = q.1 ∧ c.inv2 m' p.2 q.2)
      (OptionT.lift (simulateQ c.implHon (evalRAMPhase (spec := wireSpec c.iface) c.w RAMMacros.none
        c.R.handlePostP (stepFuel c.w c.R.tPost c.R.tPostK c.ws.game gq) snap0R (BitCodec.encode gq))))
      (OptionT.lift (simulateQ c.implHon ((fun p => (c.CdSat.rdec gq p.1, p.2)) <$>
        wireEval c.Rp.handlePost (.cons s (.cons (c.CdSat.qenc gq) .nil))))) := hCoup
  refine ⟨hGoal.1.imp id fun hQB => ?_, fun p hp => ?_⟩
  · rw [hLHS, isQueryBoundP_of_coup_lift_loc hCoupR, simulateQ_map, OracleComp.isQueryBoundP_map_iff, hRHS]
    exact hQB
  · rw [hLHS] at hp
    obtain ⟨q, hq, hRel, hCEq⟩ := exists_right_of_coup_lift (coup_trackCorrFlag (corr c.k) hCoupR) hp
    rw [simulateQ_map, trackCorrFlag_map, hRHS, support_map, Set.mem_image] at hq
    obtain ⟨⟨v, c'⟩, hvc, hEqQ⟩ := hq; cases hEqQ
    rw [hCEq, hRel.2.1]; exact hGoal.2 (v, c') hvc

end

private theorem hndlBhGoodAns_of_tight {w : ℕ} {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart : ℕ}
    {q : (BhG S ℓ).Domain} {a : (BhG S ℓ).Range q}
    (h : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) q a ∧ BhAnsWordWFSat w S ℓ q a) :
    hndlBhGoodAns w S ℓ b qStart q a :=
  ⟨h.1.trans (Nat.add_le_add_left (bhAnsBudgetTight_le_hndlBhAnsBudget S ℓ b qStart q) _), h.2⟩

private theorem hndlBhGoodAns_revealDhSecrets {w : ℕ} {S : Setup} {ℓ : ℕ} {b : QueryBudget}
    {qStart : ℕ} {a : (BhG S ℓ).Range (.inl (.inl .revealDhSecrets))}
    (hLen : (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
      (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets))) a).length ≤
      hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets))) :
    hndlBhGoodAns w S ℓ b qStart (.inl (.inl .revealDhSecrets)) a := by
  refine ⟨?_, trivial⟩; unfold ShortAnsAt
  rw [bhGA_encode_sigma_eq S ℓ (.inl (.inl .revealDhSecrets)) a, List.length_append]
  exact Nat.add_le_add_left hLen _

/-- Restricted Stage-1 loop on `RAMSnapshot numRegs` operating directly on
`simulateQ (resBh ...) oa` (handling `.revealDhSecrets` via `revDhPreProg` and all other queries
via `c.R.handlePreP`). -/
private noncomputable def runProjStage1Res (c : WrapCtx Pt) :
    OracleComp (unifSpec + specAnsPred (BhG c.S c.ℓ) c.P_bh) Bool → ℕ → RAMSnapshot numRegs →
      OracleComp (unifSpec + specAnsPred (MpSess c.ℓ Pt) c.P_hon)
        (PrefixCtx × RAMTransducerMid (specAnsPred (BhG c.S c.ℓ) c.P_bh) Bool numRegs) :=
  fun X fuel snap =>
    OracleComp.construct
      (fun bOut _ s => c.evR c.R.chDoneP c.R.tCD s [bOut] >>= fun pr => pure (c.ws.cCh.decodeOut pr.1, .done bOut pr.2))
      (fun q mx r f s => match q with
        | .inl u => liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MpSess c.ℓ Pt) c.P_hon) (.inl u)) >>=
            fun v => r v f s
        | .inr gq => match f with
            | 0 => c.evR c.R.chDoneP c.R.tCD s [false] >>= fun pr => pure (c.ws.cCh.decodeOut pr.1, .done false pr.2)
            | f' + 1 =>
                (if isRevealDhSecretsQ gq then
                  c.evR (c.revPre) (c.preF gq) s (BitCodec.encode gq)
                else c.evR c.R.handlePreP (c.preF gq) s (BitCodec.encode gq)) >>= fun pr =>
                  match pr.1 with
                  | true :: chBits => pure (c.ws.cCh.decodeOut chBits, .paused gq pr.2 mx)
                  | false :: respBits =>
                      @dite _ (c.P_bh gq (c.ws.game.decR gq respBits)) (Classical.propDecidable _)
                        (fun h => r ⟨c.ws.game.decR gq respBits, h⟩ f' pr.2)
                        (fun _ => pure (c.ws.cCh.decodeOut [], .done false pr.2))
                  | [] => pure (c.ws.cCh.decodeOut [], .done false pr.2))
      X fuel snap

private noncomputable def eval1ProjRes (c : WrapCtx Pt) (qTot : ℕ)
    (X : OracleComp (unifSpec + specAnsPred (BhG c.S c.ℓ) c.P_bh) Bool) :
    OracleComp (unifSpec + specAnsPred (MpSess c.ℓ Pt) c.P_hon)
      (PrefixCtx × RAMTransducerMid (specAnsPred (BhG c.S c.ℓ) c.P_bh) Bool numRegs) :=
  c.evR c.R.initP c.R.tInit (RAMSnapshot.empty numRegs) [] >>= fun pr => runProjStage1Res c X qTot pr.2

private noncomputable def runProjStage2Res (c : WrapCtx Pt) :
    OracleComp (unifSpec + specAnsPred (BhG c.S c.ℓ) c.P_bh) Bool → ℕ → RAMSnapshot numRegs →
      OracleComp (unifSpec + specAnsPred (MpSess c.ℓ Pt) c.P_hon) (Bool × RAMSnapshot numRegs) :=
  fun X fuel snap =>
    OracleComp.construct (fun bOut _ s => pure (bOut, s))
      (fun q _ r f s => match q with
        | .inl u => liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MpSess c.ℓ Pt) c.P_hon) (.inl u)) >>=
            fun v => r v f s
        | .inr gq => match f with
            | 0 => pure (false, s)
            | f' + 1 =>
                (if isRevealDhSecretsQ gq then
                  c.evR (c.revPost) (c.postF gq) s (BitCodec.encode gq)
                else c.evR c.R.handlePostP (c.postF gq) s (BitCodec.encode gq)) >>= fun pr =>
                  @dite _ (c.P_bh gq (c.ws.game.decR gq pr.1)) (Classical.propDecidable _)
                    (fun h => r ⟨c.ws.game.decR gq pr.1, h⟩ f' pr.2)
                    (fun _ => pure (false, pr.2)))
      X fuel snap

private noncomputable def eval2ProjRes (c : WrapCtx Pt) (qTot : ℕ) (flip : Bool)
    (m : RAMTransducerMid (specAnsPred (BhG c.S c.ℓ) c.P_bh) Bool numRegs) :
    OracleComp (unifSpec + specAnsPred (MpSess c.ℓ Pt) c.P_hon) Bool :=
  match m with
  | .done bOut snap => c.evR c.R.finishP c.R.tFin snap [bOut, flip] >>= fun pr => pure (c.ws.cOut.decodeOut pr.1)
  | .paused gq snap cont =>
      c.evR c.R.resumeP c.R.tRes snap [flip] >>= fun pr1 =>
        @dite _ (c.P_bh gq (c.ws.game.decR gq pr1.1)) (Classical.propDecidable _)
          (fun h => runProjStage2Res c (cont ⟨c.ws.game.decR gq pr1.1, h⟩) qTot pr1.2 >>= fun pr2 =>
            c.evR c.R.finishP c.R.tFin pr2.2 [pr2.1, flip] >>= fun pr3 => pure (c.ws.cOut.decodeOut pr3.1))
          (fun _ => pure false)

/-- Projecting a Stage-1 computation via `stageOneAsProbComp` commutes with `simulateQ (resSess ℓ)`. -/
private def stageOneOfRes {ℓ : ℕ} :
    QueryImpl (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) ProbComp :=
  fun q => match q with
    | .inl u => liftM (OracleSpec.query (spec := unifSpec) u)
    | .inr sq => pure ⟨sessNoneDflt ℓ sq, sessNoneDflt_honest ℓ sq⟩

private theorem sessNoneDflt_eq_bhModelSmDefault (ℓ : ℕ) (sq : (SessGA ℓ).Domain) :
    sessNoneDflt ℓ sq = bhModelSmDefault sq := by
  rcases sq with (((_ | _) | _) | _) | _ <;> rfl

private theorem stageOneOfRes_compose_restrictAnsPred {ℓ : ℕ} :
    stageOneOfRes (ℓ := ℓ) ∘ₛ resSess ℓ =
      QueryImpl.ofLift unifSpec ProbComp + (fun q => pure (bhModelSmDefault q) : QueryImpl (SessGA ℓ) ProbComp) := by
  funext t
  rcases t with u | sq
  · simp only [QueryImpl.compose, restrictAnsPred, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
    rw [simulateQ_query_loc]; rfl
  · simp only [QueryImpl.compose, restrictAnsPred, QueryImpl.add_apply_inr,
      simulateQ_map, simulateQ_query_loc, stageOneOfRes, map_pure]
    exact congrArg pure (sessNoneDflt_eq_bhModelSmDefault ℓ sq)

private theorem stageOneAsProbComp_eq_stageOneOfRes {ℓ : ℕ} {α : Type}
    (c : OracleComp (unifSpec + SessGA ℓ) α) :
    stageOneAsProbComp c = simulateQ (stageOneOfRes (ℓ := ℓ)) (simulateQ (resSess ℓ) c) := by
  unfold stageOneAsProbComp
  rw [← QueryImpl.simulateQ_compose, stageOneOfRes_compose_restrictAnsPred]

/-- Right-inverse to `simulateQ (resSess ℓ)` on `SessAdv ℓ`: coerces any unexpected out-of-predicate
response to `sessNoneDflt ℓ q`, leaving honest paths unchanged. -/
private noncomputable def unRestrictSessImpl {ℓ : ℕ} :
    QueryImpl (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) (OracleComp (unifSpec + SessGA ℓ)) :=
  fun q => match q with
    | .inl u => OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u)
    | .inr sq =>
        (fun a => @dite _ (SessHonestAns ℓ sq a) (Classical.propDecidable _)
            (fun h => (⟨a, h⟩ : { r : (SessGA ℓ).Range sq // SessHonestAns ℓ sq r }))
            (fun _ => ⟨sessNoneDflt ℓ sq, sessNoneDflt_honest ℓ sq⟩)) <$>
          (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq))

private noncomputable def unRestrictSess {ℓ : ℕ}
    (X : OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) Bool) :
    OracleComp (unifSpec + SessGA ℓ) Bool :=
  simulateQ (unRestrictSessImpl (ℓ := ℓ)) X

private theorem simulateQ_restrictAnsPred_unRestrictSess {ℓ : ℕ}
    (X : OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) Bool) :
    simulateQ (resSess ℓ) (unRestrictSess X) = X := by
  unfold unRestrictSess
  induction X using OracleComp.inductionOn with
  | pure b => simp
  | query_bind q mx ih =>
      rcases q with u | sq
      · simp only [simulateQ_bind, simulateQ_spec_query, unRestrictSessImpl, restrictAnsPred]
        exact bind_congr ih
      · simp only [simulateQ_bind, simulateQ_spec_query, unRestrictSessImpl, simulateQ_map,
          restrictAnsPred, Functor.map_map]
        have hFun : (fun a : { r : (SessGA ℓ).Range sq // SessHonestAns ℓ sq r } =>
            @dite _ (SessHonestAns ℓ sq a.1) (Classical.propDecidable _)
              (fun h => (⟨a.1, h⟩ : { r : (SessGA ℓ).Range sq // SessHonestAns ℓ sq r }))
              (fun _ => ⟨sessNoneDflt ℓ sq, sessNoneDflt_honest ℓ sq⟩)) = id := by
          funext a; exact dite_pos_cls a.2
        rw [hFun, id_map]; exact bind_congr ih

private theorem mem_support_proj12_of_eq {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    {α β γ : Type} {fImpl : QueryImpl W₁ (OracleComp W₂)} {p : β → γ}
    {m₁ : OracleComp W₁ (α × β)} {m₂ : OracleComp W₁ (α × γ)}
    (hEq : simulateQ fImpl (Prod.map id p <$> m₁) = simulateQ fImpl m₂)
    {pr : α × β} (hpr : pr ∈ support (simulateQ fImpl m₁)) :
    (pr.1, p pr.2) ∈ support (simulateQ fImpl m₂) := by
  have h0 : (pr.1, p pr.2) ∈ support (Prod.map id p <$> simulateQ fImpl m₁) := by
    rw [support_map]; exact Set.mem_image_of_mem _ hpr
  rwa [← simulateQ_map, hEq] at h0

private theorem simulateQ_bind_proj12_eq {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    {α β γ δ : Type} {fImpl : QueryImpl W₁ (OracleComp W₂)} {p : β → γ}
    {m₁ : OracleComp W₁ (α × β)} {m₂ : OracleComp W₂ (α × γ)}
    {k₁ : α × β → OracleComp W₂ δ} {k₂ : α × γ → OracleComp W₂ δ}
    (hEq : simulateQ fImpl (Prod.map id p <$> m₁) = m₂)
    (hK : ∀ pr ∈ support (simulateQ fImpl m₁), k₁ pr = k₂ (pr.1, p pr.2)) :
    (simulateQ fImpl m₁ >>= k₁) = (m₂ >>= k₂) := by
  rw [← hEq, simulateQ_map, bind_map_left]
  exact bind_congr_of_forall_mem_support _ fun pr hpr => hK pr hpr

private theorem WrapCtx.revDhPost_spec_aux (c : WrapCtx Pt)
    (pack : HndlPrefixCompiledPack c.S c.ℓ c.MP c.qep c.w c.n c.hWin c.hLaw c.hPtW c.hP c.hSpqr c.b c.qStart c.qs c.k)
    (hNE : ShortAnsNonemptyAt (MpSess c.ℓ Pt) c.ansChal) (hnDhIO : 290 * c.nDh ≤ c.nIO) (hFitNIO : Fits c.w c.nIO)
    (m' : ℕ) (snap : RAMSnapshot numRegs) (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
    (hm : m' < c.qTot) (hLen : (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG c.S c.ℓ).Domain)).length ≤ c.nIO)
    (hI2 : c.inv2 (m' + 1) snap s) (hR2 : c.reach2 (m' + 1) s) (hMem : ∀ a ∈ snap.touched, a < pack.S_R) :
    c.P_bh (.inl (.inl .revealDhSecrets)) (c.revDhAns s) ∧
    c.revDhAns s = extractDhSecretsResp c.S c.ℓ Pt c.nDh s ∧
    ∃ snap', evPhase (ℓ := c.ℓ) (Pt := Pt) c.w c.revPost (c.postF (.inl (.inl .revealDhSecrets))) snap
        (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG c.S c.ℓ).Domain)) =
        pure (BitCodec.encode (extractDhSecretsResp c.S c.ℓ Pt c.nDh s), snap') ∧
      c.inv2 m' snap' s ∧ ∀ a ∈ snap'.touched, a < pack.S_R := by
  have hm' : m' < c.b.q_total + c.qStart + ∑ i ∈ Finset.range c.qStart, c.qs i := hm
  have hS := revDhPostProg_spec (MpSess c.ℓ Pt) c.hWin c.b c.qStart c.nIO (compNatFB c.nIO) (compNatHB c.nIO)
    c.delta (c.qTot + c.qTot + 1) pack.S_R (c.postF (.inl (.inl .revealDhSecrets))) c.ansChal hNE (by omega)
    hI2 hR2.2 hMem (compNat_inOK c.hw0 hFitNIO hLen) c.hLay pack.hFitsSR hnDhIO pack.hDelta_ge pack.hHmax_le pack.hFuelA2_ge
  exact ⟨by dsimp only [WrapCtx.revDhAns, WrapCtx.ws, prefixWire, WrapCtx.nDh]; rw [hS.2.1]; exact hndlBhGoodAns_revealDhSecrets hS.1,
    hS.2.1, hS.2.2.2.1⟩

private theorem WrapCtx.revDhPre_spec_aux (c : WrapCtx Pt)
    (pack : HndlPrefixCompiledPack c.S c.ℓ c.MP c.qep c.w c.n c.hWin c.hLaw c.hPtW c.hP c.hSpqr c.b c.qStart c.qs c.k)
    (hNE : ShortAnsNonemptyAt (MpSess c.ℓ Pt) c.ansChal) (hnDhIO : 290 * c.nDh ≤ c.nIO) (hFitNIO : Fits c.w c.nIO)
    (m' : ℕ) (snap : RAMSnapshot numRegs) (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
    (hm : m' < c.qTot) (hLen : (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG c.S c.ℓ).Domain)).length ≤ c.nIO)
    (hI1 : c.inv1 (m' + 1) snap s) (hR1 : c.reach1 (m' + 1) s) (hMem : ∀ a ∈ snap.touched, a < pack.S_R) :
    c.P_bh (.inl (.inl .revealDhSecrets)) (c.revDhAns s) ∧
    c.revDhAns s = extractDhSecretsResp c.S c.ℓ Pt c.nDh s ∧
    ∃ snap', evPhase (ℓ := c.ℓ) (Pt := Pt) c.w c.revPre (c.preF (.inl (.inl .revealDhSecrets))) snap
        (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG c.S c.ℓ).Domain)) =
        pure (false :: BitCodec.encode (extractDhSecretsResp c.S c.ℓ Pt c.nDh s), snap') ∧
      c.inv1 m' snap' s ∧ ∀ a ∈ snap'.touched, a < pack.S_R := by
  have hm' : m' < c.b.q_total + c.qStart + ∑ i ∈ Finset.range c.qStart, c.qs i := hm
  have hInvN : InvN c.w (aEnc c.ℓ Pt) (compNatHB c.nIO) c.delta (c.qTot + c.qTot + 1)
      (PrefixExecSigmaTy c.S c.ℓ Pt) ((m' + c.qTot + 1) + 1) snap s :=
    (show (m' + 1) + (c.qTot + 1) = (m' + c.qTot + 1) + 1 by omega) ▸ hI1
  have hS := revDhPreProg_spec (MpSess c.ℓ Pt) c.hWin c.b c.qStart c.nIO (compNatFB c.nIO) (compNatHB c.nIO)
    c.delta (c.qTot + c.qTot + 1) pack.S_R (c.preF (.inl (.inl .revealDhSecrets))) c.ansChal hNE (by omega)
    hInvN hR1.2 hMem (compNat_inOK c.hw0 hFitNIO hLen) c.hLay pack.hFitsSR hnDhIO pack.hDelta_ge pack.hHmax_le pack.hFuelA1_ge
  exact ⟨by dsimp only [WrapCtx.revDhAns, WrapCtx.ws, prefixWire, WrapCtx.nDh]; rw [hS.2.1]; exact hndlBhGoodAns_revealDhSecrets hS.1,
    hS.2.1, hS.2.2.2.1⟩

private theorem hndlPrefixWrap_factor_postStep (c : WrapExecCtx Pt)
    (hk_lt : c.k < c.nInst) (corr : ℕ → Bool) (m' : ℕ) (gq : (BhG c.S c.ℓ).Domain)
    (snap : RAMSnapshot c.Rw.r) (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
    (hm : m' < c.qTot) (hLen : (BitCodec.encode gq).length ≤ c.nIO)
    (hCorrOk : targetCorrOk corr gq) (hI2 : c.inv2 (m' + 1) (c.p12 snap) s)
    (hR2 : c.reach2 (m' + 1) s) (hMem : ∀ a ∈ snap.touched, a < c.pack.S_R)
    (hDF : RAMDataFits c.w snap.data) (hs7 : snap.data.regs s7 = if corr c.k then 1 else 0) :
    simulateQ (resHon c.ℓ) (Prod.map id c.p12 <$> evPhase (Pt := Pt) c.w c.Rw.handlePostP (c.postFW gq) snap (BitCodec.encode gq)) =
      (if isRevealDhSecretsQ gq then
        c.evR (c.revPost) (c.postF gq) (c.p12 snap) (BitCodec.encode gq)
      else c.evR c.R.handlePostP (c.postF gq) (c.p12 snap) (BitCodec.encode gq)) ∧
    ∀ pr ∈ support (c.evR c.Rw.handlePostP (c.postFW gq) snap (BitCodec.encode gq)),
      c.P_bh gq (c.ws.game.decR gq pr.1) ∧ RAMDataFits c.w pr.2.data ∧
      pr.2.data.regs s7 = (if (targetCorrNext corr gq (c.ws.game.decR gq pr.1)) c.k then 1 else 0) ∧
      ∃ s', c.inv2 m' (c.p12 pr.2) s' ∧ c.reach2 m' s' ∧ (∀ a ∈ pr.2.touched, a < c.pack.S_R) := by
  have hs7Le : snap.data.regs s7 ≤ 1 := by rw [hs7]; cases corr c.k <;> decide
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · subst hRev
    obtain ⟨snap', hEvW, hEvRev, hInv', hMem', hDF', hs7'⟩ :=
      (c.honPh.2.2.2.2.2 m' snap s (.inl (.inl .revealDhSecrets)) hm hI2 hR2 hMem hLen hDF hs7Le).1 rfl
    obtain ⟨hGood, _, _⟩ := c.toWrapCtx.revDhPost_spec_aux c.pack c.hNE c.hnDhIO c.hFitNIO m' (c.p12 snap) s hm hLen hI2 hR2 hMem
    have hEvW' : evPhase (Pt := Pt) c.w c.Rw.handlePostP (c.postFW (.inl (.inl .revealDhSecrets))) snap
        (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG c.S c.ℓ).Domain)) =
        pure (BitCodec.encode (extractDhSecretsResp c.S c.ℓ Pt c.nDh s), snap') := hEvW
    have hEvRev' : evPhase (Pt := Pt) c.w (c.revPost)
        (c.postF (.inl (.inl .revealDhSecrets))) (c.p12 snap)
        (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG c.S c.ℓ).Domain)) =
        pure (BitCodec.encode (extractDhSecretsResp c.S c.ℓ Pt c.nDh s), c.p12 snap') := hEvRev
    refine ⟨by simp only [isRevealDhSecretsQ_revDh, ↓reduceIte, WrapCtx.evR, hEvW', hEvRev', simulateQ_pure, map_pure, Prod.map, id],
      fun pr hpr => ?_⟩
    rw [WrapCtx.evR, hEvW', simulateQ_pure, support_pure, Set.mem_singleton_iff] at hpr; subst hpr
    exact ⟨hGood, hDF', hs7'.trans hs7, s, hInv', hndlPrefixReach2_step_down hR2, hMem'⟩
  · simp only [isRevealDhSecretsQ_eq_false hRev, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hNoNC, hTrCorr⟩ := c.r_handlePost_fs_trackCorr hk_lt m' gq (c.p12 snap) s corr hLen hm hI2 hR2 hCorrOk
    obtain ⟨hSupW, hTrackW⟩ := (c.honPh.2.2.2.2.2 m' snap s gq hm hI2 hR2 hMem hLen hDF hs7Le).2 hRev
    let oaR := c.evR c.R.handlePostP (c.postF gq) (c.p12 snap) (BitCodec.encode gq)
    have hEqTrack : simulateQ (resHon c.ℓ)
        ((fun pr => ((pr.1, c.p12 pr.2), decide (pr.2.data.regs s7 = 1))) <$>
          evPhase (Pt := Pt) c.w c.Rw.handlePostP (c.postFW gq) snap (BitCodec.encode gq)) =
        trackCorrFlag (P := MPrimSessHonestBoth c.ℓ) (corr c.k) oaR := hTrackW (corr c.k) hs7 hNoNC
    have hEqP : simulateQ (resHon c.ℓ) (Prod.map id c.p12 <$>
        evPhase (Pt := Pt) c.w c.Rw.handlePostP (c.postFW gq) snap (BitCodec.encode gq)) = oaR := by
      have hFst := (congrArg (fun m => Prod.fst <$> m) hEqTrack).trans (fst_map_trackCorrFlag oaR)
      rw [simulateQ_map, Functor.map_map] at hFst; rw [simulateQ_map]; exact hFst
    refine ⟨hEqP, fun pr hpr => ?_⟩
    obtain ⟨_, _, _, _, hDF', hs7Le'⟩ := hSupW pr hpr
    have hprTr : ((pr.1, c.p12 pr.2), decide (pr.2.data.regs s7 = 1)) ∈
        support (trackCorrFlag (P := MPrimSessHonestBoth c.ℓ) (corr c.k) oaR) := by
      rw [← hEqTrack, simulateQ_map]; exact Set.mem_image_of_mem _ hpr |> (support_map _ _).symm.subset
    have hDecS7 := hTrCorr _ hprTr
    have hs7' : pr.2.data.regs s7 = if (targetCorrNext corr gq (c.ws.game.decR gq pr.1)) c.k then 1 else 0 := by
      rw [← hDecS7]; have : pr.2.data.regs s7 = 0 ∨ pr.2.data.regs s7 = 1 := by omega
      rcases this with h | h <;> simp [h]
    have hprR := mem_support_proj12_of_eq hEqP hpr
    obtain ⟨v, hvG, hvH, _, hDec, hI2'⟩ := c.toWrapCtx.supportPhaseOKG
      (c.pack.hCoupPost m' gq (c.p12 snap) s hLen hm hI2 hR2) hprR
    have hGood : c.P_bh gq (c.ws.game.decR gq pr.1) := by
      rw [hDec]; exact hndlBhGoodAns_of_tight (c.pack.hPostHonAns m' gq s hLen hm hR2 v hvH)
    obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := c.pack.hPost m' (c.p12 snap) s gq hm hI2 hR2 hMem hLen
    exact ⟨hGood, hDF', hs7', v.2, hI2', c.pack.hReach.2.2.2.2 m' gq s hLen hm hR2 v hvG,
      (post_of_stepAt_evalRAMPhase hH (support_restrictAnsPred_mono c.hHonSub _ _ hprR)).1⟩

/-- Stage-2 loop factorization + invariant preservation for `hndlPrefixWrapTransducer`. -/
private theorem hndlPrefixWrap_factor_loop2 (c : WrapExecCtx Pt) (hk_lt : c.k < c.nInst)
    (oa : OracleComp (unifSpec + BhG c.S c.ℓ) Bool) (corr : ℕ → Bool) (m : ℕ)
    (snap : RAMSnapshot c.Rw.r) (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
    (hm : m ≤ c.qTot) (hBR : HndlAdvResBounded c.P_bh c.nIO corr m (c.evB oa))
    (hI2 : c.inv2 m (c.p12 snap) s) (hR2 : c.reach2 m s)
    (hMem : ∀ a ∈ snap.touched, a < c.pack.S_R) (hDF : RAMDataFits c.w snap.data)
    (hs7 : snap.data.regs s7 = if corr c.k then 1 else 0) :
    simulateQ (resHon c.ℓ) (Prod.map id c.p12 <$>
        runRAMHandleLoop (W_chal := MpSess c.ℓ Pt) c.w RAMMacros.none
          c.Rw.handlePostP (stepFuel c.w c.Rw.tPost c.Rw.tPostK c.ws.game) c.ws.game c.ws.cAOut oa m snap) =
      runProjStage2Res c.toWrapCtx (c.evB oa) m (c.p12 snap) ∧
    ∀ p ∈ support (simulateQ (resHon c.ℓ)
        (runRAMHandleLoop (W_chal := MpSess c.ℓ Pt) c.w RAMMacros.none
          c.Rw.handlePostP (stepFuel c.w c.Rw.tPost c.Rw.tPostK c.ws.game) c.ws.game c.ws.cAOut oa m snap)),
      ∃ m' ≤ c.qTot, ∃ s', c.inv2 m' (c.p12 p.2) s' ∧ c.reach2 m' s' ∧ (∀ a ∈ p.2.touched, a < c.pack.S_R) := by
  induction oa using OracleComp.inductionOn generalizing corr m snap s with
  | pure bOut =>
      refine ⟨by simp [runRAMHandleLoop, runProjStage2Res, Prod.map], fun p hp => ?_⟩
      simp only [runRAMHandleLoop, OracleComp.construct_pure, simulateQ_pure, support_pure,
        Set.mem_singleton_iff] at hp; subst hp; exact ⟨m, hm, s, hI2, hR2, hMem⟩
  | query_bind q mx ih =>
      rcases q with u | gq
      · have hBR' := hndlAdvResBounded_unpack_inl hBR
        refine ⟨?_, fun p hp => ?_⟩
        · dsimp only [runRAMHandleLoop, runProjStage2Res]
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
            OracleComp.construct_query_bind, construct_query_bind_spec, map_bind]
          exact bind_congr fun r => (ih r corr m snap s hm (hBR' r) hI2 hR2 hMem hDF hs7).1
        · dsimp only [runRAMHandleLoop] at hp
          rw [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_query_loc, mem_support_bind_iff] at hp
          rcases hp with ⟨r, _, hpr⟩; exact (ih r corr m snap s hm (hBR' r) hI2 hR2 hMem hDF hs7).2 p hpr
      · obtain ⟨hPos, hLen, hCorrOk, hBR'⟩ := hndlAdvResBounded_unpack_inr hBR
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨hStepEq, hStepSup⟩ := hndlPrefixWrap_factor_postStep c hk_lt corr m' gq snap s
          (by omega) hLen hCorrOk hI2 hR2 hMem hDF hs7
        refine ⟨?_, fun p hp => ?_⟩
        · dsimp only [runRAMHandleLoop, runProjStage2Res]
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
            OracleComp.construct_query_bind, construct_query_bind_spec]
          refine simulateQ_bind_proj12_eq hStepEq fun pr hpr => ?_
          obtain ⟨hGood, hDF', hs7', s', hI2', hR2', hMem'⟩ := hStepSup pr hpr
          rw [dite_pos_cls hGood]
          have hIH := (ih (c.ws.game.decR gq pr.1) (targetCorrNext corr gq (c.ws.game.decR gq pr.1))
            m' pr.2 s' (by omega) (by simpa using hBR' ⟨c.ws.game.decR gq pr.1, hGood⟩)
            hI2' hR2' hMem' hDF' hs7').1
          simpa only [runRAMHandleLoop, runProjStage2Res, map_eq_bind_pure_comp, simulateQ_bind,
            simulateQ_pure, Function.comp, Prod.map, id] using hIH
        · dsimp only [runRAMHandleLoop] at hp
          rw [OracleComp.construct_query_bind, simulateQ_bind, mem_support_bind_iff] at hp
          rcases hp with ⟨pr, hpr, hp'⟩
          obtain ⟨hGood, hDF', hs7', s', hI2', hR2', hMem'⟩ := hStepSup pr hpr
          exact (ih (c.ws.game.decR gq pr.1) (targetCorrNext corr gq (c.ws.game.decR gq pr.1))
            m' pr.2 s' (by omega) (by simpa using hBR' ⟨c.ws.game.decR gq pr.1, hGood⟩)
            hI2' hR2' hMem' hDF' hs7').2 p hp'

private theorem hndlPrefixWrap_factor_preStep (c : WrapExecCtx Pt)
    (corr : ℕ → Bool) (m' : ℕ) (gq : (BhG c.S c.ℓ).Domain)
    (snap : RAMSnapshot c.Rw.r) (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
    (hm : m' < c.qTot) (hLen : (BitCodec.encode gq).length ≤ c.nIO)
    (hk_corr : c.k < c.nInst → corr c.k = false)
    (hI1 : c.inv1 (m' + 1) (c.p12 snap) s) (hR1 : c.reach1 (m' + 1) s)
    (hMem : ∀ a ∈ snap.touched, a < c.pack.S_R) (hDF : RAMDataFits c.w snap.data)
    (hs7 : snap.data.regs s7 = 0) :
    simulateQ (resHon c.ℓ) (Prod.map id c.p12 <$> evPhase (Pt := Pt) c.w c.Rw.handlePreP (c.preFW gq) snap (BitCodec.encode gq)) =
      (if isRevealDhSecretsQ gq then
        c.evR (c.revPre) (c.preF gq) (c.p12 snap) (BitCodec.encode gq)
      else c.evR c.R.handlePreP (c.preF gq) (c.p12 snap) (BitCodec.encode gq)) ∧
    ∀ pr ∈ support (c.evR c.Rw.handlePreP (c.preFW gq) snap (BitCodec.encode gq)),
      RAMDataFits c.w pr.2.data ∧ pr.2.data.regs s7 = 0 ∧
      match pr.1 with
      | true :: _ => c.k < c.nInst ∧ (∃ sid, gq = .inl (.inr (.startDR sid))) ∧
          (∀ a ∈ pr.2.touched, a < c.pack.S_R) ∧ ∃ pv s', c.invP gq (c.p12 pr.2) pv s' ∧ c.reachP gq pv s'
      | false :: respBits => c.P_bh gq (c.ws.game.decR gq respBits) ∧
          (c.k < c.nInst → (targetCorrNext corr gq (c.ws.game.decR gq respBits)) c.k = false) ∧
          (∀ a ∈ pr.2.touched, a < c.pack.S_R) ∧ ∃ s', c.inv1 m' (c.p12 pr.2) s' ∧ c.reach1 m' s'
      | [] => False := by
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · subst hRev
    obtain ⟨snap', hEvW, hEvRev, hInv', hMem', hDF', hs7'⟩ :=
      (c.honPh.2.2.2.2.1 m' snap s (.inl (.inl .revealDhSecrets)) hm hI1 hR1 hMem hLen hDF).1 rfl
    obtain ⟨hGood, _, _⟩ := c.toWrapCtx.revDhPre_spec_aux c.pack c.hNE c.hnDhIO c.hFitNIO m' (c.p12 snap) s hm hLen hI1 hR1 hMem
    have hEvW' : evPhase (Pt := Pt) c.w c.Rw.handlePreP (c.preFW (.inl (.inl .revealDhSecrets))) snap
        (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG c.S c.ℓ).Domain)) =
        pure (false :: BitCodec.encode (extractDhSecretsResp c.S c.ℓ Pt c.nDh s), snap') := hEvW
    have hEvRev' : evPhase (Pt := Pt) c.w (c.revPre)
        (c.preF (.inl (.inl .revealDhSecrets))) (c.p12 snap)
        (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG c.S c.ℓ).Domain)) =
        pure (false :: BitCodec.encode (extractDhSecretsResp c.S c.ℓ Pt c.nDh s), c.p12 snap') := hEvRev
    refine ⟨by simp only [isRevealDhSecretsQ_revDh, ↓reduceIte, WrapCtx.evR, hEvW', hEvRev', simulateQ_pure, map_pure, Prod.map, id],
      fun pr hpr => ?_⟩
    rw [WrapCtx.evR, hEvW', simulateQ_pure, support_pure, Set.mem_singleton_iff] at hpr; subst hpr
    exact ⟨hDF', hs7'.trans hs7, hGood, hk_corr, hMem', s, hInv', hndlPrefixReach1_step_down hR1⟩
  · simp only [isRevealDhSecretsQ_eq_false hRev, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hEqP0, hSupPre⟩ := (c.honPh.2.2.2.2.1 m' snap s gq hm hI1 hR1 hMem hLen hDF).2 hRev
    have hEqP : simulateQ (resHon c.ℓ) (Prod.map id c.p12 <$>
        evPhase (Pt := Pt) c.w c.Rw.handlePreP (c.preFW gq) snap (BitCodec.encode gq)) =
        c.evR c.R.handlePreP (c.preF gq) (c.p12 snap) (BitCodec.encode gq) := hEqP0
    refine ⟨hEqP, fun pr hpr => ?_⟩
    obtain ⟨hDF', hs7'⟩ := hSupPre pr hpr
    have hprR := mem_support_proj12_of_eq hEqP hpr
    obtain ⟨v, hvG, _, hRel⟩ := c.toWrapCtx.supportPhaseOKG
      (c.pack.hCoupPre m' gq (c.p12 snap) s hLen hm hI1 hR1) hprR
    obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := c.pack.hPre m' (c.p12 snap) s gq hm hI1 hR1 hMem hLen
    have hMem' := (post_of_stepAt_evalRAMPhase hH (support_restrictAnsPred_mono c.hHonSub _ _ hprR)).1
    refine ⟨hDF', hs7'.trans hs7, ?_⟩
    rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
    · obtain ⟨respBits, hp1, _, hDec, hTight, hI1'⟩ := hRel
      dsimp only at hp1 hDec hTight hI1'; rw [hp1]
      exact ⟨by rw [hDec]; exact hndlBhGoodAns_of_tight hTight,
        fun hkLt => c.toWrapCtx.hkCorrNext_of_pre_gsupp hkLt c.hwInst s (hR1.1.1.2.2 hkLt) gq corr
          (hk_corr hkLt) respBits r s' hDec hvG,
        hMem', s', hI1', (c.pack.hReach.2.1 m' gq s hLen hm hR1).1 r s' hvG⟩
    · obtain ⟨hPau, chBits, hp1, _, hIP'⟩ := hRel
      dsimp only at hp1 hIP'; rw [hp1]
      have hkLt : c.k < c.nInst := by
        by_contra hGe; exact c.toWrapCtx.r_handlePre_noPause_of_ge (Nat.not_lt.mp hGe) s gq ch pv s' hvG
      exact ⟨hkLt, hPau, hMem', pv, s', hIP', (c.pack.hReach.2.1 m' gq s hLen hm hR1).2 ch pv s' hvG⟩

section FactorAndProj
attribute [local irreducible] wireEval gsupp

/-- Stage-1 loop factorization + mid-state invariants for `hndlPrefixWrapTransducer`. -/
private theorem hndlPrefixWrap_factor_loop1 (c : WrapExecCtx Pt)
    (oa : OracleComp (unifSpec + BhG c.S c.ℓ) Bool) (corr : ℕ → Bool) (m : ℕ)
    (snap : RAMSnapshot c.Rw.r) (s : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
    (hm : m ≤ c.qTot) (hBR : HndlAdvResBounded c.P_bh c.nIO corr m (c.evB oa))
    (hk_corr : c.k < c.nInst → corr c.k = false)
    (hI1 : c.inv1 m (c.p12 snap) s) (hR1 : c.reach1 m s)
    (hMem : ∀ a ∈ snap.touched, a < c.pack.S_R) (hDF : RAMDataFits c.w snap.data)
    (hs7 : snap.data.regs s7 = 0) :
    simulateQ (resHon c.ℓ) (Prod.map id (midToRes c.P_bh c.p12) <$>
        runRAMStage1Loop (W_chal₁ := MpSess c.ℓ Pt) c.w RAMMacros.none
          c.Rw.handlePreP (stepFuel c.w c.Rw.tPre c.Rw.tPreK c.ws.game) c.Rw.chDoneP c.Rw.tCD
          c.ws.game c.ws.cCh c.ws.cAOut oa m snap) =
      runProjStage1Res c.toWrapCtx (c.evB oa) m (c.p12 snap) ∧
    ∀ o ∈ support (simulateQ (resHon c.ℓ)
        (runRAMStage1Loop (W_chal₁ := MpSess c.ℓ Pt) c.w RAMMacros.none
          c.Rw.handlePreP (stepFuel c.w c.Rw.tPre c.Rw.tPreK c.ws.game) c.Rw.chDoneP c.Rw.tCD
          c.ws.game c.ws.cCh c.ws.cAOut oa m snap)),
      match o.2 with
      | .done _ sn => ∃ s', c.inv2 c.qTot (c.p12 sn) s' ∧ c.reach2 c.qTot s' ∧ (∀ a ∈ sn.touched, a < c.pack.S_R)
      | .paused gq sn cont =>
          c.k < c.nInst ∧ (∃ sid, gq = .inl (.inr (.startDR sid))) ∧ (BitCodec.encode gq).length ≤ c.nIO ∧
          (∀ a ∈ sn.touched, a < c.pack.S_R) ∧ RAMDataFits c.w sn.data ∧ sn.data.regs s7 = 0 ∧
          (∃ pv s', c.invP gq (c.p12 sn) pv s' ∧ c.reachP gq pv s') ∧
          ∃ corrP : ℕ → Bool, corrP c.k = false ∧
            ∀ a : { r : (BhG c.S c.ℓ).Range gq // c.P_bh gq r },
              HndlAdvResBounded c.P_bh c.nIO corrP c.qTot (c.evB (cont a.1)) := by
  induction oa using OracleComp.inductionOn generalizing corr m snap s with
  | pure bOut =>
      have hEqCD : simulateQ (resHon c.ℓ) (Prod.map id c.p12 <$> evPhase (Pt := Pt) c.w c.Rw.chDoneP c.Rw.tCD snap [bOut]) =
          c.evR c.R.chDoneP c.R.tCD (c.p12 snap) [bOut] := (c.honPh.2.1 m snap s bOut hm hI1 hR1 hMem).1
      refine ⟨?_, fun o ho => ?_⟩
      · dsimp only [runRAMStage1Loop, runProjStage1Res]
        simp only [simulateQ_pure, OracleComp.construct_pure, map_bind, map_pure, simulateQ_bind, Prod.map, id, midToRes]
        exact simulateQ_bind_proj12_eq hEqCD fun _ _ => rfl
      · dsimp only [runRAMStage1Loop] at ho
        simp only [OracleComp.construct_pure, simulateQ_bind, simulateQ_pure,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
        rcases ho with ⟨pr, hpr, rfl⟩
        have hprR := mem_support_proj12_of_eq hEqCD hpr
        obtain ⟨v, hvG, _, _, hI2'⟩ := c.toWrapCtx.supportPhaseOKG
          (c.pack.hCoupCD m (c.p12 snap) s bOut hm hI1 hR1) hprR
        obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := c.pack.hCD m (c.p12 snap) s bOut hm hI1 hR1 hMem
        exact ⟨s, hI2', c.pack.hReach.2.2.1 m s bOut hm hR1 v hvG,
          (post_of_stepAt_evalRAMPhase hH (support_restrictAnsPred_mono c.hHonSub _ _ hprR)).1⟩
  | query_bind q mx ih =>
      rcases q with u | gq
      · have hBR' := hndlAdvResBounded_unpack_inl hBR
        refine ⟨?_, fun o ho => ?_⟩
        · dsimp only [runRAMStage1Loop, runProjStage1Res]
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
            OracleComp.construct_query_bind, construct_query_bind_spec, map_bind]
          exact bind_congr fun r => (ih r corr m snap s hm (hBR' r) hk_corr hI1 hR1 hMem hDF hs7).1
        · dsimp only [runRAMStage1Loop] at ho
          rw [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_query_loc, mem_support_bind_iff] at ho
          rcases ho with ⟨r, _, hor⟩; exact (ih r corr m snap s hm (hBR' r) hk_corr hI1 hR1 hMem hDF hs7).2 o hor
      · obtain ⟨hPos, hLen, _, hBR'⟩ := hndlAdvResBounded_unpack_inr hBR
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨hStepEq, hStepSup⟩ := hndlPrefixWrap_factor_preStep c corr m' gq snap s
          (by omega) hLen hk_corr hI1 hR1 hMem hDF hs7
        refine ⟨?_, fun o ho => ?_⟩
        · dsimp only [runRAMStage1Loop, runProjStage1Res]
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
            OracleComp.construct_query_bind, construct_query_bind_spec]
          refine simulateQ_bind_proj12_eq hStepEq fun pr hpr => ?_
          obtain ⟨hDF', hs7', hPr⟩ := hStepSup pr hpr
          cases hOut : pr.1 with
          | nil => rw [hOut] at hPr; exact False.elim hPr
          | cons hd tl =>
              rw [hOut] at hPr
              cases hd with
              | true => simp only [simulateQ_pure, pure_bind]; rfl
              | false =>
                  obtain ⟨hGood, hkCorr', hMem', s', hI1', hR1'⟩ := hPr
                  dsimp only; rw [dite_pos_cls hGood]
                  have hIH := (ih (c.ws.game.decR gq tl) (targetCorrNext corr gq (c.ws.game.decR gq tl))
                    m' pr.2 s' (by omega) (by simpa using hBR' ⟨c.ws.game.decR gq tl, hGood⟩)
                    hkCorr' hI1' hR1' hMem' hDF' hs7').1
                  rw [simulateQ_map, map_eq_bind_pure_comp] at hIH; exact hIH
        · dsimp only [runRAMStage1Loop] at ho
          rw [OracleComp.construct_query_bind, simulateQ_bind, mem_support_bind_iff] at ho
          rcases ho with ⟨pr, hpr, ho'⟩
          obtain ⟨hDF', hs7', hPr⟩ := hStepSup pr hpr
          cases hOut : pr.1 with
          | nil => rw [hOut] at hPr; exact False.elim hPr
          | cons hd tl =>
              rw [hOut] at hPr ho'
              cases hd with
              | true =>
                  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho'; subst ho'
                  obtain ⟨hkLt, ⟨sid, hGqEq⟩, hMem', pv, s', hIP', hRP'⟩ := hPr
                  refine ⟨hkLt, ⟨sid, hGqEq⟩, hLen, hMem', hDF', hs7', ⟨pv, s', hIP', hRP'⟩,
                    corr, hk_corr hkLt, fun a => ?_⟩
                  have hTC : targetCorrNext corr gq a.1 = corr := by subst hGqEq; rfl
                  rw [← hTC]; exact hndlAdvResBounded_mono (m₁ := m') (by omega) (by simpa using hBR' a)
              | false =>
                  obtain ⟨hGood, hkCorr', hMem', s', hI1', hR1'⟩ := hPr
                  exact (ih (c.ws.game.decR gq tl) (targetCorrNext corr gq (c.ws.game.decR gq tl))
                    m' pr.2 s' (by omega) (by simpa using hBR' ⟨c.ws.game.decR gq tl, hGood⟩)
                    hkCorr' hI1' hR1' hMem' hDF' hs7').2 o ho'

private theorem hndlPrefixWrap_factor_res_paused (c : WrapExecCtx Pt)
    (hkLt : c.k < c.nInst) (gq : (BhG c.S c.ℓ).Domain)
    (sn : RAMSnapshot c.Rw.r) (cont : (BhG c.S c.ℓ).Range gq → OracleComp (unifSpec + BhG c.S c.ℓ) Bool)
    (hPau : ∃ sid, gq = .inl (.inr (.startDR sid))) (hLen : (BitCodec.encode gq).length ≤ c.nIO)
    (hMem' : ∀ a ∈ sn.touched, a < c.pack.S_R) (hDF' : RAMDataFits c.w sn.data) (hs7' : sn.data.regs s7 = 0)
    (pv : Option ℕ) (s' : (PrefixExecSigmaTy c.S c.ℓ Pt).denote)
    (hIP' : c.invP gq (c.p12 sn) pv s') (hRP' : c.reachP gq pv s')
    (corrP : ℕ → Bool) (hCorrPk : corrP c.k = false)
    (hBRcont : ∀ a : { r : (BhG c.S c.ℓ).Range gq // c.P_bh gq r },
      HndlAdvResBounded c.P_bh c.nIO corrP c.qTot (c.evB (cont a.1))) :
    simulateQ (resHon c.ℓ) (c.Rw.eval2Kernel c.w RAMMacros.none c.ws (.paused gq sn cont) c.flip c.qTot) =
      eval2ProjRes c.toWrapCtx c.qTot c.flip (midToRes c.P_bh c.p12 (.paused gq sn cont)) := by
  obtain ⟨hEqRes0, hResSup⟩ := c.honPh.2.2.1 gq sn pv s' hPau hLen hIP' hRP' hMem'
  have hEqRes : simulateQ (resHon c.ℓ) (Prod.map id c.p12 <$> evPhase (Pt := Pt) c.w c.Rw.resumeP c.Rw.tRes sn [c.flip]) =
      c.evR c.R.resumeP c.R.tRes (c.p12 sn) [c.flip] := hEqRes0
  dsimp only [TwoStageRAMTransducer.eval2Kernel, eval2ProjRes, midToRes]
  rw [simulateQ_bind]
  refine simulateQ_bind_proj12_eq hEqRes fun pr1 hpr1 => ?_
  obtain ⟨hDF1, hs7_1⟩ := hResSup hDF' pr1 hpr1
  have hpr1R := mem_support_proj12_of_eq hEqRes hpr1
  obtain ⟨v1, hR2_1, _, hDec1, hTight1, hI2_1⟩ :=
    c.toWrapCtx.supportPhaseOKGPred (c.pack.hCoupRes (c.p12 sn) pv s' gq c.flip hPau hLen hIP' hRP')
      (c.pack.hReach.2.2.2.1 gq pv s' c.flip hPau hLen hRP') hpr1R
  have hGood1 : c.P_bh gq (c.ws.game.decR gq pr1.1) := by rw [hDec1]; exact hndlBhGoodAns_of_tight hTight1
  obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := c.pack.hRes gq (c.p12 sn) pv s' c.flip hPau hLen hIP' hRP' hMem'
  have hMem1 := (post_of_stepAt_evalRAMPhase hH (support_restrictAnsPred_mono c.hHonSub _ _ hpr1R)).1
  rw [dite_pos_cls hGood1]
  have hL2 := hndlPrefixWrap_factor_loop2 c hkLt (cont (c.ws.game.decR gq pr1.1)) corrP c.qTot pr1.2 v1.2 le_rfl
    (hBRcont ⟨c.ws.game.decR gq pr1.1, hGood1⟩) hI2_1 hR2_1 hMem1 hDF1 (by rw [hs7_1, hs7', hCorrPk]; rfl)
  rw [← hL2.1, simulateQ_map, bind_map_left, simulateQ_bind]
  refine bind_congr_of_forall_mem_support _ fun pr2 hpr2 => ?_
  obtain ⟨m₂, hm₂, s₂, hI2_2, hR2_2, hMem2⟩ := hL2.2 pr2 hpr2
  have hEqFin2 : simulateQ (resHon c.ℓ)
      (Prod.map id c.p12 <$> evPhase (Pt := Pt) c.w c.Rw.finishP c.Rw.tFin pr2.2 [pr2.1, c.flip]) =
      c.evR c.R.finishP c.R.tFin (c.p12 pr2.2) [pr2.1, c.flip] := c.honPh.2.2.2.1 m₂ pr2.2 s₂ pr2.1 hm₂ hI2_2 hR2_2 hMem2
  dsimp only [Prod.map, id]; rw [simulateQ_bind]
  exact simulateQ_bind_proj12_eq hEqFin2 fun _ _ => rfl

/-- **Unified Step 4a + Step 5 (`hndlPrefixWrap_factor_res`):**
For ANY `B` whose `c.P_bh`-restricted tree satisfies `HndlAdvResBounded ... (fun _ => false)`,
`c.Rw.{eval1Kernel, eval2Kernel}` factors identically under `resHon c.ℓ` onto `eval1ProjRes`/`eval2ProjRes`. -/
private theorem hndlPrefixWrap_factor_res (c : WrapExecCtx Pt)
    (B : OracleComp (unifSpec + BhG c.S c.ℓ) Bool)
    (hBRes : HndlAdvResBounded c.P_bh c.nIO (fun _ => false) c.qTot (c.evB B)) :
    simulateQ (resHon c.ℓ)
        (Prod.map id (midToRes c.P_bh c.p12) <$> c.Rw.eval1Kernel c.w RAMMacros.none c.ws (fun _ => B) () c.qTot) =
      eval1ProjRes c.toWrapCtx c.qTot (c.evB B) ∧
    ∀ o ∈ support (simulateQ (resHon c.ℓ) (c.Rw.eval1Kernel c.w RAMMacros.none c.ws (fun _ => B) () c.qTot)),
      simulateQ (resHon c.ℓ) (c.Rw.eval2Kernel c.w RAMMacros.none c.ws o.2 c.flip c.qTot) =
        eval2ProjRes c.toWrapCtx c.qTot c.flip (midToRes c.P_bh c.p12 o.2) := by
  have hInitEq : simulateQ (resHon c.ℓ)
      (Prod.map id c.p12 <$> evPhase (Pt := Pt) c.w c.Rw.initP c.Rw.tInit (RAMSnapshot.empty c.Rw.r) []) =
      c.evR c.R.initP c.R.tInit (RAMSnapshot.empty c.R.r) [] := c.honPh.1.1
  have hInitSup : ∀ pr ∈ support (c.evR c.Rw.initP c.Rw.tInit (RAMSnapshot.empty c.Rw.r) []),
      RAMDataFits c.w pr.2.data ∧ pr.2.data.regs s7 = 0 ∧ (∀ a ∈ pr.2.touched, a < c.pack.S_R) ∧
      ∃ s₀, c.inv1 c.qTot (c.p12 pr.2) s₀ ∧ c.reach1 c.qTot s₀ := fun pr hpr => by
    obtain ⟨hDF₀, hs7₀⟩ := c.honPh.1.2 pr hpr
    obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := c.pack.hInit
    obtain ⟨hMem₀, hEx₀⟩ := post_of_stepAt_evalRAMPhase hH
      (support_restrictAnsPred_mono c.hHonSub _ _ (mem_support_proj12_of_eq hInitEq hpr))
    exact ⟨hDF₀, hs7₀, hMem₀, hEx₀⟩
  refine ⟨?_, fun o ho => ?_⟩
  · unfold TwoStageRAMTransducer.eval1Kernel eval1ProjRes
    dsimp only [WrapCtx.ws, prefixWire]
    rw [show (MainSecurity.nativeWire ()).encode () = [] from rfl, map_bind, simulateQ_bind]
    refine simulateQ_bind_proj12_eq hInitEq fun pr hpr => ?_
    obtain ⟨hDF₀, hs7₀, hMem₀, s₀, hI1₀, hR1₀⟩ := hInitSup pr hpr
    exact (hndlPrefixWrap_factor_loop1 c B (fun _ => false) c.qTot pr.2 s₀ le_rfl hBRes (fun _ => rfl)
      hI1₀ hR1₀ hMem₀ hDF₀ hs7₀).1
  · unfold TwoStageRAMTransducer.eval1Kernel at ho; dsimp only [WrapCtx.ws, prefixWire] at ho
    rw [show (MainSecurity.nativeWire ()).encode () = [] from rfl, simulateQ_bind, mem_support_bind_iff] at ho
    rcases ho with ⟨pr₀, hpr₀, ho1⟩
    obtain ⟨hDF₀, hs7₀, hMem₀, s₀, hI1₀, hR1₀⟩ := hInitSup pr₀ hpr₀
    have hMid := (hndlPrefixWrap_factor_loop1 c B (fun _ => false) c.qTot pr₀.2 s₀ le_rfl hBRes (fun _ => rfl)
      hI1₀ hR1₀ hMem₀ hDF₀ hs7₀).2 o ho1
    cases hm : o.2 with
    | done bOut sn =>
        rw [hm] at hMid; obtain ⟨s', hI2', hR2', hMem'⟩ := hMid
        dsimp only [TwoStageRAMTransducer.eval2Kernel, eval2ProjRes, midToRes, WrapCtx.ws, prefixWire]
        have hEqFin : simulateQ (resHon c.ℓ)
            (Prod.map id c.p12 <$> evPhase (Pt := Pt) c.w c.Rw.finishP c.Rw.tFin sn [bOut, c.flip]) =
            c.evR c.R.finishP c.R.tFin (c.p12 sn) [bOut, c.flip] :=
          c.honPh.2.2.2.1 c.qTot sn s' bOut le_rfl hI2' hR2' hMem'
        rw [simulateQ_bind]; exact simulateQ_bind_proj12_eq hEqFin fun _ _ => rfl
    | paused gq sn cont =>
        rw [hm] at hMid
        obtain ⟨hkLt, hPau, hLen, hMem', hDF', hs7', ⟨pv, s', hIP', hRP'⟩, corrP, hCorrPk, hBRcont⟩ := hMid
        exact hndlPrefixWrap_factor_res_paused c hkLt gq sn cont hPau hLen hMem' hDF' hs7' pv s' hIP' hRP'
          corrP hCorrPk hBRcont

/-- Zero-`whnf` phase lift equalities for `hndlPrefixRedGuarded` on `init`, `chDone`, `resume`, and
`finish` (using `hndlPrefixRedGuarded_*_congr` + `hndlPrefixRedGuarded_finish_eval` without ever
unfolding `castRed2Finish`). -/
private theorem hndlPrefixRedGuarded_lift_phases (c : WrapCtx Pt) :
    let f := e2eSessionReSampFn c.ℓ Pt c.w c.hw0
    let R_rs := reSampR2 f
      (hndlPrefixRedSemanticGuarded c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K c.qep c.MP.sp.decT c.MP.sp.encT
        c.b c.qStart c.qDR c.qInst c.k)
    (∀ ρ : Env [.unit], simulateQ (c.MP.sim (SessG c.ℓ)) (c.Rp.init.eval ρ) = R_rs.init.eval ρ) ∧
    (∀ ρ : Env [PrefixExecSigmaTy c.S c.ℓ Pt, .bool],
      simulateQ (c.MP.sim (SessG c.ℓ)) (c.Rp.chDone.eval ρ) = R_rs.chDone.eval ρ) ∧
    (∀ ρ : Env [PrefixExecSigmaTy c.S c.ℓ Pt, .opt .nat, .bool],
      simulateQ (c.MP.sim (SessG c.ℓ)) (c.Rp.resume.eval ρ) = R_rs.resume.eval ρ) ∧
    (∀ ρ : Env [PrefixExecSigmaTy c.S c.ℓ Pt, .bool, .bool],
      simulateQ (c.MP.sim (SessG c.ℓ)) (c.Rp.finish.eval ρ) = R_rs.finish.eval ρ) := by
  intro f R_rs
  let R_orig := (redsHalted (Pt := Pt) c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K c.qep c.MP.sp.decT c.MP.sp.encT
    c.b c.qStart c.qDR c.qInst).prefixRed c.k
  let R0_sat := withCodec2Sat c.w (reSampR2 f R_orig)
  obtain ⟨hInitL, _, hCDL, hResL, _, _⟩ :=
    simulateQ_liftPureRed2_phases (W := SessG c.ℓ) (I := reSampI (e2eSessionTargetIface c.ℓ Pt) f) c.MP R0_sat
  refine ⟨fun ρ => ?_, fun ρ => ?_, fun ρ => ?_, fun ρ => ?_⟩
  · refine ((hndlPrefixRedGuarded_init_congr c.S c.ℓ c.MP c.qep c.w c.hw0 c.b c.qStart c.qDR c.qInst c.k
      (fun σ cp => ∀ (hσ : σ = R_orig.σ),
        simulateQ (c.MP.sim (SessG c.ℓ)) ((hσ ▸ cp : Comp (atomicPureOps c.ℓ Pt) c.iface [.unit] (.prod .unit R_orig.σ)).eval ρ) =
        (reSampC f R_orig.init).eval ρ)).mpr fun hσ => by
      cases Subsingleton.elim hσ rfl
      dsimp only [haltedPurePrefixRed2Guarded, guardPurePrefixRed2, haltedPurePrefixRed2Sat]; exact hInitL ρ) rfl
  · refine ((hndlPrefixRedGuarded_chDone_congr c.S c.ℓ c.MP c.qep c.w c.hw0 c.b c.qStart c.qDR c.qInst c.k
      (fun σ cp => ∀ (hσ : σ = R_orig.σ) (ρ' : Env [R_orig.σ, .bool]),
        simulateQ (c.MP.sim (SessG c.ℓ)) ((hσ ▸ cp : Comp (atomicPureOps c.ℓ Pt) c.iface [R_orig.σ, .bool]
          (prefixCtxT (ℓ := c.ℓ) (Pt := Pt))).eval ρ') = (reSampC f R_orig.chDone).eval ρ')).mpr fun hσ ρ' => by
      cases Subsingleton.elim hσ rfl
      dsimp only [haltedPurePrefixRed2Guarded, guardPurePrefixRed2, haltedPurePrefixRed2Sat]; exact hCDL ρ') rfl ρ
  · refine ((hndlPrefixRedGuarded_resume_congr c.S c.ℓ c.MP c.qep c.w c.hw0 c.b c.qStart c.qDR c.qInst c.k
      (fun σ π cp => ∀ (hσ : σ = R_orig.σ) (hπ : π = R_orig.π) (ρ' : Env [R_orig.σ, R_orig.π, .bool]),
        simulateQ (c.MP.sim (SessG c.ℓ)) ((hσ ▸ hπ ▸ cp : Comp (atomicPureOps c.ℓ Pt) c.iface [R_orig.σ, R_orig.π, .bool]
          (.prod c.CdSat.R R_orig.σ)).eval ρ') = (reSampC f R_orig.resume).eval ρ')).mpr fun hσ hπ ρ' => by
      cases Subsingleton.elim hσ rfl; cases Subsingleton.elim hπ rfl
      dsimp only [haltedPurePrefixRed2Guarded, guardPurePrefixRed2, haltedPurePrefixRed2Sat]; exact hResL ρ') rfl rfl ρ
  · rw [hndlPrefixRedGuarded_finish_eval]
    have hA := sim_ansOK_raw (SessG c.ℓ) c.MP (reSampI (e2eSessionTargetIface c.ℓ Pt) f)
    exact (congrArg (simulateQ (c.MP.sim (SessG c.ℓ)))
      (Comp.inlR_eval (Rt := e2eRest c.ℓ Pt (SessG c.ℓ)) _ ρ)).trans (simulateQ_liftC_eval hA _ ρ)


section RunFuelLoc
variable {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S} {ι : Type} {T : OracleSpec ι}
  {I : Iface S T} {κ : Type} {G : OracleSpec κ} {C : _root_.ReductionDsl.GameCodec S G} {σ : Ty S} {α : Type}

private theorem runFuel_pure_loc (handle : Comp O I [σ, C.Q] (.prod C.R σ)) (d a : α) (fuel : ℕ) (s : σ.denote) :
    runFuel (C := C) handle d (pure a) fuel s = pure (a, s) := by simp [runFuel]

private theorem runFuel_query_bind_inl_loc (handle : Comp O I [σ, C.Q] (.prod C.R σ)) (d : α)
    (u : unifSpec.Domain) (mx : unifSpec.Range u → OracleComp (unifSpec + G) α) (fuel : ℕ) (s : σ.denote) :
    runFuel (C := C) handle d
      ((liftM (OracleSpec.query (spec := unifSpec + G) (.inl u)) : OracleComp (unifSpec + G) _) >>= mx) fuel s =
    (I.fwdU u >>= fun v => runFuel (C := C) handle d (mx v) fuel s) :=
  congrFun (congrFun (construct_query_bind_spec (spec := unifSpec + G)
    (β := ℕ → σ.denote → OracleComp T (α × σ.denote)) _ _ (Sum.inl u) mx) fuel) s

private theorem runFuel_query_bind_inr_succ_loc (handle : Comp O I [σ, C.Q] (.prod C.R σ)) (d : α)
    (gq : G.Domain) (mx : G.Range gq → OracleComp (unifSpec + G) α) (m' : ℕ) (s : σ.denote) :
    runFuel (C := C) handle d
      ((liftM (OracleSpec.query (spec := unifSpec + G) (.inr gq)) : OracleComp (unifSpec + G) _) >>= mx) (m' + 1) s =
    (handle.eval (.cons s (.cons (C.qenc gq) .nil)) >>= fun p =>
      runFuel (C := C) handle d (mx (C.rdec gq p.1)) m' p.2) :=
  congrFun (congrFun (construct_query_bind_spec (spec := unifSpec + G)
    (β := ℕ → σ.denote → OracleComp T (α × σ.denote)) _ _ (Sum.inr gq) mx) (m' + 1)) s

end RunFuelLoc

private theorem left_touched_of_stepAt (cb : WrapBundleCtx Pt)
    {p : RAMProgram numRegs} {fuel Q S : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Post : List Bool → RAMSnapshot numRegs → Prop}
    (hH : RAMPhaseHaltsStepAt (MpSess cb.ℓ Pt) cb.w p fuel Q S cb.ctx.ansChal
      (fun t => ∀ a ∈ t, a < cb.pack.S_R) Post snap bs)
    {pr : List Bool × RAMSnapshot numRegs}
    (hpr : pr ∈ support (simulateQ cb.evM (simulateQ (resHon cb.ℓ) (evPhase (Pt := Pt) cb.w p fuel snap bs)))) :
    ∀ a ∈ pr.2.touched, a < cb.pack.S_R :=
  (post_of_stepAt_evalRAMPhase hH
    (support_restrictAnsPred_mono cb.ctx.hHonSub _ _ (mem_support_of_mem_support_simulateQ _ _ hpr))).1

private theorem WrapBundleCtx.revDh_rs_eval (cb : WrapBundleCtx Pt)
    (s : (PrefixExecSigmaTy cb.S cb.ℓ Pt).denote) :
    let gq : (BhG cb.S cb.ℓ).Domain := .inl (.inl .revealDhSecrets)
    let q0 := cb.ctx.Cd.qenc gq
    OptionT.lift (simulateQ (resSess cb.ℓ) (cb.R_rs.handlePost.eval (.cons s (.cons q0 .nil)))) =
      pure (cb.dhRespE.eval (.cons s (.cons q0 .nil)), s) ∧
    OptionT.lift (simulateQ (resSess cb.ℓ) (cb.R_rs.handlePre.eval (.cons s (.cons q0 .nil)))) =
      pure (.inl (cb.dhRespE.eval (.cons s (.cons q0 .nil)), s)) := by
  intro gq q0
  have hT : cb.isRevE.eval (.cons s (.cons q0 .nil)) = true := by rw [isRevealDhSecretsE2EE_eval]; rfl
  have hLiftPure : ∀ {α : Type} {m : OracleComp (unifSpec + SessGA cb.ℓ) α} {x : α}, m = pure x →
      OptionT.lift (simulateQ (resSess cb.ℓ) m) = pure x := fun h =>
    (congrArg OptionT.lift ((congrArg (simulateQ (resSess cb.ℓ)) h).trans (simulateQ_pure _ _))).trans (OptionT.lift_pure _)
  refine ⟨hLiftPure ?_, hLiftPure ?_⟩
  · change (if cb.isRevE.eval (.cons s (.cons q0 .nil)) = true then pure (cb.dhRespE.eval (.cons s (.cons q0 .nil)), s) else _) = _
    rw [hT]; rfl
  · change (if cb.isRevE.eval (.cons s (.cons q0 .nil)) = true then pure (Sum.inl (cb.dhRespE.eval (.cons s (.cons q0 .nil)), s)) else _) = _
    rw [hT]; rfl

private theorem hndlPrefixWrap_revDh_post_step (cb : WrapBundleCtx Pt)
    (m' : ℕ) (snap : RAMSnapshot numRegs) (s : (PrefixExecSigmaTy cb.S cb.ℓ Pt).denote)
    (hm : m' < cb.ctx.qTot) (hLen : (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG cb.S cb.ℓ).Domain)).length ≤ cb.ctx.nIO)
    (hI2 : cb.ctx.inv2 (m' + 1) snap s) (hR2 : cb.ctx.reach2 (m' + 1) s)
    (hMem : ∀ a ∈ snap.touched, a < cb.pack.S_R) :
    let gq : (BhG cb.S cb.ℓ).Domain := .inl (.inl .revealDhSecrets)
    ∃ snap',
      OptionT.lift (simulateQ cb.evM (cb.ctx.evR (cb.ctx.revPost)
        (cb.ctx.postF gq) snap (BitCodec.encode gq))) =
        pure (BitCodec.encode (extractDhSecretsResp cb.S cb.ℓ Pt cb.ctx.nDh s), snap') ∧
      OptionT.lift (simulateQ (resSess cb.ℓ) (cb.R_rs.handlePost.eval (.cons s (.cons (cb.ctx.Cd.qenc gq) .nil)))) =
        pure (cb.dhRespE.eval (.cons s (.cons (cb.ctx.Cd.qenc gq) .nil)), s) ∧
      cb.ctx.revDhAns s = cb.ctx.Cd.rdec gq (cb.dhRespE.eval (.cons s (.cons (cb.ctx.Cd.qenc gq) .nil))) ∧
      cb.ctx.P_bh gq (cb.ctx.revDhAns s) ∧ cb.ctx.inv2 m' snap' s ∧ (∀ a ∈ snap'.touched, a < cb.pack.S_R) := by
  intro gq
  obtain ⟨hGood, hAns, snap', hEvRev, hI2', hMem'⟩ :=
    cb.ctx.revDhPost_spec_aux cb.pack cb.hNE cb.hnDhIO cb.hFitNIO m' snap s hm hLen hI2 hR2 hMem
  exact ⟨snap', by rw [WrapCtx.evR, hEvRev, simulateQ_pure, simulateQ_pure, OptionT.lift_pure],
    (cb.revDh_rs_eval s).1,
    hAns.trans (rdec_dhSecretsGameRespE2EE cb.S cb.ℓ cb.MP_b.P cb.MP_b.sP.C cb.MP_b.sP.K
      cb.MP_b.sP.decT cb.MP_b.sP.encT cb.ctx.nDh s _).symm, hGood, hI2', hMem'⟩

private theorem hndlPrefixWrap_revDh_pre_step (cb : WrapBundleCtx Pt)
    (m' : ℕ) (snap : RAMSnapshot numRegs) (s : (PrefixExecSigmaTy cb.S cb.ℓ Pt).denote)
    (hm : m' < cb.ctx.qTot) (hLen : (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG cb.S cb.ℓ).Domain)).length ≤ cb.ctx.nIO)
    (hI1 : cb.ctx.inv1 (m' + 1) snap s) (hR1 : cb.ctx.reach1 (m' + 1) s)
    (hMem : ∀ a ∈ snap.touched, a < cb.pack.S_R) :
    let gq : (BhG cb.S cb.ℓ).Domain := .inl (.inl .revealDhSecrets)
    ∃ snap',
      OptionT.lift (simulateQ cb.evM (cb.ctx.evR (cb.ctx.revPre)
        (cb.ctx.preF gq) snap (BitCodec.encode gq))) =
        pure (false :: BitCodec.encode (extractDhSecretsResp cb.S cb.ℓ Pt cb.ctx.nDh s), snap') ∧
      OptionT.lift (simulateQ (resSess cb.ℓ) (cb.R_rs.handlePre.eval (.cons s (.cons (cb.ctx.Cd.qenc gq) .nil)))) =
        pure (.inl (cb.dhRespE.eval (.cons s (.cons (cb.ctx.Cd.qenc gq) .nil)), s)) ∧
      cb.ctx.revDhAns s = cb.ctx.Cd.rdec gq (cb.dhRespE.eval (.cons s (.cons (cb.ctx.Cd.qenc gq) .nil))) ∧
      cb.ctx.P_bh gq (cb.ctx.revDhAns s) ∧ cb.ctx.inv1 m' snap' s ∧ (∀ a ∈ snap'.touched, a < cb.pack.S_R) := by
  intro gq
  obtain ⟨hGood, hAns, snap', hEvRev, hI1', hMem'⟩ :=
    cb.ctx.revDhPre_spec_aux cb.pack cb.hNE cb.hnDhIO cb.hFitNIO m' snap s hm hLen hI1 hR1 hMem
  exact ⟨snap', by rw [WrapCtx.evR, hEvRev, simulateQ_pure, simulateQ_pure, OptionT.lift_pure],
    (cb.revDh_rs_eval s).2,
    hAns.trans (rdec_dhSecretsGameRespE2EE cb.S cb.ℓ cb.MP_b.P cb.MP_b.sP.C cb.MP_b.sP.K
      cb.MP_b.sP.decT cb.MP_b.sP.encT cb.ctx.nDh s _).symm, hGood, hI1', hMem'⟩

/-- Stage-2 loop coupling (`runProjStage2Res` ↔ `runFuel cb.R_rs.handlePost`). -/
private theorem hndlPrefixWrap_proj_coup_loop2 (cb : WrapBundleCtx Pt)
    (oa : OracleComp (unifSpec + BhG cb.S cb.ℓ) Bool) (corr : ℕ → Bool) (m : ℕ)
    (snap : RAMSnapshot numRegs) (s : (PrefixExecSigmaTy cb.S cb.ℓ Pt).denote)
    (hm : m ≤ cb.ctx.qTot) (hBR : HndlAdvResBounded cb.ctx.P_bh cb.ctx.nIO corr m (cb.ctx.evB oa))
    (hI2 : cb.ctx.inv2 m snap s) (hR2 : cb.ctx.reach2 m s)
    (hMem : ∀ a ∈ snap.touched, a < cb.pack.S_R) :
    let hPost_rs : Comp (atomicE2EOps cb.ℓ cb.MP_b.P cb.MP_b.sP.C cb.MP_b.sP.K cb.MP_b.sP.decT cb.MP_b.sP.encT)
        (reSampI (e2eSessionTargetIface cb.ℓ Pt) (e2eSessionReSampFn cb.ℓ Pt cb.w cb.ctx.hw0))
        [PrefixExecSigmaTy cb.S cb.ℓ Pt, cb.ctx.Cd.Q] (.prod cb.ctx.Cd.R (PrefixExecSigmaTy cb.S cb.ℓ Pt)) :=
      cb.R_rs.handlePost
    Coup (fun (p : Bool × RAMSnapshot numRegs) (q : Bool × (PrefixExecSigmaTy cb.S cb.ℓ Pt).denote) =>
        p.1 = q.1 ∧ ∃ m' ≤ cb.ctx.qTot, cb.ctx.inv2 m' p.2 q.2 ∧ cb.ctx.reach2 m' q.2)
      (OptionT.lift (simulateQ cb.evM (runProjStage2Res cb.ctx (cb.ctx.evB oa) m snap)))
      (OptionT.lift (simulateQ (resSess cb.ℓ) (runFuel (C := cb.ctx.Cd) hPost_rs false oa m s))) := by
  intro hPost_rs
  induction oa using OracleComp.inductionOn generalizing corr m snap s with
  | pure bOut =>
      rw [runFuel_pure_loc]
      simp only [runProjStage2Res, OracleComp.construct_pure, simulateQ_pure, OptionT.lift_pure]
      exact Coup.pure ⟨rfl, m, hm, hI2, hR2⟩
  | query_bind q mx ih =>
      rcases q with u | gq
      · have hBR' := hndlAdvResBounded_unpack_inl hBR
        rw [runFuel_query_bind_inl_loc]; dsimp only [runProjStage2Res]
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred, construct_query_bind_spec, OptionT.lift_bind]
        have hU : Coup (· = ·) (OptionT.lift (cb.evM (.inl u)))
            (OptionT.lift (simulateQ (resSess cb.ℓ)
              ((reSampI (e2eSessionTargetIface cb.ℓ Pt) (e2eSessionReSampFn cb.ℓ Pt cb.w cb.ctx.hw0)).fwdU u))) := by
          dsimp only [WrapBundleCtx.evM, evalMPrimHonest, restrictAnsPred, reSampI, e2eSessionTargetIface]
          exact Coup.refl _
        exact hU.bind fun v₁ v₂ hv => by subst hv; exact ih v₁ corr m snap s hm (hBR' v₁) hI2 hR2 hMem
      · obtain ⟨hPos, hLen, _, hBR'⟩ := hndlAdvResBounded_unpack_inr hBR
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [runFuel_query_bind_inr_succ_loc]; dsimp only [runProjStage2Res]
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind, construct_query_bind_spec, OptionT.lift_bind]
        by_cases hRev : gq = .inl (.inl .revealDhSecrets)
        · subst hRev; simp only [isRevealDhSecretsQ_revDh, ↓reduceIte]
          obtain ⟨snap', hStepL, hStepR, hDecEq, hGood, hI2', hMem'⟩ :=
            hndlPrefixWrap_revDh_post_step cb m' snap s (by omega) hLen hI2 hR2 hMem
          refine coup_of_eq_both (by rw [hStepL, pure_bind, dite_pos_cls hGood]; rfl)
            (by change (OptionT.lift (simulateQ (resSess cb.ℓ) (cb.R_rs.handlePost.eval
                  (.cons s (.cons (cb.ctx.Cd.qenc (.inl (.inl .revealDhSecrets))) .nil)))) >>= _) = _
                rw [hStepR]
                exact (pure_bind _ _).trans (congrArg (fun a => OptionT.lift (simulateQ (resSess cb.ℓ)
                  (runFuel (C := cb.ctx.Cd) hPost_rs false (mx a) m' s))) hDecEq.symm))
            (ih (cb.ctx.revDhAns s) corr m' snap' s (by omega)
              (by simpa [targetCorrNext] using hBR' ⟨cb.ctx.revDhAns s, hGood⟩) hI2' (hndlPrefixReach2_step_down hR2) hMem')
        · simp only [isRevealDhSecretsQ_eq_false hRev, Bool.false_eq_true, ↓reduceIte]
          have hm' : m' < cb.b.q_total + cb.qStart + ∑ i ∈ Finset.range cb.qStart, cb.qs i := by
            change m' + 1 ≤ cb.b.q_total + cb.qStart + ∑ i ∈ Finset.range cb.qStart, cb.qs i at hm; omega
          have hC0 := cb.coupOKGPred (cb.pack.hCoupPost m' gq snap s hLen hm' hI2 hR2)
            (Q := fun q => cb.ctx.reach2 m' q.2) (cb.pack.hReach.2.2.2.2 m' gq s hLen hm' hR2)
          have hLeftProp : ∀ pr ∈ support (simulateQ cb.evM (cb.ctx.evR cb.ctx.R.handlePostP (cb.ctx.postF gq) snap (BitCodec.encode gq))),
              (∀ a ∈ pr.2.touched, a < cb.pack.S_R) ∧ cb.ctx.P_bh gq (cb.ctx.ws.game.decR gq pr.1) := fun pr hpr => by
            obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := cb.pack.hPost m' snap s gq hm' hI2 hR2 hMem hLen
            obtain ⟨v, _, hvH, _, hDec, _⟩ := cb.ctx.supportPhaseOKG
              (cb.pack.hCoupPost m' gq snap s hLen hm' hI2 hR2) (mem_support_of_mem_support_simulateQ _ _ hpr)
            exact ⟨left_touched_of_stepAt cb hH hpr,
              by rw [hDec]; exact hndlBhGoodAns_of_tight (cb.pack.hPostHonAns m' gq s hLen hm' hR2 v hvH)⟩
          have hC1 := coup_strengthen_left hC0 hLeftProp
          rw [(cb.satQencEq s gq (instsLenLeHndl_of_reach2 hR2) hRev).2] at hC1
          have hBindMap :
              (OptionT.lift (simulateQ (resSess cb.ℓ) (hPost_rs.eval (.cons s (.cons (cb.ctx.Cd.qenc gq) .nil)))) >>= fun p =>
                OptionT.lift (simulateQ (resSess cb.ℓ)
                  (runFuel (C := cb.ctx.Cd) hPost_rs false (mx (cb.ctx.Cd.rdec gq p.1)) m' p.2))) =
              (OptionT.lift ((fun p => (cb.ctx.CdSat.rdec gq p.1, p.2)) <$>
                  simulateQ (resSess cb.ℓ) (cb.R_rs.handlePost.eval (.cons s (.cons (cb.ctx.Cd.qenc gq) .nil)))) >>= fun q =>
                OptionT.lift (simulateQ (resSess cb.ℓ)
                  (runFuel (C := cb.ctx.Cd) hPost_rs false (mx q.1) m' q.2))) := by
            rw [← OptionT.lift_bind, ← OptionT.lift_bind, bind_map_left]; rfl
          rw [hBindMap]
          refine hC1.bind fun pr q hRel => ?_
          obtain ⟨⟨hMem', hGood⟩, ⟨_, hDecEq, hI2'⟩, hR2'⟩ := hRel
          rw [dite_pos_cls hGood, hDecEq]
          exact ih q.1 (targetCorrNext corr gq q.1) m' pr.2 q.2 (by omega)
            (by rw [← hDecEq]; simpa using hBR' ⟨cb.ctx.ws.game.decR gq pr.1, hGood⟩) hI2' hR2' hMem'

private def HndlMidRel (cb : WrapBundleCtx Pt)
    (m₁ : RAMTransducerMid (specAnsPred (BhG cb.S cb.ℓ) cb.ctx.P_bh) Bool numRegs)
    (m₂ : _root_.ReductionDsl.Mid (BhG cb.S cb.ℓ) Bool (Option ℕ) (PrefixExecSigmaTy cb.S cb.ℓ Pt).denote PrefixCtx) :
    Prop :=
  (∃ bOut snap sOut, m₁ = .done bOut snap ∧ m₂ = .done bOut sOut ∧
    cb.ctx.inv2 cb.ctx.qTot snap sOut ∧ cb.ctx.reach2 cb.ctx.qTot sOut ∧ (∀ a ∈ snap.touched, a < cb.pack.S_R)) ∨
  (∃ gq snap ch pv sP mx corrP,
    m₁ = .paused gq snap (fun a => cb.ctx.evB (mx a.1)) ∧ m₂ = .paused gq ch pv sP mx ∧
    (∃ sid, gq = .inl (.inr (.startDR sid))) ∧ (BitCodec.encode gq).length ≤ cb.ctx.nIO ∧
    cb.ctx.invP gq snap pv sP ∧ cb.ctx.reachP gq pv sP ∧ (∀ a ∈ snap.touched, a < cb.pack.S_R) ∧
    ∀ a : { r : (BhG cb.S cb.ℓ).Range gq // cb.ctx.P_bh gq r },
      HndlAdvResBounded cb.ctx.P_bh cb.ctx.nIO corrP cb.ctx.qTot (cb.ctx.evB (mx a.1)))

private theorem hndlPrefixWrap_proj_coup_midEq (cb : WrapBundleCtx Pt)
    {m₁ : RAMTransducerMid (specAnsPred (BhG cb.S cb.ℓ) cb.ctx.P_bh) Bool numRegs}
    {m₂ : _root_.ReductionDsl.Mid (BhG cb.S cb.ℓ) Bool (Option ℕ) (PrefixExecSigmaTy cb.S cb.ℓ Pt).denote PrefixCtx}
    (hM : HndlMidRel cb m₁ m₂) :
    simulateQ cb.evM (eval2ProjRes cb.ctx cb.ctx.qTot cb.flip m₁) =
      simulateQ (resSess cb.ℓ) (cb.R_rs.eval2 m₂ cb.flip cb.ctx.qTot false) := by
  obtain ⟨_, _, hLiftRes, hLiftFin⟩ := hndlPrefixRedGuarded_lift_phases cb.ctx
  have hFinCoup : ∀ m₂' snap sOut bOut, m₂' ≤ cb.ctx.qTot → cb.ctx.inv2 m₂' snap sOut → cb.ctx.reach2 m₂' sOut →
      Coup (· = ·)
        (OptionT.lift (simulateQ cb.evM (cb.ctx.evR cb.ctx.R.finishP cb.ctx.R.tFin snap [bOut, cb.flip])) >>= fun pr =>
          pure (cb.ctx.ws.cOut.decodeOut pr.1))
        (OptionT.lift (simulateQ (resSess cb.ℓ) (cb.R_rs.finish.eval (.cons sOut (.cons bOut (.cons cb.flip .nil)))))) :=
    fun m₂' snap sOut bOut hm₂ hI2 hR2 => by
      have hC := cb.coupOKG (cb.pack.hCoupFin m₂' snap sOut bOut cb.flip hm₂ hI2 hR2)
      rw [id_map] at hC
      have hC' := coup_eq_right hC (congrArg OptionT.lift (congrArg (simulateQ (resSess cb.ℓ))
        (hLiftFin (.cons sOut (.cons bOut (.cons cb.flip .nil))))))
      exact coup_of_eq_right (bind_pure _).symm (hC'.bind fun _ _ ho => Coup.pure ho)
  refine optionT_lift_inj false (Coup.eq ?_)
  rcases hM with ⟨bOut, snap, sOut, rfl, rfl, hI2, hR2, _⟩ |
      ⟨gq, snap, ch, pv, sP, mx, corrP, rfl, rfl, hPau, hLen, hIP, hRP, hMem, hBRmx⟩
  · dsimp only [eval2ProjRes, TwoStageCostedReduction.eval2]
    rw [pure_bind, simulateQ_bind, OptionT.lift_bind]
    simpa only [simulateQ_pure, OptionT.lift_pure] using hFinCoup cb.ctx.qTot snap sOut bOut le_rfl hI2 hR2
  · dsimp only [eval2ProjRes, TwoStageCostedReduction.eval2]
    simp only [simulateQ_bind, OptionT.lift_bind]
    have hCRes0 := cb.coupOKGPred (cb.pack.hCoupRes snap pv sP gq cb.flip hPau hLen hIP hRP)
      (Q := fun q => cb.ctx.reach2 cb.ctx.qTot q.2) (cb.pack.hReach.2.2.2.1 gq pv sP cb.flip hPau hLen hRP)
    obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := cb.pack.hRes gq snap pv sP cb.flip hPau hLen hIP hRP hMem
    let rMapRes : (cb.ctx.CdSat.R.prod (PrefixExecSigmaTy cb.S cb.ℓ Pt)).denote →
        (BhG cb.S cb.ℓ).Range gq × (PrefixExecSigmaTy cb.S cb.ℓ Pt).denote :=
      fun p => (cb.ctx.CdSat.rdec gq p.1, p.2)
    have hCRes1 := coup_eq_right (coup_strengthen_left hCRes0 fun pr hpr => left_touched_of_stepAt cb hH hpr)
      (congrArg (fun m => OptionT.lift (rMapRes <$> simulateQ (resSess cb.ℓ) m))
        (hLiftRes (.cons sP (.cons pv (.cons cb.flip .nil)))))
    have hBindRes :
        (OptionT.lift (simulateQ (resSess cb.ℓ) (cb.R_rs.resume.eval (.cons sP (.cons pv (.cons cb.flip .nil))))) >>=
          fun x => OptionT.lift (simulateQ (resSess cb.ℓ)
            (runFuel (C := cb.ctx.Cd) cb.R_rs.handlePost false
              (mx (cb.ctx.Cd.rdec gq x.1)) cb.ctx.qTot x.2)) >>=
          fun y => OptionT.lift (simulateQ (resSess cb.ℓ)
            (cb.R_rs.finish.eval (.cons y.2 (.cons y.1 (.cons cb.flip .nil)))))) =
        (OptionT.lift (rMapRes <$> simulateQ (resSess cb.ℓ)
            (cb.R_rs.resume.eval (.cons sP (.cons pv (.cons cb.flip .nil))))) >>= fun q =>
          OptionT.lift (simulateQ (resSess cb.ℓ)
            (runFuel (C := cb.ctx.Cd) cb.R_rs.handlePost false (mx q.1) cb.ctx.qTot q.2) >>= fun y =>
            simulateQ (resSess cb.ℓ) (cb.R_rs.finish.eval (.cons y.2 (.cons y.1 (.cons cb.flip .nil)))))) := by
      simp only [← OptionT.lift_bind, bind_map_left]; rfl
    refine coup_of_eq_right hBindRes (hCRes1.bind fun pr1 q1 hRel1 => ?_)
    obtain ⟨hMem1, ⟨_, hDec1, hTight1, hI2_1⟩, hR2_1⟩ := hRel1
    have hGood1 : cb.ctx.P_bh gq (cb.ctx.ws.game.decR gq pr1.1) := by rw [hDec1]; exact hndlBhGoodAns_of_tight hTight1
    rw [dite_pos_cls hGood1, hDec1]; simp only [simulateQ_bind, OptionT.lift_bind]
    refine (hndlPrefixWrap_proj_coup_loop2 cb (mx q1.1) corrP cb.ctx.qTot pr1.2 q1.2 le_rfl
      (by rw [← hDec1]; simpa using hBRmx ⟨cb.ctx.ws.game.decR gq pr1.1, hGood1⟩) hI2_1 hR2_1 hMem1).bind
      fun pr2 q2 hRel2 => ?_
    obtain ⟨hbEq, m₂, hm₂, hI2_2, hR2_2⟩ := hRel2
    rw [hbEq]; simpa only [simulateQ_pure, OptionT.lift_pure] using hFinCoup m₂ pr2.2 q2.2 q2.1 hm₂ hI2_2 hR2_2

private def hndlFinishMid (cb : WrapBundleCtx Pt)
    (mid : _root_.ReductionDsl.Mid (BhG cb.S cb.ℓ) Bool cb.R_rs.π.denote cb.R_rs.σ.denote PrefixCtx) :
    OracleComp (unifSpec + SessGA cb.ℓ)
      (PrefixCtx × _root_.ReductionDsl.Mid (BhG cb.S cb.ℓ) Bool cb.R_rs.π.denote cb.R_rs.σ.denote PrefixCtx) :=
  match mid with
  | .done bOut sOut => cb.R_rs.chDone.eval (.cons sOut (.cons bOut .nil)) >>= fun ch => pure (ch, .done bOut sOut)
  | .paused t ch pv sP cont => pure (ch, .paused t ch pv sP cont)

private theorem hndlPrefixWrap_proj_coup_loop1 (cb : WrapBundleCtx Pt)
    (oa : OracleComp (unifSpec + BhG cb.S cb.ℓ) Bool) (corr : ℕ → Bool) (m : ℕ)
    (snap : RAMSnapshot numRegs) (s : (PrefixExecSigmaTy cb.S cb.ℓ Pt).denote)
    (hm : m ≤ cb.ctx.qTot) (hBR : HndlAdvResBounded cb.ctx.P_bh cb.ctx.nIO corr m (cb.ctx.evB oa))
    (hI1 : cb.ctx.inv1 m snap s) (hR1 : cb.ctx.reach1 m s)
    (hMem : ∀ a ∈ snap.touched, a < cb.pack.S_R) :
    Coup (fun o₁ o₂ => o₁.1 = o₂.1 ∧ HndlMidRel cb o₁.2 o₂.2)
      (OptionT.lift (simulateQ cb.evM (runProjStage1Res cb.ctx (cb.ctx.evB oa) m snap)))
      (OptionT.lift (simulateQ (resSess cb.ℓ) (cb.R_rs.run1 false oa m s >>= hndlFinishMid cb))) := by
  obtain ⟨_, hLiftCD, _, _⟩ := hndlPrefixRedGuarded_lift_phases cb.ctx
  induction oa using OracleComp.inductionOn generalizing corr m snap s with
  | pure bOut =>
      dsimp only [runProjStage1Res, TwoStageCostedReduction.run1, hndlFinishMid]
      simp only [OracleComp.construct_pure, simulateQ_bind, simulateQ_pure, OptionT.lift_bind]
      have hCCD0 := cb.coupOKGPred (cb.pack.hCoupCD m snap s bOut hm hI1 hR1)
        (Q := fun _ => cb.ctx.reach2 cb.ctx.qTot s) (cb.pack.hReach.2.2.1 m s bOut hm hR1)
      rw [id_map] at hCCD0
      obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := cb.pack.hCD m snap s bOut hm hI1 hR1 hMem
      have hCCD1 := coup_eq_right (coup_strengthen_left hCCD0 fun pr hpr => left_touched_of_stepAt cb hH hpr)
        (congrArg OptionT.lift (congrArg (simulateQ (resSess cb.ℓ)) (hLiftCD (.cons s (.cons bOut .nil)))))
      have hMapR : OptionT.lift (simulateQ (resSess cb.ℓ) (pure (Mid.done bOut s) >>= hndlFinishMid cb)) =
          (OptionT.lift (simulateQ (resSess cb.ℓ) (cb.R_rs.chDone.eval (.cons s (.cons bOut .nil)))) >>=
            fun ch => pure (ch, Mid.done bOut s)) := by
        refine (congrArg (fun m => OptionT.lift (simulateQ (resSess cb.ℓ) m)) (pure_bind _ _)).trans ?_
        dsimp only [hndlFinishMid]; rw [simulateQ_bind, OptionT.lift_bind]
        exact bind_congr fun ch => (congrArg OptionT.lift (simulateQ_pure _ _)).trans (OptionT.lift_pure _)
      refine coup_of_eq_right hMapR (hCCD1.bind fun pr ch hRel => ?_)
      obtain ⟨hMem', ⟨hChEq, hI2'⟩, hR2'⟩ := hRel
      simp only [OptionT.lift_pure]
      exact Coup.pure ⟨hChEq, Or.inl ⟨bOut, pr.2, s, rfl, rfl, hI2', hR2', hMem'⟩⟩
  | query_bind q mx ih =>
      rcases q with u | gq
      · have hBR' := hndlAdvResBounded_unpack_inl hBR
        dsimp only [runProjStage1Res, TwoStageCostedReduction.run1]
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred, bind_assoc,
          OracleComp.construct_query_bind, construct_query_bind_spec, OptionT.lift_bind]
        have hU : Coup (· = ·) (OptionT.lift (cb.evM (.inl u))) (OptionT.lift (resSess cb.ℓ (.inl u))) := by
          dsimp only [WrapBundleCtx.evM, evalMPrimHonest, restrictAnsPred]; exact Coup.refl _
        exact hU.bind fun v₁ v₂ hv => by
          subst hv
          exact coup_of_eq_right
            ((OptionT.lift_bind _ _).symm.trans (congrArg OptionT.lift (simulateQ_bind _ _ _).symm))
            (ih v₁ corr m snap s hm (hBR' v₁) hI1 hR1 hMem)
      · obtain ⟨hPos, hLen, _, hBR'⟩ := hndlAdvResBounded_unpack_inr hBR
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        dsimp only [runProjStage1Res, TwoStageCostedReduction.run1]
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
          OracleComp.construct_query_bind, construct_query_bind_spec, OptionT.lift_bind]
        by_cases hRev : gq = .inl (.inl .revealDhSecrets)
        · subst hRev; simp only [isRevealDhSecretsQ_revDh, ↓reduceIte]
          obtain ⟨snap', hStepL, hStepR, hDecEq, hGood, hI1', hMem'⟩ :=
            hndlPrefixWrap_revDh_pre_step cb m' snap s (by omega) hLen hI1 hR1 hMem
          refine coup_of_eq_both (by rw [hStepL, pure_bind]; dsimp only; rw [dite_pos_cls hGood]; rfl)
            (by rw [hStepR, pure_bind]; dsimp only; rw [← OptionT.lift_bind, ← simulateQ_bind]
                exact congrArg (fun a => OptionT.lift (simulateQ (resSess cb.ℓ)
                  (cb.R_rs.run1 false (mx a) m' s >>= hndlFinishMid cb))) hDecEq.symm)
            (ih (cb.ctx.revDhAns s) corr m' snap' s (by omega)
              (by simpa [targetCorrNext] using hBR' ⟨cb.ctx.revDhAns s, hGood⟩) hI1' (hndlPrefixReach1_step_down hR1) hMem')
        · simp only [isRevealDhSecretsQ_eq_false hRev, Bool.false_eq_true, ↓reduceIte]
          have hm' : m' < cb.b.q_total + cb.qStart + ∑ i ∈ Finset.range cb.qStart, cb.qs i := by
            change m' + 1 ≤ cb.b.q_total + cb.qStart + ∑ i ∈ Finset.range cb.qStart, cb.qs i at hm; omega
          have hC0 := cb.coupOKGPred (cb.pack.hCoupPre m' gq snap s hLen hm' hI1 hR1)
            (Q := fun res => match res with | .inl (_, s') => cb.ctx.reach1 m' s' | .inr (_, pv, s') => cb.ctx.reachP gq pv s')
            (fun z hz => by
              rcases z with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
              · exact (cb.pack.hReach.2.1 m' gq s hLen hm' hR1).1 r s' hz
              · exact (cb.pack.hReach.2.1 m' gq s hLen hm' hR1).2 ch pv s' hz)
          rw [id_map] at hC0
          obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := cb.pack.hPre m' snap s gq hm' hI1 hR1 hMem hLen
          have hC1 := coup_strengthen_left hC0 fun pr hpr => left_touched_of_stepAt cb hH hpr
          rw [(cb.satQencEq s gq (instsLenLeHndl_of_reach1 hR1) hRev).1] at hC1
          refine coup_of_eq_right
            (y := OptionT.lift (simulateQ (resSess cb.ℓ) (cb.R_rs.handlePre.eval (.cons s (.cons (cb.ctx.Cd.qenc gq) .nil)))) >>= fun res =>
              OptionT.lift (simulateQ (resSess cb.ℓ)
                ((match res with
                  | .inl (v, s') => cb.R_rs.run1 false (mx (cb.ctx.Cd.rdec gq v)) m' s'
                  | .inr (c, p, s') => pure (Mid.paused gq c p s' mx)) >>= hndlFinishMid cb)))
            (bind_congr fun res => by
              rcases res with ⟨_, _⟩ | ⟨_, _, _⟩
              · rw [← OptionT.lift_bind, ← simulateQ_bind]; rfl
              · rw [← OptionT.lift_bind, ← simulateQ_bind])
            (hC1.bind fun pr res hRel => ?_)
          obtain ⟨hMem', hPreRel, hReachRes⟩ := hRel
          rcases res with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
          · obtain ⟨respBits, hp1, _, hDec, hTight, hI1'⟩ := hPreRel
            dsimp only at hp1 hDec hTight hI1' hReachRes
            have hGood : cb.ctx.P_bh gq (cb.ctx.ws.game.decR gq respBits) := by rw [hDec]; exact hndlBhGoodAns_of_tight hTight
            let ansG := cb.ctx.ws.game.decR gq respBits
            refine coup_of_eq_both (by rw [hp1]; dsimp only; rw [dite_pos_cls hGood]; rfl)
              (congrArg (fun a => OptionT.lift (simulateQ (resSess cb.ℓ)
                (cb.R_rs.run1 false (mx a) m' s' >>= hndlFinishMid cb))) hDec.symm)
              (ih ansG (targetCorrNext corr gq ansG) m' pr.2 s' (by omega)
                (by simpa [ansG] using hBR' ⟨ansG, hGood⟩) hI1' hReachRes hMem')
          · obtain ⟨⟨sid, hGqEq⟩, _, hp1, hChEq, hIP'⟩ := hPreRel
            dsimp only [hndlFinishMid] at hp1 hChEq hIP' hReachRes ⊢
            rw [hp1]; simp only [simulateQ_pure, pure_bind, OptionT.lift_pure]
            refine Coup.pure ⟨hChEq, Or.inr ⟨gq, pr.2, ch, pv, s', mx, corr, rfl, rfl,
              ⟨sid, hGqEq⟩, hLen, hIP', hReachRes, hMem', fun a => ?_⟩⟩
            have hTC : targetCorrNext corr gq a.1 = corr := by subst hGqEq; rfl
            rw [← hTC]; exact hndlAdvResBounded_mono (by omega : m' ≤ cb.ctx.qTot) (hBR' a)

private theorem hndlPrefixWrap_proj_coup_reSamp (cb : WrapBundleCtx Pt)
    (B_A : OracleComp (unifSpec + BhG cb.S cb.ℓ) Bool)
    (hBRes : HndlAdvResBounded cb.ctx.P_bh cb.ctx.nIO (fun _ => false) cb.ctx.qTot (cb.ctx.evB B_A)) :
    Coup
      (fun o₁ o₂ => o₁.1 = o₂.1 ∧
        simulateQ cb.evM (eval2ProjRes cb.ctx cb.ctx.qTot cb.flip o₁.2) =
        simulateQ (resSess cb.ℓ) (cb.R_rs.eval2 o₂.2 cb.flip cb.ctx.qTot false))
      (OptionT.lift (simulateQ (stageOneOfRes (ℓ := cb.ℓ)) (simulateQ cb.evM (eval1ProjRes cb.ctx cb.ctx.qTot (cb.ctx.evB B_A)))))
      (OptionT.lift (stageOneAsProbComp (cb.R_rs.eval1 (fun _ => B_A) () cb.ctx.qTot false))) := by
  obtain ⟨hLiftInit, _, _, _⟩ := hndlPrefixRedGuarded_lift_phases cb.ctx
  have hStage1 : Coup (fun o₁ o₂ => o₁.1 = o₂.1 ∧ HndlMidRel cb o₁.2 o₂.2)
      (OptionT.lift (simulateQ cb.evM (eval1ProjRes cb.ctx cb.ctx.qTot (cb.ctx.evB B_A))))
      (OptionT.lift (simulateQ (resSess cb.ℓ) (cb.R_rs.eval1 (fun _ => B_A) () cb.ctx.qTot false))) := by
    dsimp only [eval1ProjRes, TwoStageCostedReduction.eval1]
    simp only [simulateQ_bind, OptionT.lift_bind]
    have hCInit0 := cb.coupOKPred cb.pack.hCoupInit (Q := fun q => cb.ctx.reach1 cb.ctx.qTot q.2) cb.pack.hReach.1
    rw [id_map] at hCInit0
    obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := cb.pack.hInit
    have hCInit1 := coup_eq_right (coup_strengthen_left hCInit0 fun pr hpr => left_touched_of_stepAt cb hH hpr)
      (congrArg OptionT.lift (congrArg (simulateQ (resSess cb.ℓ)) (hLiftInit (.cons () .nil))))
    refine hCInit1.bind fun pr q hRel => ?_
    obtain ⟨hMem₀, ⟨_, hI1₀⟩, hR1₀⟩ := hRel
    refine coup_of_eq_right
      (y := OptionT.lift (simulateQ (resSess cb.ℓ) (cb.R_rs.run1 false B_A cb.ctx.qTot q.2 >>= hndlFinishMid cb)))
      ((OptionT.lift_bind _ _).symm.trans ((congrArg OptionT.lift (simulateQ_bind _ _ _).symm).trans
        (congrArg (fun m => OptionT.lift (simulateQ (resSess cb.ℓ) m)) (bind_congr fun a => by cases a <;> rfl))))
      (hndlPrefixWrap_proj_coup_loop1 cb B_A (fun _ => false) cb.ctx.qTot pr.2 q.2 le_rfl hBRes hI1₀ hR1₀ hMem₀)
  have hStage1Proj := coup_simulateQ (stageOneOfRes (ℓ := cb.ℓ)) hStage1
  rw [← stageOneAsProbComp_eq_stageOneOfRes] at hStage1Proj
  exact coup_mono hStage1Proj fun _ _ h => ⟨h.1, hndlPrefixWrap_proj_coup_midEq cb h.2⟩

end FactorAndProj

end FullPt6

end WithPt

end Step4Coupling

/-! ## §5. End-to-End Honest Kernel Coupling Theorem (`hndlPrefixWrap_kernel_coupling_closed`) -/

section KernelCouplingClosed

private theorem isQueryBoundP_restrictSess_of_mq {ℓ qMax : ℕ} {X Y : SessAdv ℓ}
    (hMQ : MakesAtMostQueries X qMax) (hDeq : deqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ) X Y) :
    (simulateQ (resSess ℓ) Y).IsQueryBoundP (fun q => q matches .inr _) qMax := by
  have hLift : X.IsQueryBoundP (fun q => liftPred (fun _ => true) q = true) qMax :=
    isQueryBoundP_mono_pred hMQ (by rintro (_ | _) h <;> simp [liftPred] at h ⊢) le_rfl
  exact isQueryBoundP_mono_pred
    (isQueryBoundP_restrictAnsPred_of_deqOnAnsPred (sessHonestAns_nonempty ℓ) hDeq hLift)
    (by rintro (_ | _) h <;> simp [liftPred] at h ⊢) le_rfl

private theorem hndlPrefixWrap_kernel_step12 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (cb : WrapBundleCtx Pt) (hk : cb.k < cb.qStart) (hq32 : 2 * (cb.qs cb.k + 1) + 25002 < 2 ^ 32)
    (B_A : OracleComp (unifSpec + BhG cb.S cb.ℓ) Bool)
    (hB_A : BhTargetAdvPerInstanceBounded cb.S B_A cb.b cb.qStart cb.qs) :
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain cb.ℓ) (C := Bytes) cb.MP_b.sP.C.F cb.MP_b.sP.K
    let R_sh := bhHndlPrefixRedWithSessionTracked T cb.MP_b.P (pqxdhKeyIndImpl1KeyHndl cb.S cb.MP_b.P)
      cb.MP_b.sP.C cb.MP_b.sP.K cb.qep cb.MP_b.sP.decT cb.MP_b.sP.encT cb.k
    (stageOneAsProbComp (R_sh.eval1 (fun _ => B_A) () cb.ctx.qTot false) >>= fun o =>
      cb.runTrack o.1.idA o.1.idB o.1.spkCoins (R_sh.eval2 o.2 cb.flip cb.ctx.qTot false)) =ᵈ
    (stageOneAsProbComp (cb.R_rs.eval1 (fun _ => B_A) () cb.ctx.qTot false) >>= fun o =>
      cb.runTrack o.1.1 o.1.2.1 o.1.2.2 (cb.R_rs.eval2 o.2 cb.flip cb.ctx.qTot false)) ∧
    ∀ o ∈ support (stageOneAsProbComp (cb.R_rs.eval1 (fun _ => B_A) () cb.ctx.qTot false)),
      MakesAtMostQueries (cb.R_rs.eval2 o.2 cb.flip cb.ctx.qTot false) (cb.qs cb.k) := by
  intro T R_sh
  let R_sem := hndlPrefixRedSemantic cb.S cb.ℓ cb.MP_b.P cb.MP_b.sP.C cb.MP_b.sP.K cb.qep
    cb.MP_b.sP.decT cb.MP_b.sP.encT cb.b cb.qStart cb.ctx.qDR cb.ctx.qInst cb.k
  let R_g := hndlPrefixRedSemanticGuarded cb.S cb.ℓ cb.MP_b.P cb.MP_b.sP.C cb.MP_b.sP.K cb.qep
    cb.MP_b.sP.decT cb.MP_b.sP.encT cb.b cb.qStart cb.ctx.qDR cb.ctx.qInst cb.k
  obtain ⟨hStep1_eq, hMQ_sem⟩ := hndlPrefixRedSemantic_stage12_eq_bhHndl cb.S cb.ℓ cb.MP_b.P
    cb.MP_b.sP.C cb.MP_b.sP.K cb.qep cb.MP_b.sP.decT cb.MP_b.sP.encT cb.hP.toWellFormedPrimitivesδ
    cb.b cb.qStart cb.qs cb.k hk B_A (targetAdvPerInstanceBounded_of_bh hB_A) cb.flip
  obtain ⟨hG1, hG2⟩ := hndlPrefixRedSemanticGuarded_eval1_and_eval2_eq cb.S cb.ℓ cb.MP_b.P
    cb.MP_b.sP.C cb.MP_b.sP.K cb.qep cb.MP_b.sP.decT cb.MP_b.sP.encT cb.hP cb.b cb.qStart
    cb.ctx.qDR cb.ctx.qInst cb.k cb.ctx.qTot (fun _ => B_A) false
  have hStep15_eq :
      (stageOneAsProbComp (R_g.eval1 (fun _ => B_A) () cb.ctx.qTot false) >>= fun o =>
        cb.runTrack o.1.1 o.1.2.1 o.1.2.2 (R_g.eval2 o.2 cb.flip cb.ctx.qTot false)) =
      (stageOneAsProbComp (R_sem.eval1 (fun _ => B_A) () cb.ctx.qTot false) >>= fun o =>
        cb.runTrack o.1.1 o.1.2.1 o.1.2.2 (R_sem.eval2 o.2 cb.flip cb.ctx.qTot false)) := by
    rw [hG1]
    exact bind_congr_of_forall_mem_support _ fun o ho => by
      rw [hG2 o (mem_support_of_mem_support_simulateQ _ _ ho) cb.flip]
  have hMQ_g : ∀ o ∈ support (stageOneAsProbComp (R_g.eval1 (fun _ => B_A) () cb.ctx.qTot false)),
      MakesAtMostQueries (R_g.eval2 o.2 cb.flip cb.ctx.qTot false) (cb.qs cb.k) := fun o ho => by
    rw [hG1] at ho; rw [hG2 o (mem_support_of_mem_support_simulateQ _ _ ho) cb.flip]; exact hMQ_sem o ho
  obtain ⟨hStep2_deq, hMQ_rs⟩ := reSampR2_hndlPrefixRedSemanticGuarded_deq cb.S cb.ℓ cb.MP_b.P
    cb.MP_b.sP.C cb.MP_b.sP.K cb.qep cb.w cb.ctx.hw0 cb.MP_b.sP.decT cb.MP_b.sP.encT cb.b cb.qStart
    cb.ctx.qDR cb.ctx.qInst cb.k cb.ctx.qTot (cb.qs cb.k) B_A cb.flip hMQ_g cb.runTrack
    fun idA idB s X₁ X₂ hq₁ hq₂ hAdv =>
      (gameRTrackHalted_deq_of_honestBound (Pt := Pt) cb.ℓ cb.MP_b.sP.C cb.MP_b.sP.K idA idB cb.qep (cb.qs cb.k)
        hq32 s cb.MP_b.sP.decT cb.MP_b.sP.encT X₁ X₂ hq₁
        (isQueryBoundP_restrictSess_of_mq hq₂ (deqOnAnsPred.refl (SessHonestAns cb.ℓ) X₂))
        (deqOnAnsPred.of_advEq _ hAdv)).map Prod.fst
  refine ⟨?_, hMQ_rs⟩
  rw [← hStep1_eq cb.runTrack, ← hStep15_eq]; exact hStep2_deq

private theorem hndlPrefixWrap_kernel_step4 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (cb : WrapBundleCtx Pt) (hℓ : cb.ℓ < 10 ^ 6) (hq32 : 2 * (cb.qs cb.k + 1) + 25002 < 2 ^ 32)
    (hSR_bank : cb.pack.S_R ≤ bankSz cb.w)
    {B_A B_raw : OracleComp (unifSpec + BhG cb.S cb.ℓ) Bool}
    (hBRes_A : HndlAdvResBounded cb.ctx.P_bh cb.ctx.nIO (fun _ => false) cb.ctx.qTot (cb.ctx.evB B_A))
    (hEqARaw : eqOnAnsPred (spec := BhG cb.S cb.ℓ) cb.ctx.P_bh B_A B_raw)
    (hMQ_rs : ∀ o ∈ support (stageOneAsProbComp (cb.R_rs.eval1 (fun _ => B_A) () cb.ctx.qTot false)),
      MakesAtMostQueries (cb.R_rs.eval2 o.2 cb.flip cb.ctx.qTot false) (cb.qs cb.k)) :
    let oa_k := stageOneAsProbComp (simulateQ cb.simAdv
      (cb.ctx.Rw.eval1Kernel cb.w RAMMacros.none cb.ctx.ws (fun _ => B_raw) () cb.ctx.qTot))
    (∀ y ∈ support oa_k, IsQueryBoundP (simulateQ (resSess cb.ℓ) (cb.rwEv2 y.2)) (fun q' => q'.isRight = true) (cb.qs cb.k)) ∧
    (stageOneAsProbComp (cb.R_rs.eval1 (fun _ => B_A) () cb.ctx.qTot false) >>= fun o =>
      cb.runTrack o.1.1 o.1.2.1 o.1.2.2 (cb.R_rs.eval2 o.2 cb.flip cb.ctx.qTot false)) =ᵈ
    (oa_k >>= fun o => cb.runTrack o.1.1 o.1.2.1 o.1.2.2 (cb.rwEv2 o.2)) := by
  intro oa_k
  let ce : WrapExecCtx Pt :=
    { toWrapCtx := cb.ctx, hℓ := hℓ, flip := cb.flip, hwInst := cb.hwInst, pack := cb.pack,
      hSR_bank := hSR_bank, hNE := cb.hNE, hnDhIO := cb.hnDhIO }
  have hBRes_raw : HndlAdvResBounded cb.ctx.P_bh cb.ctx.nIO (fun _ => false) cb.ctx.qTot (cb.ctx.evB B_raw) := by
    rw [WrapCtx.evB, ← hEqARaw]; exact hBRes_A
  obtain ⟨hFac1_raw, hFac2_raw⟩ := hndlPrefixWrap_factor_res ce B_raw hBRes_raw
  rw [WrapCtx.evB, ← hEqARaw] at hFac1_raw
  have hOaK_eq : oa_k = simulateQ (stageOneOfRes (ℓ := cb.ℓ)) (simulateQ cb.evM (simulateQ (resHon cb.ℓ)
      (cb.ctx.Rw.eval1Kernel cb.w RAMMacros.none cb.ctx.ws (fun _ => B_raw) () cb.ctx.qTot))) := by
    dsimp only [oa_k]; rw [stageOneAsProbComp_eq_stageOneOfRes]; congr 1
    rw [← QueryImpl.simulateQ_compose, ← evalMPrimHonest_compose_restrictAnsPred cb.hPtLe cb.MP_b cb.hP cb.hSpqr,
      QueryImpl.simulateQ_compose]
  have hOaK_map : Prod.map id (midToRes cb.ctx.P_bh cb.ctx.p12) <$> oa_k =
      simulateQ (stageOneOfRes (ℓ := cb.ℓ)) (simulateQ cb.evM (eval1ProjRes cb.ctx cb.ctx.qTot (cb.ctx.evB B_A))) := by
    rw [hOaK_eq, ← simulateQ_map (stageOneOfRes (ℓ := cb.ℓ)), ← simulateQ_map, ← simulateQ_map, hFac1_raw]
  have hCoup4 := hndlPrefixWrap_proj_coup_reSamp cb B_A hBRes_A
  rw [← hOaK_map] at hCoup4
  have hEv2Res : ∀ y ∈ support oa_k,
      simulateQ (resSess cb.ℓ) (cb.rwEv2 y.2) =
      simulateQ cb.evM (eval2ProjRes cb.ctx cb.ctx.qTot cb.flip (midToRes cb.ctx.P_bh cb.ctx.p12 y.2)) := fun y hy => by
    rw [hOaK_eq] at hy
    have hy1 := mem_support_of_mem_support_simulateQ _ _ (mem_support_of_mem_support_simulateQ _ _ hy)
    rw [← QueryImpl.simulateQ_compose, ← evalMPrimHonest_compose_restrictAnsPred cb.hPtLe cb.MP_b cb.hP cb.hSpqr,
      QueryImpl.simulateQ_compose, hFac2_raw y hy1]
  have hSessQB : ∀ y ∈ support oa_k,
      IsQueryBoundP (simulateQ (resSess cb.ℓ) (cb.rwEv2 y.2))
        (fun q' => q'.isRight = true) (cb.qs cb.k) := fun y hy => by
    have hyMap : (y.1, midToRes cb.ctx.P_bh cb.ctx.p12 y.2) ∈
        support (Prod.map id (midToRes cb.ctx.P_bh cb.ctx.p12) <$> oa_k) := by
      rw [support_map]; exact Set.mem_image_of_mem _ hy
    obtain ⟨o₂, ho₂, _, hEq2⟩ := exists_right_of_coup_lift hCoup4 hyMap
    rw [hEv2Res y hy, hEq2]
    exact isQueryBoundP_mono_pred
      (isQueryBoundP_restrictSess_of_mq (hMQ_rs o₂ ho₂) (deqOnAnsPred.refl (SessHonestAns cb.ℓ) _))
      (fun q hq => by cases q <;> simp at hq ⊢) le_rfl
  refine ⟨hSessQB, ?_⟩
  have hDeqSwap :
      (oa_k >>= fun o => cb.runTrack o.1.1 o.1.2.1 o.1.2.2
        (cb.rwEv2 o.2)) =ᵈ
      ((Prod.map id (midToRes cb.ctx.P_bh cb.ctx.p12) <$> oa_k) >>= fun o =>
        cb.runTrack o.1.1 o.1.2.1 o.1.2.2 (unRestrictSess (simulateQ cb.evM (eval2ProjRes cb.ctx cb.ctx.qTot cb.flip o.2)))) := by
    rw [bind_map_left]
    let : MeasurableSpace Bool := ⊤
    refine evalDistEq_iff_evalDist_eq.mpr (OracleComp.evalDist_bind_congr_of_support oa_k _ _ fun y hy => ?_)
    have hEqU : eqOnAnsPred (spec := SessG cb.ℓ) (SessHonestAns cb.ℓ)
        (cb.rwEv2 y.2)
        (unRestrictSess (simulateQ cb.evM (eval2ProjRes cb.ctx cb.ctx.qTot cb.flip (midToRes cb.ctx.P_bh cb.ctx.p12 y.2)))) := by
      unfold eqOnAnsPred; exact (hEv2Res y hy).trans (simulateQ_restrictAnsPred_unRestrictSess _).symm
    exact ((gameRTrackHalted_deq_of_bothHonest (Pt := Pt) cb.ℓ cb.MP_b.sP.C cb.MP_b.sP.K
      y.1.1 y.1.2.1 cb.qep (cb.qs cb.k) hq32 y.1.2.2 cb.MP_b.sP.decT cb.MP_b.sP.encT _ _
      (isQueryBoundP_mono_pred (hSessQB y hy) (fun q hq => by cases q <;> simp at hq ⊢) le_rfl)
      (isQueryBoundP_mono_pred (by rw [← hEqU]; exact hSessQB y hy) (fun q hq => by cases q <;> simp at hq ⊢) le_rfl)
      (deqOnAnsPred.of_eqOnAnsPred hEqU)).map Prod.fst).evalDist_eq
  have hDeqProj :
      ((Prod.map id (midToRes cb.ctx.P_bh cb.ctx.p12) <$> oa_k) >>= fun o =>
        cb.runTrack o.1.1 o.1.2.1 o.1.2.2 (unRestrictSess (simulateQ cb.evM (eval2ProjRes cb.ctx cb.ctx.qTot cb.flip o.2)))) =ᵈ
      (stageOneAsProbComp (cb.R_rs.eval1 (fun _ => B_A) () cb.ctx.qTot false) >>= fun o =>
        cb.runTrack o.1.1 o.1.2.1 o.1.2.2 (cb.R_rs.eval2 o.2 cb.flip cb.ctx.qTot false)) := by
    refine evalDistEq_bind_of_coup (coup_strengthen_right hCoup4 fun o₂ ho₂ => hMQ_rs o₂ ho₂) _ _ fun o₁ o₂ hRel => ?_
    obtain ⟨⟨hCtx, hEq2⟩, hMQ₂⟩ := hRel
    rw [hCtx]
    have hEqU : eqOnAnsPred (spec := SessGA cb.ℓ) (SessHonestAns cb.ℓ) (cb.R_rs.eval2 o₂.2 cb.flip cb.ctx.qTot false)
        (unRestrictSess (simulateQ cb.evM (eval2ProjRes cb.ctx cb.ctx.qTot cb.flip o₁.2))) := by
      unfold eqOnAnsPred; rw [simulateQ_restrictAnsPred_unRestrictSess, hEq2]
    have hDeqU := deqOnAnsPred.of_eqOnAnsPred hEqU
    exact ((gameRTrackHalted_deq_of_honestBound (Pt := Pt) cb.ℓ cb.MP_b.sP.C cb.MP_b.sP.K
      o₂.1.1 o₂.1.2.1 cb.qep (cb.qs cb.k) hq32 o₂.1.2.2 cb.MP_b.sP.decT cb.MP_b.sP.encT _ _ hMQ₂
      (isQueryBoundP_restrictSess_of_mq hMQ₂ hDeqU) hDeqU).map Prod.fst).symm
  exact hDeqProj.symm.trans hDeqSwap.symm

/-- **Main HNDL Prefix-Wrapper Kernel Coupling & `hSessQB` Theorem (`hndlPrefixWrap_kernel_coupling_closed`):**
For any `B_A` (bounded, Forward-Secrecy guarded `TargetFsGuarded (fun _ => false)`, `nIO`-wire-fitting)
and `B_raw` agreeing with `B_A` under `eqOnAnsPred (hndlBhGoodAns w S ℓ b qStart)`:
1. Every Stage-1 output `y ∈ support oa_k` of `Rw_hndl := hndlPrefixWrapTransducer ...` on `B_raw`
   satisfies `SessHonestAns ℓ`-restricted Stage-2 query bound `qs k` (`hSessQB`).
2. Running `gameRTrackHalted` over Stage 1 + Stage 2 of `Rw_hndl` on `B_raw` is identically
   distributed (`=ᵈ`) to running `gameRTrackHalted` over `bhHndlPrefixRedWithSessionTracked` on `B_A`! -/
theorem hndlPrefixWrap_kernel_coupling_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_b : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP_b.P) (hSpqr : SpqrOutBounded MP_b.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (hk : k < qStart)
    (flip : Bool)
    (hq32 : 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (pack : HndlPrefixCompiledPack S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    {B_A B_raw : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hB_A : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
    (hFs : TargetFsGuarded (fun _ => false) B_A)
    (hFit : AllGameQueriesFit (sessionIOBound ℓ qep n) B_A)
    (hEqARaw : eqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart) B_A B_raw) :
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let hP_mp : CryptoWellFormedPrimitivesδ (mpArgsOfBundle MP_b).P := hP
    let hSpqr_mp : SpqrOutBounded (mpArgsOfBundle MP_b).P := hSpqr
    let Rw := hndlPrefixWrapTransducer S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k
    let ws := prefixWire S ℓ Pt
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) MP_b.sP.C.F MP_b.sP.K
    let R_sh := bhHndlPrefixRedWithSessionTracked T MP_b.P (pqxdhKeyIndImpl1KeyHndl S MP_b.P)
      MP_b.sP.C MP_b.sP.K qep MP_b.sP.decT MP_b.sP.encT k
    let oa_sh := stageOneAsProbComp (R_sh.eval1 (fun _ => B_A) () qTot false)
    let oa_k := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
      (Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot))
    let runTrack (idA idB : IdentityKey) (s : BitVec 256) (X : SessAdv ℓ) : ProbComp Bool :=
      Prod.fst <$> gameRTrackHalted sampledSessionPqrOf MP_b.sP.C.F MP_b.sP.K
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr MP_b.sP.C (spqrV1SessionUniformCoins MP_b.sP.C.F MP_b.sP.K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr MP_b.sP.decT MP_b.sP.encT) X
    (∀ y ∈ support oa_k,
      IsQueryBoundP
        (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot)))
        (fun q' => q'.isRight = true) (qs k)) ∧
    (oa_sh >>= fun o => runTrack o.1.idA o.1.idB o.1.spkCoins (R_sh.eval2 o.2 flip qTot false)) =ᵈ
    (oa_k >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2
          (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none ws o.2 flip qTot))) := by
  let cb : WrapBundleCtx Pt :=
    { S := S, ℓ := ℓ, MP_b := MP_b, qep := qep, w := w, n := n, hWin := hWin, hLaw := hLaw,
      hPtW := hPtW, hP := hP, hSpqr := hSpqr, b := b, qStart := qStart, qs := qs, k := k,
      flip := flip, pack := pack, hNE := hNE, hnDhIO := hnDhIO, hwInst := hwInst }
  obtain ⟨h12_deq, hMQ_rs⟩ := hndlPrefixWrap_kernel_step12 cb hk hq32 B_A hB_A
  have hQBTot_A : B_A.IsQueryBoundP (fun q => q.isRight = true) cb.ctx.qTot :=
    (advGameBounded_of_bhTargetAdvPerInstanceBounded (Pt := Pt) S ℓ b qStart qs cb.ctx.nIO hB_A hFit).1
  have hBRes_A : HndlAdvResBounded cb.ctx.P_bh cb.ctx.nIO (fun _ => false) cb.ctx.qTot
      (simulateQ (resBh w S ℓ b qStart) B_A) :=
    hndlAdvResBounded_of_bounds cb.ctx.P_bh cb.ctx.nIO B_A hQBTot_A hFs hFit
  obtain ⟨hSessQB, h4_deq⟩ := hndlPrefixWrap_kernel_step4 cb hℓ hq32 hSR_bank hBRes_A hEqARaw hMQ_rs
  exact ⟨hSessQB, h12_deq.trans h4_deq⟩

end KernelCouplingClosed

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapCoup

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CanonQueries  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.ExprComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.NativePhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Samplers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonLoops
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.WireBijIso

/-!
# Per-Phase Halting, Canonical Query Buffers, & `compNatRC2SaveQ` Wide Closers (`HaltedPrefixPhaseHalt`)

Untrusted, proofs only (`Computational/Proofs/`). Discharges compiler-side phase-halting,
touched-memory (`< S_R`), and canonical-query-buffer obligations for `phases_halt`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMWordWindow
  ShortAnsAt WireCodec ansBudgetSum nativeWire packBits ramInstrPreCost ramLoad ramRunPhase
  ramRunWithin ramStep ramStepWithin stepFuel unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open CryptoVerification.E2E (Bytes e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (mprimAnsBudget)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG prefixWire)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.ReductionDsl (Comp E2ESessionTag Env Expr Iface Ops Sig TwoStageCostedReduction Ty Var
  atomicE2EOps atomicPureOps atomicSig e2eSessionTargetIface prefixCtxT recvResultDec recvResultT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (drvInsts drvPaused drvSt e2eDrvStateTy miGs)
open Computational.Proofs.E2E.Dsl.FreshnessSim (boolEqE boolXorE drvWonE finishPrefixClampedC gsB
  gsWin isHonestUncorruptedPeerSomeE isKeyIndInitStillFreshE isSpkRevealedE keyIndInitCorrClauseE
  keyIndPartnerE optPow8EqE testedInitSessionsFreshE)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (defaultPrefixCtxHaltedE drvSetBitHaltedE
  e2ePureE emptyDrvStateHaltedE finishPrefixHaltedClampedC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp castExpr lift1Comp lift1Expr
  liftE2EExpr liftE2EOp liftSessionComp)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetBitE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext beRev beSpkPk eAny eCaseOpt eFind eLet hdrEkA
  hdrIkA hdrKemCt ieFresh ieHdr ieOpkHon iePeerIk iePeerOpk iePeerPq iePeerSpk ieRev ieSpkHon
  ieTested isNoneE orE peCorr peIkPk reHdr reIk reOpk rePq reRev reSendHon reSpk stPrin stResp
  stSess stSpk v)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixRedHalted)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (renComp renExpr)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR liftC)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_pc goto_time)
open Computational.Proofs.WordRAM.RamLib.Run (InR obind_pure_some ramRunWithin_zero runIn)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec blockAt_append)
open Computational.Proofs.WordRAM.Compile.CanonQueries (QueryCodeCanonOn compQFit_of_queriesIn
  ramPhaseCanonQueriesWhere_mono ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso wireQDom_of_compQFit
  wireQDom_of_queriesIn)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv2N finGlue finGlue_exec finGlue_safe
  splitCode store3Code upd3_apply)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode compilePhase phaseFuel
  phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG GuardedQueriesWithin PhaseOKG
  compQFit desSerOKG_of_desSerOK phaseOKG_of_genOKC run_simulateQ_ansGuard_inl
  run_simulateQ_ansGuard_inr wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCodeOK concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline FrameRepr Repr
  ansGuard gsupp numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_inlR queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_seq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK DesPre InOK InvN LayoutOK Repr_valFitsW
  finLoadCode finLoadCode_exec finLoadCode_safe loadCfg ramLoad_eq regC regLen regOut regSt regT
  regX writeWords_input_ge writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc ramLoad_time
  ramRunWithin_halt)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer execs)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN)
open Computational.Proofs.WordRAM.Compile.ReSamp (compOps_reSampC queriesIn_reSampC reSampC reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AnsBits)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (mem_supportWhere_runInOrHalt_inl_iff
  runInOrHalt runInOrHalt_branch runInOrHalt_step)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_prefixWire_domain)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (wireEval_eq_pure_of_pureEval?)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin
  answersInQ_implWhere compQFit_true ramPhaseHaltsAt_wireIso rightQueriesWithin_map_iff
  rightQueriesWithin_query_inl rightQueriesWithin_query_inr simulateQ_of_compOK_eq_q
  touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (ramPhaseHaltsAt_of_where)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere mem_supportWhere_bind specWhere
  supportWhere supportWhere_eq_support_simulateQ supportWhere_pure supportWhere_subset_support)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesPhaseCode ndesPhase_desOK
  ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natDesLen natFin2PC natSerSuf
  ndesPhaseCode_len_natDesLen)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sessCodLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (lawful_wireBij_domCodec regQ_ge13 sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight isBhDlOrIj)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (DesSerOKGT InvPQT boolPairLayA
  boolPairLayA_layEnc boolPairLayA_layOK boolSerA boolSerA_bits boolSerA_t boolSerA_time compFin2PC
  finGlue_instrsTouchedBelow finLoadCode_instrsTouchedBelow natDesSerOK_haltVT ndesPhaseCode_touched)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (NSerS desFOKN_drop_fits
  e2eOpCod_adm e2eOpCod_noNatTag e2eOpGuardCap e2eOpGuardCap_le_rawExt e2eOpRawExt e2eOpSer
  e2eOpSer_bits e2eSessChalSer e2eSessChalSer_bits isDynAnsE2EOp isPow8E2EOp isPow8E2EOp_eq_iff
  optBaseTailDesCode_length optBaseTailTD optBaseTailTD_mono optBaseTail_desFOKN
  optRecvResult_layEnc optRecvResult_valFitsW pqxdhOp_layEnc prefixLiftAnsPred prefixLiftQueryCode
  prefixLiftShortAns prefixLiftShortAns_of_ansPred prefixWireAnsEnc prefixWireBij_sigma_split
  ptWidth rrCheckBody_det_export rrCheckBody_len_export rrExit_instrs rrFitsW rrGuardBlk
  rrGuardBlk_length rrGuardLen rrGuardOKAt rrGuardTime sLayKDesCode sLayKDesCode_length sLayKDesLen
  sLayK_desFOKN sLayK_desFOKN_of_fits shortAnsAt_prefixWire_iff wordBaseDesCode_length wordBaseTD
  wordBaseTD_mono wordBase_desFOKN_cap17 zeroLenGuardBlk_length zeroLenGuardOKAt)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon (concreteCompileComp_canonAtL_on
  prefixLiftExactBuf prefixLiftExactBuf_imp_stage1 prefixLiftExactBuf_imp_stage2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL compCostAtL_le_cost
  gen2_of_concreteOn_ops)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt (AGuardClean BlockExitsClean
  GenOKCFClean PrimOKCClean QueryCodeCleanOn blockExitsClean_of_det blockExitsClean_seq
  concreteCompileComp_cleanAtL_on phase_clean_haltsAt_core queryPrimOKN_stk_clean
  ramLoad_queries_zero wCost_ramRunWithin_of_runIn wCost_ramRunWithin_of_runIn_add
  zeroLenGuardClean_any)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost
  mem_supportWhere_query_inr_bind wCost_map_iff wCost_of_bind wCost_of_guarded wCost_pure
  wCost_query_inr_bind)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps extraTblOfTwoOps_ok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
  (prefixLiftShortAns_of_wireShortAns prefixLiftWireShortAns ramPhaseHaltsStepAt_mono_post
  shortAnsNonemptyAt_prefixLift touched_wireIso)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  instBitCodecPrefixLiftDom isNonHmacE2EOp liftPureRed2 prefixLiftIface prefixSampCode
  prefixSampCode_ok35 prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compFullEMF_extOKOn_cap
  compOpSizeCap queriesIn_compUnInl)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Input-Sensitive `compCostAtL` Query Bounds -/

section CompCostAtLQueries

private theorem expr_one_le_cost {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t), 1 ≤ e.cost
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .nat n => _root_.ReductionDsl.one_le_bits n
  | _, _, .add a _ | _, _, .sub a _ | _, _, .lt a _ | _, _, .eqN a _ | _, _, .not a
  | _, _, .and a _ | _, _, .ite a _ _ | _, _, .pair a _ | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .caseOpt a _ _ | _, _, .caseSum a _ _
  | _, _, .letE a _ | _, _, .op _ a | _, _, .cons a _ | _, _, .len a | _, _, .take a _
  | _, _, .appendL _ a _ | _, _, .findB _ a _ | _, _, .anyB _ a _ | _, _, .mapB _ a _
  | _, _, .foldrB _ a _ _ | _, _, .tconst a | _, _, .tget a _ | _, _, .tset a _ _
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
    have := expr_one_le_cost a; simp only [Expr.cost]; omega

theorem comp_queries_le_cost {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t),
      cm.queries (fun _ => 1) (fun _ => 0) ≤ cm.cost
  | _, _, .ret _ | _, _, .sample _ _ => Nat.zero_le _
  | _, _, .query _ e => by have := expr_one_le_cost e; simp only [Comp.queries, Comp.cost]; omega
  | _, _, .bind c d | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
    have := comp_queries_le_cost c; have := comp_queries_le_cost d
    simp only [Comp.queries, Comp.cost]; omega
  | _, _, .iter m _ b | _, _, .findM m _ b | _, _, .anyM m _ b | _, _, .mapM m _ b
  | _, _, .foldM m _ _ b => by
    have hb : m * b.queries (fun _ => 1) (fun _ => 0) ≤ m * (b.cost + 1) :=
      Nat.mul_le_mul_left m (le_trans (comp_queries_le_cost b) (Nat.le_succ _))
    simp only [Comp.queries, Comp.cost]; omega
  | _, _, .consumeFirstM K _ p mk => by
    have hp : K * p.queries (fun _ => 1) (fun _ => 0) ≤ K * (p.cost + mk.cost + 1) :=
      Nat.mul_le_mul_left K (le_trans (comp_queries_le_cost p) (by omega))
    simp only [Comp.queries, Comp.cost]; omega

theorem wireEval_queriesWithin_compCostAtL {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q cm ρ →
      GuardedQueriesWithin I A Q (fun _ => 1) (compCostAtL cm ρ) (wireEval cm ρ)
  | _, _, .ret e, ρ, _ => by
    simpa [wireEval] using (GuardedQueriesWithin.pure (I := I) (A := A) (Q := Q)
      (wt := fun _ => 1) 0 (e.eval ρ)).mono (Nat.zero_le _)
  | _, _, .bind c k, ρ, hc => by
    simp only [compCostAtL]
    rcases hp : c.pureEval? ρ with _ | x₀
    · dsimp only
      exact (GuardedQueriesWithin.bind (wireEval_queriesWithin_compCostAtL A Q c ρ hc.1)
        fun x hx => (wireEval_queriesWithin A Q (fun _ => 1) (fun _ => 0) k (.cons x ρ)
          (hc.2 x hx)).mono (comp_queries_le_cost k)).mono (by omega)
    · dsimp only
      have hwe := wireEval_eq_pure_of_pureEval? (I := I) c ρ hp
      have hx₀ : x₀ ∈ gsupp I A (wireEval c ρ) := by simp [gsupp, hwe]
      rw [show wireEval (.bind c k) ρ = wireEval k (.cons x₀ ρ) by simp [wireEval, hwe]]
      exact (wireEval_queriesWithin_compCostAtL A Q k (.cons x₀ ρ) (hc.2 x₀ hx₀)).mono (by omega)
  | _, _, .ite b c d, ρ, hc => by
    simp only [wireEval, compCostAtL, compQFit] at hc ⊢
    split_ifs with hb
    · exact (wireEval_queriesWithin_compCostAtL A Q c ρ (by simpa [hb] using hc)).mono (by omega)
    · exact (wireEval_queriesWithin_compCostAtL A Q d ρ (by simpa [hb] using hc)).mono (by omega)
  | _, _, .caseOpt e n s, ρ, hc => by
    simp only [wireEval, compCostAtL, compQFit] at hc ⊢
    rcases he : e.eval ρ with _ | x <;> simp only [he] at hc ⊢
    · exact (wireEval_queriesWithin_compCostAtL A Q n ρ hc).mono (by omega)
    · exact (wireEval_queriesWithin_compCostAtL A Q s (.cons x ρ) hc).mono (by omega)
  | _, _, .caseSum e l r, ρ, hc => by
    simp only [wireEval, compCostAtL, compQFit] at hc ⊢
    rcases he : e.eval ρ with x | y <;> simp only [he] at hc ⊢
    · exact (wireEval_queriesWithin_compCostAtL A Q l (.cons x ρ) hc).mono (by omega)
    · exact (wireEval_queriesWithin_compCostAtL A Q r (.cons y ρ) hc).mono (by omega)
  | _, _, .sample _ _, ρ, hc | _, _, .query _ _, ρ, hc | _, _, .iter _ _ _, ρ, hc
  | _, _, .findM _ _ _, ρ, hc | _, _, .anyM _ _ _, ρ, hc | _, _, .mapM _ _ _, ρ, hc
  | _, _, .consumeFirstM _ _ _ _, ρ, hc | _, _, .foldM _ _ _ _, ρ, hc =>
      (wireEval_queriesWithin A Q (fun _ => 1) (fun _ => 0) _ ρ hc).mono (comp_queries_le_cost _)

theorem phaseOKG_q_where_halts_queries_compCostAtL
    {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (M : RAMMacros) (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel) (hQfit : compQFit Ans Q_dom cm ρ)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y) :
    ∀ o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧ c.queries ≤ compCostAtL cm ρ ∧
        ∃ v ∈ supportWhere P (wireEval cm ρ), v ∈ gsupp I Ans (wireEval cm ρ) ∧
          Rel (out, ⟨c.data, c.touched⟩) (m v) := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ⟩ := hok ρ hb
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨ramLoad_pc hload, rfl⟩ (gP c0) (by simp); simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpre, hfits⟩ z.1 z.2 hz; ⟨hp.1, hp.2.2⟩
  have hGQ := wireEval_queriesWithin_compCostAtL Ans Q_dom cm ρ hQfit
  have hAQ := answersInQ_implWhere Ans Q_dom P hPA
  have hEq := simulateQ_of_compOK_eq_q (implWhere P) Q_dom (fun _ => 1) Ans hAQ cm ρ (F (gP c0))
    (hEqA (gP c0)) hGQ
  have hnn : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := fun hn => by
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1; obtain ⟨_, -, he⟩ := h1; cases he
  have hval : ∀ z, some z ∈ support (simulateQ (implWhere P) (F (gP c0))) →
      z.1 ∈ support (simulateQ (implWhere P) (wireEval cm ρ)) := fun z hz => by
    have h1 : some z.1 ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨some z, hz, rfl⟩
    rw [hEq, support_map] at h1; obtain ⟨v, hv, he⟩ := h1; cases he; exact hv
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hRQ_F : RightQueriesWithin (simulateQ (implWhere P) (F (gP c0))) (compCostAtL cm ρ) := by
    rw [← rightQueriesWithin_map_iff (Option.map Prod.fst), hEq, rightQueriesWithin_map_iff]
    refine Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.rightQueriesWithin_simulateQ_of_guarded
      (implWhere P) (fun u => rightQueriesWithin_query_inl u 0)
      (fun g x => by
        simp only [implWhere]; rw [rightQueriesWithin_map_iff]
        exact rightQueriesWithin_query_inr (spec := specWhere (wireSpec I) P) ⟨g, x⟩ 0)
      Q_dom Ans hAQ _ hGQ
  intro o ho
  obtain ⟨z, hz, rfl, htime⟩ := Computational.Proofs.WordRAM.Form1.PhaseOKHalts.phase3_sim_halts
    (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1 PreS (fun z hz _ => (hsufz z hz).1)
    hS ptr len hhalt (by omega) hnn (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
    o (by rwa [← supportWhere_eq_support_simulateQ])
  have hzr := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset (implWhere P) _ hz
  have hPB := BlockSpec.seq (Computational.Proofs.WordRAM.Compile.Transducer.blockSpec_supp hP)
    (by rw [Nat.zero_add]; exact Computational.Proofs.WordRAM.Compile.Transducer.blockSpec_supp hB1)
    (by rintro _ _ - rfl - ⟨-, hs⟩; simpa [eq_comm] using hs)
  have hPBS := BlockSpec.seq (Computational.Proofs.WordRAM.Compile.Transducer.blockSpec_supp hPB)
    (by rw [Nat.zero_add]; exact hS) (by
      rintro _ _ - rfl _ ⟨-, hsupp⟩
      simp only [obind_pure_some, support_map, Set.mem_image] at hsupp
      obtain ⟨_ | z', ho', he⟩ := hsupp
      · cases he
      · cases he; exact (hsufz z' ho').1)
  have hBlk := hPBS.congr_f (f' := fun _ => Option.map (gS ∘ Prod.snd) <$> F (gP c0)) (fun _ _ => by
    simp only [obind_pure_some]
    exact Computational.Proofs.WordRAM.Compile.Transducer.obind_map_det (F (gP c0)) Prod.snd gS)
  have hsim : ∀ c', some c' ∈ support (simulateQ (implWhere P)
      (Option.map (gS ∘ Prod.snd) <$> F (gP c0))) →
      ∃ z', some z' ∈ support (simulateQ (implWhere P) (F (gP c0))) ∧ gS z'.2 = c' := fun c' hc' =>
    (Computational.Proofs.WordRAM.Form1.PhaseOKHalts.mem_support_sim_map_some
      (implWhere P) _ (F (gP c0)) c').mp hc'
  have hPhaseEq : simulateQ (implWhere P) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs) =
      Option.map (fun z' : t.denote × RAMCfg numRegs =>
        (haltOut w ptr len (gS z'.2),
          Computational.Proofs.WordRAM.Form1.PhaseFromSpec.haltCfg w ptr len (gS z'.2))) <$>
        simulateQ (implWhere P) (F (gP c0)) := by
    rw [Computational.Proofs.WordRAM.Form1.PhaseFromSpec.ramRunPhase_sim_eq
      (implWhere P) w M p fuel snap bs hload hBlk (by simp) ptr len hhalt
      ((Computational.Proofs.WordRAM.Form1.PhaseOKHalts.none_mem_support_sim_map
        (implWhere P) _ (F (gP c0))).not.mpr hnn)
      (fun c' hc' => let ⟨z', hz', he⟩ := hsim c' hc'
        he ▸ (hsufz z' (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset (implWhere P) _ hz')).2.1)
      (fun c' hc' => let ⟨z', hz', he⟩ := hsim c' hc'
        he ▸ (hsufz z' (Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset (implWhere P) _ hz')).2.2.1)
      (hw := hw) (by omega), simulateQ_map, simulateQ_map, Functor.map_map]
    congr 1; funext o'; cases o' <;> rfl
  have hq_le := Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.ramRunPhase_where_queries_le
    P w M p fuel snap bs (compCostAtL cm ρ) (by rw [hPhaseEq, rightQueriesWithin_map_iff]; exact hRQ_F) ho
  exact ⟨_, _, rfl, by omega, hq_le, z.1, by rw [supportWhere_eq_support_simulateQ]; exact hval z hz,
    (hexit z hzr).2.2, (hsufz z hzr).2.2.2⟩

theorem ramPhaseHaltsAt_of_phaseOKG_q_compCostAtL_wireIso {S₀ : Sig} {O : Ops S₀}
    {ι ιW : Type} {T : OracleSpec ι} {I : Iface S₀ T} {W : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (w : ℕ) (M : RAMMacros)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (p : RAMProgram numRegs) (fuel Q Sp : ℕ) (ansW : W.Domain → ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hOK : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel) (hQfit : compQFit Ans Q_dom cm ρ)
    (hPA : ∀ g x y, Q_dom g x → ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) ⟨g, x⟩ y → Ans g x y)
    (hQ : compCostAtL cm ρ ≤ Q)
    (hTouch : ∀ o ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
        (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      ∀ out c, o = some (out, c) → ∀ a ∈ c.touched, a < Sp)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v, (∀ a ∈ s.touched, a < Sp) →
      v ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (wireEval cm ρ) →
      v ∈ gsupp I Ans (wireEval cm ρ) → Rel (out, s) (m v) → post out s) :
    RAMPhaseHaltsAt W w M p fuel Q Sp ansW post snap bs :=
  ramPhaseHaltsAt_wireIso e (ramPhaseHaltsAt_of_where w M p fuel Q Sp (ansW ∘ e.toQ) post snap bs
    (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (fun _ _ h => h) fun o ho => by
      obtain ⟨out, c, hsome, htime, hq, v, hvW, hvg, hrel⟩ :=
        phaseOKG_q_where_halts_queries_compCostAtL w M enc Ans Q_dom p fuel snap bs cm ρ m Rel hOK hQfit
          (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) hPA o ho
      have ht := hTouch o ho out c hsome
      exact ⟨out, c, hsome, htime, hq.trans hQ, touched_card_le_of_lt ht le_rfl,
        hPost out ⟨c.data, c.touched⟩ v ht hvW hvg hrel⟩)

end CompCostAtLQueries

/-! ## §2. Clean-Exit Early-`[]` Guard & Query-Bounded Phase Halting -/

section CleanEarlyHalt

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}

theorem runInOrHalt_halt_zero (w : ℕ) (M : RAMMacros) (p : RAMProgram r) {lo hi Td : ℕ}
    {c : RAMCfg r} {d : Fin r} (hR : InR lo hi c.pc) (hT : c.time < Td) (hw : 0 < w)
    (hp : p[c.pc]? = some (.halt d d)) (hd0 : c.data.regs d = 0) :
    runInOrHalt (spec := spec) w M p lo hi Td c =
      pure (some (.inr ([], { c with time := c.time + 1 }))) := by
  have hwf0 : wordsFor w 0 = 0 := by
    simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
  have hunp0 : unpackWords w c.data.mem 0 0 = [] := by simp [unpackWords]
  have hfit0 : Fits w (0 + 0) := Nat.two_pow_pos w
  rw [runInOrHalt_step w M p lo hi Td c hR hT]; unfold ramStepWithin; rw [hp]; dsimp only
  rw [ite_eq_left (by simp [ramInstrPreCost, hd0, hwf0]; omega)]
  simp only [ramStep, hp, hd0, hwf0, hfit0, ↓reduceIte, hunp0, Nat.add_zero,
    Finset.Ico_self, Finset.union_empty, pure_bind]
  rw [ite_eq_left (by omega : c.time + 1 ≤ Td), pure_bind]; rfl

open Classical in
theorem rrGuardClean {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T} {Msg : Type}
    [BitCodec Msg] [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w cap : ℕ} {M : RAMMacros} {A : AnsPred I} (hw4 : 4 ≤ w) (g : I.Tag)
    (toRR : (I.dom g).denote → (I.cod g).denote → Option (CryptoGames.SM.RecvResult Msg))
    (hA : ∀ x y, A g x y ↔ (BitCodec.encode (toRR x y)).length ≤ cap ∧ rrFitsW w (toRR x y))
    (hsplit : ∀ x y,
      BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
      BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ BitCodec.encode (toRR x y))
    (hsplitAll : ∀ (g' : I.Tag) (x' : (I.dom g').denote) (y' : (I.cod g').denote),
      (BitCodec.encode (⟨g', x'⟩ : Σ g'' : I.Tag, (I.dom g'').denote)).length ≤
      (BitCodec.encode (⟨⟨g', x'⟩, y'⟩ : Σ q : (Σ g'' : I.Tag, (I.dom g'').denote), (wireSpec I).Range q)).length)
    {p : RAMProgram numRegs} {o : ℕ} (hblk : BlockAt p o (rrGuardBlk w cap o))
    (hPLen : ∀ x y, P ⟨g, x⟩ y → (BitCodec.encode (toRR x y)).length ≤ cap) :
    AGuardClean P w (2 * w + cap + 4) M A g p o rrGuardLen regQ regC regT (fun _ => rrGuardTime cap) := by
  have hw0 : 0 < w := by omega
  have hOK := rrGuardOKAt (M := M) hw4 g toRR hA hsplit hsplitAll hblk
  refine ⟨hOK, fun x y hP => ⟨fun hAy => ?_, fun hnA T c hpc hAns hq hFitT hFext hT o_res hm => ?_⟩⟩
  · obtain ⟨gG, hGB⟩ := hOK x y (spec := wireSpec I)
    exact blockExitsClean_of_det (hGB.congr_f (f' := fun c => pure (some (gG c)))
      (fun _ _ => by simp [hAy])) (fun _ _ hc => hc)
  · have hbsCap : (BitCodec.encode (toRR x y)).length ≤ cap := hPLen x y hP
    have hNotFit : ¬ rrFitsW w (toRR x y) := fun hF => hnA ((hA x y).2 ⟨hbsCap, hF⟩)
    let eQ := BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)
    let rr := toRR x y; let bs := BitCodec.encode rr
    let eP := BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)
    have heP_eq : eP = eQ ++ bs := hsplit x y
    obtain ⟨hbLen, hbRest⟩ := blockAt_app hblk (zeroLenGuardBlk_length cap o)
    obtain ⟨hbChk, hbEx⟩ := blockAt_app hbRest (rrCheckBody_len_export w (o + 6))
    let PreG : RAMCfg numRegs → Prop := fun c =>
      AnsBits w regC regT c eP ∧ c.data.regs regQ = eQ.length ∧
        Fits w (c.data.regs regC + c.data.regs regQ + (2 * w + cap + 4))
    obtain ⟨gL, hLB⟩ := zeroLenGuardOKAt (M := M) (ext := 2 * w + cap + 4)
      (A := fun g' x' y' => if h : g' = g then (BitCodec.encode (toRR (h ▸ x') (h ▸ y'))).length ≤ cap else True)
      g (fun x' y' => (BitCodec.encode (toRR x' y')).length) (fun _ _ => by simp)
      (fun x' y' => by rw [hsplit x' y', List.length_append]) (by omega) hbLen x y (spec := wireSpec I)
    simp only [dite_true] at hLB
    have hLDet : DetB (spec := wireSpec I) w M p o 6 PreG gL
        (fun c c' => c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
          c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
          c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
          c'.data.regs regQ = c.data.regs regQ) 5 :=
      det_of ((hLB.congr_f (fun _ _ => by simp [hbsCap])).mono (fun _ h => h)
        (fun _ _ _ ⟨hpc', _, hpost⟩ => ⟨hpc', hpost⟩) le_rfl)
    obtain ⟨gChk, hChkB0⟩ := rrCheckBody_det_export (spec := wireSpec I) (cap := cap) hw4 M p eQ rr hbsCap hbChk
    have hChkB := hChkB0.mono' (Pre' := PreG)
      (Q' := fun c c' => c'.data.regs Computational.Proofs.WordRAM.Compile.MacroWord.Nav.rN =
          (if decide (rrFitsW w rr) then 1 else 0) ∧
        c'.data.regs rZ = 0 ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regT = c.data.regs regT ∧
        c'.data.regs regQ = c.data.regs regQ)
      (fun _ ⟨hA', hQ', hF'⟩ => ⟨heP_eq ▸ hA', hQ', hF'⟩) (fun _ _ _ h => h) le_rfl
    have hPrefSpec := det_seq hLDet hChkB (fun _ _ ⟨hAns', hQ', hF'⟩ ⟨_, hM, _, _, hC, hT', hQ''⟩ =>
      ⟨⟨hT' ▸ hAns'.1, by rw [hM, hC]; exact hAns'.2.1, hC ▸ hAns'.2.2⟩,
        hQ''.trans hQ', by rw [hC, hQ'']; exact hF'⟩)
    obtain ⟨hEx0, -, hEx2⟩ := rrExit_instrs hbEx
    have hExCl : BlockExitsClean (spec := wireSpec I) P w M p (o + (6 + 145)) 3
        (fun d => d.data.regs Computational.Proofs.WordRAM.Compile.MacroWord.Nav.rN = 0 ∧ d.data.regs rZ = 0) 2 := by
      intro Td d hpcd ⟨hNd, hZd⟩ hTd o_r hm_r
      have hpcd' : d.pc = o + 151 := by omega
      rw [runInOrHalt_branch w M p (by simp only [InR]; omega) (by omega) (hpcd' ▸ hEx0)] at hm_r
      simp only [show condHolds d (.eq Computational.Proofs.WordRAM.Compile.MacroWord.Nav.rN rZ) = true by
        simp [condHolds, hNd, hZd], ↓reduceIte] at hm_r
      set d₁ := goto d (d.pc + 2)
      have hpcd₁ : d₁.pc = o + 6 + 145 + 2 := by simp only [d₁, goto_pc, hpcd']
      rw [runInOrHalt_halt_zero w M p (c := d₁) (by simp only [InR, hpcd₁]; omega)
        (by simp [d₁, goto_time]; omega) hw0 (hpcd₁ ▸ hEx2) hZd] at hm_r
      simp only [supportWhere_pure, Set.mem_singleton_iff] at hm_r; subst hm_r; rfl
    have hAll := (blockExitsClean_seq hPrefSpec (blockExitsClean_of_det (P := P) hPrefSpec (fun _ _ h => h))
      hExCl (fun _ _ h => h) (fun _ _ _ _ _ _ ⟨_, _, hN, hZ, _⟩ => ⟨by simpa [rr, hNotFit] using hN, hZ⟩)).mono
      (t' := rrGuardTime cap) (fun _ _ h => h) (by unfold rrGuardTime; dsimp only [bs, rr] at hbsCap ⊢; omega)
    refine ⟨hAll T c hpc ⟨hAns, hq, hFext⟩ hT o_res hm, fun c' heq => ?_⟩
    subst heq; obtain ⟨_, hGB⟩ := hOK x y (spec := wireSpec I)
    have hc'_in := supportWhere_subset_support P _
      ((mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + rrGuardLen) T c c').1 hm)
    rw [hGB.run c ⟨hpc, hAns, hq, hFext⟩ T hT] at hc'_in; simp [hnA] at hc'_in

private theorem self_le_ndesTD_local {S₀ : Sig} {t : Ty S₀} (L : Lay t) (w m : ℕ) : m ≤ ndesTD L w m := by
  unfold ndesTD
  have h1 : 1 * (m + 1) ≤ (layK L + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) (Nat.succ_pos _)
  omega

private theorem optRecvResult_desFOKN_local {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt) (M : RAMMacros)
    (p : RAMProgram numRegs) (off hb : ℕ)
    (hblk : BlockAt p off (sLayKDesCode ℓ (ptWidth Pt) w Pt hw (.opt recvResultT) (adm_noTbl _ rfl) off)) :
    DesFOKN (spec := spec) w M (aEnc ℓ Pt) p off
      (sLayKDesLen ℓ (ptWidth Pt) w Pt hw (.opt recvResultT) (adm_noTbl _ rfl))
      hb regC regQ regT regX (· = regFp) (.opt recvResultT)
      (ndesTD (sLay ℓ Pt (.opt recvResultT) (adm_noTbl _ rfl)) w)
      (fun bs y => BitCodec.encode (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt))) = bs ∧
        rrFitsW w (y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))) :=
  desFOKN_drop_fits (self_le_ndesTD_local _ w) fun pre bs y ⟨⟨hbs, hrr⟩, hf⟩ =>
    sLayK_desFOKN hw hPt (.opt recvResultT) rfl M p off hb hblk pre bs y
      ⟨((optRecvResult_layEnc ℓ Pt y).trans hbs).symm, optRecvResult_valFitsW y hrr (hbs.symm ▸ hf)⟩

local macro "trCh_clean_tac" tag:term:arg I:ident O:ident P:ident capS:ident hw0:ident
    ℓ:ident Pt:ident w:ident Bij:ident hDomLaw:ident ansEnc:ident MP:ident hPt:ident
    M:ident hSessL:ident hPA:ident hg:ident : tactic => `(tactic| (
  simp only [prefixLiftQueryCode]
  let g0 : ($I).Tag := .inl (.inr (.inr $tag))
  exact queryPrimOKN_stk_clean (O := $O) $P (ext := $capS) (KeepD := (· = regFp)) $hw0 g0
    (NSerS.ofNSerI (e2eSessChalSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 [true] $tag))
    (zeroLenGuardBlk_length $capS)
    (sLayKDesCode_length $ℓ (ptWidth $Pt) $w $Pt $hw0 (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl))
    (L := fun x => (BitCodec.encode (($Bij).toQ g0 x)).length + $capS) (LAns := fun _ => $capS)
    (tG := fun _ => 5) (tD := ndesTD (sLay $ℓ $Pt (.opt (ReductionDsl.B 32)) (adm_noTbl _ rfl)) $w)
    rfl (e2eSessChalSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 [true] $tag)
    (fun x => by simpa using $hDomLaw ⟨g0, x⟩ [])
    (fun p off hblk => zeroLenGuardClean_any $P $hw0 g0 (fun x y => ($ansEnc g0 x y).length)
      (fun x y => by dsimp only [prefixLiftAnsPred, g0]; rw [shortAnsAt_prefixWire_iff])
      (fun x y => by rw [prefixWireBij_sigma_split $ℓ $Pt $MP $w $hw0 g0 x y, List.length_append]) le_rfl hblk)
    (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD_local _ $w)
      (sLayK_desFOKN_of_fits $hw0 $hPt (($I).cod g0) rfl rfl $M p off hb hblk))
    (fun x y hA => by dsimp only [prefixLiftAnsPred, g0] at hA
                      exact ⟨BitCodec.encode (α := Option Bytes) y,
                        by rw [sLay_layEnc]; rcases y with _ | _ <;> rfl,
                        (shortAnsAt_prefixWire_iff $ℓ $Pt _ _ _).1 hA,
                        prefixWireBij_sigma_split $ℓ $Pt $MP $w $hw0 g0 x y⟩)
    (fun x y hA => $hSessL $tag x y hA) (fun x y hP => $hSessL $tag x y ($hPA g0 x y $hg hP))
    (fun _ _ _ => le_rfl) (ndesTD_mono _ $w)))

local macro "dlIj_clean_tac" tag:term:arg I:ident O:ident P:ident capS:ident hw0:ident hw4:ident
    ℓ:ident Pt:ident w:ident Bij:ident hDomLaw:ident MP:ident hPt:ident M:ident
    hsplitLenAll:ident hSessL:ident hPA:ident hg:ident : tactic => `(tactic| (
  simp only [prefixLiftQueryCode]
  let g0 : ($I).Tag := .inl (.inr (.inr $tag))
  exact queryPrimOKN_stk_clean (O := $O) $P (ext := 2 * $w + $capS + 4) (KeepD := (· = regFp)) $hw0 g0
    (NSerS.ofNSerI (e2eSessChalSer (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 [true] $tag))
    (rrGuardBlk_length $w $capS)
    (sLayKDesCode_length $ℓ (ptWidth $Pt) $w $Pt $hw0 (.opt recvResultT) (adm_noTbl _ rfl))
    (L := fun x => (BitCodec.encode (($Bij).toQ g0 x)).length + $capS) (LAns := fun _ => $capS)
    (tG := fun _ => rrGuardTime $capS) (tD := ndesTD (sLay $ℓ $Pt (.opt recvResultT) (adm_noTbl _ rfl)) $w)
    rfl (e2eSessChalSer_bits (ℓ := $ℓ) (Pt := $Pt) $w regQ_ge13 [true] $tag)
    (fun x => by simpa using $hDomLaw ⟨g0, x⟩ [])
    (fun p off hblk => rrGuardClean $P $hw4 g0 (fun _ y => y.map (recvResultDec (ℓ := $ℓ) (Pt := $Pt)))
      (fun x y => by dsimp only [prefixLiftAnsPred, g0]; rw [shortAnsAt_prefixWire_iff]; rfl)
      (fun x y => prefixWireBij_sigma_split $ℓ $Pt $MP $w $hw0 g0 x y) $hsplitLenAll hblk
      (fun x y hP => by
        have h := $hPA g0 x y $hg hP; dsimp only [prefixLiftShortAns, g0] at h
        exact (shortAnsAt_prefixWire_iff $ℓ $Pt _ _ _).1 h))
    (fun p off hb hblk => optRecvResult_desFOKN_local $hw0 $hPt $M p off hb hblk)
    (fun x y hA => by dsimp only [prefixLiftAnsPred, g0] at hA
                      exact ⟨BitCodec.encode (y.map (recvResultDec (ℓ := $ℓ) (Pt := $Pt))),
                        ⟨rfl, hA.2⟩, (shortAnsAt_prefixWire_iff $ℓ $Pt _ _ _).1 hA.1,
                        prefixWireBij_sigma_split $ℓ $Pt $MP $w $hw0 g0 x y⟩)
    (fun x y hA => $hSessL $tag x y hA.1) (fun x y hP => $hSessL $tag x y ($hPA g0 x y $hg hP))
    (fun _ _ _ => le_rfl) (ndesTD_mono _ $w)))

theorem prefixLiftQueryCode_cleanOn {ℓ w capM capS B : ℕ}
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {O : Ops (atomicSig ℓ Pt)} {M : RAMMacros} {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
    (P : ∀ q : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain,
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q → Prop)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt) (hw4 : 4 ≤ w)
    (hPA : ∀ g x y, e2eActiveTag g → P ⟨g, x⟩ y → prefixLiftShortAns ℓ Pt MP w hw0 capM capS g x y) :
    QueryCodeCleanOn (O := O) P w M (aEnc ℓ Pt) (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) B
      e2eActiveTag (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 capM capS) := by
  let I := prefixLiftIface ℓ Pt MP w hw0; let Bij := prefixWireBij ℓ Pt MP w hw0
  let ansEnc := fun (g' : I.Tag) (x' : (I.dom g').denote) (y' : (I.cod g').denote) =>
    prefixWireAnsEnc ℓ Pt (Bij.toQ g' x') (Bij.ansFwd g' x' y')
  have hDomLaw :
      @LawfulBitCodec (Σ g : I.Tag, (I.dom g).denote)
        (instBitCodecPrefixLiftDom ℓ Pt MP w hw0) :=
    lawful_wireBij_domCodec Bij (lawful_prefixWire_domain ℓ Pt hLaw)
  have hLenAdd : ∀ (g' : I.Tag) (x' : (I.dom g').denote) (y' : (I.cod g').denote) (cap : ℕ),
      (ansEnc g' x' y').length ≤ cap →
      (BitCodec.encode (⟨⟨g', x'⟩, y'⟩ :
        Σ q : (Σ g'' : I.Tag, (I.dom g'').denote), (wireSpec I).Range q)).length ≤
      (BitCodec.encode (Bij.toQ g' x')).length + cap := fun g' x' y' _ hle => by
    rw [prefixWireBij_sigma_split ℓ Pt MP w hw0 g' x' y', List.length_append]
    exact Nat.add_le_add_left hle _
  have hsplitLenAll : ∀ (g' : I.Tag) (x' : (I.dom g').denote) (y' : (I.cod g').denote),
      (BitCodec.encode (⟨g', x'⟩ : Σ g'' : I.Tag, (I.dom g'').denote)).length ≤
      (BitCodec.encode (⟨⟨g', x'⟩, y'⟩ :
        Σ q : (Σ g'' : I.Tag, (I.dom g'').denote), (wireSpec I).Range q)).length :=
    fun g' x' y' => by rw [prefixWireBij_sigma_split, List.length_append]; omega
  intro g hg
  refine PrimOKCClean.mono_time ?_ (fun _ => Nat.le_add_left _ (B * I.qCost g))
  rcases g with (⟨o, ho⟩ | (s | gS)) | r
  · have hnh : isNonHmacE2EOp o = true := hg
    let S0 := e2eOpSer MP (Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0) w o ho hnh
    let g0 : I.Tag := .inl (.inl ⟨o, ho⟩); let gCap := e2eOpGuardCap ℓ o
    have hbits : ∀ x,
        S0.2.bits x = BitCodec.encode (⟨g0, x⟩ : Σ g' : I.Tag, (I.dom g').denote) :=
      e2eOpSer_bits MP _ (Inst2.e2eSessionWireBijR ℓ Pt w hw0) w o ho hnh
    have hlay : ∀ x y,
        layEnc (aEnc ℓ Pt)
          (sLay ℓ Pt (I.cod g0) (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) y =
        ansEnc g0 x y := fun x y => by
      rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
      · exact Bool.noConfusion ho
      · exact sessCodLay_layEnc (.curve .decEncCheck) y
      · exact sessCodLay_layEnc (.curve .checkRatchetKeyOnCurve) y
      · exact sessCodLay_layEnc .ptEnc y
      · exact sessCodLay_layEnc .ptDec y
      · exact sessCodLay_layEnc (.sym os) y
      · exact sessCodLay_layEnc (.spqr osp) y
      · exact pqxdhOp_layEnc ℓ Pt op x y
    have hPredIff : ∀ x y,
        prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g0 x y ↔
          (ansEnc g0 x y).length ≤ gCap := fun x y => by
      dsimp only [prefixLiftAnsPred, g0, gCap]
      rw [shortAnsAt_prefixWire_iff]
      exact ⟨fun h => h hnh, fun h _ => h⟩
    have hShortLen : ∀ x y,
        prefixLiftShortAns ℓ Pt MP w hw0 capM capS g0 x y →
        (ansEnc g0 x y).length ≤
          e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length := fun x y hS => by
      dsimp only [prefixLiftShortAns, g0] at hS
      exact (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 (hS hnh)
    by_cases hpow : isPow8E2EOp o = true
    · obtain rfl := (isPow8E2EOp_eq_iff o).1 hpow
      have hpowT : isPow8E2EOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT)
          (.inr (.inr (.inr (.inr .pow8)))) = true := rfl
      simp only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpowT, ↓reduceIte,
        e2eOpRawExt, e2eOpGuardCap]
      exact queryPrimOKN_stk_clean (O := O) P (ext := 2 ^ 17) (KeepD := (· = regFp)) hw0 g0 S0.2
        (zeroLenGuardBlk_length (2 ^ 17)) (wordBaseDesCode_length w)
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + 2 ^ 17)
        (LAns := fun _ => 2 ^ 17) (tG := fun _ => 5) (tD := wordBaseTD w)
        rfl hbits (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun p off hblk => zeroLenGuardClean_any P hw0 g0 (fun x y => (ansEnc g0 x y).length)
          hPredIff (fun x y => by
            rw [prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y, List.length_append]) le_rfl hblk)
        (fun p off hb hblk => wordBase_desFOKN_cap17 hw0 (aEnc ℓ Pt) (.pbytes 32) M p off hb hblk)
        (fun x y hA => ⟨ansEnc g0 x y,
          ⟨(hlay x y).symm.trans (sLay_layEnc _ _ y), (hPredIff x y).1 hA⟩,
          (hPredIff x y).1 hA, prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y⟩)
        (fun x y hA => hLenAdd g0 x y _
          (hShortLen x y (prefixLiftShortAns_of_ansPred MP hw0 g0 x y hA)))
        (fun x y hP => hLenAdd g0 x y _ (hShortLen x y (hPA g0 x y hg hP)))
        (fun _ _ _ => le_rfl) (wordBaseTD_mono w)
    · have hpowF : isPow8E2EOp o = false := Bool.eq_false_iff.2 hpow
      simp only [prefixLiftQueryCode, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte]
      let mkNonPow8 (ext : ℕ) (L : (I.dom g0).denote → ℕ) (hCapLe : gCap ≤ ext)
          (hRawLe : ∀ x, (BitCodec.encode (Bij.toQ g0 x)).length +
            e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length ≤ L x) :=
        queryPrimOKN_stk_clean (O := O) P (ext := ext) (KeepD := (· = regFp))
          hw0 g0 S0.2 (zeroLenGuardBlk_length gCap)
          (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw0 _ _)
          (L := L) (LAns := fun _ => gCap) (tG := fun _ => 5)
          (tD := ndesTD (sLay ℓ Pt _ (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) w)
          rfl hbits (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
          (fun p off hblk => zeroLenGuardClean_any P hw0 g0 (fun x y => (ansEnc g0 x y).length)
            hPredIff (fun x y => by
              rw [prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y, List.length_append]) hCapLe hblk)
          (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD_local _ w)
            (sLayK_desFOKN_of_fits hw0 hPt (I.cod g0)
              (e2eOpCod_adm MP _ o ho) (e2eOpCod_noNatTag MP _ o ho) M p off hb hblk))
          (fun x y hA => ⟨ansEnc g0 x y, (hlay x y).symm, (hPredIff x y).1 hA,
            prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y⟩)
          (fun x y hA => (hLenAdd g0 x y _
            (hShortLen x y (prefixLiftShortAns_of_ansPred MP hw0 g0 x y hA))).trans (hRawLe x))
          (fun x y hP => (hLenAdd g0 x y _
            (hShortLen x y (hPA g0 x y hg hP))).trans (hRawLe x))
          (fun _ _ _ => le_rfl) (ndesTD_mono _ w)
      by_cases hdyn : isDynAnsE2EOp o = true
      · have hRawDyn : ∀ x, e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length =
            (BitCodec.encode (Bij.toQ g0 x)).length + (18 * ℓ + 2 ^ 18) := fun x => by
          rcases o with (_ | (_ | _)) | ((_ | _) | os | (_ | _)) <;>
            try exact Bool.noConfusion hdyn
          cases os <;> first | exact Bool.noConfusion hdyn | (dsimp only [e2eOpRawExt]; omega)
        have hRaw0 : e2eOpRawExt ℓ o 0 = 18 * ℓ + 2 ^ 18 := by
          rcases o with (_ | (_ | _)) | ((_ | _) | os | (_ | _)) <;>
            try exact Bool.noConfusion hdyn
          cases os <;> first | exact Bool.noConfusion hdyn | (dsimp only [e2eOpRawExt]; omega)
        exact PrimOKCClean.mono_time (mkNonPow8 (18 * ℓ + 2 ^ 18)
          (fun x => (BitCodec.encode (Bij.toQ g0 x)).length +
            e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length)
          (by have := e2eOpGuardCap_le_rawExt ℓ o 0; dsimp only [gCap]; omega) (fun _ => le_rfl))
          (fun x => by
            have hr := hRawDyn x; dsimp only [Bij, g0, gCap, S0] at hr ⊢; rw [hr]; omega)
      · have hdynF : isDynAnsE2EOp o = false := Bool.eq_false_iff.2 hdyn
        have hRawStat : ∀ n, e2eOpRawExt ℓ o n = e2eOpRawExt ℓ o 0 := fun n => by
          rcases o with (_ | (_ | _)) | ((_ | _) | os | (osp | op)) <;> try rfl
          · cases os <;> first | exact Bool.noConfusion hdynF | rfl
          · cases osp <;> rfl
        simp only [hRawStat]
        exact mkNonPow8 (e2eOpRawExt ℓ o 0)
          (fun x => (BitCodec.encode (Bij.toQ g0 x)).length + e2eOpRawExt ℓ o 0)
          (e2eOpGuardCap_le_rawExt ℓ o 0) (fun x => by rw [hRawStat])
  · nomatch s
  · have hSessL : ∀ (t : E2ESessionTag) (x : (I.dom (.inl (.inr (.inr t)))).denote)
        (y : (I.cod (.inl (.inr (.inr t)))).denote),
        prefixLiftShortAns ℓ Pt MP w hw0 capM capS (.inl (.inr (.inr t))) x y →
        (BitCodec.encode (⟨⟨.inl (.inr (.inr t)), x⟩, y⟩ :
          Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤
        (BitCodec.encode (Bij.toQ (.inl (.inr (.inr t))) x)).length + capS := fun t x y hS => by
      dsimp only [prefixLiftShortAns] at hS
      exact hLenAdd (.inl (.inr (.inr t))) x y capS
        (by simpa [Bij] using (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hS)
    cases gS with
    | tr => trCh_clean_tac .tr I O P capS hw0 ℓ Pt w Bij hDomLaw ansEnc MP hPt M hSessL hPA hg
    | ch => trCh_clean_tac .ch I O P capS hw0 ℓ Pt w Bij hDomLaw ansEnc MP hPt M hSessL hPA hg
    | dl => dlIj_clean_tac .dl I O P capS hw0 hw4 ℓ Pt w Bij hDomLaw MP hPt M hsplitLenAll hSessL hPA hg
    | ij => dlIj_clean_tac .ij I O P capS hw0 hw4 ℓ Pt w Bij hDomLaw MP hPt M hsplitLenAll hSessL hPA hg
    | cr =>
      simp only [prefixLiftQueryCode]
      let g0 : I.Tag := .inl (.inr (.inr .cr))
      exact queryPrimOKN_stk_clean (O := O) P (ext := capS) (KeepD := (· = regFp)) hw0 g0
        (NSerS.ofNSerI (e2eSessChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr))
        (zeroLenGuardBlk_length capS) (optBaseTailDesCode_length w)
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + capS) (LAns := fun _ => capS)
        (tG := fun _ => 5) (tD := optBaseTailTD w)
        rfl (e2eSessChalSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr)
        (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun p off hblk => zeroLenGuardClean_any P hw0 g0 (fun x y => (ansEnc g0 x y).length)
          (fun x y => by dsimp only [prefixLiftAnsPred, g0]; rw [shortAnsAt_prefixWire_iff])
          (fun x y => by
            rw [prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y, List.length_append]) le_rfl hblk)
        (fun p off hb hblk => optBaseTail_desFOKN hw0 (aEnc ℓ Pt) .ghostSt M p off hb hblk)
        (fun x y hA => by
          dsimp only [prefixLiftAnsPred, g0] at hA
          have h := (shortAnsAt_prefixWire_iff ℓ Pt _ _ _).1 hA
          exact ⟨match y with | none => [false] | some a => true :: BitCodec.encode a,
            by rcases y with _ | _ <;> rfl, by rcases y with _ | _ <;> exact h,
            by rw [prefixWireBij_sigma_split ℓ Pt MP w hw0 g0 x y]; rcases y with _ | _ <;> rfl⟩)
        (fun x y hA => hSessL .cr x y hA) (fun x y hP => hSessL .cr x y (hPA g0 x y hg hP))
        (fun _ _ _ => le_rfl) (optBaseTailTD_mono w)
  · exact hg.elim

private theorem ramStep_nonQuery_queries {w : ℕ} {M : RAMMacros} {p : RAMProgram r} {c : RAMCfg r}
    (hNotQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol)) :
    ∀ s ∈ support (ramStep (spec := spec) w M p c),
      (∀ c', s = .next c' → c'.queries = c.queries) ∧ (∀ out c', s = .halt out c' → c'.queries = c.queries) := by
  have hFlt : (∀ c', (RAMStep.fault : RAMStep r) = .next c' → c'.queries = c.queries) ∧
      (∀ out c', (RAMStep.fault : RAMStep r) = .halt out c' → c'.queries = c.queries) :=
    ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  intro s hs; unfold ramStep at hs
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hs; subst hs; exact hFlt
  · simp only [hp] at hs
    cases instr with
    | const _ _ | bin _ _ _ _ =>
      dsimp only at hs; split_ifs at hs <;> simp at hs <;> subst hs
      · exact ⟨fun _ h => by cases h; rfl, fun _ _ h => nomatch h⟩
      · exact hFlt
    | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ =>
      simp at hs; subst hs; exact ⟨fun _ h => by cases h; rfl, fun _ _ h => nomatch h⟩
    | halt _ _ =>
      dsimp only at hs; split_ifs at hs <;> simp at hs <;> subst hs
      · exact ⟨(fun _ h => nomatch h), (fun _ _ h => by cases h; rfl)⟩
      · exact hFlt
    | rand _ _ =>
      rw [mem_support_bind_iff] at hs; obtain ⟨_, -, hs⟩ := hs
      split_ifs at hs <;> simp at hs <;> subst hs
      · exact ⟨fun _ h => by cases h; rfl, fun _ _ h => nomatch h⟩
      · exact hFlt
    | «macro» _ _ =>
      dsimp only at hs; split_ifs at hs
      · rw [mem_support_bind_iff] at hs; obtain ⟨_ | _, -, hs⟩ := hs
        · simp at hs; subst hs; exact hFlt
        · dsimp only at hs; split_ifs at hs <;> simp at hs <;> subst hs
          · exact ⟨fun _ h => by cases h; rfl, fun _ _ h => nomatch h⟩
          · exact hFlt
      · simp at hs; subst hs; exact hFlt
    | query ptr len o ol => exact (hNotQ ptr len o ol hp).elim

private theorem ramStepWithin_nonQuery_queries {w : ℕ} {M : RAMMacros} {maxTime : ℕ}
    {p : RAMProgram r} {c : RAMCfg r} (hNotQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol)) :
    ∀ s ∈ support (ramStepWithin (spec := spec) w M maxTime p c),
      (∀ c', s = .next c' → c'.queries = c.queries) ∧ (∀ out c', s = .halt out c' → c'.queries = c.queries) := by
  have hFlt : (∀ c', (RAMStep.fault : RAMStep r) = .next c' → c'.queries = c.queries) ∧
      (∀ out c', (RAMStep.fault : RAMStep r) = .halt out c' → c'.queries = c.queries) :=
    ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  intro s hs; unfold ramStepWithin at hs
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hs; subst hs; exact hFlt
  · simp only [hp] at hs; split_ifs at hs
    · rw [mem_support_bind_iff] at hs; obtain ⟨s₀, hs₀, hs⟩ := hs
      have hq := ramStep_nonQuery_queries hNotQ s₀ hs₀
      rcases s₀ with c' | ⟨out, c'⟩ | _
      · dsimp only at hs; split_ifs at hs <;> simp at hs <;> subst hs
        · exact ⟨fun _ h => by cases h; exact hq.1 c' rfl, fun _ _ h => nomatch h⟩
        · exact hFlt
      · dsimp only at hs; split_ifs at hs <;> simp at hs <;> subst hs
        · exact ⟨(fun _ h => nomatch h), (fun _ _ h => by cases h; exact hq.2 out c' rfl)⟩
        · exact hFlt
      · simp at hs; subst hs; exact hFlt
    · simp at hs; subst hs; exact hFlt

private theorem ramStepWithin_query_cases_q {w : ℕ} {M : RAMMacros} {maxTime : ℕ}
    {p : RAMProgram r} {c : RAMCfg r} {ptr len o ol : Fin r}
    (hpc : p[c.pc]? = some (.query ptr len o ol)) :
    (∀ s ∈ support (ramStepWithin (spec := spec) w M maxTime p c), s = .fault) ∨
    ∃ (q : spec.Domain) (k : spec.Range q → RAMStep r),
      ramStepWithin (spec := spec) w M maxTime p c =
        ((query (spec := unifSpec + spec) (.inr q) : OracleComp (unifSpec + spec) (spec.Range q)) >>=
          fun ans => pure (k ans)) ∧
      (∀ ans c', k ans = .next c' → c'.queries = c.queries + 1) ∧
      (∀ ans out c', k ans ≠ .halt out c') := by
  unfold ramStepWithin; simp only [hpc]; split_ifs with hpre
  · unfold ramStep; simp only [hpc]; split_ifs with hf
    · rcases hd : BitCodec.decode (α := spec.Domain)
          (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, rest⟩
      · left; simp
      · right
        have pull_if (P : Prop) [Decidable P] (x y : RAMStep r) :
            (if P then (pure x : OracleComp (unifSpec + spec) (RAMStep r)) else pure y) =
              pure (if P then x else y) := by split_ifs <;> rfl
        simp only [pull_if, bind_assoc, pure_bind]
        let kStep : spec.Range q → RAMStep r := fun ans =>
          let enc := BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')
          let pk := packBits w enc
          if Fits w enc.length ∧ Fits w (c.data.regs o + pk.length) then
            let c' : RAMCfg r :=
              { pc := c.pc + 1
                data := { regs := Function.update c.data.regs ol enc.length
                          mem := writeWords c.data.mem (c.data.regs o) pk }
                time := c.time + 1 + wordsFor w (c.data.regs len) + pk.length
                queries := c.queries + 1
                touched := c.touched ∪ Finset.Ico (c.data.regs ptr) (c.data.regs ptr + wordsFor w (c.data.regs len)) ∪
                  Finset.Ico (c.data.regs o) (c.data.regs o + pk.length) }
            if c'.time ≤ maxTime then .next c' else .fault
          else .fault
        refine ⟨q, kStep, bind_congr fun ans => by dsimp only [kStep]; split_ifs <;> simp [*],
          fun ans c' h => by dsimp only [kStep] at h; split_ifs at h; cases h; rfl,
          fun ans out c' h => by dsimp only [kStep] at h; split_ifs at h⟩
    · left; simp
  · left; simp

private theorem ramRunWithin_queries_le_of_wCost_one (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (maxTime : ℕ) :
    ∀ (fuel rem : ℕ) (c : RAMCfg r),
      WCost P (fun _ => 1) (ramRunWithin (spec := spec) w M p maxTime fuel c) rem →
      ∀ out c_end, some (out, c_end) ∈ supportWhere P (ramRunWithin (spec := spec) w M p maxTime fuel c) →
        c_end.queries ≤ c.queries + rem := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ hm; simp [ramRunWithin] at hm
  | succ fuel ih =>
    intro rem c hW out c_end hm; simp only [ramRunWithin] at hW hm
    by_cases hQ : ∃ ptr len o ol, p[c.pc]? = some (.query ptr len o ol)
    · obtain ⟨ptr, len, o, ol, hpc⟩ := hQ
      rcases ramStepWithin_query_cases_q (spec := spec) (w := w) (M := M) (maxTime := maxTime) hpc with
        hF | ⟨q, k, hstep, hkn, hkh⟩
      · obtain ⟨s, hs, hcont⟩ := (mem_supportWhere_bind P).1 hm
        rw [hF s (supportWhere_subset_support P _ hs)] at hcont; simp at hcont
      · rw [hstep, bind_assoc] at hW hm; rw [wCost_query_inr_bind] at hW
        rw [mem_supportWhere_query_inr_bind] at hm; obtain ⟨a, ha, hka⟩ := hm
        have hWc := hW.2 a ha; rw [pure_bind] at hka hWc
        rcases hk : k a with c' | ⟨out', c'⟩ | _
        · rw [hk] at hka hWc; have := hkn a c' hk; have := ih (rem - 1) c' hWc out c_end hka; omega
        · exact (hkh a out' c' hk).elim
        · rw [hk] at hka; simp at hka
    · push Not at hQ
      obtain ⟨s, hs, hcont⟩ := (mem_supportWhere_bind P).1 hm
      obtain ⟨r', hr', hWcont⟩ := wCost_of_bind hW hs
      have hq := ramStepWithin_nonQuery_queries (spec := spec) (w := w) (M := M) (maxTime := maxTime)
        hQ s (supportWhere_subset_support P _ hs)
      rcases s with c' | ⟨out', c'⟩ | _
      · have := ih r' c' hWcont out c_end hcont; have := hq.1 c' rfl; omega
      · simp only [supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hcont
        rcases hcont with ⟨rfl, rfl⟩; have := hq.2 out c_end rfl; omega
      · simp at hcont

private theorem ramRunPhase_queries_le_of_wCost_one (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (fuel rem : ℕ) (snap : RAMSnapshot r) (bs : List Bool)
    (hW : WCost P (fun _ => 1) (ramRunPhase (spec := spec) w M p fuel snap bs) rem) :
    ∀ out c_end, some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := spec) w M p fuel snap bs) →
      c_end.queries ≤ rem := fun out c_end hm => by
  unfold ramRunPhase at hW hm
  rcases hload : ramLoad w snap bs with _ | c0
  · simp [hload] at hm
  · simp only [hload] at hW hm
    have := ramLoad_queries_zero hload
    have := ramRunWithin_queries_le_of_wCost_one P w M p fuel fuel rem c0 hW out c_end hm; omega

abbrev wireAnsOk {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (A : AnsPred I) : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop :=
  fun q a => A q.1 q.2 a

open Classical in
theorem mem_gsupp_of_mem_supportWhere {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    {a : α} (ha : a ∈ supportWhere (wireAnsOk A) oa) : a ∈ gsupp I A oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp only [supportWhere, construct_pure, Set.mem_singleton_iff] at ha; subst ha; simp [gsupp]
  | query_bind t mx ih =>
    rcases t with u | ⟨g, x⟩
    · simp only [supportWhere, construct_query_bind, Set.mem_iUnion] at ha
      obtain ⟨v, hv⟩ := ha; have ihv := ih v hv; simp only [gsupp, Set.mem_ofPred_eq] at ihv ⊢
      rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff]; exact ⟨v, by simp, ihv⟩
    · simp only [supportWhere, construct_query_bind, Set.mem_iUnion, exists_prop] at ha
      obtain ⟨y, hy, hv⟩ := ha; have ihy := ih y hv; simp only [gsupp, Set.mem_ofPred_eq] at ihy ⊢
      rw [run_simulateQ_ansGuard_inr, mem_support_bind_iff]; exact ⟨y, by simp, by simpa [hy] using ihy⟩

open Classical in
private theorem wCost_run_ansGuard {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (Ans : AnsPred I) (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (wt : (wireSpec I).Domain → ℕ) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ B, WCost (wireAnsOk Ans) wt oa B → WCost P wt (simulateQ (ansGuard I Ans) oa).run B := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; simp [WCost]
  | query_bind t mx ih =>
    intro B h; simp only [WCost, construct_query_bind] at h
    rcases t with u | ⟨g, x⟩
    · rw [run_simulateQ_ansGuard_inl]; simp only [WCost, construct_query_bind]; exact fun v => ih v B (h v)
    · rw [run_simulateQ_ansGuard_inr]; simp only [WCost, construct_query_bind]
      refine ⟨h.1, fun y _ => ?_⟩
      by_cases ha : Ans g x y
      · simp only [ha, ↓reduceIte]; exact ih y (B - wt ⟨g, x⟩) (h.2 y ha)
      · simp only [ha, ↓reduceIte]; exact wCost_pure none _

theorem phase_clean_wCost_dom {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {g : Gen} {lB req tB : ℕ} {F_time : Env Γ → ℕ}
    (hg : GenOKCFClean P w M enc Ans g lB req F_time cm)
    (pc : PhaseCode) (hreq : req ≤ pc.room) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρ : Env Γ) (htB : F_time ρ ≤ tB) (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : DesSerOKG I w M enc Ans pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB
      snap bs cm ρ m Rel) (hfits : compFitsW w enc Ans cm ρ)
    {wt : (wireSpec I).Domain → ℕ} {B : ℕ} (hWE : WCost (wireAnsOk Ans) wt (wireEval cm ρ) B) :
    WCost P wt (ramRunPhase (spec := wireSpec I) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length))
      fuel snap bs) B := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  let Pprog := phaseProg pc (g pc.offs pc.dst pc.pre.length)
  have hok := ok Pprog pc.offs pc.dst pc.room pc.pre.length hreq (blockAt_append _ _ _)
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  have htm : time ρ ≤ tB := (htb ρ).trans htB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
  obtain ⟨F, hAG, hEqA, hJ⟩ := hok.1 ρ hb
  have hhalt : Pprog[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [Pprog, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0 by omega]
  have hc0_pc : c0.pc = 0 := ramLoad_pc hload; have hc0_t : c0.time = 0 := ramLoad_time hload
  have hpP := hP.post c0 ⟨hc0_pc, rfl⟩ (gP c0) (by simp)
  have hgP_pc : (gP c0).pc = pc.pre.length := by have := hpP.1.1; omega
  have hgP_t : (gP c0).time ≤ tP := by omega
  have hpre_tm : FramePre w enc ρ pc.offs hb pc.dst pc.room (time ρ) (gP c0) :=
    Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head hpre htm
  have hRunBody : runIn (spec := wireSpec I) w M Pprog pc.pre.length (pc.pre.length + lB) fuel (gP c0) =
      Option.map Prod.snd <$> F (gP c0) := hJ.run (gP c0) hgP_pc ⟨hpre_tm, hfits⟩ fuel (by omega)
  have hW_body : WCost P wt (runIn (spec := wireSpec I) w M Pprog pc.pre.length (pc.pre.length + lB) fuel (gP c0)) B := by
    rw [hRunBody, wCost_map_iff, ← hAG (gP c0), ← wCost_map_iff (Option.map Prod.fst), hEqA (gP c0)]
    exact wCost_run_ansGuard Ans P wt (wireEval cm ρ) B hWE
  have hW_from_gP : ∀ F', WCost P wt (ramRunWithin (spec := wireSpec I) w M Pprog fuel F' (gP c0)) B :=
    fun F' => wCost_ramRunWithin_of_runIn P wt w M Pprog pc.pre.length (pc.pre.length + lB) fuel F' (gP c0) B hW_body
      fun c₂ hc₂ F'' => by
        have hc₂_raw := supportWhere_subset_support P _ hc₂; rw [hRunBody, support_map] at hc₂_raw
        obtain ⟨_ | ⟨v, c₂'⟩, ho', he⟩ := hc₂_raw
        · cases he
        · have heq : c₂' = c₂ := Option.some.inj he; subst c₂'
          obtain ⟨hpc₂, htm₂, hd, hv⟩ := hJ.post (gP c0) hgP_pc ⟨hpre_tm, hfits⟩ v c₂ ho'
          obtain ⟨hPreS, hFitH, hWordsH, -⟩ := hsuf (time ρ) htm v c₂ hpc₂ hd hv
          refine wCost_ramRunWithin_of_runIn P wt w M Pprog (pc.pre.length + lB)
            (pc.pre.length + lB + pc.suf.length) fuel F'' c₂ 0
            (by rw [hS.run c₂ ⟨hpc₂, hPreS⟩ fuel (by omega)]; exact wCost_pure _ 0) fun c₃ hc₃ F''' => ?_
          have hc₃_raw := supportWhere_subset_support P _ hc₃
          rw [hS.run c₂ ⟨hpc₂, hPreS⟩ fuel (by omega), support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₃_raw
          subst hc₃_raw; have hpS := hS.post c₂ ⟨hpc₂, hPreS⟩ (gS c₂) (by simp)
          cases F''' with
          | zero => rw [ramRunWithin_zero]; exact wCost_pure none 0
          | succ F4 =>
            rw [ramRunWithin_halt w M Pprog fuel (gS c₂) pc.ptr pc.len (by rw [hpS.1.1]; exact hhalt) hFitH (by omega) F4]
            exact wCost_pure _ 0
  unfold ramRunPhase; rw [hload]
  have hP0_run : runIn (spec := wireSpec I) w M Pprog 0 pc.pre.length fuel c0 = pure (some (gP c0)) := by
    simpa [Nat.zero_add] using hP.run c0 ⟨hc0_pc, rfl⟩ fuel (by omega)
  simpa only [Nat.zero_add] using wCost_ramRunWithin_of_runIn_add P wt w M Pprog 0 pc.pre.length fuel fuel c0 0 B
    (by rw [hP0_run]; exact wCost_pure _ 0) fun c₁ hc₁ F' => by
      have hc₁_raw := supportWhere_subset_support P _ hc₁
      rw [hP0_run, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₁_raw
      subst hc₁_raw; exact hW_from_gP F'

theorem ramPhaseHaltsAt_of_clean_wireIso_q
    {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T}
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (w : ℕ) (M : RAMMacros)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (pc : PhaseCode) {g : Gen} {lB req tB : ℕ} {Γ : List (Ty S₀)} {t : Ty S₀}
    {F : Env Γ → ℕ} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (fuel Q Sp : ℕ) (ansW : W.Domain → ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hg : GenOKCFClean (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans g lB req F cm)
    (hreq : req ≤ pc.room) (htB : F ρ ≤ tB) (hqB : compCostAtL cm ρ ≤ Q)
    (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel) (hfits : compFitsW w enc Ans cm ρ)
    (hds : DesSerOKG I w M enc Ans pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs cm ρ m Rel)
    (hTouch : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ))
        (ramRunPhase (spec := wireSpec I) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < Sp)
    (hPostNil : ∀ s : RAMSnapshot numRegs, (∀ a ∈ s.touched, a < Sp) → post [] s)
    (hPost : ∀ out (s : RAMSnapshot numRegs) v, (∀ a ∈ s.touched, a < Sp) →
      v ∈ gsupp I Ans (wireEval cm ρ) → Rel (out, s) (m v) → post out s) :
    RAMPhaseHaltsAt W w M (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel Q Sp ansW post snap bs := by
  set P0 := ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)
  set prog := phaseProg pc (g pc.offs pc.dst pc.pre.length)
  have hW_phase := phase_clean_wCost_dom P0 hg pc hreq fuel snap bs ρ htB hFuel hds hfits
    (wCost_of_guarded (wireAnsOk Ans) (fun _ _ _ _ h => h) (wireEval cm ρ) (compCostAtL cm ρ)
      (wireEval_queriesWithin_compCostAtL Ans (fun _ _ => True) cm ρ (compQFit_true Ans cm ρ)))
  refine ramPhaseHaltsAt_wireIso e (ramPhaseHaltsAt_of_where w M prog fuel Q Sp (ansW ∘ e.toQ) post snap bs
    P0 (fun _ _ h => h) fun o ho => ?_)
  obtain ⟨out, c_end, rfl, ht_le, -, hrel_imp⟩ :=
    phase_clean_haltsAt_core P0 hg pc hreq fuel snap bs ρ htB hFuel hds hfits o ho
  refine ⟨out, c_end, rfl, ht_le,
    (ramRunPhase_queries_le_of_wCost_one P0 w M prog fuel (compCostAtL cm ρ) snap bs hW_phase out c_end ho).trans hqB,
    touched_card_le_of_lt (hTouch ho) le_rfl, ?_⟩
  by_cases hne : out = []
  · subst hne; exact hPostNil ⟨c_end.data, c_end.touched⟩ (hTouch ho)
  · obtain ⟨v, hv, hrel⟩ := hrel_imp hne; exact hPost out ⟨c_end.data, c_end.touched⟩ v (hTouch ho) hv hrel

end CleanEarlyHalt

/-! ## §3. Challenger-Level `< S_R` Phase Closers & Master `phases_halt` Closer -/

section PhaseHaltAssembly

local instance instBhGRangeBitCodec {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec t

@[reducible] local instance instPrefixLiftDomCodec {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} :
    BitCodec (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) := (prefixWireBij ℓ Pt MP w hw0).domCodec

@[reducible] local instance instPrefixLiftPairCodec {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} :
    BitCodec (Σ q : (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote),
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q) := (prefixWireBij ℓ Pt MP w hw0).pairCodec

@[expose] def isPow8Tag {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {w : ℕ} {hw0 : 0 < w} : (prefixLiftIface ℓ Pt MP w hw0).Tag → Prop
  | .inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), _⟩) => True
  | _ => False

@[expose] def prefixNoSessQDom (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) : (g : (prefixLiftIface ℓ Pt MP w hw0).Tag) →
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop :=
  fun g x => ∀ sq, (prefixWireBij ℓ Pt MP w hw0).toQ g x = .inr sq → False

@[expose] def prefixStage2QDom (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w nIO : ℕ) (hw0 : 0 < w) : (g : (prefixLiftIface ℓ Pt MP w hw0).Tag) →
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote → Prop :=
  fun g x => ∀ sq, (prefixWireBij ℓ Pt MP w hw0).toQ g x = .inr sq → (BitCodec.encode sq).length ≤ nIO

private def isPureOrPow8E2EOp0 {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} : (e2eOps ℓ P C K decT encT).Op → Prop
  | .inl _ | .inr (.inr .pow8) => True
  | _ => False

private def isPureOrPow8AtomicOp {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} : (atomicE2EOps ℓ P C K decT encT).Op → Prop
  | .inl (.inl _) | .inr (.inr (.inr (.inr .pow8))) => True
  | _ => False

private theorem exprOps_renExpr_p {S₀ : Sig} {O : Ops S₀} {Pred : O.Op → Prop}
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀} (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    ExprOps Pred (renExpr f e) ↔ ExprOps Pred e := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => exact Iff.rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih f
  | op _ _ ih => exact and_congr Iff.rfl (ih f)
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
    exact and_congr (ih1 f) (ih2 f)
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
    exact and_congr (ih1 f) (ih2 _)
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 f))
  | caseOpt _ _ _ ih1 ih2 ih3 => exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 _))
  | caseSum _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 => exact and_congr (ih1 f) (and_congr (ih2 _) (ih3 _))

private theorem compOps_renComp_p {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Pred : O.Op → Prop} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t) : CompOps Pred (renComp f c) ↔ CompOps Pred c := by
  induction c generalizing Γ₂ with
  | ret e | sample _ e | query _ e => exact exprOps_renExpr_p f e
  | bind _ _ ih1 ih2 => exact and_congr (ih1 f) (ih2 _)
  | ite b _ _ ih1 ih2 => exact and_congr (exprOps_renExpr_p f b) (and_congr (ih1 f) (ih2 f))
  | caseOpt b _ _ ih1 ih2 => exact and_congr (exprOps_renExpr_p f b) (and_congr (ih1 f) (ih2 _))
  | caseSum b _ _ ih1 ih2 => exact and_congr (exprOps_renExpr_p f b) (and_congr (ih1 _) (ih2 _))
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih => exact and_congr (exprOps_renExpr_p f e) (ih _)
  | consumeFirstM _ l _ mk ih => exact and_congr (exprOps_renExpr_p f l) (and_congr (ih _) (exprOps_renExpr_p _ mk))
  | foldM _ l z _ ih => exact and_congr (exprOps_renExpr_p f l) (and_congr (exprOps_renExpr_p f z) (ih _))

private theorem queriesIn_renComp_p {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t) : QueriesIn U (renComp f c) ↔ QueriesIn U c := by
  induction c generalizing Γ₂ with
  | ret _ | sample _ _ | query _ _ => exact Iff.rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact and_congr (ih1 _) (ih2 _)
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih _

private theorem exprOps_castExpr_p {S₀ : Sig} {O : Ops S₀} {Pred : O.Op → Prop}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    ExprOps Pred (castExpr h e) ↔ ExprOps Pred e := by cases h; exact Iff.rfl

private theorem compOps_castComp_p {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Pred : O.Op → Prop} {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂)
    (c : Comp O I Γ t₁) : CompOps Pred (castComp h c) ↔ CompOps Pred c := by cases h; exact Iff.rfl

private theorem exprOps_liftE2EExpr_pow8 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {e : Expr (e2eOps ℓ P C K decT encT) Γ t} (he : ExprOps isPureOrPow8E2EOp0 e) :
    ExprOps isPureOrPow8AtomicOp (liftE2EExpr (Pt := Pt) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih =>
    refine (exprOps_castExpr_p _ _).2 ⟨?_, (exprOps_castExpr_p _ _).2 (ih he.2)⟩
    have h1 := he.1
    rcases o with p | (cc | c)
    · cases p <;> trivial
    · cases cc <;> simp [isPureOrPow8E2EOp0] at h1
    · cases c <;> simp [isPureOrPow8E2EOp0] at h1; trivial
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1 he.1, ih2 he.2.1, ih3 he.2.2⟩

private theorem compOps_liftSessionComp_pow8 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {c : Comp (e2eOps ℓ P C K decT encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t}
    (hc : CompOps isPureOrPow8E2EOp0 c) :
    CompOps isPureOrPow8AtomicOp (liftSessionComp (Pt := Pt) c) := by
  induction c with
  | ret e => exact exprOps_liftE2EExpr_pow8 hc
  | bind _ _ ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨exprOps_liftE2EExpr_pow8 hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
  | sample _ _ | query _ _ =>
    exact (compOps_castComp_p _ _).2 ((exprOps_castExpr_p _ _).2 (exprOps_liftE2EExpr_pow8 hc))
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    exact ⟨exprOps_liftE2EExpr_pow8 hc.1, ih hc.2⟩
  | consumeFirstM _ _ _ _ ih => exact ⟨exprOps_liftE2EExpr_pow8 hc.1, ih hc.2.1, exprOps_liftE2EExpr_pow8 hc.2.2⟩
  | foldM _ _ _ _ ih => exact ⟨exprOps_liftE2EExpr_pow8 hc.1, exprOps_liftE2EExpr_pow8 hc.2.1, ih hc.2.2⟩

private theorem queriesIn_castComp {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {P : I₀.Tag → Prop} {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀}
    (h : t₁ = t₂) (c : Comp O₀ I₀ Γ t₁) : QueriesIn P (castComp h c) ↔ QueriesIn P c := by cases h; rfl

private theorem queriesIn_false_liftSessionComp {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {c : Comp (e2eOps ℓ P C K decT encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t}
    (hc : QueriesIn (fun _ => False) c) : QueriesIn (fun _ => False) (liftSessionComp (Pt := Pt) c) := by
  induction c with
  | ret _ => trivial
  | sample _ _ => exact (queriesIn_castComp _ _).2 trivial
  | query _ _ => exact hc.elim
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨ih1 hc.1, ih2 hc.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

private theorem liftPureRed2_queriesIn_isPow8 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (R_raw : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hInit : CompOps isPureOrPow8AtomicOp R_raw.init ∧ QueriesIn (fun _ => False) R_raw.init)
    (hCD : CompOps isPureOrPow8AtomicOp R_raw.chDone ∧ QueriesIn (fun _ => False) R_raw.chDone)
    (hRes : CompOps isPureOrPow8AtomicOp R_raw.resume ∧ QueriesIn (fun _ => False) R_raw.resume)
    (hFin : CompOps isPureOrPow8AtomicOp R_raw.finish ∧ QueriesIn (fun _ => False) R_raw.finish) :
    let Rp := liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_raw))
    QueriesIn isPow8Tag Rp.init ∧ QueriesIn isPow8Tag Rp.chDone ∧
    QueriesIn isPow8Tag Rp.resume ∧ QueriesIn isPow8Tag Rp.finish := by
  intro Rp
  let f := e2eSessionReSampFn ℓ Pt w hw0; let I₀ := Inst2.e2eSessionTargetIfaceR ℓ Pt w hw0
  let Emb := modelE ℓ Pt (SessG ℓ); let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
  let stbl := noStbl (T' := unifSpec + (MPrimG ℓ Pt + SessG ℓ)) I₀; let Rt := e2eRest ℓ Pt (SessG ℓ)
  have hLift : ∀ {Γ t} (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eSessionTargetIface ℓ Pt) Γ t),
      CompOps isPureOrPow8AtomicOp c → QueriesIn (fun _ => False) c →
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) (Comp.inlR _ Rt (liftC I₀ Emb tbl stbl (reSampC f c))) :=
    fun c hc hq => (queriesIn_inlR _ _ _).2 (queriesIn_liftC (fun _ hs => nomatch hs) _
      (Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono (fun o hp ho => by
        rcases o with (p | _) | (_ | _ | (_ | op))
        · exact Bool.noConfusion ho
        · exact hp.elim
        · exact hp.elim
        · exact hp.elim
        · exact hp.elim
        · cases op <;> simp [isPureOrPow8AtomicOp] at hp; trivial) _ ((compOps_reSampC f _ c).2 hc))
      ((queriesIn_reSampC f _ c).2 hq))
  exact ⟨(queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 (hLift _ hInit.1 hInit.2)),
    (queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 (hLift _ hCD.1 hCD.2)),
    (queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 (hLift _ hRes.1 hRes.2)),
    (queriesIn_compUnInl _ _).2 ((queriesIn_compUnInl _ _).2 (hLift _ hFin.1 hFin.2))⟩

theorem haltedPurePrefixRed2Sat_queriesIn_isPow8Tag {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k
    QueriesIn isPow8Tag Rp.init ∧ QueriesIn isPow8Tag Rp.chDone ∧
    QueriesIn isPow8Tag Rp.resume ∧ QueriesIn isPow8Tag Rp.finish := by
  intro Rp
  let Re := redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst
  refine liftPureRed2_queriesIn_isPow8 S ℓ MP w hw0 (Re.prefixRed k)
    ⟨by simp [Re, redsHalted, prefixRedHalted, prefixSubprogramsHalted, emptyDrvStateHaltedE, CompOps, ExprOps], trivial⟩
    ⟨by simp [Re, redsHalted, prefixRedHalted, prefixSubprogramsHalted, defaultPrefixCtxHaltedE,
      e2ePureE, isPureOrPow8AtomicOp, CompOps, ExprOps], trivial⟩
    ⟨by dsimp only [Re, redsHalted, prefixRedHalted, prefixSubprogramsHalted, drvSetBitHaltedE,
          lift1Expr, Expr.v0, Expr.v1, Expr.v2, CompOps, ExprOps]
        exact ⟨trivial, ⟨⟨trivial, trivial⟩, (exprOps_renExpr_p _ _).2
          (exprOps_liftE2EExpr_pow8 (by simp [drvSetBitE, ExprOps]))⟩, trivial⟩, trivial⟩ ?_
  dsimp only [Re, redsHalted, prefixRedHalted, prefixSubprogramsHalted, finishPrefixHaltedClampedC,
    lift1Comp, Expr.v0, Expr.v1, Expr.v2, CompOps, ExprOps, QueriesIn]
  have hFO : CompOps isPureOrPow8E2EOp0 (finishPrefixClampedC (S := S) (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) qStart (min b.q_on b.q_total)
      (Γ := [.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)]) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))) := by
    simp [finishPrefixClampedC, drvPaused, drvSt, boolXorE, testedInitSessionsFreshE,
      isKeyIndInitStillFreshE, keyIndInitCorrClauseE, keyIndPartnerE, optPow8EqE,
      isHonestUncorruptedPeerSomeE, isSpkRevealedE, drvWonE, eLet, eCaseOpt, eFind, eAny, isNoneE, orE,
      boolEqE, stSess, stPrin, stSpk, stResp, ieTested, ieFresh, iePeerIk, iePeerSpk, iePeerOpk,
      iePeerPq, ieSpkHon, ieOpkHon, ieHdr, ieRev, reHdr, reIk, reSpk, reOpk, rePq, reSendHon, reRev,
      hdrIkA, hdrEkA, hdrKemCt, peIkPk, peCorr, beRev, beSpkPk, drvInsts, miGs, gsB, gsWin, e2ePureOp,
      e2eCryptoOp, isPureOrPow8E2EOp0, Expr.v0, Expr.v1, v, Ext.wk, CompOps, ExprOps]
  exact ⟨⟨⟨trivial, trivial, trivial⟩, (compOps_renComp_p _ _).2 (compOps_liftSessionComp_pow8 hFO)⟩,
    ⟨trivial, (queriesIn_renComp_p _ _).2 (queriesIn_false_liftSessionComp
      (by dsimp only [finishPrefixClampedC, QueriesIn]; exact ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial⟩))⟩⟩

theorem compFullEMF_twoOps_extOKOn_cap_aEnc_35 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] {w : ℕ}
    (hw : 64 ≤ w) (M : RAMMacros) (twoOps : TwoUncoveredInlineOps ℓ Pt w) :
    ExtOKOn (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w M (aEnc ℓ Pt) 35 (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact compFullEMF_extOKOn_cap ℓ Pt w 35 hw (by decide) M (extraTblOfTwoOps twoOps)
    (extraTblOfTwoOps_ok twoOps).1 (extraTblOfTwoOps_ok twoOps).2

theorem prefixLiftAnsPred_of_wireShortAns_isPow8 {ℓ w nAns nIO : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hnAns : nAns ≤ nIO)
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag) (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote)
    (y : ((prefixLiftIface ℓ Pt MP w hw0).cod g).denote) (hg : isPow8Tag g)
    (hShort : prefixLiftWireShortAns ℓ Pt MP w hw0 nAns ⟨g, x⟩ y) :
    prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO g x y := by
  have hs := prefixLiftShortAns_of_wireShortAns MP hw0 hnAns g x y hShort
  rcases g with (⟨(_ | _) | (_ | _ | (_ | op)), ho⟩ | (_ | _)) | _ <;> try exact hg.elim
  cases op <;> try exact hg.elim
  exact hs

theorem InvN_mono_Δ {S₀ : Sig} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {HB Δ Δ' Q k : ℕ} {σ : Ty S₀} {snap : RAMSnapshot numRegs} {s : σ.denote}
    (hle : Δ ≤ Δ') (h : InvN w enc HB Δ Q σ k snap s) : InvN w enc HB Δ' Q σ k snap s :=
  ⟨h.1, le_trans h.2.1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _), h.2.2⟩

theorem InvPQT_mono_Δ {S : Setup} {ℓ w FB HB Δ Δ' q₁ q₂ : ℕ} {Pt : Type} [BitCodec Pt]
    {π σ : Ty (atomicSig ℓ Pt)} {t : (BhG S ℓ).Domain} {snap : RAMSnapshot numRegs}
    {pv : π.denote} {s : σ.denote} (hle : Δ ≤ Δ')
    (h : InvPQT S ℓ w FB HB Δ q₁ q₂ Pt π σ t snap pv s) :
    InvPQT S ℓ w FB HB Δ' q₁ q₂ Pt π σ t snap pv s := ⟨InvN_mono_Δ hle h.1, h.2⟩

theorem compFin2_dsFin_touched_add {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ_loop q₁ q₂ xMax lB tB tD tS B : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB) (cm : Comp O I [σ, .bool, .bool] .bool)
    (cAOut cIn₂ cOut : WireCodec Bool)
    (hcAOut : cAOut = nativeWire false) (hcIn₂ : cIn₂ = nativeWire false) (hcOut : cOut = nativeWire false)
    {s : σ.denote} {b y : Bool} {m : ℕ} (hm : m ≤ q₂) {snap : RAMSnapshot numRegs}
    (hWH : Fits w (HB + (q₁ + q₂ + 2) * Δ_loop + (tD + tB) + tS))
    (hL : LayoutOK FB HB dst room) (hdst : 2 < dst) (htD : w + 90 ≤ tD) (htS : 23 ≤ tS)
    (hinv : Inv2N w (aEnc ℓ Pt) HB Δ_loop q₁ q₂ σ m snap s)
    (hin : InOK w HB (cAOut.encode b ++ cIn₂.encode y))
    (hB : HB + (q₁ + q₂ + 2) * Δ_loop + (tD + tB) + tS ≤ B) :
    DesSerOKGT I w M (aEnc ℓ Pt) A (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap (cAOut.encode b ++ cIn₂.encode y) cm (.cons s (.cons b (.cons y .nil)) : Env [σ, .bool, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) =>
        p.1 = BitCodec.encode o ∧ p.1 ≠ [] ∧ cOut.decode p.1 = some (o, []) ∧ cOut.decodeOut p.1 = o) B := by
  subst hcAOut hcIn₂ hcOut
  set pc := compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst with hpcDef
  set P := phaseProg pc body with hPdef
  set bs := (nativeWire false).encode b ++ (nativeWire false).encode y with hbsDef
  let lay := boolPairLayA (ℓ := ℓ) (Pt := Pt)
  set lD := natDesLen (aEnc ℓ Pt) hw lay ⟨trivial, trivial⟩ with hlD
  obtain ⟨-, hHB0, hFB⟩ := hL; obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := HB + (q₁ + q₂ + 2) * Δ_loop + (tD + tB)
  have hmul : (q₁ + q₂ + 1 - m + 1) * Δ_loop ≤ (q₁ + q₂ + 2) * Δ_loop :=
    Nat.mul_le_mul_right _ (by omega)
  have hsnap_hp : snap.data.regs regHp ≤ HB + (q₁ + q₂ + 2) * Δ_loop := by
    change snap.data.regs regHp ≤ HB + (q₁ + q₂ + 1 - m + 1) * Δ_loop at hinv2; omega
  have hFm : Fits w Hm := fits_mono hWH (by omega)
  have hload := ramLoad_eq w HB snap bs hin (fits_mono hFm (by omega))
  have hhp0 : (loadCfg w snap bs).data.regs regHp = snap.data.regs regHp := rfl
  have hst0 : (loadCfg w snap bs).data.regs regSt = snap.data.regs regSt := rfl
  have h0 : BlockAt P 0 (ndesPhaseCode w (aEnc ℓ Pt) hw lay ⟨trivial, trivial⟩ 0 ++
      (finGlue FB ++ (body ++ (finLoadCode dst ++
        (natSerSuf (boolSerA (ℓ := ℓ) (Pt := Pt) w []) (lD + 11 + lB + 3) ++ [.halt regOut regLen]))))) := by
    rw [hPdef, hpcDef]; simp only [compFin2PC, phaseProg, natFin2PC, hlD, lay, List.append_assoc]
    exact blockAt_whole _
  have htdBY : ndesSlopeTD lay w bs.length ≤ tD := by
    rw [show bs.length = 2 by rw [hbsDef]; cases b <;> cases y <;> rfl]
    simp [lay, boolPairLayA, ndesSlopeTD, laySlope, layConst]; omega
  refine natDesSerOK_haltVT hw M (aEnc ℓ Pt) pc body lB tB lD HB Hm tD tS B
    (ndesPhaseCode w (aEnc ℓ Pt) hw lay ⟨trivial, trivial⟩ 0)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) (boolSerA_t w []) (finGlue FB) (finLoadCode dst) HB
    (by rw [hlD]; exact ndesPhaseCode_len_natDesLen (aEnc ℓ Pt) hw lay ⟨trivial, trivial⟩ 0)
    hlB rfl rfl rfl rfl (by simp [hpcDef, compFin2PC, natFin2PC, finGlue, splitCode, store3Code])
    (by simp [hpcDef, compFin2PC, natFin2PC, finLoadCode]) rfl rfl hB _
    (ndesPhase_desOK (spec := wireSpec I) lay ⟨trivial, trivial⟩ rfl hw M P 0 HB tD (fun bs' q' => bs' = bs ∧ q' = (b, y))
      (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ (boolPairLayA_layEnc b y).symm, hq ▸ boolPairLayA_layOK (b, y), ⟨trivial, trivial⟩, hb ▸ htdBY⟩) h0.left)
    (ndesPhaseCode_touched (spec := wireSpec I) (M := M) hw lay ⟨trivial, trivial⟩ rfl 0 HB tD bs (b, y)
      (boolPairLayA_layEnc b y).symm (boolPairLayA_layOK (b, y)) ⟨trivial, trivial⟩ htdBY h0.left)
    (fun _ => True) (fun bs' o => bs' = (boolSerA (ℓ := ℓ) (Pt := Pt) w []).bits o)
    (fun o _ => by rw [boolSerA_time]; omega) (fun _ _ => rfl) _ hload (b, y) ⟨rfl, rfl⟩
    ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega, by rw [hhp0]; exact fits_mono hWH (by omega)⟩
    (by rw [hhp0]; omega) _ (t := .bool) id _ _ ?_
  intro cD ⟨⟨_, _, _, xrA, xrB⟩, hD1, hD2, hDm, hDst⟩
  rw [hhp0] at hD1 hD2 hDm; rw [hst0] at hDst
  obtain ⟨e1, e2, e3, e4⟩ := finGlue_exec FB cD; rw [hDst] at e3 e4
  set c1 := execs (finGlue FB) cD
  obtain ⟨u0, u1, u2, u3⟩ := upd3_apply cD.data.mem (snap.data.regs regSt)
    (cD.data.mem (cD.data.regs regX)) (cD.data.mem (cD.data.regs regX + 1)) FB
  have hag : AgreeOn HB (cD.data.regs regHp) cD.data.mem c1.data.mem :=
    fun a _ _ => by rw [e4]; exact u3 a (Or.inr (by omega))
  have hag0 : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a ha1 ha2 => by
    rw [e4, u3 a (Or.inr (by omega)), hDm a ha2]; exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
  have hsA : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
    rw [show c1.data.mem FB = snap.data.regs regSt by rw [e4, u0]]
    exact Repr_transfer w (aEnc ℓ Pt) hag0 hD1 σ s _ hinv3
  have hbA : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem .bool b (c1.data.mem (FB + 1)) := by
    rw [show c1.data.mem (FB + 1) = cD.data.mem (cD.data.regs regX) by rw [e4, u1]]
    exact Repr_stable w (aEnc ℓ Pt) hag .bool b _ xrA
  have hyA : Repr w (aEnc ℓ Pt) HB (cD.data.regs regHp) c1.data.mem .bool y (c1.data.mem (FB + 2)) := by
    rw [show c1.data.mem (FB + 2) = cD.data.mem (cD.data.regs regX + 1) by rw [e4, u2]]
    exact Repr_stable w (aEnc ℓ Pt) hag .bool y _ xrB
  refine ⟨finGlue_safe w FB cD (fits_mono hFm (by omega)) (fits_mono hFm (by omega)),
    finGlue_instrsTouchedBelow FB B cD (by omega) (by omega), ?_, by rw [e2]; omega, ?_⟩
  · show FrameRepr w (aEnc ℓ Pt) HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons b (.cons y .nil)) : Env [σ, .bool, .bool]) [0, 1, 2] ∧
      (∀ o ∈ [0, 1, 2], o < dst) ∧ 0 < HB ∧ c1.data.regs regFp + dst + room ≤ HB ∧
      HB ≤ c1.data.regs regHp ∧ Fits w (c1.data.regs regHp + tB) ∧
      EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons b (.cons y .nil)) : Env [σ, .bool, .bool])
    rw [e1, e2]
    exact ⟨⟨hsA, hbA, hyA, trivial⟩, fun o ho => by simp at ho; omega, hHB0, by omega, by omega,
      fits_mono hFm (by omega), ⟨Repr_valFitsW w (aEnc ℓ Pt) _ _ _ σ s _ hsA,
        Repr_valFitsW w (aEnc ℓ Pt) _ _ _ .bool b _ hbA, Repr_valFitsW w (aEnc ℓ Pt) _ _ _ .bool y _ hyA, trivial⟩⟩
  · intro v c' hv _
    obtain ⟨d1, d2, d3, d4, -⟩ := hv
    simp only [e1, e2, hpcDef, compFin2PC, natFin2PC] at d1 d2 d3 d4
    obtain ⟨g1, -, g3, -, g5⟩ := finLoadCode_exec dst c'
    refine ⟨finLoadCode_safe w dst c' (fits_mono hFm (by omega)) (by rw [d1]; exact fits_mono hFm (by omega)),
      finLoadCode_instrsTouchedBelow dst B c' (by rw [d1]; omega), v, trivial,
      ⟨by rw [g1, g3, g5, d1]; exact d4, by rw [g3]; omega, by rw [g3]; omega, hWH⟩, fun _ o1 _ _ _ _ => ?_⟩
    dsimp only; rw [o1, boolSerA_bits]; cases v <;> exact ⟨rfl, by decide, rfl, rfl⟩

theorem phases_halt_of_desSerOK_and_touched_gen {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nAns nIO qTot S_R : ℕ)
    (hWin : RAMWordWindow w) (hnAns_le : nAns ≤ nIO) (hnAns_pos : 1 ≤ nAns)
    (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) nIO)
    (hA_eq : qcs.A = prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) nIO)
    (hqc_clean : QueryCodeCleanOn (O := atomicPureOps ℓ Pt)
      (prefixLiftWireShortAns ℓ Pt MP w (hwPos hWin) nAns) w RAMMacros.none (aEnc ℓ Pt)
      qcs.A 35 e2eActiveTag qcs.qc)
    (hqc_canon : ∀ (Q : ∀ g : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag,
        ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop),
      QueryCodeCanonOn (O := atomicPureOps ℓ Pt) (prefixLiftWireShortAns ℓ Pt MP w (hwPos hWin) nAns)
        Q (prefixLiftExactBuf MP (hwPos hWin) Q) w (aEnc ℓ Pt) qcs.A 35 e2eActiveTag qcs.qc)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hOps : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp)
    (hAct : RedQueriesIn2 e2eActiveTag Rp)
    (hPow8 : QueriesIn (@isPow8Tag ℓ Pt _ MP w (hwPos hWin)) Rp.init ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w (hwPos hWin)) Rp.chDone ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w (hwPos hWin)) Rp.resume ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w (hwPos hWin)) Rp.finish)
    (rc : RedCode2) (a₁ b₁ a₂ b₂ qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ)
    (PausedT : (BhG S ℓ).Domain → Prop)
    (Inv1 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop)
    (InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → Rp.π.denote → Rp.σ.denote → Prop)
    (Inv2 : ℕ → RAMSnapshot numRegs → Rp.σ.denote → Prop)
    (Reach1 : ℕ → Rp.σ.denote → Prop) (ReachP : (BhG S ℓ).Domain → Rp.π.denote → Rp.σ.denote → Prop)
    (Reach2 : ℕ → Rp.σ.denote → Prop)
    (XI : Env [.unit] → ℕ) (XS₁ : Env [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (XC : Env [Rp.σ, .bool] → ℕ) (XR : Env [Rp.σ, Rp.π, .bool] → ℕ)
    (XS₂ : Env [Rp.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ) (XF : Env [Rp.σ, .bool, .bool] → ℕ)
    (fP fO : (BhG S ℓ).Domain → ℕ) :
    let hw0 := hwPos hWin
    let J := prefixLiftIface ℓ Pt MP w hw0
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let ws := prefixWire S ℓ Pt
    let P_wire := prefixLiftWireShortAns ℓ Pt MP w hw0 nAns
    let qEnv := fun (s : Rp.σ.denote) (t : (BhG S ℓ).Domain) =>
      (.cons s (.cons (Cd.qenc t) .nil) : Env [Rp.σ, Cd.Q])
    let tchOK := fun (pc : PhaseCode) {Γ tOut} (c : Comp (atomicPureOps ℓ Pt) J Γ tOut)
        (snap : RAMSnapshot numRegs) (bs : List Bool) =>
      ∀ fuel {out c_end}, some (out, c_end) ∈ supportWhere P_wire
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none (compilePhase w E EC pc c) fuel snap bs) →
        ∀ a ∈ c_end.touched, a < S_R
    (compReq E EC Rp.init ≤ rc.init.room ∧ compReq E EC Rp.handlePre ≤ rc.pre.room ∧
      compReq E EC Rp.chDone ≤ rc.cd.room ∧ compReq E EC Rp.resume ≤ rc.res.room ∧
      compReq E EC Rp.handlePost ≤ rc.post.room ∧ compReq E EC Rp.finish ≤ rc.fin.room) →
    (CompXB qcs.A E EC Rp.init XI ∧ XI (.cons () .nil) ≤ rc.init.xMax ∧
      CompXB qcs.A E EC Rp.handlePre XS₁ ∧ CompXB qcs.A E EC Rp.chDone XC ∧
      CompXB qcs.A E EC Rp.resume XR ∧ CompXB qcs.A E EC Rp.handlePost XS₂ ∧
      CompXB qcs.A E EC Rp.finish XF) →
    ((∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
        XC (.cons s (.cons bOut .nil)) ≤ rc.cd.xMax) ∧
      (∀ t snap pv s (y : Bool), PausedT t → (ws.game.encQ t).length ≤ nIO → InvP t snap pv s →
        ReachP t pv s → XR (.cons s (.cons pv (.cons y .nil))) ≤ rc.res.xMax) ∧
      (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
        XF (.cons s (.cons bOut (.cons y .nil))) ≤ rc.fin.xMax)) →
    (compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.init (.cons () .nil) ∧
      (∀ m t snap s, (ws.game.encQ t).length ≤ nIO → m < qTot →
        Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.handlePre (qEnv s t)) ∧
      (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.chDone (.cons s (.cons bOut .nil))) ∧
      (∀ t snap pv s (y : Bool), PausedT t → (ws.game.encQ t).length ≤ nIO →
        InvP t snap pv s → ReachP t pv s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.resume
          (.cons s (.cons pv (.cons y .nil)))) ∧
      (∀ m t snap s, (ws.game.encQ t).length ≤ nIO → m < qTot →
        Inv2 (m + 1) snap s → Reach2 (m + 1) s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.handlePost (qEnv s t)) ∧
      (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
        compFitsW w (@sEnc (atomicSig ℓ Pt) _) qcs.A Rp.finish
          (.cons s (.cons bOut (.cons y .nil))))) →
    (Rp.init.cost ≤ qInit ∧ Rp.chDone.cost ≤ qCD ∧ Rp.resume.cost ≤ qRes ∧ Rp.finish.cost ≤ qFin ∧
      ∀ (s : Rp.σ.denote) (t : (BhG S ℓ).Domain) (ki : Fin 2), ws.game.kind t = ki.val →
        compCostAtL Rp.handlePre (qEnv s t) ≤ qPreK ki ∧
        compCostAtL Rp.handlePost (qEnv s t) ≤ qPostK ki) →
    ((∀ t, (ws.game.encQ t).length ≤ nIO →
        fP t ≤ stepFuel w (phaseFuel 35 rc.pre Rp.handlePre) [a₁, b₁] ws.game t) ∧
      (∀ t, (ws.game.encQ t).length ≤ nIO →
        fO t ≤ stepFuel w (phaseFuel 35 rc.post Rp.handlePost) [a₂, b₂] ws.game t)) →
    (∀ m t snap s, (ws.game.encQ t).length ≤ nIO → m < qTot →
      Inv1 (m + 1) snap s → Reach1 (m + 1) s →
      compQFit qcs.A (prefixNoSessQDom ℓ Pt MP w hw0) Rp.handlePre (qEnv s t)) →
    (∀ m t snap s, (ws.game.encQ t).length ≤ nIO → m < qTot →
      Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      compQFit qcs.A (prefixStage2QDom ℓ Pt MP w nIO hw0) Rp.handlePost (qEnv s t)) →
    ((∀ z ∈ gsupp J qcs.A (wireEval Rp.init (.cons () .nil)), Reach1 qTot z.2) ∧
      (∀ m t s, (ws.game.encQ t).length ≤ nIO → m < qTot → Reach1 (m + 1) s →
        (∀ r s', .inl (r, s') ∈ gsupp J qcs.A (wireEval Rp.handlePre (qEnv s t)) → Reach1 m s') ∧
        (∀ c pv s', .inr (c, pv, s') ∈ gsupp J qcs.A (wireEval Rp.handlePre (qEnv s t)) →
          ReachP t pv s')) ∧
      (∀ m s (bOut : Bool), m ≤ qTot → Reach1 m s →
        ∀ c ∈ gsupp J qcs.A (wireEval Rp.chDone (.cons s (.cons bOut .nil))), Reach2 qTot s) ∧
      (∀ t pv s (y : Bool), PausedT t → (ws.game.encQ t).length ≤ nIO → ReachP t pv s →
        ∀ z ∈ gsupp J qcs.A (wireEval Rp.resume (.cons s (.cons pv (.cons y .nil)))),
          Reach2 qTot z.2) ∧
      (∀ m t s, (ws.game.encQ t).length ≤ nIO → m < qTot → Reach2 (m + 1) s →
        ∀ z ∈ gsupp J qcs.A (wireEval Rp.handlePost (qEnv s t)), Reach2 m z.2)) →
    DesSerOK J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) rc.init
      (compilePhase w E EC rc.init Rp.init) (compLen E EC Rp.init)
      (35 * Rp.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs)
      (ws.cIn₁.encode ()) (.prod .unit Rp.σ) (.cons () .nil : Env [.unit]) id
      (fun p q => (∃ a tail, ws.cAIn.decode p.1 = some (a, tail)) ∧ Inv1 qTot p.2 q.2) →
    (∀ m t snap s, (ws.game.encQ t).length ≤ nIO → m < qTot →
      Inv1 (m + 1) snap s → Reach1 (m + 1) s →
      rc.pre.tPre + (35 * compCostAtL Rp.handlePre (qEnv s t) + XS₁ (qEnv s t)) +
        rc.pre.tSuf + 1 ≤ fP t ∧
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.pre
        (compilePhase w E EC rc.pre Rp.handlePre) (compLen E EC Rp.handlePre)
        (35 * compCostAtL Rp.handlePre (qEnv s t) + XS₁ (qEnv s t)) snap (ws.game.encQ t)
        Rp.handlePre (qEnv s t) id (fun p o => Sum.elim
          (fun u => ∃ resp, p.1 = false :: resp ∧ resp = BitCodec.encode (ws.game.decR t resp) ∧
            resp.length ≤ bhAnsBudgetTight S ℓ t ∧ Inv1 m p.2 u.2)
          (fun u => PausedT t ∧ ∃ chBits, p.1 = true :: chBits ∧
            (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧ InvP t p.2 u.2.1 u.2.2) o)) →
    (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.cd
        (compilePhase w E EC rc.cd Rp.chDone) (compLen E EC Rp.chDone)
        (35 * Rp.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode bOut)
        Rp.chDone (.cons s (.cons bOut .nil)) id
        (fun p _ => (∃ ch tail, ws.cCh.decode p.1 = some (ch, tail)) ∧ Inv2 qTot p.2 s)) →
    (∀ snap pv s t (y : Bool), PausedT t → (ws.game.encQ t).length ≤ nIO →
      InvP t snap pv s → ReachP t pv s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.res
        (compilePhase w E EC rc.res Rp.resume) (compLen E EC Rp.resume)
        (35 * Rp.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y)
        Rp.resume (.cons s (.cons pv (.cons y .nil)))
        (fun p => (Cd.rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧
          p.1.length ≤ bhAnsBudgetTight S ℓ t ∧ Inv2 qTot p.2 q.2)) →
    (∀ m t snap s, (ws.game.encQ t).length ≤ nIO → m < qTot →
      Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      rc.post.tPre + (35 * compCostAtL Rp.handlePost (qEnv s t) + XS₂ (qEnv s t)) +
        rc.post.tSuf + 1 ≤ fO t ∧
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.post
        (compilePhase w E EC rc.post Rp.handlePost) (compLen E EC Rp.handlePost)
        (35 * compCostAtL Rp.handlePost (qEnv s t) + XS₂ (qEnv s t)) snap (ws.game.encQ t)
        Rp.handlePost (qEnv s t) (fun p => (Cd.rdec t p.1, p.2))
        (fun p q => p.1 = BitCodec.encode (ws.game.decR t p.1) ∧
          (isBhDlOrIj t → p.1.length ≤ 8 * ℓ + 1024) ∧ Inv2 m p.2 q.2)) →
    (∀ m snap s bOut (y : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
      DesSerOKG J w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) qcs.A rc.fin
        (compilePhase w E EC rc.fin Rp.finish) (compLen E EC Rp.finish)
        (35 * Rp.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode y)
        Rp.finish (.cons s (.cons bOut (.cons y .nil))) id
        (fun p _ => ∃ out tail, ws.cOut.decode p.1 = some (out, tail))) →
    (tchOK rc.init Rp.init (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) ∧
      (∀ m snap s t, m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s →
        (ws.game.encQ t).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
        tchOK rc.pre Rp.handlePre snap (ws.game.encQ t)) ∧
      (∀ m snap s bOut, m ≤ qTot → Inv1 m snap s → Reach1 m s →
        (∀ a ∈ snap.touched, a < S_R) → tchOK rc.cd Rp.chDone snap (ws.cAOut.encode bOut)) ∧
      (∀ snap pv s t x₂, PausedT t → (ws.game.encQ t).length ≤ nIO →
        InvP t snap pv s → ReachP t pv s → (∀ a ∈ snap.touched, a < S_R) →
        tchOK rc.res Rp.resume snap (ws.cIn₂.encode x₂)) ∧
      (∀ m snap s t, m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
        (ws.game.encQ t).length ≤ nIO → (∀ a ∈ snap.touched, a < S_R) →
        tchOK rc.post Rp.handlePost snap (ws.game.encQ t)) ∧
      (∀ m snap s bOut x₂, m ≤ qTot → Inv2 m snap s → Reach2 m s →
        (∀ a ∈ snap.touched, a < S_R) →
        tchOK rc.fin Rp.finish snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂))) →
    let W_chal := MPrimG ℓ Pt + SessG ℓ
    let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
    let qBufOK₁ : ℕ → List Bool → Prop := fun _ bs => bs.head? = some false
    let qBufOK₂ : ℕ → List Bool → Prop := fun rawLen bs =>
      match bs with
      | false :: _ => True
      | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq
    (∀ x₁ : Unit, (ws.cIn₁.encode x₁).length ≤ nIO →
      RAMPhaseHaltsStepAt W_chal w R.initP R.tInit qInit S_R ansChal memOK
        (fun outBits snap₀ => (∃ a tail, ws.cAIn.decode outBits = some (a, tail)) ∧
          ∃ s₀, Inv1 qTot snap₀ s₀ ∧ Reach1 qTot s₀)
        (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.initP R.tInit ansChal
        (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁)) ∧
    (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2),
      m < qTot → Inv1 (m + 1) snap s → Reach1 (m + 1) s → ws.game.kind t = ki.val →
      (ws.game.encQ t).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game t) (qPreK ki) S_R ansChal memOK
        (fun outBits snap' => match outBits with
          | true :: chBits => PausedT t ∧
              (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧
              ∃ pv s', InvP t snap' pv s' ∧ ReachP t pv s'
          | false :: respBits => respBits = BitCodec.encode (ws.game.decR t respBits) ∧
              respBits.length ≤ bhAnsBudgetTight S ℓ t ∧ ∃ s', Inv1 m snap' s' ∧ Reach1 m s'
          | [] => True) snap (ws.game.encQ t) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.handlePreP
        (stepFuel w R.tPre R.tPreK ws.game t) ansChal snap (ws.game.encQ t)) ∧
    (∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s →
      (ws.cAOut.encode bOut).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.chDoneP R.tCD qCD S_R ansChal memOK
        (fun chBits snap' => (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧
          ∃ s₂, Inv2 qTot snap' s₂ ∧ Reach2 qTot s₂) snap (ws.cAOut.encode bOut) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.chDoneP R.tCD ansChal
        snap (ws.cAOut.encode bOut)) ∧
    (∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool), PausedT t → (ws.game.encQ t).length ≤ nIO →
      InvP t snap pv s → ReachP t pv s → (ws.cIn₂.encode x₂).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.resumeP R.tRes qRes S_R ansChal memOK
        (fun respBits snap₁ => respBits = [] ∨
          (respBits = BitCodec.encode (ws.game.decR t respBits) ∧
            respBits.length ≤ bhAnsBudgetTight S ℓ t ∧
            ∃ s₁, Inv2 qTot snap₁ s₁ ∧ Reach2 qTot s₁))
        snap (ws.cIn₂.encode x₂) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.resumeP R.tRes ansChal
        snap (ws.cIn₂.encode x₂)) ∧
    (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2),
      m < qTot → Inv2 (m + 1) snap s → Reach2 (m + 1) s →
      ws.game.kind t = ki.val → (ws.game.encQ t).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.handlePostP
        (stepFuel w R.tPost R.tPostK ws.game t) (qPostK ki) S_R ansChal memOK
        (fun outBits snap' => outBits = [] ∨
          (outBits = BitCodec.encode (ws.game.decR t outBits) ∧
            (isBhDlOrIj t → outBits.length ≤ 8 * ℓ + 1024) ∧
            ∃ s', Inv2 m snap' s' ∧ Reach2 m s'))
        snap (ws.game.encQ t) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.handlePostP
        (stepFuel w R.tPost R.tPostK ws.game t) ansChal snap (ws.game.encQ t)) ∧
    (∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
      (ws.cAOut.encode bOut).length ≤ nIO → (ws.cIn₂.encode x₂).length ≤ nIO →
      memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.finishP R.tFin qFin S_R ansChal memOK
        (fun outBits _ => ∃ out tail, ws.cOut.decode outBits = some (out, tail))
        snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.finishP R.tFin ansChal
        snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂)) := by
  intro hw0 J E EC Cd ws P_wire qEnv tchOK hRoom hXB hxMax hFits hqCaps hfPO hQ_pre hQ_post hReach
    hDS_init hDS_pre hDS_cd hDS_res hDS_post hDS_fin hTch W_chal ansChal R memOK qBufOK₁ qBufOK₂
  let mN := RAMMacros.none; let sc := prefixSampCode ℓ Pt MP w hw0
  let sE := @sEnc (atomicSig ℓ Pt) _
  let OpC := fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap
  let e_iso := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  have hNonempty : ShortAnsNonemptyAt W_chal ansChal :=
    shortAnsNonemptyAt_prefixLift (ptWidth_eq_and_le hPtW).2.2 MP hP hSpqr hnAns_pos
  have hw35 : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hE_ok : ExtOKOn OpC w mN (aEnc ℓ Pt) 35 E :=
    compFullEMF_twoOps_extOKOn_cap_aEnc_35 ℓ Pt hWin.1 mN twoOps
  have hsc_ok : SampCodeOK (O := atomicPureOps ℓ Pt) w mN (aEnc ℓ Pt) qcs.A 35 sc := by
    rw [← sEnc_eq_aEnc ℓ Pt]; exact prefixSampCode_ok35 ℓ Pt MP hWin.1 qcs.A
  have hqc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w mN (aEnc ℓ Pt) qcs.A 35 e2eActiveTag qcs.qc := by
    rw [← sEnc_eq_aEnc ℓ Pt]; exact qcs.qc_ok
  have hGen := gen2_of_concreteOn_ops E sc qcs.qc e2eActiveTag Rp hE_ok hsc_ok hqc_ok hOps hAct
    (by decide) hw35
  have hHead2 : ∀ rawLen bs, bs.head? = some false → qBufOK₂ rawLen bs := fun _ bs hh => by
    rcases bs with _ | ⟨_ | _, _⟩ <;> simp at hh; trivial
  obtain ⟨hrI, hrP, hrC, hrR, hrO, hrF⟩ := hRoom
  obtain ⟨hXI, hXI_le, hXS₁, hXC, hXR, hXS₂, hXF⟩ := hXB
  obtain ⟨hXC_le, hXR_le, hXF_le⟩ := hxMax
  obtain ⟨hfI, hfP_fit, hfC, hfR, hfO_fit, hfF⟩ := hFits
  obtain ⟨hqI, hqC, hqR, hqF, hqKind⟩ := hqCaps
  obtain ⟨hfP_le, hfO_le⟩ := hfPO
  obtain ⟨hR1_init, hR_pre, hR2_cd, hR2_res, hR2_post⟩ := hReach
  obtain ⟨hTchI, hTchP, hTchC, hTchR, hTchO, hTchF⟩ := hTch
  have mkPow8 : ∀ {Γ tOut} {bOut : Type} (pc : PhaseCode) (c : Comp (atomicPureOps ℓ Pt) J Γ tOut)
      (X : Env Γ → ℕ) (_ : CompXB qcs.A E EC c X)
      (_ : Compile.CompCompile.GenOKC w mN (aEnc ℓ Pt) qcs.A 35
        (Compile.CompCompile.compileComp w E EC c) (compLen E EC c) (compReq E EC c) X c)
      (_ : compReq E EC c ≤ pc.room) (_ : CompOps OpC c) (_ : QueriesIn e2eActiveTag c)
      (_ : QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) c) (qCap : ℕ) (_ : c.cost ≤ qCap)
      (snap : RAMSnapshot numRegs) (inBits : List Bool) (ρ : Env Γ) (_ : X ρ ≤ pc.xMax)
      (_ : compFitsW w sE qcs.A c ρ) (f : tOut.denote → bOut)
      (Rrel : List Bool × RAMSnapshot numRegs → bOut → Prop)
      (_ : DesSerOKG J w mN sE qcs.A pc (compilePhase w E EC pc c) (compLen E EC c)
        (35 * c.cost + pc.xMax) snap inBits c ρ f Rrel)
      (_ : ∀ {out c_end}, some (out, c_end) ∈ supportWhere P_wire
        (ramRunPhase (spec := wireSpec J) w mN (compilePhase w E EC pc c)
          (phaseFuel 35 pc c) snap inBits) → ∀ a ∈ c_end.touched, a < S_R)
      (post : List Bool → RAMSnapshot numRegs → Prop)
      (_ : ∀ out snap' z, z ∈ gsupp J qcs.A (wireEval c ρ) → Rrel (out, snap') (f z) → post out snap')
      (qBufOK : ℕ → List Bool → Prop) (_ : ∀ rawLen bs, bs.head? = some false → qBufOK rawLen bs),
      RAMPhaseHaltsStepAt W_chal w (compilePhase w E EC pc c) (phaseFuel 35 pc c) qCap S_R ansChal
        memOK post snap inBits ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK (compilePhase w E EC pc c) (phaseFuel 35 pc c)
        ansChal snap inBits := by
    intro _ _ _ pc c X hX hGenC hRoomC hOpsC hActC hPowC qCap hqC snap inBits ρ hX_le hFit f Rrel
      hDS hTchC post hPost qBufOK hBuf
    dsimp only [sE] at hDS hFit; rw [sEnc_eq_aEnc ℓ Pt] at hDS hFit
    have hHalt := ramPhaseHaltsAt_of_phaseOKG_q_compCostAtL_wireIso e_iso w mN (aEnc ℓ Pt) qcs.A
      (fun g _ => isPow8Tag g) (compilePhase w E EC pc c) (phaseFuel 35 pc c) qCap S_R ansChal
      snap inBits c ρ f Rrel post (phaseOKG_of_genOKC hGenC pc hRoomC _ _ _ hX_le _ _ hDS hFit)
      (compQFit_of_queriesIn J c ρ hPowC)
      (fun g x y hg hSh => hA_eq ▸ prefixLiftAnsPred_of_wireShortAns_isPow8 MP hw0 hnAns_le g x y hg hSh)
      ((compCostAtL_le_cost c _).trans hqC) (fun _ ho _ _ hs => by subst hs; exact hTchC ho)
      (fun out snap' z _ _ hzg hrel => hPost out snap' z hzg hrel)
    exact ⟨ramPhaseHaltsStepAt_mono_post W_chal (fun _ _ h => h.1)
        (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt W_chal hw0 hNonempty le_rfl hHalt
          (fun hm => touched_wireIso e_iso ansChal hTchC hm)),
      ramPhaseCanonQueriesWhere_mono W_chal
        (fun _ _ hb => hBuf _ _ (prefixLiftExactBuf_imp_stage1 (fun _ _ h => h) hb))
        (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e_iso ansChal w (aEnc ℓ Pt) qcs.A
          (fun g _ => isPow8Tag g) (prefixLiftExactBuf MP hw0 (fun g _ => isPow8Tag g)) pc c
          (concreteCompileComp_canonAtL_on E sc qcs.qc hE_ok hsc_ok (hqc_canon _) (by decide) hw35
            hX hOpsC hActC)
          hRoomC _ (phaseFuel 35 pc c) snap inBits ρ
          (Nat.add_le_add (Nat.mul_le_mul_left 35 (compCostAtL_le_cost c _)) hX_le)
          f Rrel hFit (wireQDom_of_queriesIn J c _ hPowC) hDS)⟩
  have mkClean : ∀ {Γ tOut} {bOut : Type} (pc : PhaseCode) (c : Comp (atomicPureOps ℓ Pt) J Γ tOut)
      (X : Env Γ → ℕ) (_ : CompXB qcs.A E EC c X) (_ : compReq E EC c ≤ pc.room)
      (_ : CompOps OpC c) (_ : QueriesIn e2eActiveTag c) (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
      (snap : RAMSnapshot numRegs) (inBits : List Bool) (ρ : Env Γ) (fuel qCap : ℕ)
      (_ : compCostAtL c ρ ≤ qCap) (_ : pc.tPre + (35 * compCostAtL c ρ + X ρ) + pc.tSuf + 1 ≤ fuel)
      (_ : compFitsW w sE qcs.A c ρ) (_ : compQFit qcs.A Q c ρ) (f : tOut.denote → bOut)
      (Rrel : List Bool × RAMSnapshot numRegs → bOut → Prop)
      (_ : DesSerOKG J w mN sE qcs.A pc (compilePhase w E EC pc c) (compLen E EC c)
        (35 * compCostAtL c ρ + X ρ) snap inBits c ρ f Rrel)
      (_ : ∀ {out c_end}, some (out, c_end) ∈ supportWhere P_wire
        (ramRunPhase (spec := wireSpec J) w mN (compilePhase w E EC pc c) fuel snap inBits) →
        ∀ a ∈ c_end.touched, a < S_R)
      (post : List Bool → RAMSnapshot numRegs → Prop) (_ : ∀ snap', post [] snap')
      (_ : ∀ out snap' z, z ∈ gsupp J qcs.A (wireEval c ρ) → Rrel (out, snap') (f z) → post out snap')
      (qBufOK : ℕ → List Bool → Prop)
      (_ : ∀ rawLen bs, prefixLiftExactBuf MP hw0 Q rawLen bs → qBufOK rawLen bs),
      RAMPhaseHaltsStepAt W_chal w (compilePhase w E EC pc c) fuel qCap S_R ansChal memOK post
        snap inBits ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK (compilePhase w E EC pc c) fuel ansChal
        snap inBits := by
    intro _ _ _ pc c X hX hRoomC hOpsC hActC Q snap inBits ρ fuel qCap hqC hFuel hFit hQFit f Rrel
      hDS hTchC post hNil hPost qBufOK hBuf
    dsimp only [sE] at hDS hFit; rw [sEnc_eq_aEnc ℓ Pt] at hDS hFit
    have hHalt := ramPhaseHaltsAt_of_clean_wireIso_q e_iso w mN (aEnc ℓ Pt) qcs.A pc c ρ f Rrel
      fuel qCap S_R ansChal snap inBits post
      (concreteCompileComp_cleanAtL_on P_wire E sc qcs.qc hE_ok hsc_ok hqc_clean (by decide) hw35
        hX hOpsC hActC)
      hRoomC le_rfl hqC hFuel hFit hDS (fun ho => hTchC ho) (fun snap' _ => hNil snap')
      (fun out snap' z _ hzg hrel => hPost out snap' z hzg hrel)
    exact ⟨ramPhaseHaltsStepAt_mono_post W_chal (fun _ _ h => h.1)
        (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt W_chal hw0 hNonempty le_rfl hHalt
          (fun hm => touched_wireIso e_iso ansChal hTchC hm)),
      ramPhaseCanonQueriesWhere_mono W_chal hBuf
        (ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e_iso ansChal w (aEnc ℓ Pt) qcs.A Q
          (prefixLiftExactBuf MP hw0 Q) pc c
          (concreteCompileComp_canonAtL_on E sc qcs.qc hE_ok hsc_ok (hqc_canon Q) (by decide) hw35
            hX hOpsC hActC)
          hRoomC _ fuel snap inBits ρ le_rfl f Rrel hFit (wireQDom_of_compQFit J c _ hQFit) hDS)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟩ _
    exact mkPow8 rc.init Rp.init XI hXI (hGen.init hXI) hrI hOps.1 hAct.init hPow8.1 qInit hqI
      (RAMSnapshot.empty numRegs) (ws.cIn₁.encode ()) (.cons () .nil) hXI_le hfI id _
      (desSerOKG_of_desSerOK (I := J) (Ans := qcs.A) (cm := Rp.init) hDS_init) (hTchI R.tInit) _
      (fun _ _ z hzg ⟨hdec, hinv0⟩ => ⟨hdec, z.2, hinv0, hR1_init z hzg⟩) qBufOK₁ (fun _ _ h => h)
  · intro m snap s t ki hm hinv1 hreach1 hki hlen hsnap_ok
    obtain ⟨htfP, hDS_p⟩ := hDS_pre m t snap s hlen hm hinv1 hreach1
    exact mkClean rc.pre Rp.handlePre XS₁ hXS₁ hrP hOps.2.1 hAct.handlePre
      (prefixNoSessQDom ℓ Pt MP w hw0) snap (ws.game.encQ t) (qEnv s t)
      (stepFuel w R.tPre R.tPreK ws.game t) (qPreK ki) (hqKind s t ki hki).1
      (htfP.trans (hfP_le t hlen)) (hfP_fit m t snap s hlen hm hinv1 hreach1)
      (hQ_pre m t snap s hlen hm hinv1 hreach1) id _ hDS_p
      (hTchP m snap s t hm hinv1 hreach1 hlen hsnap_ok _) _ (fun _ => trivial)
      (fun _ _ v hvg hrel => by
        rcases v with ⟨r, s'⟩ | ⟨ctx, pv, s'⟩
        · obtain ⟨resp, rfl, hresp, hlenB, hi1⟩ := hrel
          exact ⟨hresp, hlenB, s', hi1, (hR_pre m t s hlen hm hreach1).1 r s' hvg⟩
        · obtain ⟨hpause, chBits, rfl, hdec, hiP⟩ := hrel
          exact ⟨hpause, hdec, pv, s', hiP, (hR_pre m t s hlen hm hreach1).2 ctx pv s' hvg⟩)
      qBufOK₁ (fun _ _ hb => prefixLiftExactBuf_imp_stage1 (fun _ _ h => h _ rfl) hb)
  · intro m snap s bOut hm hinv1 hreach1 _ hsnap_ok
    exact mkPow8 rc.cd Rp.chDone XC hXC (hGen.chDone hXC) hrC hOps.2.2.1 hAct.chDone hPow8.2.1 qCD
      hqC snap (ws.cAOut.encode bOut) (.cons s (.cons bOut .nil))
      (hXC_le m snap s bOut hm hinv1 hreach1) (hfC m snap s bOut hm hinv1 hreach1) id _
      (hDS_cd m snap s bOut hm hinv1 hreach1) (hTchC m snap s bOut hm hinv1 hreach1 hsnap_ok R.tCD) _
      (fun _ _ c hcg ⟨hdec, hi2⟩ => ⟨hdec, s, hi2, hR2_cd m s bOut hm hreach1 c hcg⟩)
      qBufOK₁ (fun _ _ h => h)
  · intro snap pv s t x₂ hpause hlen hinvP hreachP _ hsnap_ok
    exact mkPow8 rc.res Rp.resume XR hXR (hGen.resume hXR) hrR hOps.2.2.2.1 hAct.resume hPow8.2.2.1
      qRes hqR snap (ws.cIn₂.encode x₂) (.cons s (.cons pv (.cons x₂ .nil)))
      (hXR_le t snap pv s x₂ hpause hlen hinvP hreachP)
      (hfR t snap pv s x₂ hpause hlen hinvP hreachP) (fun p => (Cd.rdec t p.1, p.2)) _
      (hDS_res snap pv s t x₂ hpause hlen hinvP hreachP)
      (hTchR snap pv s t x₂ hpause hlen hinvP hreachP hsnap_ok R.tRes) _
      (fun _ _ z hzg ⟨hresp, hlenB, hi2⟩ =>
        Or.inr ⟨hresp, hlenB, z.2, hi2, hR2_res t pv s x₂ hpause hlen hreachP z hzg⟩)
      qBufOK₂ hHead2
  · intro m snap s t ki hm hinv2 hreach2 hki hlen hsnap_ok
    obtain ⟨htfO, hDS_o⟩ := hDS_post m t snap s hlen hm hinv2 hreach2
    exact mkClean rc.post Rp.handlePost XS₂ hXS₂ hrO hOps.2.2.2.2.1 hAct.handlePost
      (prefixStage2QDom ℓ Pt MP w nIO hw0) snap (ws.game.encQ t) (qEnv s t)
      (stepFuel w R.tPost R.tPostK ws.game t) (qPostK ki) (hqKind s t ki hki).2
      (htfO.trans (hfO_le t hlen)) (hfO_fit m t snap s hlen hm hinv2 hreach2)
      (hQ_post m t snap s hlen hm hinv2 hreach2) (fun p => (Cd.rdec t p.1, p.2)) _ hDS_o
      (hTchO m snap s t hm hinv2 hreach2 hlen hsnap_ok _) _ (fun _ => Or.inl rfl)
      (fun _ _ z hzg ⟨hresp, hDl, hi2⟩ =>
        Or.inr ⟨hresp, hDl, z.2, hi2, hR2_post m t s hlen hm hreach2 z hzg⟩)
      qBufOK₂ (fun _ bs hb => by
        have h := prefixLiftExactBuf_imp_stage2 (fun _ _ sq _ hQ hq => hQ sq hq) hb
        rcases bs with _ | ⟨_ | _, _⟩ <;> exact h)
  · intro m snap s bOut x₂ hm hinv2 hreach2 _ _ hsnap_ok
    exact mkPow8 rc.fin Rp.finish XF hXF (hGen.finish hXF) hrF hOps.2.2.2.2.2 hAct.finish
      hPow8.2.2.2 qFin hqF snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂)
      (.cons s (.cons bOut (.cons x₂ .nil))) (hXF_le m snap s bOut x₂ hm hinv2 hreach2)
      (hfF m snap s bOut x₂ hm hinv2 hreach2) id _
      (hDS_fin m snap s bOut x₂ hm hinv2 hreach2)
      (hTchF m snap s bOut x₂ hm hinv2 hreach2 hsnap_ok R.tFin) _
      (fun _ _ _ _ hdec => hdec) qBufOK₂ hHead2

end PhaseHaltAssembly

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AbstractBridge  -- proof-setup: allow-public-import SessionChainInLeafClasses appears in DynSessionChainInLeafClasses
public import Computational.Proofs.WordRAM.Session.DynSessionBounded  -- proof-setup: allow-public-import dynSessionMapsAt, dynSessionRAMReds, and dynSessionRAMFamily appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedNodes  -- proof-setup: allow-public-import fig8SrcNodes appears in dynFig8SrcNodes_fits32
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import AdvEqW and WFits appear in public dynamic congruence and agreement signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCongrW  -- proof-setup: allow-public-import DslRedWFit appears in compileDynFig8Adv_congrW_at
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.AdvTransfer
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.ChallSimDFInst
import Computational.Proofs.WordRAM.Session.ChallSimPkgInst
import Computational.Proofs.WordRAM.Session.DslMaps
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimAssembler
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8SimHCost
import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.Fig8WFitBase
import Computational.Proofs.WordRAM.Session.Fig8WFitProofs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsCongrDsl
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec
import Computational.Proofs.WordRAM.Session.OuterDFReachWFFs
import Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore
import Computational.Proofs.WordRAM.Session.OuterDFRedNodes
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost
import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.WireBijIso

/-!
# Dynamic Slice Instantiations, Zero-Walk `Fig8SimPkg` / `DFSimPkg` Transfer, & `#40/#41/#53` Flips (`DynSessionSlices`)

**Not trusted.** Provides dynamic slice infrastructure (`DynSessionChainInLeafClasses`,
`dynCanonicalWFits`, `dynSession_congr_dsl`, `DynSessAdvSimHolesAt`, `compileDyn*Adv_*`,
`*_renameM`, `DynSinglePair`, `dynSinglePair_init_transfer`, `dynSessAdvSimHolesAt_of_redHolesRB_opCap`,
and closed `#40`/`#41`/`#53` flips).
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.E2E (Bytes idsOf ratchetCostBudgetN v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.Abstract (SessAdvA SessGA SessPrimBundle SessionGroupAndKemOK
  sessGameAnsBudget sessionDescH sessionIOBound sessionPrimCap sessionTimeH)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G PtPrfG SessPrimArgs SlotG advCls advDflt advWire
  gameOf runAdv sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits GameAdvRAMWithinAt GameWireCodec LawfulBitCodec
  OracleRangeCodec RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  TransducerWireSpec WireCodec capDec evalRAMPhase packBits runRAMHandleLoop stepFuel)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (AtomicBaseUnif Comp CostedReduction Env Expr GameCodec IdKey Iface Ops Sig Ty
  Var atomicBaseSamplers atomicFig8Ops atomicPureOps atomicSessionOps atomicSig
  extractPtPrfBaseIface fig8SmCodec fig8SmCodecDF fig8SmIface fig8SmIfaceDF isGameQuery liftRen
  unifSamplers)
open SessionPrim (SessPrimQuery sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr idKeyLitExpr_cost idKeyLitExpr_eval)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij liftRed simulateQ_liftRed_eval)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedFig8.Bundles (compileSmAtomic compileSmDFAtomic)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode compilePhase phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInSInvQ
  GuardedQueriesWithin PhaseOKG RedGenOK1 RedHolesRB answersInSInvQ_comp_wireBridge compQFit
  compileRedB phaseOKG_coup phaseOKG_of_genOKC run_eq_of_implA_q wireEval_queriesWithin
  wireHandlerImpl_reach_and_queries_qIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Repr ValFitsW exprFitsW gsupp numRegs
  regHp wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR totalQueries_reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  runRAMHandleLoop_inl runRAMHandleLoop_inr simulateQ_liftImpl simulateQ_wireHandlerImpl
  stepFuel_nil_of wireHandlerImpl)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (capChalS run_simulateQ_capQ)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (SimBound cntSim isQueryBoundP_bind_congr_of_imp
  isQueryBoundP_of_bind_mem_support run_simulateQ_cntSim_query_bind simBound_of_isQueryBoundP
  simulateQ_capQ_eq_of_simBound wQ)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessMapsPurePreds)
open Computational.Proofs.WordRAM.Session.AbstractBridge (sessAbstractLeafPredsEqOn
  slotMultiWireAnsFit)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (auxTailRen dynChallSimDF
  dynChallSimDF_eval dynFig8ChallSim dynFig8ChallSim_eval dynFig8PrivRedB dynFig8PrivRedB_eval
  dynFig8SingleRed dynHop2PrfRedKTier1 dynHop2PrgRedKTier1 dynPureAuxBind dynPureAuxInit
  mkInitOnlyDynRed mkInitOnlyDynRed_eval valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynChallSimDF_gen_session
  dynFig8ChallSim_gen_session dynFig8Dst dynFig8FB dynFig8HB dynFig8PrivRedB_gen_session
  dynFig8SmCodecCode dynFig8SmDFCodecCode dynFig8XF dynFig8XI dynFig8XS dynSessionRAMReds
  mkDynFig8RedParams mkDynOuterDFRedParams phaseDesCode_dynInUnit_desOK)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat
  sharedWF_f8_imp_fig8ChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (CoinPathSub SessRedParams ansOK_sessPt_simAdv
  atomicSessionOps_tabled_cost_pos coinPathSub_simAdv_reSampR compileFig8Adv compileRedB_reSampR
  compileSessAdv deqS_simAdv_of_deqS fig8ToSessOps fig8ToSessOps_eval fig8ToSessOps_totalCost
  inlOpsE inlOpsE_cost inlOpsE_eval liftSessBaseRed liftSessBaseRed_eval
  liftSessBaseRed_totalQueries ptStbl reSampEC runAdv_sessBaseCompileB_advEqW sessBaseIface
  sessBaseWireBij sessPtWireBij sessReSampFn sessReSampWireBij sessReSamp_bridgeCompat
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessRedParams reSampQC sessBaseExtCodeC
  sessPureExtCode sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (fig8QOutBounds_clamped
  outerDFQOutBounds_of_bounded)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (
  liftRed_totalQueries_wOpSamp_le_totalCost wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch Fig8RMatch
  fig8SmDFR_decR_eq_rdec fig8SmR_decR_eq_rdec fig8SmRTSer fig8SmSer fig8SmSer_bool_serNatOKP
  fig8SmSer_unit_serNatOKP nativeWire_decodeOut_eq phaseDesCode_bool_desOK)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (compNodes_phases_le_fig8SrcNodes_of_le
  fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Delta fig8Dst fig8FB fig8HB
  fig8PhaseCostCap fig8QC fig8TS_ge_142 fig8XI fig8_hLayHB fig8_hQMaxFit fig8_htD fig8_htS
  fig8_hWidth fig8_hΔ)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8Class_hAdv fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg fig8StepTD
  fig8StepTS fig8SmRSerCode_serNatOKP_outBound')
open Computational.Proofs.WordRAM.Session.Fig8SimHCost (fig8SimHCost_challSim fig8SimHCost_privRedB)
open Computational.Proofs.WordRAM.Session.Fig8SimResidualInst (fig8CertAns sharedWF_f8_default)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmCodecCode_step_desOK_tight
  fig8SmDFCodecCode_step_desOK_tight)
open Computational.Proofs.WordRAM.Session.Fig8WFitBase (fig8QIn sessionClassesAbs_f8_allGameQueries)
open Computational.Proofs.WordRAM.Session.Fig8WFitProofs (fig8_dslCongrW_clamped
  v1SessionRedsHaltedClamped_fig8_dslFitAt)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmDF_fwdU fig8SmWireBij
  fig8Sm_fwdU)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsWF_pub fsWF_slot)
open Computational.Proofs.WordRAM.Session.FsCongrDsl (congr_fs_dsl_session)
open Computational.Proofs.WordRAM.Session.FsCongrInst (fsWF_slot_of_len)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (compileJ_eval_wire)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (DslInterCongrW OuterDFCongrW relaxClassesWF
  sessQueryMaxF8 sessionClassesAbs sharedWF_df sharedWF_f8 sharedWF_fs slotQueryFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEqW Fig8CongrW FsCongrW ImplWFit WFits
  advCoin wireGameFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (dfChalQC_at dfChalQC_at_rQ_le
  dfDefault_chalAns_at f8ChalQC_at f8ChalQC_at_rQ_le sharedWF_df_imp_dfChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit allGameQueries_and
  allGameQueries_guardAdv allGameQueries_mono allGameQueries_probeBad dslRedWFit_fig8ToSessOps
  dsl_congrW_and_no_bad guardAdv isQueryBoundP_guardAdv isQueryBoundP_probeBad outerDF_dsl_congrW
  probeBad)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (Fig8DFROutBound dfStepTD
  fig8SmRSerCode_serNatOKP_outBound)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (
  allGameQueries_dfQueryFit_of_sessionClassesAbs dfQueryFit
  v1SessionRedsHaltedClamped_challSimDF_dslRedWFit)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFFs (
  v1SessionRedsHaltedClamped_outerDFDslFitHoles_of_core)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore (outerDFMultiFsCoreFit)
open Computational.Proofs.WordRAM.Session.OuterDFRedNodes (outerHLay_of_nodes)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_challSimDF)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (outerDFClass_hAdv outerDFQinOf
  outerDFQinOf_hQin)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFTD outerDFTS outerDFXF outerDFXI
  outerDFXS outerDst outerFB outerHB outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfChalQC_tight
  dfSessQueryCode_opCap f8ChalQC_tight35 mkSessQueryCodeOfChal_opCap_queryR
  sessAnsPred_opCap sessOpAnsCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB SerNatOKP blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser nativeRC
  sessInlineExtCode_extOKOn_false)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (mkSpkSessBaseParamsSpqr
  mkSpkSessCoinParamsSpqr)

namespace Computational.Proofs.WordRAM.Session.DynSessionSlices

/-! ## §1. Unified `#61 SESS-CHAIN-1` (`SessionSecureAbstract`) & `#67 COMP-SESS-1` Bridges -/

section UnifiedChainBridges

/-- `fsWF_slot Pt ℓ w` admits all honest multi-slot wire answers (`slotMultiWireAnsFit ℓ`). -/
theorem fsWF_slot_slotMultiWireAnsFit {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ℓ w : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) :
    slotMultiWireAnsFit (Pt := Pt) ℓ (fsWF_slot Pt ℓ w) :=
  fun gq y hlen => fsWF_slot_of_len hw64 hℓ gq y (by cases gq <;> exact hlen)

/-- Any adversary in `(relaxClassesWF WF (sessionClassesAbs Pt ℓ w n q)).slot` agrees up to
`AdvEqW WF.slot` with an adversary whose `SlotG` queries all satisfy `slotQueryFit ℓ n`. -/
theorem relaxClassesWF_sessionClassesAbs_slot {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n q : ℕ} (WF : WFits Pt ℓ) (X : OracleComp (unifSpec + SlotG Pt ℓ) Bool)
    (hX : (relaxClassesWF WF (sessionClassesAbs Pt ℓ w n q)).slot X) :
    ∃ X₀, AdvEqW WF.slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀ :=
  let ⟨X₀, hEq, _, hQ, _⟩ := hX; ⟨X₀, hEq, hQ⟩

/-- **Exposed dynamic chain-in-leaf-classes predicate for `SC1` (`#61 SESS-CHAIN-1`)**. -/
@[expose] def DynSessionChainInLeafClasses {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ)
    (hop2PrgF : (w n : ℕ) → RAMWordWindow w →
      (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      fun w n hWin C K Dh encPt encT decT lam qep q j =>
        mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          (atomicSpqrStateSplitTbl ℓ Pt w) n q
          (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j))
    (hop2PrfF : (w n : ℕ) → RAMWordWindow w →
      (C : Crypto) → (K : MlKem) → (Dh : DHFun (BitVec 256) Pt) →
      (encPt : Pt → Bytes) → (encT : Pt → PublicKey) → (decT : PublicKey → Option Pt) →
      (lam : Pt) → (qep q : ℕ) → ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      fun w n hWin C K Dh encPt encT decT lam qep q j =>
        mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          (atomicSpqrStateSplitTbl ℓ Pt w) n q
          (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q j)) : Prop :=
  LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idA idB : IdentityKey)
    (s : BitVec 256) (δ_dh : ℝ≥0∞), SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n T_A D_A : ℕ),
    let nIO := sessionIOBound ℓ qep n
    ∀ (hWin : RAMWordWindow w), sessionWireMin ≤ n →
    RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) nIO → Fits w D_A →
    ∀ (A : SessAdvA ℓ), MakesAtMostQueries A q →
      GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n (sessGameAnsBudget ℓ qep) T_A q D_A A →
      let T_H := sessionTimeH ℓ qep q T_A n
      let D_H := sessionDescH D_sess D_A
      let sP : SessPrimBundle ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) n qep q (atomicSpqrStateSplitTbl ℓ Pt w)
        (hop2PrgF w n hWin C K Dh encPt encT decT 0 qep q)
        (hop2PrfF w n hWin C K Dh encPt encT decT 0 qep q) (dynFig8XS ℓ n q)
      SessMapsPurePreds idA idB qep q s
        (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
        (dynSessionMapsAt P_args w q qep idA idB R_dyn) A

end UnifiedChainBridges

/-! ## §2. Closed Pure-DSL Congruence (`dynSession_congr_dsl`, `0` Open Hypotheses) -/

section ClosedDslCongr

/-- Canonical concrete `WFits Pt ℓ` shared across `SC2` (`Fs`), `SC3` (`Fig8`), and `AR` (`OuterDF`). -/
@[expose] def dynCanonicalWFits (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (ℓ w n : ℕ) (C : Crypto) (_qep q : ℕ) : WFits Pt ℓ where
  f8 := sharedWF_f8 Pt ℓ w n q
  df := sharedWF_df Pt ℓ w n q
  fs := sharedWF_fs Pt ℓ w n q
  pub := fsWF_pub Pt ℓ w q
  slot := fsWF_slot Pt ℓ w
  wire := wireGameFit (lWire C protoSignalCodec ℓ)

/-- **Unconditional `DslInterCongrW` closer (`0` open hypotheses)**. -/
theorem dynSession_congr_dsl {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w)
    (_hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (_hnMin : sessionWireMin ≤ n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    DslInterCongrW (dynCanonicalWFits Pt ℓ w n C qep q) (sessionClassesAbs Pt ℓ w n q) qep q
      (dslMaps q
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)) := by
  let wf := dynCanonicalWFits Pt ℓ w n C qep q
  have hCore := outerDFMultiFsCoreFit hWin hq32 hW hPtFixed C Dh encPt encT (idsOf idA idB) (0 : Pt)
  exact
    { fs := congr_fs_dsl_session hWin hℓ hq32 hW (sharedWF_f8 Pt ℓ w n q) (sharedWF_df Pt ℓ w n q)
        C K idA idB Dh encPt encT decT
      fig8 := fig8_dslCongrW_clamped hPtFixed hWin (dynCanonicalWFits Pt ℓ w n)
        (fun _ _ _ => ⟨rfl, rfl⟩) C K idA idB Dh encPt encT decT qep q hℓ hq32 hW
      outerDF := outerDF_dsl_congrW wf (sessionClassesAbs Pt ℓ w n q) qep q
        (fun Z hZ => (outerDFClass_hAdv Z hZ).1) _
        (v1SessionRedsHaltedClamped_outerDFDslFitHoles_of_core hWin hq32 hW hPtFixed wf rfl rfl
          C K idA idB Dh encPt encT decT 0 hCore) }

end ClosedDslCongr

/-! ## §3. Generic Dynamic 1-Stage Simulation & `AdvEqW` RAM Congruence (`DynSessAdvSimHolesAt`) -/

section DynOneStageSimAndCongr

/-- Dynamic generalization of `Fig8LiftCostsClamped.SessAdvUnliftSimHoles` to arbitrary `rIn`. -/
structure DynSessAdvSimHolesAt {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    (hI : WireBij W I)
    (g : GameWireCodec G) (dIn x : rIn.denote) (w qF : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn .unit .bool .bool) : Prop where
  hw0 : 0 < w
  hB28 : 28 ≤ p.B
  hw : 23 * w + 30 ≤ 128 * p.B
  holes :
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred J) (Q_in : G.Domain → Prop) (Q : ∀ g' : J.Tag, (J.dom g').denote → Prop)
      (InvN : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : ℕ → R.σ.denote → Prop),
      @RedHolesRB _ _ _ _ (reSampI J f) _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        p.B w RAMMacros.none enc A Q_in p.E (reSampEC f p.EC) R_re p.rc
        ((advWire ℓ Pt W g dIn ()).withBridge (wireBridgeT (reSampI J f))) InvN Reach x qF ∧
      compQFit (I := reSampI J f) A Q R_re.init (.cons x .nil) ∧
      (∀ n t s, n < qF → Q_in t → Reach (n + 1) s →
        compQFit (I := reSampI J f) A Q R_re.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
      (∀ n s b, n ≤ qF → Reach n s →
        compQFit (I := reSampI J f) A Q R_re.finish (.cons s (.cons b .nil))) ∧
      (∀ g' x', Q g' x' → A g' x' (J.dec g' x' (advDflt ℓ Pt W (J.enc g' x')))) ∧
      (∀ g₁ x', Q (.inl g₁) x' →
        ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
            (J.enc (.inl g₁) x')),
          A (.inl g₁) x' (J.dec (.inl g₁) x' u)) ∧
      (∀ g₂ x', Q (.inr (.inl g₂)) x' →
        ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
            (J.enc (.inr (.inl g₂)) x')),
          A (.inr (.inl g₂)) x' (J.dec (.inr (.inl g₂)) x' u)) ∧
      (∀ g₀ x', Q (.inr (.inr g₀)) x' →
        ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
          A (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y)) ∧
      (∀ X, AdvOK X → IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X)

private theorem reSamp_liftSessBase_prim_queryBound_wOpSamp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out) {qF c : ℕ}
    (hWOp :
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R).totalQueries
          (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
          (fun _ => 0) qF ≤ c)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qF) (x : rIn.denote) :
    IsQueryBoundP
      ((reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)).eval Adv x)
      (fun i => advCls ℓ Pt ιW 1 i = true) c := by
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let wTag := wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
  have hqb := CostedReduction.queryBound_eval
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R))
    (fun i => advCls ℓ Pt ιW 1 i = true) wTag (fun _ => 0)
    (by rintro (g | (s | g₀)) x' hcls
        · exact le_rfl
        · exact le_rfl
        · change advCls ℓ Pt ιW 1 ((TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x')) = true at hcls
          cases henc : I.enc g₀ x' <;> simp [TEmbed.mid, henc, advCls] at hcls)
    (fun u => by
      change (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u)).IsQueryBoundP _ 0
      rw [hIU u]; simp [TEmbed.impl, TEmbed.mid, advCls])
    Adv qF (fun a => (hQ a).of_imp fun q hq => by rcases q with _ | _ <;> simp [isGameQuery] at hq ⊢) x
  exact hqb.mono ((le_of_eq ((totalQueries_reSampR f _ wTag (fun _ => 0) qF).trans
    (liftSessBaseRed_totalQueries wTag R qF))).trans hWOp)

private theorem ratchetCostBudgetN_ge_linear (q qep : ℕ) :
    10 * q + 20 ≤ ratchetCostBudgetN q qep := by
  unfold ratchetCostBudgetN
  have h1 : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have h2 : 1 ≤ maxForwardJumps + (Nat.log 2 qep + 1) := by omega
  have h3 : 4096 * (q + 1) * 1 ≤ 2 ^ 12 * (q + 1) ^ 2 * (maxForwardJumps + (Nat.log 2 qep + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4096 h1) h2
  omega

section RunAdvAndCongr

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "F8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SBI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "SArgs" => SessPrimArgs.mk (ℓ := ℓ) C K Dh encPt encT decT lam

/-- **Dynamic 1-stage `AdvEqW` agreement (`compileSessAdv` on `rIn`)** via `wOpSamp` query cap and
pointwise `.eval` equality with `R_stat`. -/
theorem compileDynSessAdv_runAdv_wOpSamp {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    {WFit : ∀ t : W.Domain, W.Range t → Prop} (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (g : GameWireCodec G) (dIn x : rIn.denote) (w qF qOut c : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R_dyn : CostedReduction AOps (withAtomicSmp I) G Cd rIn .unit .bool .bool)
    (R_stat : CostedReduction AOps (withAtomicSmp I) G Cd .unit .unit .bool .bool)
    (hEval : ∀ Z, R_dyn.eval (fun _ => Z) x = R_stat.eval (fun _ => Z) ())
    (hWOp :
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R_dyn).totalQueries
          (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
          (fun _ => 0) qF ≤ c)
    (hs : DynSessAdvSimHolesAt WFit hI g dIn x w qF AdvOK p R_dyn)
    (X : OracleComp (unifSpec + G) Bool) (hX : AdvOK X)
    (hW : IsQueryBoundP (R_stat.eval (fun _ => X) ()) (fun q => q.isRight = true) qOut) :
    AdvEqW WFit (runAdv SArgs W g dIn () w qF qOut c (compileSessAdv w p R_dyn) (fun _ => X) x)
      (R_stat.eval (fun _ => X) ()) := by
  obtain ⟨enc, A, Q_in, Q, InvN, Reach, hR, hQi, hQs, hQf, hdflt, hPi, hPs, hCh, hAdv⟩ := hs.holes
  obtain ⟨hq, hG⟩ := hAdv X hX
  rw [← hEval X] at hW ⊢
  exact runAdv_sessBaseCompileB_advEqW
    (iD := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).domCodec)
    (iP := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).pairCodec)
    (A := A) (Q := Q) hs.hw0 hI rfl rfl hIU g dIn () qOut c R_dyn p.rc InvN Reach x qF
    hR hs.hB28 hs.hw hQi hQs hQf hdflt hPi hPs hCh (fun _ => X) (fun _ => hq) (fun _ => hG) hW
    (reSamp_liftSessBase_prim_queryBound_wOpSamp hIU _ R_dyn hWOp (fun _ => X) (fun _ => hq) x)

/-- **`fig8ToSessOps` specialization of `compileDynSessAdv_runAdv_wOpSamp`.** -/
theorem compileDynFig8Adv_runAdv_wOpSamp {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    {WFit : ∀ t : W.Domain, W.Range t → Prop} (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (g : GameWireCodec G) (dIn x : rIn.denote) (w qF qOut c : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R_dyn : CostedReduction F8Ops (withAtomicSmp I) G Cd rIn .unit .bool .bool)
    (R_stat : CostedReduction F8Ops (withAtomicSmp I) G Cd .unit .unit .bool .bool)
    (hEval : ∀ Z, R_dyn.eval (fun _ => Z) x = R_stat.eval (fun _ => Z) ())
    (hWOp :
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (fig8ToSessOps K decT R_dyn)).totalQueries
          (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
          (fun _ => 0) qF ≤ c)
    (hs : DynSessAdvSimHolesAt WFit hI g dIn x w qF AdvOK p (fig8ToSessOps K decT R_dyn))
    (X : OracleComp (unifSpec + G) Bool) (hX : AdvOK X)
    (hW : IsQueryBoundP (R_stat.eval (fun _ => X) ()) (fun q => q.isRight = true) qOut) :
    AdvEqW WFit (runAdv SArgs W g dIn () w qF qOut c (compileFig8Adv w p R_dyn) (fun _ => X) x)
      (R_stat.eval (fun _ => X) ()) := by
  rw [← fig8ToSessOps_eval K decT R_stat (fun _ => X) ()] at hW ⊢
  exact compileDynSessAdv_runAdv_wOpSamp hI hIU g dIn x w qF qOut c AdvOK p
    (fig8ToSessOps K decT R_dyn) (fig8ToSessOps K decT R_stat)
    (fun Z => by rw [fig8ToSessOps_eval, fig8ToSessOps_eval, hEval Z]) hWOp hs X hX hW

end RunAdvAndCongr

private theorem loop_coupN_qIn {ιG ιW : Type} {G' : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {aOut' σ ιD : Type}
    {D : OracleSpec ιD} {r : Nat} (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : Nat)
    (game : GameWireCodec G') (cAOut : WireCodec aOut')
    (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W))))
    (Q_in : G'.Domain → Prop) (InvN_rel : Nat → RAMSnapshot r → σ → Prop)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hstep : ∀ n t snap s, Q_in t → InvN_rel (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G'.Range t × σ) =>
          game.decR t p.1 = q.1 ∧ InvN_rel n p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := W) w M handleP tStep snap (game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (oa : OracleComp (unifSpec + G') aOut') :
    ∀ n snap s, IsQueryBoundP oa (fun q => q.isRight = true) n → AllGameQueries Q_in oa →
      InvN_rel n snap s →
      Coup (fun (p : aOut' × RAMSnapshot r) (q : aOut' × σ) =>
          p.1 = q.1 ∧ ∃ m ≤ n, InvN_rel m p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := W) w M handleP (fun _ => tStep) game cAOut
          oa n snap))
        (simulateQ gd ((simulateQ wImpl oa).run s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n snap s _ _ hInv
    simp only [runRAMHandleLoop, construct_pure, simulateQ_pure, StateT.run_pure]
    exact Coup.pure ⟨rfl, n, le_rfl, hInv⟩
  | query_bind q mx ih =>
    intro n snap s hb hG hInv; rw [isQueryBoundP_query_bind_iff] at hb
    simp only [AllGameQueries, construct_query_bind] at hG
    rcases q with u | t
    · rw [runRAMHandleLoop, construct_query_bind]; simp [simulateQ_query, StateT.run_bind, hwu]
      exact (Coup.refl _).bind fun a b hab => hab ▸ ih a n snap s (by simpa using hb.2 a) (hG a) hInv
    · obtain ⟨n', rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega⟩
      rw [runRAMHandleLoop, construct_query_bind]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      refine (hstep n' t snap s hG.1 hInv).bind fun p q hpq => ?_
      rw [hpq.1]
      exact (ih q.1 n' p.2 q.2 (by simpa using hb.2 q.1) (hG.2 q.1) hpq.2).mono
        fun _ _ ⟨h1, m, hm, h2⟩ => ⟨h1, m, by omega, h2⟩

private theorem compileRedB_initLoop_eq_implA_dyn {S : Sig} {O : Ops S} {T_i κ : Type}
    {T : OracleSpec T_i} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn : Ty S}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn .bool .bool) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote Bool Bool)
    (InvN_rel : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat)
    (h : RedHolesRB B w M enc A Q_in E EC R rc ws InvN_rel Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) (oa : OracleComp (unifSpec + G) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) qFuel) (hG : AllGameQueries Q_in oa) :
    let T_ram := compileRedB B w E EC R rc
    simulateQ (implA I A)
      (evalRAMPhase (spec := wireSpec I) w M T_ram.initP T_ram.tInit (RAMSnapshot.empty T_ram.r)
          (ws.cIn.encode x) >>= fun p₀ =>
        Prod.fst <$> runRAMHandleLoop (W_chal := wireSpec I) w M T_ram.handleP
          (stepFuel w T_ram.tStep T_ram.tStepK ws.game) ws.game ws.cAOut oa qFuel p₀.2) =
    simulateQ (implA I A)
      (wireEval R.init (.cons x .nil) >>= fun q₀ =>
        Prod.fst <$> (simulateQ (wireHandlerImpl R.handle) oa).run q₀.2) := by
  intro T_ram
  obtain ⟨XI, hXI, hXIb⟩ := h.xInit; obtain ⟨XS, hXS, hXSb⟩ := h.xStep
  have gI := (h.gen hB hw).init hXI; have gS := (h.gen hB hw).handle hXS
  have hA := answersIn_implA (I := I) A
  have hOpt := Coup.eq (show Coup Eq
      (simulateQ (liftImpl (implA I A))
        (evalRAMPhase (spec := wireSpec I) w M T_ram.initP T_ram.tInit (RAMSnapshot.empty T_ram.r)
            (ws.cIn.encode x) >>= fun p₀ =>
          Prod.fst <$> runRAMHandleLoop (W_chal := wireSpec I) w M T_ram.handleP
            (stepFuel w T_ram.tStep T_ram.tStepK ws.game) ws.game ws.cAOut oa qFuel p₀.2))
      (simulateQ (liftImpl (implA I A))
        (wireEval R.init (.cons x .nil) >>= fun q₀ =>
          Prod.fst <$> (simulateQ (wireHandlerImpl R.handle) oa).run q₀.2)) from by
    simp only [simulateQ_bind, simulateQ_map, stepFuel_nil_of (rfl : T_ram.tStepK = [])]
    have hC' := coup_restrict_map (implA I A) A hA _ _ _
      (fun q : aIn.denote × R.σ.denote => Reach qFuel q.2) (fun v hv => h.reachInit v hv)
      (phaseOK_coup w M enc A _ _ _ _ _ _ _ _
        (phaseOK_of_genOKC gI rc.init h.reqInit _ _ _ hXIb _ _ h.dsInit h.fitsInit) _ hA)
    rw [show (fun v : aIn.denote × R.σ.denote => v) = id from rfl, id_map] at hC'
    refine (hC'.mono
      (R' := fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        InvN_rel qFuel p.2 q.2 ∧ Reach qFuel q.2)
      (fun _ _ h0 => ⟨h0.1.2, h0.2⟩)).bind fun p₀ q₀ hpq₀ => ?_
    refine (loop_coupN_qIn w M T_ram.handleP T_ram.tStep ws.game ws.cAOut (liftImpl (implA I A))
      (wireHandlerImpl R.handle) Q_in (fun n snap s => n ≤ qFuel ∧ InvN_rel n snap s ∧ Reach n s)
      (fun _ => rfl)
      (fun n t snap s ht ⟨hn, hinv, hR⟩ => by
        have hlt : n < qFuel := by omega
        have hC1 := coup_restrict_map (implA I A) A hA _
          (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))) id
          (fun v : Cd.R.denote × R.σ.denote => Reach n v.2)
          (fun v hv => h.reachStep n s hlt hR t ht v hv)
          (phaseOKG_coup w M enc A _ _ _ _ _ _ _ _
            (phaseOKG_of_genOKC gS rc.step h.reqStep _ _ _ (hXSb n t snap s hlt ht hinv hR) _ _
              (h.dsStep n t snap s hlt ht hinv hR) (h.fitsStep n t snap s hlt ht hinv hR)) _ hA)
        rw [id_map] at hC1
        have hC2 := hC1.map (f := id) (g := fun v : Cd.R.denote × R.σ.denote => (Cd.rdec t v.1, v.2))
          (R' := fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
            ws.game.decR t p.1 = q.1 ∧ n ≤ qFuel ∧ InvN_rel n p.2 q.2 ∧ Reach n q.2)
          (fun _ _ hv => ⟨hv.1.1, by omega, hv.1.2, hv.2⟩)
        rw [id_map, ← simulateQ_map] at hC2
        simp only [wireHandlerImpl, StateT.run_mk]; exact hC2)
      oa qFuel p₀.2 q₀.2 hQ hG ⟨le_rfl, hpq₀.1, hpq₀.2⟩).map (f := Prod.fst) (g := Prod.fst)
        (R' := Eq) (fun _ _ hpq => hpq.1))
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hOpt
  exact optionT_lift_inj false hOpt

open Classical in
private theorem runRAMHandleLoop_eq_guardAdv_of_no_bad_dyn {ιG ιW : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → Nat)
    (game : GameWireCodec G) (cAOut : WireCodec Bool) (hd : cAOut.defaultVal = false)
    (Q_in : G.Domain → Prop) {τ : Type} (chal_br : QueryImpl (unifSpec + W_chal) (StateT τ ProbComp))
    (oa : OracleComp (unifSpec + G) Bool) :
    ∀ (fuel : ℕ) (snap : RAMSnapshot r) (bs : τ),
      (∀ r' ∈ support ((simulateQ chal_br
          (Prod.fst <$> runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
            (probeBad Q_in oa fuel) fuel snap)).run bs), r'.1 = false) →
      (simulateQ chal_br
        (runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut oa fuel snap)).run bs =
      (simulateQ chal_br
        (runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
          (guardAdv false Q_in oa fuel) fuel snap)).run bs := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; simp [guardAdv]
  | query_bind q k ih =>
    intro fuel snap bs hno
    rcases q with u | t
    · simp only [guardAdv, construct_query_bind]
      change (simulateQ chal_br (runRAMHandleLoop _ _ _ _ _ _ _ _ _)).run bs =
        (simulateQ chal_br (runRAMHandleLoop _ _ _ _ _ _
          (liftM ((unifSpec + G).query (.inl u)) >>= fun v => guardAdv false Q_in (k v) fuel)
          fuel snap)).run bs
      rw [runRAMHandleLoop_inl, runRAMHandleLoop_inl]; simp only [simulateQ_bind, StateT.run_bind]
      refine bind_congr_of_forall_mem_support _ fun (p : unifSpec.Range u × τ) hp =>
        ih p.1 fuel snap p.2 fun r' hr' => hno r' ?_
      simp only [probeBad, Computational.Proofs.WordRAM.Session.OuterDFCongrW.probeBadG,
        construct_query_bind]
      change r' ∈ support ((simulateQ chal_br (Prod.fst <$> runRAMHandleLoop _ _ _ _ _ _
        (liftM ((unifSpec + G).query (.inl u)) >>= fun v => probeBad Q_in (k v) fuel)
        fuel snap)).run bs)
      rw [runRAMHandleLoop_inl, map_bind]
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]; exact ⟨p, hp, hr'⟩
    · cases fuel with
      | zero => simp [guardAdv, runRAMHandleLoop, hd]
      | succ fuel' =>
        by_cases hQt : Q_in t
        · simp only [guardAdv, construct_query_bind, hQt, ↓reduceIte]
          change (simulateQ chal_br (runRAMHandleLoop _ _ _ _ _ _ _ _ _)).run bs =
            (simulateQ chal_br (runRAMHandleLoop _ _ _ _ _ _
              (liftM ((unifSpec + G).query (.inr t)) >>= fun y => guardAdv false Q_in (k y) fuel')
              (fuel' + 1) snap)).run bs
          rw [runRAMHandleLoop_inr, runRAMHandleLoop_inr]
          simp only [simulateQ_bind, StateT.run_bind]
          refine bind_congr_of_forall_mem_support _ fun (p : (List Bool × RAMSnapshot r) × τ) hp =>
            ih (game.decR t p.1.1) fuel' p.1.2 p.2 fun r' hr' => hno r' ?_
          simp only [probeBad, Computational.Proofs.WordRAM.Session.OuterDFCongrW.probeBadG,
            construct_query_bind, hQt, ↓reduceIte]
          change r' ∈ support ((simulateQ chal_br (Prod.fst <$> runRAMHandleLoop _ _ _ _ _ _
            (liftM ((unifSpec + G).query (.inr t)) >>= fun y => probeBad Q_in (k y) fuel')
            (fuel' + 1) snap)).run bs)
          rw [runRAMHandleLoop_inr, map_bind]
          simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]; exact ⟨p, hp, hr'⟩
        · exfalso
          exact Bool.noConfusion (hno (true, bs) (by
            simp [probeBad, Computational.Proofs.WordRAM.Session.OuterDFCongrW.probeBadG, hQt,
              runRAMHandleLoop]))

private theorem comp_queries_zero_dyn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t) :
    c.queries (fun _ => 0) (fun _ => 0) = 0 := by
  induction c <;> simp [Comp.queries, *]

private theorem simBound_advCls0_of_sim_dyn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) {n : ℕ}
    (h : IsQueryBoundP (simulateQ (P.simAdv W) X) (wQ ιW) n) :
    SimBound X (P.simAdv W) (advCls ℓ Pt ιW 0) n := by
  suffices H : ∀ s, ∀ z ∈ support ((simulateQ (cntSim (advCls ℓ Pt ιW 0) (P.simAdv W)) X).run s),
      z.2 ≤ s + n from fun z hz => by simpa using H 0 z hz
  induction X using OracleComp.inductionOn generalizing n with
  | pure x => intro s z hz; simp at hz; subst hz; simp
  | query_bind t k ih =>
    intro s z hz; rw [run_simulateQ_cntSim_query_bind] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨u, hu, hz⟩ := hz; simp only [simulateQ_bind, simulateQ_spec_query] at h
    rcases t with v | (pq | t')
    · have h' : IsQueryBoundP (liftM ((unifSpec + W).query (.inl v)) >>=
          fun u => simulateQ (P.simAdv W) (k u)) (wQ ιW) n := h
      rw [isQueryBoundP_query_bind_iff] at h'
      exact ih u (by simpa using h'.2 u) s z (by simpa [advCls] using hz)
    · exact ih u (isQueryBoundP_of_bind_mem_support h hu) s z (by simpa [advCls] using hz)
    · have h' : IsQueryBoundP (liftM ((unifSpec + W).query (.inr t')) >>=
          fun u => simulateQ (P.simAdv W) (k u)) (wQ ιW) n := h
      rw [isQueryBoundP_query_bind_iff] at h'; have hn : 0 < n := by simpa using h'.1
      have := ih u (by simpa using h'.2 u) (s + 1) z (by simpa [advCls] using hz); omega

private theorem isQueryBoundP_initLoop_of_eval_dyn {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {J : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn : Ty S}
    {p : ι → Prop} [DecidablePred p] {n : ℕ}
    (R : CostedReduction O J G Cd rIn .unit .bool .bool) (x : rIn.denote)
    (oa : OracleComp (unifSpec + G) Bool) (h : IsQueryBoundP (R.eval (fun _ => oa) x) p n) :
    IsQueryBoundP
      (R.init.eval (.cons x .nil) >>= fun q₀ => Prod.fst <$> (simulateQ R.impl oa).run q₀.2) p n := by
  have h1 : (R.init.eval (.cons x .nil) >>= fun q₀ => Prod.fst <$> (simulateQ R.impl oa).run q₀.2) =
      ((R.init.eval (.cons x .nil) >>= fun q₀ => (simulateQ R.impl oa).run q₀.2) >>=
        fun q₁ => pure q₁.1) := by simp [bind_assoc, map_eq_bind_pure_comp]
  have h2 : R.eval (fun _ => oa) x =
      ((R.init.eval (.cons x .nil) >>= fun q₀ => (simulateQ R.impl oa).run q₀.2) >>=
        fun q₁ => R.finish.eval (.cons q₁.2 (.cons q₁.1 .nil))) := by
    simp [CostedReduction.eval, bind_assoc]
  rw [h1]; rw [h2] at h; exact isQueryBoundP_bind_congr_of_imp h fun _ _ _ _ => by simp

private theorem support_simulateQ_liftM_probComp_dyn {ιW : Type} {W : OracleSpec ιW}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) {α : Type} (oa : ProbComp α) :
    ∀ (s : σ), Inv s →
      ∀ q ∈ support ((simulateQ impl (liftM oa : OracleComp (unifSpec + W) α)).run s),
        q.1 ∈ support (liftM oa : OracleComp (unifSpec + W) α) ∧ Inv q.2 := by
  have hL : ∀ {β : Type} (p : ProbComp β),
      simulateQ (fun n => (liftM ((unifSpec + W).query (.inl n)) :
        OracleComp (unifSpec + W) (unifSpec.Range n)) : QueryImpl unifSpec _) p =
      (liftM p : OracleComp (unifSpec + W) β) := by
    intro β p; induction p using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind _ _ ih => simp only [simulateQ_bind, simulateQ_spec_query]; exact bind_congr ih
  rw [← hL oa]
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs q hq
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq ⊢
    subst hq; exact ⟨rfl, hs⟩
  | query_bind n k ih =>
    intro s hs q hq
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, support_bind,
      Set.mem_iUnion, exists_prop] at hq ⊢
    obtain ⟨z, hz, hqk⟩ := hq
    obtain ⟨hq1, hq2⟩ := ih z.1 z.2 (hFit.coin_inv n s hs z hz) q hqk
    exact ⟨⟨z.1, by simp, hq1⟩, hq2⟩

section DynCongrSection

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "F8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SBI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "SArgs" => SessPrimArgs.mk (ℓ := ℓ) C K Dh encPt encT decT lam

omit [BitCodec Pt] [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] in
private theorem answersInSInvQ_sessCapChalS_dyn (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (f : SampFn SBI) {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {Q : ∀ g : (SBI).Tag, ((SBI).dom g).denote → Prop} {A : AnsPred SBI}
    (hdflt : ∀ g' x', Q g' x' → A g' x' ((SBI).dec g' x' (advDflt ℓ Pt W ((SBI).enc g' x'))))
    (hPrimInl : ∀ g₁ x', Q (.inl g₁) x' →
      ∀ u ∈ support ((SArgs).simAdv W ((SBI).enc (.inl g₁) x')),
        A (.inl g₁) x' ((SBI).dec (.inl g₁) x' u))
    (hPrimSmp : ∀ g₂ x', Q (.inr (.inl g₂)) x' →
      ∀ u ∈ support ((SArgs).simAdv W ((SBI).enc (.inr (.inl g₂)) x')),
        A (.inr (.inl g₂)) x' ((SBI).dec (.inr (.inl g₂)) x' u))
    (hChal : ∀ g₀ x', Q (.inr (.inr g₀)) x' →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) :
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ (SArgs).simAdv W)
    AnswersInSInvQ (I := reSampI SBI f) (chal ∘ₛ wireBridge (reSampI SBI f)) Q (fun _ => 0) A
      (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) := by
  let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ (SArgs).simAdv W)
  have hPrimStep : ∀ {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain}
      {pq : SessPrimQuery ℓ Pt} (_ : i = .inr (.inl pq))
      {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α} {A_p : α → Prop}
      (_ : ∀ u ∈ support ((SArgs).simAdv W i), A_p (dec u)) {s : σ} (_ : Inv s)
      {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
      (_ : q ∈ support ((simulateQ impl ((SArgs).simAdv W i)).run s)), A_p (dec q.1) ∧ Inv q.2 := by
    intro α i pq hi dec A_p hPrim s hs q hq; subst hi
    obtain ⟨hq1, hq2⟩ := support_simulateQ_liftM_probComp_dyn hFit ((SArgs).impl pq) s hs q hq
    exact ⟨hPrim q.1 hq1, hq2⟩
  refine answersInSInvQ_comp_wireBridge (I := reSampI SBI f) chal Q (fun _ => 0) A
    (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) ?_ ?_
  · intro _ u bs hbs p hp
    have hfwd : (reSampI SBI f).fwdU u =
        (liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl u)) :
          OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) (unifSpec.Range u)) := by
      change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u) = _
      rw [hIU u]; simp [TEmbed.impl, TEmbed.mid]
    rw [hfwd, simulateQ_spec_query] at hp
    have hnc : ¬ ∃ j : Fin 2, advCls ℓ Pt ιW j (.inl u) = true ∧ bs.1 j = 0 := by
      rintro ⟨j, hj, -⟩; fin_cases j <;> simp [advCls] at hj
    change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j (.inl u) = true ∧ bs.1 j = 0 then
        pure (advDflt ℓ Pt W (.inl u), bs)
      else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) (.inl u) bs.1, q.2))) <$>
        ((impl ∘ₛ (SArgs).simAdv W) (.inl u)).run bs.2)) at hp
    simp only [hnc, ↓reduceIte, support_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp; rw [QueryImpl.apply_compose] at hq
    change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run bs.2) at hq
    rw [simulateQ_spec_query] at hq; exact hFit.coin_inv u bs.2 hbs q hq
  · intro _ g' x' bs _ hqx hbs p hp
    change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j ((SBI).enc g' x') = true ∧ bs.1 j = 0 then
        pure (advDflt ℓ Pt W ((SBI).enc g' x'), bs)
      else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) ((SBI).enc g' x') bs.1, q.2))) <$>
        ((impl ∘ₛ (SArgs).simAdv W) ((SBI).enc g' x')).run bs.2)) at hp
    split_ifs at hp with hblk
    · simp only [support_pure] at hp; subst hp; exact ⟨hdflt g' x' hqx, hbs⟩
    · rw [support_map] at hp; obtain ⟨q, hq, rfl⟩ := hp; rw [QueryImpl.apply_compose] at hq
      rcases g' with g₁ | (g₂ | g₀)
      · have hpq : ∃ pq : SessPrimQuery ℓ Pt, (SBI).enc (.inl g₁) x' = .inr (.inl pq) := by
          rcases g₁ with ⟨((((_ | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _), h⟩
          · exact nomatch h
          all_goals exact ⟨_, rfl⟩
        obtain ⟨_, heq⟩ := hpq; exact hPrimStep heq (hPrimInl g₁ x' hqx) hbs hq
      · have hpq : ∃ pq : SessPrimQuery ℓ Pt, (SBI).enc (.inr (.inl g₂)) x' = .inr (.inl pq) := by
          rcases g₂ with ⟨(_ | _ | (_ | _ | _ | _)), h⟩
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact nomatch h
          · exact ⟨_, rfl⟩
        obtain ⟨_, heq⟩ := hpq; exact hPrimStep heq (hPrimSmp g₂ x' hqx) hbs hq
      · have he : (SBI).enc (.inr (.inr g₀)) x' = .inr (.inr (hI.toQ g₀ x')) := by
          change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x') = _; rw [hI.enc_eq g₀ x']; rfl
        have hdec : HEq ((SBI).dec (.inr (.inr g₀)) x') (hI.ansBack g₀ x') :=
          (sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).dec_heq (.inr (.inr g₀)) x'
        have hChStep : ∀ {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {t : W.Domain}
            (_ : i = .inr (.inr t)) {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α}
            {ansB : W.Range t → α} (_ : HEq dec ansB) {A_p : α → Prop}
            (_ : ∀ y : W.Range t, WFit t y → A_p (ansB y))
            {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
            (_ : q ∈ support ((simulateQ impl ((SArgs).simAdv W i)).run bs.2)),
            A_p (dec q.1) ∧ Inv q.2 := by
          intro α i t hi dec ansB hd A_p hC q hq'; subst hi; cases hd
          change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inr t)))).run bs.2) at hq'
          rw [simulateQ_spec_query] at hq'
          obtain ⟨hwf, hinv⟩ := hFit.chal_fit t bs.2 hbs q hq'; exact ⟨hC q.1 hwf, hinv⟩
        exact hChStep he hdec (hChal g₀ x' hqx) hq

/-- **Generic dynamic 1-stage `AdvEqW` RAM congruence (`compileSessAdv` on `rIn`)**. -/
private theorem compileDynSessAdv_congrW_at {κ : Type} {G : OracleSpec κ}
    [∀ t, Inhabited (G.Range t)] {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (g : GameWireCodec G) (dIn x : rIn.denote) (w qF qOut c : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R_dyn : CostedReduction AOps (withAtomicSmp I) G Cd rIn .unit .bool .bool)
    (R_stat : CostedReduction AOps (withAtomicSmp I) G Cd .unit .unit .bool .bool)
    (hEval : ∀ Z, R_dyn.eval (fun _ => Z) x = R_stat.eval (fun _ => Z) ())
    (hEchoEval : ∀ Z,
      ({ σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction AOps (withAtomicSmp I) G Cd rIn .unit .bool .bool).eval (fun _ => Z) x =
      ({ σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction AOps (withAtomicSmp I) G Cd .unit .unit .bool .bool).eval (fun _ => Z) ())
    (hWOp :
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) R_dyn).totalQueries
          (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
          (fun _ => 0) qF ≤ c)
    (hs : DynSessAdvSimHolesAt WF_W hI g dIn x w qF AdvOK p R_dyn)
    (hQOut : ∀ Z : OracleComp (unifSpec + G) Bool,
      IsQueryBoundP Z (fun q => q.isRight = true) qF →
        IsQueryBoundP (R_stat.eval (fun _ => Z) ()) (fun q => q.isRight = true) qOut)
    (Q₀ : G.Domain → Prop) (hAdvQ₀ : ∀ Z, AdvOK Z → AllGameQueries Q₀ Z)
    (hFitR : DslRedWFit WF_W WF_G Q₀ qF R_stat)
    {X X' : OracleComp (unifSpec + G) Bool} (hX' : AdvOK X') (hXX' : AdvEqW WF_G X X') :
    AdvEqW WF_W (runAdv SArgs W g dIn () w qF qOut c (compileSessAdv w p R_dyn) (fun _ => X) x)
      (runAdv SArgs W g dIn () w qF qOut c (compileSessAdv w p R_dyn) (fun _ => X') x) := by
  obtain ⟨enc, Ans, Q_in, Q, InvN, Reach, hR, hQi, hQs, hQf, hdflt, hPi, hPs, hCh, hAdv⟩ := hs.holes
  obtain ⟨hqX', hGX'_in⟩ := hAdv X' hX'
  let Q_both : G.Domain → Prop := fun t => Q_in t ∧ Q₀ t
  let Y := guardAdv false Q_both X qF
  have hqY := isQueryBoundP_guardAdv false Q_both X qF
  have hGY := allGameQueries_mono (fun _ h => h.1) (allGameQueries_guardAdv false Q_both X qF)
  have hRunY : AdvEqW WF_W (runAdv SArgs W g dIn () w qF qOut c (compileSessAdv w p R_dyn) (fun _ => Y) x)
      (R_stat.eval (fun _ => Y) ()) := by
    rw [← hEval Y]
    exact runAdv_sessBaseCompileB_advEqW
      (iD := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).domCodec)
      (iP := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).pairCodec)
      (A := Ans) (Q := Q) hs.hw0 hI rfl rfl hIU g dIn () qOut c R_dyn p.rc InvN Reach x qF
      hR hs.hB28 hs.hw hQi hQs hQf hdflt hPi hPs hCh (fun _ => Y) (fun _ => hqY) (fun _ => hGY)
      (by rw [hEval Y]; exact hQOut Y hqY)
      (reSamp_liftSessBase_prim_queryBound_wOpSamp hIU _ R_dyn hWOp (fun _ => Y) (fun _ => hqY) x)
  have hRunX' := compileDynSessAdv_runAdv_wOpSamp hI hIU g dIn x w qF qOut c AdvOK p R_dyn R_stat
    hEval hWOp hs X' hX' (hQOut X' hqX')
  obtain ⟨hDslEq, hNoBadDsl⟩ := dsl_congrW_and_no_bad (I := withAtomicSmp I)
    (show ∀ u, (withAtomicSmp I).fwdU u = liftM ((unifSpec + W).query (.inl u)) from hIU)
    (hFitR.mono_qIn fun _ h => h.2) hqX' (allGameQueries_and hGX'_in (hAdvQ₀ X' hX')) hXX'
  suffices hXY : AdvEqW WF_W
      (runAdv SArgs W g dIn () w qF qOut c (compileSessAdv w p R_dyn) (fun _ => X) x)
      (runAdv SArgs W g dIn () w qF qOut c (compileSessAdv w p R_dyn) (fun _ => Y) x) from
    hXY.trans (hRunY.trans (hDslEq.trans hRunX'.symm))
  intro σ impl Inv hc hFit s₀ hs₀
  suffices hEqRun :
      (simulateQ impl (runAdv SArgs W g dIn () w qF qOut c (compileSessAdv w p R_dyn) (fun _ => X) x)).run s₀ =
      (simulateQ impl (runAdv SArgs W g dIn () w qF qOut c (compileSessAdv w p R_dyn) (fun _ => Y) x)).run s₀ by
    rw [hEqRun]
  let _ := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).domCodec
  let _ := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).pairCodec
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0
  let R_base := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_dyn
  let R_re := reSampR f R_base
  let wt := advWire ℓ Pt W g dIn ()
  let ws := wt.withBridge (wireBridgeT (reSampI SBI f))
  let T_re := compileRedB p.B w p.E (reSampEC f p.EC) R_re p.rc
  have hTeq : compileSessAdv w p R_dyn = T_re := (compileRedB_reSampR f p.B w p.E p.EC R_base p.rc).symm
  have hWireZ : ∀ Z : OracleComp (unifSpec + G) Bool,
      T_re.eval w RAMMacros.none wt (fun _ => Z) x qF =
        T_re.eval w RAMMacros.none ws (fun _ => Z) x qF := fun Z =>
    compileJ_eval_wire (J := reSampI SBI f) R_re p.rc
      (Computational.Proofs.WordRAM.Session.WireBijIso.WireIso.ofBij
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI)) wt
      (sessReSamp_bridgeCompat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hs.hw0 hI hIU) (fun _ => Z) x qF
  let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ (SArgs).simAdv W)
  let chal_br := chal ∘ₛ wireBridge (reSampI SBI f)
  have hbr : ws.bridge.toQueryImpl = wireBridge (reSampI SBI f) := wireBridgeT_toQueryImpl (reSampI SBI f)
  let PB := probeBad Q_both X qF
  have hqPB := isQueryBoundP_probeBad Q_both X qF
  have hGPB := allGameQueries_mono (fun _ h => h.1) (allGameQueries_probeBad Q_both X qF)
  let ramPB := evalRAMPhase (spec := wireSpec (reSampI SBI f)) w RAMMacros.none T_re.initP T_re.tInit
      (RAMSnapshot.empty T_re.r) (ws.cIn.encode x) >>= fun p₀ =>
    Prod.fst <$> runRAMHandleLoop (W_chal := wireSpec (reSampI SBI f)) w RAMMacros.none T_re.handleP
      (stepFuel w T_re.tStep T_re.tStepK ws.game) ws.game ws.cAOut PB qF p₀.2
  have hQWPB : GuardedQueriesWithin (reSampI SBI f) Ans Q (fun _ => 0) 0
      (wireEval R_re.init (.cons x .nil) >>= fun q₀ =>
        Prod.fst <$> (simulateQ (wireHandlerImpl R_re.handle) PB).run q₀.2) := by
    have h1 := wireEval_queriesWithin (I := reSampI SBI f) Ans Q (fun _ => 0) (fun _ => 0)
      R_re.init (.cons x .nil) hQi
    rw [comp_queries_zero_dyn] at h1
    refine (GuardedQueriesWithin.bind h1 (n₂ := 0) fun q₀ hq₀ => ?_).mono le_rfl
    have hloop := wireHandlerImpl_reach_and_queries_qIn (I := reSampI SBI f) Ans Q_in Q
      (fun _ => 0) (fun _ => 0) R_re Reach qF hR.reachStep hQs PB qF q₀.2 le_rfl
      (hR.reachInit q₀ hq₀) hqPB hGPB
    rw [comp_queries_zero_dyn, Nat.mul_zero] at hloop
    simpa [map_eq_bind_pure_comp] using
      GuardedQueriesWithin.bind hloop.1 (n₂ := 0) fun r _ => GuardedQueriesWithin.pure 0 r.1
  have hEqPB := run_eq_of_implA_q (I := reSampI SBI f) Ans Q (fun _ => 0) 0 chal_br
    (fun _ bs => Inv bs.2) (answersInSInvQ_sessCapChalS_dyn hI hIU f hdflt hPi hPs hCh hFit) false
    (compileRedB_initLoop_eq_implA_dyn R_re p.rc ws InvN Reach x qF hR hs.hB28 hs.hw PB hqPB hGPB)
    hQWPB (![qOut, c], s₀) hs₀
  let R_echo_dyn : CostedReduction AOps (withAtomicSmp I) G Cd rIn .unit .bool .bool :=
    { σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle, finish := .ret (.var (.succ .zero)) }
  let R_echo_stat : CostedReduction AOps (withAtomicSmp I) G Cd .unit .unit .bool .bool :=
    { σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle, finish := .ret (.var (.succ .zero)) }
  have hEcho_eval : ∀ {ι' : Type} {T' : OracleSpec ι'} {J' : Iface (atomicSig ℓ Pt) T'}
      {rIn' : Ty (atomicSig ℓ Pt)} (R' : CostedReduction AOps J' G Cd rIn' .unit .bool .bool)
      (x' : rIn'.denote),
      ({ σ := R'.σ, init := R'.init, handle := R'.handle, finish := .ret (.var (.succ .zero)) } :
        CostedReduction AOps J' G Cd rIn' .unit .bool .bool).eval (fun _ => PB) x' =
      (R'.init.eval (.cons x' .nil) >>= fun q₀ => Prod.fst <$> (simulateQ R'.impl PB).run q₀.2) :=
    fun _ _ => by simp [CostedReduction.eval, CostedReduction.impl, Comp.eval, Expr.eval,
      map_eq_bind_pure_comp]
  let R_echo_base := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_echo_dyn
  let R_echo_re := reSampR f R_echo_base
  have hEcho_re_eq : R_echo_re.eval (fun _ => PB) x =
      (R_re.init.eval (.cons x .nil) >>= fun q₀ => Prod.fst <$> (simulateQ R_re.impl PB).run q₀.2) := by
    rw [← hEcho_eval R_re x]; rfl
  have hEcho_sim : simulateQ ((SArgs).simAdv W) (R_echo_base.eval (fun _ => PB) x) =
      R_echo_stat.eval (fun _ => PB) () := by
    rw [liftSessBaseRed_eval, simulateQ_liftRed_eval (ansOK_sessPt_simAdv SArgs W I hIU), hEchoEval PB]
  have hSub : ∀ s x', ∀ v ∈ support (f s x'), v ∈ support ((SBI).smp.samp s x') := by
    rintro (_ | _ | (_ | _ | _)) x' _ hv
    · exact hv
    · exact hv
    all_goals
      simp [sessBaseIface, withBaseSmp, atomicBaseSamplers, unifSamplers, AtomicBaseUnif.sort]
      exact Set.mem_univ _
  have hEcho_sub : CoinPathSub (simulateQ ((SArgs).simAdv W) (R_echo_re.eval (fun _ => PB) x))
      (R_echo_stat.eval (fun _ => PB) ()) :=
    hEcho_sim ▸ coinPathSub_simAdv_reSampR SArgs hIU f hSub R_echo_base (fun _ => PB) x
  have hEcho_W : IsQueryBoundP (R_echo_stat.eval (fun _ => PB) ()) (fun q => q.isRight = true) qOut := by
    rw [hEcho_eval R_stat ()]; exact isQueryBoundP_initLoop_of_eval_dyn R_stat () PB (hQOut PB hqPB)
  have hSim0_PB : SimBound (R_echo_re.eval (fun _ => PB) x) ((SArgs).simAdv W) (advCls ℓ Pt ιW 0) qOut :=
    simBound_advCls0_of_sim_dyn SArgs W _ <| hEcho_sub.isQueryBoundP (wQ ιW)
      (fun _ => by simp [wQ])
      (hEcho_W.of_imp fun q hq => by rcases q with _ | _ <;> simp [wQ] at hq ⊢)
  have hSim1_PB : SimBound (R_echo_re.eval (fun _ => PB) x) ((SArgs).simAdv W) (advCls ℓ Pt ιW 1) c := by
    refine simBound_of_isQueryBoundP ((SArgs).simAdv W) ?_; rw [hEcho_re_eq]
    exact isQueryBoundP_initLoop_of_eval_dyn R_re x PB
      (reSamp_liftSessBase_prim_queryBound_wOpSamp hIU f R_dyn hWOp (fun _ => PB) (fun _ => hqPB) x)
  have : ∀ t, Nonempty ((unifSpec + W).Range t) := fun | .inl n => ⟨(0 : Fin (n + 1))⟩ | .inr _ => ⟨default⟩
  have hcap_PB := simulateQ_capQ_eq_of_simBound (advCls ℓ Pt ιW) (advDflt ℓ Pt W) ((SArgs).simAdv W)
    (R_echo_re.eval (fun _ => PB) x) ![qOut, c] (Fin.forall_fin_two.2 ⟨hSim0_PB, hSim1_PB⟩)
  have hdeq_PB : DEqS (advCoin W) (simulateQ ((SArgs).simAdv W) (R_echo_re.eval (fun _ => PB) x))
      (R_echo_stat.eval (fun _ => PB) ()) := by
    rw [← hEcho_sim]
    exact deqS_simAdv_of_deqS (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) SArgs hIU
      (eval_reSampR (I := SBI) f (fun s x' => atomicSampR_deq w hs.hw0 s x') R_echo_base (fun _ => PB) x)
  have hEqPB' : ((fun p : Bool × ((Fin 2 → ℕ) × σ) => (p.1, p.2.2)) <$>
        (simulateQ chal_br ramPB).run (![qOut, c], s₀)) =
      (simulateQ impl (simulateQ ((SArgs).simAdv W) (R_echo_re.eval (fun _ => PB) x))).run s₀ := by
    refine (congrArg (fun z => (fun p : Bool × ((Fin 2 → ℕ) × σ) => (p.1, p.2.2)) <$> z) hEqPB).trans ?_
    have hSimWB : simulateQ (wireBridge (reSampI SBI f))
        (wireEval R_re.init (.cons x .nil) >>= fun q₀ =>
          Prod.fst <$> (simulateQ (wireHandlerImpl R_re.handle) PB).run q₀.2) =
        R_echo_re.eval (fun _ => PB) x := by
      rw [hEcho_re_eq]
      simp only [simulateQ_bind, simulateQ_map, simulateQ_wireHandlerImpl, CostedReduction.impl]
      rw [wireBridge_sound R_re.init]
    dsimp only [chal_br, chal]
    rw [QueryImpl.simulateQ_compose, hSimWB, ← run_simulateQ_capQ, QueryImpl.simulateQ_compose, hcap_PB]
  have hDistPB : (Prod.fst <$> (simulateQ chal_br ramPB).run (![qOut, c], s₀)) =ᵈ
      (Prod.fst <$> (simulateQ impl (R_echo_stat.eval (fun _ => PB) ())).run s₀) := by
    have hfst := congrArg (fun z => Prod.fst <$> z) hEqPB'
    rw [Functor.map_map] at hfst; change (Prod.fst <$> _) = _ at hfst; rw [hfst]
    exact (hdeq_PB σ impl hc s₀).map Prod.fst
  have hNoBadRam : ∀ r' ∈ support ((simulateQ chal_br ramPB).run (![qOut, c], s₀)), r'.1 = false := by
    intro r' hr'
    have hmem : r'.1 ∈ support (Prod.fst <$> (simulateQ impl (R_echo_stat.eval (fun _ => PB) ())).run s₀) := by
      let : MeasurableSpace Bool := ⊤
      rw [← OracleComp.support_eq_of_evalDistEq hDistPB, support_map]; exact ⟨r', hr', rfl⟩
    rw [support_map] at hmem; obtain ⟨q, hq, hqr⟩ := hmem; rw [hEcho_eval R_stat ()] at hq
    exact hqr.symm.trans (hNoBadDsl hc hFit s₀ hs₀ q hq)
  rw [hTeq]; unfold runAdv
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose,
    run_simulateQ_capQ, run_simulateQ_capQ, hWireZ X, hWireZ Y]
  simp only [MainSecurity.OracleRAMTransducer.eval, hbr]
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  change (fun p : Bool × ((Fin 2 → ℕ) × σ) => (p.1, p.2.2)) <$>
      (simulateQ chal_br (T_re.evalKernel w RAMMacros.none ws (fun _ => X) x qF)).run (![qOut, c], s₀) =
    (fun p : Bool × ((Fin 2 → ℕ) × σ) => (p.1, p.2.2)) <$>
      (simulateQ chal_br (T_re.evalKernel w RAMMacros.none ws (fun _ => Y) x qF)).run (![qOut, c], s₀)
  congr 1; unfold MainSecurity.OracleRAMTransducer.evalKernel; simp only [simulateQ_bind, StateT.run_bind]
  refine bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
  rw [runRAMHandleLoop_eq_guardAdv_of_no_bad_dyn w RAMMacros.none T_re.handleP
    (stepFuel w T_re.tStep T_re.tStepK ws.game) ws.game ws.cAOut rfl Q_both chal_br X qF p₀.1.2 p₀.2
    fun r' hr' => hNoBadRam r' (by
      simp only [ramPB, simulateQ_bind, StateT.run_bind, mem_support_bind_iff]; exact ⟨p₀, hp₀, hr'⟩)]

/-- **`fig8ToSessOps` specialization of `compileDynSessAdv_congrW_at`.** -/
theorem compileDynFig8Adv_congrW_at {κ : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (g : GameWireCodec G) (dIn x : rIn.denote) (w qF qOut c : ℕ)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R_dyn : CostedReduction F8Ops (withAtomicSmp I) G Cd rIn .unit .bool .bool)
    (R_stat : CostedReduction F8Ops (withAtomicSmp I) G Cd .unit .unit .bool .bool)
    (hEval : ∀ Z, R_dyn.eval (fun _ => Z) x = R_stat.eval (fun _ => Z) ())
    (hEchoEval : ∀ Z,
      ({ σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction F8Ops (withAtomicSmp I) G Cd rIn .unit .bool .bool).eval (fun _ => Z) x =
      ({ σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction F8Ops (withAtomicSmp I) G Cd .unit .unit .bool .bool).eval (fun _ => Z) ())
    (hWOp :
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (fig8ToSessOps K decT R_dyn)).totalQueries
          (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
          (fun _ => 0) qF ≤ c)
    (hs : DynSessAdvSimHolesAt WF_W hI g dIn x w qF AdvOK p (fig8ToSessOps K decT R_dyn))
    (hQOut : ∀ Z : OracleComp (unifSpec + G) Bool,
      IsQueryBoundP Z (fun q => q.isRight = true) qF →
        IsQueryBoundP (R_stat.eval (fun _ => Z) ()) (fun q => q.isRight = true) qOut)
    (Q₀ : G.Domain → Prop) (hAdvQ₀ : ∀ Z, AdvOK Z → AllGameQueries Q₀ Z)
    (hFitR : DslRedWFit WF_W WF_G Q₀ qF R_stat)
    {X X' : OracleComp (unifSpec + G) Bool} (hX' : AdvOK X') (hXX' : AdvEqW WF_G X X') :
    AdvEqW WF_W (runAdv SArgs W g dIn () w qF qOut c (compileFig8Adv w p R_dyn) (fun _ => X) x)
      (runAdv SArgs W g dIn () w qF qOut c (compileFig8Adv w p R_dyn) (fun _ => X') x) :=
  compileDynSessAdv_congrW_at hI hIU g dIn x w qF qOut c AdvOK p
    (fig8ToSessOps K decT R_dyn) (fig8ToSessOps K decT R_stat)
    (fun Z => by rw [fig8ToSessOps_eval, fig8ToSessOps_eval, hEval Z])
    (fun Z => by
      change (fig8ToSessOps K decT ⟨R_dyn.σ, R_dyn.init, R_dyn.handle, .ret (.var (.succ .zero))⟩).eval
          (fun _ => Z) x =
        (fig8ToSessOps K decT ⟨R_stat.σ, R_stat.init, R_stat.handle, .ret (.var (.succ .zero))⟩).eval
          (fun _ => Z) ()
      rw [fig8ToSessOps_eval, fig8ToSessOps_eval, hEchoEval Z])
    hWOp hs (fun Z hZ => by rw [fig8ToSessOps_eval]; exact hQOut Z hZ) Q₀ hAdvQ₀
    (dslRedWFit_fig8ToSessOps K decT hFitR) hX' hXX'

end DynCongrSection

end DynOneStageSimAndCongr

/-! ## §4. Zero-Walk `Fig8SimPkg` & `DFSimPkg` Transfer + Closed Dynamic `#40`, `#41`, `#53` Flips -/

section ZeroWalkPkgTransfer

private theorem liftRen_hρ {S : Sig} {Γ Δ : List (Ty S)} {u : Ty S}
    {ξ : ∀ ⦃v⦄, Var Γ v → Var Δ v} {ρ₁ : Env Γ} {ρ₂ : Env Δ}
    (hρ : ∀ ⦃v⦄ (x : Var Γ v), ρ₂.get (ξ x) = ρ₁.get x) (a : u.denote) :
    ∀ ⦃v⦄ (x : Var (u :: Γ) v), (Env.cons a ρ₂).get (liftRen ξ x) = (Env.cons a ρ₁).get x
  | _, .zero => rfl
  | _, .succ x => hρ x

private def liftPull {S : Sig} {Γ Δ : List (Ty S)} {u : Ty S} (pull : Env Δ → Env Γ) :
    Env (u :: Δ) → Env (u :: Γ)
  | .cons a ρ₂ => .cons a (pull ρ₂)

private theorem liftPull_hp {S : Sig} {Γ Δ : List (Ty S)} {u : Ty S}
    {ξ : ∀ ⦃v⦄, Var Γ v → Var Δ v} {pull : Env Δ → Env Γ}
    (hp : ∀ (ρ₂ : Env Δ) ⦃v⦄ (x : Var Γ v), ρ₂.get (ξ x) = (pull ρ₂).get x) :
    ∀ (ρ₂ : Env (u :: Δ)) ⦃v⦄ (x : Var (u :: Γ) v),
      ρ₂.get (liftRen ξ x) = (liftPull pull ρ₂).get x
  | .cons a ρ₂, _, x => liftRen_hρ (hp ρ₂) a x

theorem exprExtra_renameM {S : Sig} {O : Ops S} (E : ExtCode O)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (e : Expr O Γ t) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hρ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    exprExtra E (e.renameM ξ) ρ₂ = exprExtra E e ρ₁ :=
  Computational.Proofs.WordRAM.Session.ElimDynTransferBase.exprExtra_renameM_eq E e hρ

theorem exprFitsW_renameM {S : Sig} {O : Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (e : Expr O Γ t) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hρ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    exprFitsW w enc e ρ₁ → exprFitsW w enc (e.renameM ξ) ρ₂ :=
  (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.exprFitsW_renameM w enc e ξ ρ₁ ρ₂ hρ).mpr

theorem wireEval_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (cm : Comp O I Γ t) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hρ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    wireEval (cm.renameM ξ) ρ₂ = wireEval cm ρ₁ :=
  Computational.Proofs.WordRAM.Session.Fig8LiftSOK.wireEval_renameM cm ξ ρ₁ ρ₂ hρ

theorem compFitsW_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (cm : Comp O I Γ t) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
    (hρ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    compFitsW w enc A cm ρ₁ → compFitsW w enc A (cm.renameM ξ) ρ₂ :=
  (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.compFitsW_renameM w enc A cm ξ ρ₁ ρ₂ hρ).mpr

theorem compXB_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E EC cm X) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (pull : Env Δ → Env Γ),
      (∀ (ρ₂ : Env Δ) ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = (pull ρ₂).get v) →
      CompXB A E EC (cm.renameM ξ) (fun ρ₂ => X (pull ρ₂)) := by
  induction hX with
  | ret e _ hle =>
      intro _ ξ pull hp
      exact .ret (e.renameM ξ) _ fun ρ₂ => by
        rw [exprExtra_renameM E ξ e (pull ρ₂) ρ₂ (hp ρ₂)]; exact hle (pull ρ₂)
  | bind c _ _ _ _ _ _ hle ihc ihk =>
      intro _ ξ pull hp
      refine .bind _ _ _ _ _ (ihc ξ pull hp) (ihk (liftRen ξ) (liftPull pull) (liftPull_hp hp))
        fun ρ₂ => ⟨(hle (pull ρ₂)).1, fun x hx => ?_⟩
      rw [wireEval_renameM ξ c (pull ρ₂) ρ₂ (hp ρ₂)] at hx; exact (hle (pull ρ₂)).2 x hx
  | ite b _ _ _ _ _ _ _ hle ihc ihd =>
      intro _ ξ pull hp
      refine .ite _ _ _ _ _ _ (ihc ξ pull hp) (ihd ξ pull hp) fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ b (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval b (hp ρ₂)]
      exact hle (pull ρ₂)
  | caseOpt e _ _ _ _ _ _ _ hle ihn ihs =>
      intro _ ξ pull hp
      refine .caseOpt _ _ _ _ _ _ (ihn ξ pull hp) (ihs (liftRen ξ) (liftPull pull) (liftPull_hp hp))
        fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ e (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval e (hp ρ₂)]
      simpa [liftPull] using hle (pull ρ₂)
  | caseSum e _ _ _ _ _ _ _ hle ihl ihr =>
      intro _ ξ pull hp
      refine .caseSum _ _ _ _ _ _ (ihl (liftRen ξ) (liftPull pull) (liftPull_hp hp))
        (ihr (liftRen ξ) (liftPull pull) (liftPull_hp hp)) fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ e (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval e (hp ρ₂)]
      simpa [liftPull] using hle (pull ρ₂)
  | sample s e _ hle =>
      intro _ ξ pull hp
      exact .sample s (e.renameM ξ) _ fun ρ₂ => by
        rw [exprExtra_renameM E ξ e (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval e (hp ρ₂)]
        exact hle (pull ρ₂)
  | query g e _ hle =>
      intro _ ξ pull hp
      exact .query g (e.renameM ξ) _ fun ρ₂ => by
        rw [exprExtra_renameM E ξ e (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval e (hp ρ₂)]
        exact hle (pull ρ₂)
  | iter n e body _ Mi _ _ hMi hle ihb =>
      intro _ ξ pull hp
      refine .iter n (e.renameM ξ) _ _ (fun ρ₂ => Mi (pull ρ₂)) _
        (ihb (liftRen ξ) (liftPull pull) (liftPull_hp hp)) (fun ρ₂ k hk a ha => ?_) (fun ρ₂ => ?_)
      · rw [Expr.renameM_eval e (hp ρ₂),
          show (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ₂)) =
            (fun a => wireEval body (.cons a (pull ρ₂))) from
            funext fun a => wireEval_renameM (liftRen ξ) body _ _ (liftRen_hρ (hp ρ₂) a)] at ha
        exact hMi (pull ρ₂) k hk a ha
      · rw [exprExtra_renameM E ξ e (pull ρ₂) ρ₂ (hp ρ₂)]; exact hle (pull ρ₂)
  | findM K l _ _ _ _ hle ihp =>
      intro _ ξ pull hp
      exact .findM K (l.renameM ξ) _ _ _ (ihp (liftRen ξ) (liftPull pull) (liftPull_hp hp))
        fun ρ₂ => by
          rw [exprExtra_renameM E ξ l (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval l (hp ρ₂)]
          exact hle (pull ρ₂)
  | anyM K l _ _ _ _ hle ihp =>
      intro _ ξ pull hp
      exact .anyM K (l.renameM ξ) _ _ _ (ihp (liftRen ξ) (liftPull pull) (liftPull_hp hp))
        fun ρ₂ => by
          rw [exprExtra_renameM E ξ l (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval l (hp ρ₂)]
          exact hle (pull ρ₂)
  | mapM K l _ _ _ _ hle ihf =>
      intro _ ξ pull hp
      exact .mapM K (l.renameM ξ) _ _ _ (ihf (liftRen ξ) (liftPull pull) (liftPull_hp hp))
        fun ρ₂ => by
          rw [exprExtra_renameM E ξ l (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval l (hp ρ₂)]
          exact hle (pull ρ₂)
  | consumeFirstM K l _ mk Xp _ _ hle ihp =>
      intro _ ξ pull hp
      refine .consumeFirstM K (l.renameM ξ) _ (mk.renameM (liftRen ξ)) _ _
        (ihp (liftRen ξ) (liftPull pull) (liftPull_hp hp)) fun ρ₂ => ?_
      rw [exprExtra_renameM E ξ l (pull ρ₂) ρ₂ (hp ρ₂), Expr.renameM_eval l (hp ρ₂),
        show (fun x => Xp (liftPull pull (.cons x ρ₂)) + exprExtra E (mk.renameM (liftRen ξ)) (.cons x ρ₂)) =
            (fun x => Xp (.cons x (pull ρ₂)) + exprExtra E mk (.cons x (pull ρ₂))) from
          funext fun x => congrArg (_ + ·)
            (exprExtra_renameM E (liftRen ξ) mk _ _ (liftRen_hρ (hp ρ₂) x))]
      exact hle (pull ρ₂)
  | foldM K l z f _ Mf _ _ hMf hle ihf =>
      intro _ ξ pull hp
      refine .foldM K (l.renameM ξ) (z.renameM ξ) _ _ (fun ρ₂ => Mf (pull ρ₂)) _
        (ihf (liftRen (liftRen ξ)) (liftPull (liftPull pull)) (liftPull_hp (liftPull_hp hp)))
        (fun ρ₂ k hk x hx acc ha => ?_) (fun ρ₂ => ?_)
      · rw [Expr.renameM_eval l (hp ρ₂)] at hx ha
        rw [Expr.renameM_eval z (hp ρ₂),
          show (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ₂))) =
              (fun x acc => wireEval f (.cons x (.cons acc (pull ρ₂)))) from
            funext fun x => funext fun acc =>
              wireEval_renameM (liftRen (liftRen ξ)) f _ _ (liftRen_hρ (liftRen_hρ (hp ρ₂) acc) x)] at ha
        exact hMf (pull ρ₂) k hk x hx acc ha
      · rw [exprExtra_renameM E ξ l (pull ρ₂) ρ₂ (hp ρ₂),
          exprExtra_renameM E ξ z (pull ρ₂) ρ₂ (hp ρ₂)]
        exact hle (pull ρ₂)

/-- Structural relation between a `defaultIdKey`-instantiated reduction `R_def` and an
`(idA, idB)`-instantiated reduction `R_id` over `atomicFig8Ops`. -/
inductive DynSinglePair {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} (idA idB : IdentityKey) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool →
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool → Type where
  | splitTail (σ : Ty (atomicSig ℓ Pt))
      (tail : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [.prod .unit (IdsT ℓ Pt), .unit] (.prod .unit σ))
      (hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [σ, Cd.Q] (.prod Cd.R σ))
      (fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [σ, .bool] .bool) :
      DynSinglePair idA idB
        ⟨σ, .bind (.ret (.pair .unit
            (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)
              (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)))) tail, hdl, fin⟩
        ⟨σ, .bind (.ret (.pair .unit
            (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
              (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)))) tail, hdl, fin⟩
  | dummyRet (hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        [.unit, Cd.Q] (.prod Cd.R .unit))
      (fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [.unit, .bool] .bool)
      (hhdl : hdl.cost ≤ 10) (hfin : fin.cost ≤ 10) :
      DynSinglePair idA idB ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩
        ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩

section SinglePairInstances

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

/-- `DynSinglePair` for `compileSmAtomic` (`challSim`, `privRedB`). -/
def dynSinglePair_compileSmAtomic (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (idA idB : IdentityKey) (R) :
    DynSinglePair (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam R)
      (compileSmAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam R) := by
  unfold compileSmAtomic Computational.Proofs.ReductionDsl.MacroLift.guardRed; split_ifs
  · exact .splitTail _ _ _ _
  · exact .dummyRet _ _ (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])

private def dynSinglePair_compileSmDFAtomic (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) (idA idB : IdentityKey) (R) :
    DynSinglePair (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt) (G := Fig8DFG Pt ℓ)
      (Cd := fig8SmCodecDF ℓ Pt) idA idB
      (compileSmDFAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam R)
      (compileSmDFAtomic ℓ Pt C Dh encPt encT (idsOf idA idB) lam R) := by
  unfold compileSmDFAtomic Computational.Proofs.ReductionDsl.MacroLift.guardRed; split_ifs
  · exact .splitTail _ _ _ _
  · exact .dummyRet _ _ (by simp [Comp.cost, Expr.cost, Expr.wkClosed])
      (by simp [Comp.cost, Expr.cost, Expr.wkClosed])

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.challSim`. -/
def dynSinglePair_challSim (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    DynSinglePair (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.challSim
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.challSim := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  split_ifs <;> rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq] <;>
    exact dynSinglePair_compileSmAtomic (ℓ := ℓ) C Dh encPt encT lam idA idB _

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.privRedB i`. -/
def dynSinglePair_privRedB (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q i : ℕ) :
    DynSinglePair (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.privRedB i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.privRedB i) := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    exact dynSinglePair_compileSmAtomic (ℓ := ℓ) C Dh encPt encT lam idA idB _
  · rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs
    · exact dynSinglePair_compileSmAtomic (ℓ := ℓ) C Dh encPt encT lam idA idB _
    · exact .dummyRet _ _ (by simp [Comp.cost, Expr.cost]) (by simp [Comp.cost, Expr.cost])

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.challSimDF`. -/
def dynSinglePair_challSimDF (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    DynSinglePair (W := Fig8DFG Pt ℓ) (I := fig8SmIfaceDF ℓ Pt) (G := Fig8DFG Pt ℓ)
      (Cd := fig8SmCodecDF ℓ Pt) idA idB
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).challSimDF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).challSimDF := by
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  split_ifs <;> rw [v1SessionRedsHaltedRaw_eq, v1SessionRedsHaltedRaw_eq] <;>
    exact dynSinglePair_compileSmDFAtomic (ℓ := ℓ) C Dh encPt encT lam idA idB _

end SinglePairInstances

/-- Automatic `hEchoEval` (`finish := .ret (.var (.succ .zero))`) for any `DynSinglePair`! -/
theorem DynSinglePair.echoEval {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id) (Z : OracleComp (unifSpec + G) Bool) :
    ({ σ := (dynFig8SingleRed R_def).σ, init := (dynFig8SingleRed R_def).init,
       handle := (dynFig8SingleRed R_def).handle, finish := .ret (.var (.succ .zero)) } :
      CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        G Cd (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z) ((idA, idB), ()) =
    ({ σ := R_id.σ, init := R_id.init, handle := R_id.handle,
       finish := .ret (.var (.succ .zero)) } :
      CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        G Cd .unit .unit .bool .bool).eval (fun _ => Z) () := by
  cases hp with
  | splitTail σ tail hdl _ =>
      let da := idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) defaultIdKey
      let ea := idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) idA
      let eb := idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) idB
      refine mkInitOnlyDynRed_eval (rIn := .unit) (aIn := .unit) (aOut := .bool) (out := .bool)
        ⟨σ, .bind (.ret (.pair .unit (.pair da da))) tail, hdl, .ret (.var (.succ .zero))⟩
        (dynPureAuxInit (.bind (.ret (.pair .unit (.pair da da))) tail))
        ⟨σ, .bind (.ret (.pair .unit (.pair ea eb))) tail, hdl, .ret (.var (.succ .zero))⟩
        rfl idA idB () ?_ rfl rfl (fun _ => Z)
      change (pure (((), (idA, idB)) : (Ty.prod .unit (IdsT ℓ Pt)).denote) >>= fun x =>
          pure (() : Ty.unit.denote) >>= fun y =>
            (tail.renameM (auxTailRen (c := dynInTy .unit))).eval
              (.cons y (.cons x (.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)))) =
        (pure (((), (ea.eval (.cons () .nil), eb.eval (.cons () .nil))) :
            (Ty.prod .unit (IdsT ℓ Pt)).denote) >>= fun x =>
          tail.eval (.cons x (.cons (t := .unit) () .nil)))
      rw [idKeyLitExpr_eval, idKeyLitExpr_eval, pure_bind, pure_bind, pure_bind]
      exact Comp.renameM_eval tail fun ⦃_⦄ v => by
        cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ w => nomatch w
  | dummyRet hdl _ _ _ =>
      refine mkInitOnlyDynRed_eval (rIn := .unit) (aIn := .unit) (aOut := .bool) (out := .bool)
        ⟨.unit, .ret (.pair .unit .unit), hdl, .ret (.var (.succ .zero))⟩
        (.bind (.ret (.snd .v0)) (.ret (.pair .unit .unit)))
        ⟨.unit, .ret (.pair .unit .unit), hdl, .ret (.var (.succ .zero))⟩
        rfl idA idB () (by simp [Comp.eval, Expr.eval, Expr.v0]) rfl rfl (fun _ => Z)

/-- Automatic `wOpSamp` query cap on `fig8ToSessOps K decT (dynFig8SingleRed R_def)`. -/
theorem DynSinglePair.wOpSamp_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id) {qF c : ℕ}
    (hCostId : R_id.totalCost qF ≤ c) (_hMin : 10 * qF + 20 ≤ c) :
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (fig8ToSessOps K decT (dynFig8SingleRed R_def))).totalQueries
        (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
        (fun _ => 0) qF ≤ c := by
  have hBound : ∀ {rIn : Ty (atomicSig ℓ Pt)}
      (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        G Cd rIn .unit .bool .bool),
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (fig8ToSessOps K decT R₀)).totalQueries
          (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
          (fun _ => 0) qF ≤ R₀.totalCost qF := fun R₀ => by
    have h1 := liftRed_totalQueries_wOpSamp_le_totalCost (I := withAtomicSmp I)
      (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W) (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (stbl := ptStbl ℓ Pt W I) (fun o ho => atomicSessionOps_tabled_cost_pos o ho)
      (by rintro (_ | _ | (_ | _ | _ | _)) hs
          · exact nomatch hs
          · exact nomatch hs
          · exact nomatch hs
          · exact nomatch hs
          · exact nomatch hs
          · simp [ReductionDsl.AtomicUnifBase.cost])
      (fig8ToSessOps K decT R₀) qF
    rwa [fig8ToSessOps_totalCost] at h1
  cases hp with
  | splitTail σ tail hdl fin =>
      refine (hBound _).trans ?_
      have hDynInit : (dynFig8SingleRed
          ⟨σ, .bind (.ret (.pair .unit
            (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)
              (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)))) tail, hdl, fin⟩).init =
          .bind (.ret (.pair .unit (.fst .v0)))
            (.bind (.ret .unit) (tail.renameM (auxTailRen (c := dynInTy .unit)))) := rfl
      have hca := idKeyLitExpr_cost ℓ Pt C Dh encPt encT lam (Γ := [.unit]) idA
      have hcb := idKeyLitExpr_cost ℓ Pt C Dh encPt encT lam (Γ := [.unit]) idB
      simp only [CostedReduction.totalCost] at hCostId ⊢; rw [hDynInit]
      simp only [dynFig8SingleRed, mkInitOnlyDynRed, Comp.cost, Expr.cost, Expr.v0,
        Comp.renameM_cost, hca, hcb] at hCostId ⊢; omega
  | dummyRet hdl fin _ _ =>
      let R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
        G Cd .unit .unit .bool .bool := ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩
      have hEq : (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (fig8ToSessOps K decT (dynFig8SingleRed R₀))).totalQueries
            (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) (fun _ => 0) qF =
        (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (fig8ToSessOps K decT R₀)).totalQueries
            (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
              (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) (fun _ => 0) qF := rfl
      exact hEq ▸ (hBound R₀).trans hCostId

@[expose] def sessIdKeyLitExpr (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (idK : IdentityKey) :
    Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) [.unit] IdKey :=
  inlOpsE (inlOpsE (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) idK))

theorem sessIdKeyLitExpr_cost (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (idK : IdentityKey) :
    (sessIdKeyLitExpr ℓ (Pt := Pt) C K Dh encPt encT decT lam idK).cost = 98 := by
  dsimp only [sessIdKeyLitExpr]; rw [inlOpsE_cost, inlOpsE_cost, idKeyLitExpr_cost]

theorem sessIdKeyLitExpr_eval (ℓ : ℕ) {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (idK : IdentityKey) (ρ : Env [.unit]) :
    (sessIdKeyLitExpr ℓ (Pt := Pt) C K Dh encPt encT decT lam idK).eval ρ = idK := by
  dsimp only [sessIdKeyLitExpr]; rw [inlOpsE_eval, inlOpsE_eval, idKeyLitExpr_eval]

theorem reSampR_fig8_hdl_fin_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {σ : Ty (atomicSig ℓ Pt)}
    (c_init₁ : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [dynInTy .unit] (.prod .unit σ))
    (c_init₂ : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [.unit] (.prod .unit σ))
    (hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [σ, Cd.Q] (.prod Cd.R σ))
    (fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [σ, .bool] .bool) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (⟨σ, c_init₁, hdl, fin⟩ :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          G Cd (dynInTy .unit) .unit .bool .bool)))).handle =
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (⟨σ, c_init₂, hdl, fin⟩ :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          G Cd .unit .unit .bool .bool)))).handle ∧
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (⟨σ, c_init₁, hdl, fin⟩ :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          G Cd (dynInTy .unit) .unit .bool .bool)))).finish =
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (⟨σ, c_init₂, hdl, fin⟩ :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          G Cd .unit .unit .bool .bool)))).finish := ⟨rfl, rfl⟩

theorem dynPureAuxInit_lifted_cost_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id) {cap : ℕ} (hCap : 8 ≤ cap)
    (hCost :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_id))
      R_re.init.cost ≤ cap ∧ R_re.handle.cost ≤ cap ∧ R_re.finish.cost ≤ cap) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    R_dyn_re.init.cost ≤ cap ∧ R_dyn_re.handle.cost ≤ cap ∧ R_dyn_re.finish.cost ≤ cap := by
  intro f R_dyn_re
  cases hp with
  | splitTail σ tail hdl fin =>
      let c_dyn : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          [dynInTy .unit] (.prod .unit σ) :=
        .bind (.ret (.pair .unit (.fst .v0)))
          (.bind (.ret .unit) (tail.renameM (auxTailRen (c := dynInTy .unit))))
      let c_id : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [.unit] (.prod .unit σ) :=
        .bind (.ret (.pair .unit (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
          (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)))) tail
      have hHF := reSampR_fig8_hdl_fin_eq hw0 C K Dh encPt encT decT lam I (G := G) (Cd := Cd)
        c_dyn c_id hdl fin
      refine ⟨?_, ?_, ?_⟩
      · let tail_re := Computational.Proofs.WordRAM.Session.LiftReC.liftReC C K Dh encPt encT decT lam I hw0 tail
        have hIdInit : (Comp.bind (.ret (.pair .unit
              (.pair (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idA)
                (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idB)))) tail_re).cost ≤ cap := hCost.1
        change (Comp.bind (.ret (.pair .unit (.fst .v0))) (.bind (.ret .unit)
          (Computational.Proofs.WordRAM.Session.LiftReC.liftReC C K Dh encPt encT decT lam I hw0
            (tail.renameM (auxTailRen (c := dynInTy .unit)))))).cost ≤ cap
        rw [Computational.Proofs.WordRAM.Session.LiftReC.liftReC_renameM C K Dh encPt encT decT lam I hw0]
        have hca := sessIdKeyLitExpr_cost ℓ (Pt := Pt) C K Dh encPt encT decT lam idA
        have hcb := sessIdKeyLitExpr_cost ℓ (Pt := Pt) C K Dh encPt encT decT lam idB
        dsimp only [tail_re] at hIdInit
        simp only [Comp.cost, Expr.cost, Expr.v0, Comp.renameM_cost, hca, hcb] at hIdInit ⊢; omega
      · change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
            (fig8ToSessOps K decT (⟨σ, c_dyn, hdl, fin⟩ :
              CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
                G Cd (dynInTy .unit) .unit .bool .bool)))).handle.cost ≤ cap
        rw [hHF.1]; exact hCost.2.1
      · change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
            (fig8ToSessOps K decT (⟨σ, c_dyn, hdl, fin⟩ :
              CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
                G Cd (dynInTy .unit) .unit .bool .bool)))).finish.cost ≤ cap
        rw [hHF.2]; exact hCost.2.2
  | dummyRet hdl fin _ _ =>
      let c_dyn : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          [dynInTy .unit] (.prod .unit .unit) := .bind (.ret (.snd .v0)) (.ret (.pair .unit .unit))
      let c_id : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [.unit] (.prod .unit .unit) :=
        .ret (.pair .unit .unit)
      have hHF := reSampR_fig8_hdl_fin_eq hw0 C K Dh encPt encT decT lam I (G := G) (Cd := Cd)
        c_dyn c_id hdl fin
      refine ⟨?_, ?_, ?_⟩
      · change (Comp.bind (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
          (.ret (.snd .v0)) (.ret (.pair .unit .unit))).cost ≤ cap
        simp only [Comp.cost, Expr.cost, Expr.v0]; omega
      · change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
            (fig8ToSessOps K decT (⟨.unit, c_dyn, hdl, fin⟩ :
              CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
                G Cd (dynInTy .unit) .unit .bool .bool)))).handle.cost ≤ cap
        rw [hHF.1]; exact hCost.2.1
      · change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
            (fig8ToSessOps K decT (⟨.unit, c_dyn, hdl, fin⟩ :
              CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
                G Cd (dynInTy .unit) .unit .bool .bool)))).finish.cost ≤ cap
        rw [hHF.2]; exact hCost.2.2

theorem compNodes_dynPureAuxInit_le {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O I [.unit] t) :
    compNodes (dynPureAuxInit c) ≤ compNodes c + 9 := by
  have hERen : ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t'}
      (e : Expr O Γ t'), exprNodes (e.renameM ξ) = exprNodes e := by
    intro Γ Δ ξ t' e; induction e generalizing Δ <;> simp only [Expr.renameM, exprNodes, *]
  have hRen : ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t'}
      (cm : Comp O I Γ t'), compNodes (cm.renameM ξ) = compNodes cm := by
    intro Γ Δ ξ t' cm
    induction cm generalizing Δ <;> (dsimp only [Comp.renameM, compNodes]; repeat rw [hERen]) <;>
      simp only [*]
  cases c with
  | bind c₁ tail =>
    cases c₁ with
    | ret e₁ =>
      dsimp only [dynPureAuxInit]; unfold dynPureAuxBind
      split <;> (simp only [compNodes, exprNodes, Expr.v0, hRen]; omega)
    | _ => simp only [dynPureAuxInit, compNodes, exprNodes, Expr.v0, hRen]; omega
  | _ => simp only [dynPureAuxInit, compNodes, exprNodes, Expr.v0, hRen]; omega

theorem compXB_inv_bind {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S)} {a b : Ty S} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    {X : Env Γ → ℕ} (h : CompXB A E EC (.bind c k) X) :
    ∃ (X₁ : Env Γ → ℕ) (X₂ : Env (a :: Γ) → ℕ), CompXB A E EC k X₂ ∧
      ∀ ρ, X₁ ρ ≤ X ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), X₁ ρ + X₂ (.cons x ρ) ≤ X ρ := by
  cases h with | bind _ _ X₁ X₂ _ _ hk hle => exact ⟨X₁, X₂, hk, hle⟩

@[expose] def auxPull {S : Sig} {a b c : Ty S} (ρ : Env [b, a, c]) : Env [a, b] :=
  .cons (ρ.get (.succ .zero)) (.cons (ρ.get .zero) .nil)

theorem auxPull_get {ℓ : ℕ} {Pt : Type} {a b c : Ty (atomicSig ℓ Pt)} (ρ : Env [b, a, c])
    ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var [a, b] u) :
    ρ.get (auxTailRen (c := c) v) = (auxPull ρ).get v := by
  cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ w => nomatch w

theorem dynDummyRet_init_transfer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (idA idB : IdentityKey)
    (hdl : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      [.unit, Cd.Q] (.prod Cd.R .unit))
    (fin : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) [.unit, .bool] .bool)
    (xI : ℕ) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool := ⟨.unit, .ret (.pair .unit .unit), hdl, fin⟩
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R₀)))
    let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∃ hσ : (dynFig8SingleRed R₀).σ = R₀.σ,
      (dynFig8SingleRed R₀).handle = hσ ▸ R₀.handle ∧
      (dynFig8SingleRed R₀).finish = hσ ▸ R₀.finish ∧
      HEq (wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil))
        (wireEval R_id_re.init (.cons () .nil)) ∧
      compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.init (.cons ((idA, idB), ()) .nil) ∧
      (∃ X', CompXB Ans E_sess EC_re R_dyn_re.init X' ∧ X' (.cons ((idA, idB), ()) .nil) ≤ xI) := by
  intro f E_sess EC_re R₀ R_dyn_re R_id_re
  let c_dyn_re : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      [dynInTy .unit] (.prod .unit .unit) := .bind (.ret (.snd .v0)) (.ret (.pair .unit .unit))
  refine ⟨rfl, rfl, rfl, heq_of_eq (by
      change wireEval c_dyn_re (.cons ((idA, idB), ()) .nil) =
        wireEval (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
          (Γ := [.unit]) (.ret (.pair .unit .unit)) (.cons () .nil)
      simp [c_dyn_re, wireEval, Expr.eval, Expr.v0]),
    by change compFitsW w (aEnc ℓ Pt) Ans c_dyn_re (.cons ((idA, idB), ()) .nil)
       exact ⟨trivial, fun | (), _ => ⟨trivial, trivial, trivial⟩⟩,
    by change ∃ X', CompXB Ans E_sess EC_re c_dyn_re X' ∧ X' (.cons ((idA, idB), ()) .nil) ≤ xI
       exact ⟨fun _ => 0, .bind _ _ (fun _ => 0) (fun _ => 0) (fun _ => 0)
         (.ret (.snd .v0) _ fun _ => le_rfl) (.ret (.pair .unit .unit) _ fun _ => le_rfl)
         (fun _ => ⟨le_rfl, fun _ _ => le_rfl⟩), Nat.zero_le xI⟩⟩

theorem dynSinglePair_init_transfer {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (hw64 : 64 ≤ w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)} {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id) {xI : ℕ}
    (hFitsId :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_id))
      compFitsW w (aEnc ℓ Pt) Ans R_id_re.init (.cons () .nil))
    (hXId :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_id))
      ∃ X, CompXB Ans E_sess EC_re R_id_re.init X ∧ X (.cons () .nil) ≤ xI) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_dyn_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R_id))
    ∃ hσ : (dynFig8SingleRed R_def).σ = R_id.σ,
      (dynFig8SingleRed R_def).handle = hσ ▸ R_id.handle ∧
      (dynFig8SingleRed R_def).finish = hσ ▸ R_id.finish ∧
      HEq (wireEval R_dyn_re.init (.cons ((idA, idB), ()) .nil))
        (wireEval R_id_re.init (.cons () .nil)) ∧
      compFitsW w (aEnc ℓ Pt) Ans R_dyn_re.init (.cons ((idA, idB), ()) .nil) ∧
      (∃ X', CompXB Ans E_sess EC_re R_dyn_re.init X' ∧ X' (.cons ((idA, idB), ()) .nil) ≤ xI) := by
  cases hp with
  | dummyRet hdl fin _ _ => exact dynDummyRet_init_transfer hw0 idA idB hdl fin xI
  | splitTail σ tail hdl fin =>
      intro f E_sess EC_re R_dyn_re R_id_re
      let tail_re := Computational.Proofs.WordRAM.Session.LiftReC.liftReC C K Dh encPt encT decT lam I hw0 tail
      have hRenEq := Computational.Proofs.WordRAM.Session.LiftReC.liftReC_renameM
        C K Dh encPt encT decT lam I hw0 (auxTailRen (c := dynInTy .unit)) tail
      let c_id_re : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) [.unit] (.prod .unit σ) :=
        .bind (.ret (.pair .unit (.pair (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idA)
          (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idB)))) tail_re
      let c_dyn_re : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
          [dynInTy .unit] (.prod .unit σ) :=
        .bind (.ret (.pair .unit (.fst .v0)))
          (.bind (.ret .unit) (tail_re.renameM (auxTailRen (c := dynInTy .unit))))
      have hcDynEq : R_dyn_re.init = c_dyn_re :=
        congrArg (fun k => Comp.bind (.ret (.pair .unit (.fst .v0))) (.bind (.ret .unit) k)) hRenEq
      have hcIdEq : R_id_re.init = c_id_re := rfl
      have heA := sessIdKeyLitExpr_eval ℓ (Pt := Pt) C K Dh encPt encT decT lam idA (.cons () .nil)
      have heB := sessIdKeyLitExpr_eval ℓ (Pt := Pt) C K Dh encPt encT decT lam idB (.cons () .nil)
      have hMem : (((), (idA, idB)) : (Ty.prod .unit (IdsT ℓ Pt)).denote) ∈
          gsupp _ Ans (wireEval (.ret (.pair .unit
            (.pair (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idA)
              (sessIdKeyLitExpr ℓ C K Dh encPt encT decT lam idB)))) (.cons () .nil)) := by
        simp [wireEval, Expr.eval, heA, heB, gsupp]
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
      · apply heq_of_eq; rw [hcDynEq, hcIdEq]
        simp only [c_dyn_re, c_id_re, wireEval, Expr.eval, Expr.v0, heA, heB, pure_bind]
        exact wireEval_renameM (auxTailRen (c := dynInTy .unit)) tail_re
          (.cons ((), (idA, idB)) (.cons () .nil))
          (.cons () (.cons ((), (idA, idB)) (.cons ((idA, idB), ()) .nil))) (auxPull_get _)
      · have hFitsId' : compFitsW w (aEnc ℓ Pt) Ans c_id_re (.cons () .nil) := hcIdEq ▸ hFitsId
        rw [hcDynEq]; refine ⟨⟨trivial, trivial⟩, fun x hx => ?_⟩
        have hxEq : x = ((), (idA, idB)) := by simpa [wireEval, Expr.eval, Expr.v0, gsupp] using hx
        subst hxEq
        refine ⟨⟨trivial, valFitsW_idsT (by omega) idA idB⟩, trivial, fun | (), _ => ⟨trivial, ?_⟩⟩
        exact compFitsW_renameM w (aEnc ℓ Pt) Ans (auxTailRen (c := dynInTy .unit)) tail_re
          (.cons ((), (idA, idB)) (.cons () .nil))
          (.cons () (.cons ((), (idA, idB)) (.cons ((idA, idB), ()) .nil)))
          (auxPull_get _) (hFitsId'.2 _ hMem).2
      · obtain ⟨X, hX0, hb⟩ := hXId
        obtain ⟨X₁, X₂, hk, hle⟩ := compXB_inv_bind (hcIdEq ▸ hX0)
        have hSumLe : X₁ (.cons () .nil) + X₂ (.cons ((), (idA, idB)) (.cons () .nil)) ≤ xI :=
          ((hle (.cons () .nil)).2 _ hMem).trans hb
        have hcInner : CompXB Ans E_sess EC_re
            (.bind (.ret .unit) (tail_re.renameM (auxTailRen (c := dynInTy .unit))))
            (fun ρ => X₂ (.cons (ρ.get .zero) (.cons () .nil))) :=
          .bind _ _ (fun _ => 0) _ _ (.ret .unit _ fun _ => le_rfl)
            (compXB_renameM Ans E_sess EC_re hk (auxTailRen (c := dynInTy .unit)) auxPull auxPull_get)
            fun _ => ⟨Nat.zero_le _, fun | (), _ => Nat.zero_add _ ▸ le_rfl⟩
        rw [hcDynEq]
        exact ⟨fun ρ => X₂ (.cons ((), (ρ.get .zero).1) (.cons () .nil)),
          .bind _ _ (fun _ => 0) _ _ (.ret (.pair .unit (.fst .v0)) _ fun _ => le_rfl) hcInner
            (fun ρ => ⟨Nat.zero_le _, fun x hx => by
              have hxEq : x = ((), (ρ.get .zero).1) := by
                simpa [wireEval, Expr.eval, Expr.v0, gsupp] using hx
              subst hxEq; exact Nat.zero_add _ ▸ le_rfl⟩),
          by change X₂ (.cons ((), (idA, idB)) (.cons () .nil)) ≤ xI; omega⟩

/-- Universal `DynSessAdvSimHolesAt` constructor from `RedHolesRB 35` at `sessOpAnsCap ℓ`. -/
theorem dynSessAdvSimHolesAt_of_redHolesRB_opCap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    {WFit : ∀ t : W.Domain, W.Range t → Prop} (hI : WireBij W I) (g : GameWireCodec G)
    (dIn x : rIn.denote) {w qF : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I) (hpB : p.B = 35)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn .unit .bool .bool)
    (Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Q_in : G.Domain → Prop) (InvN : ℕ → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach : ℕ → R.σ.denote → Prop)
    (hRB :
      let hw0 : 0 < w := by omega
      let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      @RedHolesRB _ _ _ _ (reSampI J f) _ _ _ _ _ _ _
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).domCodec
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI).pairCodec
        p.B w RAMMacros.none (aEnc ℓ Pt) Ans Q_in p.E (reSampEC f p.EC)
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) p.rc
        ((advWire ℓ Pt W g dIn ()).withBridge (wireBridgeT (reSampI J f))) InvN Reach x qF)
    (hPrimA : ∀ g' x' y o,
      sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (I := I) g' = some o →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (sessOpAnsCap ℓ o) g' x' y → Ans g' x' y)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (hAdv : ∀ X, AdvOK X → IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X) :
    DynSessAdvSimHolesAt WFit hI g dIn x w qF AdvOK p R where
  hw0 := by omega
  hB28 := by omega
  hw := by omega
  holes := by
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let B := sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI
    let hw0 : 0 < w := by omega
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    have hApply : ∀ g' x' {P_ans : (J.cod g').denote → Prop}
        {F : (i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain) →
          (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → Prop},
        (∀ u : (sessPrimSpec ℓ Pt + W).Range (B.toQ g' x'),
          F (.inr (B.toQ g' x')) u → P_ans (B.ansBack g' x' u)) →
        ∀ u : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range (J.enc g' x'),
          F (J.enc g' x') u → P_ans (J.dec g' x' u) := by
      intro g' x' P_ans F h; have hi := B.enc_eq g' x'; have hdec := B.dec_heq g' x'
      revert hdec; generalize J.dec g' x' = dec; revert dec
      generalize J.enc g' x' = i at hi ⊢; subst hi; intro dec hdec; rw [eq_of_heq hdec]; exact h
    have hInlPrim : ∀ g₁ x', ∃ pq : SessionPrim.SessPrimQuery ℓ Pt, B.toQ (.inl g₁) x' = .inl pq ∧
        sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := I) (.inl g₁) = some pq.1 := fun g₁ _ => by
      rcases g₁ with ⟨((((_ | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _), h⟩
      · exact nomatch h
      all_goals exact ⟨_, rfl, rfl⟩
    have hSmpPrim : ∀ g₂ x', B.toQ (.inr (.inl g₂)) x' = .inl ⟨.samplePt, ()⟩ ∧
        sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := I) (.inr (.inl g₂)) = some .samplePt := fun g₂ _ => by
      rcases g₂ with ⟨(_ | _ | (_ | _ | _ | _)), h⟩
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact ⟨rfl, rfl⟩
    have hPrimCap : ∀ g' x' (pq : SessionPrim.SessPrimQuery ℓ Pt),
        B.toQ g' x' = .inl pq →
        sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := I) g' = some pq.1 →
        ∀ (F : (i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain) →
            (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → Prop),
        (∀ v : (sessPrimSpec ℓ Pt).Range pq, F (.inr (.inl pq)) v →
          (Computational.Proofs.WordRAM.Session.Fig8ExtCode.primAddAnsBits (W := W)
            (.inl pq : (sessPrimSpec ℓ Pt + W).Domain) v).length ≤ sessOpAnsCap ℓ pq.1) →
        ∀ u : (sessPrimSpec ℓ Pt + W).Range (B.toQ g' x'),
          F (.inr (B.toQ g' x')) u → Ans g' x' (B.ansBack g' x' u) := by
      intro g' x' pq hpq hop F hF u hu; refine hPrimA g' x' _ pq.1 hop ?_
      change (Computational.Proofs.WordRAM.Session.Fig8ExtCode.primAddAnsBits (W := W)
        (B.toQ g' x') (B.ansFwd g' x' (B.ansBack g' x' u))).length ≤ sessOpAnsCap ℓ pq.1
      rw [B.fwd_back g' x' u]; revert u hu
      change ∀ u : (sessPrimSpec ℓ Pt + W).Range (B.toQ g' x'), F (.inr (B.toQ g' x')) u →
        (Computational.Proofs.WordRAM.Session.Fig8ExtCode.primAddAnsBits (W := W)
          (B.toQ g' x') u).length ≤ sessOpAnsCap ℓ pq.1
      rw [hpq]; exact hF
    have hSimBound : ∀ (pq : SessionPrim.SessPrimQuery ℓ Pt) (v : (sessPrimSpec ℓ Pt).Range pq),
        v ∈ support (P.simAdv W (.inr (.inl pq))) →
        (Computational.Proofs.WordRAM.Session.Fig8ExtCode.primAddAnsBits (W := W)
          (.inl pq : (sessPrimSpec ℓ Pt + W).Domain) v).length ≤ sessOpAnsCap ℓ pq.1 := by
      intro pq v hv
      change v ∈ support (liftM (SessionPrim.sessPrimImpl ℓ Pt C K Dh encPt encT decT lam pq) :
        OracleComp (unifSpec + W) _) at hv
      rw [← liftComp_eq_liftM, support_liftComp] at hv
      exact Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessPrimImpl_ans_bits_le_opCap
        ℓ Pt hPt C K Dh encPt encT decT lam pq v hv
    refine ⟨aEnc ℓ Pt, Ans, Q_in, fun _ _ => True, InvN, Reach, hRB,
      Computational.Proofs.WordRAM.Session.SessLiftSOK.compQFit_true (I := reSampI J f) Ans R_re.init _,
      fun _ _ _ _ _ _ =>
        Computational.Proofs.WordRAM.Session.SessLiftSOK.compQFit_true (I := reSampI J f) Ans R_re.handle _,
      fun _ _ _ _ _ =>
        Computational.Proofs.WordRAM.Session.SessLiftSOK.compQFit_true (I := reSampI J f) Ans R_re.finish _,
      ?_, ?_, ?_, fun g₀ x' _ y hy => hChWFit g₀ x' y hy, hAdv⟩
    · intro g' x' _
      refine hApply g' x' (F := fun i u => u = advDflt ℓ Pt W i) (fun u hu => ?_) _ rfl
      rcases g' with g₁ | (g₂ | g₀)
      · obtain ⟨pq, hpq, hop⟩ := hInlPrim g₁ x'
        exact hPrimCap _ x' pq hpq hop (fun i u => u = advDflt ℓ Pt W i) (fun v hv => by
          subst hv; exact Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessPrimDefault_ans_bits_le_opCap
            ℓ Pt hPt pq.1) u hu
      · obtain ⟨hpq, hop⟩ := hSmpPrim g₂ x'
        exact hPrimCap _ x' ⟨.samplePt, ()⟩ hpq hop (fun i u => u = advDflt ℓ Pt W i) (fun v hv => by
          subst hv; exact (hPt default).trans (by dsimp only [sessOpAnsCap]; decide)) u hu
      · subst hu; exact hChDflt g₀ x'
    · intro g₁ x' _ u hu
      refine hApply (.inl g₁) x' (F := fun i v => v ∈ support (P.simAdv W i)) (fun v hv => ?_) u hu
      obtain ⟨pq, hpq, hop⟩ := hInlPrim g₁ x'
      exact hPrimCap _ x' pq hpq hop (fun i v => v ∈ support (P.simAdv W i)) (hSimBound pq) v hv
    · intro g₂ x' _ u hu
      refine hApply (.inr (.inl g₂)) x' (F := fun i v => v ∈ support (P.simAdv W i))
        (fun v hv => ?_) u hu
      obtain ⟨hpq, hop⟩ := hSmpPrim g₂ x'
      exact hPrimCap _ x' ⟨.samplePt, ()⟩ hpq hop (fun i v => v ∈ support (P.simAdv W i))
        (hSimBound ⟨.samplePt, ()⟩) v hv

theorem dynFig8SrcNodes_fits32 : 32 * (32 * (fig8SrcNodes + 9)) + 4 ≤ 2 ^ 36 := by
  simp only [fig8SrcNodes]; norm_num

section ZeroWalkFlipsCore

variable {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

section SimHolesCore

variable {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
  {Cd : GameCodec (atomicSig ℓ Pt) W} {FB HB dst xI xS xF Δ qFuel : ℕ}
  (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  {chalAns : ∀ g₀ : I.Tag, (I.dom g₀).denote → (I.cod g₀).denote → Prop}
  {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
include hPtF

local notation "SBI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "fn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)
local notation "JRe" => reSampI SBI fn
local notation "BRW" => sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) hI
local notation "APred" => sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) hI (sessOpAnsCap ℓ) chalAns
local notation "ESess" => sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
local notation "ECRe" => reSampEC fn (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)
local notation "LiftF8" R:max =>
  reSampR fn (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R))

/-- Unified zero-walk `Fig8SimPkg` / `DFSimPkg` → `DynSessAdvSimHolesAt` assembly on `dynFig8SingleRed`. -/
private theorem dynSimPkg_to_simHoles_core
    {Q_in : W.Domain → Prop} {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (AdvOK : OracleComp (unifSpec + W) Bool → Prop) (idA idB : IdentityKey)
    (R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      W Cd .unit .unit .bool .bool)
    (hpPair : DynSinglePair idA idB R_def R_id) (cc : CodecCode (atomicSig ℓ Pt))
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I) (hpB : p.B = 35) (hpE : p.E = ESess)
    (hpEC : p.EC = sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)
    (hprc : p.rc = nativeRC ESess ECRe (LiftF8 (dynFig8SingleRed R_def)) cc FB HB dst xI xS xF)
    (hccUnit : cc.des (dynInTy .unit) =
      Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
        (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin) (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ∧
      cc.desLen (dynInTy .unit) =
        Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesLen
          (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin) (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩)
    (hccBool : cc.des .bool =
      Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
        (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin) .bool trivial ∧
      cc.desLen .bool =
        Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesLen
          (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin) .bool trivial)
    (hccSerUnit : cc.ser .unit = fig8SmSer (ℓ := ℓ) (Pt := Pt) w .unit ∧
      cc.serLen .unit =
        Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w .unit)
    (hccSerBool : cc.ser .bool = fig8SmSer (ℓ := ℓ) (Pt := Pt) w .bool ∧
      cc.serLen .bool =
        Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w .bool)
    (Reach : ℕ → R_id.σ.denote → Prop)
    (hFitsInit : compFitsW (I := JRe) w (aEnc ℓ Pt) APred (LiftF8 R_id).init (.cons () .nil))
    (hXInit : ∃ X, CompXB (I := JRe) APred ESess ECRe (LiftF8 R_id).init X ∧ X (.cons () .nil) ≤ xI)
    (hXStep : ∃ XS, CompXB (I := JRe) APred ESess ECRe (LiftF8 R_id).handle XS ∧
        ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s → XS (.cons s (.cons (Cd.qenc t) .nil)) ≤ xS)
    (hXFin : ∃ XF, CompXB (I := JRe) APred ESess ECRe (LiftF8 R_id).finish XF ∧
        ∀ k s b, k ≤ qFuel → Reach k s → XF (.cons s (.cons b .nil)) ≤ xF)
    (hFitsStep : ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s →
        compFitsW (I := JRe) w (aEnc ℓ Pt) APred (LiftF8 R_id).handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hFitsFin : ∀ k s b, k ≤ qFuel → Reach k s →
        compFitsW (I := JRe) w (aEnc ℓ Pt) APred (LiftF8 R_id).finish (.cons s (.cons b .nil)))
    (hReachInit : ∀ v ∈ gsupp JRe APred (wireEval (LiftF8 R_id).init (.cons () .nil)), Reach qFuel v.2)
    (hReachStep : ∀ k s, k < qFuel → Reach (k + 1) s → ∀ t, Q_in t →
        ∀ v ∈ gsupp JRe APred (wireEval (LiftF8 R_id).handle (.cons s (.cons (Cd.qenc t) .nil))), Reach k v.2)
    (hGen : @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ JRe _ _ _ _ _ _ _
        (BRW).domCodec (BRW).pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) APred ESess ECRe
        (LiftF8 (dynFig8SingleRed R_def)))
    (htD_ge : w + 2 ^ 19 ≤ cc.tD) (htS_min : 142 ≤ cc.tS)
    (hLay : LayoutOK FB HB dst (compReq ESess ECRe (LiftF8 (dynFig8SingleRed R_def)).init) ∧
      LayoutOK FB HB dst (compReq ESess ECRe (LiftF8 (dynFig8SingleRed R_def)).handle) ∧
      LayoutOK FB HB dst (compReq ESess ECRe (LiftF8 (dynFig8SingleRed R_def)).finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + cc.tS))
    (hΔ : cc.tD + (35 * (LiftF8 (dynFig8SingleRed R_def)).init.cost + xI) ≤ Δ ∧
      cc.tD + (35 * (LiftF8 (dynFig8SingleRed R_def)).handle.cost + xS) ≤ Δ ∧
      cc.tD + (35 * (LiftF8 (dynFig8SingleRed R_def)).finish.cost + xF) ≤ Δ)
    (hDesStep :
      let R_re := LiftF8 (dynFig8SingleRed R_def)
      let ws := (advWire ℓ Pt W (gameOf W) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT JRe)
      ∃ P_in : List Bool → Cd.Q.denote → Prop,
        @DesOK _ _ (wireSpec JRe) (BRW).domCodec (BRW).pairCodec w RAMMacros.none (aEnc ℓ Pt)
          (compilePhase w ESess ECRe (nativeRC ESess ECRe R_re cc FB HB dst xI xS xF).step
            R_re.handle) 0 (cc.desLen Cd.Q) HB cc.tD Cd.Q P_in ∧
        ∀ t, Q_in t → P_in (ws.game.encQ t) (Cd.qenc t) ∧ InOK w HB (ws.game.encQ t))
    (hSerStep :
      let R_re := LiftF8 (dynFig8SingleRed R_def)
      let ws := (advWire ℓ Pt W (gameOf W) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT JRe)
      ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s →
        (∃ XS, CompXB (I := JRe) APred ESess ECRe R_re.handle XS) →
        ∃ (P_r : Cd.R.denote → Prop) (P_out : List Bool → Cd.R.denote → Prop),
          (∀ v ∈ gsupp JRe APred (wireEval (LiftF8 R_id).handle (.cons s (.cons (Cd.qenc t) .nil))), P_r v.1) ∧
          @SerNatOKP _ _ (wireSpec JRe) (BRW).domCodec (BRW).pairCodec w RAMMacros.none (aEnc ℓ Pt)
            (compilePhase w ESess ECRe (nativeRC ESess ECRe R_re cc FB HB dst xI xS xF).step R_re.handle)
            (cc.desLen Cd.Q + 5 + compLen ESess ECRe R_re.handle + 7 + 2) (cc.serLen Cd.R) HB
            (Hmax HB Δ qFuel) cc.tS Cd.R P_r
            (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem Cd.Q (Cd.qenc t)
              (c.data.mem (FB + 1))) P_out ∧
          ∀ bs (v : Cd.R.denote × R_id.σ.denote),
            v ∈ gsupp JRe APred (wireEval (LiftF8 R_id).handle (.cons s (.cons (Cd.qenc t) .nil))) →
            P_out bs v.1 → ws.game.decR t bs = Cd.rdec t v.1)
    (hChDflt : ∀ g₀ x', chalAns g₀ x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → chalAns g₀ x' (hI.ansBack g₀ x' y))
    (hAdv : ∀ X, AdvOK X → IsQueryBoundP X (fun q => q.isRight = true) qFuel ∧ AllGameQueries Q_in X) :
    DynSessAdvSimHolesAt WFit hI (gameOf W) ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ())
      w qFuel AdvOK p (fig8ToSessOps K decT (dynFig8SingleRed R_def)) := by
  let hw0 := pos_of_ramWordWindow hWin
  let J := SBI; let f := fn; let J_re := JRe; let BR := BRW
  let _ := BR.domCodec; let _ := BR.pairCodec
  let E_sess := ESess; let EC_re := ECRe
  let R_dyn := dynFig8SingleRed R_def
  let R_re := LiftF8 R_dyn
  let Ans := APred
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  obtain ⟨hσ, hHdl, hFin, hWireInit, hFitsInitD, XI, hXI, hbI⟩ :=
    dynSinglePair_init_transfer hw0 hWin.1 (K := K) (decT := decT) (Ans := Ans) (qc := qc)
      hpPair hFitsInit hXInit
  rcases R_id with ⟨σ_id, init_id, hdl_id, fin_id⟩; dsimp only at hσ hHdl hFin; cases hσ
  dsimp only at hHdl hFin hWireInit
  have hWireInit' : wireEval R_re.init (.cons ((idA, idB), ()) .nil) =
      wireEval (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).init (.cons () .nil) :=
    eq_of_heq hWireInit
  have hHdlRe : R_re.handle =
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).handle := by
    change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R_dyn))).handle = _
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]; rw [hHdl]
  have hFinRe : R_re.finish =
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).finish := by
    change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R_dyn))).finish = _
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps,
      Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]; rw [hFin]
  obtain ⟨XS, hXS0, hbS⟩ := hXStep; obtain ⟨XF, hXF0, hbF⟩ := hXFin
  have hXS : CompXB (I := J_re) Ans E_sess EC_re R_re.handle XS := by rwa [hHdlRe]
  have hXF : CompXB (I := J_re) Ans E_sess EC_re R_re.finish XF := by rwa [hFinRe]
  obtain ⟨hLayI, hLayS, hLayF, hHBq⟩ := hLay; obtain ⟨hΔI, hΔS, hΔF⟩ := hΔ
  have hNat : @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_sess EC_re R_re cc FB HB dst xI xS xF Δ
      ((advWire ℓ Pt W (gameOf W) ((defaultIdKey, defaultIdKey), ()) ()).withBridge
        (wireBridgeT J_re)) Reach ((idA, idB), ()) qFuel := by
    refine
      { hw0 := hw0
        extOK := sessInlineExtCode_extOKOn_false
          (Computational.Proofs.WordRAM.Compile.CompMFTable.compMFTbl ℓ Pt w) (by decide)
        gen := fun _ _ => hGen, xInit := ⟨XI, hXI, hbI⟩
        xStep := ⟨XS, hXS, fun k t _ s hk ht _ hR => hbS k t s hk ht hR⟩
        xFin := ⟨XF, hXF, fun k _ s b hk _ hR => hbF k s b hk hR⟩
        layInit := hLayI, layStep := hLayS, layFin := hLayF, width := hWidth
        ΔInit := hΔI, ΔStep := hΔS, ΔFin := hΔF, desInit := ?_, desStep := hDesStep, desFin := ?_
        serInit := ?_, serStep := ?_, serFin := ?_, fitsInit := hFitsInitD
        fitsStep := fun k t _ s hk ht _ hR => by rw [hHdlRe]; exact hFitsStep k t s hk ht hR
        fitsFin := fun k _ s b hk _ hR => by rw [hFinRe]; exact hFitsFin k s b hk hR
        reachInit := fun v hv => by rw [hWireInit'] at hv; exact hReachInit v hv
        reachStep := fun k s hk hR t ht v hv => by rw [hHdlRe] at hv; exact hReachStep k s hk hR t ht v hv }
    · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, rfl, ?_⟩
      · have hblk := blockAt_initN_des w E_sess EC_re R_re cc FB HB dst xI xS xF
        rw [hccUnit.1] at hblk; rw [hccUnit.2]
        exact phaseDesCode_dynInUnit_desOK (spec := wireSpec J_re) hw0 hWin.1 hPt RAMMacros.none
          _ 1 HB cc.tD htD_ge hblk
      · have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
          rw [encode_prod_len, encode_prod_len, encode_idKey_length, encode_idKey_length, encode_unit_length]
        have hpk := packBits_length_le hw0 (BitCodec.encode ((idA, idB), ())); rw [hlen] at hpk
        have hdiv : 512 / w ≤ 8 := Nat.div_le_of_le_mul (by have := hWin.1; omega)
        have hHB20 : 2 ^ 20 ≤ HB := by dsimp only [sessQueryMaxF8] at hHBq; omega
        refine ⟨?_, by simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]; omega⟩
        unfold Fits; simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge, hlen]
        exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)
    · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun b => ⟨rfl, ?_⟩⟩
      · have hblk := blockAt_finN_des w E_sess EC_re R_re cc FB HB dst xI xS xF
        rw [hccBool.1] at hblk; rw [hccBool.2]
        exact phaseDesCode_bool_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none _ 0 HB cc.tD
          (by have := hWin.1; omega) hblk
      · have hpk := packBits_length_le hw0 (BitCodec.encode b); rw [encode_bool_length] at hpk
        have h2w : 2 ≤ 2 ^ w := Nat.le_trans (by decide : 2 ^ 1 ≤ 2 ^ 64)
          (Nat.pow_le_pow_right (by decide) hWin.1)
        refine ⟨?_, by simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]; omega⟩
        unfold Fits
        simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge, encode_bool_length]
        omega
    · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun _ r _ => by cases r; rfl⟩
      have hblk := blockAt_initN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
        ((hGen.init hXI).1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5))
      rw [hccSerUnit.1] at hblk; rw [hccSerUnit.2]
      exact fig8SmSer_unit_serNatOKP (spec := wireSpec J_re) (tS := cc.tS) hw0 (by omega) hblk
    · intro k t s hk ht hR
      obtain ⟨P_r, P_out, hPr, hSer, hDec⟩ := hSerStep k t s hk ht hR ⟨XS, hXS⟩
      exact ⟨P_r, P_out, fun v hv => by rw [hHdlRe] at hv; exact hPr v hv, hSer,
        fun bs v hv hbs => by rw [hHdlRe] at hv; exact hDec bs v hv hbs⟩
    · intro _ _ _ _ _
      refine ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial, ?_,
        fun bs v _ hbs => by subst hbs; exact nativeWire_decodeOut_eq lawfulBitCodec_bool false v⟩
      have hblk := blockAt_finN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
        ((hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5))
      rw [hccSerBool.1] at hblk; rw [hccSerBool.2]
      exact fig8SmSer_bool_serNatOKP (spec := wireSpec J_re) (tS := cc.tS) hw0 htS_min hblk
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
  refine dynSessAdvSimHolesAt_of_redHolesRB_opCap hI (gameOf W)
    ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) hWin.1 hWin.2 AdvOK p hpB
    (fig8ToSessOps K decT R_dyn) Ans Q_in
    (fun k snap s => InvN w (aEnc ℓ Pt) HB Δ qFuel R_dyn.σ k snap s) Reach
    (by rw [hpB, hpE, hpEC, hprc]; exact hRB) ?_ hPtLe hChDflt hChWFit hAdv
  rintro (g₁ | (g₂ | g₀)) x' y o ho hy
  · dsimp only [Ans, sessAnsPred_opCap]; rw [ho]; exact hy
  · dsimp only [Ans, sessAnsPred_opCap]
    have ho' : o = .samplePt := by
      rcases g₂ with ⟨_ | _ | (_ | _ | _ | _), h⟩
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact nomatch h
      · exact Option.some.inj ho.symm
    subst ho'; exact hy
  · cases ho

end SimHolesCore

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem inOK_of_len_lt_fit {ιG ιW' ιT' : Type} {G : OracleSpec ιG} {W' : OracleSpec ιW'}
    {T' : OracleSpec ιT'} [BitCodec G.Domain] [OracleRangeCodec G]
    {b : MainSecurity.TargetWireBridge W' T'} {HB : ℕ} {t : G.Domain}
    (hWin : RAMWordWindow w) (hHBq : sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hFit : (BitCodec.encode t).length < 2 ^ w) (hLen : (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) :
    InOK w HB (((advWire ℓ Pt G (gameOf G) ((defaultIdKey, defaultIdKey), ()) ()).withBridge
      b).game.encQ t) := by
  have hpk := packBits_length_le (pos_of_ramWordWindow hWin) (BitCodec.encode t)
  exact ⟨by unfold Fits; simpa [advWire, gameOf, MainSecurity.nativeGameCodecR, nativeGameCodec,
      MainSecurity.TransducerWireSpec.withBridge] using hFit,
    by simp only [advWire, gameOf, MainSecurity.nativeGameCodecR, nativeGameCodec,
      MainSecurity.TransducerWireSpec.withBridge]; omega⟩

private theorem dynSingle_agree_and_congr_core {ιG : Type} {G : OracleSpec ιG}
    [BitCodec G.Domain] [BitCodec (Σ t : G.Domain, G.Range t)] [OracleRangeCodec G]
    [∀ t, Inhabited (G t)] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + G)} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (hI : WireBij G I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + G).query (.inl u)) : OracleComp (unifSpec + G) (unifSpec.Range u)))
    {WF : ∀ t : G.Domain, G.Range t → Prop} {qep q : ℕ} {idA idB : IdentityKey}
    (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt G C K Dh encPt encT decT lam I)
    (R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool)
    (hPair : DynSinglePair idA idB R_def R_id)
    (hEval : ∀ Z, (dynFig8SingleRed R_def).eval (fun _ => Z) ((idA, idB), ()) = R_id.eval (fun _ => Z) ())
    (hCostId : R_id.totalCost q ≤ ratchetCostBudgetN q (qep + 1))
    (hSim : DynSessAdvSimHolesAt WF hI (gameOf G) ((defaultIdKey, defaultIdKey), ())
      ((idA, idB), ()) w q AdvOK p (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    (hQOut : ∀ Z : OracleComp (unifSpec + G) Bool,
      IsQueryBoundP Z (fun qy => qy.isRight = true) q →
      IsQueryBoundP (R_id.eval (fun _ => Z) ()) (fun qy => qy.isRight = true) q)
    (hAdvQ : ∀ Z, AdvOK Z → IsQueryBoundP Z (fun qy => qy.isRight = true) q)
    (Q₀ : G.Domain → Prop) (hAdvQ₀ : ∀ Z, AdvOK Z → AllGameQueries Q₀ Z)
    (hFit : DslRedWFit WF WF Q₀ q R_id) :
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let run := fun A => runAdv P_args G (gameOf G) ((defaultIdKey, defaultIdKey), ()) ()
      w q q (ratchetCostBudgetN q (qep + 1)) (compileFig8Adv w p (dynFig8SingleRed R_def))
      (fun _ => A) ((idA, idB), ())
    (∀ X, AdvOK X → AdvEqW WF (run X) (R_id.eval (fun _ => X) ())) ∧
    (∀ {X X'}, AdvOK X' → AdvEqW WF X X' → AdvEqW WF (run X) (run X')) := by
  have hWOp := hPair.wOpSamp_le K decT hCostId (ratchetCostBudgetN_ge_linear q (qep + 1))
  exact ⟨fun X hX => compileDynFig8Adv_runAdv_wOpSamp (rIn := dynInTy .unit) hI hIU (gameOf G)
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q q (ratchetCostBudgetN q (qep + 1))
      AdvOK p (dynFig8SingleRed R_def) R_id hEval hWOp hSim X hX (hQOut X (hAdvQ X hX)),
    fun {X X'} hX' hXX' => compileDynFig8Adv_congrW_at (rIn := dynInTy .unit) hI hIU (gameOf G)
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q q (ratchetCostBudgetN q (qep + 1))
      AdvOK p (dynFig8SingleRed R_def) R_id hEval hPair.echoEval hWOp hSim hQOut Q₀ hAdvQ₀ hFit
      hX' hXX'⟩

private theorem dynFig8Single_simHoles_core {qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hPair : DynSinglePair idA idB R_def R_id)
    (hPkg : Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (fig8XI ℓ q) (dynFig8XS ℓ n q) dynFig8XF R_id)
    (hSrcDef : compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧
      compNodes R_def.finish ≤ fig8SrcNodes)
    (hCostId :
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
        (pos_of_ramWordWindow hWin)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) (fig8ToSessOps K decT R_id))
      R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧
      R_re.finish.cost ≤ fig8PhaseCostCap q)
    (hGen :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
        (fig8CertAns C K Dh encPt encT decT lam w n q)
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 (fig8QC C K Dh encPt encT decT lam w hw0 n q)))
        (reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIface ℓ Pt) (fig8ToSessOps K decT (dynFig8SingleRed R_def))))) :
    let hw0 := pos_of_ramWordWindow hWin
    let qcF8 := fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let R_dyn := dynFig8SingleRed R_def
    let p := mkDynFig8RedParams C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n q qcF8
      R_dyn (dynFig8XS ℓ n q)
    DynSessAdvSimHolesAt (sharedWF_f8 Pt ℓ w n q) (fig8SmWireBij ℓ Pt) (gameOf (Fig8G Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
      (sessionClassesAbs Pt ℓ w n q).f8 p (fig8ToSessOps K decT R_dyn) := by
  intro hw0 qcF8 R_dyn p
  let _ := (sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    (fig8SmWireBij ℓ Pt)).domCodec
  let _ := (sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    (fig8SmWireBij ℓ Pt)).pairCodec
  let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcF8)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
    (fig8SmIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
  obtain ⟨_, hPt⟩ := ptBitsOf_spec hPtF
  have hqc : QueryR 32 (reSampQC f qcF8) :=
    mkSessQueryCodeOfChal_opCap_queryR hw0 (by have := hWin.1; omega) (fig8SmWireBij ℓ Pt) _ fun g₀ => by
      have h0 := f8ChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := fig8CapNat) hw0
        (Computational.Proofs.WordRAM.Session.LinkSlices.fig8AnsCap ℓ q n) g₀
      have heq : (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0
          (Computational.Proofs.WordRAM.Session.LinkSlices.fig8AnsCap ℓ q n) fig8CapNat).rQ g₀ =
          (f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0
            (Computational.Proofs.WordRAM.Session.LinkSlices.fig8AnsCap ℓ q n) fig8CapNat).rQ g₀ := by
        cases g₀ <;> rfl
      omega
  obtain ⟨hNI, hNH, hNF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := Fig8G Pt ℓ) hw0 R_dyn
  have hReq : ∀ {Γ t} (cm : Comp _ _ Γ t), compNodes cm ≤ 32 * (fig8SrcNodes + 9) →
      LayoutOK (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst (compReq E_sess EC_re cm) := fun cm hN => by
    have hB : compReq E_sess EC_re cm + 4 ≤ 2 ^ 36 :=
      (Nat.add_le_add_right ((sess_compReq_le_nodes hWin.1 (by have := hWin.1; omega)
        qcF8 hqc cm).trans (Nat.mul_le_mul_left 32 hN)) 4).trans dynFig8SrcNodes_fits32
    exact ⟨by decide, by dsimp only [fig8HB, fig8Dst]; omega, by dsimp only [fig8HB, fig8Dst]; omega⟩
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    (by unfold fig8PhaseCostCap; omega) hCostId
  exact dynSimPkg_to_simHoles_core (n := n) (Δ := fig8Delta ℓ w n q) (fig8SmWireBij ℓ Pt) hWin hPtF
    (sessionClassesAbs Pt ℓ w n q).f8 idA idB R_def R_id hPair cc p rfl rfl rfl
    (Computational.Proofs.WordRAM.Session.SpkSessQuery.nativeRC_reSampR_eq _ _ _ _ _ _ _ _ _ _ _).symm
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hPkg.Reach hPkg.fitsInit hPkg.xInit
    (let ⟨XS, hXS, hbS⟩ := hPkg.xStep
     ⟨XS, hXS, fun k t s hk ht hR => hbS k t s hk ht hR (hPkg.reachVal (k + 1) s (by omega) hR) (hPkg.qinVal t ht)⟩)
    (let ⟨XF, hXF, hbF⟩ := hPkg.xFin
     ⟨XF, hXF, fun k s b hk hR => hbF k s b hk hR (hPkg.reachVal k s hk hR)⟩)
    (fun k t s hk ht hR => hPkg.fitsStep k t s hk ht hR (hPkg.reachVal (k + 1) s (by omega) hR) (hPkg.qinVal t ht))
    (fun k s b hk hR => hPkg.fitsFin k s b hk hR (hPkg.reachVal k s hk hR))
    hPkg.reachInit hPkg.reachStep hGen
    (by dsimp only [cc, dynFig8SmCodecCode, fig8StepTD, sessQueryMaxF8]; have := hWin.1; omega)
    (fig8TS_ge_142 ℓ w n q)
    ⟨hReq _ (hNI.trans (Nat.mul_le_mul_left 32 ((compNodes_dynPureAuxInit_le R_def.init).trans
        (Nat.add_le_add_right hSrcDef.1 9)))),
     hReq _ (hNH.trans (Nat.mul_le_mul_left 32 (hSrcDef.2.1.trans (Nat.le_add_right _ 9)))),
     hReq _ (hNF.trans (Nat.mul_le_mul_left 32 (hSrcDef.2.2.trans (Nat.le_add_right _ 9)))),
     fig8_hLayHB ℓ n⟩
    (fig8_hWidth hWin hℓ hW) (fig8_hΔ hC1 hC2 hC3)
    ⟨fun bs vR => ∃ t : (Fig8G Pt ℓ).Domain,
      fig8QinOf Pt ℓ w n t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodec ℓ Pt).qenc t,
      fig8SmCodecCode_step_desOK_tight (spec := wireSpec (reSampI _ f)) hw0 hPt RAMMacros.none
        _ 0 (fig8HB ℓ n) (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q) (fig8QinOf Pt ℓ w n)
        (fun t ht => by
          obtain ⟨hnf, hlen⟩ := fig8QinOf_hQin t ht; have := Nat.mul_le_mul_left 67 hlen
          exact ⟨hnf, lt_of_le_of_lt hlen (fig8_hQMaxFit hWin hℓ hW), by dsimp only [fig8StepTD]; omega⟩)
        (by have := hWin.1; have := hWin.2; dsimp only [fig8StepTD, sessQueryMaxF8]; omega)
        (blockAt_stepN_des w E_sess EC_re R_re cc (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst
          (fig8XI ℓ q) (dynFig8XS ℓ n q) dynFig8XF),
      fun t ht => ⟨⟨t, ht, rfl, rfl⟩,
        inOK_of_len_lt_fit hWin (fig8_hLayHB ℓ n)
          (lt_of_le_of_lt (fig8QinOf_hQin t ht).2 (fig8_hQMaxFit hWin hℓ hW))
          (fig8QinOf_hQin t ht).2⟩⟩
    (fun k t s hk ht hR ⟨XS, hXS⟩ =>
      let hs := hPkg.reachVal (k + 1) s (by omega) hR; let hqv := hPkg.qinVal t ht
      ⟨fun r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r,
       fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
       fun v hv => hPkg.outMatch k t s hk ht hR hs hqv v hv,
       fig8SmRSerCode_serNatOKP_outBound' (spec := wireSpec (reSampI _ f)) hw0
         (fun _ (h : Fig8RMatch t _ ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q _) => h.2)
         (fig8_htS ℓ w n q q (by omega))
         (blockAt_stepN_ser w E_sess EC_re R_re cc (fig8FB ℓ n) (fig8HB ℓ n) fig8Dst
           (fig8XI ℓ q) (dynFig8XS ℓ n q) dynFig8XF
           ((hGen.handle hXS).1 [0, 1] fig8Dst (cc.desLen (fig8SmCodec ℓ Pt).Q + 5))),
       fun bs v hv hbs => hbs ▸ fig8SmR_decR_eq_rdec hLaw w t v.1
         (hPkg.outMatch k t s hk ht hR hs hqv v hv).1⟩)
    (fun g₀ x' => sharedWF_f8_imp_fig8ChalAnsA_at (capPrim := 0) g₀ le_rfl x' default
      (sharedWF_f8_default ℓ w n q _))
    (fun g₀ x' y hy => sharedWF_f8_imp_fig8ChalAnsA_at (capPrim := 0) g₀ le_rfl x' y hy)
    fig8Class_hAdv

private theorem dynChallSimDF_simHoles {qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    let qcDF := dfSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap ℓ q n) fig8CapNat
    let R_dyn := dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    let p := mkDynOuterDFRedParams C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n q qcDF R_dyn
    DynSessAdvSimHolesAt (sharedWF_df Pt ℓ w n q) (fig8SmDFWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q
      (sessionClassesAbs Pt ℓ w n q).df p (fig8ToSessOps K decT R_dyn) := by
  intro hw0 qcDF R_dyn p
  let _ := (sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    (fig8SmDFWireBij ℓ Pt)).domCodec
  let _ := (sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    (fig8SmDFWireBij ℓ Pt)).pairCodec
  let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcDF)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
    (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R_dyn))
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
  obtain ⟨_, hPt⟩ := ptBitsOf_spec hPtF
  let R_def : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool :=
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q).challSimDF
  let R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool :=
    (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
      Dh encPt encT decT lam qep q).challSimDF
  have hPair := dynSinglePair_challSimDF (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q
  have hPkg := Computational.Proofs.WordRAM.Session.ChallSimDFInst.challSimDF_pkg_ruled
    hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam
  have hSrcDef : compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧
      compNodes R_def.finish ≤ fig8SrcNodes := by
    rcases v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q with ⟨_, _, _, _, _, _, _, hChallDF, _, _, _, _, _, _⟩
    exact compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW hChallDF
  have hLay := outerHLay_of_nodes (n := n) (C_R := 32) (N := 32 * (fig8SrcNodes + 9)) hWin
    (by have := hWin.1; omega) dynFig8SrcNodes_fits32 qcDF
    (mkSessQueryCodeOfChal_opCap_queryR hw0 (by have := hWin.1; omega) (fig8SmDFWireBij ℓ Pt) _ fun g₀ => by
      have h0 := dfChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := fig8CapNat) hw0
        (Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap ℓ q n) g₀
      have heq : (dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0
          (Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap ℓ q n) fig8CapNat).rQ g₀ =
          (dfChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0
            (Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap ℓ q n) fig8CapNat).rQ g₀ := by
        cases g₀ <;> rfl
      omega)
    (dynFig8SingleRed R_def)
    (by obtain ⟨hI, hH, hF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT)
          (W := Fig8DFG Pt ℓ) hw0 (dynFig8SingleRed R_def)
        exact ⟨hI.trans (Nat.mul_le_mul_left 32 ((compNodes_dynPureAuxInit_le R_def.init).trans
            (Nat.add_le_add_right hSrcDef.1 9))),
          hH.trans (Nat.mul_le_mul_left 32 (hSrcDef.2.1.trans (Nat.le_add_right _ 9))),
          hF.trans (Nat.mul_le_mul_left 32 (hSrcDef.2.2.trans (Nat.le_add_right _ 9)))⟩)
  obtain ⟨htD, htS_min, htS, hWidth, hΔI0, hΔS0, hΔF0⟩ :=
    Computational.Proofs.WordRAM.Session.ChallSimDFInst.outerDFBudgetOK_ruled hWin hℓ hW (q := q)
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    (by unfold outerPhaseCostCap; omega)
    (outerDFHCost_challSimDF hWin hW C K idA idB Dh encPt encT decT lam (q := q) (qep := qep))
  let Δ := outerDFTD ℓ n + (35 * outerPhaseCostCap q + outerDFXS ℓ n q)
  have hGen := dynChallSimDF_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam
  exact dynSimPkg_to_simHoles_core (n := n) (Δ := Δ) (fig8SmDFWireBij ℓ Pt) hWin hPtF
    (sessionClassesAbs Pt ℓ w n q).df idA idB R_def R_id hPair cc p rfl rfl rfl
    (Computational.Proofs.WordRAM.Session.SpkSessQuery.nativeRC_reSampR_eq _ _ _ _ _ _ _ _ _ _ _).symm
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ hPkg.Reach hPkg.fitsInit hPkg.xInit
    (let ⟨XS, hXS, hbS⟩ := hPkg.xStep
     ⟨XS, hXS, fun k t s hk ht hR => hbS k t s hk ht hR (hPkg.reachVal (k + 1) s (by omega) hR) (hPkg.qinVal t ht)⟩)
    (let ⟨XF, hXF, hbF⟩ := hPkg.xFin
     ⟨XF, hXF, fun k s b hk hR => hbF k s b hk hR (hPkg.reachVal k s hk hR)⟩)
    (fun k t s hk ht hR => hPkg.fitsStep k t s hk ht hR (hPkg.reachVal (k + 1) s (by omega) hR) (hPkg.qinVal t ht))
    (fun k s b hk hR => hPkg.fitsFin k s b hk hR (hPkg.reachVal k s hk hR))
    hPkg.reachInit hPkg.reachStep hGen
    (by dsimp only [cc, dynFig8SmDFCodecCode]; dsimp only [dfStepTD, sessQueryMaxF8] at htD; omega)
    htS_min hLay hWidth
    ⟨(Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hC1) _) _).trans hΔI0,
     (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hC2) _) _).trans hΔS0,
     (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hC3) _) _).trans hΔF0⟩
    ⟨fun bs vR => ∃ t : (Fig8DFG Pt ℓ).Domain,
      outerDFQinOf Pt ℓ w n t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodecDF ℓ Pt).qenc t,
      fig8SmDFCodecCode_step_desOK_tight (spec := wireSpec (reSampI _ f)) hw0 hPt RAMMacros.none
        _ 0 (outerHB ℓ n) (outerDFTD ℓ n) (outerDFTS ℓ n q) (outerDFQinOf Pt ℓ w n)
        (fun t ht => by
          obtain ⟨hnf, hlen⟩ := outerDFQinOf_hQin t ht; have := Nat.mul_le_mul_left 67 hlen
          exact ⟨hnf, lt_of_le_of_lt hlen (fig8_hQMaxFit hWin hℓ hW), by dsimp only [dfStepTD] at htD; omega⟩)
        (by have := hWin.1; have := hWin.2; dsimp only [dfStepTD, sessQueryMaxF8] at htD; omega)
        (blockAt_stepN_des w E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
          (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF),
      fun t ht => ⟨⟨t, ht, rfl, rfl⟩,
        inOK_of_len_lt_fit hWin hLay.2.2.2
          (lt_of_le_of_lt (outerDFQinOf_hQin t ht).2 (fig8_hQMaxFit hWin hℓ hW))
          (outerDFQinOf_hQin t ht).2⟩⟩
    (fun k t s hk ht hR ⟨XS, hXS⟩ =>
      let hs := hPkg.reachVal (k + 1) s (by omega) hR; let hqv := hPkg.qinVal t ht
      ⟨fun r => Fig8DFRMatch t r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r,
       fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
       fun v hv => ⟨(hPkg.outMatch k t s hk ht hR hs hqv v hv).1,
         (hPkg.outMatch k t s hk ht hR hs hqv v hv).2.1⟩,
       fig8SmRSerCode_serNatOKP_outBound (spec := wireSpec (reSampI _ f)) hw0
         (fun _ (h : Fig8DFRMatch t _ ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q _) => h.2)
         (htS (by omega))
         (blockAt_stepN_ser w E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
           (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
           ((hGen.handle hXS).1 [0, 1] outerDst (cc.desLen (fig8SmCodecDF ℓ Pt).Q + 5))),
       fun bs v hv hbs => hbs ▸ fig8SmDFR_decR_eq_rdec hLaw w t v.1
         (hPkg.outMatch k t s hk ht hR hs hqv v hv).1⟩)
    (fun g₀ x' => dfDefault_chalAns_at (capPrim := 0)
      (fun g => by cases g <;> dsimp only [Computational.Proofs.WordRAM.Session.LinkSlices.fig8DFAnsCap] <;> omega)
      g₀ x')
    (fun g₀ x' y hy => sharedWF_df_imp_dfChalAnsA_at (capPrim := 0) g₀ le_rfl x' y hy)
    outerDFClass_hAdv

end ZeroWalkFlipsCore

section ClosedFlipsPublic

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
include hWin hℓ hq32 hW hLaw hPtF

/-- **Closed end-to-end `#40` (`fig8.challSim`) dynamic `AdvEqW` agreement + RAM congruence**. -/
theorem dynSessionMapsAt_challSim_agree_and_congr
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun j => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      fun j => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j)) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q extraTbl
      hop2PrgParams hop2PrfParams (dynFig8XS ℓ n q)
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    let Kc := sessionClassesAbs Pt ℓ w n q
    let wfF8 := sharedWF_f8 Pt ℓ w n q
    (∀ X, Kc.f8 X → AdvEqW wfF8 (M.fig8.challSim X) (M_cl.fig8.challSim X)) ∧
    (∀ {X X'}, Kc.f8 X' → AdvEqW wfF8 X X' →
      AdvEqW wfF8 (M.fig8.challSim X) (M.fig8.challSim X')) := by
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  have hBDef := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT 0 qep q).2.1
  have hBId := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT 0 qep q).2.1
  have hPair := dynSinglePair_challSim (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0 qep q
  have hSim := dynFig8Single_simHoles_core hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT 0
    _ _ hPair
    (Computational.Proofs.WordRAM.Session.ChallSimPkgInst.challSim_fig8SimPkg
      hWin hℓ hW hLaw hPtLe C K idA idB Dh encPt encT decT 0)
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW hBDef.1)
    (fig8SimHCost_challSim hWin hW C K idA idB Dh encPt encT decT 0)
    (dynFig8ChallSim_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT 0)
  have hQOut := fig8QOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q
  have hFit := v1SessionRedsHaltedClamped_fig8_dslFitAt hPtF hWin hℓ hq32 hW
    C K idA idB Dh encPt encT decT 0
  exact dynSingle_agree_and_congr_core (fig8SmWireBij ℓ Pt) (fig8Sm_fwdU ℓ Pt)
    (sessionClassesAbs Pt ℓ w n q).f8 _ _ _ hPair
    (fun Z => dynFig8ChallSim_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (fun _ => Z))
    hBId.1.1 hSim
    (fun Z hZ => by
      have h0 := hQOut.challSim Z (hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢)
      rwa [fig8ToSessOps_eval] at h0)
    (fun Z hZ => (fig8Class_hAdv Z hZ).1) (fig8QIn Pt ℓ w n)
    sessionClassesAbs_f8_allGameQueries hFit.challSim

/-- **Closed end-to-end `#41` (`fig8.privRedB i`) dynamic `AdvEqW` agreement + RAM congruence**. -/
theorem dynSessionMapsAt_privRedB_agree_and_congr (i : ℕ) (hi : i < qep + 1 + 1)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun j => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      fun j => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j)) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q extraTbl
      hop2PrgParams hop2PrfParams (dynFig8XS ℓ n q)
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    let Kc := sessionClassesAbs Pt ℓ w n q
    let wfF8 := sharedWF_f8 Pt ℓ w n q
    (∀ X, Kc.f8 X → AdvEqW wfF8 (M.fig8.privRedB i X) (M_cl.fig8.privRedB i X)) ∧
    (∀ {X X'}, Kc.f8 X' → AdvEqW wfF8 X X' →
      AdvEqW wfF8 (M.fig8.privRedB i X) (M.fig8.privRedB i X')) := by
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  have hBDef := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT 0 qep q).2.1
  have hBId := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT 0 qep q).2.1
  have hPair := dynSinglePair_privRedB (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0 qep q i
  have hSim := dynFig8Single_simHoles_core hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT 0
    _ _ hPair
    (Computational.Proofs.WordRAM.Session.ChallSimPkgInst.privRedB_fig8SimPkg
      hWin hℓ hW hLaw hPtLe C K idA idB Dh encPt encT decT 0 i hi)
    (compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW (hBDef.2.1 i hi))
    (fig8SimHCost_privRedB hWin hW C K idA idB Dh encPt encT decT 0 i hi)
    (dynFig8PrivRedB_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT 0 i)
  have hQOut := fig8QOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q
  have hFit := v1SessionRedsHaltedClamped_fig8_dslFitAt hPtF hWin hℓ hq32 hW
    C K idA idB Dh encPt encT decT 0
  exact dynSingle_agree_and_congr_core (fig8SmWireBij ℓ Pt) (fig8Sm_fwdU ℓ Pt)
    (sessionClassesAbs Pt ℓ w n q).f8 _ _ _ hPair
    (fun Z => dynFig8PrivRedB_eval ℓ C K idA idB Dh encPt encT decT 0 qep q i (fun _ => Z))
    (hBId.2.1 i hi).1 hSim
    (fun Z hZ => by
      have h0 := hQOut.privRedB i hi Z (hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢)
      rwa [fig8ToSessOps_eval] at h0)
    (fun Z hZ => (fig8Class_hAdv Z hZ).1) (fig8QIn Pt ℓ w n)
    sessionClassesAbs_f8_allGameQueries (hFit.privRedB i)

/-- **Closed end-to-end `#53` (`challSimDF`) dynamic `AdvEqW` agreement + RAM congruence**. -/
theorem dynSessionMapsAt_challSimDF_agree_and_congr
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun j => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      fun j => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q j)) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q extraTbl
      hop2PrgParams hop2PrfParams (dynFig8XS ℓ n q)
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    let Kc := sessionClassesAbs Pt ℓ w n q
    let wfDF := sharedWF_df Pt ℓ w n q
    (∀ X, Kc.df X → AdvEqW wfDF (M.challSimDF X) (M_cl.challSimDF X)) ∧
    (∀ {X X'}, Kc.df X' → AdvEqW wfDF X X' →
      AdvEqW wfDF (M.challSimDF X) (M.challSimDF X')) := by
  have hBId := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
  have hCostId : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
      Dh encPt encT decT 0 qep q).challSimDF.totalCost q ≤ ratchetCostBudgetN q (qep + 1) := by
    rcases hBId with ⟨_, _, _, _, _, _, _, hChallDF, _, _, _, _, _, _⟩; exact hChallDF.1
  have hPair := dynSinglePair_challSimDF (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0 qep q
  have hQOut := outerDFQOutBounds_of_bounded 0 qep q hBId
  exact dynSingle_agree_and_congr_core (fig8SmDFWireBij ℓ Pt) (fig8SmDF_fwdU ℓ Pt)
    (sessionClassesAbs Pt ℓ w n q).df _ _ _ hPair
    (fun Z => dynChallSimDF_eval ℓ C K idA idB Dh encPt encT decT 0 qep q (fun _ => Z))
    hCostId (dynChallSimDF_simHoles hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0)
    (fun Z hZ => by
      have h0 := hQOut.challSimDF Z (hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢)
      rwa [fig8ToSessOps_eval] at h0)
    (fun Z hZ => (outerDFClass_hAdv Z hZ).1) (dfQueryFit Pt ℓ n)
    (fun _ hZ => allGameQueries_dfQueryFit_of_sessionClassesAbs hZ)
    (v1SessionRedsHaltedClamped_challSimDF_dslRedWFit (w := w) (n := n) (qep := qep) (q := q)
      C K idA idB Dh encPt encT decT 0 (dfQueryFit Pt ℓ n))

end ClosedFlipsPublic

end ZeroWalkPkgTransfer

end Computational.Proofs.WordRAM.Session.DynSessionSlices

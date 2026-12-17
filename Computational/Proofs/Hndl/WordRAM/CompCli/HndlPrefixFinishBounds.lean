/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDDr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Session.FsSim2Base

/-!
# Finish-Only Bounds & Static Relocation for `hndlPrefixRedGuarded`

Provides all finish-phase obligations for the HNDL guarded prefix reduction
`hndlPrefixRedGuarded`, sharing phases 1–5 with `haltedPurePrefixRed2Guarded` via
`castRed2Finish`: tags/op-size/cost (`§1`), `compFitsW` (`§2`), `exactX` (`§3`),
step-down reachability monotonicity (`§4`), and raw/relocation static bounds (`§5`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMProgram RAMWidthOK RAMWordWindow
  TwoStageRAMTransducer ramProgramBits)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetByKindN bhE2ECostBudgetMin
  bhE2ECostBudgetSplit e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr GameCodec Iface Ops Sig TwoStageCostedReduction
  Ty Var atomicE2EOps atomicPureOps atomicSig bits e2eSessionTargetIface prefixCtxT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (drvInsts drvPaused drvSt e2eDrvStateTy miGs)
open Computational.Proofs.E2E.Dsl.FreshnessSim (boolEqE boolXorE drvWonE gsB gsWin keyIndPartnerE
  optPow8EqE)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp castExpr lift1Comp liftE2EExpr
  liftE2EOp liftE2EOp_cod liftE2EOp_dom liftPureOp liftSessionComp)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eAny eCaseOpt eLet e2eInitiatorEntryTy
  e2eKeyIndStateTy e2eRespEntryTy hdrEkA hdrIkA hdrKemCt ieFresh ieHdr iePeerIk iePeerOpk
  iePeerPq iePeerSpk iePqHon ieRev ieTested isNoneE orE reHdr reIk reOpk rePq reRev
  reSendHon reSpk stResp stSess)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy renComp
  renExpr wk1Comp wk1Ren)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs (finishPrefixHndlClampedC
  finishPrefixHndlHaltedClampedC finishPrefixHndlHaltedClampedC_cost hndlPrefixRedRaw
  isKeyIndInitStillFreshHndlE testedInitSessionsFreshHndlE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl RestQ guardQ liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRawTbl e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes wideSum)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compSamps)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprLen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampR anyMLen asmExtCodeC
  concreteCompMapCfmCode concreteExtCodeC concreteExtCodeC_extRC findMLen mkCompListHoles)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs regFp)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono compOps_inlR compOps_liftC
  compOps_liftC_of_untabled queriesIn_inlR queriesIn_liftC tblPostOps_of_some)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (compOps_reSampC cost_reSampC queriesIn_reSampC
  reSampC reSampR2 size_reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase (E2EExprS
  sokPre_e2e_and sokPre_e2e_anyB sokPre_e2e_boolXorE sokPre_e2e_caseOpt sokPre_e2e_ite
  sokPre_e2e_letE sokPre_e2e_not sokPre_e2e_or sokPre_e2e_pair sokPre_sess_bind sokPre_sess_ite
  sokPre_var)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (boolPairLayA
  boolPairLayA_layMaxK boolPairLayA_noList boolPairLayA_phaseDesLen boolSerA compFin2PC
  compNatRC2SaveQ sp_boolSerA)
open Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
  (haltedPrefixGuarded_raw_len_and_descBits)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (compilePhase_counts_le
  plainExt_compFullEMFInst plainGen_atomicSampCodeR plainProg_compFin2PC prefHTag prefMTag
  prefQTag queryCountsOK_prefixLiftQueryCode)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (prefixLiftAnsPred ptWidth)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (prefPhaseHaltSum
  prefPhaseLenSum prefPhaseQuerySum progHaltCount progMacroCount progQueryCount)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds (aOpQL
  atomicSampCodeR_primWShift_25 compFullEMFInst_extWOp_25 compFullEMFInst_opLen_tight
  compLitW_liftC_le_6_size compOpLen compOpW25 compQW compileComp_concreteExtCodeC_genW_shift
  compilePhase_len_wide_bits_25 prefixLiftQueryCode_lQ_tight prefixLiftQueryCode_queryWShift_25
  prefixTagQW wideBits_const_25_le_390)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compFullEMF_extBounds_193
  nine_ell_le_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compExtraTblInst
  compFullEMFInst compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps extraTblOfTwoOps_len extraTblOfTwoOps_req
  extraTblOfTwoOps_w fits_and_succ_le_193_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatTDF
  compNatTSF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (prefixQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds (CSpec ESpec
  InitEntryShort Pow8CodecOK RespEntryShort WSpec cspec_bind cspec_ite cspec_lift1Comp cspec_ret
  cspec_sample_noStbl dynX_compUnInl2_inlR espec_and espec_anyB espec_caseOpt espec_letE espec_not
  espec_orE espec_pair espec_pbytesEq_short espec_pow8_32 espec_qFree exactX_le_dynX_tight
  foldrX_zero loopX_le_mul_of_mem pow8CodecOK_inst tightLiftSiteD0)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
  (PrefixKeyKiAndShortInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose (guardedRC2Of)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (guardPurePrefixRed2
  haltedPurePrefixRed2Guarded haltedPurePrefixRed2Guarded_opSize_le_cap
  haltedPurePrefixRed2Guarded_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt (isPow8Tag
  haltedPurePrefixRed2Sat_queriesIn_isPow8Tag)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (SOKPre
  compFitsW_compUnInl compFitsW_inlR sokPre_lift1Comp sokPre_ret_pair sokPre_sample_e2e_aux)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose (PrefixReach1Tight
  PrefixReach2Tight satG_prefixStepShp_of_reach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDDr
  (four_qTot_add_five_le_144 gsTight_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp (PrefixHeadroom
  drvStepShp initEntryStepShp prefixHeadroom_of_hyps prefixStepShp respEntryStepShp
  sokPre_filterFoldrB sokPre_ret_fst valFitsW_prefixStepShp wireTightBaseShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixReach2
  prefixReach1_iff prefixReach2_iff prefixReachShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (lowerPrefixOpC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  haltedPurePrefixRed2Sat_sigma_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (atomicE2EOps_one_le_cost e2eActiveTag
  hwPos liftC_cost_le60 modelRawTbl_postLe60 tblPostOps_isPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  e2eSessionTargetIfaceR liftPureRed2 prefixLiftIface prefixSampCode)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp IsPureE2EOp compFullEMF
  compOpSizeCap compOps_compUnInl compOps_isInl_of_pure compUnInl compUnInl_cost compUnInl_eval
  exprOps_exprUnInl exprOps_isInl_of_pure exprUnInl)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap (haltCountAux_eq_advHaltSites
  haltCountAux_eq_progHaltCount liftRegs4_length liftRegs4_relocPhaseBitsTight_le wrapHaltCap2
  wrapHaltCapByTag_length wrapHaltCapByTag_relocPhaseBitsTight_le wrapHaltCapConst_length
  wrapHaltCapConst_relocPhaseBitsTight_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)

private abbrev E2EExprB (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

private abbrev ESpecE2E {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (ρ : Env Γ) (Q : t.denote → Prop) (B : ℕ) : Prop :=
  ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
    (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs) e ρ Q B

private def pureC {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ P C K decT encT) I₀ Γ t) (hp : CompOps IsPureE2EOp c) :
    Comp (atomicPureOps ℓ Pt) I₀ Γ t :=
  compUnInl (compUnInl c (compOps_isInl_of_pure c hp).1)
    (compOps_compUnInl c (compOps_isInl_of_pure c hp).1 (compOps_isInl_of_pure c hp).2)

private theorem untabled_isPure_modelRawTbl {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    (MP : ModelPrimArgs ℓ Pt)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (h : modelRawTbl ℓ Pt W MP o = none) : IsPureE2EOp o := by
  rcases o with (p | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))
  · trivial
  all_goals simp [modelRawTbl, e2eRawTbl] at h

/-- Pure lifted HNDL `finish` computation (independent of `redsHalted`). -/
def hndlPrefixFinishPure {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) :
    Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PrefixExecSigmaTy S ℓ Pt, .bool, .bool] .bool :=
  let c0 := finishPrefixHndlHaltedClampedC (S := S) (ℓ := ℓ) (Pt := Pt)
    (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
    (onlineClampedBudget b) qStart
    (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) (.fst .v0) .v1 .v2
  let c1 := Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
    (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c0))
  pureC c1 ((compOps_inlR _ _ _).2
    (compOps_liftC_of_untabled (tblPostOps_isPureE2EOp ℓ Pt (SessG ℓ) MP)
      (untabled_isPure_modelRawTbl MP) _))

/-! ## §0. Guarded HNDL Prefix Reduction (`hndlPrefixRedGuarded`) -/

private theorem guardPurePrefixRed2_sigma_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) J
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).σ = Rp.σ := rfl

private theorem guardPurePrefixRed2_pi_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) J
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).π = Rp.π := rfl

private theorem liftPureRed2_pi_loc {ℓ : ℕ} {Pt : Type} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out) :
    (liftPureRed2 MP R).π = R.π := rfl

private theorem withCodec2Sat_pi_loc {S : Setup} {ℓ : ℕ} {Pt : Type} {ι : Type}
    {T : OracleSpec ι} {O : Ops (atomicSig ℓ Pt)} {I : Iface (atomicSig ℓ Pt) T}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (w : ℕ)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      rIn aIn aOut ch rIn2 out) :
    (withCodec2Sat w R).π = R.π := rfl

private theorem reSampR2_pi_loc {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (fn : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) :
    (reSampR2 fn R).π = R.π := rfl

theorem haltedPurePrefixRed2Guarded_sigma_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ =
      PrefixExecSigmaTy S ℓ Pt :=
  (guardPurePrefixRed2_sigma_loc S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)).trans
    (haltedPurePrefixRed2Sat_sigma_eq S ℓ MP qep w hw0 b qStart qDR qInst k)

theorem haltedPurePrefixRed2Guarded_pi_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).π = .opt .nat :=
  (guardPurePrefixRed2_pi_loc S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)).trans
    ((liftPureRed2_pi_loc MP
      (withCodec2Sat w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k)))).trans
      ((withCodec2Sat_pi_loc w
        (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
          ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k))).trans
        (reSampR2_pi_loc (e2eSessionReSampFn ℓ Pt w hw0)
          ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
            b qStart qDR qInst).prefixRed k))))

/-- Generic finish-phase replacement with explicit `σ`/`π` transport so `hndlPrefixRedGuarded`
never forces `whnf` reduction of `haltedPurePrefixRed2Guarded`. -/
@[expose] def castRed2Finish {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {σ' π' : Ty S} (hσ : R.σ = σ') (hπ : R.π = π')
    (f : Comp O I [σ', aOut, rIn2] out) :
    TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out where
  σ := σ'
  π := π'
  init := hσ ▸ R.init
  handlePre := hσ ▸ hπ ▸ R.handlePre
  chDone := hσ ▸ R.chDone
  resume := hσ ▸ hπ ▸ R.resume
  handlePost := hσ ▸ R.handlePost
  finish := f

private theorem castRed2Finish_redQueriesIn2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {σ' π' : Ty S} (hσ : R.σ = σ') (hπ : R.π = π')
    (f : Comp O I [σ', aOut, rIn2] out) {P : I.Tag → Prop}
    (h : RedQueriesIn2 P R) (hf : QueriesIn P f) :
    RedQueriesIn2 P (castRed2Finish R hσ hπ f) := by
  cases R; dsimp only at hσ hπ; subst hσ; subst hπ
  exact ⟨h.init, h.handlePre, h.chDone, h.resume, h.handlePost, hf⟩

private theorem castRed2Finish_red2Ops {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {σ' π' : Ty S} (hσ : R.σ = σ') (hπ : R.π = π')
    (f : Comp O I [σ', aOut, rIn2] out) {P : O.Op → Prop}
    (h : Red2Ops P R) (hf : CompOps P f) :
    Red2Ops P (castRed2Finish R hσ hπ f) := by
  cases R; dsimp only at hσ hπ; subst hσ; subst hπ
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hf⟩

private theorem castRed2Finish_eq_phases.{u} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {σ' π' : Ty S} (hσ : R.σ = σ') (hπ : R.π = π')
    (f : Comp O I [σ', aOut, rIn2] out) {α : Sort u} :
    (∀ (F : ∀ σ, Comp O I [rIn] (.prod aIn σ) → α),
      F σ' (castRed2Finish R hσ hπ f).init = F R.σ R.init) ∧
    (∀ (F : ∀ σ π, Comp O I [σ, Cd.Q] (.sum (.prod Cd.R σ) (.prod ch (.prod π σ))) → α),
      F σ' π' (castRed2Finish R hσ hπ f).handlePre = F R.σ R.π R.handlePre) ∧
    (∀ (F : ∀ σ, Comp O I [σ, aOut] ch → α),
      F σ' (castRed2Finish R hσ hπ f).chDone = F R.σ R.chDone) ∧
    (∀ (F : ∀ σ π, Comp O I [σ, π, rIn2] (.prod Cd.R σ) → α),
      F σ' π' (castRed2Finish R hσ hπ f).resume = F R.σ R.π R.resume) ∧
    (∀ (F : ∀ σ, Comp O I [σ, Cd.Q] (.prod Cd.R σ) → α),
      F σ' (castRed2Finish R hσ hπ f).handlePost = F R.σ R.handlePost) := by
  cases R; dsimp only at hσ hπ; subst hσ; subst hπ
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem castRed2Finish_queriesIn4 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    {σ' π' : Ty S} (hσ : R.σ = σ') (hπ : R.π = π')
    (f : Comp O I [σ', aOut, rIn2] out) {P : I.Tag → Prop}
    (h : QueriesIn P R.init ∧ QueriesIn P R.chDone ∧ QueriesIn P R.resume) (hf : QueriesIn P f) :
    QueriesIn P (castRed2Finish R hσ hπ f).init ∧
    QueriesIn P (castRed2Finish R hσ hπ f).chDone ∧
    QueriesIn P (castRed2Finish R hσ hπ f).resume ∧
    QueriesIn P (castRed2Finish R hσ hπ f).finish := by
  cases R; dsimp only at hσ hπ; subst hσ; subst hπ; exact ⟨h.1, h.2.1, h.2.2, hf⟩

/-- Guarded 2-stage HNDL prefix reduction passed to `compileRed2B`. -/
@[expose] def hndlPrefixRedGuarded {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
  castRed2Finish (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k)
    (haltedPurePrefixRed2Guarded_sigma_eq S ℓ MP qep w hw0 b qStart qDR qInst k)
    (haltedPurePrefixRed2Guarded_pi_eq S ℓ MP qep w hw0 b qStart qDR qInst k)
    (hndlPrefixFinishPure S ℓ MP w hw0 b qStart)

theorem hndlPrefixRedGuarded_init_congr {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) {α : Sort*}
    (F : ∀ (σ : Ty (atomicSig ℓ Pt)),
      Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) [.unit] (.prod .unit σ) → α) :
    F (PrefixExecSigmaTy S ℓ Pt)
      (hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k).init =
    F (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).init :=
  (castRed2Finish_eq_phases _ _ _ _).1 F

theorem hndlPrefixRedGuarded_handlePre_congr {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) {α : Sort*}
    (F : ∀ (σ π : Ty (atomicSig ℓ Pt)),
      Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
        [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
        (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
          (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod π σ))) → α) :
    F (PrefixExecSigmaTy S ℓ Pt) (.opt .nat)
      (hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePre =
    F (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).π
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePre :=
  (castRed2Finish_eq_phases _ _ _ _).2.1 F

theorem hndlPrefixRedGuarded_chDone_congr {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) {α : Sort*}
    (F : ∀ (σ : Ty (atomicSig ℓ Pt)),
      Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
        [σ, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt)) → α) :
    F (PrefixExecSigmaTy S ℓ Pt)
      (hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k).chDone =
    F (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).chDone :=
  (castRed2Finish_eq_phases _ _ _ _).2.2.1 F

theorem hndlPrefixRedGuarded_resume_congr {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) {α : Sort*}
    (F : ∀ (σ π : Ty (atomicSig ℓ Pt)),
      Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
        [σ, π, .bool] (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ) → α) :
    F (PrefixExecSigmaTy S ℓ Pt) (.opt .nat)
      (hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume =
    F (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).π
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume :=
  (castRed2Finish_eq_phases _ _ _ _).2.2.2.1 F

theorem hndlPrefixRedGuarded_handlePost_congr {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) {α : Sort*}
    (F : ∀ (σ : Ty (atomicSig ℓ Pt)),
      Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
        [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
        (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ) → α) :
    F (PrefixExecSigmaTy S ℓ Pt)
      (hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost =
    F (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost :=
  (castRed2Finish_eq_phases _ _ _ _).2.2.2.2 F

theorem hndlPrefixRedGuarded_finish_eval {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (ρ : Env [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) :
    (hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k).finish.eval ρ =
      (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0)
            (finishPrefixHndlHaltedClampedC (S := S) (ℓ := ℓ) (Pt := Pt)
              (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
              (onlineClampedBudget b) qStart
              (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) (.fst .v0) .v1 .v2)))).eval ρ := by
  dsimp only [hndlPrefixRedGuarded, castRed2Finish, hndlPrefixFinishPure, pureC]
  rw [compUnInl_eval, compUnInl_eval]

/-! ## §0b. Shared Generic AST Transport Lemmas -/

section AstTransport

private def pow8CountE {S₀ : Sig} {O : Ops S₀} (isP : O.Op → Bool) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => pow8CountE isP a
  | _, _, .op o a => (if isP o then 1 else 0) + pow8CountE isP a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => pow8CountE isP a + pow8CountE isP b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .tset a b c | _, _, .foldrB _ a b c =>
      pow8CountE isP a + pow8CountE isP b + pow8CountE isP c

private def pow8CountC {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} (isP : O.Op → Bool) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I₀ Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => pow8CountE isP e
  | _, _, .bind c k => pow8CountC isP c + pow8CountC isP k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      pow8CountE isP b + pow8CountC isP c + pow8CountC isP d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      pow8CountE isP e + pow8CountC isP b
  | _, _, .consumeFirstM _ l p mk => pow8CountE isP l + pow8CountC isP p + pow8CountE isP mk
  | _, _, .foldM _ l z f => pow8CountE isP l + pow8CountE isP z + pow8CountC isP f

private def loopCntE {S₀ : Sig} {O : Ops S₀} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => loopCntE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => loopCntE a + loopCntE b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => 1 + loopCntE a + loopCntE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .tset a b c => loopCntE a + loopCntE b + loopCntE c
  | _, _, .foldrB _ a b c => 1 + loopCntE a + loopCntE b + loopCntE c

private def loopCntC {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} : {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I₀ Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => loopCntE e
  | _, _, .bind c k => loopCntC c + loopCntC k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      loopCntE b + loopCntC c + loopCntC d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      1 + loopCntE e + loopCntC b
  | _, _, .consumeFirstM _ l p mk => 1 + loopCntE l + loopCntC p + loopCntE mk
  | _, _, .foldM _ l z f => 1 + loopCntE l + loopCntE z + loopCntC f

private theorem exprOps_renExpr {S₀ : Sig} {O : Ops S₀} (P : O.Op → Prop)
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    ExprOps P (renExpr ξ e) = ExprOps P e := by
  induction e generalizing Γ₂ <;> simp [renExpr, ExprOps, *]

private theorem compOps_queriesIn_renComp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} (P : O.Op → Prop) (Q : I₀.Tag → Prop)
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I₀ Γ₁ t) :
    CompOps P (renComp ξ c) = CompOps P c ∧ QueriesIn Q (renComp ξ c) = QueriesIn Q c := by
  induction c generalizing Γ₂ <;> simp [renComp, CompOps, QueriesIn, exprOps_renExpr, *]

private theorem renComp_counts {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} (p1 p2 : O.Op → Bool)
    {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O I₀ Γ₁ t) :
    (renComp ξ c).size = c.size ∧ compNodes (renComp ξ c) = compNodes c ∧
    loopCntC (renComp ξ c) = loopCntC c ∧
    pow8CountC p1 (renComp ξ c) = pow8CountC p1 c ∧
    pow8CountC p2 (renComp ξ c) = pow8CountC p2 c ∧
    compSamps (renComp ξ c) = compSamps c := by
  have hE : ∀ {Γ₁ Γ₂ t} (ξ : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t),
      (renExpr ξ e).size = e.size ∧ exprNodes (renExpr ξ e) = exprNodes e ∧
      loopCntE (renExpr ξ e) = loopCntE e ∧
      pow8CountE p1 (renExpr ξ e) = pow8CountE p1 e ∧
      pow8CountE p2 (renExpr ξ e) = pow8CountE p2 e := by
    intro Γ₁ Γ₂ t ξ e
    induction e generalizing Γ₂ <;> simp [renExpr, Expr.size, exprNodes, loopCntE, pow8CountE, *]
  induction c generalizing Γ₂ <;>
    simp [renComp, Comp.size, compNodes, loopCntC, pow8CountC, compSamps, *]

private theorem exprOps_liftE2EExpr {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {PE : (e2eOps ℓ P C K decT encT).Op → Prop}
    {PA : (atomicE2EOps ℓ P C K decT encT).Op → Prop}
    (hOp : ∀ o, PE o → PA (liftE2EOp (Pt := Pt) o))
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) (he : ExprOps PE e) :
    ExprOps PA (liftE2EExpr (Pt := Pt) e) := by
  have hC : ∀ {Γ' t₁ t₂} (h : t₁ = t₂) (e' : Expr (atomicE2EOps ℓ P C K decT encT) Γ' t₁),
      ExprOps PA (castExpr h e') ↔ ExprOps PA e' := fun h _ => by cases h; rfl
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih he
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2
  | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 | findB _ _ _ ih1 ih2
  | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 => exact ⟨ih1 he.1, ih2 he.2.1, ih3 he.2.2⟩
  | op o _ ih => exact (hC _ _).2 ⟨hOp o he.1, (hC _ _).2 (ih he.2)⟩

private theorem compOps_liftSessionComp {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {PE : (e2eOps ℓ P C K decT encT).Op → Prop}
    {PA : (atomicE2EOps ℓ P C K decT encT).Op → Prop}
    (hOp : ∀ o, PE o → PA (liftE2EOp (Pt := Pt) o))
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t)
    (hc : CompOps PE c) :
    CompOps PA (liftSessionComp (Pt := Pt) c) ∧
      (QueriesIn (fun _ => False) c → QueriesIn (fun _ => False) (liftSessionComp (Pt := Pt) c)) := by
  have hCE : ∀ {Γ' t₁ t₂} (h : t₁ = t₂) (e' : Expr (atomicE2EOps ℓ P C K decT encT) Γ' t₁),
      ExprOps PA (castExpr h e') ↔ ExprOps PA e' := fun h _ => by cases h; rfl
  have hCC : ∀ {Γ' t₁ t₂} (h : t₁ = t₂)
      (c' : Comp (atomicE2EOps ℓ P C K decT encT) (e2eSessionTargetIface ℓ Pt) Γ' t₁),
      (CompOps PA (castComp h c') ↔ CompOps PA c') ∧
      (QueriesIn (fun _ => False) (castComp h c') ↔ QueriesIn (fun _ => False) c') :=
    fun h _ => by cases h; exact ⟨Iff.rfl, Iff.rfl⟩
  induction c with
  | ret _ => exact ⟨exprOps_liftE2EExpr hOp _ hc, fun _ => trivial⟩
  | sample _ _ =>
      exact ⟨(hCC _ _).1.2 ((hCE _ _).2 (exprOps_liftE2EExpr hOp _ hc)),
        fun _ => (hCC _ _).2.2 trivial⟩
  | query g _ =>
      cases g <;> exact ⟨(hCC _ _).1.2 ((hCE _ _).2 (exprOps_liftE2EExpr hOp _ hc)), fun h => h.elim⟩
  | bind _ _ ih1 ih2 =>
      have h1 := ih1 hc.1; have h2 := ih2 hc.2
      exact ⟨⟨h1.1, h2.1⟩, fun hq => ⟨h1.2 hq.1, h2.2 hq.2⟩⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      have h1 := ih1 hc.2.1; have h2 := ih2 hc.2.2
      exact ⟨⟨exprOps_liftE2EExpr hOp _ hc.1, h1.1, h2.1⟩, fun hq => ⟨h1.2 hq.1, h2.2 hq.2⟩⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      have h1 := ih hc.2; exact ⟨⟨exprOps_liftE2EExpr hOp _ hc.1, h1.1⟩, h1.2⟩
  | consumeFirstM _ _ _ _ ih =>
      have h1 := ih hc.2.1
      exact ⟨⟨exprOps_liftE2EExpr hOp _ hc.1, h1.1, exprOps_liftE2EExpr hOp _ hc.2.2⟩, h1.2⟩
  | foldM _ _ _ _ ih =>
      have h1 := ih hc.2.2
      exact ⟨⟨exprOps_liftE2EExpr hOp _ hc.1, exprOps_liftE2EExpr hOp _ hc.2.1, h1.1⟩, h1.2⟩

private theorem liftSessionComp_counts {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (p1E p2E : (e2eOps ℓ P C K decT encT).Op → Bool)
    (p1A p2A : (atomicE2EOps ℓ P C K decT encT).Op → Bool)
    (hp1 : ∀ o, p1A (liftE2EOp (Pt := Pt) o) = p1E o)
    (hp2 : ∀ o, p2A (liftE2EOp (Pt := Pt) o) = p2E o)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) Γ t) :
    (liftSessionComp (Pt := Pt) c).size = c.size ∧
    compNodes (liftSessionComp (Pt := Pt) c) = compNodes c ∧
    loopCntC (liftSessionComp (Pt := Pt) c) = loopCntC c ∧
    pow8CountC p1A (liftSessionComp (Pt := Pt) c) = pow8CountC p1E c ∧
    pow8CountC p2A (liftSessionComp (Pt := Pt) c) = pow8CountC p2E c ∧
    compSamps (liftSessionComp (Pt := Pt) c) = compSamps c := by
  have hCE : ∀ {Γ' t₁ t₂} (h : t₁ = t₂) (e' : Expr (atomicE2EOps ℓ P C K decT encT) Γ' t₁),
      (castExpr h e').size = e'.size ∧ exprNodes (castExpr h e') = exprNodes e' ∧
      loopCntE (castExpr h e') = loopCntE e' ∧
      pow8CountE p1A (castExpr h e') = pow8CountE p1A e' ∧
      pow8CountE p2A (castExpr h e') = pow8CountE p2A e' :=
    fun h _ => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hCC : ∀ {Γ' t₁ t₂} (h : t₁ = t₂)
      (c' : Comp (atomicE2EOps ℓ P C K decT encT) (e2eSessionTargetIface ℓ Pt) Γ' t₁),
      (castComp h c').size = c'.size ∧ compNodes (castComp h c') = compNodes c' ∧
      loopCntC (castComp h c') = loopCntC c' ∧
      pow8CountC p1A (castComp h c') = pow8CountC p1A c' ∧
      pow8CountC p2A (castComp h c') = pow8CountC p2A c' ∧
      compSamps (castComp h c') = compSamps c' :=
    fun h _ => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hLE : ∀ {Γ' t'} (e' : Expr (e2eOps ℓ P C K decT encT) Γ' t'),
      (liftE2EExpr (Pt := Pt) e').size = e'.size ∧
      exprNodes (liftE2EExpr (Pt := Pt) e') = exprNodes e' ∧
      loopCntE (liftE2EExpr (Pt := Pt) e') = loopCntE e' ∧
      pow8CountE p1A (liftE2EExpr (Pt := Pt) e') = pow8CountE p1E e' ∧
      pow8CountE p2A (liftE2EExpr (Pt := Pt) e') = pow8CountE p2E e' := by
    intro Γ' t' e'
    induction e' with
    | var _ | unit | bool _ | nat _ | none | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | op o _ ih =>
        have hSz : (atomicE2EOps ℓ P C K decT encT).opSize (liftE2EOp (Pt := Pt) o) =
            (e2eOps ℓ P C K decT encT).opSize o := by
          rcases o with opP | (opCC | opC)
          · cases opP <;> rfl
          · cases opCC <;> rfl
          · cases opC <;> rfl
        simp [liftE2EExpr, hCE, Expr.size, exprNodes, loopCntE, pow8CountE, hp1, hp2, hSz, ih]
    | _ => simp [liftE2EExpr, Expr.size, exprNodes, loopCntE, pow8CountE, *]
  induction c with
  | query g _ =>
      cases g <;> simp [liftSessionComp, hCC, hCE, hLE, Comp.size, compNodes, loopCntC, pow8CountC, compSamps]
  | _ => simp [liftSessionComp, Comp.size, compNodes, loopCntC, pow8CountC, compSamps, *]

private theorem queriesIn_compUnInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {P : I₀.Tag → Prop} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I₀ Γ t)
      (hc : CompOps IsInlOp c), QueriesIn P c → QueriesIn P (compUnInl c hc)
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, _, hq => hq
  | _, _, .bind c k, hc, hq => ⟨queriesIn_compUnInl c hc.1 hq.1, queriesIn_compUnInl k hc.2 hq.2⟩
  | _, _, .ite _ c d, hc, hq | _, _, .caseOpt _ c d, hc, hq | _, _, .caseSum _ c d, hc, hq =>
      ⟨queriesIn_compUnInl c hc.2.1 hq.1, queriesIn_compUnInl d hc.2.2 hq.2⟩
  | _, _, .iter _ _ b, hc, hq | _, _, .findM _ _ b, hc, hq | _, _, .anyM _ _ b, hc, hq
  | _, _, .mapM _ _ b, hc, hq => queriesIn_compUnInl b hc.2 hq
  | _, _, .consumeFirstM _ _ p _, hc, hq => queriesIn_compUnInl p hc.2.1 hq
  | _, _, .foldM _ _ _ f, hc, hq => queriesIn_compUnInl f hc.2.2 hq

private theorem queriesIn_mono {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {P Q : I₀.Tag → Prop} (hPQ : ∀ g, P g → Q g) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I₀ Γ t), QueriesIn P c → QueriesIn Q c
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query g _, h => hPQ g h
  | _, _, .bind c k, h => ⟨queriesIn_mono hPQ c h.1, queriesIn_mono hPQ k h.2⟩
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h =>
      ⟨queriesIn_mono hPQ c h.1, queriesIn_mono hPQ d h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h
  | _, _, .mapM _ _ b, h | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      queriesIn_mono hPQ b h

end AstTransport

/-! ## §1. Finish `QueriesIn isPow8Tag`, `QueriesIn e2eActiveTag`, `CompOps`, & Cost -/

section FinishTagsAndCost

private def isPbOrPow8E2EOpH {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem} {Pt : Type}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → Prop
  | .inl (.pbytesEq _ _) | .inr (.inr .pow8) => True
  | _ => False

private def isPureOrPow8AtomicOpH {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ P C K decT encT).Op → Prop
  | .inl (.inl _) | .inr (.inr (.inr (.inr .pow8))) => True
  | _ => False

private theorem finishPrefixHndlClampedC_ops_pbOrPow8 {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart qTot : ℕ) :
    CompOps (isPbOrPow8E2EOpH (ℓ := ℓ) (P := P) (C := C) (K := K) (Pt := Pt) (decT := decT) (encT := encT))
      (finishPrefixHndlClampedC (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) qStart qTot
        (Γ := [.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)]) (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))) := by
  have hOpt : ∀ {Γ'} (a b : Expr (e2eOps ℓ P C K decT encT) Γ' (.opt (CryptoVerification.E2E.Costed.PB 32))),
      ExprOps isPbOrPow8E2EOpH a → ExprOps isPbOrPow8E2EOpH b → ExprOps isPbOrPow8E2EOpH (optPow8EqE a b) := by
    intro Γ' a b ha hb
    dsimp only [optPow8EqE, eLet, eCaseOpt, isNoneE, e2ePureOp, e2eCryptoOp,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
      ExprOps, isPbOrPow8E2EOpH]
    repeat (first | exact trivial | exact ha | exact hb | constructor)
  have hKP : ∀ {Γ'} (s : Expr (e2eOps ℓ P C K decT encT) Γ' (e2eInitiatorEntryTy ℓ S))
      (r : Expr (e2eOps ℓ P C K decT encT) Γ' (e2eRespEntryTy ℓ S)),
      ExprOps isPbOrPow8E2EOpH s → ExprOps isPbOrPow8E2EOpH r → ExprOps isPbOrPow8E2EOpH (keyIndPartnerE s r) := by
    intro Γ' s r hs hr
    dsimp only [keyIndPartnerE, eLet]
    let Δ := (.prod (e2eInitiatorEntryTy ℓ S) (e2eRespEntryTy ℓ S)) :: Γ'
    have hO := hOpt (Γ' := Δ) (iePeerOpk (.fst (.var .zero))) (reOpk (.snd (.var .zero)))
      (by simp only [iePeerOpk, ExprOps]) (by simp only [reOpk, ExprOps])
    dsimp only [iePeerIk, iePeerSpk, iePeerPq, ieHdr, reIk, reSpk, rePq, reHdr, hdrIkA, hdrEkA,
      hdrKemCt, e2ePureOp, e2eCryptoOp, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
      ExprOps, isPbOrPow8E2EOpH] at hO ⊢
    repeat (first | exact trivial | exact hs | exact hr | exact hO | constructor)
  have hWon : ∀ {Γ'} (nI : ℕ) (σ : Expr (e2eOps ℓ P C K decT encT) Γ' (e2eDrvStateTy S ℓ))
      (b : Expr (e2eOps ℓ P C K decT encT) Γ' .bool),
      ExprOps isPbOrPow8E2EOpH σ → ExprOps isPbOrPow8E2EOpH b → ExprOps isPbOrPow8E2EOpH (drvWonE nI σ b) := by
    intro Γ' nI σ b hσ hb
    dsimp only [drvWonE, drvInsts, miGs, gsB, gsWin, eLet, eAny, eCaseOpt, boolEqE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
      ExprOps]
    repeat (first | exact trivial | exact hσ | exact hb | constructor)
  dsimp only [finishPrefixHndlClampedC, drvPaused, drvSt, boolXorE, testedInitSessionsFreshHndlE,
    isKeyIndInitStillFreshHndlE, eLet, eAny, orE, stSess, stResp, ieTested, ieFresh, iePqHon,
    ieRev, reSendHon, reRev, Expr.v0, Expr.v1, Expr.v2,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step]
  dsimp only [CompOps, ExprOps]
  repeat (first | exact trivial | exact hKP _ _ trivial trivial | exact hWon _ _ _ trivial trivial | constructor)

private theorem guardPurePrefixRed2_queriesIn134 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (P : I.Tag → Prop)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (h0 : QueriesIn P Rp.init ∧ QueriesIn P Rp.chDone ∧ QueriesIn P Rp.resume ∧ QueriesIn P Rp.finish) :
    QueriesIn P (guardPurePrefixRed2 S ℓ w Rp).init ∧
    QueriesIn P (guardPurePrefixRed2 S ℓ w Rp).chDone ∧
    QueriesIn P (guardPurePrefixRed2 S ℓ w Rp).resume :=
  ⟨h0.1, h0.2.1, h0.2.2.1⟩

private theorem finishPrefixHndlHaltedClampedC_ops {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (b : QueryBudget) (qStart : ℕ)
    {PE : (e2eOps ℓ P C K decT encT).Op → Prop} {PA : (atomicE2EOps ℓ P C K decT encT).Op → Prop}
    (hOp : ∀ o, PE o → PA (liftE2EOp (Pt := Pt) o))
    (hRaw : CompOps PE (finishPrefixHndlClampedC (S := S) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
      qStart b.q_total (Γ := [.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)])
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (drvTy S ℓ Pt))
    (bOutE flipE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .bool)
    (hσ : ExprOps PA σE) (hb : ExprOps PA bOutE) (hf : ExprOps PA flipE) :
    CompOps PA (finishPrefixHndlHaltedClampedC b qStart σE bOutE flipE) ∧
      QueriesIn (fun _ => False) (finishPrefixHndlHaltedClampedC b qStart σE bOutE flipE) := by
  let cRaw := finishPrefixHndlClampedC (S := S) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
    qStart b.q_total (Γ := [.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)])
    (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))
  have hQ0 : QueriesIn (fun _ => False) cRaw := by
    dsimp only [cRaw, finishPrefixHndlClampedC, QueriesIn]; exact ⟨trivial, trivial, ⟨trivial, trivial⟩, trivial⟩
  have hL := compOps_liftSessionComp hOp cRaw hRaw
  dsimp only [finishPrefixHndlHaltedClampedC, lift1Comp, wk1Comp]
  have hR := compOps_queriesIn_renComp PA (fun _ => False)
    (fun {u} => wk1Ren (Γ := Γ) (t := u)) (liftSessionComp (Pt := Pt) cRaw)
  exact ⟨⟨⟨hσ, ⟨hb, hf⟩⟩, hR.1.symm ▸ hL.1⟩, ⟨trivial, hR.2.symm ▸ hL.2 hQ0⟩⟩

theorem hndlPrefixRedGuarded_queriesIn_isPow8Tag {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k
    QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.init ∧
    QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.chDone ∧
    QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.resume ∧
    QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) Rp'.finish := by
  have hG : QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0)
        (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).init ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0)
        (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).chDone ∧
      QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0)
        (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume :=
    guardPurePrefixRed2_queriesIn134 S ℓ w (@isPow8Tag ℓ Pt _ MP w hw0)
      (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)
      (haltedPurePrefixRed2Sat_queriesIn_isPow8Tag S ℓ MP qep w hw0 b qStart qDR qInst k)
  have hFin := finishPrefixHndlHaltedClampedC_ops (S := S) (ℓ := ℓ) (Pt := Pt)
    (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
    (b := onlineClampedBudget b) (qStart := qStart)
    (PE := isPbOrPow8E2EOpH) (PA := isPureOrPow8AtomicOpH)
    (fun o ho => match o with
      | .inl _ => trivial
      | .inr (.inl _) => ho.elim
      | .inr (.inr c) => by cases c <;> trivial)
    (finishPrefixHndlClampedC_ops_pbOrPow8 qStart (onlineClampedBudget b).q_total)
    (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) (.fst .v0) .v1 .v2 trivial trivial trivial
  have hOpImp : ∀ o (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true),
      isPureOrPow8AtomicOpH o → @isPow8Tag ℓ Pt _ MP w hw0 (.inl (.inl ⟨o, ho⟩)) := by
    intro o ho hp
    rcases o with (_ | _) | (_ | _ | (_ | op))
    · exact Bool.noConfusion ho
    · exact hp.elim
    · exact hp.elim
    · exact hp.elim
    · exact hp.elim
    · cases op <;> simp [isPureOrPow8AtomicOpH] at hp; trivial
  have hI := (queriesIn_inlR _ _ _).2 (queriesIn_liftC (fun _ hs => Bool.noConfusion hs) _
    (CompOps.mono (fun o hp ho => hOpImp o ho hp) _ ((compOps_reSampC _ _ _).2 hFin.1))
    (queriesIn_mono (fun _ hf => hf.elim) _ ((queriesIn_reSampC _ _ _).2 hFin.2)))
  have hFinQ : QueriesIn (@isPow8Tag ℓ Pt _ MP w hw0) (hndlPrefixFinishPure S ℓ MP w hw0 b qStart) := by
    dsimp only [hndlPrefixFinishPure]
    exact queriesIn_compUnInl _ _ (queriesIn_compUnInl _ _ hI)
  dsimp only [hndlPrefixRedGuarded]
  exact castRed2Finish_queriesIn4
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k)
    (haltedPurePrefixRed2Guarded_sigma_eq S ℓ MP qep w hw0 b qStart qDR qInst k)
    (haltedPurePrefixRed2Guarded_pi_eq S ℓ MP qep w hw0 b qStart qDR qInst k)
    (hndlPrefixFinishPure S ℓ MP w hw0 b qStart) hG hFinQ

theorem hndlPrefixRedGuarded_queriesIn_active {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    RedQueriesIn2 e2eActiveTag (hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k) := by
  have hCls := haltedPurePrefixRed2Guarded_queriesIn_active S ℓ MP qep w hw0 b qStart qDR qInst k
  have hPow := (hndlPrefixRedGuarded_queriesIn_isPow8Tag S ℓ MP qep w hw0 b qStart qDR qInst k).2.2.2
  have hImp : ∀ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      @isPow8Tag ℓ Pt _ MP w hw0 g → e2eActiveTag g := by
    rintro ((⟨(_ | _) | (_ | _ | (_ | op)), ho⟩ | (_ | _)) | _) hg
    · exact hg.elim
    · exact hg.elim
    · exact hg.elim
    · exact hg.elim
    · exact hg.elim
    · cases op <;> first | exact hg.elim | rfl
    · exact hg.elim
    · exact hg.elim
    · exact hg.elim
  exact castRed2Finish_redQueriesIn2 _ _ _ _ hCls (queriesIn_mono hImp _ hPow)

private def noLitAtomicOpH {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ P C K decT encT).Op → Prop
  | .inl (.inl (.pbytesLit _ _)) | .inl (.inl (.bytesLit _ _)) => False
  | _ => True

private theorem compOps_noLit_pureC {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicE2EOps ℓ P C K decT encT) I₀ Γ t) (hp : CompOps IsPureE2EOp c),
      CompOps noLitAtomicOpH c →
      CompOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) (pureC c hp) := by
  have hOp : ∀ o : AtomicPureOp,
      (match o with | .pbytesLit _ _ | .bytesLit _ _ => False | _ => True) →
      (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap := by
    intro o h; cases o <;> try (dsimp [atomicPureOps, AtomicPureOp.opSize, compOpSizeCap]; decide)
    all_goals exact h.elim
  have hE : ∀ {Γ t} (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (hp : ExprOps IsPureE2EOp e),
      ExprOps noLitAtomicOpH e →
      ExprOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
        (exprUnInl (exprUnInl e (exprOps_isInl_of_pure e hp).1)
          (exprOps_exprUnInl e (exprOps_isInl_of_pure e hp).1 (exprOps_isInl_of_pure e hp).2)) := by
    intro Γ t e
    induction e with
    | var _ | unit | bool _ | nat _ | none | nil => intro _ _; trivial
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
    | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => intro hp h; exact ih hp h
    | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2
    | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
    | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 | findB _ _ _ ih1 ih2
    | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 => intro hp h; exact ⟨ih1 hp.1 h.1, ih2 hp.2 h.2⟩
    | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
    | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
        intro hp h; exact ⟨ih1 hp.1 h.1, ih2 hp.2.1 h.2.1, ih3 hp.2.2 h.2.2⟩
    | op o _ ih =>
        intro hp h; rcases o with (op | _) | _
        · exact ⟨hOp op (by cases op <;> exact h.1), ih hp.2 h.2⟩
        · exact hp.1.elim
        · exact hp.1.elim
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => intro hp h; exact hE _ hp h
  | bind _ _ ih1 ih2 => intro hp h; exact ⟨ih1 hp.1 h.1, ih2 hp.2 h.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro hp h; exact ⟨hE _ hp.1 h.1, ih1 hp.2.1 h.2.1, ih2 hp.2.2 h.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      intro hp h; exact ⟨hE _ hp.1 h.1, ih hp.2 h.2⟩
  | consumeFirstM _ _ _ _ ih => intro hp h; exact ⟨hE _ hp.1 h.1, ih hp.2.1 h.2.1, hE _ hp.2.2 h.2.2⟩
  | foldM _ _ _ _ ih => intro hp h; exact ⟨hE _ hp.1 h.1, hE _ hp.2.1 h.2.1, ih hp.2.2 h.2.2⟩

theorem hndlPrefixRedGuarded_opSize_le_cap {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO))
      nIO) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      (hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) := by
  intro qDR qInst
  have hCls := haltedPurePrefixRed2Guarded_opSize_le_cap S ℓ MP qep w nIO hWin b qStart qs hk hW
  dsimp only [hndlPrefixRedGuarded]
  refine castRed2Finish_red2Ops _ _ _ _ hCls ?_
  have hNoLitFin := (finishPrefixHndlHaltedClampedC_ops (S := S) (ℓ := ℓ) (Pt := Pt)
    (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
    (b := onlineClampedBudget b) (qStart := qStart)
    (PE := isPbOrPow8E2EOpH) (PA := noLitAtomicOpH)
    (fun o ho => match o with
      | .inl opP => by cases opP <;> trivial
      | .inr (.inl _) => ho.elim
      | .inr (.inr c) => by cases c <;> trivial)
    (finishPrefixHndlClampedC_ops_pbOrPow8 qStart (onlineClampedBudget b).q_total)
    (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) (.fst .v0) .v1 .v2 trivial trivial trivial).1
  have hNoLitPost : ∀ o io, modelRawTbl ℓ Pt (SessG ℓ) MP o = some io → ExprOps noLitAtomicOpH io.post := by
    rintro ((_ | os) | (oc | ok | om | oe)) io ho
    · cases ho
    · cases os <;> simp [modelRawTbl, e2eRawTbl] at ho <;> cases ho <;> trivial
    · cases oc <;> simp [modelRawTbl, e2eRawTbl] at ho <;> cases ho <;> trivial
    · cases ok <;> simp [modelRawTbl, e2eRawTbl] at ho <;> cases ho <;> trivial
    · cases om <;> simp [modelRawTbl, e2eRawTbl] at ho <;> cases ho <;> trivial
    · cases oe <;> simp [modelRawTbl, e2eRawTbl] at ho <;> cases ho <;> trivial
  dsimp only [hndlPrefixFinishPure]
  exact compOps_noLit_pureC _ _ ((compOps_inlR _ _ _).2 (compOps_liftC (tblPostOps_of_some hNoLitPost) _
    (CompOps.mono (fun _ h => Or.inr h) _ ((compOps_reSampC _ _ _).2 hNoLitFin))))

theorem hndlPrefixRedRaw_finish_cost_le {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (hndlPrefixRedRaw S ℓ P C K qep decT encT b qStart qDR qInst k).finish.cost ≤
      ((redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k).finish.cost := by
  change (finishPrefixHndlHaltedClampedC (S := S) (ℓ := ℓ) (Pt := Pt)
      (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (onlineClampedBudget b) qStart
      (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) (.fst .v0) .v1 .v2).cost ≤
    (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedC
      (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (onlineClampedBudget b) qStart
      (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) (.fst .v0) .v1 .v2).cost
  dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.finishPrefixHaltedClampedC,
    finishPrefixHndlHaltedClampedC]
  rw [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp_cost,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp_cost]
  dsimp only [Computational.Proofs.E2E.Dsl.FreshnessSim.finishPrefixClampedC,
    finishPrefixHndlClampedC, Comp.cost]
  let nAdv := (onlineClampedBudget b).q_total
  let nId := min nAdv S.N_id
  let nSpk := min nAdv S.N_spk_tot
  let nSend := min nAdv S.N_send_tot
  let nRecv := min nAdv S.N_recv_tot
  let nInst := min qStart nSend
  let Γ0 : List (Ty (e2eSig ℓ)) :=
    e2eInitiatorEntryTy ℓ S :: e2eKeyIndStateTy ℓ S ::
      (e2eDrvStateTy S ℓ).prod (.prod .bool .bool) ::
      [(e2eDrvStateTy S ℓ).prod (.prod .bool .bool)]
  have hBody :
      (isKeyIndInitStillFreshHndlE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) nRecv (Γ := Γ0) (stResp (.var (.succ .zero))) (.var .zero)).cost ≤
      (Computational.Proofs.E2E.Dsl.FreshnessSim.isKeyIndInitStillFreshE
        (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        nId nSpk nRecv (Γ := Γ0)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stPrin (.var (.succ .zero)))
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stSpk (.var (.succ .zero)))
        (stResp (.var (.succ .zero))) (.var .zero)).cost := by
    simp only [isKeyIndInitStillFreshHndlE,
      Computational.Proofs.E2E.Dsl.FreshnessSim.isKeyIndInitStillFreshE,
      Computational.Proofs.E2E.Dsl.FreshnessSim.keyIndInitCorrClauseE,
      eLet, eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stPrin,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stSpk,
      stResp, ieFresh, iePqHon, ieRev, reSendHon, reRev, orE, Expr.cost, Nat.reduceAdd]
    have hKP :
        (keyIndPartnerE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (Γ := e2eRespEntryTy ℓ S :: (Ty.list (e2eRespEntryTy ℓ S)).prod (e2eInitiatorEntryTy ℓ S) :: Γ0)
          (.snd (.var (.succ .zero))) (.var .zero)).cost ≤
        (keyIndPartnerE (ℓ := ℓ) (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
          (Γ := e2eRespEntryTy ℓ S ::
            (Ty.list (.prod .nat Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2ePrincipalEntryTy)).prod
              ((Ty.list (.prod (.prod .nat .nat)
                  Computational.Proofs.E2E.Dsl.PqxdhSimTypes.e2eSpkBundleEntryTy)).prod
                ((Ty.list (e2eRespEntryTy ℓ S)).prod (e2eInitiatorEntryTy ℓ S))) :: Γ0)
          (.snd (.snd (.snd (.var (.succ .zero))))) (.var .zero)).cost := by
      simp only [keyIndPartnerE, optPow8EqE, eLet, eCaseOpt, isNoneE, ieHdr, iePeerIk, iePeerSpk,
        iePeerOpk, iePeerPq, reHdr, reIk, reSpk, reOpk, rePq, hdrIkA, hdrEkA, hdrKemCt,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk, e2eCryptoOp, e2ePureOp, Expr.cost]
      omega
    have hM := Nat.mul_le_mul_left nRecv (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right hKP 1) 1) 22) 1) 1) 1) 1)
    omega
  dsimp only [Expr.cost, testedInitSessionsFreshHndlE,
    Computational.Proofs.E2E.Dsl.FreshnessSim.testedInitSessionsFreshE,
    eLet, eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step, stSess, ieTested]
  have hMul := Nat.mul_le_mul_left nInst (Nat.add_le_add_right (Nat.add_le_add_right hBody 1) 1)
  dsimp only [nInst, nSend, nId, nSpk, nRecv, nAdv] at hMul
  omega

theorem hndlPrefixRedGuarded_finish_cost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k).finish.cost ≤
      122 * ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).prefixRed k).finish.cost := by
  have h0 := hndlPrefixRedRaw_finish_cost_le (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
    MP.sp.decT MP.sp.encT b qStart qDR qInst k
  let c0 := finishPrefixHndlHaltedClampedC (S := S) (ℓ := ℓ) (Pt := Pt)
    (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
    (onlineClampedBudget b) qStart (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) (.fst .v0) .v1 .v2
  have hL := (liftC_cost_le60 (I := e2eSessionTargetIfaceR ℓ Pt w hw0) (Emb := modelE ℓ Pt (SessG ℓ))
    (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl _)
    (atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (modelRawTbl_postLe60 ℓ Pt (SessG ℓ) MP) (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c0)).2
  have hInlR : ∀ {ι : Type} {T : OracleSpec.{0, 0} ι} (I₀ : Iface (atomicSig ℓ Pt) T)
      {Γ t} (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I₀ Γ t)
      (Rt : RestQ (atomicSig ℓ Pt) T), (Comp.inlR I₀ Rt c).cost = c.cost := by
    intro ι T I₀ Γ t c Rt; induction c with | query _ _ => rfl | _ => simp_all [Comp.inlR, Comp.cost]
  have hEq : (hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k).finish.cost =
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c0)).cost := by
    dsimp only [hndlPrefixRedGuarded, castRed2Finish, hndlPrefixFinishPure, pureC]
    exact (compUnInl_cost _ _).trans ((compUnInl_cost _ _).trans (hInlR _ _ _))
  rw [hEq]
  exact hL.trans ((congrArg (122 * ·) (cost_reSampC (e2eSessionReSampFn ℓ Pt w hw0) c0)).le.trans
    (Nat.mul_le_mul_left 122 h0))

end FinishTagsAndCost

/-! ## §2. `SOKPre` & `compFitsW` on `hndlPrefixRedGuarded.finish` -/

section FinishFitsW

private theorem sokPre_optPow8EqE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {b₁ b₂ : ℕ}
    {xE yE : E2EExprS ℓ MP Γ (.opt (CryptoVerification.E2E.Costed.PB 32))}
    (hx : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) xE))
      (show Shp (.opt (_root_.ReductionDsl.PB (ℓ := ℓ) (Pt := Pt) 32)) from wireTightBaseShp ℓ b₁ (.pbytes 32)))
    (hy : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) yE))
      (show Shp (.opt (_root_.ReductionDsl.PB (ℓ := ℓ) (Pt := Pt) 32)) from wireTightBaseShp ℓ b₂ (.pbytes 32)))
    (_hb₁ : b₁ ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17)
    (_hb₂ : b₂ ≤ 9 * sessionIOBound ℓ qep n + 2 ^ 17) :
    SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) (optPow8EqE xE yE))) () := by
  have hnIO18 := H.hnIO_18
  unfold optPow8EqE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk]
  exact sokPre_e2e_letE (sokPre_e2e_pair hx hy) (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)

private theorem sokPre_keyIndPartnerE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
    {sE : E2EExprS ℓ MP Γ (e2eInitiatorEntryTy ℓ S)}
    {rE : E2EExprS ℓ MP Γ (e2eRespEntryTy ℓ S)}
    (hs : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) sE))
      (initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt))
    (hr : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) rE))
      (respEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)) :
    SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) (keyIndPartnerE sE rE))) () := by
  have hnIO18 := H.hnIO_18
  unfold keyIndPartnerE
  dsimp only [eLet, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk]
  refine sokPre_e2e_letE (sokPre_e2e_pair hs hr) ?_
  refine sokPre_e2e_and (sokPre_e2e_and (sokPre_e2e_and (sokPre_e2e_and
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
      (sokPre_optPow8EqE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac) (by omega) (by omega)))
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial))
    (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)

private theorem sokPre_drvWonE {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)} {nInst u : ℕ}
    {σE : E2EExprS ℓ MP Γ (e2eDrvStateTy S ℓ)} {bE : E2EExprS ℓ MP Γ .bool}
    (hnInstFit : Fits w nInst)
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) σE))
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hbE : SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) bE)) ()) :
    SOKPre w ℓ capS MP H.hw0 ε (.ret (liftE2EExpr (Pt := Pt) (drvWonE nInst σE bE))) () := by
  unfold drvWonE
  dsimp only [eLet, eAny, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step]
  exact sokPre_e2e_letE (sokPre_e2e_pair hσ hbE)
    (sokPre_e2e_anyB hnInstFit (by e2e_proj_tac)
      (sokPre_e2e_caseOpt (by e2e_proj_tac)
        (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
        (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold boolEqE gsB gsWin; e2e_lin_tac) trivial)))

section
attribute [local irreducible] liftC reSampC compFitsW
  Computational.Proofs.WordRAM.Compile.Interface.wireEval
  Computational.Proofs.WordRAM.Compile.Interface.gsupp

private theorem sokPre_finishPrefixHndlHaltedClampedC {S : Setup} {ℓ qep w n capS : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
    (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {b' : QueryBudget} {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {u : ℕ}
    {σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt)}
    {bOutE flipE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool}
    (hb' : b'.q_total ≤ b.q_total)
    (_hu : u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2)
    (hσ : SOKPre w ℓ capS MP H.hw0 ε (.ret σE)
      (drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u))
    (hbOut : SOKPre w ℓ capS MP H.hw0 ε (.ret bOutE) ())
    (hflip : SOKPre w ℓ capS MP H.hw0 ε (.ret flipE) ()) :
    SOKPre w ℓ capS MP H.hw0 ε (finishPrefixHndlHaltedClampedC b' qStart σE bOutE flipE) () := by
  have hnSend : Fits w (min b'.q_total S.N_send_tot) :=
    H.fits_linear (by have := Nat.min_le_left b'.q_total S.N_send_tot; omega)
  have hnInst : Fits w (min qStart (min b'.q_total S.N_send_tot)) :=
    H.fits_linear (by have := Nat.min_le_left qStart (min b'.q_total S.N_send_tot); omega)
  have hnRecvFit : Fits w (min b'.q_total S.N_recv_tot) :=
    H.fits_linear (by have := Nat.min_le_left b'.q_total S.N_recv_tot; omega)
  unfold finishPrefixHndlHaltedClampedC finishPrefixHndlClampedC
  refine sokPre_lift1Comp (sokPre_ret_pair hσ (sokPre_ret_pair hbOut hflip)) ?_
  dsimp only [Expr.v0, Expr.v1]
  refine sokPre_sess_bind (by e2e_proj_tac)
    (sokPre_sess_ite (H.sokPre_e2e MP hcap8ℓ hcapFit (by e2e_lin_tac) trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial) (sokPre_sess_ite ?_ ?_ ?_))
  · refine sokPre_e2e_not ?_
    unfold testedInitSessionsFreshHndlE
    dsimp only [eLet, eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step]
    refine sokPre_e2e_letE (by e2e_proj_tac)
      (sokPre_e2e_not (sokPre_e2e_anyB
        (Sl := (min (min b'.q_total S.N_send_tot) (4 * u),
          initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)) hnInst ?_ ?_))
    · exact sokPre_filterFoldrB (L := 4 * u) (Sel := initEntryStepShp S ℓ (sessionIOBound ℓ qep n) Pt)
        MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit rfl rfl hnSend (by e2e_proj_tac)
        (fun _ _ => H.sokPre_e2e (Γ := _ :: _ :: _) MP hcap8ℓ hcapFit (by unfold ieTested; e2e_lin_tac) trivial)
    · refine sokPre_e2e_not ?_
      unfold isKeyIndInitStillFreshHndlE
      dsimp only [eLet, eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step]
      exact sokPre_e2e_letE (sokPre_e2e_pair (by e2e_proj_tac) (by e2e_proj_tac))
        (sokPre_e2e_and
          (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold ieFresh iePqHon ieRev; e2e_lin_tac) trivial)
          (sokPre_e2e_not (sokPre_e2e_anyB hnRecvFit (by e2e_proj_tac)
            (sokPre_e2e_not (sokPre_e2e_or
              (sokPre_e2e_not (sokPre_keyIndPartnerE MP H hcap8ℓ hcapFit (by e2e_proj_tac) (by e2e_proj_tac)))
              (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold reSendHon reRev; e2e_lin_tac) trivial))))))
  · exact sokPre_sess_bind (Sa := ())
      (sokPre_sample_e2e_aux MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit .bool .unit trivial trivial trivial)
      (H.sokPre_e2e MP hcap8ℓ hcapFit (by unfold boolXorE; e2e_lin_tac) trivial)
  · dsimp only [liftSessionComp]
    exact sokPre_e2e_boolXorE
      (sokPre_e2e_ite
        (sokPre_drvWonE MP H hcap8ℓ hcapFit hnInst (by e2e_proj_tac) (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial))
        (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial)
        (sokPre_e2e_ite
          (sokPre_drvWonE MP H hcap8ℓ hcapFit hnInst (by e2e_proj_tac) (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial))
          (H.sokPre_e2e MP hcap8ℓ hcapFit trivial trivial) (by e2e_proj_tac)))
      (by e2e_proj_tac)

end

theorem hndlPrefixRedGuarded_finish_compFitsW {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hPtW : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := prefixQTot b qStart qs
    let A := prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) nIO
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    ∀ m s (bOut y : Bool), m ≤ qTot →
      PrefixReach2 S ℓ nIO b qStart qTot m s →
      compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rp'.finish (.cons s (.cons bOut (.cons y .nil))) := by
  intro nIO qDR qInst qTot A Rp' m s bOut y hm hR2
  have H := prefixHeadroom_of_hyps S ℓ qep w n hS hWin b qStart qs hPtW hW
  have h2q191 : 2 * qTot + 2 ≤ 2 ^ 191 := by
    have := four_qTot_add_five_le_144 H
    have h144 : (2 ^ 144 : ℕ) ≤ 2 ^ 191 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have hu : qTot + 1 + (qTot - m) ≤ 2 * qTot + 2 := by omega
  have hSOK : SOKPre w ℓ nIO MP (hwPos hWin)
      (.cons (prefixStepShp S ℓ Pt qStart nIO (qTot + 1 + (qTot - m))) (.cons () (.cons () .nil)))
      (hndlPrefixRedRaw S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst k).finish () := by
    dsimp only [hndlPrefixRedRaw, Expr.v0, Expr.v1, Expr.v2]
    exact sokPre_finishPrefixHndlHaltedClampedC MP H H.cap8ℓ H.hnIO_fit (Nat.min_le_right _ _) hu
      (sokPre_ret_fst (sokPre_var MP H.hw0 _ .zero))
      (sokPre_var MP H.hw0 _ (.succ .zero)) (sokPre_var MP H.hw0 _ (.succ (.succ .zero)))
  have h1 := (prefixReach2_iff S ℓ nIO b qStart qTot m s).1 hR2
  have hSatG := satG_prefixStepShp_of_reach hS (by omega) h1.1 h1.2.2
  have hLow := (hSOK (.cons s (.cons bOut (.cons y .nil)))
    ⟨valFitsW_prefixStepShp H hu hSatG, trivial, trivial, trivial⟩ ⟨hSatG, trivial, trivial, trivial⟩).1
  have hInlR := (compFitsW_inlR _ _ w (aEnc ℓ Pt) A _ _).2 hLow
  dsimp only [Rp', hndlPrefixRedGuarded, castRed2Finish, hndlPrefixFinishPure, pureC]
  exact (compFitsW_compUnInl w (aEnc ℓ Pt) A _ _ _).2 ((compFitsW_compUnInl w (aEnc ℓ Pt) A _ _ _).2 hInlR)

end FinishFitsW

/-! ## §3. `exactX` Bound (`cXF = 2000`) on `hndlPrefixRedGuarded.finish` -/

section FinishExactX

private theorem castExpr_eq_self {S₀ : Sig} {O₀ : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (h : t = t) (e : Expr O₀ Γ t) : castExpr h e = e := by
  cases Subsingleton.elim h rfl; rfl

private theorem castExpr_pow8_cod {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      ((atomicE2EOps ℓ P C K decT encT).cod (liftE2EOp (Pt := Pt) (.inr (.inr .pow8))))) :
    castExpr (liftE2EOp_cod (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr .pow8))).symm e = e := castExpr_eq_self _ e

private theorem castExpr_pow8_dom {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (liftTy (Pt := Pt) ((e2eOps ℓ P C K decT encT).dom (.inr (.inr .pow8))))) :
    castExpr (liftE2EOp_dom (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inr (.inr .pow8))) e = e := castExpr_eq_self _ e

private theorem castExpr_pbytesEq_cod {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (m₁ m₂ : ℕ+) {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      ((atomicE2EOps ℓ P C K decT encT).cod (liftE2EOp (Pt := Pt) (.inl (.pbytesEq m₁ m₂))))) :
    castExpr (liftE2EOp_cod (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (.inl (.pbytesEq m₁ m₂))).symm e = e := castExpr_eq_self _ e

private theorem espec_pow8Eq32 {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS) (hPow8 : Pow8CodecOK MP hWin qcs)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ρ : Env Γ)
    (e1 e2 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (_root_.ReductionDsl.PB 32))
    (hq1 : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e1 = true) (hl1 : (e1.eval ρ).length ≤ 32)
    (hw1 : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f e1 ρ ≤ 0)
    (hq2 : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e2 = true) (hl2 : (e2.eval ρ).length ≤ 32)
    (hw2 : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f e2 ρ ≤ 0) :
    let pow8Op : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
      Sum.inr (Sum.inr (Sum.inr (Sum.inr .pow8)))
    ESpecE2E ℓ w MP hWin qcs
      (.op (Sum.inl (Sum.inl (.pbytesEq 32 32))) (.pair (.op pow8Op e1) (.op pow8Op e2)))
      ρ (fun _ => True) 4003500 :=
  WSpec.mono
    (espec_pbytesEq_short ℓ w MP hWin qcs 32 32 _ ρ (Ba := (0 + 2000000) + (0 + 2000000)) (cap := 32)
      (espec_pair
        (espec_pow8_32 ℓ w MP hWin qcs hPow8 e1 ρ (Ba := 0) (espec_qFree (B := 0) e1 ρ hq1 hl1 hw1))
        (espec_pow8_32 ℓ w MP hWin qcs hPow8 e2 ρ (Ba := 0) (espec_qFree (B := 0) e2 ρ hq2 hl2 hw2))
        (fun _ _ hu _ => (Nat.min_le_left _ _).trans hu))
      (by decide))
    (fun _ _ => trivial) (by omega)

private theorem espec_optPow8EqE {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS) (hPow8 : Pow8CodecOK MP hWin qcs)
    {Γ : List (Ty (e2eSig ℓ))}
    (aE bE : E2EExprB ℓ MP Γ (.opt (CryptoVerification.E2E.Costed.PB 32)))
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_a : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) aE) = true)
    (hwk_a : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) aE) ρ = 0)
    (ha : ∀ pk ∈ (liftE2EExpr (Pt := Pt) aE).eval ρ, pk.length ≤ 32)
    (hqf_b : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) bE) = true)
    (hwk_b : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) bE) ρ = 0)
    (hb : ∀ pk ∈ (liftE2EExpr (Pt := Pt) bE).eval ρ, pk.length ≤ 32) :
    ESpecE2E ℓ w MP hWin qcs (liftE2EExpr (Pt := Pt) (optPow8EqE aE bE)) ρ (fun _ => True) 4005000 := by
  dsimp only [optPow8EqE, isNoneE, eLet, eCaseOpt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step, e2eCryptoOp, e2ePureOp]
  simp only [liftE2EExpr, castExpr_pow8_cod, castExpr_pow8_dom, castExpr_pbytesEq_cod]
  dsimp only [liftE2EOp, liftPureOp]
  refine WSpec.mono (espec_letE
    (Qx := fun (ab : Option SignalPqxdh.Bytes × Option SignalPqxdh.Bytes) =>
      (∀ pk ∈ ab.1, pk.length ≤ 32) ∧ (∀ pk ∈ ab.2, pk.length ≤ 32)) (Bx := 0) (Bb := 4003500)
    (WSpec.mono (espec_pair
      (espec_qFree (Q := fun (o : Option SignalPqxdh.Bytes) => ∀ pk ∈ o, pk.length ≤ 32) (B := 0) _ ρ hqf_a ha hwk_a.le)
      (espec_qFree (Q := fun (o : Option SignalPqxdh.Bytes) => ∀ pk ∈ o, pk.length ≤ 32) (B := 0) _ ρ hqf_b hb hwk_b.le)
      (fun _ _ h1 h2 => ⟨h1, h2⟩)) (fun _ h => h) (by omega))
    fun ab hab => WSpec.mono (espec_caseOpt
      (Qe := fun (o : Option SignalPqxdh.Bytes) => ∀ pk ∈ o, pk.length ≤ 32) (Be := 0) (B := 4003500)
      (espec_qFree (B := 0) (.fst (.var .zero)) (.cons ab ρ) rfl hab.1 le_rfl)
      (fun _ => WSpec.mono (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons ab ρ) rfl trivial
        (by rcases ab with ⟨_, _ | _⟩ <;> exact le_rfl)) (fun _ _ => trivial) (by omega))
      fun va hva => WSpec.mono (espec_caseOpt
        (Qe := fun (o : Option SignalPqxdh.Bytes) => ∀ pk ∈ o, pk.length ≤ 32) (Be := 0) (B := 4003500)
        (espec_qFree (B := 0) (.snd (.var (.succ .zero))) (.cons va (.cons ab ρ)) rfl hab.2 le_rfl)
        (fun _ => WSpec.mono (espec_qFree (Q := fun _ => True) (B := 0) (.bool false) (.cons va (.cons ab ρ)) rfl trivial le_rfl)
          (fun _ _ => trivial) (by omega))
        fun vb hvb => espec_pow8Eq32 ℓ w MP hWin qcs hPow8 (.cons vb (.cons va (.cons ab ρ)))
          (.var (.succ .zero)) (.var .zero) rfl (hva va (by simp)) le_rfl rfl (hvb vb (by simp)) le_rfl)
        (fun _ _ => trivial) (by omega))
      (fun _ _ => trivial) (by omega))
    (fun _ _ => trivial) (by omega)

private theorem espec_keyIndPartnerE {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS) (hPow8 : Pow8CodecOK MP hWin qcs)
    {Γ : List (Ty (e2eSig ℓ))}
    (sE : E2EExprB ℓ MP Γ (e2eInitiatorEntryTy ℓ S))
    (rE : E2EExprB ℓ MP Γ (e2eRespEntryTy ℓ S)) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hqf_s : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) sE) = true)
    (hwk_s : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) sE) ρ = 0)
    (hs : InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    (hqf_r : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) rE) = true)
    (hwk_r : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f (liftE2EExpr (Pt := Pt) rE) ρ = 0)
    (hr : RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) rE).eval ρ)) :
    ESpecE2E ℓ w MP hWin qcs (liftE2EExpr (Pt := Pt) (keyIndPartnerE sE rE)) ρ (fun _ => True) 16150000 := by
  let tIE := liftTy (ℓ := ℓ) (Pt := Pt) (e2eInitiatorEntryTy ℓ S)
  let tRE := liftTy (ℓ := ℓ) (Pt := Pt) (e2eRespEntryTy ℓ S)
  dsimp only [keyIndPartnerE, eLet, ieHdr, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq, reHdr, reIk,
    reSpk, reOpk, rePq, hdrIkA, hdrEkA, hdrKemCt, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, e2eCryptoOp, e2ePureOp]
  simp only [liftE2EExpr, castExpr_pow8_cod, castExpr_pow8_dom, castExpr_pbytesEq_cod]
  dsimp only [liftE2EOp, liftPureOp]
  refine WSpec.mono (espec_letE
    (Qx := fun (sr : tIE.denote × tRE.denote) =>
      InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) sr.1 ∧
      RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) sr.2) (Q := fun _ => True) (Bx := 0) (Bb := 16145000)
    (WSpec.mono (espec_pair
      (espec_qFree (Q := fun v => InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) v) (B := 0) _ ρ hqf_s hs hwk_s.le)
      (espec_qFree (Q := fun v => RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) v) (B := 0) _ ρ hqf_r hr hwk_r.le)
      (fun _ _ h1 h2 => ⟨h1, h2⟩)) (fun _ h => h) (by omega))
    fun sr ⟨hsr1, hsr2⟩ => ?_) (fun _ _ => trivial) (by omega)
  let ρ1 : Env (tIE.prod tRE :: liftCtx (Pt := Pt) Γ) := .cons sr ρ
  have qfPair : ∀ {k : ℕ+}
      (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (tIE.prod tRE :: liftCtx (Pt := Pt) Γ) ((_root_.ReductionDsl.PB k).prod (_root_.ReductionDsl.PB k)))
      (cap : ℕ), qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true →
      min (e.eval ρ1).1.length (e.eval ρ1).2.length ≤ cap →
      exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f e ρ1 ≤ 0 →
      ESpecE2E ℓ w MP hWin qcs e ρ1 (fun p => min p.1.length p.2.length ≤ cap) 0 :=
    fun e _ h1 h2 h3 => espec_qFree (B := 0) e ρ1 h1 h2 h3
  exact WSpec.mono
    (espec_and (Q := fun _ => True)
      (espec_and (Q := fun _ => True)
        (espec_and (Q := fun _ => True)
          (espec_and (Q := fun _ => True)
            (espec_and (Q := fun _ => True)
              (espec_and (Q := fun _ => True)
                (espec_pow8Eq32 ℓ w MP hWin qcs hPow8 ρ1 _ _
                  rfl hsr1.2.2.2.2.2.2.1 le_rfl rfl hsr2.2.2.2.2.1.1 le_rfl)
                (espec_pow8Eq32 ℓ w MP hWin qcs hPow8 ρ1 _ _
                  rfl hsr1.1 le_rfl rfl hsr2.1 le_rfl)
                (fun _ _ _ _ => trivial))
              (espec_pow8Eq32 ℓ w MP hWin qcs hPow8 ρ1 _ _
                rfl hsr1.2.1 le_rfl rfl hsr2.2.1 le_rfl)
              (fun _ _ _ _ => trivial))
            (espec_optPow8EqE ℓ w MP hWin qcs hPow8
              (iePeerOpk (.fst (.var .zero))) (reOpk (.snd (.var .zero)))
              (Γ := (e2eInitiatorEntryTy ℓ S).prod (e2eRespEntryTy ℓ S) :: Γ)
              ρ1 rfl rfl hsr1.2.2.1 rfl rfl hsr2.2.2.1)
            (fun _ _ _ _ => trivial))
          (espec_pbytesEq_short ℓ w MP hWin qcs 32 32 _ ρ1 (Ba := 0) (cap := 32)
            (qfPair _ 32 rfl ((Nat.min_le_left _ _).trans hsr1.2.2.2.2.2.2.2.1) le_rfl) (by decide))
          (fun _ _ _ _ => trivial))
        (espec_pbytesEq_short ℓ w MP hWin qcs 1568 1568 _ ρ1 (Ba := 0) (cap := 1568)
          (qfPair _ 1568 rfl ((Nat.min_le_right _ _).trans hsr2.2.2.2.1) le_rfl) le_rfl)
        (fun _ _ _ _ => trivial))
      (espec_pbytesEq_short ℓ w MP hWin qcs 1568 1568 _ ρ1 (Ba := 0) (cap := 1568)
        (qfPair _ 1568 rfl ((Nat.min_le_left _ _).trans hsr1.2.2.2.2.2.2.2.2) le_rfl) le_rfl)
      (fun _ _ _ _ => trivial))
    (fun _ _ => trivial) (by omega)

private theorem foldr_ieTested_mem {α : Type} (step : α → List α → List α)
    (hstep : ∀ x acc, step x acc = x :: acc ∨ step x acc = acc)
    (xs : List α) (P : α → Prop) (hxs : ∀ z ∈ xs, P z) :
    ∀ x ∈ xs.foldr step [], P x := by
  induction xs with
  | nil => intro _ hm; cases hm
  | cons a tl ih =>
      intro x hx; simp only [List.foldr_cons] at hx
      rcases hstep a (tl.foldr step []) with h1 | h2
      · rw [h1] at hx
        rcases List.mem_cons.1 hx with rfl | htl
        · exact hxs x (by simp)
        · exact ih (fun z hz => hxs z (by simp [hz])) x htl
      · rw [h2] at hx; exact ih (fun z hz => hxs z (by simp [hz])) x hx

private theorem drvWonE_qFree_and_work {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt}
    {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl (atomicE2EOps ℓ (Pt := Pt) P C K decT encT) T')
    (opX : (o : (atomicE2EOps ℓ P C K decT encT).Op) →
      ((atomicE2EOps ℓ P C K decT encT).dom o).denote → ℕ)
    (nInst : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ (e2eDrvStateTy S ℓ))
    (bE : Expr (e2eOps ℓ P C K decT encT) Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hσq : qFree tbl (liftE2EExpr (Pt := Pt) σE) = true)
    (hbq : qFree tbl (liftE2EExpr (Pt := Pt) bE) = true)
    (hσw : exprWork opX (liftE2EExpr (Pt := Pt) σE) ρ = 0)
    (hbw : exprWork opX (liftE2EExpr (Pt := Pt) bE) ρ = 0) :
    qFree tbl (liftE2EExpr (Pt := Pt) (drvWonE nInst σE bE)) = true ∧
    exprWork opX (liftE2EExpr (Pt := Pt) (drvWonE nInst σE bE)) ρ = 0 := by
  refine ⟨by simp [drvWonE, boolEqE, gsB, gsWin, drvInsts, miGs, eLet, eAny, eCaseOpt,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, liftE2EExpr, qFree, hσq, hbq], ?_⟩
  dsimp only [drvWonE, boolEqE, gsB, gsWin, drvInsts, miGs, eLet, eAny, eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step, liftE2EExpr, exprWork]
  rw [hσw, hbw, Nat.zero_add, Nat.zero_add, Nat.zero_add]
  refine Nat.eq_zero_of_le_zero ((loopX_le_mul_of_mem nInst _ _ 0 fun d _ => ?_).trans (by simp))
  rcases d with ⟨_, _, _, _, _, _ | _⟩ <;> exact le_rfl

private theorem cspec_finishPrefixHndlHaltedClampedC {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS) (hPow8 : Pow8CodecOK MP hWin qcs)
    (b_on : QueryBudget) (qStart : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hSess : ∀ ie ∈ s.1.2.2.2.2.2.1.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie)
    (hResp : ∀ re ∈ s.1.2.2.2.2.2.1.2.2.2.2.2.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re)
    (bOut y : Bool) :
    let nSend := min b_on.q_total S.N_send_tot
    let nRecv := min b_on.q_total S.N_recv_tot
    let nInst := min qStart nSend
    let B_fresh := nInst * (16150000 * nRecv)
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
      (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        (finishPrefixHndlHaltedClampedC (S := S) (ℓ := ℓ) (Pt := Pt)
          (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
          b_on qStart (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) (.fst .v0) .v1 .v2))
      (.cons s (.cons bOut (.cons y .nil))) (fun _ => True) (B_fresh + 6) := by
  intro nSend nRecv nInst B_fresh
  dsimp only [finishPrefixHndlHaltedClampedC]
  refine WSpec.mono (cspec_lift1Comp (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
    (.pair (.fst .v0) (.pair .v1 .v2))
    (finishPrefixHndlClampedC (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) qStart b_on.q_total
      (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))
    (.cons s (.cons bOut (.cons y .nil)))
    (Qa := fun v0 => v0 = (s.1, (bOut, y))) (Q := fun _ => True) (Ba := 0) (Bb := B_fresh + 6)
    (espec_qFree (B := 0) _ _ rfl rfl (Nat.zero_le _)) fun v0 hv0 => ?_) (fun _ _ => trivial) (by omega)
  subst hv0
  let τarg : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)
  let ρf0 : Env (liftCtx (Pt := Pt) [τarg]) := .cons (s.1, (bOut, y)) .nil
  let ρf : Env (liftCtx (Pt := Pt) [τarg, τarg]) := .cons (s.1, (bOut, y)) ρf0
  dsimp only [finishPrefixHndlClampedC, liftSessionComp, castComp, reSampC]
  refine WSpec.mono (cspec_bind (Qa := fun v1 => v1 = (s.1, (bOut, y))) (Q := fun _ => True)
    (Bc := 0) (Bk := B_fresh + 6)
    (cspec_ret (espec_qFree (B := 0) _ ρf0 rfl rfl (Nat.zero_le _))) fun v1 hv1 => ?_)
    (fun _ _ => trivial) (by omega)
  subst hv1
  refine WSpec.mono (cspec_ite (Qb := fun _ => True) (Q := fun _ => True) (Bb := 0) (B := B_fresh + 6)
    (espec_qFree (B := 0) _ ρf rfl trivial (Nat.zero_le _))
    (fun _ => WSpec.mono (cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ ρf rfl trivial (Nat.zero_le _)))
      (fun _ _ => trivial) (by omega))
    fun _ => cspec_ite (Qb := fun _ => True) (Q := fun _ => True) (Bb := B_fresh) (B := 6) ?_ ?_ ?_)
    (fun _ _ => trivial) (by omega)
  · refine espec_not (Qa := fun _ => True) (Q := fun _ => True) ?_ (fun _ _ => trivial)
    let tST := liftTy (ℓ := ℓ) (Pt := Pt) (e2eKeyIndStateTy ℓ S)
    let tIE := liftTy (ℓ := ℓ) (Pt := Pt) (e2eInitiatorEntryTy ℓ S)
    let tRE := liftTy (ℓ := ℓ) (Pt := Pt) (e2eRespEntryTy ℓ S)
    dsimp only [testedInitSessionsFreshHndlE, eLet, eAny,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step]
    change ESpec _ _ _ _ _ _ (.letE (liftE2EExpr (drvSt (.fst .v0))) _) ρf _ _
    refine WSpec.mono (espec_letE
      (Qx := fun (st : tST.denote) =>
        (∀ ie ∈ st.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie) ∧
        (∀ re ∈ st.2.2.2.2.2.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re))
      (Q := fun _ => True) (Bx := 0) (Bb := B_fresh)
      (espec_qFree (B := 0) _ ρf rfl ⟨hSess, hResp⟩ le_rfl)
      fun st ⟨hs, hr⟩ => by
        refine espec_not (Qa := fun _ => True) (Q := fun _ => True) ?_ (fun _ _ => trivial)
        refine WSpec.mono (espec_anyB nInst
          (Ql := fun (xs : List tIE.denote) => ∀ ie ∈ xs, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie)
          (Bl := 0) (Bp := 16150000 * nRecv) ?_ ?_) (fun _ _ => trivial) (by dsimp only [B_fresh]; omega)
        · refine espec_qFree (B := 0) _ (.cons st ρf) rfl ?_ ?_
          · intro ie hie
            refine foldr_ieTested_mem _ (fun x acc => ?_) (st.2.2.2.2.1.take nSend)
              (InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt)) (fun z hz => hs z (List.mem_of_mem_take hz)) ie hie
            simp only [ieTested, liftE2EExpr, Expr.v0, Expr.v1, Expr.eval, Env.get,
              Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
            split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
          · simp only [stSess, ieTested, liftE2EExpr, Expr.v0, Expr.v1, exprWork, Nat.zero_add,
              Nat.add_zero, max_self]
            exact (foldrX_zero _ _ _).le
        · intro xs hxs ie hie
          refine espec_not (Qa := fun _ => True) (Q := fun _ => True) ?_ (fun _ _ => trivial)
          dsimp only [isKeyIndInitStillFreshHndlE, eLet, eAny,
            Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
            Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step]
          change ESpec _ _ _ _ _ _ (.letE _ _) (.cons ie (.cons st ρf)) _ _
          exact WSpec.mono (espec_letE
            (Qx := fun (p : List tRE.denote × tIE.denote) =>
              (∀ re ∈ p.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re) ∧
              InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) p.2)
            (Q := fun _ => True) (Bx := 0) (Bb := 16150000 * nRecv)
            (espec_qFree (B := 0) _ (.cons ie (.cons st ρf)) rfl ⟨hr, hxs ie (List.mem_of_mem_take hie)⟩ le_rfl)
            fun p ⟨hr1, hie1⟩ => WSpec.mono (espec_and (Q₁ := fun _ => True) (Q₂ := fun _ => True)
              (Q := fun _ => True) (B₁ := 0) (B₂ := 16150000 * nRecv)
              (espec_qFree (B := 0) _ (.cons p (.cons ie (.cons st ρf))) rfl trivial le_rfl)
              (espec_not (Qa := fun _ => True) (Q := fun _ => True)
                (WSpec.mono (espec_anyB nRecv
                  (Ql := fun (rxs : List tRE.denote) => ∀ re ∈ rxs, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re)
                  (Bl := 0) (Bp := 16150000)
                  (espec_qFree (B := 0) (.fst (.var .zero)) (.cons p (.cons ie (.cons st ρf))) rfl hr1 le_rfl)
                  fun rxs hrxs re hre => espec_not (Qa := fun _ => True) (Q := fun _ => True)
                    (WSpec.mono (espec_orE
                      (espec_not (Qa := fun _ => True) (Q := fun _ => True)
                        (espec_keyIndPartnerE S ℓ w MP hWin qcs hPow8 (.snd (.var (.succ .zero))) (.var .zero)
                          (Γ := e2eRespEntryTy ℓ S ::
                            (Ty.list (e2eRespEntryTy ℓ S)).prod (e2eInitiatorEntryTy ℓ S) ::
                            e2eInitiatorEntryTy ℓ S :: e2eKeyIndStateTy ℓ S :: [τarg, τarg])
                          (.cons re (.cons p (.cons ie (.cons st ρf))))
                          rfl rfl hie1 rfl rfl (hrxs re (List.mem_of_mem_take hre)))
                        (fun _ _ => trivial))
                      (espec_qFree (B := 0) _ (.cons re (.cons p (.cons ie (.cons st ρf)))) rfl trivial le_rfl))
                      (fun _ _ => trivial) (by omega))
                    (fun _ _ => trivial))
                  (fun _ _ => trivial) (by omega))
                (fun _ _ => trivial))
              (fun _ _ _ _ => trivial)) (fun _ _ => trivial) (by omega))
            (fun _ _ => trivial) (by omega))
      (fun _ _ => trivial) (by omega)
  · exact fun _ => WSpec.mono (cspec_bind (Qa := fun _ => True) (Q := fun _ => True) (Bc := 6) (Bk := 0)
      (WSpec.mono (cspec_sample_noStbl (I := e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
        (E := modelE ℓ Pt (SessG ℓ)) (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP)
        (A := fun g x y => qcs.A (.inl g) x y) (W := tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
        _root_.ReductionDsl.UniformSamplerTag.bool (Qe := fun _ => True) (Q := fun _ => True) (Be := 0) (Bs := 6)
        (espec_qFree (B := 0) _ ρf (by rw [castExpr]; rfl) trivial (Nat.zero_le _))
        (fun _ _ => ⟨le_rfl, fun _ _ => trivial⟩)) (fun _ _ => trivial) (by omega))
      (fun bRnd _ => cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ (.cons bRnd ρf) rfl trivial (Nat.zero_le _))))
      (fun _ _ => trivial) (by omega)
  · intro _
    have hT := drvWonE_qFree_and_work (Pt := Pt) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f nInst (Γ := [τarg, τarg]) (.fst (.var .zero)) (.bool true) ρf rfl rfl rfl rfl
    have hF := drvWonE_qFree_and_work (Pt := Pt) (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f nInst (Γ := [τarg, τarg]) (.fst (.var .zero)) (.bool false) ρf rfl rfl rfl rfl
    exact WSpec.mono (cspec_ret (espec_qFree (Q := fun _ => True) (B := 0) _ ρf
      (by dsimp only [boolXorE, liftE2EExpr, Expr.v0, qFree]; exact Bool.and_eq_true_iff.2 ⟨hT.1, hF.1⟩)
      trivial (by dsimp only [boolXorE, liftE2EExpr, Expr.v0, exprWork]; rw [hT.2, hF.2]; exact le_rfl)))
      (fun _ _ => trivial) (by omega)

theorem prefix_XF_hndl_of_tables_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hSess : ∀ ie ∈ s.1.2.2.2.2.2.1.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie)
    (hResp : ∀ re ∈ s.1.2.2.2.2.2.1.2.2.2.2.2.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re)
    (bOut y : Bool) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤
      2000 * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
                 (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) := by
  intro qcs E EC Rp'
  have hEx := exactX_le_dynX_tight qep w n MP hWin hLaw hPtW hP hSpqr Rp'.finish
    (hndlPrefixRedGuarded_queriesIn_active S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).finish
    (.cons s (.cons bOut (.cons y .nil)))
  have hCS := cspec_finishPrefixHndlHaltedClampedC S ℓ MP w hWin qcs
    (pow8CodecOK_inst ℓ qep w n MP hWin hLaw hPtW hP hSpqr)
    (onlineClampedBudget b) qStart s hSess hResp bOut y
  have hDyn : exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤
      min qStart (min (onlineClampedBudget b).q_total S.N_send_tot) *
        (16150000 * min (onlineClampedBudget b).q_total S.N_recv_tot) + 6 :=
    hEx.trans ((dynX_compUnInl2_inlR ℓ w MP (hwPos hWin) qcs _ _).le.trans hCS.2)
  let b_on := onlineClampedBudget b
  let nId := min b_on.q_total S.N_id
  let nSpk := min b_on.q_total S.N_spk_tot
  let nRecv := min b_on.q_total S.N_recv_tot
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  have hOnBase : nInst * (16150000 * nRecv) + 6 ≤ 2000 * bhE2ECostBudget S b_on qStart qDR qInst qep ℓ := by
    rw [Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.bhE2ECostBudget_eq_factors]
    have h1 : 1 ≤ Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor
        S b_on qStart qInst qep ℓ := by
      unfold Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor; omega
    have h2 : 1024 ≤ 2 ^ 10 * (b_on.q_total + qStart + qDR + 1) *
        Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor
          S b_on qStart qInst qep ℓ := by nlinarith
    unfold Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2eFreshScanInnerFactor
    have hMul := Nat.mul_le_mul_left nInst (show 16150000 * nRecv ≤ 16384000 * (nId + nSpk + nRecv + 1) by omega)
    have hW : 6 ≤ 2000 * (2 ^ 10 * (b_on.q_total + qStart + qDR + 1) *
        Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor
          S b_on qStart qInst qep ℓ) := by omega
    calc nInst * (16150000 * nRecv) + 6
        ≤ nInst * (16384000 * (nId + nSpk + nRecv + 1)) +
          2000 * (2 ^ 10 * (b_on.q_total + qStart + qDR + 1) *
            Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor
              S b_on qStart qInst qep ℓ) := Nat.add_le_add hMul hW
      _ = 2000 * (2 ^ 10 * (b_on.q_total + qStart + qDR + 1) *
            Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor
              S b_on qStart qInst qep ℓ + 2 ^ 13 * nInst * (nId + nSpk + nRecv + 1)) := by ring
  have hByKind : bhE2ECostBudget S b_on qStart qDR qInst qep ℓ ≤
      bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
    change _ ≤ CryptoVerification.E2E.bhE2ECostBudgetByKind S b qStart qDR qInst qep ℓ
    rw [Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.bhE2ECostBudgetByKind_eq_online_add_roTable]
    exact Nat.le_add_right _ _
  have hMono : bhE2ECostBudget S b_on qStart qDR qInst qep ℓ ≤ bhE2ECostBudget S b qStart qDR qInst qep ℓ :=
    Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.bhE2ECostBudget_mono_qTotal S
      (Nat.min_le_right b.q_on b.q_total) qStart qDR qInst qep ℓ
  have hSplit : bhE2ECostBudget S b_on qStart qDR qInst qep ℓ ≤
      bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ := by
    unfold bhE2ECostBudget bhE2ECostBudgetSplit; dsimp only [b_on, onlineClampedBudget]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (by have := Nat.min_le_right b.q_on b.q_total; omega))) _
  exact hDyn.trans (hOnBase.trans (Nat.mul_le_mul_left 2000 (le_min hByKind (le_min hMono hSplit))))

end FinishExactX

/-! ## §4. Step-Down Monotonicity for `PrefixReach1Tight` & `PrefixReach2Tight` -/

section ReachMono

/-- Step-down monotonicity on `PrefixReach1Tight` (`m + 1 → m`, unchanged state `s' = s`). -/
theorem prefixReach1Tight_step_down {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart qTot k m : ℕ}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hR1 : PrefixReach1Tight S ℓ nIO b qStart qTot k (m + 1) s) :
    PrefixReach1Tight S ℓ nIO b qStart qTot k m s := by
  obtain ⟨⟨h1, hAll, hPre⟩, hGs⟩ := hR1
  obtain ⟨hShp, hSem⟩ := (prefixReach1_iff S ℓ nIO b qStart qTot (m + 1) s).1 h1
  refine ⟨⟨(prefixReach1_iff S ℓ nIO b qStart qTot m s).2
    ⟨sat_mono (aEnc ℓ Pt) (PrefixExecSigmaTy S ℓ Pt) _ _ s
       (prefixReachShp_le S ℓ nIO (Nat.sub_le_sub_left (Nat.le_succ m) qTot)) hShp,
     hSem.mono (Nat.le_succ m)⟩, hAll, hPre⟩,
    gsTight_mono (Nat.sub_le_sub_left (Nat.le_succ m) qTot) hGs⟩

/-- Step-down monotonicity on `PrefixReach2Tight` (`m + 1 → m`, unchanged state `s' = s`). -/
theorem prefixReach2Tight_step_down {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart qTot m : ℕ}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hR2 : PrefixReach2Tight S ℓ nIO b qStart qTot (m + 1) s) :
    PrefixReach2Tight S ℓ nIO b qStart qTot m s := by
  obtain ⟨⟨h2, hAll⟩, hGs⟩ := hR2
  obtain ⟨hShp, hSem⟩ := (prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) s).1 h2
  have hU := Nat.add_le_add_left (Nat.sub_le_sub_left (Nat.le_succ m) qTot) (qTot + 1)
  refine ⟨⟨(prefixReach2_iff S ℓ nIO b qStart qTot m s).2
    ⟨sat_mono (aEnc ℓ Pt) (PrefixExecSigmaTy S ℓ Pt) _ _ s (prefixReachShp_le S ℓ nIO hU) hShp,
     hSem.mono (Nat.le_succ m)⟩, hAll⟩, gsTight_mono hU hGs⟩

end ReachMono

/-! ## §5. Raw Size & Tight Relocation Bounds for `R_hndlFin` and `wrapHaltCap2 ℓ R_hndlFin` -/

section FinishStaticBounds

open Computational.Proofs.WordRAM.Compile.CompCompile (compileComp)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompMapM (mapMLen)
open Computational.Proofs.WordRAM.Compile.CompFoldM (foldMLen)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (consumeFirstMLen)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineOps (withInlineE)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.Templates.ListSearch (anyBLen findBLen)
open Computational.Proofs.WordRAM.Compile.Templates.ListMap (foldrBLen mapBLen)

private theorem renameM_preserves_stats {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} (E : ExtCode O) (EC : ExtCodeC O I₀) (opW : O.Op → ℕ) (qC : I₀.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I₀ Γ t),
      compNodes (Comp.renameM ξ c) = compNodes c ∧ compLen E EC (Comp.renameM ξ c) = compLen E EC c ∧
      compOpW opW (Comp.renameM ξ c) = compOpW opW c ∧ compSamps (Comp.renameM ξ c) = compSamps c ∧
      compQW qC (Comp.renameM ξ c) = compQW qC c := by
  have hE : ∀ {Γ Δ t} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      exprNodes (Expr.renameM ξ e) = exprNodes e ∧ exprLen E (Expr.renameM ξ e) = exprLen E e ∧
      exprOpW opW (Expr.renameM ξ e) = exprOpW opW e := by
    intro Γ Δ t ξ e; induction e generalizing Δ <;> simp [Expr.renameM, exprNodes, exprLen, exprOpW, *]
  intro Γ Δ t ξ c
  induction c generalizing Δ <;>
    simp [Comp.renameM, compNodes, compLen, compileComp.compLen, compOpW, compSamps, compQW, *]

private theorem compUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp (Ops.sum O₁ O₂) I₀ Γ t) (hc : CompOps IsInlOp c) (hcr : CompOps IsInlOp (Comp.renameM ξ c)),
      compUnInl (Comp.renameM ξ c) hcr = Comp.renameM ξ (compUnInl c hc) := by
  have hE : ∀ {Γ Δ t} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr (Ops.sum O₁ O₂) Γ t)
      (he : ExprOps IsInlOp e) (her : ExprOps IsInlOp (Expr.renameM ξ e)),
      exprUnInl (Expr.renameM ξ e) her = Expr.renameM ξ (exprUnInl e he) := by
    intro Γ Δ t ξ e
    induction e generalizing Δ with
    | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
    | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => intro he her; exact congrArg _ (ih ξ he her)
    | op o _ ih =>
        intro he her; cases o with
        | inl o1 => exact congrArg (Expr.op o1) (ih ξ he.2 her.2)
        | inr _ => dsimp [ExprOps, IsInlOp] at he; exact Bool.noConfusion he.1
    | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
    | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
    | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
        intro he her; simp only [Expr.renameM, exprUnInl, ih1 _ he.1 her.1, ih2 _ he.2 her.2]
    | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
    | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
        intro he her; simp only [Expr.renameM, exprUnInl, ih1 _ he.1 her.1, ih2 _ he.2.1 her.2.1, ih3 _ he.2.2 her.2.2]
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => intro hc hcr; simp only [Comp.renameM, compUnInl, hE ξ _ hc hcr]
  | bind _ _ ih1 ih2 => intro hc hcr; simp only [Comp.renameM, compUnInl, ih1 _ hc.1 hcr.1, ih2 _ hc.2 hcr.2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro hc hcr; simp only [Comp.renameM, compUnInl, hE ξ _ hc.1 hcr.1, ih1 _ hc.2.1 hcr.2.1, ih2 _ hc.2.2 hcr.2.2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      intro hc hcr; simp only [Comp.renameM, compUnInl, hE ξ _ hc.1 hcr.1, ih _ hc.2 hcr.2]
  | consumeFirstM _ _ _ _ ih =>
      intro hc hcr; simp only [Comp.renameM, compUnInl, hE ξ _ hc.1 hcr.1, ih _ hc.2.1 hcr.2.1, hE _ _ hc.2.2 hcr.2.2]
  | foldM _ _ _ _ ih =>
      intro hc hcr; simp only [Comp.renameM, compUnInl, hE ξ _ hc.1 hcr.1, hE ξ _ hc.2.1 hcr.2.1, ih _ hc.2.2 hcr.2.2]

private theorem pureC_renameM {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (atomicSig ℓ Pt) T} {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp (atomicE2EOps ℓ P C K decT encT) I₀ Γ t)
    (hc : CompOps IsPureE2EOp c) (hcr : CompOps IsPureE2EOp (Comp.renameM ξ c)) :
    pureC (Comp.renameM ξ c) hcr = Comp.renameM ξ (pureC c hc) := by
  dsimp only [pureC]
  have h1 := compUnInl_renameM ξ c (compOps_isInl_of_pure c hc).1 (compOps_isInl_of_pure _ hcr).1
  have hOut : ∀ (c' : Comp _ I₀ Δ t)
      (hEq : c' = Comp.renameM ξ (compUnInl c (compOps_isInl_of_pure c hc).1)) (h' : CompOps IsInlOp c'),
      compUnInl c' h' = Comp.renameM ξ (compUnInl (compUnInl c (compOps_isInl_of_pure c hc).1)
        (compOps_compUnInl c (compOps_isInl_of_pure c hc).1 (compOps_isInl_of_pure c hc).2)) := by
    intro c' hEq h'; subst hEq; exact compUnInl_renameM ξ _ _ h'
  exact hOut _ h1 _

private def isPbEqA {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} : (atomicE2EOps ℓ P C K decT encT).Op → Bool
  | .inl (.inl (.pbytesEq _ _)) => true
  | _ => false

private def isPow8A {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} : (atomicE2EOps ℓ P C K decT encT).Op → Bool
  | .inr (.inr (.inr (.inr .pow8))) => true
  | _ => false

private def isPbOrPow8A {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (atomicE2EOps ℓ P C K decT encT).Op) : Prop :=
  isPbEqA o = true ∨ isPow8A o = true

private theorem isPbEqA_eq {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (atomicE2EOps ℓ P C K decT encT).Op) (h : isPbEqA o = true) :
    ∃ m n, o = .inl (.inl (.pbytesEq m n)) := by
  rcases o with (opP | _) | _
  · cases opP <;> first | exact ⟨_, _, rfl⟩ | cases h
  · cases h
  · cases h

private theorem isPow8A_eq {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (o : (atomicE2EOps ℓ P C K decT encT).Op) (h : isPow8A o = true) :
    o = .inr (.inr (.inr (.inr .pow8))) := by
  rcases o with (_ | _) | (_ | (_ | (_ | op)))
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases op <;> first | rfl | cases h

private theorem finishPrefixHndlHaltedClampedC_size_le {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (hS : SetupFits32 S) (b : QueryBudget) (qStart : ℕ) :
    (finishPrefixHndlHaltedClampedC (S := S) (ℓ := ℓ) (Pt := Pt)
      (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      b qStart (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) (.fst .v0) .v1 .v2).size ≤ 1600 := by
  have hb : ∀ m k, k ≤ 2 ^ m → bits k ≤ m + 2 := fun m k hk => by
    unfold bits; rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · have := (Nat.log_mono_right hk).trans (by rw [Nat.log_pow (by decide)]); omega
  have hSend : S.N_send_tot ≤ 2 ^ 65 := by
    unfold SignalPqxdh.Setup.N_send_tot SignalPqxdh.Setup.N_send_opk_tot SignalPqxdh.Setup.N_send_no_opk_tot
    have := Nat.mul_le_mul hS.1 hS.2.2.2.2.1; have := Nat.mul_le_mul hS.1 hS.2.2.2.2.2; omega
  have hRecv : S.N_recv_tot ≤ 2 ^ 97 := by
    unfold SignalPqxdh.Setup.N_recv_tot SignalPqxdh.Setup.N_opk_tot SignalPqxdh.Setup.N_no_opk_tot
      SignalPqxdh.Setup.N_spk_tot
    have h12 := Nat.mul_le_mul hS.1 hS.2.1
    have := Nat.mul_le_mul h12 hS.2.2.1; have := Nat.mul_le_mul h12 hS.2.2.2.1; omega
  have h1 : bits (min b.q_total S.N_send_tot) ≤ 67 := hb 65 _ ((Nat.min_le_right _ _).trans hSend)
  have h2 : bits (min b.q_total S.N_recv_tot) ≤ 99 := hb 97 _ ((Nat.min_le_right _ _).trans hRecv)
  have h3 : bits (min qStart (min b.q_total S.N_send_tot)) ≤ 67 :=
    hb 65 _ (((Nat.min_le_right _ _).trans (Nat.min_le_right _ _)).trans hSend)
  dsimp only [finishPrefixHndlHaltedClampedC, lift1Comp, wk1Comp, Comp.size]
  rw [(renComp_counts isPbEqA isPow8A _ _).1,
    (liftSessionComp_counts (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false)
      (fun _ => rfl) (fun _ => rfl) _).1]
  dsimp only [finishPrefixHndlClampedC, drvPaused, drvSt, boolXorE, testedInitSessionsFreshHndlE,
    isKeyIndInitStillFreshHndlE, keyIndPartnerE, optPow8EqE, drvWonE, eLet, eCaseOpt, eAny,
    isNoneE, orE, boolEqE, stSess, stResp, ieTested, ieFresh, iePqHon, iePeerIk, iePeerSpk,
    iePeerOpk, iePeerPq, ieHdr, ieRev, reHdr, reIk, reSpk, reOpk, rePq, reSendHon, reRev,
    hdrIkA, hdrEkA, hdrKemCt, drvInsts, miGs, gsB, gsWin, e2ePureOp, e2eCryptoOp,
    Expr.v0, Expr.v1, Expr.v2, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step, Comp.size, Expr.size,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePrimOps,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eCryptoOps,
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EPureOp.opSize,
    _root_.ReductionDsl.Ops.sum, Sum.elim]
  omega

private theorem compLitW_compUnInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I₀ Γ t) (hp : CompOps IsInlOp c),
      compLitW (compUnInl c hp) = compLitW c := by
  have hE : ∀ {Γ t} (e : Expr (Ops.sum O₁ O₂) Γ t) (hp : ExprOps IsInlOp e),
      exprLitW (exprUnInl e hp) = exprLitW e := by
    intro Γ t e
    induction e with
    | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
    | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => intro hp; simp only [exprUnInl, exprLitW, ih hp]
    | op o _ ih =>
        intro hp; cases o with
        | inl _ => simp only [exprUnInl, exprLitW]; exact ih hp.2
        | inr _ => dsimp [ExprOps, IsInlOp] at hp; exact Bool.noConfusion hp.1
    | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
    | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
    | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
        intro hp; simp only [exprUnInl, exprLitW, ih1 hp.1, ih2 hp.2]
    | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
    | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
        intro hp; simp only [exprUnInl, exprLitW, ih1 hp.1, ih2 hp.2.1, ih3 hp.2.2]
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => intro hp; exact hE _ hp
  | bind _ _ ih1 ih2 => intro hp; simp only [compUnInl, compLitW, ih1 hp.1, ih2 hp.2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro hp; simp only [compUnInl, compLitW, hE _ hp.1, ih1 hp.2.1, ih2 hp.2.2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
      intro hp; simp only [compUnInl, compLitW, hE _ hp.1, ih hp.2]
  | consumeFirstM _ _ _ _ ih => intro hp; simp only [compUnInl, compLitW, hE _ hp.1, ih hp.2.1, hE _ hp.2.2]
  | foldM _ _ _ _ ih => intro hp; simp only [compUnInl, compLitW, hE _ hp.1, hE _ hp.2.1, ih hp.2.2]

private theorem hndlFin_pureExpr_stats {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (he : ExprOps isPbOrPow8A e) (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    (hp : ExprOps IsPureE2EOp e) :
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin))
    let e' := exprUnInl (exprUnInl e (exprOps_isInl_of_pure e hp).1)
      (exprOps_exprUnInl e (exprOps_isInl_of_pure e hp).1 (exprOps_isInl_of_pure e hp).2)
    exprNodes e' = exprNodes e ∧
    exprLen E e' ≤ 52 * exprNodes e + 350 * pow8CountE isPbEqA e ∧
    exprOpW compOpW25 e' ≤ 500 * pow8CountE isPbEqA e := by
  intro E
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp [exprUnInl, exprNodes, exprLen, exprOpW, pow8CountE]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      have h1 := ih he hqf hp
      simp only [exprUnInl, exprNodes, exprLen, exprOpW, pow8CountE] at h1 ⊢; omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2
  | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
      simp only [qFree, Bool.and_eq_true] at hqf
      have h1 := ih1 he.1 hqf.1 hp.1; have h2 := ih2 he.2 hqf.2 hp.2
      simp only [exprUnInl, exprNodes, exprLen, exprOpW, pow8CountE] at h1 h2 ⊢; omega
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      simp only [qFree, Bool.and_eq_true] at hqf
      have h1 := ih1 he.1 hqf.1 hp.1; have h2 := ih2 he.2 hqf.2 hp.2
      simp only [exprUnInl, exprNodes, exprLen, exprOpW, pow8CountE] at h1 h2 ⊢
      change _ ∧ _ + _ + _ ≤ _ ∧ _
      dsimp only [E, compFullEMF, inlineE, withInlineE, loopBase, findBLen, anyBLen, mapBLen] at h1 h2 ⊢
      omega
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 =>
      simp only [qFree, Bool.and_eq_true] at hqf
      have h1 := ih1 he.1 hqf.1.1 hp.1; have h2 := ih2 he.2.1 hqf.1.2 hp.2.1; have h3 := ih3 he.2.2 hqf.2 hp.2.2
      simp only [exprUnInl, exprNodes, exprLen, exprOpW, pow8CountE] at h1 h2 h3 ⊢; omega
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
      simp only [qFree, Bool.and_eq_true] at hqf
      have h1 := ih1 he.1 hqf.1.1 hp.1; have h2 := ih2 he.2.1 hqf.1.2 hp.2.1; have h3 := ih3 he.2.2 hqf.2 hp.2.2
      simp only [exprUnInl, exprNodes, exprLen, exprOpW, pow8CountE] at h1 h2 h3 ⊢
      dsimp only [E, compFullEMF, inlineE, withInlineE, loopBase, foldrBLen] at h1 h2 h3 ⊢; omega
  | op o a ih =>
      simp only [qFree, Bool.and_eq_true] at hqf
      have h1 := ih he.2 hqf.2 hp.2
      rcases he.1 with hPb | hPw
      · obtain ⟨m, n, rfl⟩ := isPbEqA_eq o hPb
        let ea := exprUnInl (exprUnInl a (exprOps_isInl_of_pure a hp.2).1)
          (exprOps_exprUnInl a (exprOps_isInl_of_pure a hp.2).1 (exprOps_isInl_of_pure a hp.2).2)
        have hL := compFullEMFInst_opLen_tight ℓ Pt w hWin hℓ (.pbytesEq m n) (exprLen E ea)
        have hOpL : compOpLen (.pbytesEq m n) ≤ 350 := by dsimp only [compOpLen]; split <;> omega
        have hOpW : compOpW25 (.pbytesEq m n) ≤ 500 := by dsimp only [compOpW25]; split <;> omega
        simp only [exprUnInl, exprNodes, exprLen, exprOpW, pow8CountE, isPbEqA, ↓reduceIte] at h1 ⊢
        change exprNodes ea = _ ∧ exprLen E ea ≤ _ ∧ exprOpW compOpW25 ea ≤ _ at h1
        change 1 + exprNodes ea = _ ∧ E.opLen (.pbytesEq m n) (exprLen E ea) ≤ _ ∧
          compOpW25 (.pbytesEq m n) + exprOpW compOpW25 ea ≤ _
        dsimp only [ea, E, compFullEMFInst, compExtraTblInst] at h1 hL ⊢; omega
      · obtain rfl := isPow8A_eq o hPw
        simp [modelRawTbl, e2eRawTbl] at hqf

private theorem hndlFin_pureRen_stats {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ' Δ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ' u → Var Δ' u)
    (c' : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)) Γ' t')
    (hp : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) c'))
    (hpr : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) (Comp.renameM ξ c'))) :
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin))
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let c1 := pureC (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) (Comp.renameM ξ c')) hpr
    let c2 := pureC (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) c') hp
    compNodes c1 = compNodes c2 ∧ compLen E EC c1 = compLen E EC c2 ∧
    compOpW compOpW25 c1 = compOpW compOpW25 c2 ∧ compSamps c1 = compSamps c2 ∧
    compQW (prefQTag ℓ Pt MP w (hwPos hWin)) c1 = compQW (prefQTag ℓ Pt MP w (hwPos hWin)) c2 ∧
    compQW (prefHTag ℓ Pt MP w (hwPos hWin)) c1 = compQW (prefHTag ℓ Pt MP w (hwPos hWin)) c2 ∧
    compQW (prefMTag ℓ Pt MP w (hwPos hWin)) c1 = compQW (prefMTag ℓ Pt MP w (hwPos hWin)) c2 ∧
    compQW (prefixTagQW MP w (hwPos hWin)) c1 = compQW (prefixTagQW MP w (hwPos hWin)) c2 := by
  intro E qcs EC c1 c2
  have hInlRen : ∀ {Γ₁ Δ₁ t₁} (ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Δ₁ u)
      (c₀ : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (withOpQ (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)) Γ₁ t₁),
      Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) (Comp.renameM ξ₁ c₀) =
        Comp.renameM ξ₁ (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) c₀) := by
    intro Γ₁ Δ₁ t₁ ξ₁ c₀
    induction c₀ generalizing Δ₁ <;> first | rfl | simp [Comp.inlR, Comp.renameM, *]
  have hEq : c1 = Comp.renameM ξ c2 := by
    have h1 : ∀ (c'' : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (prefixLiftIface ℓ Pt MP w (hwPos hWin)) Δ' t')
          (hEqC : c'' = Comp.renameM ξ (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) c'))
          (h'' : CompOps IsPureE2EOp c''), pureC c'' h'' = Comp.renameM ξ c2 := by
      intro c'' hEqC h''; subst hEqC; exact pureC_renameM ξ _ hp h''
    exact h1 _ (hInlRen ξ c') hpr
  rw [hEq]
  have hA := renameM_preserves_stats E EC compOpW25 (prefQTag ℓ Pt MP w (hwPos hWin)) ξ c2
  have hB := renameM_preserves_stats E EC compOpW25 (prefHTag ℓ Pt MP w (hwPos hWin)) ξ c2
  have hC := renameM_preserves_stats E EC compOpW25 (prefMTag ℓ Pt MP w (hwPos hWin)) ξ c2
  have hD := renameM_preserves_stats E EC compOpW25 (prefixTagQW MP w (hwPos hWin)) ξ c2
  exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, hB.2.2.2.2, hC.2.2.2.2, hD.2.2.2.2⟩

private theorem hndlFin_liftCPure {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
    (c' : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIfaceR ℓ Pt w hw0) Γ' t') :
    CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) c')) :=
  (compOps_inlR _ _ _).2 (compOps_liftC_of_untabled (tblPostOps_isPureE2EOp ℓ Pt (SessG ℓ) MP)
    (untabled_isPure_modelRawTbl MP) c')

private theorem hndlFin_liftE_unary_step {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} (E : ExtCode O) (EC : ExtCodeC O I₀) (opW : O.Op → ℕ)
    (q1 q2 q3 q4 : I₀.Tag → ℕ) {Γ : List (Ty S₀)} {t u : Ty S₀}
    (c1 : Comp O I₀ Γ t) (e0 : Expr O (t :: Γ) u) {n lE p1 p2 : ℕ}
    (h1 : compNodes c1 ≤ 14 * n ∧ compLen E EC c1 ≤ 90 * n + 220 * lE + 370 * p1 + 1400 * p2 ∧
      compOpW opW c1 ≤ 500 * p1 + 500 * p2 ∧ compSamps c1 = 0 ∧
      compQW q1 c1 ≤ p2 ∧ compQW q2 c1 ≤ p2 ∧ compQW q3 c1 = 0 ∧ compQW q4 c1 ≤ 250000 * p2)
    (hn0 : exprNodes e0 ≤ 2) (hl0 : exprLen E e0 ≤ 25) (hw0 : exprOpW opW e0 = 0) :
    compNodes (.bind c1 (.ret e0)) ≤ 14 * (1 + n) ∧
    compLen E EC (.bind c1 (.ret e0)) ≤ 90 * (1 + n) + 220 * lE + 370 * p1 + 1400 * p2 ∧
    compOpW opW (.bind c1 (.ret e0)) ≤ 500 * p1 + 500 * p2 ∧ compSamps (.bind c1 (.ret e0)) = 0 ∧
    compQW q1 (.bind c1 (.ret e0)) ≤ p2 ∧ compQW q2 (.bind c1 (.ret e0)) ≤ p2 ∧
    compQW q3 (.bind c1 (.ret e0)) = 0 ∧ compQW q4 (.bind c1 (.ret e0)) ≤ 250000 * p2 := by
  simp only [compNodes, compLen, compileComp.compLen, compOpW, compSamps, compQW] at h1 ⊢
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem hndlFin_liftE_binary_step {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} (E : ExtCode O) (EC : ExtCodeC O I₀) (opW : O.Op → ℕ)
    (q1 q2 q3 q4 : I₀.Tag → ℕ) {Γ : List (Ty S₀)} {t1 t2 u : Ty S₀}
    (c1 : Comp O I₀ Γ t1) (c2 : Comp O I₀ Γ t2) (c2' : Comp O I₀ (t1 :: Γ) t2)
    (e0 : Expr O (t2 :: t1 :: Γ) u) {n1 n2 l1 l2 p11 p12 p21 p22 : ℕ}
    (h1 : compNodes c1 ≤ 14 * n1 ∧ compLen E EC c1 ≤ 90 * n1 + 220 * l1 + 370 * p11 + 1400 * p21 ∧
      compOpW opW c1 ≤ 500 * p11 + 500 * p21 ∧ compSamps c1 = 0 ∧
      compQW q1 c1 ≤ p21 ∧ compQW q2 c1 ≤ p21 ∧ compQW q3 c1 = 0 ∧ compQW q4 c1 ≤ 250000 * p21)
    (h2 : compNodes c2 ≤ 14 * n2 ∧ compLen E EC c2 ≤ 90 * n2 + 220 * l2 + 370 * p12 + 1400 * p22 ∧
      compOpW opW c2 ≤ 500 * p12 + 500 * p22 ∧ compSamps c2 = 0 ∧
      compQW q1 c2 ≤ p22 ∧ compQW q2 c2 ≤ p22 ∧ compQW q3 c2 = 0 ∧ compQW q4 c2 ≤ 250000 * p22)
    (hR : compNodes c2' = compNodes c2 ∧ compLen E EC c2' = compLen E EC c2 ∧
      compOpW opW c2' = compOpW opW c2 ∧ compSamps c2' = compSamps c2 ∧
      compQW q1 c2' = compQW q1 c2 ∧ compQW q2 c2' = compQW q2 c2 ∧
      compQW q3 c2' = compQW q3 c2 ∧ compQW q4 c2' = compQW q4 c2)
    (hn0 : exprNodes e0 ≤ 3) (hl0 : exprLen E e0 ≤ 50) (hw0 : exprOpW opW e0 = 0) :
    compNodes (.bind c1 (.bind c2' (.ret e0))) ≤ 14 * (1 + n1 + n2) ∧
    compLen E EC (.bind c1 (.bind c2' (.ret e0))) ≤
      90 * (1 + n1 + n2) + 220 * (l1 + l2) + 370 * (p11 + p12) + 1400 * (p21 + p22) ∧
    compOpW opW (.bind c1 (.bind c2' (.ret e0))) ≤ 500 * (p11 + p12) + 500 * (p21 + p22) ∧
    compSamps (.bind c1 (.bind c2' (.ret e0))) = 0 ∧
    compQW q1 (.bind c1 (.bind c2' (.ret e0))) ≤ p21 + p22 ∧
    compQW q2 (.bind c1 (.bind c2' (.ret e0))) ≤ p21 + p22 ∧
    compQW q3 (.bind c1 (.bind c2' (.ret e0))) = 0 ∧
    compQW q4 (.bind c1 (.bind c2' (.ret e0))) ≤ 250000 * (p21 + p22) := by
  simp only [compNodes, compLen, compileComp.compLen, compOpW, compSamps, compQW] at h1 h2 hR ⊢
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem hndlFin_liftE_stats {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (he : ExprOps isPbOrPow8A e)
    (hp : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
      (liftE (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) e))) :
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin))
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let c' := pureC (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
      (liftE (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) e)) hp
    compNodes c' ≤ 14 * exprNodes e ∧
    compLen E EC c' ≤ 90 * exprNodes e + 220 * loopCntE e +
      370 * pow8CountE isPbEqA e + 1400 * pow8CountE isPow8A e ∧
    compOpW compOpW25 c' ≤ 500 * pow8CountE isPbEqA e + 500 * pow8CountE isPow8A e ∧
    compSamps c' = 0 ∧
    compQW (prefQTag ℓ Pt MP w (hwPos hWin)) c' ≤ pow8CountE isPow8A e ∧
    compQW (prefHTag ℓ Pt MP w (hwPos hWin)) c' ≤ pow8CountE isPow8A e ∧
    compQW (prefMTag ℓ Pt MP w (hwPos hWin)) c' = 0 ∧
    compQW (prefixTagQW MP w (hwPos hWin)) c' ≤ 250000 * pow8CountE isPow8A e := by
  intro E qcs EC
  obtain ⟨hQLm, _⟩ := prefixLiftQueryCode_lQ_tight ℓ w (9 * ℓ + 2 ^ 23)
    (sessionIOBound ℓ qep n) Pt MP (hwPos hWin) (hwFour hWin)
  have hPow8Q : ∀ ho, qcs.qc.lQ (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)) ≤ 1100 := fun ho => by
    have h := hQLm (.inr (.inr (.inr (.inr .pow8)))) ho rfl
    have ha : aOpQL (.inr (.inr (.inr (.inr .pow8))) :
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op) = 1000 := rfl
    dsimp only [qcs, prefixLiftQueryCodecSpecInst]; omega
  have hPow8QW : ∀ ho, prefixTagQW MP w (hwPos hWin) (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)) ≤ 250000 :=
    fun _ => by change 2340 ≤ 250000; decide
  have hLiftEPure : ∀ {Γ' t'} (e' : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ' t'),
      CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftE (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) e')) := fun e' =>
    hndlFin_liftCPure MP w (hwPos hWin) (.ret e')
  have hQF : ∀ {Γ' t'} (e' : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ' t')
      (_ : ExprOps isPbOrPow8A e') (_ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e' = true)
      (hp' : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (.ret (I := withOpQ (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)) e'))),
      let c' := pureC (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) (.ret e')) hp'
      compNodes c' ≤ 14 * exprNodes e' ∧
      compLen E EC c' ≤ 90 * exprNodes e' + 220 * loopCntE e' +
        370 * pow8CountE isPbEqA e' + 1400 * pow8CountE isPow8A e' ∧
      compOpW compOpW25 c' ≤ 500 * pow8CountE isPbEqA e' + 500 * pow8CountE isPow8A e' ∧
      compSamps c' = 0 ∧
      compQW (prefQTag ℓ Pt MP w (hwPos hWin)) c' ≤ pow8CountE isPow8A e' ∧
      compQW (prefHTag ℓ Pt MP w (hwPos hWin)) c' ≤ pow8CountE isPow8A e' ∧
      compQW (prefMTag ℓ Pt MP w (hwPos hWin)) c' = 0 ∧
      compQW (prefixTagQW MP w (hwPos hWin)) c' ≤ 250000 * pow8CountE isPow8A e' := by
    intro Γ' t' e' he' hqf hp'
    have h1 := hndlFin_pureExpr_stats ℓ MP w hWin hℓ e' he' hqf hp'
    have hnPos : 1 ≤ exprNodes e' := by cases e' <;> simp [exprNodes] <;> omega
    simp only [pureC, Comp.inlR, compUnInl, compNodes, compLen, compileComp.compLen,
      compOpW, compSamps, compQW]
    dsimp only [E] at h1 ⊢
    exact ⟨by omega, by omega, by omega, trivial, Nat.zero_le _, Nat.zero_le _, trivial, Nat.zero_le _⟩
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact hQF _ he rfl hp
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      simp only [liftE, guardQ, qFree] at hp ⊢
      by_cases hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) a = true
      · simp only [hqf, ↓reduceIte] at hp ⊢; exact hQF _ he hqf hp
      · simp only [Bool.not_eq_true] at hqf; simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        have h1 := ih he hp.1
        simp only [Comp.inlR, pureC, compUnInl, exprUnInl, exprNodes, loopCntE, pow8CountE] at h1 ⊢
        exact hndlFin_liftE_unary_step E EC compOpW25 _ _ _ _ _ _ h1
          (by simp only [exprNodes]; decide) (by simp only [exprLen]; decide) rfl
  | add a b ih1 ih2 | sub a b ih1 ih2 | lt a b ih1 ih2 | eqN a b ih1 ih2
  | and a b ih1 ih2 | pair a b ih1 ih2 | cons a b ih1 ih2 | take a b ih1 ih2
  | appendL _ a b ih1 ih2 | tget a b ih1 ih2 =>
      simp only [liftE, guardQ, qFree] at hp ⊢
      by_cases hqf : (qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) a && qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) b) = true
      · simp only [hqf, ↓reduceIte] at hp ⊢; exact hQF _ he hqf hp
      · simp only [Bool.not_eq_true] at hqf; simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        have h1 := ih1 he.1 hp.1; have hBp := hLiftEPure b; have h2 := ih2 he.2 hBp
        have hR := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr (fun ⦃_⦄ v => .succ v) _ hBp hp.2.1
        simp only [Comp.inlR, pureC, compUnInl, Comp.wk1, exprUnInl, exprNodes, loopCntE, pow8CountE] at h1 h2 hR ⊢
        exact hndlFin_liftE_binary_step E EC compOpW25 _ _ _ _ _ _ _ _ h1 h2 hR
          (by simp only [exprNodes]; decide) (by simp only [exprLen]; decide) rfl
  | letE a b ih1 ih2 =>
      simp only [liftE, guardQ, qFree] at hp ⊢
      by_cases hqf : (qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) a && qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) b) = true
      · simp only [hqf, ↓reduceIte] at hp ⊢; exact hQF _ he hqf hp
      · simp only [Bool.not_eq_true] at hqf; simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        have h1 := ih1 he.1 hp.1; have h2 := ih2 he.2 hp.2
        clear hPow8Q hPow8QW hLiftEPure hQF hQLm
        simp only [Comp.inlR, pureC, compUnInl, compNodes, exprNodes, compLen, compileComp.compLen,
          compOpW, compSamps, compQW, loopCntE, pow8CountE] at h1 h2 ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | ite c a b ih1 ih2 ih3 | caseOpt c a b ih1 ih2 ih3 | caseSum c a b ih1 ih2 ih3 =>
      simp only [liftE, guardQ, qFree] at hp ⊢
      by_cases hqf : (qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) c && qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) a &&
          qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) b) = true
      · simp only [hqf, ↓reduceIte] at hp ⊢; exact hQF _ he hqf hp
      · simp only [Bool.not_eq_true] at hqf; simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        have h1 := ih1 he.1 hp.1; have hAp := hLiftEPure a; have hBp := hLiftEPure b
        have h2 := ih2 he.2.1 hAp; have h3 := ih3 he.2.2 hBp
        have hRa := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hAp hp.2.2.1
        have hRb := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hBp hp.2.2.2
        clear hPow8Q hPow8QW hLiftEPure hQF hQLm
        simp only [Comp.inlR, pureC, compUnInl, Comp.wk1, exprUnInl, compNodes, exprNodes, compLen,
          compileComp.compLen, exprLen, compOpW, exprOpW, compSamps, compQW, loopCntE, pow8CountE,
          EC, concreteExtCodeC, asmExtCodeC, mkExtCodeC] at h1 h2 h3 hRa hRb ⊢
        dsimp only [E, qcs] at h1 h2 h3 hRa hRb ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | tset m i a ih1 ih2 ih3 =>
      simp only [liftE, guardQ, qFree] at hp ⊢
      by_cases hqf : (qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) m && qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) i &&
          qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) a) = true
      · simp only [hqf, ↓reduceIte] at hp ⊢; exact hQF _ he hqf hp
      · simp only [Bool.not_eq_true] at hqf; simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        have h1 := ih1 he.1 hp.1; have hIp := hLiftEPure i; have hAp := hLiftEPure a
        have h2 := ih2 he.2.1 hIp; have h3 := ih3 he.2.2 hAp
        have hRi := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hIp hp.2.1
        have hRa := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hAp hp.2.2.1
        clear hPow8Q hPow8QW hLiftEPure hQF hQLm
        simp only [Comp.inlR, pureC, compUnInl, Comp.wk1, Comp.wk2, exprUnInl, compNodes, exprNodes,
          compLen, compileComp.compLen, exprLen, compOpW, exprOpW, compSamps, compQW, loopCntE,
          pow8CountE] at h1 h2 h3 hRi hRa ⊢
        dsimp only [E, qcs, EC] at h1 h2 h3 hRi hRa ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | findB K l p ih1 ih2 | anyB K l p ih1 ih2 | mapB K l p ih1 ih2 =>
      simp only [liftE, guardQ, qFree] at hp ⊢
      by_cases hqf : (qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) l && qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) p) = true
      · simp only [hqf, ↓reduceIte] at hp ⊢; exact hQF _ he hqf hp
      · simp only [Bool.not_eq_true] at hqf; simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        have h1 := ih1 he.1 hp.1; have hPp := hLiftEPure p; have h2 := ih2 he.2 hPp
        have hRp := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hPp hp.2.2
        clear hPow8Q hPow8QW hLiftEPure hQF hQLm
        dsimp only at h1 h2 hRp
        simp only [Comp.inlR, pureC, compUnInl, exprUnInl, compNodes, exprNodes, compLen,
          compileComp.compLen, exprLen, compOpW, exprOpW, compSamps, compQW, loopCntE, pow8CountE,
          EC, concreteExtCodeC, asmExtCodeC, mkExtCodeC, mkCompListHoles, findMLen, anyMLen,
          concreteCompMapCfmCode, mapMLen] at h1 h2 hRp ⊢
        dsimp only [E, qcs] at h1 h2 hRp ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | foldrB K l z f ih1 ih2 ih3 =>
      simp only [liftE, guardQ, qFree] at hp ⊢
      by_cases hqf : (qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) l && qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) z &&
          qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) f) = true
      · simp only [hqf, ↓reduceIte] at hp ⊢; exact hQF _ he hqf hp
      · simp only [Bool.not_eq_true] at hqf; simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        have h1 := ih1 he.1 hp.1; have hZp := hLiftEPure z; have hFp := hLiftEPure f
        have h2 := ih2 he.2.1 hZp; have h3 := ih3 he.2.2 hFp
        have hRz := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hZp hp.2.2.1
        have hRf := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hFp hp.2.2.2.2.2
        clear hPow8Q hPow8QW hLiftEPure hQF hQLm
        dsimp only at h1 h2 h3 hRz hRf
        simp only [Comp.inlR, pureC, compUnInl, Comp.wk2, exprUnInl, compNodes, exprNodes, compLen,
          compileComp.compLen, exprLen, compOpW, exprOpW, compSamps, compQW, loopCntE, pow8CountE,
          EC, concreteExtCodeC, asmExtCodeC, mkExtCodeC, mkCompListHoles, foldMLen] at h1 h2 h3 hRz hRf ⊢
        dsimp only [E, qcs] at h1 h2 h3 hRz hRf ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | op o a ih =>
      rcases he.1 with hPb | hPw
      · obtain ⟨m, n, rfl⟩ := isPbEqA_eq o hPb
        have hNt : (modelRawTbl ℓ Pt (SessG ℓ) MP (Sum.inl (Sum.inl (.pbytesEq m n)))).isSome = false := rfl
        simp only [liftE, hNt, Bool.false_eq_true, ↓reduceDIte, guardQ, qFree, Bool.not_false, Bool.true_and] at hp ⊢
        by_cases hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) a = true
        · simp only [hqf, ↓reduceIte] at hp ⊢
          exact hQF _ he (by simp only [qFree, hNt, Bool.not_false, Bool.true_and, hqf]) hp
        · simp only [Bool.not_eq_true] at hqf; simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
          have h1 := ih he.2 hp.1
          have hL := compFullEMFInst_opLen_tight ℓ Pt w hWin hℓ (.pbytesEq m n) 6
          have hOpL : compOpLen (.pbytesEq m n) ≤ 350 := by dsimp only [compOpLen]; split <;> omega
          have hOpW : compOpW25 (.pbytesEq m n) ≤ 500 := by dsimp only [compOpW25]; split <;> omega
          clear hPow8Q hPow8QW hLiftEPure hQF hQLm
          simp only [Comp.inlR, pureC, compUnInl, exprUnInl, compNodes, exprNodes, compLen,
            compileComp.compLen, exprLen, compOpW, exprOpW, compSamps, compQW, loopCntE, pow8CountE,
            isPbEqA, isPow8A, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
          change _ ∧ _ + E.opLen (.pbytesEq m n) 6 + 6 ≤ _ ∧ _
          dsimp only [E, compFullEMFInst, compExtraTblInst] at h1 hL ⊢
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · obtain rfl := isPow8A_eq o hPw
        have hT : (modelRawTbl ℓ Pt (SessG ℓ) MP (Sum.inr (Sum.inr (Sum.inr (Sum.inr .pow8))))).isSome = true := rfl
        simp only [liftE, hT, ↓reduceDIte] at hp ⊢
        have h1 := ih he.2 hp.1; have hql := hPow8Q hT; have hqw := hPow8QW hT
        have hqtQ : ∀ ho, prefQTag ℓ Pt MP w (hwPos hWin) (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)) = 1 := fun _ => rfl
        have hqtH : ∀ ho, prefHTag ℓ Pt MP w (hwPos hWin) (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)) = 1 := fun _ => rfl
        have hqtM : ∀ ho, prefMTag ℓ Pt MP w (hwPos hWin) (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)) = 0 := fun _ => rfl
        have hPostL_raw := compFullEMFInst_opLen_tight ℓ Pt w hWin hℓ (.pbytesTakeK 32 32) 6
        have hPostOpL : compOpLen (.pbytesTakeK 32 32) ≤ 100 := by dsimp only [compOpLen]; split <;> omega
        have hPostOpW : compOpW25 (.pbytesTakeK 32 32) ≤ 500 := by dsimp only [compOpW25]; split <;> omega
        have hPostEq : ∀ h Γ', ((modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .pow8))))).get h).postE Γ' =
            .op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
              (Sum.inl (Sum.inl (.pbytesTakeK 32 32))) (.var .zero) := fun _ _ => rfl
        have hPostL_bd : E.opLen (.pbytesTakeK 32 32) 6 ≤ 200 := by
          dsimp only [E, compFullEMFInst, compExtraTblInst] at hPostL_raw ⊢; omega
        clear hPow8Q hPow8QW hLiftEPure hQF hQLm hPostL_raw hPostOpL
        simp only [Comp.inlR, pureC, compUnInl, hPostEq, exprUnInl, compNodes, exprNodes, compLen,
          compileComp.compLen, exprLen, compOpW, exprOpW, compSamps, compQW, loopCntE, pow8CountE,
          isPbEqA, isPow8A, ↓reduceIte, Bool.false_eq_true, hqtQ, hqtH, hqtM, EC, concreteExtCodeC,
          asmExtCodeC, mkExtCodeC] at h1 ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem hndlFin_liftC_stats {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w) (hℓ : 9 * ℓ + 2 ≤ 2 ^ 193)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) Γ t)
    (hc : CompOps isPbOrPow8A c) (hq : QueriesIn (fun _ => False) c)
    (hp : CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
      (liftC (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) c))) :
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin))
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let c' := pureC (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
      (liftC (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) c)) hp
    compNodes c' ≤ 30 * compNodes c ∧
    compLen E EC c' ≤ 90 * compNodes c + 460 * loopCntC c +
      370 * pow8CountC isPbEqA c + 1400 * pow8CountC isPow8A c + 81 * compSamps c ∧
    compOpW compOpW25 c' ≤ 500 * pow8CountC isPbEqA c + 500 * pow8CountC isPow8A c ∧
    compSamps c' = compSamps c ∧
    compQW (prefQTag ℓ Pt MP w (hwPos hWin)) c' ≤ pow8CountC isPow8A c ∧
    compQW (prefHTag ℓ Pt MP w (hwPos hWin)) c' ≤ pow8CountC isPow8A c ∧
    compQW (prefMTag ℓ Pt MP w (hwPos hWin)) c' = 0 ∧
    compQW (prefixTagQW MP w (hwPos hWin)) c' ≤ 250000 * pow8CountC isPow8A c := by
  intro E qcs EC
  have hSmpL75 : ∀ s, (prefixSampCode ℓ Pt MP w (hwPos hWin)).lS s ≤ 75 := fun s =>
    Nat.le_of_add_right_le
      ((Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampCodeR_L
        (I := prefixLiftIface ℓ Pt MP w (hwPos hWin)) (C := 75) (by have := hWin.1; omega) le_rfl rfl).len_le s)
  have hLiftEPure : ∀ {Γ' t'} (e' : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ' t'),
      CompOps IsPureE2EOp (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftE (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) e')) := fun e' =>
    hndlFin_liftCPure MP w (hwPos hWin) (.ret e')
  induction c with
  | ret e =>
      have h1 := hndlFin_liftE_stats ℓ MP qep w n hWin hℓ hLaw hPtW hP hSpqr e hc hp
      simp only [liftC, compNodes, loopCntC, pow8CountC, compSamps] at h1 ⊢
      dsimp only [E, qcs, EC] at h1 ⊢
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | query _ _ => exact hq.elim
  | sample s e =>
      have hS := hSmpL75 s
      simp only [liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte] at hp ⊢
      by_cases hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true
      · simp only [hqf, ↓reduceIte] at hp ⊢
        obtain ⟨h1n, h1l, h1w⟩ := hndlFin_pureExpr_stats ℓ MP w hWin hℓ e hc hqf hp
        simp only [Comp.inlR, pureC, compUnInl, compNodes, compLen, compileComp.compLen,
          compOpW, compSamps, compQW, loopCntC, pow8CountC, EC, concreteExtCodeC, asmExtCodeC,
          mkExtCodeC] at h1n h1l h1w ⊢
        dsimp only [E] at h1l ⊢
        exact ⟨(Nat.add_le_add_left h1n.le 1).trans (by omega),
          (Nat.add_le_add_right (Nat.add_le_add_right h1l _) _).trans (by omega),
          h1w.trans (by omega), trivial, Nat.zero_le _, Nat.zero_le _, trivial, Nat.zero_le _⟩
      · simp only [Bool.not_eq_true] at hqf; simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        have h1 := hndlFin_liftE_stats ℓ MP qep w n hWin hℓ hLaw hPtW hP hSpqr e hc hp.1
        dsimp only at h1
        simp only [Comp.inlR, pureC, compUnInl, exprUnInl, compNodes, exprNodes, compLen,
          compileComp.compLen, exprLen, compOpW, exprOpW, compSamps, compQW, loopCntC, pow8CountC,
          EC, concreteExtCodeC, asmExtCodeC, mkExtCodeC] at h1 ⊢
        dsimp only [E, qcs] at h1 ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | bind c k ih1 ih2 =>
      have h1 := ih1 hc.1 hq.1 hp.1; have h2 := ih2 hc.2 hq.2 hp.2
      simp only [liftC, Comp.inlR, pureC, compUnInl, compNodes, compLen, compileComp.compLen,
        compOpW, compSamps, compQW, loopCntC, pow8CountC] at h1 h2 ⊢
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | ite b c d ih1 ih2 | caseOpt b c d ih1 ih2 | caseSum b c d ih1 ih2 =>
      simp only [liftC] at hp ⊢
      by_cases hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) b = true
      · simp only [hqf, ↓reduceIte] at hp ⊢
        have hb := hndlFin_pureExpr_stats ℓ MP w hWin hℓ b hc.1 hqf hp.1; dsimp only at hb
        have h1 := ih1 hc.2.1 hq.1 hp.2.1; have h2 := ih2 hc.2.2 hq.2 hp.2.2
        simp only [Comp.inlR, pureC, compUnInl, compNodes, compLen, compileComp.compLen, compOpW,
          compSamps, compQW, loopCntC, pow8CountC, EC, concreteExtCodeC, asmExtCodeC, mkExtCodeC] at hb h1 h2 ⊢
        dsimp only [E] at hb h1 h2 ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · simp only [Bool.not_eq_true] at hqf; simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        have hb := hndlFin_liftE_stats ℓ MP qep w n hWin hℓ hLaw hPtW hP hSpqr b hc.1 hp.1
        have hCp := hndlFin_liftCPure MP w (hwPos hWin) c; have hDp := hndlFin_liftCPure MP w (hwPos hWin) d
        have h1 := ih1 hc.2.1 hq.1 hCp; have h2 := ih2 hc.2.2 hq.2 hDp
        have hRc := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hCp hp.2.2.1
        have hRd := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hDp hp.2.2.2
        dsimp only at hb hRc hRd
        simp only [Comp.inlR, pureC, compUnInl, Comp.wk1, exprUnInl, compNodes, exprNodes, compLen,
          compileComp.compLen, exprLen, compOpW, exprOpW, compSamps, compQW, loopCntC, pow8CountC,
          EC, concreteExtCodeC, asmExtCodeC, mkExtCodeC] at hb h1 h2 hRc hRd ⊢
        dsimp only [E, qcs] at hb h1 h2 hRc hRd ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | iter K e b ih | findM K e b ih | anyM K e b ih | mapM K e b ih =>
      simp only [liftC] at hp ⊢
      by_cases hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true
      · simp only [hqf, ↓reduceIte] at hp ⊢
        have he := hndlFin_pureExpr_stats ℓ MP w hWin hℓ e hc.1 hqf hp.1; dsimp only at he
        have h1 := ih hc.2 hq hp.2
        simp only [Comp.inlR, pureC, compUnInl, compNodes, compLen, compileComp.compLen, compOpW,
          compSamps, compQW, loopCntC, pow8CountC, EC, concreteExtCodeC, asmExtCodeC, mkExtCodeC,
          mkCompListHoles, findMLen, anyMLen, concreteCompMapCfmCode, mapMLen] at he h1 ⊢
        dsimp only [E, modelE] at he h1 ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · simp only [Bool.not_eq_true] at hqf; simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        have he := hndlFin_liftE_stats ℓ MP qep w n hWin hℓ hLaw hPtW hP hSpqr e hc.1 hp.1
        have hBp := hndlFin_liftCPure MP w (hwPos hWin) b; have h1 := ih hc.2 hq hBp
        have hRb := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hBp hp.2.2
        dsimp only at he hRb
        simp only [Comp.inlR, pureC, compUnInl, exprUnInl, compNodes, exprNodes, compLen,
          compileComp.compLen, exprLen, compOpW, exprOpW, compSamps, compQW, loopCntC, pow8CountC,
          EC, concreteExtCodeC, asmExtCodeC, mkExtCodeC, mkCompListHoles, findMLen, anyMLen,
          concreteCompMapCfmCode, mapMLen] at he h1 hRb ⊢
        dsimp only [E, qcs, modelE] at he h1 hRb ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | consumeFirstM K l p mk ih =>
      simp only [liftC] at hp ⊢
      by_cases hqf : (qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) l && qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) mk) = true
      · simp only [hqf, ↓reduceIte] at hp ⊢; simp only [Bool.and_eq_true] at hqf
        have hl := hndlFin_pureExpr_stats ℓ MP w hWin hℓ l hc.1 hqf.1 hp.1; dsimp only at hl
        have h1 := ih hc.2.1 hq hp.2.1
        have hmk := hndlFin_pureExpr_stats ℓ MP w hWin hℓ mk hc.2.2 hqf.2 hp.2.2; dsimp only at hmk
        simp only [Comp.inlR, pureC, compUnInl, compNodes, compLen, compileComp.compLen, compOpW,
          compSamps, compQW, loopCntC, pow8CountC, EC, concreteExtCodeC, asmExtCodeC, mkExtCodeC,
          mkCompListHoles, concreteCompMapCfmCode, consumeFirstMLen] at hl h1 hmk ⊢
        dsimp only [E, modelE] at hl h1 hmk ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · simp only [Bool.not_eq_true] at hqf; simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        have hl := hndlFin_liftE_stats ℓ MP qep w n hWin hℓ hLaw hPtW hP hSpqr l hc.1 hp.1
        have hPp := hndlFin_liftCPure MP w (hwPos hWin) p; have hMkp := hLiftEPure mk
        have h1 := ih hc.2.1 hq hPp
        have hmk := hndlFin_liftE_stats ℓ MP qep w n hWin hℓ hLaw hPtW hP hSpqr mk hc.2.2 hMkp
        have hRmk := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hMkp hp.2.1.2.1
        have hRp := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hPp hp.2.2.1.2.1.2
        dsimp only at hl hmk hRmk hRp
        simp only [Comp.inlR, pureC, compUnInl, exprUnInl, compNodes, exprNodes, compLen,
          compileComp.compLen, exprLen, compOpW, exprOpW, compSamps, compQW, loopCntC, pow8CountC,
          EC, concreteExtCodeC, asmExtCodeC, mkExtCodeC, mkCompListHoles, concreteCompMapCfmCode,
          mapMLen, consumeFirstMLen, E, compFullEMF, inlineE, withInlineE, loopBase,
          mapBLen] at hl h1 hmk hRmk hRp ⊢
        dsimp only [qcs, modelE] at hl h1 hmk hRmk hRp ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  | foldM K l z f ih =>
      simp only [liftC] at hp ⊢
      by_cases hqf : (qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) l && qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) z) = true
      · simp only [hqf, ↓reduceIte] at hp ⊢; simp only [Bool.and_eq_true] at hqf
        have hl := hndlFin_pureExpr_stats ℓ MP w hWin hℓ l hc.1 hqf.1 hp.1; dsimp only at hl
        have hz := hndlFin_pureExpr_stats ℓ MP w hWin hℓ z hc.2.1 hqf.2 hp.2.1; dsimp only at hz
        have h1 := ih hc.2.2 hq hp.2.2
        simp only [Comp.inlR, pureC, compUnInl, compNodes, compLen, compileComp.compLen, compOpW,
          compSamps, compQW, loopCntC, pow8CountC, EC, concreteExtCodeC, asmExtCodeC, mkExtCodeC,
          mkCompListHoles, foldMLen] at hl hz h1 ⊢
        dsimp only [E, modelE] at hl hz h1 ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · simp only [Bool.not_eq_true] at hqf; simp only [hqf, Bool.false_eq_true, ↓reduceIte] at hp ⊢
        have hl := hndlFin_liftE_stats ℓ MP qep w n hWin hℓ hLaw hPtW hP hSpqr l hc.1 hp.1
        have hZp := hLiftEPure z; have hFp := hndlFin_liftCPure MP w (hwPos hWin) f
        have hz := hndlFin_liftE_stats ℓ MP qep w n hWin hℓ hLaw hPtW hP hSpqr z hc.2.1 hZp
        have h1 := ih hc.2.2 hq hFp
        have hRz := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hZp hp.2.1
        have hRf := hndlFin_pureRen_stats ℓ MP qep w n hWin hLaw hPtW hP hSpqr _ _ hFp hp.2.2.2.2
        dsimp only at hl hz hRz hRf
        simp only [Comp.inlR, pureC, compUnInl, Comp.wk1, exprUnInl, compNodes, exprNodes, compLen,
          compileComp.compLen, exprLen, compOpW, exprOpW, compSamps, compQW, loopCntC, pow8CountC,
          EC, concreteExtCodeC, asmExtCodeC, mkExtCodeC, mkCompListHoles, foldMLen] at hl hz h1 hRz hRf ⊢
        dsimp only [E, qcs, modelE] at hl hz h1 hRz hRf ⊢
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem castRed2Finish_guardedCompile_15_eq {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (xP xO xF : ℕ)
    (R : TwoStageCostedReduction (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool
      (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    {σ' π' : Ty (atomicSig ℓ Pt)} (hσ : R.σ = σ') (hπ : R.π = π')
    (f : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)) [σ', .bool, .bool] .bool) :
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let R' := castRed2Finish R hσ hπ f
    let rc1 := guardedRC2Of S ℓ MP qep w n hWin R' twoOps qcs xP xO xF
    let rc2 := guardedRC2Of S ℓ MP qep w n hWin R twoOps qcs xP xO xF
    compilePhase w E EC rc1.init R'.init = compilePhase w E EC rc2.init R.init ∧
    compilePhase w E EC rc1.pre R'.handlePre = compilePhase w E EC rc2.pre R.handlePre ∧
    compilePhase w E EC rc1.cd R'.chDone = compilePhase w E EC rc2.cd R.chDone ∧
    compilePhase w E EC rc1.res R'.resume = compilePhase w E EC rc2.res R.resume ∧
    compilePhase w E EC rc1.post R'.handlePost = compilePhase w E EC rc2.post R.handlePost := by
  cases R; dsimp only at hσ hπ; subst hσ; subst hπ; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The first 5 compiled phase programs of `hndlPrefixRedGuarded` are identical to those of
`haltedPurePrefixRed2Guarded` (zero `whnf` via `castRed2Finish`). -/
theorem hndlPrefixRedGuarded_guardedCompile_15_eq {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (xP xO xF : ℕ) :
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Rp_c := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let rc1 := guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xP xO xF
    let rc2 := guardedRC2Of S ℓ MP qep w n hWin Rp_c twoOps qcs xP xO xF
    compilePhase w E EC rc1.init Rp'.init = compilePhase w E EC rc2.init Rp_c.init ∧
    compilePhase w E EC rc1.pre Rp'.handlePre = compilePhase w E EC rc2.pre Rp_c.handlePre ∧
    compilePhase w E EC rc1.cd Rp'.chDone = compilePhase w E EC rc2.cd Rp_c.chDone ∧
    compilePhase w E EC rc1.res Rp'.resume = compilePhase w E EC rc2.res Rp_c.resume ∧
    compilePhase w E EC rc1.post Rp'.handlePost = compilePhase w E EC rc2.post Rp_c.handlePost :=
  castRed2Finish_guardedCompile_15_eq S ℓ MP qep w n hWin twoOps qcs xP xO xF _ _ _ _

private theorem hndlFin_raw_ast_stats {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) :
    let c0 := finishPrefixHndlHaltedClampedC (S := S) (ℓ := ℓ) (Pt := Pt)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (onlineClampedBudget b) qStart
      (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) (.fst .v0) .v1 .v2
    CompOps isPbOrPow8A (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c0) ∧
    QueriesIn (fun _ => False) (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c0) ∧
    compNodes (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c0) ≤ 495 ∧
    loopCntC (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c0) ≤ 6 ∧
    pow8CountC isPbEqA (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c0) ≤ 10 ∧
    pow8CountC isPow8A (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c0) ≤ 8 ∧
    compSamps (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c0) ≤ 1 := by
  intro c0
  have hRS : ∀ {Γ' t'} (c' : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ' t'),
      QueriesIn (fun _ => False) (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c') = QueriesIn (fun _ => False) c' ∧
      compNodes (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c') = compNodes c' ∧
      loopCntC (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c') = loopCntC c' ∧
      pow8CountC isPbEqA (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c') = pow8CountC isPbEqA c' ∧
      pow8CountC isPow8A (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c') = pow8CountC isPow8A c' ∧
      compSamps (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c') = compSamps c' := by
    intro Γ' t' c'
    induction c' <;>
      first | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            | simp [reSampC, QueriesIn, compNodes, loopCntC, pow8CountC, compSamps, *]
  let isPbEqE : (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op → Bool := fun
    | .inl (.pbytesEq _ _) => true | _ => false
  let isPow8E : (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op → Bool := fun
    | .inr (.inr .pow8) => true | _ => false
  let isPbOrPow8E : (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op → Prop :=
    fun o => isPbEqE o = true ∨ isPow8E o = true
  have hLE_pb : ∀ o, isPbEqA (liftE2EOp (Pt := Pt) o) = isPbEqE o := fun
    | .inl opP => by cases opP <;> rfl
    | .inr (.inl _) => rfl
    | .inr (.inr opC) => by cases opC <;> rfl
  have hLE_pw : ∀ o, isPow8A (liftE2EOp (Pt := Pt) o) = isPow8E o := fun
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr opC) => by cases opC <;> rfl
  have hOpImp : ∀ o, isPbOrPow8E o → isPbOrPow8A (liftE2EOp (Pt := Pt) o) := by
    intro o h; rcases h with h1 | h2
    · exact Or.inl ((hLE_pb o).trans h1)
    · exact Or.inr ((hLE_pw o).trans h2)
  have hRS0 := hRS c0
  rw [compOps_reSampC, hRS0.1, hRS0.2.1, hRS0.2.2.1, hRS0.2.2.2.1, hRS0.2.2.2.2.1, hRS0.2.2.2.2.2]
  dsimp only [c0, finishPrefixHndlHaltedClampedC, lift1Comp, wk1Comp,
    CompOps, QueriesIn, compNodes, loopCntC, pow8CountC, compSamps, ExprOps, exprNodes, loopCntE, pow8CountE]
  let cRaw : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
      [.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)] .bool :=
    finishPrefixHndlClampedC (S := S) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
      qStart (onlineClampedBudget b).q_total Expr.v0.fst Expr.v0.snd.fst Expr.v0.snd.snd
  have hRC := renComp_counts isPbEqA isPow8A
    (Γ₂ := liftTy (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)) ::
      [PrefixExecSigmaTy S ℓ Pt, .bool, .bool])
    (fun {u} => wk1Ren (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) (t := u))
    (liftSessionComp (Pt := Pt) cRaw)
  have hRO := compOps_queriesIn_renComp isPbOrPow8A (fun _ => False)
    (Γ₂ := liftTy (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)) ::
      [PrefixExecSigmaTy S ℓ Pt, .bool, .bool])
    (fun {u} => wk1Ren (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) (t := u))
    (liftSessionComp (Pt := Pt) cRaw)
  have hLC := liftSessionComp_counts isPbEqE isPow8E isPbEqA isPow8A hLE_pb hLE_pw cRaw
  dsimp only [cRaw] at hRC hRO hLC
  rw [hRO.1, hRO.2, hRC.2.1, hRC.2.2.1, hRC.2.2.2.1, hRC.2.2.2.2.1, hRC.2.2.2.2.2,
    hLC.2.1, hLC.2.2.1, hLC.2.2.2.1, hLC.2.2.2.2.1, hLC.2.2.2.2.2]
  have hOptP8 : ∀ {Γ' : List (Ty (e2eSig ℓ))}
      (aE bE : E2EExprB ℓ MP Γ' (.opt (CryptoVerification.E2E.Costed.PB 32))),
      ExprOps isPbOrPow8E aE → ExprOps isPbOrPow8E bE →
      ExprOps isPbOrPow8E (optPow8EqE aE bE) ∧
      exprNodes (optPow8EqE aE bE) ≤ exprNodes aE + exprNodes bE + 25 ∧
      loopCntE (optPow8EqE aE bE) = loopCntE aE + loopCntE bE ∧
      pow8CountE isPbEqE (optPow8EqE aE bE) = pow8CountE isPbEqE aE + pow8CountE isPbEqE bE + 1 ∧
      pow8CountE isPow8E (optPow8EqE aE bE) = pow8CountE isPow8E aE + pow8CountE isPow8E bE + 2 := by
    intro Γ' aE bE ha hb
    dsimp only [optPow8EqE, eLet, eCaseOpt, isNoneE, e2ePureOp, e2eCryptoOp,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
      ExprOps, exprNodes, loopCntE, pow8CountE, isPbOrPow8E, isPbEqE, isPow8E]
    refine ⟨by repeat (first | exact trivial | exact ha | exact hb | exact Or.inl rfl | exact Or.inr rfl | constructor),
      by clear * -; omega, by clear * -; omega,
      by clear * -; simp only [Bool.false_eq_true, ↓reduceIte],
      by clear * -; simp only [Bool.false_eq_true, ↓reduceIte]⟩
  have hKP : ∀ {Γ' : List (Ty (e2eSig ℓ))}
      (sE : E2EExprB ℓ MP Γ' (e2eInitiatorEntryTy ℓ S)) (rE : E2EExprB ℓ MP Γ' (e2eRespEntryTy ℓ S)),
      ExprOps isPbOrPow8E sE → ExprOps isPbOrPow8E rE →
      ExprOps isPbOrPow8E (keyIndPartnerE sE rE) ∧
      exprNodes (keyIndPartnerE sE rE) ≤ exprNodes sE + exprNodes rE + 210 ∧
      loopCntE (keyIndPartnerE sE rE) = loopCntE sE + loopCntE rE ∧
      pow8CountE isPbEqE (keyIndPartnerE sE rE) = pow8CountE isPbEqE sE + pow8CountE isPbEqE rE + 7 ∧
      pow8CountE isPow8E (keyIndPartnerE sE rE) = pow8CountE isPow8E sE + pow8CountE isPow8E rE + 8 := by
    intro Γ' sE rE hs hr
    dsimp only [keyIndPartnerE, eLet]
    let Δ := (.prod (e2eInitiatorEntryTy ℓ S) (e2eRespEntryTy ℓ S)) :: Γ'
    let eI : E2EExprB ℓ MP Δ (.opt (CryptoVerification.E2E.Costed.PB 32)) := iePeerOpk (.fst (.var .zero))
    let eR : E2EExprB ℓ MP Δ (.opt (CryptoVerification.E2E.Costed.PB 32)) := reOpk (.snd (.var .zero))
    have hO := hOptP8 eI eR (by dsimp only [eI, iePeerOpk]; simp only [ExprOps])
      (by dsimp only [eR, reOpk]; simp only [ExprOps])
    have hON1 : exprNodes eI ≤ 8 := by dsimp only [eI, iePeerOpk, exprNodes]; decide
    have hON2 : exprNodes eR ≤ 8 := by dsimp only [eR, reOpk, exprNodes]; decide
    have hOL1 : loopCntE eI = 0 := rfl; have hOL2 : loopCntE eR = 0 := rfl
    have hOP1 : pow8CountE isPbEqE eI = 0 := rfl; have hOP2 : pow8CountE isPbEqE eR = 0 := rfl
    have hOW1 : pow8CountE isPow8E eI = 0 := rfl; have hOW2 : pow8CountE isPow8E eR = 0 := rfl
    dsimp only [eI, eR] at hO hON1 hON2 hOL1 hOL2 hOP1 hOP2 hOW1 hOW2
    dsimp only [iePeerIk, iePeerSpk, iePeerPq, ieHdr, reIk, reSpk, rePq, reHdr,
      hdrIkA, hdrEkA, hdrKemCt, e2ePureOp, e2eCryptoOp,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl,
      ExprOps, exprNodes, loopCntE, pow8CountE, isPbOrPow8E, isPbEqE, isPow8E] at hO hOP1 hOP2 hOW1 hOW2 ⊢
    refine ⟨by repeat (first | exact trivial | exact hs | exact hr | exact hO.1 | exact Or.inl rfl | exact Or.inr rfl | constructor),
      by have h1 := hO.2.1; clear * - h1 hON1 hON2; omega,
      by have h1 := hO.2.2.1; clear * - h1 hOL1 hOL2; omega,
      by have h1 := hO.2.2.2.1; rw [hOP1, hOP2] at h1; clear * - h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢; omega,
      by have h1 := hO.2.2.2.2; rw [hOW1, hOW2] at h1; clear * - h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢; omega⟩
  have hWon : ∀ {Γ' : List (Ty (e2eSig ℓ))} (nI : ℕ)
      (σE : E2EExprB ℓ MP Γ' (e2eDrvStateTy S ℓ)) (bE : E2EExprB ℓ MP Γ' .bool),
      ExprOps isPbOrPow8E σE → ExprOps isPbOrPow8E bE →
      ExprOps isPbOrPow8E (drvWonE nI σE bE) ∧ exprNodes (drvWonE nI σE bE) ≤ exprNodes σE + exprNodes bE + 40 ∧
      loopCntE (drvWonE nI σE bE) = loopCntE σE + loopCntE bE + 1 ∧
      pow8CountE isPbEqE (drvWonE nI σE bE) = pow8CountE isPbEqE σE + pow8CountE isPbEqE bE ∧
      pow8CountE isPow8E (drvWonE nI σE bE) = pow8CountE isPow8E σE + pow8CountE isPow8E bE := by
    intro Γ' nI σE bE hσ hb
    dsimp only [drvWonE, drvInsts, miGs, gsB, gsWin, eLet, eAny, eCaseOpt, boolEqE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
      ExprOps, exprNodes, loopCntE, pow8CountE]
    refine ⟨by repeat (first | exact trivial | exact hσ | exact hb | constructor),
      by clear * -; omega, by clear * -; omega, by clear * -; omega, by clear * -; omega⟩
  have hRaw : CompOps isPbOrPow8E cRaw ∧ QueriesIn (fun _ => False) cRaw ∧
      compNodes cRaw ≤ 485 ∧ loopCntC cRaw ≤ 6 ∧
      pow8CountC isPbEqE cRaw ≤ 10 ∧ pow8CountC isPow8E cRaw ≤ 8 ∧ compSamps cRaw ≤ 1 := by
    dsimp only [cRaw, finishPrefixHndlClampedC, drvPaused, drvSt, boolXorE, testedInitSessionsFreshHndlE,
      isKeyIndInitStillFreshHndlE, eLet, eAny, orE, stSess, stResp, ieTested, ieFresh, iePqHon,
      ieRev, reSendHon, reRev, Expr.v0, Expr.v1, Expr.v2,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step]
    have hKP0 := hKP
      (.snd (.var (Γ := (e2eRespEntryTy ℓ S) :: (Ty.prod (.list (e2eRespEntryTy ℓ S)) (e2eInitiatorEntryTy ℓ S)) ::
        (e2eInitiatorEntryTy ℓ S) :: (e2eKeyIndStateTy ℓ S) :: (.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)) ::
        [.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)]) (.succ .zero))) (.var .zero) trivial trivial
    have hW1 := hWon (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))
      (.fst (.var (Γ := (.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)) ::
        [.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)]) .zero)) (.bool true) trivial trivial
    have hW0 := hWon (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))
      (.fst (.var (Γ := (.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)) ::
        [.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)]) .zero)) (.bool false) trivial trivial
    dsimp only [CompOps, ExprOps, QueriesIn, compNodes, exprNodes, loopCntC, loopCntE,
      pow8CountC, pow8CountE, compSamps] at hKP0 hW1 hW0 ⊢
    refine ⟨by repeat (first | exact trivial | exact hKP0.1 | exact hW1.1 | constructor),
      by repeat (first | exact trivial | constructor),
      by have h1 := hKP0.2.1; have h2 := hW1.2.1; have h3 := hW0.2.1; clear * - h1 h2 h3; omega,
      by have h1 := hKP0.2.2.1; have h2 := hW1.2.2.1; have h3 := hW0.2.2.1; clear * - h1 h2 h3; omega,
      by have h1 := hKP0.2.2.2.1; have h2 := hW1.2.2.2.1; have h3 := hW0.2.2.2.1; clear * - h1 h2 h3; omega,
      by have h1 := hKP0.2.2.2.2; have h2 := hW1.2.2.2.2; have h3 := hW0.2.2.2.2; clear * - h1 h2 h3; omega,
      by clear * -; omega⟩
  have hLS := compOps_liftSessionComp hOpImp cRaw hRaw.1
  dsimp only [cRaw, Expr.v0, Expr.v1, Expr.v2] at hRaw hLS
  dsimp only [Expr.v0, Expr.v1, Expr.v2, ExprOps, exprNodes, loopCntE, pow8CountE]
  exact ⟨⟨⟨trivial, trivial, trivial⟩, hLS.1⟩, ⟨trivial, hLS.2 hRaw.2.1⟩,
    by have := hRaw.2.2.1; clear * - this; omega,
    by have := hRaw.2.2.2.1; clear * - this; omega,
    by have := hRaw.2.2.2.2.1; clear * - this; omega,
    by have := hRaw.2.2.2.2.2.1; clear * - this; omega,
    by have := hRaw.2.2.2.2.2.2; clear * - this; omega⟩

/-- Static compilation bounds for `R_hndlFin.finishP`. -/
theorem hndlPrefixFinishP_raw_stats {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hS : SetupFits32 S)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {k : ℕ} (_hk : k < qStart) (xP xO xF : ℕ) :
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let rc := guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xP xO xF
    let finP := compilePhase w E EC rc.fin Rp'.finish
    compNodes Rp'.finish ≤ 15000 ∧
    compLen E EC Rp'.finish ≤ 65000 ∧
    finP.length ≤ 85000 ∧
    wideSum (2 ^ 25) finP ≤ 2500000 ∧
    ramProgramBits finP ≤ 10000000 ∧
    progQueryCount finP ≤ 12 ∧
    progHaltCount finP ≤ 13 ∧
    progMacroCount finP = 0 := by
  intro twoOps qcs qDR qInst Rp' E EC rc finP
  have hℓ : 9 * ℓ + 2 ≤ 2 ^ 193 := nine_ell_le_of_ramWidthOK hWin.2 hW
  obtain ⟨hFitsIO, hio193⟩ := fits_and_succ_le_193_of_ramWidthOK hWin hW
  let c0 := finishPrefixHndlHaltedClampedC (S := S) (ℓ := ℓ) (Pt := Pt)
    (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
    (onlineClampedBudget b) qStart (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool, .bool]) (.fst .v0) .v1 .v2
  have hFinEq : Rp'.finish = hndlPrefixFinishPure S ℓ MP w (hwPos hWin) b qStart := rfl
  have hLitW : compLitW Rp'.finish ≤ 9600 := by
    have hPostLit0 : ∀ o (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP o).isSome = true),
        exprLitW ((modelRawTbl ℓ Pt (SessG ℓ) MP o).get ho).post = 0 := by
      rintro ((_ | os) | ((oe1 | oe2) | (_ | (_ | oe)))) ho
      · cases ho
      · cases os <;> rfl
      · cases oe1; rfl
      · cases oe2; rfl
      · rfl
      · rfl
      · cases oe <;> rfl
    have h1 := compLitW_liftC_le_6_size (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
      (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) hPostLit0
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c0)
    have hSmp : (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c0).size ≤ 1600 := by
      rw [size_reSampC]; exact finishPrefixHndlHaltedClampedC_size_le hS (onlineClampedBudget b) qStart
    have hInl : ∀ {Γ t} (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (withOpQ (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)) Γ t),
        compLitW (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ)) c) = compLitW c := by
      intro Γ t c; induction c <;> first | rfl | simp [Comp.inlR, compLitW, *]
    rw [hFinEq]
    have hEqLit : compLitW (hndlPrefixFinishPure S ℓ MP w (hwPos hWin) b qStart) =
        compLitW (liftC (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c0)) :=
      (compLitW_compUnInl _ _).trans ((compLitW_compUnInl _ _).trans (hInl _))
    exact hEqLit.trans_le (h1.trans ((Nat.mul_le_mul_left 6 hSmp).trans (by decide)))
  have hReS := hndlFin_raw_ast_stats S ℓ MP w (hwPos hWin) b qStart
  have hFin8 := hndlFin_liftC_stats ℓ MP qep w n hWin hℓ hLaw hPtW hP hSpqr
    (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c0) hReS.1 hReS.2.1
    (hndlFin_liftCPure MP w (hwPos hWin) (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) c0))
  dsimp only at hReS hFin8
  have hN : compNodes Rp'.finish ≤ 15000 :=
    hFinEq ▸ hFin8.1.trans ((Nat.mul_le_mul_left 30 hReS.2.2.1).trans (by decide))
  have hLenTight : compLen E EC Rp'.finish ≤ 65000 := by
    rw [hFinEq]
    refine hFin8.2.1.trans ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left 90 hReS.2.2.1) (Nat.mul_le_mul_left 460 hReS.2.2.2.1))
      (Nat.mul_le_mul_left 370 hReS.2.2.2.2.1)) (Nat.mul_le_mul_left 1400 hReS.2.2.2.2.2.1))
      (Nat.mul_le_mul_left 81 hReS.2.2.2.2.2.2)).trans (by decide))
  have hOpW : compOpW compOpW25 Rp'.finish ≤ 10000 :=
    hFinEq ▸ hFin8.2.2.1.trans ((Nat.add_le_add (Nat.mul_le_mul_left 500 hReS.2.2.2.2.1)
      (Nat.mul_le_mul_left 500 hReS.2.2.2.2.2.1)).trans (by decide))
  have hSmp : compSamps Rp'.finish ≤ 1 := hFinEq ▸ hFin8.2.2.2.1.le.trans hReS.2.2.2.2.2.2
  have hQ : compQW (prefQTag ℓ Pt MP w (hwPos hWin)) Rp'.finish ≤ 8 :=
    hFinEq ▸ hFin8.2.2.2.2.1.trans hReS.2.2.2.2.2.1
  have hH : compQW (prefHTag ℓ Pt MP w (hwPos hWin)) Rp'.finish ≤ 8 :=
    hFinEq ▸ hFin8.2.2.2.2.2.1.trans hReS.2.2.2.2.2.1
  have hM : compQW (prefMTag ℓ Pt MP w (hwPos hWin)) Rp'.finish = 0 :=
    hFinEq ▸ hFin8.2.2.2.2.2.2.1
  have hTagQW : compQW (prefixTagQW MP w (hwPos hWin)) Rp'.finish ≤ 2000000 :=
    hFinEq ▸ hFin8.2.2.2.2.2.2.2.trans ((Nat.mul_le_mul_left 250000 hReS.2.2.2.2.2.1).trans (by decide))
  clear hReS hFin8 hFinEq c0
  have hFB193 : compNatFB (sessionIOBound ℓ qep n) ≤ 2 ^ 193 := by
    have hn192 : sessionIOBound ℓ qep n < 2 ^ 192 :=
      lt_of_lt_of_le hFitsIO (Nat.pow_le_pow_right (by decide) hWin.2)
    dsimp only [compNatFB]; omega
  have hWr6 : rc.fin.pre.length + rc.fin.suf.length ≤ 16000 ∧
      wideSum (2 ^ 25) rc.fin.pre + wideSum (2 ^ 25) rc.fin.suf ≤ 1560 ∧
      (∀ k ∈ rc.fin.offs, k ≤ 2 ^ 25) ∧ rc.fin.dst = 3 := by
    have hwFB := wideBits_const_25_le_390 regFp hFB193
    have hbLen : (boolSerA (ℓ := ℓ) (Pt := Pt) w []).len = 13 := rfl
    have hsz := Computational.Proofs.WordRAM.Native.PqPhaseCodec.natFin2PC_size_wide
      (S := atomicSig ℓ Pt) (N₀ := 2 ^ 25) (enc := aEnc ℓ Pt)
      (hwPos hWin) (by norm_num) (hWin.2.trans (by norm_num))
      (compNatFB (sessionIOBound ℓ qep n)) (compReq E EC Rp'.finish) xF (compLen E EC Rp'.finish)
      (compNatTDF w) compNatTSF (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩
      boolPairLayA_noList (by rw [boolPairLayA_layMaxK]; norm_num)
      (boolSerA (ℓ := ℓ) (Pt := Pt) w []) (by norm_num : (3 : ℕ) ≤ 2 ^ 25) (fun o ho => sp_boolSerA [] o ho)
      (by rw [boolPairLayA_phaseDesLen, hbLen]; omega)
    rw [boolPairLayA_phaseDesLen, hbLen] at hsz; dsimp only [E, EC] at hsz
    refine ⟨by dsimp only [rc, guardedRC2Of, compNatRC2SaveQ, compFin2PC]; have := hsz.1; omega,
      by dsimp only [rc, guardedRC2Of, compNatRC2SaveQ, compFin2PC]; have := hsz.2.1; omega,
      fun k hk => (hsz.2.2 k hk).trans (by norm_num), rfl⟩
  have hER : ExtR 7 E :=
    (compFullEMF_extBounds_193 ℓ Pt w hWin.1 hWin.2 hℓ (extraTblOfTwoOps twoOps)
      (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps) (extraTblOfTwoOps_w twoOps)).1
  have hscR : SampR 7 (prefixSampCode ℓ Pt MP w (hwPos hWin)) :=
    Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampCodeR_R (hwPos hWin) (by decide) rfl
  have hReq6 := compReq_le_nodes E EC (by decide) hER (concreteExtCodeC_extRC _ _ (by decide) hscR qcs.qc_r) Rp'.finish
  have hGuard193 : 18 * ℓ + 2 ^ 23 ≤ 2 ^ 193 := by
    have : 18 * ℓ + 2 ^ 26 ≤ sessionIOBound ℓ qep n := by
      unfold sessionIOBound CryptoVerification.E2E.Abstract.sessionGameAnsBound
        CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
    omega
  have hG6 := compileComp_concreteExtCodeC_genW_shift (w := w) hWin.2 E compOpW25
    (compFullEMFInst_extWOp_25 ℓ Pt w hWin hℓ) (prefixSampCode ℓ Pt MP w (hwPos hWin))
    (fun s => atomicSampCodeR_primWShift_25 hWin.1 hWin.2 rfl s)
    qcs.qc (prefixTagQW MP w (hwPos hWin))
    (prefixLiftQueryCode_queryWShift_25 (capM := 9 * ℓ + 2 ^ 23) (capS := sessionIOBound ℓ qep n)
      MP (hwPos hWin) (hwFour hWin) hWin.2 (ptWidth_eq_and_le hPtW).2.1 (by omega) hGuard193)
    Rp'.finish
  obtain ⟨hPL6, hPW6, hPB6⟩ := compilePhase_len_wide_bits_25 E EC rc.fin Rp'.finish hG6
    hWr6.1 hWr6.2.1 hWr6.2.2.1 (by rw [hWr6.2.2.2]; omega) (by omega) (by omega)
  have hP6 := plainProg_compFin2PC ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compReq E EC Rp'.finish) xF (compLen E EC Rp'.finish) (compNatTDF w) compNatTSF 3
  have hRcFin : rc.fin = compFin2PC ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
      (compReq E EC Rp'.finish) xF (compLen E EC Rp'.finish) (compNatTDF w) compNatTSF 3 := rfl
  obtain ⟨hQ6, hH6, hM6⟩ := compilePhase_counts_le w E (plainExt_compFullEMFInst ℓ Pt w hWin) _
    (fun s => plainGen_atomicSampCodeR (I := prefixLiftIface ℓ Pt MP w (hwPos hWin)) (hwPos hWin) rfl s)
    qcs.qc _ _ _ (queryCountsOK_prefixLiftQueryCode ℓ Pt MP w (hwPos hWin) (hwFour hWin)
      (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)) rc.fin (hRcFin ▸ hP6.1) (hRcFin ▸ hP6.2) Rp'.finish
  clear hWr6 hER hscR hG6 hP6 hRcFin hFB193 hGuard193 hFitsIO hio193 hℓ
  dsimp only [finP, EC, prefixSampCode] at hLenTight hPL6 hPW6 hPB6 hQ6 hH6 hM6 ⊢
  exact ⟨hN, hLenTight, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Complete static relocation bounds on `R_hndlFin` and `wrapHaltCap2 ℓ R_hndlFin`. -/
theorem hndlPrefixWrap0_static_bounds {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (hLam : MP.sp.lam = 0)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {k : ℕ} (hk : k < qStart) (xP xO xF a₁ b₁ a₂ b₂ : ℕ) :
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let rc := guardedRC2Of S ℓ MP qep w n hWin Rp' twoOps qcs xP xO xF
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp' rc) [a₁, b₁] [a₂, b₂]
    let Rw0 := wrapHaltCap2 ℓ R
    R.r ≤ 252 ∧ Rw0.r ≤ 256 ∧ R.descBits ≤ 240000000 ∧
    relocTransducer2BitsTight Rw0 ≤ 1400000000 ∧
    Rw0.initP.length + Rw0.handlePreP.length + Rw0.chDoneP.length +
      Rw0.resumeP.length + Rw0.handlePostP.length + Rw0.finishP.length ≤ 2320000 := by
  rcases MP with ⟨P, ⟨C, K, Dh, encPt, encT, decT, lam⟩⟩
  dsimp only at hLam; subst hLam
  let MP : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
  intro twoOps qcs qDR qInst Rp' E EC rc R Rw0
  obtain ⟨hLenC, hDescC, _, _, ⟨_, _, _, hQSumC, hHSumC, _⟩⟩ :=
    haltedPrefixGuarded_raw_len_and_descBits S ℓ P C K qep decT encT Dh encPt hLaw hPtW hP hSpqr
      b qStart qs w n hWin hW k hk xP xO xF a₁ b₁ a₂ b₂
  obtain ⟨_, _, hFinLen, _, hFinBits, hFinQ, hFinH, _⟩ :=
    hndlPrefixFinishP_raw_stats S ℓ MP qep w n hWin hS hLaw hPtW hP hSpqr b qStart qs hW hk xP xO xF
  obtain ⟨hP1Eq, hP2Eq, hP3Eq, hP4Eq, hP5Eq⟩ :=
    hndlPrefixRedGuarded_guardedCompile_15_eq S ℓ MP qep w n hWin b qStart qDR qInst k twoOps qcs xP xO xF
  have hQS : ∀ {r : ℕ} (pc : ℕ) (xs : List (_root_.MainSecurity.RAMInstr r)),
      (advQuerySitesAux pc xs).length = progQueryCount xs := by
    intro r pc xs; induction xs generalizing pc with
    | nil => rfl
    | cons i _ ih =>
        cases i <;> simp [progQueryCount, advQuerySitesAux, List.countP_cons,
          Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isQueryInstr, ih]
  have hr252 : R.r ≤ 252 := by change numRegs ≤ 252; decide
  have hr256 : Rw0.r ≤ 256 := by dsimp only [Rw0, wrapHaltCap2]; omega
  unfold prefPhaseLenSum at hLenC; unfold prefPhaseQuerySum at hQSumC
  unfold prefPhaseHaltSum at hHSumC; unfold TwoStageRAMTransducer.descBits at hDescC
  dsimp only [withKindFuels2, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage] at hLenC hDescC hQSumC hHSumC
  have hSumLen : R.initP.length + R.handlePreP.length + R.chDoneP.length +
      R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ 2268506 := by
    dsimp only [R, withKindFuels2, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage]
    rw [hP1Eq, hP2Eq, hP3Eq, hP4Eq, hP5Eq]
    dsimp only [MP, Rp', rc, E, EC, twoOps, qcs, qDR, qInst] at hLenC hFinLen ⊢; omega
  have hSumDesc : R.descBits ≤ 240000000 := by
    unfold TwoStageRAMTransducer.descBits
    dsimp only [R, withKindFuels2, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage]
    rw [hP1Eq, hP2Eq, hP3Eq, hP4Eq, hP5Eq]
    dsimp only [MP, Rp', rc, E, EC, twoOps, qcs, qDR, qInst] at hDescC hFinBits ⊢; omega
  have hSumQ : progQueryCount R.initP + progQueryCount R.handlePreP + progQueryCount R.chDoneP +
      progQueryCount R.resumeP + progQueryCount R.handlePostP + progQueryCount R.finishP ≤ 2012 := by
    dsimp only [R, withKindFuels2, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage]
    rw [hP1Eq, hP2Eq, hP3Eq, hP4Eq, hP5Eq]
    dsimp only [MP, Rp', rc, E, EC, twoOps, qcs, qDR, qInst] at hQSumC hFinQ ⊢; omega
  have hSumH : progHaltCount R.initP + progHaltCount R.handlePreP + progHaltCount R.chDoneP +
      progHaltCount R.resumeP + progHaltCount R.handlePostP + progHaltCount R.finishP ≤ 2013 := by
    dsimp only [R, withKindFuels2, compileRed2B, Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage]
    rw [hP1Eq, hP2Eq, hP3Eq, hP4Eq, hP5Eq]
    dsimp only [MP, Rp', rc, E, EC, twoOps, qcs, qDR, qInst] at hHSumC hFinH ⊢; omega
  have hBase : relocTransducer2BitsTight R ≤ 1265000000 := by
    unfold relocTransducer2BitsTight relocPhaseBitsTight
    rw [hQS 0 R.initP, hQS 0 R.handlePreP, hQS 0 R.chDoneP, hQS 0 R.resumeP, hQS 0 R.handlePostP, hQS 0 R.finishP,
      ← haltCountAux_eq_advHaltSites 0 R.initP, ← haltCountAux_eq_advHaltSites 0 R.handlePreP,
      ← haltCountAux_eq_advHaltSites 0 R.chDoneP, ← haltCountAux_eq_advHaltSites 0 R.resumeP,
      ← haltCountAux_eq_advHaltSites 0 R.handlePostP, ← haltCountAux_eq_advHaltSites 0 R.finishP,
      haltCountAux_eq_progHaltCount R.initP, haltCountAux_eq_progHaltCount R.handlePreP,
      haltCountAux_eq_progHaltCount R.chDoneP, haltCountAux_eq_progHaltCount R.resumeP,
      haltCountAux_eq_progHaltCount R.handlePostP, haltCountAux_eq_progHaltCount R.finishP]
    unfold TwoStageRAMTransducer.descBits at hSumDesc
    clear * - hSumLen hSumDesc hSumQ hSumH; omega
  have hI := liftRegs4_relocPhaseBitsTight_le hr252 R.initP
  have hC := liftRegs4_relocPhaseBitsTight_le hr252 R.chDoneP
  have hF := liftRegs4_relocPhaseBitsTight_le hr252 R.finishP
  have hP := wrapHaltCapByTag_relocPhaseBitsTight_le hr252 (2 ^ 17 + 1) (18 * ℓ + 2 ^ 26 + 1)
    (by omega) (by omega) R.handlePreP (by rw [haltCountAux_eq_progHaltCount]; omega)
  have hR := wrapHaltCapConst_relocPhaseBitsTight_le hr252 (2 ^ 17) (by decide) R.resumeP
    (by rw [haltCountAux_eq_progHaltCount]; omega)
  have hO := wrapHaltCapByTag_relocPhaseBitsTight_le hr252 (2 ^ 17) (18 * ℓ + 2 ^ 26)
    (by omega) (by omega) R.handlePostP (by rw [haltCountAux_eq_progHaltCount]; omega)
  have hRelocRw0 : relocTransducer2BitsTight Rw0 ≤ 1400000000 := by
    dsimp only [Rw0, wrapHaltCap2, relocTransducer2BitsTight] at hBase ⊢
    rw [haltCountAux_eq_progHaltCount] at hP hR hO; omega
  have hLenRw0 : Rw0.initP.length + Rw0.handlePreP.length + Rw0.chDoneP.length +
      Rw0.resumeP.length + Rw0.handlePostP.length + Rw0.finishP.length ≤ 2320000 := by
    dsimp only [Rw0, wrapHaltCap2]
    rw [liftRegs4_length, liftRegs4_length, liftRegs4_length, wrapHaltCapByTag_length,
      wrapHaltCapConst_length, wrapHaltCapByTag_length,
      haltCountAux_eq_progHaltCount, haltCountAux_eq_progHaltCount, haltCountAux_eq_progHaltCount]
    omega
  exact ⟨hr252, hr256, hSumDesc, hRelocRw0, hLenRw0⟩

end FinishStaticBounds

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Auto.AstTactic  -- proof-setup: allow-public-import AstCostSpec / astCompM / astCompQF / auto_ast appear in exported bridges and close_multiFsSharp macro
public import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets  -- proof-setup: allow-public-import Fig8BaseQCCaps / DynIdsTransducers / AtomicSessionBridge / BundlesCompilers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceSharp  -- proof-setup: allow-public-import TightAdviceCore..Sharp metrics and caps appear in exported signatures
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.SessCoinCapsLib
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs

/-!
# Unified Tight `Fig8` / `OuterDF` Core, AST Bridges & Macros (`DynSpkRegimeTightFig8Core`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to `Specifications/`).

Consolidates `TightAdviceFig8Core`, `TightAdviceFig8Macros`, and `TightAdviceAstBridge` above
`TightAdvice{Core,Macro,Weight,QC,Sharp}`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (SMOp SMSamp smCodec smCodecDF smIface smIfaceDF)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG Fig8G FsG PrngG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface IdKey Ops Sig Ty
  UniformSamplerTag Var atomicCurveCheckOps atomicFig8Ops atomicPtDecOps atomicPureOps
  atomicSamplers atomicSessionOps atomicSig atomicSpqrKemOps bits ckaTargetIface fig8SmCodec
  fig8SmCodecDF fig8SmIface fig8SmIfaceDF fsaeadHeaderIface prngTargetIface reductionSizeBudget)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core
open ReductionDsl.Fig8Atomic (aeadDecExpr aeadEncExpr appAux chainGenExpr ckaInitAExpr ckaInitBExpr
  ckaRecvExpr ckaSendExpr defaultEExpr eqEExpr eqMExpr eqPtExpr fsInitRecvExpr fsInitSendExpr
  fsRecvExpr fsSendExpr idKeyLitExpr lamIExpr lctEqBody lPubOfExpr opGrp opPtEncPk opPure opSym
  optBytesEqExpr optPtEqExpr pkLitExpr prngInitExpr prngUpExpr smBlankExpr smEqCtExpr unitsPowExpr)
open ReductionDsl.MacroLift (callMacroAux guardRed)
open ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE liftRed qFree withOpQ)
open ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum curveTbl fig8Tbl fsTbl ptDecTbl sessTbl
  sessTblL)
open ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle callAdaptR callPureMacroAux
  compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open SessionCostedFig8.BundlesAdapters (ckaDFToFig8Adapters ckaToFig8Adapters fig8AdaptQ
  fig8AdaptQDF fig8AdaptR fig8AdaptRDF fig8SplitIn smDFToFig8Adapters smToFig8Adapters)
open SessionCostedFig8.BundlesCompilers (ckaOpMacro ckaPureAuxBundle ckaSampMacro compileCkaAtomic
  compileCkaDFAtomic compileFsAtomic compilePrngAtomic compilePrngDFAtomic compileSmAtomic
  compileSmDFAtomic fig8CkaOpsShallow fig8SmOpsShallow fsPureAuxBundle fsSampMacro prngPureAuxBundle
  prngSampMacro smDFPureAuxBundle smDFSampMacro smOpMacro smPureAuxBundle smSampMacro)
open SessionCostedFig8.BundlesMultiFsBase (callBinaryComp exprWk1 liftEnvMk3 substExpr
  substNoQueryComp substQueryComp)
open SessionCostedHalt (dummyFig8SmDFRed dummyFig8SmRed)
open Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface liftCompCoins liftCryptoOpExpr
  liftCurveOpExpr liftExpr liftOpExpr liftPureOpExpr liftSampComp liftTy renComp renExpr sessCurveOp
  sessPureOp sessSpqrKemOp sessSymOp wk1Comp wk1Expr zeroPqxdhPrims)
open Compile.Auto.AstMetric (AstCostSpec astCompM astCompQF astCompQF_renameM astCompM_renameM
  astExprM astExprQF astExprQF_renameM astExprM_renameM loopCtrlSpec macroLenSpec opWSpec
  qWeightSpec smallCtrlSpec sqWeightSpec tightLenSpec varCountSpec)
open Compile.CodeSize (compLitW compNodes exprLitW exprNodes)
open Compile.CodeSizeAssemble (CodecSmall)
open Compile.CodeSizeComp (ExtWC)
open Compile.CodeSizeCompile (SmallP)
open Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps compOpW exprOpW)
open Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Compile.CompCompile (compLen compReq)
open Compile.CompileCodec (CodecCode)
open Compile.CompileSim (compileRedB)
open Compile.CompileSimOn (RedQueriesIn)
open Compile.ExprCompile (ExtCode)
open Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW asmExtWC concreteCompMapCfmCode
  concreteCompMapCfmCode_W)
open Compile.LiftOpsOn (compOps_renameM exprOps_renameM)
open Compile.Phase (Hmax)
open Compile.ReSamp (queriesIn_reSampC reSampC reSampI reSampR)
open Compile.UnifSamp (wordCap)
open Native.SessLayPt (ptBitsOf)
open DynIdBase (IdsT PureOpLift dynExtOps dynInTy elimDynComp elimDynExpr elimDynRed instDynComp
  instDynExpr instDynRed pureOpLiftFig8)
open DynIdsCompile (dynFig8SingleRed dynPureAuxBind dynPureAuxInit mkInitOnlyDynRed)
open DynIdsTransducers (compileDynFig8Red compileDynOuterDFRed dynFig8FB dynFig8HB
  dynFig8SmCodecCode dynFig8SmDFCodecCode mkDynFig8RedParams mkDynOuterDFRedParams)
open TightAdviceBudget (Red1StaticCap)
open TightAdviceCore (ExtCodeCLBy ExtOpLen QueryLBy TblPostOpW0 asmExtCodeC_extCodeCLBy compLen_le_tightCompLen
  compLitCap compLitCap_inlOpsC compLitCap_le_six_size compLitCap_renameM compLitW_dropSamplePtC compLitW_inlOpsC
  compLitW_liftC_le_cap compLitW_reSampC compLitW_renameM' compOpW_dropSamplePtC compOpW_inlOpsC
  compOpW_liftC_le compOpW_mono compOpW_reSampC compOpW_renameM compileRedB_tight_cap exprLitCap
  exprLitW_renameM exprOpW_mono exprOpW_renameM isCompMFTbl0Op liftCompLen liftExprLen
  liftExprLen_of_qFree pureOpLenTight pureOpLenTight_ge_48 pureOpWTight sessOpLenTight sessOpWTight
  sessPureExtCode_extOpLen sessPureExtCode_extWOp_tight tightCompLen tightCompLen_dropSamplePtC
  tightCompLen_liftC_le tightCompLen_reSampC tightExprLen tightExprLen_renameM)
open TightAdviceMacro (SmallEnvMap compCtrlNodes compQWeight compSQWeight compVarCount exprVarCount
  exprVarCount_renameM liftCompLen_inlOpsC liftCompLen_renameM liftCompLen_substNoQueryComp_le
  liftExprLen_letE liftExprLen_renameM liftExprLen_substExpr_le macroCompLen macroCompLen_mono
  macroCompLen_renameM macroExprLen macroExprLen_mono macroExprLen_renameM qFree_renameM
  qFree_substExpr smallEnvMap_liftEnv1 smallEnvMap_liftEnvFold smallEnvMap_liftEnvFst
  smallEnvMap_liftEnvMk3 smallEnvMap_liftEnvPred2)
open TightAdviceWeight (cWeight liftCompLen_le_macroCompLen liftExprLen_le_macroExprLen
  liftOpMacroL liftQueryMacroL)
open TightAdviceQC (dfChalTagLen f8ChalTagLen sessTbl_postLen6 sessTbl_postOpW0)
open TightAdviceSharp (fig8CW fig8SharpOpMacroLDyn fig8SharpOpWCap liftOpMacroL_sessBase_sharp_le
  liftSampMacroL_ptStbl_sharp_le pureOpWTight_le_sharp sessBaseTagLenSharp sessGrpTagLenSharp
  sessOpWTight_le_sharp sessSpqrTagLenSharp sessSymTagLenSharp sharpOpMacroLDyn
  sharpPureOpMacroLDyn sharpPureOpWCap sharpSampM)
open Fig8AstOps (redOps_compilePureAuxRed redOps_guardRed sess_compReq_le_nodes)
open Fig8ChallCodecs (dfSessQueryCode fig8CapNat fsCapNat)
open Fig8Compile (compileFig8Adv compileRedB_reSampR compileSessAdv dropSamplePtC fig8ToSessOps
  inlOpsC inlOpsE inlOpsRed isSamplePt liftSessBaseRed noSamplePt_liftC noSamp ptStbl reSampEC
  sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Fig8DynSessionBudgets (Fig8BaseQCCaps)
open Fig8ExtCode (ckaSessQueryCode mkSessQueryCodeOfChal mkSessRedParams prngSessQueryCode
  reSampEC_sessBaseExtCodeC_eq reSampQC sessBaseExtCodeC sessBaseSampCode_L sessBaseSampCode_W
  sessPureExtCode)
open Fig8LiftNodes (compNodes_reSampC_eq)
open Fig8PhaseCodecs (aSortDesLen ckaSessQueryCode_queryL ckaSessQueryCode_queryR
  ckaSessQueryCode_queryW clampQueryCode clampQueryCode_queryW compileComp_clampQueryCode_eq
  compileRedB_clampQueryCode_eq compReq_clampQueryCode_eq dfSessQueryCode_queryL
  dfSessQueryCode_queryW fig8SmCodecCode_small fig8SmDFCodecCode_small fig8SmDFDesLen_le
  fig8SmDFQDesCode fig8SmDFQDesLen fig8SmDesLen_le fig8SmQDesCode fig8SmQDesLen fig8SmSerLen_le
  fig8SmallHmacOpB nativeRC_pcCaps phaseDesCode phaseDesLen prngSessQueryCode_queryL
  prngSessQueryCode_queryR prngSessQueryCode_queryW reSamp_liftFig8_queriesIn_small sLayPtDesLen_eq
  sLayPtPlainLen sessSmallTag sp_fig8SmDFQDesCode sp_fig8SmQDesCode sp_phaseDesCode)
open Fig8RedNodes (fig8SrcNodes ratchetCostBudget_le_sessionRAMTimeMax_of_le)
open Fig8RedParamsInst (ckaQC fig8Delta fig8FB fig8HB fig8QC fig8TS fig8_hWidth fsQC prngQC)
open Fig8SimBridge (fig8StepTD fig8StepTS)
open Fig8TightCodecs (f8SessQueryCode_tight f8SessQueryCode_tight_queryL
  f8SessQueryCode_tight_queryR f8SessQueryCode_tight_queryW
  fsSessQueryCode_tight_queryL fsSessQueryCode_tight_queryR fsSessQueryCode_tight_queryW
  mkSessQueryCodeOfChal_cap)
open LinkInst (pos_of_ramWordWindow)
open LinkSlices (fig8AnsCap fig8DFAnsCap fsAnsCap sessQueryMaxF8)
open OuterDFNativeKitPhase (nativeRC_reSampR)
open OuterDFSliceInst (dfSessQueryCode_opCap_queryR outerDFDelta outerDFTD outerDFTS
  outerDF_hWidth outerFB outerHB outerPhaseCostCap)
open SessCoinCapsLib (compLitW_liftC_le sessTbl_post_litW_zero)
open SessOpAnsCap (ckaPrngAnsCap ckaSessQueryCode_opCap dfSessQueryCode_opCap
  mkSessQueryCodeOfChal_opCap sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)
open SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)
open SpkExtCode (nativeRC)

/-! ## §0. Node Counts, `qFree`-Aware Metrics, `Auto.AstMetric` Bridges & Router Transfers -/

section CoreMetricsAndAstBridges

abbrev SessSharpQL {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} (W : OracleSpec ιW) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hw0 : 0 < w) (chalLen : I.Tag → ℕ)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) : Prop :=
  QueryLBy
    (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
    (sessBaseTagLenSharp chalLen)
    (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (clampQueryCode sessSmallTag qc))

private theorem sessBaseTagLenSharp_ge {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {k : ℕ} (hk : k ≤ 170) {chalLen : I.Tag → ℕ} (hChal : ∀ g₀, k ≤ chalLen g₀)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) :
    k ≤ sessBaseTagLenSharp chalLen g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨_, _⟩ | g₀)
  · exact nomatch h
  · dsimp only [sessBaseTagLenSharp]; omega
  · cases o <;>
      (dsimp only [sessBaseTagLenSharp, sessSymTagLenSharp]; (try split_ifs) <;> omega)
  · cases o <;> (dsimp only [sessBaseTagLenSharp, sessGrpTagLenSharp]; omega)
  · dsimp only [sessBaseTagLenSharp]; omega
  · dsimp only [sessBaseTagLenSharp]; omega
  · cases o <;> (dsimp only [sessBaseTagLenSharp, sessSpqrTagLenSharp]; omega)
  · dsimp only [sessBaseTagLenSharp]; omega
  · exact hChal g₀

abbrev liftOpCost := @liftOpMacroL

@[expose] def compLeafNodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => 1
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compLeafNodes c + compLeafNodes k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compLeafNodes b

@[expose] def compSmallCtrlNodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => 1
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compSmallCtrlNodes c + compSmallCtrlNodes k + 1
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSmallCtrlNodes b

@[expose] def compLoopCtrlNodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => 0
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compLoopCtrlNodes c + compLoopCtrlNodes k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compLoopCtrlNodes b + 1

@[expose] def exprQFree {S : Sig} {O : Ops S} (qOp : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => qOp o && exprQFree qOp a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprQFree qOp a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprQFree qOp a && exprQFree qOp b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprQFree qOp a && exprQFree qOp b && exprQFree qOp c

@[expose] def qfExprLen {S : Sig} {O : Ops S} (qOp : O.Op → Bool) (tOpL mOpL : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : ℕ :=
  if exprQFree qOp e then tightExprLen tOpL e else
  match e with
  | .var _ => 6
  | .unit | .bool _ | .nat _ | .none => 4
  | .nil => 11
  | .add a b | .sub a b | .and a b =>
      qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + 34
  | .mulK _ a | .divK _ a | .modK _ a | .not a => qfExprLen qOp tOpL mOpL a + 20
  | .lt a b => qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + 35
  | .eqN a b => qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + 39
  | .ite c a b =>
      qfExprLen qOp tOpL mOpL c + qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + 18
  | .pair a b => qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + 42
  | .fst a | .snd a => qfExprLen qOp tOpL mOpL a + 21
  | .inl a | .inr a | .some a => qfExprLen qOp tOpL mOpL a + 28
  | .caseOpt e n s =>
      qfExprLen qOp tOpL mOpL e + qfExprLen qOp tOpL mOpL n + qfExprLen qOp tOpL mOpL s + 33
  | .caseSum e l r =>
      qfExprLen qOp tOpL mOpL e + qfExprLen qOp tOpL mOpL l + qfExprLen qOp tOpL mOpL r + 51
  | .letE x b => qfExprLen qOp tOpL mOpL x + qfExprLen qOp tOpL mOpL b + 6
  | .op o a => qfExprLen qOp tOpL mOpL a + mOpL o + 6
  | .cons x l => qfExprLen qOp tOpL mOpL x + qfExprLen qOp tOpL mOpL l + 52
  | .len l => qfExprLen qOp tOpL mOpL l + 17
  | .take n l => qfExprLen qOp tOpL mOpL n + qfExprLen qOp tOpL mOpL l + 43
  | .appendL _ a b => qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + 61
  | .findB _ l q | .anyB _ l q => qfExprLen qOp tOpL mOpL l + qfExprLen qOp tOpL mOpL q + 59
  | .mapB _ l f => qfExprLen qOp tOpL mOpL l + qfExprLen qOp tOpL mOpL f + 64
  | .foldrB _ l z f =>
      qfExprLen qOp tOpL mOpL l + qfExprLen qOp tOpL mOpL z + qfExprLen qOp tOpL mOpL f + 181
  | .tconst a => qfExprLen qOp tOpL mOpL a + 25
  | .tget m i => qfExprLen qOp tOpL mOpL m + qfExprLen qOp tOpL mOpL i + 50
  | .tset m i a =>
      qfExprLen qOp tOpL mOpL m + qfExprLen qOp tOpL mOpL i + qfExprLen qOp tOpL mOpL a + 88

@[expose] def qfCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (qOp : O.Op → Bool) (tOpL mOpL : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => qfExprLen qOp tOpL mOpL e
  | _, _, .bind c k => qfCompLen qOp tOpL mOpL sW qW c + qfCompLen qOp tOpL mOpL sW qW k + 6
  | _, _, .ite b c d =>
      qfExprLen qOp tOpL mOpL b + qfCompLen qOp tOpL mOpL sW qW c +
        qfCompLen qOp tOpL mOpL sW qW d + (if exprQFree qOp b then 6 else 18)
  | _, _, .caseOpt e n s =>
      qfExprLen qOp tOpL mOpL e + qfCompLen qOp tOpL mOpL sW qW n +
        qfCompLen qOp tOpL mOpL sW qW s + (if exprQFree qOp e then 21 else 33)
  | _, _, .caseSum e l r =>
      qfExprLen qOp tOpL mOpL e + qfCompLen qOp tOpL mOpL sW qW l +
        qfCompLen qOp tOpL mOpL sW qW r + (if exprQFree qOp e then 39 else 51)
  | _, _, .sample s e => qfExprLen qOp tOpL mOpL e + sW s + 6
  | _, _, .query g e => qfExprLen qOp tOpL mOpL e + qW g + 6
  | _, _, .iter _ e b =>
      qfExprLen qOp tOpL mOpL e + qfCompLen qOp tOpL mOpL sW qW b +
        (if exprQFree qOp e then 28 else 40)
  | _, _, .findM _ l p | _, _, .anyM _ l p =>
      qfExprLen qOp tOpL mOpL l + qfCompLen qOp tOpL mOpL sW qW p +
        (if exprQFree qOp l then 47 else 59)
  | _, _, .mapM _ l f =>
      qfExprLen qOp tOpL mOpL l + qfCompLen qOp tOpL mOpL sW qW f +
        (if exprQFree qOp l then 52 else 64)
  | _, _, .consumeFirstM _ l p mk =>
      qfExprLen qOp tOpL mOpL l + qfCompLen qOp tOpL mOpL sW qW p +
        qfExprLen qOp tOpL mOpL mk + (if exprQFree qOp l && exprQFree qOp mk then 104 else 406)
  | _, _, .foldM _ l z f =>
      qfExprLen qOp tOpL mOpL l + qfExprLen qOp tOpL mOpL z + qfCompLen qOp tOpL mOpL sW qW f +
        (if exprQFree qOp l && exprQFree qOp z then 47 else 71)

/-- Dummy empty interface for evaluating `Expr`-only `AstCostSpec`s without a caller `I`. -/
@[expose] def nilIface (S : Sig) : Iface S unifSpec where
  fwdU n := query (spec := unifSpec) n; uCost := 0; Tag := Empty
  dom := Empty.elim; cod := Empty.elim; enc g := g.elim; dec g := g.elim
  qCost := Empty.elim; smp := ReductionDsl.Samplers.empty

@[expose] def leafCtrlSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where cRet := 1; cSample := fun _ => 1; cQuery := fun _ => 1

@[expose] def litWSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cNat n := 2 * bits n + 2; cMulK k := 2 * bits k + 2; cDivK k := 2 * bits k + 2
  cModK k := 2 * bits k + 2; cAppendL k := 2 * bits k + 2; cFindB k := 2 * bits k + 2
  cAnyB k := 2 * bits k + 2; cMapB k := 2 * bits k + 2; cFoldrB k := 2 * bits k + 2
  cIter k := 2 * bits k + 2; cFindM k := 2 * bits k + 2; cAnyM k := 2 * bits k + 2
  cMapM k := 2 * bits k + 2; cConsumeFirstM k := 2 * bits k + 2; cFoldM k := 2 * bits k + 2

private def litCapSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I :=
  { litWSpec S O I with cFoldrB k := 4 * bits k + 4, cConsumeFirstM k := 6 * bits k + 6 }

variable {S : Sig} {O O₁ O₂ : Ops S} {ι ι' ι₂ : Type}
  {T : OracleSpec ι} {T' : OracleSpec ι'} {T₂ : OracleSpec ι₂} {I : Iface S T}

private theorem exprQFree_eq (qOp : O.Op → Bool) {Γ t} (e : Expr O Γ t) :
    exprQFree qOp e = Compile.Auto.AstMetric.exprQFree (fun o => !qOp o) e := by
  induction e <;> simp only [exprQFree, Compile.Auto.AstMetric.exprQFree, Bool.not_not, *]

theorem qFree_eq_ast (tbl : OpQTbl O T') {Γ t} (e : Expr O Γ t) :
    qFree tbl e = Compile.Auto.AstMetric.exprQFree (fun o => (tbl o).isSome) e := by
  induction e <;> simp only [qFree, Compile.Auto.AstMetric.exprQFree, *]

theorem tightExprLen_eq_ast (I : Iface S T) (opL : O.Op → ℕ) (sL : I.smp.Samp → ℕ)
    (qL : I.Tag → ℕ) {Γ t} (e : Expr O Γ t) :
    tightExprLen opL e = astExprM (tightLenSpec I opL sL qL) e := by
  induction e <;> simp only [tightExprLen, astExprM, tightLenSpec, *] <;> omega

theorem macroExprLen_eq_ast (I : Iface S T) (opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ)
    (qW : I.Tag → ℕ) {Γ t} (e : Expr O Γ t) :
    macroExprLen opW e = astExprM (macroLenSpec I opW sW qW) e := by
  induction e <;> simp only [macroExprLen, astExprM, macroLenSpec, *] <;> omega

theorem macroCompLen_eq_ast (opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ t} (c : Comp O I Γ t) :
    macroCompLen opW sW qW c = astCompM (macroLenSpec I opW sW qW) c := by
  induction c <;>
    simp only [macroCompLen, astCompM, macroLenSpec, macroExprLen_eq_ast I opW sW qW, *] <;> omega

theorem qfExprLen_eq_ast (I : Iface S T) (qOp : O.Op → Bool) (tOpL mOpL : O.Op → ℕ)
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) {Γ t} (e : Expr O Γ t) :
    qfExprLen qOp tOpL mOpL e =
      astExprQF (fun o => !qOp o)
        (tightLenSpec I tOpL (fun s => sW s + 6) (fun g => qW g + 6))
        (macroLenSpec I (fun o => mOpL o + 6) (fun s => sW s + 6) (fun g => qW g + 6)) e := by
  induction e <;> first
    | rfl
    | (unfold qfExprLen astExprQF; rw [exprQFree_eq]; split_ifs
       · exact tightExprLen_eq_ast I tOpL _ _ _
       · simp only [macroLenSpec, *]; omega)

theorem qfCompLen_eq_ast (qOp : O.Op → Bool) (tOpL mOpL : O.Op → ℕ)
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) {Γ t} (c : Comp O I Γ t) :
    qfCompLen qOp tOpL mOpL sW qW c =
      astCompQF (fun o => !qOp o)
        (tightLenSpec I tOpL (fun s => sW s + 6) (fun g => qW g + 6))
        (macroLenSpec I (fun o => mOpL o + 6) (fun s => sW s + 6) (fun g => qW g + 6)) c := by
  induction c <;> (
    simp only [qfCompLen, astCompQF, tightLenSpec, macroLenSpec,
      qfExprLen_eq_ast I qOp tOpL mOpL sW qW, exprQFree_eq, *]; (try split_ifs) <;> omega)

theorem liftExprLen_eq_ast (I : Iface S T) (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    (sT sM : I.smp.Samp → ℕ) (qT qM : I.Tag → ℕ) {Γ t} (e : Expr O Γ t) :
    liftExprLen tbl opL qL_op e =
      astExprQF (fun o => (tbl o).isSome) (tightLenSpec I opL sT qT)
        (macroLenSpec I (liftOpMacroL tbl opL qL_op) sM qM) e := by
  induction e <;> first
    | (dsimp only [liftExprLen, qFree, astExprQF, Compile.Auto.AstMetric.exprQFree, ↓reduceIte]; rfl)
    | (unfold liftExprLen astExprQF; rw [qFree_eq_ast tbl]; split_ifs
       · exact tightExprLen_eq_ast I opL sT qT _
       · simp only [macroLenSpec, liftOpMacroL, *]; (try split_ifs) <;> omega)

theorem exprOpW_eq_ast (I : Iface S T) (opW : O.Op → ℕ) {Γ t} (e : Expr O Γ t) :
    exprOpW opW e = astExprM (opWSpec I opW) e := by
  induction e <;> simp only [exprOpW, astExprM, opWSpec, *] <;> omega

theorem compOpW_eq_ast (opW : O.Op → ℕ) {Γ t} (c : Comp O I Γ t) :
    compOpW opW c = astCompM (opWSpec I opW) c := by
  induction c <;> simp only [compOpW, astCompM, opWSpec, exprOpW_eq_ast I opW, *] <;> omega

theorem exprVarCount_eq_ast (I : Iface S T) {Γ t} (e : Expr O Γ t) :
    exprVarCount e = astExprM (varCountSpec S O I) e := by
  induction e <;> simp only [exprVarCount, astExprM, varCountSpec, *] <;> omega

theorem compVarCount_eq_ast {Γ t} (c : Comp O I Γ t) :
    compVarCount c = astCompM (varCountSpec S O I) c := by
  induction c <;>
    simp only [compVarCount, astCompM, varCountSpec, exprVarCount_eq_ast I, *] <;> omega

theorem exprLitW_eq_ast (I : Iface S T) {Γ t} (e : Expr O Γ t) :
    exprLitW e = astExprM (litWSpec S O I) e := by
  induction e <;> simp only [exprLitW, astExprM, litWSpec, *] <;> omega

theorem compLitW_eq_ast {Γ t} (c : Comp O I Γ t) :
    compLitW c = astCompM (litWSpec S O I) c := by
  induction c <;> simp only [compLitW, astCompM, litWSpec, exprLitW_eq_ast I, *] <;> omega

private theorem exprLitCap_eq_ast (I : Iface S T) {Γ t} (e : Expr O Γ t) :
    exprLitCap e = astExprM (litCapSpec S O I) e := by
  induction e <;> simp only [exprLitCap, astExprM, litCapSpec, litWSpec, *] <;> omega

private theorem compLitCap_eq_ast {Γ t} (c : Comp O I Γ t) :
    compLitCap c = astCompM (litCapSpec S O I) c := by
  induction c <;>
    simp only [compLitCap, astCompM, litCapSpec, litWSpec, exprLitCap_eq_ast I, *] <;> omega

local macro "prove_ctrl_eq_ast" fn:ident "," sp:term "," spId:ident : tactic =>
  `(tactic| (
    have he0 : ∀ {Δ u} (e : Expr O Δ u), astExprM $sp e = 0 := by
      intro _ _ e; induction e <;> (simp only [astExprM, *]; rfl)
    induction ‹Comp _ _ _ _› <;>
      (simp only [$fn:ident, astCompM, he0, *]; dsimp only [$spId:ident]; try omega)))

theorem compQWeight_eq_ast (qW : I.Tag → ℕ) {Γ t} (c : Comp O I Γ t) :
    compQWeight qW c = astCompM (qWeightSpec I qW) c := by
  prove_ctrl_eq_ast compQWeight, (qWeightSpec I qW), qWeightSpec

theorem compSQWeight_eq_ast (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) {Γ t} (c : Comp O I Γ t) :
    compSQWeight sW qW c = astCompM (sqWeightSpec I sW qW) c := by
  prove_ctrl_eq_ast compSQWeight, (sqWeightSpec I sW qW), sqWeightSpec

theorem compSmallCtrlNodes_eq_ast {Γ t} (c : Comp O I Γ t) :
    compSmallCtrlNodes c = astCompM (smallCtrlSpec S O I) c := by
  prove_ctrl_eq_ast compSmallCtrlNodes, (smallCtrlSpec S O I), smallCtrlSpec

theorem compLoopCtrlNodes_eq_ast {Γ t} (c : Comp O I Γ t) :
    compLoopCtrlNodes c = astCompM (loopCtrlSpec S O I) c := by
  prove_ctrl_eq_ast compLoopCtrlNodes, (loopCtrlSpec S O I), loopCtrlSpec

private theorem compLeafNodes_eq_ast {Γ t} (c : Comp O I Γ t) :
    compLeafNodes c = astCompM (leafCtrlSpec S O I) c := by
  prove_ctrl_eq_ast compLeafNodes, (leafCtrlSpec S O I), leafCtrlSpec

/-- Universal `AstCostSpec` re-indexing across signatures, ops, samplers, and query tags. -/
@[expose] def mapStructSpec {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι₁ ι₂ : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S₁ T₁} (I₂ : Iface S₂ T₂)
    (sp : AstCostSpec S₁ O₁ I₁) (fOp : O₂.Op → ℕ) (fS : I₂.smp.Samp → ℕ) (fQ : I₂.Tag → ℕ) :
    AstCostSpec S₂ O₂ I₂ where
  cVar := sp.cVar; cUnit := sp.cUnit; cBool := sp.cBool; cNat := sp.cNat; cNone := sp.cNone
  cNil := sp.cNil; cOp := fOp; cNot := sp.cNot; cFst := sp.cFst; cSnd := sp.cSnd
  cInl := sp.cInl; cInr := sp.cInr; cSome := sp.cSome; cLen := sp.cLen; cTconst := sp.cTconst
  cMulK := sp.cMulK; cDivK := sp.cDivK; cModK := sp.cModK; cAdd := sp.cAdd; cSub := sp.cSub
  cLt := sp.cLt; cEqN := sp.cEqN; cAnd := sp.cAnd; cPair := sp.cPair; cCons := sp.cCons
  cTake := sp.cTake; cTget := sp.cTget; cLetE := sp.cLetE; cAppendL := sp.cAppendL
  cFindB := sp.cFindB; cAnyB := sp.cAnyB; cMapB := sp.cMapB; cIte := sp.cIte
  cCaseOpt := sp.cCaseOpt; cCaseSum := sp.cCaseSum; cTset := sp.cTset; cFoldrB := sp.cFoldrB
  cRet := sp.cRet; cBind := sp.cBind; cCIte := sp.cCIte; cCCaseOpt := sp.cCCaseOpt
  cCCaseSum := sp.cCCaseSum; cSample := fS; cQuery := fQ; cIter := sp.cIter
  cFindM := sp.cFindM; cAnyM := sp.cAnyM; cMapM := sp.cMapM
  cConsumeFirstM := sp.cConsumeFirstM; cFoldM := sp.cFoldM

private abbrev mapAstSpec (I₂ : Iface S T₂) (sp : AstCostSpec S O I)
    (fOp : O₁.Op → ℕ) (fS : I₂.smp.Samp → ℕ) (fQ : I₂.Tag → ℕ) : AstCostSpec S O₁ I₂ :=
  mapStructSpec I₂ sp fOp fS fQ

/-- Pointwise binary combination of two `AstCostSpec`s. -/
@[expose] def zipSpec (f : ℕ → ℕ → ℕ) (a b : AstCostSpec S O I) : AstCostSpec S O I where
  cVar := f a.cVar b.cVar; cUnit := f a.cUnit b.cUnit; cBool := f a.cBool b.cBool
  cNat n := f (a.cNat n) (b.cNat n); cNone := f a.cNone b.cNone; cNil := f a.cNil b.cNil
  cOp o := f (a.cOp o) (b.cOp o); cNot := f a.cNot b.cNot; cFst := f a.cFst b.cFst
  cSnd := f a.cSnd b.cSnd; cInl := f a.cInl b.cInl; cInr := f a.cInr b.cInr
  cSome := f a.cSome b.cSome; cLen := f a.cLen b.cLen; cTconst := f a.cTconst b.cTconst
  cMulK k := f (a.cMulK k) (b.cMulK k); cDivK k := f (a.cDivK k) (b.cDivK k)
  cModK k := f (a.cModK k) (b.cModK k); cAdd := f a.cAdd b.cAdd; cSub := f a.cSub b.cSub
  cLt := f a.cLt b.cLt; cEqN := f a.cEqN b.cEqN; cAnd := f a.cAnd b.cAnd
  cPair := f a.cPair b.cPair; cCons := f a.cCons b.cCons; cTake := f a.cTake b.cTake
  cTget := f a.cTget b.cTget; cLetE := f a.cLetE b.cLetE
  cAppendL k := f (a.cAppendL k) (b.cAppendL k); cFindB k := f (a.cFindB k) (b.cFindB k)
  cAnyB k := f (a.cAnyB k) (b.cAnyB k); cMapB k := f (a.cMapB k) (b.cMapB k)
  cIte := f a.cIte b.cIte; cCaseOpt := f a.cCaseOpt b.cCaseOpt
  cCaseSum := f a.cCaseSum b.cCaseSum; cTset := f a.cTset b.cTset
  cFoldrB k := f (a.cFoldrB k) (b.cFoldrB k); cRet := f a.cRet b.cRet
  cBind := f a.cBind b.cBind; cCIte := f a.cCIte b.cCIte
  cCCaseOpt := f a.cCCaseOpt b.cCCaseOpt; cCCaseSum := f a.cCCaseSum b.cCCaseSum
  cSample s := f (a.cSample s) (b.cSample s); cQuery g := f (a.cQuery g) (b.cQuery g)
  cIter k := f (a.cIter k) (b.cIter k); cFindM k := f (a.cFindM k) (b.cFindM k)
  cAnyM k := f (a.cAnyM k) (b.cAnyM k); cMapM k := f (a.cMapM k) (b.cMapM k)
  cConsumeFirstM k := f (a.cConsumeFirstM k) (b.cConsumeFirstM k)
  cFoldM k := f (a.cFoldM k) (b.cFoldM k)

@[expose] def addSpec (a b : AstCostSpec S O I) : AstCostSpec S O I := zipSpec (· + ·) a b

@[expose] def scaleSpec (m : ℕ) (a : AstCostSpec S O I) : AstCostSpec S O I :=
  zipSpec (fun _ x => m * x) a a

private theorem astExprM_addSpec (a b : AstCostSpec S O I) {Γ t} (e : Expr O Γ t) :
    astExprM a e + astExprM b e = astExprM (addSpec a b) e := by
  induction e <;> simp only [astExprM, addSpec, zipSpec] at * <;> omega

theorem astCompM_addSpec (a b : AstCostSpec S O I) {Γ t} (c : Comp O I Γ t) :
    astCompM a c + astCompM b c = astCompM (addSpec a b) c := by
  induction c <;>
    simp only [astCompM, ← astExprM_addSpec a b] at * <;> dsimp only [addSpec, zipSpec] at * <;> omega

private theorem astExprM_scaleSpec (m : ℕ) (a : AstCostSpec S O I) {Γ t} (e : Expr O Γ t) :
    m * astExprM a e = astExprM (scaleSpec m a) e := by
  induction e <;> simp only [astExprM, scaleSpec, zipSpec, Nat.mul_add, *]

private theorem astCompM_scaleSpec (m : ℕ) (a : AstCostSpec S O I) {Γ t} (c : Comp O I Γ t) :
    m * astCompM a c = astCompM (scaleSpec m a) c := by
  induction c <;> simp only [astCompM, scaleSpec, zipSpec, Nat.mul_add, astExprM_scaleSpec m a, *]

@[expose] def varOpQSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → ℕ) (qW : I.Tag → ℕ) : AstCostSpec S O I :=
  addSpec (addSpec (varCountSpec S O I) (opWSpec I opW)) (qWeightSpec I qW)

theorem compVarOpQ_eq_ast (opW : O.Op → ℕ) (qW : I.Tag → ℕ) {Γ t} (c : Comp O I Γ t) :
    compVarCount c + compOpW opW c + compQWeight qW c = astCompM (varOpQSpec I opW qW) c := by
  rw [compVarCount_eq_ast, compOpW_eq_ast, compQWeight_eq_ast, astCompM_addSpec, astCompM_addSpec]
  rfl

@[expose] def cWeightSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opM opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) : AstCostSpec S O I :=
  addSpec (scaleSpec 434 (macroLenSpec I opM sW qW)) (opWSpec I opW)

theorem cWeightForm_eq_ast (opM opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ t} (c : Comp O I Γ t) :
    434 * macroCompLen opM sW qW c + compOpW opW c = astCompM (cWeightSpec I opM opW sW qW) c := by
  rw [macroCompLen_eq_ast, compOpW_eq_ast, astCompM_scaleSpec, astCompM_addSpec]; rfl

theorem exprOps_of_opW_zero {P : O.Op → Prop} {w : O.Op → ℕ} (hw : ∀ o, w o = 0 → P o)
    {Γ t} {e : Expr O Γ t} (h : astExprM (opWSpec I w) e ≤ 0) : ExprOps P e := by
  induction e with
  | op o _ ih =>
    dsimp only [astExprM] at h; change w o + _ ≤ 0 at h
    exact ⟨hw o (by omega), ih (by omega)⟩
  | _ =>
    simp only [astExprM, ExprOps] at h ⊢
    repeat (first | trivial | constructor | exact ‹_ → _› (by omega))

theorem compOps_of_opW_zero {P : O.Op → Prop} {w : O.Op → ℕ} (hw : ∀ o, w o = 0 → P o)
    {Γ t} {c : Comp O I Γ t} (h : astCompM (opWSpec I w) c ≤ 0) : CompOps P c := by
  induction c <;> (
    simp only [astCompM, CompOps] at h ⊢
    repeat (first | constructor | exact exprOps_of_opW_zero (I := I) hw (by omega)
                  | exact ‹_ → _› (by omega)))

theorem astExprM_renExpr (sp : AstCostSpec S O I) ⦃Γ Δ : List (Ty S)⦄ ⦃t : Ty S⦄
    (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t) : astExprM sp (renExpr f e) = astExprM sp e := by
  induction e generalizing Δ <;> simp only [renExpr, astExprM, *]

theorem astCompM_renComp (sp : AstCostSpec S O I) ⦃Γ Δ : List (Ty S)⦄ ⦃t : Ty S⦄
    (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    astCompM sp (renComp f c) = astCompM sp c := by
  induction c generalizing Δ <;> simp only [renComp, astCompM, astExprM_renExpr, *]

theorem astExprM_wk1Expr (sp : AstCostSpec S O I) ⦃a b : Ty S⦄ ⦃Γ : List (Ty S)⦄
    (e : Expr O [a] b) : astExprM sp (wk1Expr (Γ := Γ) e) = astExprM sp e :=
  astExprM_renExpr sp _ e

theorem astCompM_wk1Comp (sp : AstCostSpec S O I) ⦃a b : Ty S⦄ ⦃Γ : List (Ty S)⦄
    (c : Comp O I [a] b) : astCompM sp (wk1Comp (Γ := Γ) c) = astCompM sp c :=
  astCompM_renComp sp _ c

section E2ELiftBridge

abbrev ESigLoc (ℓ : ℕ) := SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eSig ℓ

abbrev EOpsLoc (ℓ : ℕ) (C : Crypto) (K : MlKem) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :=
  SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ zeroPqxdhPrims C K decT encT

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

@[expose] def liftE2ESpec {ι : Type} {T : OracleSpec ι} (I' : Iface (atomicSig ℓ Pt) T)
    (hsmp : I'.smp = atomicSamplers ℓ Pt) (sp : AstCostSpec (atomicSig ℓ Pt) AOps I') :
    AstCostSpec (ESigLoc ℓ) (EOpsLoc ℓ C K decT encT) (coinE2EIface I') :=
  mapStructSpec (coinE2EIface I') sp
    (fun o => astExprM { sp with cVar := 0 }
      (liftOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) o
        (.var (Γ := [liftTy (Pt := Pt) ((EOpsLoc ℓ C K decT encT).dom o)]) .zero)))
    (fun s => astCompM { sp with cVar := 0 }
      (liftSampComp (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) I' hsmp s (.var (Γ := [.unit]) .zero)))
    Empty.elim

omit [SampleableType Pt] in
private theorem astExprM_liftOpExpr {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (sp : AstCostSpec (atomicSig ℓ Pt) AOps I') (o : (EOpsLoc ℓ C K decT encT).Op)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr AOps Γ (liftTy (Pt := Pt) ((EOpsLoc ℓ C K decT encT).dom o))) :
    astExprM sp (liftOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) o a) =
      astExprM { sp with cVar := 0 }
        (liftOpExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) o
          (.var (Γ := [liftTy (Pt := Pt) ((EOpsLoc ℓ C K decT encT).dom o)]) .zero)) +
        astExprM sp a := by
  rcases o with o | cc | c
  · cases o <;>
      simp only [liftOpExpr, liftPureOpExpr, sessPureOp, astExprM, Nat.add_zero] <;> try ac_rfl
  · cases cc <;>
      simp only [liftOpExpr, liftCurveOpExpr, sessCurveOp, astExprM, Nat.add_zero] <;> try ac_rfl
  · cases c <;> simp only [liftOpExpr, liftCryptoOpExpr, sessPureOp, sessSymOp, sessSpqrKemOp,
      astExprM, Nat.add_zero] <;> try ac_rfl

theorem astExprM_liftExpr {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (hsmp : I'.smp = atomicSamplers ℓ Pt) (sp : AstCostSpec (atomicSig ℓ Pt) AOps I')
    ⦃Γ : List (Ty (ESigLoc ℓ))⦄ ⦃t : Ty (ESigLoc ℓ)⦄ (e : Expr (EOpsLoc ℓ C K decT encT) Γ t) :
    astExprM sp (liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) e) = astExprM (liftE2ESpec I' hsmp sp) e := by
  induction e with
  | op o a ih => dsimp only [liftExpr, astExprM]; rw [astExprM_liftOpExpr, ih]; rfl
  | _ => simp only [liftExpr, astExprM, *]; rfl

theorem astCompM_liftCompCoins {ι : Type} {T : OracleSpec ι} {I' : Iface (atomicSig ℓ Pt) T}
    (hsmp : I'.smp = atomicSamplers ℓ Pt) (sp : AstCostSpec (atomicSig ℓ Pt) AOps I')
    ⦃Γ : List (Ty (ESigLoc ℓ))⦄ ⦃t : Ty (ESigLoc ℓ)⦄
    (c : Comp (EOpsLoc ℓ C K decT encT) (coinE2EIface I') Γ t) :
    astCompM sp (liftCompCoins (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hsmp c) =
      astCompM (liftE2ESpec I' hsmp sp) c := by
  have hS : ∀ (s : UniformSamplerTag
      SpecLemmas.Reductions.E2E.CompositionCostedTables.E2EUnifBase) {Δ} (a : Expr AOps Δ .unit),
      astCompM sp (liftSampComp (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) I' hsmp s a) =
        astCompM { sp with cVar := 0 }
          (liftSampComp (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) I' hsmp s (.var (Γ := [.unit]) .zero)) + astExprM sp a := by
    rcases I' with ⟨fwdU, uCost, Tag, dom, cod, enc, dec, qCost, smp⟩
    dsimp only at hsmp; subst hsmp
    intro s _ a
    rcases s with _ | N | (_ | _) <;> simp only [liftSampComp, astCompM, astExprM, Nat.add_zero]
  induction c with
  | query g _ => exact g.elim
  | sample s a => dsimp only [liftCompCoins, astCompM]; rw [hS, astExprM_liftExpr hsmp]; rfl
  | _ => simp only [liftCompCoins, astCompM, astExprM_liftExpr, *]; rfl

end E2ELiftBridge

private theorem astExprM_inlOpsE (sp : AstCostSpec S (Ops.sum O₁ O₂) I) {Γ t} (e : Expr O₁ Γ t) :
    astExprM sp (inlOpsE (O₂ := O₂) e) =
      astExprM (mapAstSpec I sp (fun o => sp.cOp (.inl o)) sp.cSample sp.cQuery) e := by
  induction e with
  | op o _ ih => exact congrArg (sp.cOp (.inl o) + ·) ih
  | _ => simp only [inlOpsE, astExprM, *]; rfl

private theorem astCompM_inlOpsC (sp : AstCostSpec S (Ops.sum O₁ O₂) I) {Γ t} (c : Comp O₁ I Γ t) :
    astCompM sp (inlOpsC (O₂ := O₂) c) =
      astCompM (mapAstSpec I sp (fun o => sp.cOp (.inl o)) sp.cSample sp.cQuery) c := by
  induction c <;> simp only [inlOpsC, astCompM, astExprM_inlOpsE, *] <;> rfl

private theorem astCompM_dynPureAuxInit_le {ℓ : ℕ} {Pt : Type} {O₂ : Ops (atomicSig ℓ Pt)}
    {I₂ : Iface (atomicSig ℓ Pt) T} (sp : AstCostSpec (atomicSig ℓ Pt) O₂ I₂)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t) :
    astCompM sp (dynPureAuxInit c) ≤
      astCompM sp c + sp.cBind + sp.cRet + sp.cPair + 2 * sp.cUnit + sp.cFst + sp.cSnd + sp.cVar := by
  cases c with
  | bind c₁ _ =>
    cases c₁ with
    | ret _ =>
      dsimp only [dynPureAuxInit]; unfold dynPureAuxBind
      split <;> (simp only [astCompM, astExprM, Expr.v0, astCompM_renameM]; omega)
    | _ => simp only [dynPureAuxInit, astCompM, astExprM, Expr.v0, astCompM_renameM]; omega
  | _ => simp only [dynPureAuxInit, astCompM, astExprM, Expr.v0, astCompM_renameM]; omega

theorem compLeafNodes_renameM {Γ Δ t} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    compLeafNodes (c.renameM ρ) = compLeafNodes c := by
  rw [compLeafNodes_eq_ast, compLeafNodes_eq_ast, astCompM_renameM]

theorem compSmallCtrlNodes_renameM {Γ Δ t} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    compSmallCtrlNodes (c.renameM ρ) = compSmallCtrlNodes c := by
  rw [compSmallCtrlNodes_eq_ast, compSmallCtrlNodes_eq_ast, astCompM_renameM]

theorem compLoopCtrlNodes_renameM {Γ Δ t} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    compLoopCtrlNodes (c.renameM ρ) = compLoopCtrlNodes c := by
  rw [compLoopCtrlNodes_eq_ast, compLoopCtrlNodes_eq_ast, astCompM_renameM]

theorem exprQFree_renameM (qOp : O.Op → Bool) {Γ Δ t}
    (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    exprQFree qOp (e.renameM ρ) = exprQFree qOp e := by
  rw [exprQFree_eq, exprQFree_eq, Compile.Auto.AstMetric.exprQFree_renameM]

theorem qfExprLen_renameM (qOp : O.Op → Bool) (tOpL mOpL : O.Op → ℕ) {Γ Δ t}
    (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    qfExprLen qOp tOpL mOpL (e.renameM ρ) = qfExprLen qOp tOpL mOpL e := by
  rw [qfExprLen_eq_ast (nilIface S) qOp tOpL mOpL Empty.elim Empty.elim,
    qfExprLen_eq_ast (nilIface S) qOp tOpL mOpL Empty.elim Empty.elim, astExprQF_renameM]

theorem qfCompLen_renameM (qOp : O.Op → Bool) (tOpL mOpL : O.Op → ℕ)
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) {Γ Δ t}
    (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    qfCompLen qOp tOpL mOpL sW qW (c.renameM ρ) = qfCompLen qOp tOpL mOpL sW qW c := by
  rw [qfCompLen_eq_ast, qfCompLen_eq_ast, astCompQF_renameM]

theorem two_mul_compLeafNodes_le {Γ t} (c : Comp O I Γ t) :
    2 * compLeafNodes c ≤ compSmallCtrlNodes c + compLoopCtrlNodes c + 1 := by
  induction c <;> (dsimp only [compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]; omega)

private theorem compLeafNodes_le_smallCtrl {Γ t} (c : Comp O I Γ t) :
    compLeafNodes c ≤ compSmallCtrlNodes c := by
  induction c <;> (dsimp only [compLeafNodes, compSmallCtrlNodes]; omega)

private theorem compCtrlNodes_eq_small_add_loop {Γ t} (c : Comp O I Γ t) :
    compCtrlNodes c = compSmallCtrlNodes c + compLoopCtrlNodes c := by
  induction c <;> simp only [compCtrlNodes, compSmallCtrlNodes, compLoopCtrlNodes, *] <;> omega

theorem compLitCap_elimDynComp_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O)
    (hMk : ∀ {Γ} (p : AtomicPureOp) (e : Expr O Γ ((atomicPureOps ℓ Pt).dom p)),
      exprLitCap (L.mkPure p e) = exprLitCap e)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (idA idB : IdentityKey) :
    ∀ {Γ t} (c : Comp (dynExtOps O) I Γ t),
      compLitCap (elimDynComp L c) = compLitCap (instDynComp L idA idB c) := by
  have hE : ∀ {Γ t} (e : Expr (dynExtOps O) Γ t),
      exprLitCap (elimDynExpr L e) = exprLitCap (instDynExpr L idA idB e) := by
    intro _ _ e; induction e with
    | op o a ih =>
      rcases o with o | (b | b)
      · dsimp only [elimDynExpr, instDynExpr, exprLitCap]; exact ih
      · cases b <;>
          (dsimp only [elimDynExpr, instDynExpr]
           simp only [Bool.false_eq_true, ↓reduceIte, hMk, exprLitCap, ih, Nat.add_zero])
      · dsimp only [elimDynExpr, instDynExpr, exprLitCap]
        rw [hMk]
        change exprLitCap (elimDynExpr L a) +
            exprLitCap (t := (atomicPureOps ℓ Pt).cod (.bytesCat 33 33)) _ = _
        rw [hMk]; dsimp only [exprLitCap]; rw [hMk, hMk]
        split_ifs <;> dsimp only [exprLitCap] <;> omega
    | _ => simp only [elimDynExpr, instDynExpr, exprLitCap, *]
  intro _ _ c
  induction c <;> (simp only [elimDynComp, instDynComp, compLitCap, *]; try simp only [hE])

theorem compLeafNodes_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ t} (c : Comp O₁ I₁ Γ t) :
    compLeafNodes (compilePureAuxComp M c) =
      compLeafNodes c + compSQWeight (fun s => compLeafNodes (M.sampMacro s))
        (fun g => compLeafNodes (M.queryMacro g)) c := by
  induction c <;>
    (simp only [compilePureAuxComp, callMacroAux, compLeafNodes, compSQWeight,
      compLeafNodes_renameM, *]; try omega)

theorem compSmallCtrlNodes_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ t} (c : Comp O₁ I₁ Γ t) :
    compSmallCtrlNodes (compilePureAuxComp M c) =
      compSmallCtrlNodes c + compSQWeight (fun s => compSmallCtrlNodes (M.sampMacro s) + 1)
        (fun g => compSmallCtrlNodes (M.queryMacro g) + 1) c := by
  induction c <;>
    (simp only [compilePureAuxComp, compSmallCtrlNodes, compSQWeight, callMacroAux,
      compSmallCtrlNodes_renameM, *]; try omega)

theorem compLoopCtrlNodes_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ t} (c : Comp O₁ I₁ Γ t) :
    compLoopCtrlNodes (compilePureAuxComp M c) =
      compLoopCtrlNodes c + compSQWeight (fun s => compLoopCtrlNodes (M.sampMacro s))
        (fun g => compLoopCtrlNodes (M.queryMacro g)) c := by
  induction c <;>
    (simp only [compilePureAuxComp, compLoopCtrlNodes, compSQWeight, callMacroAux,
      compLoopCtrlNodes_renameM, *]; try omega)

section CompilePureAuxQf
variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
  {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}

private theorem qFree_compilePureAuxExpr (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (tbl : OpQTbl O₂ T') (qOp : O₁.Op → Bool)
    (hOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true) {Γ t} (e : Expr O₁ Γ t) :
    exprQFree qOp e = true → qFree tbl (compilePureAuxExpr M e) = true := by
  induction e with
  | op o _ iha =>
    intro h; obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp h
    dsimp only [compilePureAuxExpr, callPureMacroAux, qFree]
    rw [qFree_renameM, hOp o ho, iha ha]; rfl
  | _ =>
    intro h; simp only [compilePureAuxExpr, exprQFree, qFree, Bool.and_eq_true] at h ⊢; try tauto

private theorem tightExprLen_compilePureAuxExpr_le_of_qFree
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opL : O₂.Op → ℕ)
    (qOp : O₁.Op → Bool) (tOpL : O₁.Op → ℕ)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o)
    {Γ t} (e : Expr O₁ Γ t) :
    exprQFree qOp e = true → tightExprLen opL (compilePureAuxExpr M e) ≤ tightExprLen tOpL e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; exact le_rfl
  | op o _ iha =>
    intro h; obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp h
    have := iha ha; have := htOp o ho
    dsimp only [compilePureAuxExpr, callPureMacroAux, tightExprLen]
    rw [tightExprLen_renameM]; omega
  | _ =>
    intro h; dsimp only [exprQFree] at h; dsimp only [compilePureAuxExpr, tightExprLen]
    first
      | (rename_i ih; have := ih h; omega)
      | (rename_i iha ihb; obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
         have := iha ha; have := ihb hb; omega)
      | (rename_i iha ihb ihc; obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp h
         obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
         have := iha ha; have := ihb hb; have := ihc hc; omega)

private theorem liftExprLen_compilePureAuxExpr_le_qf (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (tbl : OpQTbl O₂ T') (opL : O₂.Op → ℕ) (qL_op : {o : O₂.Op // (tbl o).isSome = true} → ℕ)
    (qOp : O₁.Op → Bool) (tOpL mOpL : O₁.Op → ℕ)
    (hqOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o)
    (hmOp : ∀ o, liftExprLen tbl opL qL_op (M.opMacro o) ≤ mOpL o) {Γ t} (e : Expr O₁ Γ t) :
    liftExprLen tbl opL qL_op (compilePureAuxExpr M e) ≤ qfExprLen qOp tOpL mOpL e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o _ _ =>
    conv_rhs => unfold qfExprLen
    split_ifs with hq
    · rw [liftExprLen_of_qFree _ _ _ _ (qFree_compilePureAuxExpr M tbl qOp hqOp _ hq)]
      exact tightExprLen_compilePureAuxExpr_le_of_qFree M opL qOp tOpL htOp _ hq
    · have := hmOp o; dsimp only [compilePureAuxExpr, callPureMacroAux]
      rw [liftExprLen_letE, liftExprLen_renameM]; omega
  | _ =>
    conv_rhs => unfold qfExprLen
    split_ifs with hq
    · rw [liftExprLen_of_qFree _ _ _ _ (qFree_compilePureAuxExpr M tbl qOp hqOp _ hq)]
      exact tightExprLen_compilePureAuxExpr_le_of_qFree M opL qOp tOpL htOp _ hq
    · dsimp only [compilePureAuxExpr]; conv_lhs => unfold liftExprLen
      split_ifs with h2
      · simp only [qFree, Bool.and_eq_true] at h2; simp only [tightExprLen]
        simp_all only [liftExprLen_of_qFree]; omega
      · dsimp only [ReductionDsl.MacroLift.mapTy]; omega

theorem liftCompLen_compilePureAuxComp_le_qf (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (E : TEmbed T T') (tbl : OpQTbl O₂ T') (stbl : SampQTbl I₂ T') (opL : O₂.Op → ℕ) (sL : ℕ)
    (qL : (withOpQ I₂ E tbl stbl).Tag → ℕ)
    (qOp : O₁.Op → Bool) (tOpL mOpL : O₁.Op → ℕ) (sW : I₁.smp.Samp → ℕ) (qW : I₁.Tag → ℕ)
    (hqOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o)
    (hmOp : ∀ o, liftExprLen tbl opL (fun g => qL (.inl g)) (M.opMacro o) ≤ mOpL o)
    (hsW : ∀ s, liftCompLen I₂ E tbl stbl opL sL qL (M.sampMacro s) ≤ sW s)
    (hqW : ∀ g, liftCompLen I₂ E tbl stbl opL sL qL (M.queryMacro g) ≤ qW g)
    {Γ t} (c : Comp O₁ I₁ Γ t) :
    liftCompLen I₂ E tbl stbl opL sL qL (compilePureAuxComp M c) ≤
      qfCompLen qOp tOpL mOpL sW qW c := by
  have hE := fun {Γ' t'} e =>
    liftExprLen_compilePureAuxExpr_le_qf M tbl opL (fun g => qL (.inl g))
      qOp tOpL mOpL hqOp htOp hmOp (Γ := Γ') (t := t') e
  induction c with
  | ret e => exact hE e
  | bind => dsimp only [compilePureAuxComp, liftCompLen, qfCompLen]; omega
  | sample s e | query s e =>
    have := hE e; dsimp only [compilePureAuxComp, callMacroAux, liftCompLen, qfCompLen]
    rw [liftCompLen_renameM]
    first | (have := hsW s; omega) | (have := hqW s; omega)
  | consumeFirstM _ l _ mk | foldM _ l mk =>
    have := hE l; have := hE mk; dsimp only [compilePureAuxComp, liftCompLen, qfCompLen]
    cases hql : exprQFree qOp l <;> cases hqm : exprQFree qOp mk <;>
      first
        | (rw [qFree_compilePureAuxExpr M tbl qOp hqOp l hql,
              qFree_compilePureAuxExpr M tbl qOp hqOp mk hqm]
           simp only [Bool.and_self, ↓reduceIte]; omega)
        | (simp only [Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
           split_ifs <;> omega)
  | _ =>
    have := hE ‹Expr _ _ _›; dsimp only [compilePureAuxComp, liftCompLen, qfCompLen]
    cases hq : exprQFree qOp ‹Expr _ _ _› with
    | true => rw [qFree_compilePureAuxExpr M tbl qOp hqOp _ hq]; simp only [↓reduceIte]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

end CompilePureAuxQf

section SubstQueryUltra

local macro "sq_dsimp" : tactic =>
  `(tactic| (
    dsimp only [substQueryComp, liftCompLen, compOpW, compQWeight,
      compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]))

private theorem liftExprLen_bin_le' {tbl : OpQTbl O T'} {opL : O.Op → ℕ}
    {qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ}
    {Γ t₁ t₂} (a : Expr O Γ t₁) (b : Expr O Γ t₂) :
    liftExprLen tbl opL qL_op (.pair a b) ≤
      liftExprLen tbl opL qL_op a + liftExprLen tbl opL qL_op b + 42 := by
  cases h : qFree tbl (.pair a b) with
  | true =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [liftExprLen_of_qFree _ _ _ _ h, liftExprLen_of_qFree _ _ _ _ ha,
      liftExprLen_of_qFree _ _ _ _ hb]
    dsimp only [tightExprLen]; omega
  | false =>
    (conv_lhs => unfold liftExprLen); simp only [h, Bool.false_eq_true, ↓reduceIte]; exact le_rfl

private theorem liftExprLen_cons_le' {tbl : OpQTbl O T'} {opL : O.Op → ℕ}
    {qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ}
    {Γ t} (x : Expr O Γ t) (l : Expr O Γ t.list) :
    liftExprLen tbl opL qL_op (.cons x l) ≤
      liftExprLen tbl opL qL_op x + liftExprLen tbl opL qL_op l + 52 := by
  cases h : qFree tbl (.cons x l) with
  | true =>
    obtain ⟨hx, hl⟩ := Bool.and_eq_true_iff.mp h
    rw [liftExprLen_of_qFree _ _ _ _ h, liftExprLen_of_qFree _ _ _ _ hx,
      liftExprLen_of_qFree _ _ _ _ hl]
    dsimp only [tightExprLen]; omega
  | false =>
    (conv_lhs => unfold liftExprLen); simp only [h, Bool.false_eq_true, ↓reduceIte]; exact le_rfl

section SubstQueryUltraCore
variable {S : Sig} {O : Ops S} {ι₁ ι₂ ι' : Type}
  {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {T' : OracleSpec ι'}
  {I₁ : Iface S T₁} {I₂ : Iface S T₂} {rStTy : Ty S}
  (E₁ : TEmbed T₁ T') (E₂ : TEmbed T₂ T') (tbl : OpQTbl O T')
  (stbl₁ : SampQTbl I₁ T') (stbl₂ : SampQTbl I₂ T')
  (hSt1 : ∀ s, (stbl₁ s).isSome = false)
  (opL opW : O.Op → ℕ) (sL : ℕ)
  (qL₁ : (withOpQ I₁ E₁ tbl stbl₁).Tag → ℕ) (qL₂ : (withOpQ I₂ E₂ tbl stbl₂).Tag → ℕ)
  (hqOp : ∀ g, qL₂ (.inl g) = qL₁ (.inl g))
  (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
    Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
  (hMapSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)),
    liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (mapSamp s e) ≤
      liftExprLen tbl opL (fun g => qL₂ (.inl g)) e + sL + (if qFree tbl e then 0 else 12))
  (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
  (qCap : I₁.Tag → ℕ)
  (hqImpl : ∀ g, liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (qImpl g) ≤ qCap g)
  (rCap : ℕ) (hr15 : 15 ≤ rCap)

include hSt1 hqOp hMapSamp hqImpl hr15

theorem liftCompLen_substQueryComp_ultra :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
      {rExpr : Expr O Δ rStTy},
      SmallEnvMap tbl opL opW envMap →
      liftExprLen tbl opL (fun g => qL₂ (.inl g)) rExpr ≤ rCap →
      (c : Comp O I₁ Γ t) →
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (substQueryComp mapSamp qImpl envMap rExpr c) ≤
        liftCompLen I₁ E₁ tbl stbl₁ opL sL qL₁ c + compQWeight qCap c + 9 * compVarCount c +
          (78 + rCap) * compLeafNodes c + 12 * compSmallCtrlNodes c +
          (900 + rCap) * compLoopCtrlNodes c := by
  have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
  have hBin := @liftExprLen_bin_le' _ _ _ _ tbl opL (fun g => qL₂ (.inl g))
  have hSub : ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u},
      SmallEnvMap tbl opL opW envMap → ∀ (e : Expr O Γ t),
      liftExprLen tbl opL (fun g => qL₁ (.inl g)) (substExpr envMap e) ≤
        liftExprLen tbl opL (fun g => qL₁ (.inl g)) e + 9 * exprVarCount e :=
    fun hE e => liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hE e
  intro Γ Δ t envMap rExpr hEnv hrL c
  have hNoQ : ∀ {Γ' Δ' : List (Ty S)} {t' : Ty S} {em : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u}
      {rE : Expr O Δ' rStTy},
      SmallEnvMap tbl opL opW em → liftExprLen tbl opL (fun g => qL₂ (.inl g)) rE ≤ rCap →
      ∀ (c' : Comp O I₁ Γ' t'), 1 ≤ compLoopCtrlNodes c' →
      (hc0 : c'.queries (fun _ => 1) (fun _ => 0) = 0) →
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂
        (.bind (substNoQueryComp mapSamp em c' hc0) (.ret (.pair (.var .zero) (exprWk1 rE)))) ≤
        liftCompLen I₁ E₁ tbl stbl₁ opL sL qL₁ c' + compQWeight qCap c' + 9 * compVarCount c' +
          (78 + rCap) * compLeafNodes c' + 12 * compSmallCtrlNodes c' +
          (900 + rCap) * compLoopCtrlNodes c' := by
    intro _ _ t' em rE hE hR c' hloop hc0
    have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL qL₁ qL₂
      hqOp mapSamp hMapSamp hE c' hc0
    have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := t') rE) ≤ rCap := by
      dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hR
    have hp := hBin (.var .zero : Expr O (t' :: _) t') (exprWk1 rE)
    rw [liftExprLen_of_qFree _ _ _ (.var .zero) rfl] at hp
    have : 54 + rCap ≤ (888 + rCap) * compLoopCtrlNodes c' :=
      (by omega : 54 + rCap ≤ 888 + rCap).trans (Nat.le_mul_of_pos_right _ hloop)
    have : 12 * compLoopCtrlNodes c' + (888 + rCap) * compLoopCtrlNodes c' =
        (900 + rCap) * compLoopCtrlNodes c' := by ring
    rw [compCtrlNodes_eq_small_add_loop, Nat.mul_add] at hnq
    dsimp only [liftCompLen, tightExprLen] at hnq hp ⊢; omega
  have hZero : ∀ {Γ' Δ' t' u'} (e0 : Expr O Δ' u') (rE : Expr O Δ' rStTy),
      qFree tbl e0 = true → tightExprLen opL e0 ≤ 33 →
      liftExprLen tbl opL (fun g => qL₂ (.inl g)) rE ≤ rCap →
      ∀ (c' : Comp O I₁ Γ' t'), 1 ≤ compLoopCtrlNodes c' →
      liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair e0 rE) ≤
        liftCompLen I₁ E₁ tbl stbl₁ opL sL qL₁ c' + compQWeight qCap c' + 9 * compVarCount c' +
          (78 + rCap) * compLeafNodes c' + 12 * compSmallCtrlNodes c' +
          (900 + rCap) * compLoopCtrlNodes c' := by
    intro _ _ _ _ e0 rE hq0 ht0 hR c' hloop
    have hp := hBin e0 rE; rw [liftExprLen_of_qFree _ _ _ e0 hq0] at hp
    have := (by omega : 75 + rCap ≤ 900 + rCap).trans (Nat.le_mul_of_pos_right _ hloop); omega
  induction c generalizing Δ rExpr with
  | ret e =>
    sq_dsimp; have hp := hBin (substExpr envMap e) rExpr; have := hSub hEnv e
    rw [hfn] at hp hrL ⊢; omega
  | bind _ _ ihc ihk =>
    sq_dsimp; have := ihc hEnv hrL
    have := ihk (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero))
      (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    simp only [Nat.mul_add, Nat.mul_one]; omega
  | sample s e =>
    sq_dsimp; have := hSub hEnv e; have := hMapSamp s (substExpr envMap e)
    have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g))
        (exprWk1 (a := I₁.smp.sTy s) rExpr) ≤ rCap := by
      dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
    have hp := hBin (.var .zero : Expr O (I₁.smp.sTy s :: Δ) _) (exprWk1 rExpr)
    rw [liftExprLen_of_qFree _ _ _ (.var .zero) rfl] at hp
    simp only [hSt1 s, Bool.false_eq_true, ↓reduceDIte, hfn,
      qFree_substExpr tbl hEnv e, tightExprLen] at *; omega
  | query g e =>
    dsimp only [substQueryComp, callBinaryComp]; sq_dsimp; rw [liftCompLen_renameM]
    have hp := hBin (substExpr envMap e) rExpr; have := hSub hEnv e; have := hqImpl g
    rw [liftExprLen_of_qFree _ _ _ (.snd (.var .zero)) rfl,
      liftExprLen_of_qFree _ _ _ (.fst (.var (.succ .zero))) rfl]
    dsimp only [tightExprLen]; rw [hfn] at hp hrL ⊢; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    sq_dsimp; have := hSub hEnv b
    have hwk : ∀ {a}, liftExprLen tbl opL (fun g => qL₂ (.inl g))
        (exprWk1 (a := a) rExpr) ≤ rCap := fun {_} => by
      dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
    rw [hfn, qFree_substExpr tbl hEnv b]; simp only [Nat.mul_add, Nat.mul_one]
    first
      | (have := ihc hEnv hrL; have := ihd hEnv hrL; omega)
      | (have := ihc hEnv hrL; have := ihd (smallEnvMap_liftEnv1 hEnv) hwk; omega)
      | (have := ihc (smallEnvMap_liftEnv1 hEnv) hwk
         have := ihd (smallEnvMap_liftEnv1 hEnv) hwk; omega)
  | iter _ x _ ih =>
    sq_dsimp; have hp := hBin (substExpr envMap x) rExpr; have := hSub hEnv x
    have := ih (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero))
      (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    rw [hfn] at hp hrL ⊢; simp only [Nat.mul_add, Nat.mul_one]; split_ifs <;> omega
  | foldM _ l z _ ih =>
    sq_dsimp; have := hSub hEnv l; have := hSub hEnv z; have hp := hBin (substExpr envMap z) rExpr
    have := ih (smallEnvMap_liftEnvFold hEnv) (rExpr := .snd (.var (.succ .zero)))
      (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    rw [hfn] at hp hrL ⊢; simp only [Nat.mul_add, Nat.mul_one]; split_ifs <;> omega
  | @findM _ tElem K l p ih =>
    cases K with
    | zero =>
      exact hZero (.none : Expr O Δ tElem.opt) rExpr rfl (by dsimp only [tightExprLen]; omega)
        hrL (.findM 0 l p) (by dsimp only [compLoopCtrlNodes]; omega)
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.findM (K + 1) l p) (by dsimp only [compLoopCtrlNodes]; omega) hc0
      · sq_dsimp; have hl := hSub hEnv l; have hp := hBin (.none : Expr O Δ tElem.opt) rExpr
        let accTy := Ty.prod tElem.opt rStTy
        have := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        rw [hfn] at hp hrL ⊢; generalize (fun g => qL₁ (.inl g)) = f₁ at hl hp hrL ⊢
        rw [liftExprLen_of_qFree _ _ _ .none rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ (.fst (.var (.succ .zero))) rfl,
          liftExprLen_of_qFree _ _ _ (.var (.succ (.succ .zero))) rfl]
        simp only [liftExprLen_of_qFree, qFree, tightExprLen, Bool.and_true, Bool.true_and,
          ↓reduceIte, Nat.mul_add, Nat.mul_one] at hp ⊢; split_ifs <;> omega
  | @anyM _ tElem K l p ih =>
    cases K with
    | zero =>
      exact hZero (.bool false : Expr O Δ .bool) rExpr rfl (by dsimp only [tightExprLen]; omega)
        hrL (.anyM 0 l p) (by dsimp only [compLoopCtrlNodes]; omega)
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.anyM (K + 1) l p) (by dsimp only [compLoopCtrlNodes]; omega) hc0
      · sq_dsimp; have hl := hSub hEnv l; have hp := hBin (.bool false : Expr O Δ .bool) rExpr
        let accTy := Ty.prod .bool rStTy
        have := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        rw [hfn] at hp hrL ⊢; generalize (fun g => qL₁ (.inl g)) = f₁ at hl hp hrL ⊢
        rw [liftExprLen_of_qFree _ _ _ (.bool false) rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ (.fst (.var (.succ .zero))) rfl,
          liftExprLen_of_qFree _ _ _ (.var (.succ .zero)) rfl]
        simp only [qFree, tightExprLen, Bool.true_and, ↓reduceIte, Nat.mul_add, Nat.mul_one] at hp ⊢
        split_ifs <;> omega
  | @mapM _ tElem uElem K l f ih =>
    cases K with
    | zero =>
      exact hZero (.nil : Expr O Δ uElem.list) rExpr rfl (by dsimp only [tightExprLen]; omega)
        hrL (.mapM 0 l f) (by dsimp only [compLoopCtrlNodes]; omega)
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.mapM (K + 1) l f) (by dsimp only [compLoopCtrlNodes]; omega) hc0
      · sq_dsimp; have hl := hSub hEnv l; have hp := hBin (.nil : Expr O Δ uElem.list) rExpr
        let accTy := Ty.prod uElem.list rStTy
        have := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        rw [hfn] at hp hrL ⊢; generalize (fun g => qL₁ (.inl g)) = f₁ at hl hp hrL ⊢
        rw [liftExprLen_of_qFree _ _ _ .nil rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ (.fst (.var .zero)) rfl,
          liftExprLen_of_qFree _ _ _ .nil rfl]
        simp only [liftExprLen_of_qFree, qFree, tightExprLen, Bool.and_true, Bool.true_and,
          ↓reduceIte, Nat.mul_add, Nat.mul_one] at hp ⊢; split_ifs <;> omega
  | @consumeFirstM _ tElem K l p mk ih =>
    cases K with
    | zero =>
      exact hZero (.pair (.bool false) .nil : Expr O Δ (.prod .bool tElem.list)) rExpr rfl
        (by dsimp only [tightExprLen]; omega) hrL (.consumeFirstM 0 l p mk)
        (by dsimp only [compLoopCtrlNodes]; omega)
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.consumeFirstM (K + 1) l p mk) (by dsimp only [compLoopCtrlNodes]; omega) hc0
      · sq_dsimp; have hl := hSub hEnv l
        let innerTy := Ty.prod .bool tElem.list; let accTy := Ty.prod innerTy rStTy
        have hmk := hSub (smallEnvMap_liftEnvMk3 (y := .prod .bool rStTy) (x := accTy) hEnv) mk
        have hp := hBin (.pair (.bool false) .nil : Expr O Δ innerTy) rExpr
        have := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv)
          (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy))
          (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        let mk' := substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk
        let tailE : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list :=
          .snd (.fst (.var (.succ (.succ .zero))))
        let stE : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) rStTy := .snd (.var .zero)
        have hmkP := hBin (.pair (.bool true) (.cons mk' tailE)) stE
        have hmkP2 := hBin (.bool true) (.cons mk' tailE)
        have hmkC := @liftExprLen_cons_le' _ _ _ _ tbl opL (fun g => qL₂ (.inl g)) _ _ mk' tailE
        rw [hfn] at hp hrL hmkP hmkP2 hmkC ⊢
        generalize (fun g => qL₁ (.inl g)) = f₁ at hl hmk hp hrL hmkP hmkP2 hmkC ⊢
        rw [liftExprLen_of_qFree _ _ _ (.pair (.bool false) .nil) rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ stE rfl] at hmkP
        rw [liftExprLen_of_qFree _ _ _ (.bool true) rfl] at hmkP2
        rw [liftExprLen_of_qFree _ _ _ tailE rfl] at hmkC
        rw [liftExprLen_of_qFree _ _ _ (.fst (.fst (.var (.succ .zero)))) rfl,
          liftExprLen_of_qFree _ _ _ (.fst (.var .zero)) rfl,
          liftExprLen_of_qFree _ _ _ (.snd (.fst (.var .zero))) rfl,
          liftExprLen_of_qFree _ _ _ .nil rfl]
        simp only [liftExprLen_of_qFree, qFree, tightExprLen, Bool.and_true, Bool.true_and,
          ↓reduceIte, Nat.mul_add, Nat.mul_one, mk', tailE, stE] at hp hmkP hmkP2 hmkC ⊢
        split_ifs <;> omega

theorem liftCompLen_substQueryComp_sharp
    {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    {rExpr : Expr O Δ rStTy} (hEnv : SmallEnvMap tbl opL opW envMap)
    (hrL : liftExprLen tbl opL (fun g => qL₂ (.inl g)) rExpr ≤ rCap) (c : Comp O I₁ Γ t) :
    liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (substQueryComp mapSamp qImpl envMap rExpr c) ≤
      liftCompLen I₁ E₁ tbl stbl₁ opL sL qL₁ c + compQWeight qCap c + 9 * compVarCount c +
        (90 + rCap) * compSmallCtrlNodes c + (900 + rCap) * compLoopCtrlNodes c := by
  have h1 := liftCompLen_substQueryComp_ultra E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL qL₁ qL₂ hqOp
    mapSamp hMapSamp qImpl qCap hqImpl rCap hr15 hEnv hrL c
  have h2 := Nat.mul_le_mul_left (78 + rCap) (compLeafNodes_le_smallCtrl c)
  have h3 : (78 + rCap) * compSmallCtrlNodes c + 12 * compSmallCtrlNodes c =
      (90 + rCap) * compSmallCtrlNodes c := by ring
  omega

end SubstQueryUltraCore

end SubstQueryUltra

end CoreMetricsAndAstBridges

theorem sessBase_qc_wordBounds {ℓ w ptBits : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBits ≤ 512) :
    w ≤ 2 ^ 192 ∧ (512 : ℕ) ≤ 2 ^ 192 ∧ ptBits ≤ 2 ^ 192 ∧ 8 * ℓ ≤ 2 ^ 192 := by
  have h512 : (512 : ℕ) ≤ 2 ^ 192 := by norm_num
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  exact ⟨hWin.2.trans (by norm_num), h512, hPt.trans h512, by omega⟩

private theorem fig8_hWidth_consequences_tight {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    dynFig8FB ℓ n ≤ 2 ^ 192 ∧ dynFig8HB ℓ n ≤ 2 ^ 192 ∧
    (∀ g₀, fsAnsCap ℓ q n g₀ ≤ 2 ^ 192) ∧ (∀ g₀, fig8AnsCap ℓ q n g₀ ≤ 2 ^ 192) := by
  have htot : Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8TS ℓ w n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le (fig8_hWidth hWin hℓ hW) (Nat.pow_le_pow_right (by decide) hWin.2)).le
  have hHB_hmax : fig8HB ℓ n ≤ Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q := Nat.le_add_right _ _
  have hHB : dynFig8HB ℓ n ≤ 2 ^ 192 := (hHB_hmax.trans (Nat.le_add_right _ _)).trans htot
  have hFB : dynFig8FB ℓ n ≤ 2 ^ 192 := (Nat.le_add_right (fig8FB ℓ n) (2 ^ 36)).trans hHB
  have hTS : 48 * ℓ + 2 ^ 28 * (q + 2) ≤ fig8TS ℓ w n q := by
    dsimp only [fig8TS, fig8StepTS]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * (9 * w + 160))).trans (by omega)
  have hBound : sessQueryMaxF8 ℓ n + (48 * ℓ + 2 ^ 28 * (q + 2)) ≤ 2 ^ 192 :=
    (Nat.add_le_add (by dsimp only [fig8HB, fig8FB]; omega) hTS).trans
      ((Nat.add_le_add_right hHB_hmax _).trans htot)
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  refine ⟨hFB, hHB, fun g₀ => le_trans ?_ hBound, fun g₀ => le_trans ?_ hBound⟩
  · clear hWin hW htot hHB_hmax hHB hFB hTS hBound
    cases g₀ <;> dsimp only [fsAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega
  · clear hWin hW htot hHB_hmax hHB hFB hTS hBound
    cases g₀ <;> dsimp only [fig8AnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

private theorem outerDF_hWidth_consequences_tight {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    outerFB ℓ n ≤ 2 ^ 192 ∧ outerHB ℓ n ≤ 2 ^ 192 ∧
    (∀ g₀, fig8DFAnsCap ℓ q n g₀ ≤ 2 ^ 192) := by
  have htot : Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le (outerDF_hWidth (qep := qep) hWin hℓ hW)
      (Nat.pow_le_pow_right (by decide) hWin.2)).le
  have hD : outerDFDelta ℓ n q ≤ (q + 2) * outerDFDelta ℓ n q :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hHD : outerHB ℓ n + outerDFDelta ℓ n q ≤ 2 ^ 192 := by unfold Hmax at htot; omega
  have hDl : 4096 * ℓ + 35 * (2 ^ 40 * (q + 2)) ≤ outerDFDelta ℓ n q := by
    dsimp only [outerDFDelta, outerDFTD, outerPhaseCostCap]; omega
  have hHB : outerHB ℓ n ≤ 2 ^ 192 := le_trans (Nat.le_add_right _ _) hHD
  refine ⟨le_trans (by dsimp only [outerHB]; omega) hHB, hHB, fun g₀ => ?_⟩
  have hBound : sessQueryMaxF8 ℓ n + (4096 * ℓ + 35 * (2 ^ 40 * (q + 2))) ≤ 2 ^ 192 :=
    (Nat.add_le_add (by dsimp only [outerHB, outerFB]; omega) hDl).trans hHD
  refine le_trans ?_ hBound
  clear hWin hW htot hD hHD hDl hHB hBound
  cases g₀ <;> dsimp only [fig8DFAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

section QCCaps
variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "SBI(" W ", " I ")" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "SRFn(" W ", " I ", " hw0 ")" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0

omit [BitCodec Pt] in
private theorem capAt_le_192 {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hℓ : ℓ < 10 ^ 6) (g : (SBI(W, I)).Tag) :
    (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) ≤ 2 ^ 192 := by
  cases sessOpOfBaseTag g with
  | none => exact Nat.zero_le _
  | some o =>
    dsimp only; have := sessOpAnsCap_le_primCap ℓ o
    have : 18 * 10 ^ 6 + 2 ^ 23 ≤ 2 ^ 192 := by norm_num
    omega

omit [BitCodec Pt] in
private theorem capFor_le_192 {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hℓ : ℓ < 10 ^ 6) {f : I.Tag → ℕ}
    (hf : ∀ g₀, f g₀ ≤ 2 ^ 192) (g : (SBI(W, I)).Tag) :
    (match g with
     | .inr (.inr g₀) => f g₀
     | _ => match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) ≤ 2 ^ 192 := by
  rcases g with g₁ | (g₂ | g₀)
  · exact capAt_le_192 hℓ (.inl g₁)
  · exact capAt_le_192 hℓ (.inr (.inl g₂))
  · exact hf g₀

local macro "sess_tag_eq_rfl" chalTac:tactic : tactic =>
  `(tactic| (
    rintro (⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g))
    · exact nomatch hh
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · cases o <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · rcases s with _ | _ | (_ | _ | _ | _); all_goals first | (cases hh; done) | exact ⟨rfl, rfl, rfl⟩
    · revert g; $chalTac:tactic))

private theorem fig8BaseQCCaps_of_eq {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w} {qc : QueryCode (SBI(W, I))}
    (qcAt : (SBI(W, I)).Tag → QueryCode (SBI(W, I)))
    (hEq : ∀ g, qc.gQ g = (qcAt g).gQ g ∧ qc.lQ g = (qcAt g).lQ g ∧ qc.rQ g = (qcAt g).rQ g)
    (hW : ∀ g, QueryW (2 ^ 192) (reSampQC (SRFn(W, I, hw0)) (qcAt g)))
    (hL : ∀ g, QueryL 4225 (reSampQC (SRFn(W, I, hw0)) (clampQueryCode sessSmallTag (qcAt g))))
    (hR : ∀ g, QueryR 32 (reSampQC (SRFn(W, I, hw0)) (qcAt g))) :
    Fig8BaseQCCaps hw0 qc := by
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, ⟨fun g => ?_⟩⟩
  · obtain ⟨hg, hl, hr⟩ := hEq g; have hb := (hW g).primW g; dsimp only [reSampQC] at hb ⊢; rw [hg, hl, hr]; exact hb
  · obtain ⟨_, hl, _⟩ := hEq g; have hb := (hL g).len_le g; dsimp only [reSampQC, clampQueryCode] at hb ⊢; rw [hl]; exact hb
  · obtain ⟨_, _, hr⟩ := hEq g; have hb := (hR g).req_le g; dsimp only [reSampQC] at hb ⊢; rw [hr]; exact hb

local macro "prove_ckaprng_qc" hWin:ident "," hℓ:ident "," hPt:ident "," W:term "," I:term "," qcF:ident "," qW:ident "," qL:ident "," qR:ident : tactic =>
  `(tactic| (
    let hw0 := pos_of_ramWordWindow $hWin
    obtain ⟨hwN, h512, hPtN, hℓN⟩ := sessBase_qc_wordBounds $hWin $hℓ $hPt
    have hc := fun g => capFor_le_192 (W := $W) (I := $I) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) $hℓ
      (f := fun _ => ckaPrngAnsCap) (fun _ => by change 2048 ≤ 2 ^ 192; norm_num) g
    exact fig8BaseQCCaps_of_eq (fun g => $qcF w hw0 _)
      (by sess_tag_eq_rfl (intro _; exact ⟨rfl, rfl, rfl⟩))
      (fun g => $qW hw0 hwN h512 hPtN hℓN (hc g))
      (fun _ => $qL hw0 le_rfl) (fun _ => $qR hw0 (by decide : 3 ≤ 32))))

theorem ckaQC_caps_tight (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) := by
  prove_ckaprng_qc hWin, hℓ, hPt, CkaG Pt, ckaTargetIface ℓ Pt, ckaSessQueryCode, ckaSessQueryCode_queryW, ckaSessQueryCode_queryL, ckaSessQueryCode_queryR

theorem ckaOpCapQC_caps_tight [Inhabited Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hPt : ptBitsOf Pt ≤ 512) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap) :=
  ckaQC_caps_tight hWin hℓ hPt

theorem prngQC_caps_tight (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) := by
  prove_ckaprng_qc hWin, hℓ, hPt, PrngG Pt, prngTargetIface ℓ Pt, prngSessQueryCode, prngSessQueryCode_queryW, prngSessQueryCode_queryL, prngSessQueryCode_queryR

theorem fsQC_caps_tight (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  have hfsCap : fsCapNat ≤ 2 ^ 192 := by dsimp only [fsCapNat]; norm_num
  obtain ⟨_, _, hfsAns, _⟩ := fig8_hWidth_consequences_tight hWin hℓ hW
  let capAt (g : (SBI(FsG Pt ℓ, fsaeadHeaderIface ℓ Pt)).Tag) : ℕ :=
    match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  exact ⟨⟨fun g => (fsSessQueryCode_tight_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (capAt_le_192 hℓ g) hfsAns hfsCap).primW g⟩,
    ⟨fun g => (fsSessQueryCode_tight_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (capPrim := capAt g) (capTag := fsAnsCap ℓ q n)
      (capNat := fsCapNat) hw0 le_rfl).len_le g⟩,
    ⟨fun g => (fsSessQueryCode_tight_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (capPrim := capAt g) (capTag := fsAnsCap ℓ q n)
      (capNat := fsCapNat) hw0 (by decide : 3 ≤ 32)).req_le g⟩⟩

theorem fig8QC_caps_tight [Inhabited Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  obtain ⟨_, _, _, hf8Ans⟩ := fig8_hWidth_consequences_tight hWin hℓ hW
  exact fig8BaseQCCaps_of_eq (fun g => f8SessQueryCode_tight w hw0
      (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) (fig8AnsCap ℓ q n) fig8CapNat)
    (by sess_tag_eq_rfl (intro _; exact ⟨rfl, rfl, rfl⟩))
    (fun g => f8SessQueryCode_tight_queryW hw0 hwN h512 hPtN hℓN (capAt_le_192 hℓ g) hf8Ans hf8Cap)
    (fun _ => f8SessQueryCode_tight_queryL (capTag := fig8AnsCap ℓ q n) (capNat := fig8CapNat) hw0 le_rfl)
    (fun _ => f8SessQueryCode_tight_queryR (capTag := fig8AnsCap ℓ q n) (capNat := fig8CapNat) hw0 le_rfl)

theorem dfQC_caps_tight [Inhabited Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
        (fig8DFAnsCap ℓ q n) fig8CapNat) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  obtain ⟨_, _, hdfAns⟩ := outerDF_hWidth_consequences_tight (qep := qep) hWin hℓ hW
  let capDF (g : (SBI(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt)).Tag) : ℕ :=
    match g with
    | .inr (.inr g₀) => fig8DFAnsCap ℓ q n g₀
    | _ => match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0
  have hcapDF : ∀ g, capDF g ≤ 2 ^ 192 := by
    rintro (g₁ | (g₂ | g₀))
    · exact capAt_le_192 hℓ (.inl g₁)
    · exact capAt_le_192 hℓ (.inr (.inl g₂))
    · exact hdfAns g₀
  let q1 := dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
  let q2 (g) := dfSessQueryCode (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (capDF g) fig8CapNat
  have hEq : ∀ g, q1.gQ g = (q2 g).gQ g ∧ q1.lQ g = (q2 g).lQ g ∧ q1.rQ g = (q2 g).rQ g := by
    sess_tag_eq_rfl (
      intro g₀
      let d1 := SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n) fig8CapNat
      let d2 := Fig8ChallCodecs.dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n g₀) fig8CapNat
      have hc : d1.gQ g₀ = d2.gQ g₀ ∧ d1.lQ g₀ = d2.lQ g₀ ∧ d1.rQ g₀ = d2.rQ g₀ := by
        cases g₀ <;> exact ⟨rfl, rfl, rfl⟩
      dsimp only [q1, q2, dfSessQueryCode_opCap, mkSessQueryCodeOfChal_opCap, mkSessQueryCodeOfChal_cap,
        dfSessQueryCode, mkSessQueryCodeOfChal]; exact hc)
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_⟩, dfSessQueryCode_opCap_queryR hw0 le_rfl _ _⟩
  · obtain ⟨hg, hl, hr⟩ := hEq g
    have hb := (dfSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN (hcapDF g) hf8Cap).primW g
    dsimp only [reSampQC] at hb ⊢; change q1.gQ g = _ at hg; rw [hg, hl, hr]; exact hb
  · obtain ⟨_, hl, _⟩ := hEq g
    have hb := (dfSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (cap := capDF g) (capNat := fig8CapNat)
      hw0 le_rfl).len_le g
    dsimp only [reSampQC, clampQueryCode] at hb ⊢; rw [hl]; exact hb

end QCCaps

private theorem compNodes_le_two_tightCompLen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {opL : O.Op → ℕ} {sL : ℕ} {qL : I.Tag → ℕ} (hs : 1 ≤ sL) (hq : ∀ g, 1 ≤ qL g) :
    ∀ {Γ t} (c : Comp O I Γ t),
      CompOps (fun o => 1 ≤ opL o) c → compNodes c ≤ 2 * tightCompLen opL sL qL c := by
  have hE : ∀ {Γ t} (e : Expr O Γ t), ExprOps (fun o => 1 ≤ opL o) e →
      1 ≤ exprNodes e ∧ exprNodes e ≤ tightExprLen opL e := by
    intro _ _ e h; induction e with
    | var _ | unit | bool _ | nat _ | none | nil => dsimp only [exprNodes, tightExprLen]; omega
    | op _ _ ih => have := ih h.2; have := h.1; dsimp only [exprNodes, tightExprLen]; omega
    | _ =>
      dsimp only [exprNodes, tightExprLen]
      first
        | (rename_i ih; have := ih h; omega)
        | (rename_i iha ihb; have := iha h.1; have := ihb h.2; omega)
        | (rename_i iha ihb ihc; have := iha h.1; have := ihb h.2.1; have := ihc h.2.2; omega)
  intro _ _ c h; induction c with
  | ret e => have := hE e h; dsimp only [compNodes, tightCompLen]; omega
  | sample _ e => have := hE e h; dsimp only [compNodes, tightCompLen]; omega
  | query g e => have := hE e h; have := hq g; dsimp only [compNodes, tightCompLen]; omega
  | bind _ _ ih1 ih2 => have := ih1 h.1; have := ih2 h.2; dsimp only [compNodes, tightCompLen]; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    have := hE b h.1; have := ih1 h.2.1; have := ih2 h.2.2; dsimp only [compNodes, tightCompLen]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    have := hE e h.1; have := ih h.2; dsimp only [compNodes, tightCompLen]; omega
  | consumeFirstM _ l _ mk ih =>
    have := hE l h.1; have := ih h.2.1; have := hE mk h.2.2; dsimp only [compNodes, tightCompLen]; omega
  | foldM _ l z _ ih =>
    have := hE l h.1; have := hE z h.2.1; have := ih h.2.2; dsimp only [compNodes, tightCompLen]; omega

private theorem compOpW_liftC_queried_zero {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') (w : O.Op → ℕ)
    (hNonQ : ∀ o, (tbl o).isSome = false → w o = 0) (hPost : TblPostOpW0 tbl w) :
    ∀ {Γ t} (c : Comp O I Γ t), compOpW w (liftC I E tbl stbl c) = 0 := by
  have hQ : ∀ {Γ t} (e : Expr O Γ t), qFree tbl e = true → exprOpW w e = 0 := by
    intro _ _ e h; induction e with
    | op o _ ih =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [exprOpW]; rw [hNonQ o (by cases h' : tbl o <;> simp_all), ih h2]
    | _ => simp_all only [qFree, Bool.and_eq_true, exprOpW]
  have hE : ∀ {Γ t} (e : Expr O Γ t), compOpW w (liftE I E tbl stbl e) = 0 := by
    intro _ _ e; induction e with
    | @op Γ o a ih =>
      by_cases his : (tbl o).isSome = true
      · have hp := hPost o his
        have hpe : exprOpW w (((tbl o).get his).postE Γ) = exprOpW w ((tbl o).get his).post :=
          exprOpW_renameM w _ _
        dsimp only [liftE]; simp only [his, ↓reduceDIte, compOpW, exprOpW]
        change compOpW w (liftE I E tbl stbl a) + (0 + exprOpW w (((tbl o).get his).postE Γ)) = 0
        omega
      · have hnot : (tbl o).isSome = false := Bool.eq_false_iff.mpr his
        have hw0 := hNonQ o hnot
        dsimp only [liftE]; simp only [hnot, Bool.false_eq_true, ↓reduceDIte, guardQ]
        split_ifs with hq
        · exact hQ _ hq
        · simp only [compOpW, exprOpW] at *; omega
    | var _ | unit | bool _ | nat _ | none | nil => rfl
    | _ =>
      dsimp only [liftE, guardQ]
      (try split_ifs with hq) <;>
        first
          | exact hQ _ hq
          | (try simp only [compOpW, exprOpW, Comp.wk1, Comp.wk2, compOpW_renameM] at *); omega
  intro _ _ c
  induction c with
  | ret e => exact hE e
  | bind _ _ ih1 ih2 => dsimp only [liftC, compOpW]; omega
  | sample s e =>
    dsimp only [liftC]
    by_cases hs : (stbl s).isSome = true <;> (
      simp only [hs, Bool.false_eq_true, ↓reduceDIte]
      cases hq : qFree tbl e
      · have := hE e; simp only [Bool.false_eq_true, ↓reduceIte, compOpW, exprOpW]; omega
      · simp only [↓reduceIte, compOpW]; exact hQ e hq)
  | query _ e =>
    dsimp only [liftC]
    cases hq : qFree tbl e
    · have := hE e; simp only [Bool.false_eq_true, ↓reduceIte, compOpW, exprOpW]; omega
    · simp only [↓reduceIte, compOpW]; exact hQ e hq
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    dsimp only [liftC]; split_ifs with hq
    · have := hQ b hq; dsimp only [compOpW]; omega
    · have := hE b; simp only [compOpW, exprOpW, Comp.wk1, compOpW_renameM]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    dsimp only [liftC]; split_ifs with hq
    · have := hQ e hq; dsimp only [compOpW]; omega
    · have := hE e; simp only [compOpW, exprOpW, compOpW_renameM]; omega
  | consumeFirstM _ l _ mk ih | foldM _ l mk _ ih =>
    dsimp only [liftC]; split_ifs with hq
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hq
      have := hQ l h1; have := hQ mk h2; dsimp only [compOpW]; omega
    · have := hE l; have := hE mk; simp only [compOpW, exprOpW, compOpW_renameM]; omega

section GenericClosers
variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  [BitCodec (Σ t : W.Domain, W.Range t)]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "F8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SBI(" W ", " I ")" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sessLift3(" W ", " I ", " chal ", " RS ")" =>
  liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
    sessOpLenTight 75 (sessBaseTagLenSharp chal) (CostedReduction.init RS) +
  liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
    sessOpLenTight 75 (sessBaseTagLenSharp chal) (CostedReduction.handle RS) +
  liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
    sessOpLenTight 75 (sessBaseTagLenSharp chal) (CostedReduction.finish RS)

local notation "sessOpW3(" RS ")" =>
  compOpW (sessOpWTight ℓ) (CostedReduction.init RS) +
  compOpW (sessOpWTight ℓ) (CostedReduction.handle RS) +
  compOpW (sessOpWTight ℓ) (CostedReduction.finish RS)

local notation "sessLitW3(" RL ")" =>
  compLitW (CostedReduction.init RL) + compLitW (CostedReduction.handle RL) +
  compLitW (CostedReduction.finish RL)

omit [Inhabited Pt] [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] in
theorem compileSessBaseRed_tight_core
    {Lcap WopCap litCap capB capL cP desMax serMax fb hb dst xI xS xF : ℕ}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (qc : QueryCode (SBI(W, I)))
    (chalLen : I.Tag → ℕ) (E : ExtCode AOps)
    (hEL : ExtOpLen sessOpLenTight E) (hEW : ExtWOp (2 ^ 192) (sessOpWTight ℓ) E)
    (R : CostedReduction AOps (withAtomicSmp I) G Cd (dynInTy .unit) .unit .bool .bool)
    (cc : CodecCode (atomicSig ℓ Pt))
    (hSm : RedQueriesIn (fun g => sessSmallTag g = true)
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R))
    (hNodes : let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
      compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 2 * 10 ^ 10)
    (hReqRaw : ∀ {Γ t} (cm : Comp _ (reSampI (SBI(W, I))
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) Γ t),
      compReq E (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) cm ≤ 32 * compNodes cm)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQLBy : SessSharpQL W I (pos_of_ramWordWindow hWin) chalLen qc)
    (hCCSmall : CodecSmall cc (2 ^ 192)) (hFB : fb ≤ 2 ^ 192) (hHB : hb ≤ 2 ^ 192)
    (hDesLe : ∀ t, cc.desLen t ≤ desMax) (hSerLe : ∀ t, cc.serLen t ≤ serMax)
    (hDesCP : desMax + serMax + 15 ≤ cP) (hCPN : cP ≤ 10000) (hDst : dst ≤ 4)
    (hL : sessLift3(W, I, chalLen, R) ≤ Lcap) (hWop : sessOpW3(R) ≤ WopCap)
    (hLit : sessLitW3(liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) ≤ litCap)
    (hLN : Lcap ≤ 10 ^ 10) (hCapL : 3 * (cP + 1) + Lcap ≤ capL)
    (hCapB : 1206 + 434 * (3 * (cP + 1) + Lcap) + (litCap + WopCap) ≤ capB) :
    let hw0 := pos_of_ramWordWindow hWin
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
    Red1StaticCap capB capL (compileRedB 35 w E (sessBaseExtCodeC w hw0 qc) RL
      (nativeRC E (sessBaseExtCodeC w hw0 qc) RL cc fb hb dst xI xS xF)) := by
  intro hw0 RL
  let N : ℕ := 2 ^ 192; have hw64 : 64 ≤ w := hWin.1
  obtain ⟨hwN, hN512, _, _⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hN193 : N ≤ 2 ^ 193 := by dsimp only [N]; norm_num
  have hcap : wordCap w ≤ N := by
    dsimp only [wordCap, N]; have := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let R_re := reSampR f RL; let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let qcC := clampQueryCode sessSmallTag qc; let EC_c := reSampEC f (sessBaseExtCodeC w hw0 qcC)
  let rc := nativeRC E EC_re R_re cc fb hb dst xI xS xF
  have hSmRe : RedQueriesIn (I := reSampI (SBI(W, I)) f) (fun g => sessSmallTag g = true) R_re :=
    ⟨(queriesIn_reSampC f _ RL.init).2 hSm.init, (queriesIn_reSampC f _ RL.handle).2 hSm.handle,
      (queriesIn_reSampC f _ RL.finish).2 hSm.finish⟩
  rw [← nativeRC_reSampR f E (sessBaseExtCodeC w hw0 qc) RL cc fb hb dst xI xS xF,
    ← compileRedB_reSampR f 35 w E (sessBaseExtCodeC w hw0 qc) RL,
    compileRedB_clampQueryCode_eq hw0 sessSmallTag qc E R_re rc hSmRe]
  have hECW : ExtWC N EC_c := by
    dsimp only [EC_c]; rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtWC _ _ concreteCompMapCfmCode (by omega)
      (sessBaseSampCode_W hw0 (by omega) hcap hN512)
      (clampQueryCode_queryW sessSmallTag _ hQC.qW) (concreteCompMapCfmCode_W (by omega))
  have hECL : ExtCodeCLBy (I := reSampI (SBI(W, I)) f) 75 (sessBaseTagLenSharp chalLen) EC_c := by
    dsimp only [EC_c]; rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtCodeC_extCodeCLBy _ _ (sessBaseSampCode_L (by omega) le_rfl) hQLBy
  have hPh : ∀ {Γ t} (c : Comp AOps (withAtomicSmp I) Γ t) (hno : _),
      let cr := reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) hno)
      compLen E EC_c cr ≤ liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75
          (sessBaseTagLenSharp chalLen) c ∧
      compOpW (sessOpWTight ℓ) cr ≤ compOpW (sessOpWTight ℓ) c := fun c hno =>
    ⟨(compLen_le_tightCompLen hEL hECL _).trans (le_of_eq_of_le
      ((tightCompLen_reSampC f _ 75 _ _).trans (tightCompLen_dropSamplePtC
        (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ 75 _ _ hno))
      (tightCompLen_liftC_le _ _ _ _ _ 75 _ (sessTbl_postLen6 _ sessOpLenTight) c)),
     le_of_eq_of_le ((compOpW_reSampC f _ _).trans (compOpW_dropSamplePtC
       (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _ hno))
      (compOpW_liftC_le _ _ _ _ _ (sessTbl_postOpW0 _ (sessOpWTight ℓ)) c)⟩
  obtain ⟨hLI, hWI⟩ := hPh R.init (noSamplePt_liftC W I _ R.init)
  obtain ⟨hLH, hWH⟩ := hPh R.handle (noSamplePt_liftC W I _ R.handle)
  obtain ⟨hLF, hWF⟩ := hPh R.finish (noSamplePt_liftC W I _ R.finish)
  change compLen E EC_c R_re.init ≤ _ at hLI; change compLen E EC_c R_re.handle ≤ _ at hLH
  change compLen E EC_c R_re.finish ≤ _ at hLF; change compOpW (sessOpWTight ℓ) R_re.init ≤ _ at hWI
  change compOpW (sessOpWTight ℓ) R_re.handle ≤ _ at hWH
  change compOpW (sessOpWTight ℓ) R_re.finish ≤ _ at hWF
  have hLenI : compLen E EC_re R_re.init = compLen E EC_c R_re.init :=
    (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E R_re.init hSmRe.init).1
  have hLenH : compLen E EC_re R_re.handle = compLen E EC_c R_re.handle :=
    (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E R_re.handle hSmRe.handle).1
  have hLenF : compLen E EC_re R_re.finish = compLen E EC_c R_re.finish :=
    (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E R_re.finish hSmRe.finish).1
  have hLitRe : sessLitW3(R_re) ≤ litCap := by
    dsimp only [R_re, reSampR]; rw [compLitW_reSampC, compLitW_reSampC, compLitW_reSampC]; exact hLit
  have hNodesRe : compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 2 * 10 ^ 10 := by
    dsimp only [R_re, reSampR]; rw [compNodes_reSampC_eq, compNodes_reSampC_eq, compNodes_reSampC_eq]
    exact hNodes
  have hReqC : ∀ {Γ t} (cm : Comp AOps (reSampI (SBI(W, I)) f) Γ t),
      compReq E EC_c cm ≤ 32 * compNodes cm := fun cm => by
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E cm]; exact hReqRaw cm
  have hRI := hReqC R_re.init; have hRH := hReqC R_re.handle; have hRF := hReqC R_re.finish
  have hBigN : 1 + 10000 + 5 + 10 ^ 10 + 7 + 2 + 10000 ≤ N := by dsimp only [N]; norm_num
  have hReqN : 4 + 32 * (2 * 10 ^ 10) ≤ N := by dsimp only [N]; norm_num
  have hpc := nativeRC_pcCaps (cP := cP) (dst := dst) (xI := xI) (xS := xS) (xF := xF)
    hN15 E EC_re R_re cc hCCSmall hFB hHB (by dsimp only [N]; omega)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; omega)
    (by have := hDesLe Cd.Q; have := hSerLe Cd.R; omega)
    (by have := hDesLe .bool; have := hSerLe .bool; omega)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; rw [hLenI]; omega)
    (by have := hDesLe Cd.Q; have := hSerLe Cd.R; rw [hLenH]; omega)
    (by have := hDesLe .bool; have := hSerLe .bool; rw [hLenF]; omega)
  exact compileRedB_tight_cap (N := N) (cP := cP) (Lbody := Lcap) (Wtot := litCap + WopCap)
    E EC_c R_re rc hN15 hN193 hwN hEW hECW hpc
    ⟨by change dst + compReq E EC_c R_re.init ≤ N; dsimp only [N]; omega,
     by change dst + compReq E EC_c R_re.handle ≤ N; dsimp only [N]; omega,
     by change dst + compReq E EC_c R_re.finish ≤ N; dsimp only [N]; omega⟩
    (by omega) (by omega) (by dsimp only [N]; omega) hCapL hCapB

omit [Inhabited Pt] [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] in
private theorem compileDynFig8Core_tight {Lcap WopCap litCap capB capL cP desMax fb hb dst xI xS xF : ℕ}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (qc : QueryCode (SBI(W, I)))
    (chalLen : I.Tag → ℕ) (hChalPos : ∀ g, 1 ≤ chalLen g)
    (R₀ : CostedReduction F8Ops (withAtomicSmp I) G Cd (dynInTy .unit) .unit .bool .bool)
    (cc : CodecCode (atomicSig ℓ Pt)) (hSmall : RedOps (fun o => fig8SmallHmacOpB o = true) R₀)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQLBy : SessSharpQL W I (pos_of_ramWordWindow hWin) chalLen qc)
    (hCCSmall : CodecSmall cc (2 ^ 192)) (hFB : fb ≤ 2 ^ 192) (hHB : hb ≤ 2 ^ 192)
    (hDesLe : ∀ t, cc.desLen t ≤ desMax) (hSerLe : ∀ t, cc.serLen t ≤ 2000)
    (hDesCP : desMax + 2015 ≤ cP) (hCPN : cP ≤ 10000) (hDst : dst ≤ 4)
    (hL : sessLift3(W, I, chalLen, fig8ToSessOps K decT R₀) ≤ Lcap)
    (hWop : sessOpW3(fig8ToSessOps K decT R₀) ≤ WopCap)
    (hLit : sessLitW3(liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)) ≤ litCap)
    (hLN : Lcap ≤ 10 ^ 10) (hCapL : 3 * (cP + 1) + Lcap ≤ capL)
    (hCapB : 1206 + 434 * (3 * (cP + 1) + Lcap) + (litCap + WopCap) ≤ capB) :
    let hw0 := pos_of_ramWordWindow hWin
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
    Red1StaticCap capB capL (compileRedB 35 w E_sess (sessBaseExtCodeC w hw0 qc) RL
      (nativeRC E_sess (sessBaseExtCodeC w hw0 qc) RL cc fb hb dst xI xS xF)) := by
  intro hw0 E_sess RL
  obtain ⟨hwN, _, _, _⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  have hSmRe := reSamp_liftFig8_queriesIn_small (K := K) (decT := decT) (W := W) (I := I) f hSmall
  have hSm : RedQueriesIn (fun g => sessSmallTag g = true) RL :=
    ⟨(queriesIn_reSampC f _ RL.init).1 hSmRe.init, (queriesIn_reSampC f _ RL.handle).1 hSmRe.handle,
      (queriesIn_reSampC f _ RL.finish).1 hSmRe.finish⟩
  have hTagPos := sessBaseTagLenSharp_ge (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (k := 1) (by decide) hChalPos
  have hNd : ∀ {Γ t} (c : Comp AOps (withAtomicSmp I) Γ t) (hno : _),
      compNodes (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) hno) ≤
        2 * liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) c := fun c hno => by
    let cd := dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c) hno
    have h0 : compOpW (fun o => if 1 ≤ sessOpLenTight o then 0 else 1) cd = 0 := by
      dsimp only [cd]
      rw [compOpW_dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ _ hno]
      exact compOpW_liftC_queried_zero _ _ _ _ (fun o => if 1 ≤ sessOpLenTight o then 0 else 1)
        (fun o ho => by
          rcases o with ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o)
          · have := pureOpLenTight_ge_48 p
            split_ifs with h1
            · rfl
            · exfalso; exact h1 (by change 1 ≤ pureOpLenTight p; omega)
          all_goals (
            dsimp only [sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, Option.map, Option.isSome] at ho
            first | (cases ho) | (cases o <;> cases ho)))
        (sessTbl_postOpW0 _ _) c
    have hOps : CompOps (fun o => 1 ≤ sessOpLenTight o) cd :=
      compOps_of_opW_zero (I := SBI(W, I)) (w := fun o => if 1 ≤ sessOpLenTight o then 0 else 1)
        (fun o h => by split_ifs at h with h1; exact h1) (by rw [← compOpW_eq_ast]; exact h0.le)
    exact (compNodes_le_two_tightCompLen (I := SBI(W, I)) (sL := 75)
      (qL := sessBaseTagLenSharp chalLen) (by omega) hTagPos cd hOps).trans (Nat.mul_le_mul_left 2
        ((tightCompLen_dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
          _ 75 _ _ hno).le.trans (tightCompLen_liftC_le _ _ _ _ _ 75 _ (sessTbl_postLen6 _ sessOpLenTight) c)))
  have hNodes : compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 2 * 10 ^ 10 := by
    have := hNd (fig8ToSessOps K decT R₀).init (noSamplePt_liftC W I _ _)
    have := hNd (fig8ToSessOps K decT R₀).handle (noSamplePt_liftC W I _ _)
    have := hNd (fig8ToSessOps K decT R₀).finish (noSamplePt_liftC W I _ _)
    dsimp only [RL, liftSessBaseRed, liftRed]; omega
  exact compileSessBaseRed_tight_core (cP := cP) (desMax := desMax) (serMax := 2000)
    hWin hℓ hPt I qc chalLen E_sess
    (sessPureExtCode_extOpLen (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hWin.1)
    (sessPureExtCode_extWOp_tight (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam hWin.1 (by norm_num) hwN)
    (fig8ToSessOps K decT R₀) cc hSm hNodes
    (fun cm => sess_compReq_le_nodes hWin.1 (by decide : 7 ≤ 32) qc hQC.qR cm)
    hQC hQLBy hCCSmall hFB hHB hDesLe hSerLe hDesCP hCPN hDst hL hWop hLit hLN hCapL hCapB

private theorem dynSmCodec_caps_core {ℓ w N desMax : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N)
    (cc : CodecCode (atomicSig ℓ Pt)) (hDes2200 : 2200 ≤ desMax)
    (hSer : ∀ t o, o + cc.serLen t ≤ N → SmallP N (cc.ser t o))
    (hU : cc.des .unit = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial ∧
          cc.desLen .unit = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial)
    (hB : cc.des .bool = phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial ∧
          cc.desLen .bool = phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial)
    (hD : cc.des (dynInTy .unit) =
            phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ∧
          cc.desLen (dynInTy .unit) =
            phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩)
    (hO : ∀ {t : Ty (atomicSig ℓ Pt)}, t ≠ .unit → t ≠ .bool → t ≠ dynInTy .unit →
      (∀ o, o + cc.desLen t ≤ N → SmallP N (cc.des t o)) ∧ cc.desLen t ≤ desMax) :
    CodecSmall cc N ∧ ∀ t, cc.desLen t ≤ desMax := by
  have hL : ∀ (t : Ty (atomicSig ℓ Pt)) (ht : sLayPtPlainLen (ℓ := ℓ) (Pt := Pt) t ≤ 2187)
      (hp : _), phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 t hp ≤ desMax := fun t ht hp => by
    have := (congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 t hp)).le
    dsimp only [phaseDesLen] at this ⊢; omega
  refine ⟨⟨fun t o ho => ?_, hSer⟩, fun t => ?_⟩
  · by_cases h1 : t = .unit
    · subst h1; rw [hU.1]; rw [hU.2] at ho; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
    by_cases h2 : t = .bool
    · subst h2; rw [hB.1]; rw [hB.2] at ho; exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
    by_cases h3 : t = dynInTy .unit
    · subst h3; rw [hD.1]; rw [hD.2] at ho
      exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
    exact (hO h1 h2 h3).1 o ho
  · by_cases h1 : t = .unit
    · subst h1; rw [hU.2]; exact hL .unit (by dsimp only [sLayPtPlainLen]; omega) trivial
    by_cases h2 : t = .bool
    · subst h2; rw [hB.2]; exact hL .bool (by dsimp only [sLayPtPlainLen]; omega) trivial
    by_cases h3 : t = dynInTy .unit
    · subst h3; rw [hD.2]
      exact hL (dynInTy .unit) (by dsimp only [dynInTy, IdsT, IdKey, sLayPtPlainLen, aSortDesLen]; omega)
        ⟨⟨trivial, trivial⟩, trivial⟩
    exact (hO h1 h2 h3).2

theorem compileDynFig8Red_tight {Lcap WopCap litCap capB capL : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (qc : QueryCode (SBI(W, I)))
    (chalLen : I.Tag → ℕ) (hChalPos : ∀ g, 1 ≤ chalLen g)
    (R₀ : CostedReduction F8Ops (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (xS : ℕ) (hSmall : RedOps (fun o => fig8SmallHmacOpB o = true) R₀)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQLBy : SessSharpQL W I (pos_of_ramWordWindow hWin) chalLen qc)
    (hL : sessLift3(W, I, chalLen, fig8ToSessOps K decT R₀) ≤ Lcap)
    (hWop : sessOpW3(fig8ToSessOps K decT R₀) ≤ WopCap)
    (hLit : sessLitW3(liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)) ≤ litCap)
    (hLN : Lcap ≤ 10 ^ 10) (hCapL : 3 * 4301 + Lcap ≤ capL)
    (hCapB : 1206 + 434 * (3 * 4301 + Lcap) + (litCap + WopCap) ≤ capB) :
    Red1StaticCap capB capL
      (compileDynFig8Red C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n_red q qc R₀ xS) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, hN512, hPtN, hℓN⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  obtain ⟨hFB, hHB, _⟩ := fig8_hWidth_consequences_tight hWin hℓ hW
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n_red) (fig8StepTS ℓ w n_red q)
  obtain ⟨hCS, hCD⟩ := dynSmCodec_caps_core (Pt := Pt) (desMax := 2200) hw0 hwN hN512 hPtN hℓN cc (by decide)
    (fig8SmCodecCode_small (tD := fig8StepTD ℓ w n_red) (tS := fig8StepTS ℓ w n_red q) hw0 hwN hN512 hPtN hℓN).2
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun {t} h1 h2 h3 => by
      have hd : cc.des t = fig8SmQDesCode (ℓ := ℓ) (Pt := Pt) w hw0 := by
        dsimp only [cc, dynFig8SmCodecCode]
        split <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl
      have hl : cc.desLen t = fig8SmQDesLen (ℓ := ℓ) (Pt := Pt) w hw0 := by
        dsimp only [cc, dynFig8SmCodecCode]
        split <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl
      exact ⟨fun o ho => by rw [hd]; rw [hl] at ho; exact sp_fig8SmQDesCode hw0 hwN hN512 hPtN hℓN o ho,
        by rw [hl]; exact fig8SmDesLen_le (ℓ := ℓ) (Pt := Pt) hw0 (.sum .unit .unit)⟩)
  dsimp only [compileDynFig8Red, compileFig8Adv, compileSessAdv, mkDynFig8RedParams, mkSessRedParams]
  exact compileDynFig8Core_tight (cP := 4300) (desMax := 2200) hWin hℓ hPt I qc chalLen hChalPos
    R₀ cc hSmall hQC hQLBy hCS hFB hHB hCD (fun t => fig8SmSerLen_le (w := w) t)
    (by decide) (by decide) (by decide) hL hWop hLit hLN hCapL hCapB

theorem compileDynOuterDFRed_tight {Lcap WopCap litCap capB capL : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (qc : QueryCode (SBI(W, I)))
    (chalLen : I.Tag → ℕ) (hChalPos : ∀ g, 1 ≤ chalLen g)
    (R₀ : CostedReduction F8Ops (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hSmall : RedOps (fun o => fig8SmallHmacOpB o = true) R₀)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQLBy : SessSharpQL W I (pos_of_ramWordWindow hWin) chalLen qc)
    (hL : sessLift3(W, I, chalLen, fig8ToSessOps K decT R₀) ≤ Lcap)
    (hWop : sessOpW3(fig8ToSessOps K decT R₀) ≤ WopCap)
    (hLit : sessLitW3(liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)) ≤ litCap)
    (hLN : Lcap ≤ 10 ^ 10) (hCapL : 3 * 5701 + Lcap ≤ capL)
    (hCapB : 1206 + 434 * (3 * 5701 + Lcap) + (litCap + WopCap) ≤ capB) :
    Red1StaticCap capB capL
      (compileDynOuterDFRed C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n_red q qc R₀) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, hN512, hPtN, hℓN⟩ := sessBase_qc_wordBounds hWin hℓ hPt
  obtain ⟨hFB, hHB, _⟩ := outerDF_hWidth_consequences_tight (qep := qep) hWin hℓ hW
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q)
  obtain ⟨hCS, hCD⟩ := dynSmCodec_caps_core (Pt := Pt) (desMax := 3600) hw0 hwN hN512 hPtN hℓN cc (by decide)
    (fig8SmDFCodecCode_small (tD := outerDFTD ℓ n_red) (tS := outerDFTS ℓ n_red q) hw0 hwN hN512 hPtN hℓN).2
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun {t} h1 h2 h3 => by
      have hd : cc.des t = fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w hw0 := by
        dsimp only [cc, dynFig8SmDFCodecCode]
        split <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl
      have hl : cc.desLen t = fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w hw0 := by
        dsimp only [cc, dynFig8SmDFCodecCode]
        split <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | rfl
      exact ⟨fun o ho => by rw [hd]; rw [hl] at ho; exact sp_fig8SmDFQDesCode hw0 hwN hN512 hPtN hℓN o ho,
        by rw [hl]; exact fig8SmDFDesLen_le (ℓ := ℓ) (Pt := Pt) hw0 (.sum .unit .unit)⟩)
  dsimp only [compileDynOuterDFRed, compileFig8Adv, compileSessAdv, mkDynOuterDFRedParams, mkSessRedParams]
  exact compileDynFig8Core_tight (cP := 5700) (desMax := 3600) hWin hℓ hPt I qc chalLen hChalPos
    R₀ cc hSmall hQC hQLBy hCS hFB hHB hCD (fun t => fig8SmSerLen_le (w := w) t)
    (by decide) (by decide) (by decide) hL hWop hLit hLN hCapL hCapB

theorem compileDynFig8Red_cw_tight {M litCap capB capL : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (qc : QueryCode (SBI(W, I)))
    (chalLen : I.Tag → ℕ) (hChalPos : ∀ g, 1 ≤ chalLen g)
    (R₀ : CostedReduction F8Ops (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (xS : ℕ) (hSmall : RedOps (fun o => fig8SmallHmacOpB o = true) R₀)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQLBy : SessSharpQL W I (pos_of_ramWordWindow hWin) chalLen qc)
    (hM : 434 * sessLift3(W, I, chalLen, fig8ToSessOps K decT R₀) + sessOpW3(fig8ToSessOps K decT R₀) ≤ M)
    (hLit : sessLitW3(liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)) ≤ litCap)
    (hMN : M ≤ 10 ^ 12) (hCapL : 3 * 4301 + M / 434 ≤ capL)
    (hCapB : 1206 + 434 * (3 * 4301) + M + litCap ≤ capB) :
    Red1StaticCap capB capL
      (compileDynFig8Red C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n_red q qc R₀ xS) :=
  compileDynFig8Red_tight (Lcap := _) (WopCap := _) (litCap := litCap)
    hWin hℓ hW hPt I qc chalLen hChalPos R₀ xS hSmall hQC hQLBy le_rfl le_rfl hLit
    (by omega) (by omega) (by omega)

theorem compileDynOuterDFRed_cw_tight {M litCap capB capL : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (qc : QueryCode (SBI(W, I)))
    (chalLen : I.Tag → ℕ) (hChalPos : ∀ g, 1 ≤ chalLen g)
    (R₀ : CostedReduction F8Ops (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hSmall : RedOps (fun o => fig8SmallHmacOpB o = true) R₀)
    (hQC : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc)
    (hQLBy : SessSharpQL W I (pos_of_ramWordWindow hWin) chalLen qc)
    (hM : 434 * sessLift3(W, I, chalLen, fig8ToSessOps K decT R₀) + sessOpW3(fig8ToSessOps K decT R₀) ≤ M)
    (hLit : sessLitW3(liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)) ≤ litCap)
    (hMN : M ≤ 10 ^ 12) (hCapL : 3 * 5701 + M / 434 ≤ capL)
    (hCapB : 1206 + 434 * (3 * 5701) + M + litCap ≤ capB) :
    Red1StaticCap capB capL
      (compileDynOuterDFRed C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n_red q qc R₀) :=
  compileDynOuterDFRed_tight (Lcap := _) (WopCap := _) (litCap := litCap)
    hWin hℓ hW hPt I qc chalLen hChalPos R₀ hSmall hQC hQLBy le_rfl le_rfl hLit
    (by omega) (by omega) (by omega)

end GenericClosers

/-! ## §2. `compLitW`/`fig8CW` Transfers & Universal `compilePureAuxComp` Functor -/

section Fig8AndAuxTransfers

theorem gRedBounded_size_le_fig8SrcNodes {ℓ w n qep q qep' : ℕ}
    (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {R : CostedReduction O I G Cd rIn aIn aOut out}
    {wT : I.Tag → ℕ} {wS : I.smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded R wT wS q qOut (ratchetCostBudget q qep')) :
    R.init.size + R.handle.size + R.finish.size ≤ fig8SrcNodes := by
  have hT := lt_two_pow_of_ramWidthOK hW
  have hr := ratchetCostBudget_le_sessionRAMTimeMax_of_le (ℓ := ℓ) (n := n) (q := q) hle
  have hb : bits (ratchetCostBudget q qep') ≤ 192 :=
    (bits_le_of_lt_two_pow (pos_of_ramWordWindow hWin) (by omega)).trans hWin.2
  have hs := hB.2.1; simp only [CostedReduction.size, reductionSizeBudget] at hs
  dsimp only [fig8SrcNodes]; omega

section LitAndCW
variable {ℓ w n qep q qep' : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ}
  {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "F8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "PLF" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
local notation "SRL(" R ")" => liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R)

private theorem liftSessBaseRed_fig8_litW_both (R₀ : CostedReduction F8Ops (withAtomicSmp I) G Cd rIn aIn aOut out) :
    let RL := SRL(R₀)
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ compLitCap R₀.init + compLitCap R₀.handle + compLitCap R₀.finish ∧
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 3 * (compLitW R₀.init + compLitW R₀.handle + compLitW R₀.finish) := by
  have hPost := sessTbl_post_litW_zero (TEmbed.primL (sessPrimSpec ℓ Pt) W) C K Dh encPt encT decT lam
  have hStep : ∀ {Γ t} (c : Comp F8Ops (withAtomicSmp I) Γ t)
      (h : noSamp isSamplePt (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K)
          (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) c))) = true),
      let d := dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ h
      compLitW d ≤ compLitCap c ∧ compLitW d ≤ 3 * compLitW c := fun c h =>
    ⟨le_of_eq_of_le (compLitW_dropSamplePtC _ h) ((compLitW_liftC_le_cap _ _ _ _ hPost _).trans (by rw [compLitCap_inlOpsC, compLitCap_inlOpsC])),
      le_of_eq_of_le (compLitW_dropSamplePtC _ h) ((compLitW_liftC_le _ _ _ _ hPost _).trans (by rw [compLitW_inlOpsC, compLitW_inlOpsC]))⟩
  dsimp only [liftSessBaseRed, fig8ToSessOps, liftRed, inlOpsRed]
  have := hStep R₀.init (noSamplePt_liftC W I _ _); have := hStep R₀.handle (noSamplePt_liftC W I _ _); have := hStep R₀.finish (noSamplePt_liftC W I _ _)
  exact ⟨by omega, by omega⟩

theorem dynFig8SingleRed_litW_le (R_stat : CostedReduction F8Ops (withAtomicSmp I) G Cd .unit aIn aOut out) :
    let RL := SRL(dynFig8SingleRed R_stat)
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤
      3 * (compLitW R_stat.init + compLitW R_stat.handle + compLitW R_stat.finish) := by
  have h1 := (liftSessBaseRed_fig8_litW_both (K := K) (decT := decT) (W := W) (I := I) (dynFig8SingleRed R_stat)).2
  have hI : compLitW (dynPureAuxInit R_stat.init) ≤ compLitW R_stat.init := by
    rw [compLitW_eq_ast, compLitW_eq_ast]; exact (astCompM_dynPureAuxInit_le (litWSpec _ _ _) R_stat.init).trans (by dsimp only [litWSpec]; omega)
  dsimp only [dynFig8SingleRed, mkInitOnlyDynRed] at h1 ⊢; omega

theorem dynFig8SingleRed_litW_le_141M (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {R_stat : CostedReduction F8Ops (withAtomicSmp I) G Cd .unit aIn aOut out}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded R_stat wT wS q qOut (ratchetCostBudget q qep')) :
    let RL := SRL(dynFig8SingleRed R_stat)
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 140509184 := by
  have h1 := (liftSessBaseRed_fig8_litW_both (K := K) (decT := decT) (W := W) (I := I) (dynFig8SingleRed R_stat)).1
  have hI : compLitCap (dynPureAuxInit R_stat.init) ≤ compLitCap R_stat.init := by
    rw [compLitCap_eq_ast, compLitCap_eq_ast]
    exact (astCompM_dynPureAuxInit_le (litCapSpec _ _ _) R_stat.init).trans (by dsimp only [litCapSpec, litWSpec]; omega)
  have := gRedBounded_size_le_fig8SrcNodes hle hWin hW hB
  have := compLitCap_le_six_size R_stat.init; have := compLitCap_le_six_size R_stat.handle; have := compLitCap_le_six_size R_stat.finish
  have : 6 * fig8SrcNodes ≤ 140509184 := by dsimp only [fig8SrcNodes]; norm_num
  dsimp only [dynFig8SingleRed, mkInitOnlyDynRed] at h1 ⊢; omega

theorem elimDynRed_fig8_litW_le_141M (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (idA idB : IdentityKey)
    {R_ext : CostedReduction (dynExtOps F8Ops) (withAtomicSmp I) G Cd .unit aIn aOut out}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded (instDynRed PLF idA idB R_ext) wT wS q qOut (ratchetCostBudget q qep')) :
    let RL := SRL(elimDynRed PLF R_ext)
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 140509184 := by
  have h1 := (liftSessBaseRed_fig8_litW_both (K := K) (decT := decT) (W := W) (I := I) (elimDynRed PLF R_ext)).1
  have hSz := gRedBounded_size_le_fig8SrcNodes hle hWin hW hB
  have hMk : ∀ {Γ} (p : AtomicPureOp) (e : Expr F8Ops Γ ((atomicPureOps ℓ Pt).dom p)), exprLitCap ((PLF).mkPure p e) = exprLitCap e := fun _ _ => rfl
  have hEI := compLitCap_elimDynComp_eq PLF hMk idA idB R_ext.init
  have hEH := compLitCap_elimDynComp_eq PLF hMk idA idB R_ext.handle
  have hEF := compLitCap_elimDynComp_eq PLF hMk idA idB R_ext.finish
  have hSI := compLitCap_le_six_size (instDynComp PLF idA idB R_ext.init)
  have hSH := compLitCap_le_six_size (instDynComp PLF idA idB R_ext.handle)
  have hSF := compLitCap_le_six_size (instDynComp PLF idA idB R_ext.finish)
  have h6 : 6 * fig8SrcNodes ≤ 140509184 := by dsimp only [fig8SrcNodes]; norm_num
  dsimp only [elimDynRed, instDynRed] at h1 hSz ⊢
  simp only [compLitCap, exprLitCap, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compLitCap_renameM] at h1 hEI hEH hEF hSI hSH hSF ⊢
  omega

theorem dynFig8SingleRed_sessBase_fig8CW_le (hℓ : ℓ < 10 ^ 6)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (chalLen : I.Tag → ℕ)
    (qW : (withAtomicSmp I).Tag → ℕ) (hqW : ∀ g : (withAtomicSmp I).Tag, chalLen g + 24 ≤ qW g)
    (R_stat : CostedReduction F8Ops (withAtomicSmp I) G Cd .unit aIn aOut out) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed R_stat)
    434 * (liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.init +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.handle +
        liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75 (sessBaseTagLenSharp chalLen) RS.finish) +
      (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle + compOpW (sessOpWTight ℓ) RS.finish) ≤
      fig8CW sharpSampM qW R_stat.init + fig8CW sharpSampM qW R_stat.handle + fig8CW sharpSampM qW R_stat.finish + 60000 := by
  intro RS
  have hOpL := liftOpMacroL_sessBase_sharp_le (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) chalLen
  have hSmp := liftSampMacroL_ptStbl_sharp_le (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I) chalLen
  have hQ : ∀ g, liftQueryMacroL (fun g' => sessBaseTagLenSharp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) chalLen (.inr (.inr g'))) g ≤ qW g :=
    fun g => by dsimp only [liftQueryMacroL, sessBaseTagLenSharp]; have := hqW g; omega
  have hPhase : ∀ {Γ t} (c : Comp F8Ops (withAtomicSmp I) Γ t),
      let c' := inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K) (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) c)
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          sessOpLenTight 75 (sessBaseTagLenSharp chalLen) c' ≤ macroCompLen fig8SharpOpMacroLDyn sharpSampM qW c ∧
      compOpW (sessOpWTight ℓ) c' ≤ compOpW fig8SharpOpWCap c := fun c =>
    ⟨(liftCompLen_le_macroCompLen _ _ _ _ _ _ _ _).trans ((macroCompLen_mono hOpL hSmp hQ _).trans (by
      rw [macroCompLen_eq_ast, macroCompLen_eq_ast, astCompM_inlOpsC, astCompM_inlOpsC]
      exact le_of_eq (congrArg (fun f => astCompM (macroLenSpec (withAtomicSmp I) f sharpSampM qW) c)
        (funext fun o => by rcases o with (p | (⟨⟩ | o)) | o <;> rfl)))),
     (compOpW_mono (sessOpWTight_le_sharp hℓ) _).trans (by
      rw [compOpW_inlOpsC, compOpW_inlOpsC]; exact compOpW_mono (fun o => by rcases o with (p | (⟨⟩ | o)) | o <;> exact le_rfl) c)⟩
  have hLI : macroCompLen fig8SharpOpMacroLDyn sharpSampM qW (dynPureAuxInit R_stat.init) ≤ macroCompLen fig8SharpOpMacroLDyn sharpSampM qW R_stat.init + 120 := by
    rw [macroCompLen_eq_ast, macroCompLen_eq_ast]; exact (astCompM_dynPureAuxInit_le (macroLenSpec _ _ _ _) R_stat.init).trans (by dsimp only [macroLenSpec]; omega)
  have hWI : compOpW fig8SharpOpWCap (dynPureAuxInit R_stat.init) ≤ compOpW fig8SharpOpWCap R_stat.init := by
    rw [compOpW_eq_ast, compOpW_eq_ast]; exact (astCompM_dynPureAuxInit_le (opWSpec _ _) R_stat.init).trans (by dsimp only [opWSpec]; omega)
  have := hPhase (dynPureAuxInit R_stat.init); have := hPhase R_stat.handle; have := hPhase R_stat.finish
  dsimp only [RS, fig8ToSessOps, dynFig8SingleRed, mkInitOnlyDynRed, inlOpsRed, fig8CW, cWeight] at *; omega

end LitAndCW

section PureAuxFunctor

private theorem astCompM_compilePureAuxComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (sp₂ : AstCostSpec S₂ O₂ I₂)
    (op₁ : O₁.Op → ℕ) (s₁ : I₁.smp.Samp → ℕ) (q₁ : I₁.Tag → ℕ)
    (hOp : ∀ o, sp₂.cLetE + astExprM sp₂ (M.opMacro o) ≤ op₁ o)
    (hS : ∀ s, sp₂.cBind + sp₂.cRet + astCompM sp₂ (M.sampMacro s) ≤ s₁ s)
    (hQ : ∀ g, sp₂.cBind + sp₂.cRet + astCompM sp₂ (M.queryMacro g) ≤ q₁ g)
    {Γ t} (c : Comp O₁ I₁ Γ t) :
    astCompM sp₂ (compilePureAuxComp M c) ≤ astCompM (mapStructSpec I₁ sp₂ op₁ s₁ q₁) c := by
  have hE : ∀ {Δ u} (e : Expr O₁ Δ u),
      astExprM sp₂ (compilePureAuxExpr M e) ≤ astExprM (mapStructSpec I₁ sp₂ op₁ s₁ q₁) e := by
    intro _ _ e; induction e with
    | op o _ ih =>
      have := hOp o; dsimp only [compilePureAuxExpr, callPureMacroAux, astExprM, mapStructSpec] at *
      rw [astExprM_renameM]; omega
    | _ => dsimp only [compilePureAuxExpr, astExprM, mapStructSpec] at *; omega
  induction c with
  | ret e => have := hE e; dsimp only [compilePureAuxComp, astCompM, mapStructSpec] at *; omega
  | sample s e =>
    have := hE e; have := hS s
    dsimp only [compilePureAuxComp, callMacroAux, astCompM, mapStructSpec] at *
    rw [astCompM_renameM]; omega
  | query g e =>
    have := hE e; have := hQ g
    dsimp only [compilePureAuxComp, callMacroAux, astCompM, mapStructSpec] at *
    rw [astCompM_renameM]; omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
    have := hE l; have := hE mk; dsimp only [compilePureAuxComp, astCompM, mapStructSpec] at *; omega
  | _ =>
    (try have := hE ‹Expr O₁ _ _›); dsimp only [compilePureAuxComp, astCompM, mapStructSpec] at *; omega

theorem compOpW_compilePureAuxComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opW₂ : O₂.Op → ℕ) (opW₁ : O₁.Op → ℕ)
    (hOp : ∀ o, exprOpW opW₂ (M.opMacro o) ≤ opW₁ o)
    (hSamp : ∀ s, compOpW opW₂ (M.sampMacro s) = 0)
    (hQuery : ∀ g, compOpW opW₂ (M.queryMacro g) = 0)
    {Γ t} (c : Comp O₁ I₁ Γ t) :
    compOpW opW₂ (compilePureAuxComp M c) ≤ compOpW opW₁ c := by
  rw [compOpW_eq_ast, compOpW_eq_ast]
  exact astCompM_compilePureAuxComp_le M (opWSpec I₂ opW₂) opW₁ (fun _ => 0) (fun _ => 0)
    (fun o => by simpa [exprOpW_eq_ast I₂, opWSpec] using hOp o)
    (fun s => by simpa [compOpW_eq_ast, opWSpec] using (hSamp s).le)
    (fun g => by simpa [compOpW_eq_ast, opWSpec] using (hQuery g).le) c

private theorem compLitW_compilePureAuxComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (hOp : ∀ o, exprLitW (M.opMacro o) = 0) (hSamp : ∀ s, compLitW (M.sampMacro s) = 0)
    (hQuery : ∀ g, compLitW (M.queryMacro g) = 0) {Γ t} (c : Comp O₁ I₁ Γ t) :
    compLitW (compilePureAuxComp M c) ≤ compLitW c := by
  rw [compLitW_eq_ast, compLitW_eq_ast]
  exact astCompM_compilePureAuxComp_le M (litWSpec S₂ O₂ I₂) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun o => by simpa [exprLitW_eq_ast I₂, litWSpec] using (hOp o).le)
    (fun s => by simpa [compLitW_eq_ast, litWSpec] using (hSamp s).le)
    (fun g => by simpa [compLitW_eq_ast, litWSpec] using (hQuery g).le) c

private theorem cWeight_compilePureAuxComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (opL₂ opW₂ : O₂.Op → ℕ) (sL₂ : I₂.smp.Samp → ℕ)
    (qL₂ : I₂.Tag → ℕ) (opL₁ opW₁ : O₁.Op → ℕ) (sL₁ : I₁.smp.Samp → ℕ) (qL₁ : I₁.Tag → ℕ)
    (hOpL : ∀ o, macroExprLen opL₂ (M.opMacro o) + 6 ≤ opL₁ o)
    (hOpW : ∀ o, exprOpW opW₂ (M.opMacro o) ≤ opW₁ o)
    (hSL : ∀ s, macroCompLen opL₂ sL₂ qL₂ (M.sampMacro s) + 6 ≤ sL₁ s)
    (hSW : ∀ s, compOpW opW₂ (M.sampMacro s) = 0)
    (hQL : ∀ g, macroCompLen opL₂ sL₂ qL₂ (M.queryMacro g) + 6 ≤ qL₁ g)
    (hQW : ∀ g, compOpW opW₂ (M.queryMacro g) = 0) {Γ t} (c : Comp O₁ I₁ Γ t) :
    cWeight opL₂ opW₂ sL₂ qL₂ (compilePureAuxComp M c) ≤ cWeight opL₁ opW₁ sL₁ qL₁ c := by
  have hL : macroCompLen opL₂ sL₂ qL₂ (compilePureAuxComp M c) ≤ macroCompLen opL₁ sL₁ qL₁ c := by
    rw [macroCompLen_eq_ast, macroCompLen_eq_ast]
    exact astCompM_compilePureAuxComp_le M (macroLenSpec I₂ opL₂ sL₂ qL₂) opL₁ sL₁ qL₁
      (fun o => by rw [← macroExprLen_eq_ast I₂]; dsimp only [macroLenSpec]; have := hOpL o; omega)
      (fun s => by rw [← macroCompLen_eq_ast]; dsimp only [macroLenSpec]; have := hSL s; omega)
      (fun g => by rw [← macroCompLen_eq_ast]; dsimp only [macroLenSpec]; have := hQL g; omega) c
  have hW := compOpW_compilePureAuxComp_le M opW₂ opW₁ hOpW hSW hQW c
  dsimp only [cWeight]; omega

private theorem liftCompLen_dynPureAuxInit_le {ℓ : ℕ} {Pt : Type} {O₂ : Ops (atomicSig ℓ Pt)}
    {ι₂ ι' : Type} {T₂ : OracleSpec ι₂} {T' : OracleSpec ι'}
    (I₂ : Iface (atomicSig ℓ Pt) T₂) (E : TEmbed T₂ T') (tbl : OpQTbl O₂ T')
    (stbl : SampQTbl I₂ T') (opL : O₂.Op → ℕ) (sL : ℕ) (qL : (withOpQ I₂ E tbl stbl).Tag → ℕ)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t) :
    liftCompLen I₂ E tbl stbl opL sL qL (dynPureAuxInit c) ≤
      liftCompLen I₂ E tbl stbl opL sL qL c + 50 := by
  cases c with
  | bind c₁ _ =>
    cases c₁ with
    | ret _ =>
      dsimp only [dynPureAuxInit]; unfold dynPureAuxBind
      split <;> (simp only [liftCompLen, liftExprLen, qFree, tightExprLen, Expr.v0, Bool.and_true,
        ↓reduceIte, liftCompLen_renameM]; omega)
    | _ => simp only [dynPureAuxInit, liftCompLen, liftExprLen, qFree, tightExprLen, Expr.v0,
        ↓reduceIte, liftCompLen_renameM]; omega
  | _ => simp only [dynPureAuxInit, liftCompLen, liftExprLen, qFree, tightExprLen, Expr.v0,
      ↓reduceIte, liftCompLen_renameM]; omega

end PureAuxFunctor
end Fig8AndAuxTransfers

/-! ## §3. `fig8SmallHmacOpB`, `SMOp` `XS` & `CKAOp` `M1` Transfers, and `close_multiFsSharp` -/

section SmallHmacAndMacros
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "F8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam

private abbrev SmHmac (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Prop :=
  fun o => fig8SmallHmacOpB o = true

private theorem exprOps_unitsPowExpr_sh :
    ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
      ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k)
  | 0, _ => ⟨trivial, trivial⟩
  | k + 1, _ => ⟨exprOps_unitsPowExpr_sh k, ⟨trivial, trivial⟩⟩

local macro "close_sh_ops" : tactic =>
  `(tactic| (
    repeat' first
      | exact trivial | exact rfl
      | exact (exprOps_renameM _ _).2 (by dsimp only [ExprOps]; repeat' first | exact trivial | exact rfl | constructor)
      | (dsimp only [SmHmac, fig8SmallHmacOpB]; decide)
      | constructor))

private theorem exprOps_smOpMacro_sh (o : SMOp) :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (smOpMacro ℓ Pt C Dh encPt encT lam o) := by
  cases o <;> (
    dsimp only [smOpMacro, eqMExpr, optBytesEqExpr, smEqCtExpr, optPtEqExpr, lctEqBody,
      smBlankExpr, opPure, opGrp, ExprOps]
    close_sh_ops)

theorem exprOps_ckaOpMacro_smallHmac (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    ExprOps (fun o' => fig8SmallHmacOpB o' = true)
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) := by
  have hEnc : ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (aeadEncExpr ℓ Pt C Dh encPt encT lam) := by
    dsimp only [aeadEncExpr, pkLitExpr, opPure, opPtEncPk, opSym, ExprOps]; close_sh_ops
  have hDec : ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (aeadDecExpr ℓ Pt C Dh encPt encT lam) := by
    dsimp only [aeadDecExpr, pkLitExpr, optBytesEqExpr, opPure, opPtEncPk, opSym, ExprOps]; close_sh_ops
  cases o with
  | fsSend =>
    dsimp only [ckaOpMacro, fsSendExpr, chainGenExpr, appAux, opSym, opPure, ExprOps]
    repeat' first
      | exact trivial | exact rfl | exact (exprOps_renameM _ _).2 hEnc
      | (dsimp only [fig8SmallHmacOpB]; decide) | constructor
  | fsReceive _ =>
    dsimp only [ckaOpMacro, fsRecvExpr, lPubOfExpr, chainGenExpr, appAux, opSym, opPure, ExprOps]
    repeat' first
      | exact trivial | exact rfl | exact (exprOps_renameM _ _).2 hDec
      | exact exprOps_unitsPowExpr_sh 15 | (dsimp only [fig8SmallHmacOpB]; decide) | constructor
  | _ =>
    dsimp only [ckaOpMacro, ckaInitAExpr, ckaInitBExpr, ckaSendExpr, ckaRecvExpr, prngInitExpr,
      prngUpExpr, fsInitSendExpr, fsInitRecvExpr, eqPtExpr, eqMExpr, optBytesEqExpr, eqEExpr,
      lctEqBody, lamIExpr, defaultEExpr, opGrp, opPure, ExprOps]; close_sh_ops

private theorem exprOps_fig8Adapters_sh (idOf : Party → IdentityKey) :
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ∧
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (fig8AdaptQ ℓ Pt C Dh encPt encT lam) ∧
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (fig8AdaptR ℓ Pt C Dh encPt encT lam) ∧
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) ∧
    ExprOps (SmHmac ℓ Pt C Dh encPt encT lam) (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (
    dsimp only [fig8SplitIn, idKeyLitExpr, opPure, fig8AdaptQ, fig8AdaptR, fig8AdaptQDF,
      fig8AdaptRDF, ExprOps]; close_sh_ops)

local macro "prove_redOps_sh" fn:ident "," idOf:ident "," opH:term : tactic =>
  `(tactic| (
    have hAd := exprOps_fig8Adapters_sh (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) $idOf
    dsimp only [$fn:ident]
    refine redOps_guardRed _ _ _ _ _ (redOps_compilePureAuxRed _ _ _ $opH ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_
    all_goals first
      | exact hAd.1 | exact hAd.2.1 | exact hAd.2.2.1 | exact hAd.2.2.2.1 | exact hAd.2.2.2.2
      | (intro x; cases x <;> trivial) | trivial))

theorem redOps_compileSmAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true) (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R) := by
  prove_redOps_sh compileSmAtomic, idOf, exprOps_smOpMacro_sh

theorem redOps_compileSmDFAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true) (compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R) := by
  prove_redOps_sh compileSmDFAtomic, idOf, exprOps_smOpMacro_sh

theorem redOps_compileCkaAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true) (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) := by
  prove_redOps_sh compileCkaAtomic, idOf, (exprOps_ckaOpMacro_smallHmac idOf B0)

theorem redOps_compileCkaDFAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true) (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) := by
  prove_redOps_sh compileCkaDFAtomic, idOf, (exprOps_ckaOpMacro_smallHmac idOf B0)

theorem redOps_compilePrngAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true) (compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) := by
  prove_redOps_sh compilePrngAtomic, idOf, (exprOps_ckaOpMacro_smallHmac idOf B0)

theorem redOps_compilePrngDFAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true) (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) := by
  prove_redOps_sh compilePrngDFAtomic, idOf, (exprOps_ckaOpMacro_smallHmac idOf B0)

theorem redOps_compileFsAtomic_smallHmac [SampleableType Pt] (idOf : Party → IdentityKey) (B0 : ℕ) (R) :
    RedOps (fun o => fig8SmallHmacOpB o = true) (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) := by
  prove_redOps_sh compileFsAtomic, idOf, (exprOps_ckaOpMacro_smallHmac idOf B0)

theorem redOps_dummyFig8SmRed_smallHmac {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T) :
    RedOps (fun o => fig8SmallHmacOpB o = true) (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam I) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem redOps_dummyFig8SmDFRed_smallHmac {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T) :
    RedOps (fun o => fig8SmallHmacOpB o = true) (dummyFig8SmDFRed (Pt := Pt) ℓ C Dh encPt encT lam I) :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

private theorem compOps_dynPureAuxInit_smallHmac {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I [.unit] t)
    (hc : CompOps (fun o => fig8SmallHmacOpB o = true) c) :
    CompOps (fun o => fig8SmallHmacOpB o = true) (dynPureAuxInit c) := by
  cases c with
  | bind c₁ tail =>
    cases c₁ with
    | ret e₁ =>
      dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split
      · exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM tail _).2 hc.2⟩
      · exact ⟨trivial, (compOps_renameM (.bind (.ret e₁) tail) _).2 hc⟩
    | _ => dsimp only [dynPureAuxInit]; exact ⟨trivial, (compOps_renameM _ _).2 hc⟩
  | _ => dsimp only [dynPureAuxInit]; exact ⟨trivial, (compOps_renameM _ _).2 hc⟩

theorem redOps_dynFig8SingleRed_smallHmac {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I G Cd .unit aIn aOut out}
    (h : RedOps (fun o => fig8SmallHmacOpB o = true) R) :
    RedOps (fun o => fig8SmallHmacOpB o = true) (dynFig8SingleRed R) :=
  ⟨compOps_dynPureAuxInit_smallHmac R.init h.1, h.2.1, h.2.2⟩

@[expose] def f8OpL : (F8Ops).Op → ℕ | .inl (.inl p) => pureOpLenTight p | _ => 0
@[expose] def f8OpW : (F8Ops).Op → ℕ | .inl (.inl p) => pureOpWTight ℓ p | _ => 0

abbrev f8Tbl {ιW : Type} {W : OracleSpec ιW} : OpQTbl F8Ops (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
  fig8Tbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C Dh encPt encT lam

@[expose] def f8OpQL {ιW : Type} {W : OracleSpec ιW}
    (g : {o : (F8Ops).Op // (f8Tbl (W := W) o).isSome = true}) : ℕ :=
  match g.1 with
  | .inl (.inl _) => 1100 | .inl (.inr (.inl _)) => 200
  | .inl (.inr (.inr o)) => sessSymTagLenSharp o | .inr o => sessGrpTagLenSharp o

@[expose] def f8WithChalLen {ιW : Type} {W : OracleSpec ιW} [SampleableType Pt]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (chalLen : I.Tag → ℕ) :
    (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (ptStbl ℓ Pt W I)).Tag → ℕ
  | .inl g₁ => f8OpQL (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) g₁
  | .inr (.inl _) => 200 | .inr (.inr g) => chalLen g

local notation "f8M" => fig8SharpOpMacroLDyn (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
local notation "f8WC" => fig8SharpOpWCap (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
local notation "f8L" => f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
local notation "f8W" => f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)

private theorem unitsPow_bounds :
    ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
      macroExprLen f8M (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k) = 79 * k + 67 ∧
      exprOpW f8WC (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k) = 0 ∧
      exprVarCount (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k) = 2 * k
  | 0, _ => ⟨rfl, rfl, rfl⟩
  | k + 1, _ => by obtain ⟨h1, h2, h3⟩ := unitsPow_bounds k; dsimp only [unitsPowExpr, macroExprLen, exprOpW, exprVarCount]; omega

private theorem aeadEncDec_bounds :
    (macroExprLen f8M (aeadEncExpr ℓ Pt C Dh encPt encT lam) ≤ 6500 ∧
      exprOpW f8WC (aeadEncExpr ℓ Pt C Dh encPt encT lam) ≤ 14000 ∧
      exprVarCount (aeadEncExpr ℓ Pt C Dh encPt encT lam) ≤ 30) ∧
    (macroExprLen f8M (aeadDecExpr ℓ Pt C Dh encPt encT lam) ≤ 10500 ∧
      exprOpW f8WC (aeadDecExpr ℓ Pt C Dh encPt encT lam) ≤ 22000 ∧
      exprVarCount (aeadDecExpr ℓ Pt C Dh encPt encT lam) ≤ 40) := by
  have hpk : ∀ {Γ} (pk : PublicKey), macroExprLen f8M (pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) = 216 ∧
      exprOpW f8WC (pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) = 7010 := fun _ => ⟨rfl, rfl⟩
  have hb8 : sharpPureOpWCap (.bytesLit 8 (List.replicate 8 0#8)) = 6922 := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · dsimp only [aeadEncExpr, opSym, opPure, opPtEncPk, macroExprLen]; rw [(hpk _).1]
    dsimp only [fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn, pureOpLenTight, isCompMFTbl0Op, sessSymTagLenSharp, PNat.val_ofNat]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp only [aeadEncExpr, opSym, opPure, opPtEncPk, exprOpW]; rw [(hpk _).2]
    dsimp only [fig8SharpOpWCap, sharpPureOpWCap, pureOpWTight, AtomicPureOp.cost, PNat.val_ofNat]; omega
  · dsimp only [aeadEncExpr, opSym, opPure, opPtEncPk, exprVarCount, pkLitExpr]; omega
  · dsimp only [aeadDecExpr, optBytesEqExpr, opSym, opPure, opPtEncPk, macroExprLen]; rw [(hpk _).1, macroExprLen_renameM]
    dsimp only [macroExprLen, fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn, pureOpLenTight, isCompMFTbl0Op, sessSymTagLenSharp, PNat.val_ofNat]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp only [aeadDecExpr, optBytesEqExpr, opSym, opPure, opPtEncPk, exprOpW]; rw [(hpk _).2, exprOpW_renameM]
    dsimp only [exprOpW, fig8SharpOpWCap]; rw [hb8]; dsimp only [sharpPureOpWCap, pureOpWTight, AtomicPureOp.cost, PNat.val_ofNat]; omega
  · dsimp only [aeadDecExpr, optBytesEqExpr, opSym, opPure, opPtEncPk, exprVarCount, pkLitExpr]; rw [exprVarCount_renameM]; dsimp only [exprVarCount]; omega

private theorem liftExprLen_fig8_le_macro {ιW : Type} {W : OracleSpec ιW} {Γ t} (e : Expr F8Ops Γ t) :
    liftExprLen (f8Tbl (W := W)) f8OpL (f8OpQL (W := W)) e ≤ macroExprLen f8M e := by
  refine (liftExprLen_le_macroExprLen (f8Tbl (W := W)) f8OpL (f8OpQL (W := W)) e).trans (macroExprLen_mono (fun o => ?_) e)
  rcases o with (p | (⟨⟩ | o)) | o
  · dsimp only [liftOpMacroL, f8Tbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none', Option.map, Option.isSome, f8OpL, fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn]
    simp only [Bool.false_eq_true, ↓reduceDIte]
    split; · dsimp only [pureOpLenTight, isCompMFTbl0Op]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · exact le_rfl
  · change 200 + 24 ≤ 224; omega
  · change sessSymTagLenSharp o + 24 ≤ sessSymTagLenSharp o + 24; omega
  · change sessGrpTagLenSharp o + 24 ≤ sessGrpTagLenSharp o + 24; omega

local notation "f8Sp(" idOf ")" => fig8SplitIn ℓ Pt C Dh encPt encT idOf lam
local notation "f8AQ" => fig8AdaptQ ℓ Pt C Dh encPt encT lam
local notation "f8AR" => fig8AdaptR ℓ Pt C Dh encPt encT lam
local notation "f8AQDF" => fig8AdaptQDF ℓ Pt C Dh encPt encT lam
local notation "f8ARDF" => fig8AdaptRDF ℓ Pt C Dh encPt encT lam

private theorem fig8Adapters_all_bounds {ιW : Type} {W : OracleSpec ιW} (idOf : Party → IdentityKey) :
    (qFree (f8Tbl (W := W)) (f8Sp(idOf)) = true ∧ tightExprLen f8L (f8Sp(idOf)) ≤ 430 ∧
      tightExprLen f8L f8AQ ≤ 500 ∧ tightExprLen f8L f8AR ≤ 2000 ∧
      tightExprLen f8L f8AQDF ≤ 700 ∧ tightExprLen f8L f8ARDF ≤ 3000) ∧
    (macroExprLen f8M (f8Sp(idOf)) ≤ 530 ∧ macroExprLen f8M f8AQ ≤ 800 ∧
      macroExprLen f8M f8AR ≤ 3000 ∧ macroExprLen f8M f8AQDF ≤ 1000 ∧
      macroExprLen f8M f8ARDF ≤ 4500) ∧
    (exprOpW f8W (f8Sp(idOf)) = 14020 ∧ exprOpW f8WC (f8Sp(idOf)) = 14020 ∧
      exprOpW f8W f8AQ = 0 ∧ exprOpW f8W f8AR = 0 ∧ exprOpW f8W f8AQDF = 0 ∧ exprOpW f8W f8ARDF = 0 ∧
      exprLitW (f8Sp(idOf)) = 0 ∧ exprLitW f8AQ = 0 ∧ exprLitW f8AR = 0 ∧
      exprLitW f8AQDF = 0 ∧ exprLitW f8ARDF = 0) := by
  have hik : ∀ ik : IdentityKey,
      tightExprLen f8L (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) ik) = 192 ∧
      macroExprLen f8M (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) ik) = 216 ∧
      exprOpW f8W (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) ik) = 7010 ∧
      exprOpW f8WC (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) ik) = 7010 := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨⟨by dsimp only [fig8SplitIn, idKeyLitExpr, opPure, qFree]; rfl, ?_,
      by dsimp only [fig8AdaptQ, tightExprLen]; omega, by dsimp only [fig8AdaptR, tightExprLen]; omega,
      by dsimp only [fig8AdaptQDF, tightExprLen]; omega, by dsimp only [fig8AdaptRDF, tightExprLen]; omega⟩,
    ⟨?_, by dsimp only [fig8AdaptQ, macroExprLen]; omega, by dsimp only [fig8AdaptR, macroExprLen]; omega,
      by dsimp only [fig8AdaptQDF, macroExprLen]; omega, by dsimp only [fig8AdaptRDF, macroExprLen]; omega⟩,
    ⟨by dsimp only [fig8SplitIn, exprOpW]; rw [(hik _).2.2.1, (hik _).2.2.1],
      by dsimp only [fig8SplitIn, exprOpW]; rw [(hik _).2.2.2, (hik _).2.2.2],
      by simp only [fig8AdaptQ, exprOpW], by simp only [fig8AdaptR, exprOpW],
      by simp only [fig8AdaptQDF, exprOpW], by simp only [fig8AdaptRDF, exprOpW],
      by simp only [fig8SplitIn, idKeyLitExpr, opPure, exprLitW],
      by simp only [fig8AdaptQ, exprLitW], by simp only [fig8AdaptR, exprLitW],
      by simp only [fig8AdaptQDF, exprLitW], by simp only [fig8AdaptRDF, exprLitW]⟩⟩
  · dsimp only [fig8SplitIn, tightExprLen]; rw [(hik _).1, (hik _).1]; omega
  · dsimp only [fig8SplitIn, macroExprLen]; rw [(hik _).2.1, (hik _).2.1]; omega

theorem liftCompLen_fig8ToSessOps [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (chalLen : I.Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp F8Ops (withAtomicSmp I) Γ t) :
    liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75 (sessBaseTagLenSharp chalLen)
        (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K)
          (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) c)) =
      liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (f8Tbl (W := W) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (ptStbl ℓ Pt W I) f8OpL 75
        (f8WithChalLen (W := W) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) I chalLen) c := by
  let tblMid : OpQTbl (Ops.sum F8Ops (Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))) (unifSpec + (sessPrimSpec ℓ Pt + W)) :=
    OpQTbl.sum (f8Tbl (W := W)) (OpQTbl.sum (ptDecTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) decT) (curveTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) decT encT))
  let qMid : (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tblMid (ptStbl ℓ Pt W I)).Tag → ℕ
    | .inl g₁ => sessBaseTagLenSharp (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) chalLen
        (.inl ⟨.inl g₁.1, by dsimp only [sessTblL, sessTbl, OpQTbl.sum]; rw [Option.isSome_map]; exact g₁.2⟩)
    | .inr (.inl _) => 200 | .inr (.inr g) => chalLen g
  have h1 := liftCompLen_inlOpsC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tblMid (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
    (fun _ => by dsimp only [sessTblL, tblMid, sessTbl, OpQTbl.sum]; exact Option.isSome_map)
    sessOpLenTight 75 qMid (sessBaseTagLenSharp (I := I) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) chalLen)
    (fun _ _ _ => rfl) (fun g => by rcases g with _ | _ <;> rfl) (inlOpsC c)
  have h2 := liftCompLen_inlOpsC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (f8Tbl (W := W)) tblMid (ptStbl ℓ Pt W I)
    (fun _ => by dsimp only [tblMid, OpQTbl.sum]; exact Option.isSome_map)
    (fun o => sessOpLenTight (K := K) (decT := decT) (.inl o)) 75 (f8WithChalLen (W := W) I chalLen) qMid
    (fun o h₁ _ => by
      rcases o with (p | (_ | o)) | o
      · exact nomatch h₁
      · rfl
      · rfl
      · rfl)
    (fun g => by rcases g with _ | _ <;> rfl) c
  have hOp : (fun o => sessOpLenTight (K := K) (decT := decT) (.inl (.inl o))) = f8L := funext fun o => by rcases o with (p | (_ | _)) | _ <;> rfl
  rw [h1, h2, hOp]

@[expose] def smQOp : SMOp → Bool | .eqCt => false | _ => true
@[expose] def smTOpL : SMOp → ℕ | .eqMsg => 1150 | .blank => 150 | _ => 20
@[expose] def smMOpL : SMOp → ℕ | .eqMsg => 1150 | .eqCt => 2400 | .blank => 150 | _ => 20
@[expose] def smOpW : SMOp → ℕ | .eqMsg => 500 | .eqCt => 500 | .blank => 65000 | _ => 0
@[expose] def smSampL : SMSamp → ℕ | .bit => 85 | _ => 10
@[expose] def smQueryL : CryptoGames.SM.SMTag → ℕ | .cr => 1715 | _ => 1115
@[expose] def smDFQueryL : CryptoGames.SM.SMTagDF → ℕ | .cr => 1715 | .df => 1265 | _ => 1115

private theorem smOpMacro_caps {ιW : Type} {W : OracleSpec ιW} (hℓ : ℓ < 10 ^ 6) (o : SMOp) :
    (smQOp o = true → qFree (f8Tbl (W := W)) (smOpMacro ℓ Pt C Dh encPt encT lam o) = true) ∧
    (smQOp o = true → tightExprLen f8OpL (smOpMacro ℓ Pt C Dh encPt encT lam o) + 6 ≤ smTOpL o) ∧
    liftExprLen (f8Tbl (W := W)) f8OpL (f8OpQL (W := W)) (smOpMacro ℓ Pt C Dh encPt encT lam o) ≤ smMOpL o ∧
    exprOpW f8OpW (smOpMacro ℓ Pt C Dh encPt encT lam o) ≤ smOpW o ∧
    exprLitW (smOpMacro ℓ Pt C Dh encPt encT lam o) = 0 := by
  have hQ : smQOp o = true → qFree (f8Tbl (W := W)) (smOpMacro ℓ Pt C Dh encPt encT lam o) = true := fun hq => by
    cases o with | eqCt => exact nomatch hq | eqMsg => dsimp only [smOpMacro, eqMExpr, optBytesEqExpr, opPure, qFree]; rw [qFree_renameM]; rfl | _ => rfl
  have hT : smQOp o = true → tightExprLen f8OpL (smOpMacro ℓ Pt C Dh encPt encT lam o) + 6 ≤ smTOpL o := fun hq => by
    cases o with
    | eqCt => exact nomatch hq
    | blank => dsimp only [smOpMacro, smBlankExpr, opPure, tightExprLen, f8OpL, pureOpLenTight, isCompMFTbl0Op, smTOpL]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | eqMsg => dsimp only [smOpMacro, eqMExpr, optBytesEqExpr, opPure, tightExprLen]; rw [tightExprLen_renameM]; dsimp only [tightExprLen, f8OpL, pureOpLenTight, isCompMFTbl0Op, smTOpL]; simp only [↓reduceIte]; omega
    | _ => dsimp only [smOpMacro, tightExprLen, smTOpL]; omega
  refine ⟨hQ, hT, ?_, ?_, ?_⟩
  · cases o with
    | blank => rw [liftExprLen_of_qFree _ _ _ _ rfl]; have := hT rfl; dsimp only [smTOpL, smMOpL] at *; omega
    | eqMsg => rw [liftExprLen_of_qFree _ _ _ _ (hQ rfl)]; have := hT rfl; dsimp only [smTOpL, smMOpL] at *; omega
    | eqCt =>
      refine (liftExprLen_fig8_le_macro (W := W) _).trans ?_
      dsimp only [smOpMacro, smEqCtExpr, optPtEqExpr, lctEqBody, opGrp, opPure, macroExprLen]; rw [macroExprLen_renameM]
      dsimp only [macroExprLen, fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn, pureOpLenTight, isCompMFTbl0Op, sessGrpTagLenSharp, smMOpL]; simp only [↓reduceIte]; omega
    | _ => rw [liftExprLen_of_qFree _ _ _ _ rfl]; dsimp only [smOpMacro, tightExprLen, smMOpL]; omega
  · cases o with
    | blank => dsimp only [smOpMacro, smBlankExpr, opPure, exprOpW, f8OpW, pureOpWTight, AtomicPureOp.cost, smOpW]; omega
    | eqMsg | eqCt => dsimp only [smOpMacro, eqMExpr, optBytesEqExpr, smEqCtExpr, optPtEqExpr, lctEqBody, opGrp, opPure, exprOpW]; rw [exprOpW_renameM]; dsimp only [exprOpW, f8OpW, pureOpWTight, smOpW]; omega
    | _ => exact le_rfl
  · cases o with
    | eqMsg | eqCt => dsimp only [smOpMacro, eqMExpr, optBytesEqExpr, smEqCtExpr, optPtEqExpr, lctEqBody, opPure, opGrp, exprLitW]; rw [exprLitW_renameM]; rfl
    | _ => rfl

local notation "sessLiftSum(" W ", " I ", " chal ", " RS ")" =>
  liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75 (sessBaseTagLenSharp chal) (CostedReduction.init RS) +
  liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75 (sessBaseTagLenSharp chal) (CostedReduction.handle RS) +
  liftCompLen (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) sessOpLenTight 75 (sessBaseTagLenSharp chal) (CostedReduction.finish RS)

private theorem dynFig8SingleRed_compileSmCore_tight [SampleableType Pt]
    {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ}
    {I₁ : Iface _ (unifSpec + W)} {I₂ : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {C₁ : GameCodec _ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (R₀ : CostedReduction (fig8SmOpsShallow ℓ Pt) I₁ G C₁ .unit .unit .bool .bool)
    (R_stat : CostedReduction F8Ops (withAtomicSmp I₂) G C₂ .unit .unit .bool .bool)
    (M : PureAuxBundle _ (atomicSig ℓ Pt) (fig8SmOpsShallow ℓ Pt) F8Ops I₁ (withAtomicSmp I₂) (.prod IdKey IdKey))
    (A : PureAuxAdapters M.fSort F8Ops C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (hRstat : R_stat = compilePureAuxRed M A R₀)
    (chalLen : I₂.Tag → ℕ) (sL₁ : I₁.smp.Samp → ℕ) (qL : I₁.Tag → ℕ) (cAdd : ℕ)
    (hOpQ : ∀ o, smQOp o = true → qFree (f8Tbl (W := W)) (M.opMacro o) = true)
    (hOpT : ∀ o, smQOp o = true → tightExprLen f8OpL (M.opMacro o) + 6 ≤ smTOpL o)
    (hOpL : ∀ o, liftExprLen (f8Tbl (W := W)) f8OpL (f8OpQL (W := W)) (M.opMacro o) ≤ smMOpL o)
    (hOpW : ∀ o, exprOpW f8OpW (M.opMacro o) ≤ smOpW o) (hOpLit : ∀ o, exprLitW (M.opMacro o) = 0)
    (hSL : ∀ s, liftCompLen (withAtomicSmp I₂) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (f8Tbl (W := W)) (ptStbl ℓ Pt W I₂) f8OpL 75 (f8WithChalLen (W := W) I₂ chalLen) (M.sampMacro s) ≤ sL₁ s)
    (hSW : ∀ s, compOpW f8W (M.sampMacro s) = 0) (hSLit : ∀ s, compLitW (M.sampMacro s) = 0)
    (hQL : ∀ g, liftCompLen (withAtomicSmp I₂) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (f8Tbl (W := W)) (ptStbl ℓ Pt W I₂) f8OpL 75 (f8WithChalLen (W := W) I₂ chalLen) (M.queryMacro g) ≤ qL g)
    (hQW : ∀ g, compOpW f8W (M.queryMacro g) = 0) (hQLit : ∀ g, compLitW (M.queryMacro g) = 0)
    (hQFSp : qFree (f8Tbl (W := W)) A.splitIn = true) (hQFAIn : qFree (f8Tbl (W := W)) A.adaptAIn = true)
    (hQFAQ : qFree (f8Tbl (W := W)) A.adaptQ = true) (hQFAR : qFree (f8Tbl (W := W)) A.adaptR = true)
    (hQFAO : qFree (f8Tbl (W := W)) A.adaptAOut = true) (hQFO : qFree (f8Tbl (W := W)) A.adaptOut = true)
    (hAdapL : tightExprLen f8OpL A.splitIn + tightExprLen f8OpL A.adaptAIn + tightExprLen f8OpL A.adaptQ +
      tightExprLen f8OpL A.adaptR + tightExprLen f8OpL A.adaptAOut + tightExprLen f8OpL A.adaptOut + 460 ≤ cAdd)
    (hAdapW : exprOpW f8OpW A.splitIn + exprOpW f8OpW A.adaptAIn + exprOpW f8OpW A.adaptQ +
      exprOpW f8OpW A.adaptR + exprOpW f8OpW A.adaptAOut + exprOpW f8OpW A.adaptOut ≤ 15000)
    (hAdapLit : exprLitW A.splitIn = 0 ∧ exprLitW A.adaptAIn = 0 ∧ exprLitW A.adaptQ = 0 ∧
      exprLitW A.adaptR = 0 ∧ exprLitW A.adaptAOut = 0 ∧ exprLitW A.adaptOut = 0) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed R_stat)
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I₂ RS
    (sessLiftSum(W, I₂, chalLen, RS) ≤
      qfCompLen smQOp smTOpL smMOpL sL₁ qL R₀.init + qfCompLen smQOp smTOpL smMOpL sL₁ qL R₀.handle +
        qfCompLen smQOp smTOpL smMOpL sL₁ qL R₀.finish + cAdd) ∧
    (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle + compOpW (sessOpWTight ℓ) RS.finish ≤
      compOpW smOpW R₀.init + compOpW smOpW R₀.handle + compOpW smOpW R₀.finish + 15000) ∧
    (compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤
      3 * (compLitW R₀.init + compLitW R₀.handle + compLitW R₀.finish)) := by
  intro RS RL
  have hQFL := fun {Γ t} c => liftCompLen_compilePureAuxComp_le_qf M (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (f8Tbl (W := W)) (ptStbl ℓ Pt W I₂) f8OpL 75 (f8WithChalLen (W := W) I₂ chalLen) smQOp smTOpL smMOpL sL₁ qL hOpQ hOpT hOpL hSL hQL (Γ := Γ) (t := t) c
  have hQFW := fun {Γ t} c => compOpW_compilePureAuxComp_le M f8OpW smOpW hOpW hSW hQW (Γ := Γ) (t := t) c
  have hQFLit := fun {Γ t} c => compLitW_compilePureAuxComp_le M hOpLit hSLit hQLit (Γ := Γ) (t := t) c
  have := hQFL R₀.init; have := hQFL R₀.handle; have := hQFL R₀.finish
  have := hQFW R₀.init; have := hQFW R₀.handle; have := hQFW R₀.finish
  have := hQFLit R₀.init; have := hQFLit R₀.handle; have := hQFLit R₀.finish
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [RS, fig8ToSessOps, dynFig8SingleRed, mkInitOnlyDynRed, inlOpsRed]
    rw [liftCompLen_fig8ToSessOps (W := W) (K := K) (decT := decT) I₂ chalLen,
      liftCompLen_fig8ToSessOps (W := W) (K := K) (decT := decT) I₂ chalLen,
      liftCompLen_fig8ToSessOps (W := W) (K := K) (decT := decT) I₂ chalLen]
    have hD := liftCompLen_dynPureAuxInit_le (withAtomicSmp I₂) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (f8Tbl (W := W)) (ptStbl ℓ Pt W I₂) f8OpL 75 (f8WithChalLen (W := W) I₂ chalLen) R_stat.init
    rw [hRstat] at hD ⊢
    dsimp only [compilePureAuxRed, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1, callAdaptR, liftCompLen] at hD ⊢
    rw [liftCompLen_renameM] at hD; rw [liftCompLen_renameM, liftCompLen_renameM]
    rw [liftExprLen_of_qFree _ _ _ A.splitIn hQFSp] at hD
    simp only [liftExprLen, qFree, qFree_renameM, hQFAIn, hQFAQ, hQFAR, hQFAO, hQFO, Bool.and_self, tightExprLen, ↓reduceIte, tightExprLen_renameM] at hD ⊢; omega
  · dsimp only [RS, fig8ToSessOps, dynFig8SingleRed, mkInitOnlyDynRed, inlOpsRed]; simp only [compOpW_inlOpsC]
    have hopW : (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) = f8W := funext fun o => by rcases o with (p | (_ | _)) | _ <;> rfl
    rw [hopW]
    have hD : compOpW f8W (dynPureAuxInit R_stat.init) ≤ compOpW f8W R_stat.init := by
      rw [compOpW_eq_ast, compOpW_eq_ast]; exact (astCompM_dynPureAuxInit_le (opWSpec _ _) R_stat.init).trans (by dsimp only [opWSpec]; omega)
    rw [hRstat] at hD ⊢
    dsimp only [compilePureAuxRed, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1, callAdaptR, compOpW, exprOpW] at hD ⊢
    simp only [compOpW_renameM, exprOpW_renameM] at hD ⊢; omega
  · refine (dynFig8SingleRed_litW_le (K := K) (decT := decT) (W := W) (I := I₂) R_stat).trans ?_
    rw [hRstat]; dsimp only [compilePureAuxRed, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1, callAdaptR, compLitW, exprLitW]
    simp only [compLitW_renameM', exprLitW_renameM]; omega

local macro "prove_sm_tight" ℓ:ident Pt:ident C:ident K:ident Dh:ident encPt:ident encT:ident
    decT:ident lam:ident hℓ:ident idOf:ident R0:ident "," W:term "," I2:term "," bund:ident ","
    sampFn:ident "," adap:ident "," compFn:ident "," chalL:ident "," qL:ident "," cAdd:num : tactic =>
  `(tactic| (
    intro R_stat RS RL
    obtain ⟨⟨hQFSp, hTSp, hTAQ, hTAR, hTAQDF, hTARDF⟩, _,
      ⟨hWSp, _, hWAQ, hWAR, hWAQDF, hWARDF, hLitSp, hLitAQ, hLitAR, hLitAQDF, hLitARDF⟩⟩ :=
      fig8Adapters_all_bounds (ℓ := $ℓ) (Pt := $Pt) (W := $W) (C := $C) (Dh := $Dh)
        (encPt := $encPt) (encT := $encT) (lam := $lam) $idOf
    have hOp := fun o => smOpMacro_caps (ℓ := $ℓ) (Pt := $Pt) (W := $W) (C := $C) (Dh := $Dh)
      (encPt := $encPt) (encT := $encT) (lam := $lam) $hℓ o
    exact dynFig8SingleRed_compileSmCore_tight (W := $W) (I₂ := $I2) (K := $K) (decT := $decT)
      $R0 R_stat ($bund $ℓ $Pt $C $Dh $encPt $encT $lam) ($adap $ℓ $Pt $C $Dh $encPt $encT $idOf $lam)
      (by dsimp only [R_stat, $compFn:ident, guardRed]; simp only [$hℓ:ident, ↓reduceIte])
      $chalL smSampL $qL $cAdd (fun o => (hOp o).1) (fun o => (hOp o).2.1) (fun o => (hOp o).2.2.1)
      (fun o => (hOp o).2.2.2.1) (fun o => (hOp o).2.2.2.2)
      (fun s => by cases s <;> (dsimp only [$bund:ident, $sampFn:ident, liftCompLen, liftExprLen,
        ptStbl, Option.isSome, qFree, tightExprLen, smSampL]; simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; omega))
      (fun s => by cases s <;> rfl) (fun s => by cases s <;> rfl)
      (fun g => by cases g <;> (dsimp only [$bund:ident, liftCompLen, liftExprLen, qFree,
        tightExprLen, f8WithChalLen, $chalL:ident, $qL:ident]; simp only [↓reduceIte]; omega))
      (fun g => by cases g <;> rfl) (fun g => by cases g <;> rfl)
      hQFSp rfl rfl rfl rfl rfl (by dsimp only [$adap:ident, tightExprLen]; omega)
      (by dsimp only [$adap:ident, exprOpW]; omega)
      ⟨hLitSp, rfl, by first | exact hLitAQ | exact hLitAQDF, by first | exact hLitAR | exact hLitARDF, rfl, rfl⟩))

theorem dynFig8SingleRed_compileSmAtomic_tight [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (idOf : Party → IdentityKey) (R₀) :
    let R_stat := compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R₀
    let RS := fig8ToSessOps K decT (dynFig8SingleRed R_stat)
    let RL := liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) RS
    (sessLiftSum(Fig8G Pt ℓ, fig8SmIface ℓ Pt, f8ChalTagLen, RS) ≤
      qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R₀.init +
        qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R₀.handle +
        qfCompLen smQOp smTOpL smMOpL smSampL smQueryL R₀.finish + 3600) ∧
    (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤
      compOpW smOpW R₀.init + compOpW smOpW R₀.handle + compOpW smOpW R₀.finish + 15000) ∧
    (compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤
      3 * (compLitW R₀.init + compLitW R₀.handle + compLitW R₀.finish)) := by
  prove_sm_tight ℓ Pt C K Dh encPt encT decT lam hℓ idOf R₀, Fig8G Pt ℓ, fig8SmIface ℓ Pt,
    smPureAuxBundle, smSampMacro, smToFig8Adapters, compileSmAtomic, f8ChalTagLen, smQueryL, 3600

theorem dynFig8SingleRed_compileSmDFAtomic_tight [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (idOf : Party → IdentityKey) (R₀) :
    let R_stat := compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R₀
    let RS := fig8ToSessOps K decT (dynFig8SingleRed R_stat)
    let RL := liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) RS
    (sessLiftSum(Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt, dfChalTagLen, RS) ≤
      qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R₀.init +
        qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R₀.handle +
        qfCompLen smQOp smTOpL smMOpL smSampL smDFQueryL R₀.finish + 4800) ∧
    (compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤
      compOpW smOpW R₀.init + compOpW smOpW R₀.handle + compOpW smOpW R₀.finish + 15000) ∧
    (compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤
      3 * (compLitW R₀.init + compLitW R₀.handle + compLitW R₀.finish)) := by
  prove_sm_tight ℓ Pt C K Dh encPt encT decT lam hℓ idOf R₀, Fig8DFG Pt ℓ, fig8SmIfaceDF ℓ Pt,
    smDFPureAuxBundle, smDFSampMacro, smDFToFig8Adapters, compileSmDFAtomic, dfChalTagLen, smDFQueryL, 4800

@[expose] def ckaOpL : CKAOp → ℕ
  | .ckaInitA => 1200 | .ckaInitB => 40 | .ckaSend => 2600 | .ckaReceive => 1300
  | .prngInit => 20 | .prngUp => 1400 | .fsInitSender => 100 | .fsInitReceiver => 150
  | .fsSend => 9500 | .fsReceive _ => 21000 | .eqT => 600 | .eqI => 600
  | .eqM => 2000 | .eqE => 1300 | .lamI => 600 | .defaultE => 500

@[expose] def ckaOpW : CKAOp → ℕ
  | .fsSend => 29000 | .fsReceive _ => 60000 | .eqM => 500 | .eqE => 300 | .defaultE => 10500 | _ => 0

@[expose] def ckaSampL : CKASamp → ℕ | .i => 230 | _ => 105

@[expose] def ckaQOp : CKAOp → Bool
  | .ckaInitB | .prngInit | .fsInitSender | .fsInitReceiver | .eqM | .eqE | .defaultE => true | _ => false

@[expose] def ckaTOpL : CKAOp → ℕ
  | .ckaInitB => 30 | .prngInit => 16 | .fsInitSender => 40 | .fsInitReceiver => 70
  | .eqM => 1150 | .eqE => 700 | .defaultE => 400 | o => ckaOpL o

@[expose] def ckaVarC : CKAOp → ℕ
  | .ckaSend => 9 | .ckaReceive => 5 | .fsSend => 50 | .fsReceive _ => 130
  | .eqM => 20 | .eqE => 8 | .lamI | .defaultE => 0 | _ => 1

theorem ckaTOpL_le_ckaOpL6 (o : CKAOp) : ckaTOpL o ≤ ckaOpL o + 6 := by
  cases o <;> dsimp only [ckaTOpL, ckaOpL] <;> omega

@[expose, reducible] def ckaCW [SampleableType Pt] {idOf : Party → IdentityKey} {B0 : ℕ}
    {ι : Type} {T : OracleSpec ι} {I : Iface _ T} {Γ : List (Ty _)} {t : Ty _}
    (sL : I.smp.Samp → ℕ) (qL : I.Tag → ℕ)
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) I Γ t) : ℕ :=
  cWeight ckaOpL ckaOpW sL qL c

private theorem ckaOpMacro_macroLen (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    macroExprLen fig8SharpOpMacroLDyn (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) + 6 ≤ ckaOpL o := by
  have h1 : sessSymTagLenSharp (.hmacSha256Op 1) = 500 := rfl
  have ⟨⟨hae, _, _⟩, ⟨had, _, _⟩⟩ := aeadEncDec_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hu := fun {Γ} => (unitsPow_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (Γ := Γ) 15).1
  cases o with
  | defaultE | eqE =>
    dsimp only [ckaOpMacro, defaultEExpr, eqEExpr, lctEqBody, opPure, macroExprLen,
      fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn, pureOpLenTight, isCompMFTbl0Op, ckaOpL]
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | eqM =>
    dsimp only [ckaOpMacro, eqMExpr, optBytesEqExpr, opPure, macroExprLen]; rw [macroExprLen_renameM]
    dsimp only [macroExprLen, fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn, pureOpLenTight, isCompMFTbl0Op, ckaOpL]
    simp only [↓reduceIte]; omega
  | fsSend =>
    dsimp only [ckaOpMacro, fsSendExpr, chainGenExpr, appAux, opSym, opPure, macroExprLen]
    rw [macroExprLen_renameM]
    dsimp only [fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn, pureOpLenTight, isCompMFTbl0Op, ckaOpL]
    rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | fsReceive _ =>
    dsimp only [ckaOpMacro, fsRecvExpr, lPubOfExpr, chainGenExpr, appAux, opSym, opPure, macroExprLen]
    rw [macroExprLen_renameM, hu]
    dsimp only [fig8SharpOpMacroLDyn, sharpPureOpMacroLDyn, pureOpLenTight, isCompMFTbl0Op, ckaOpL]
    rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | _ =>
    dsimp only [ckaOpMacro, ckaInitAExpr, ckaInitBExpr, prngInitExpr, fsInitSendExpr, fsInitRecvExpr,
      ckaSendExpr, ckaRecvExpr, prngUpExpr, eqPtExpr, lamIExpr, opGrp, macroExprLen,
      fig8SharpOpMacroLDyn, sessGrpTagLenSharp, ckaOpL]; omega

private theorem ckaOpMacro_opW_sharp (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    exprOpW fig8SharpOpWCap (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) ≤ ckaOpW o := by
  have hb32 : sharpPureOpWCap (.bytesLit 32 []) = 6922 := rfl
  have hb8 : sharpPureOpWCap (.bytesLit 8 (List.replicate 8 0#8)) = 6922 := rfl
  have hb1 : sharpPureOpWCap (.bytesLit 1 [CryptoGames.Ratchet.chainKeySeed]) = 6922 := rfl
  have hb2 : sharpPureOpWCap (.bytesLit 1 [CryptoGames.Ratchet.messageKeySeed]) = 6922 := rfl
  have ⟨⟨_, hae, _⟩, ⟨_, had, _⟩⟩ := aeadEncDec_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hu := fun {Γ} => (unitsPow_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (Γ := Γ) 15).2.1
  cases o with
  | defaultE =>
    dsimp only [ckaOpMacro, defaultEExpr, opPure, exprOpW, fig8SharpOpWCap]; rw [hb32]
    dsimp only [sharpPureOpWCap, pureOpWTight, ckaOpW]; omega
  | eqM =>
    dsimp only [ckaOpMacro, eqMExpr, optBytesEqExpr, opPure, exprOpW]; rw [exprOpW_renameM]
    dsimp only [exprOpW, fig8SharpOpWCap, sharpPureOpWCap, pureOpWTight, ckaOpW]; omega
  | eqE =>
    dsimp only [ckaOpMacro, eqEExpr, lctEqBody, opPure, exprOpW, fig8SharpOpWCap, sharpPureOpWCap, pureOpWTight, ckaOpW]; omega
  | fsSend =>
    dsimp only [ckaOpMacro, fsSendExpr, chainGenExpr, appAux, opSym, opPure, exprOpW]
    rw [exprOpW_renameM]; dsimp only [fig8SharpOpWCap, ckaOpW]; rw [hb1, hb2]; omega
  | fsReceive _ =>
    dsimp only [ckaOpMacro, fsRecvExpr, lPubOfExpr, chainGenExpr, appAux, opSym, opPure, exprOpW]
    rw [exprOpW_renameM, hu]; dsimp only [fig8SharpOpWCap]; rw [hb8, hb1, hb2]
    dsimp only [sharpPureOpWCap, pureOpWTight, ckaOpW]; omega
  | _ =>
    dsimp only [ckaOpMacro, ckaInitAExpr, ckaInitBExpr, ckaSendExpr, ckaRecvExpr, prngInitExpr,
      prngUpExpr, fsInitSendExpr, fsInitRecvExpr, eqPtExpr, lamIExpr, opGrp, exprOpW, fig8SharpOpWCap, ckaOpW]; omega

theorem ckaOpMacro_qFree {ιW : Type} {W : OracleSpec ιW} (idOf : Party → IdentityKey) (B0 : ℕ)
    (o : CKAOp) (hq : ckaQOp o = true) :
    qFree (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := W) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) = true := by
  cases o with
  | ckaInitB | prngInit | fsInitSender | fsInitReceiver | defaultE | eqE => rfl
  | eqM => dsimp only [ckaOpMacro, eqMExpr, optBytesEqExpr, opPure, qFree]; rw [qFree_renameM]; rfl
  | _ => exact nomatch hq

theorem ckaOpMacro_tightLen (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) (hq : ckaQOp o = true) :
    tightExprLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) + 6 ≤ ckaTOpL o := by
  cases o with
  | ckaInitB | prngInit | fsInitSender | fsInitReceiver =>
    dsimp only [ckaOpMacro, ckaInitBExpr, prngInitExpr, fsInitSendExpr, fsInitRecvExpr, tightExprLen, ckaTOpL]; omega
  | defaultE | eqE =>
    dsimp only [ckaOpMacro, defaultEExpr, eqEExpr, lctEqBody, opPure, tightExprLen, f8OpL,
      pureOpLenTight, isCompMFTbl0Op, ckaTOpL]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | eqM =>
    dsimp only [ckaOpMacro, eqMExpr, optBytesEqExpr, opPure, tightExprLen]; rw [tightExprLen_renameM]
    dsimp only [tightExprLen, f8OpL, pureOpLenTight, isCompMFTbl0Op, ckaTOpL]; simp only [↓reduceIte]; omega
  | _ => exact nomatch hq

theorem ckaOpMacro_liftLen {ιW : Type} {W : OracleSpec ιW} (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    liftExprLen (f8Tbl (W := W)) f8OpL (f8OpQL (W := W))
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) ≤ ckaOpL o :=
  (liftExprLen_fig8_le_macro (W := W) _).trans
    (Nat.le_of_succ_le (Nat.le_trans (Nat.le_add_right _ 5) (ckaOpMacro_macroLen idOf B0 o)))

theorem ckaOpMacro_opW (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) ≤ ckaOpW o :=
  (exprOpW_mono (fun o' => by
    rcases o' with (p | (⟨⟩ | _)) | _
    · exact pureOpWTight_le_sharp hℓ p
    all_goals (dsimp only [f8OpW, fig8SharpOpWCap]; exact Nat.zero_le _)) _).trans
    (ckaOpMacro_opW_sharp idOf B0 o)

theorem ckaOpMacro_varCount (idOf : Party → IdentityKey) (B0 : ℕ) (o : CKAOp) :
    exprVarCount (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) ≤ ckaVarC o := by
  have ⟨⟨_, _, hae⟩, ⟨_, _, had⟩⟩ := aeadEncDec_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  have hu := fun {Γ} => (unitsPow_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (Γ := Γ) 15).2.2
  cases o with
  | eqM =>
    dsimp only [ckaOpMacro, eqMExpr, optBytesEqExpr, opPure, exprVarCount]; rw [exprVarCount_renameM]
    dsimp only [exprVarCount, ckaVarC]; omega
  | fsSend =>
    dsimp only [ckaOpMacro, fsSendExpr, chainGenExpr, appAux, opSym, opPure, exprVarCount, ckaVarC]
    rw [exprVarCount_renameM]; omega
  | fsReceive _ =>
    dsimp only [ckaOpMacro, fsRecvExpr, lPubOfExpr, chainGenExpr, appAux, opSym, opPure, exprVarCount, ckaVarC]
    rw [exprVarCount_renameM, hu]; omega
  | _ =>
    dsimp only [ckaOpMacro, ckaInitAExpr, ckaInitBExpr, ckaSendExpr, ckaRecvExpr, prngInitExpr,
      prngUpExpr, fsInitSendExpr, fsInitRecvExpr, eqPtExpr, eqEExpr, lctEqBody, lamIExpr,
      defaultEExpr, opGrp, opPure, exprVarCount, ckaVarC]; omega

local notation "sessCWSum(" W ", " I ", " chal ", " RS ")" =>
  434 * sessLiftSum(W, I, chal, RS) +
    (compOpW (sessOpWTight ℓ) (CostedReduction.init RS) +
      compOpW (sessOpWTight ℓ) (CostedReduction.handle RS) +
      compOpW (sessOpWTight ℓ) (CostedReduction.finish RS))

private theorem dynFig8SingleRed_compileCkaCore_cw_le [SampleableType Pt]
    {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ}
    {I₁ : Iface _ (unifSpec + W)} {I₂ : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {C₁ : GameCodec _ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (hℓ : ℓ < 10 ^ 6) (idOf : Party → IdentityKey) (B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) I₁ G C₁ .unit .unit .bool .bool)
    (R_stat : CostedReduction F8Ops (withAtomicSmp I₂) G C₂ .unit .unit .bool .bool)
    (M : PureAuxBundle _ (atomicSig ℓ Pt) (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      F8Ops I₁ (withAtomicSmp I₂) (.prod IdKey IdKey))
    (A : PureAuxAdapters M.fSort F8Ops C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (hRstat : R_stat = compilePureAuxRed M A R₀) (sL₁ : I₁.smp.Samp → ℕ)
    (hOpML : ∀ o, macroExprLen f8M (M.opMacro o) + 6 ≤ ckaOpL o)
    (hOpW : ∀ o, exprOpW f8WC (M.opMacro o) ≤ ckaOpW o)
    (hSL : ∀ s, macroCompLen f8M sharpSampM (fun _ => 1124) (M.sampMacro s) + 6 ≤ sL₁ s)
    (hSW : ∀ s, compOpW f8WC (M.sampMacro s) = 0)
    (hQL : ∀ g, macroCompLen f8M sharpSampM (fun _ => 1124) (M.queryMacro g) + 6 ≤ 1150)
    (hQW : ∀ g, compOpW f8WC (M.queryMacro g) = 0)
    (hAdapL : macroExprLen f8M A.splitIn + macroExprLen f8M A.adaptAIn + macroExprLen f8M A.adaptQ +
      macroExprLen f8M A.adaptR + macroExprLen f8M A.adaptAOut + macroExprLen f8M A.adaptOut ≤ 6200)
    (hAdapW : exprOpW f8WC A.splitIn + exprOpW f8WC A.adaptAIn + exprOpW f8WC A.adaptQ +
      exprOpW f8WC A.adaptR + exprOpW f8WC A.adaptAOut + exprOpW f8WC A.adaptOut ≤ 15000) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed R_stat)
    sessCWSum(W, I₂, (fun _ => 1100), RS) ≤
      ckaCW sL₁ (fun _ => 1150) R₀.init + ckaCW sL₁ (fun _ => 1150) R₀.handle +
        ckaCW sL₁ (fun _ => 1150) R₀.finish + 3100000 := by
  have h1 := dynFig8SingleRed_sessBase_fig8CW_le (K := K) (decT := decT) (W := W) hℓ
    I₂ (fun _ => 1100) (fun _ => 1124) (fun _ => le_rfl) R_stat
  dsimp only; rw [hRstat] at h1 ⊢
  have hComp := fun {Γ t} c => cWeight_compilePureAuxComp_le M f8M f8WC
    sharpSampM (fun _ => 1124) ckaOpL ckaOpW sL₁ (fun _ => 1150) hOpML hOpW hSL hSW hQL hQW
    (Γ := Γ) (t := t) c
  have hI := hComp R₀.init; have hH := hComp R₀.handle; have hF := hComp R₀.finish
  refine h1.trans ?_
  dsimp only [compilePureAuxRed, fig8CW, ckaCW, cWeight, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1,
    callAdaptR, macroCompLen, macroExprLen, compOpW, exprOpW] at hI hH hF ⊢
  simp only [macroCompLen_renameM, macroExprLen_renameM, compOpW_renameM, exprOpW_renameM]; omega

local macro "prove_cka_cw" ℓ:ident Pt:ident C:ident K:ident Dh:ident encPt:ident encT:ident
    decT:ident lam:ident hℓ:ident "," idOf:term "," B0:term "," R0:term ","
    compFn:ident "," bund:ident "," sampFn:ident "," adap:ident "," qF:ident "," rF:ident : tactic =>
  `(tactic| (
    obtain ⟨_, ⟨hMSp, hMAQ, hMAR, hMAQDF, hMARDF⟩, ⟨_, hWSp, _⟩⟩ :=
      fig8Adapters_all_bounds (ℓ := $ℓ) (Pt := $Pt) (W := CkaG $Pt) (C := $C) (Dh := $Dh)
        (encPt := $encPt) (encT := $encT) (lam := $lam) $idOf
    exact dynFig8SingleRed_compileCkaCore_cw_le (K := $K) (decT := $decT) $hℓ $idOf $B0 $R0 _
      ($bund $ℓ $Pt $C $Dh $encPt $encT $idOf $lam $B0 ($ᵗ (BitVec 256)))
      ($adap $ℓ $Pt $C $Dh $encPt $encT $idOf $lam)
      (by dsimp only [$compFn:ident, guardRed]; simp only [$hℓ:ident, ↓reduceIte])
      ckaSampL (ckaOpMacro_macroLen $idOf $B0) (ckaOpMacro_opW_sharp $idOf $B0)
      (fun s => by cases s <;> (dsimp only [$bund:ident, $sampFn:ident, macroCompLen, macroExprLen, sharpSampM, ckaSampL]; omega))
      (fun s => by cases s <;> rfl)
      (fun g => by cases g <;> (dsimp only [$bund:ident, macroCompLen, macroExprLen]; omega))
      (fun g => by cases g <;> rfl)
      (by dsimp only [$adap:ident, macroExprLen]; omega)
      (by dsimp only [$adap:ident, $qF:ident, $rF:ident, exprOpW]; omega)))

theorem dynFig8SingleRed_compileCkaAtomic_cw_le [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (idOf : Party → IdentityKey) (B0 : ℕ) (R₀) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (compileCkaAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀))
    sessCWSum(CkaG Pt, ckaTargetIface ℓ Pt, (fun _ => 1100), RS) ≤
      ckaCW ckaSampL (fun _ => 1150) R₀.init + ckaCW ckaSampL (fun _ => 1150) R₀.handle +
        ckaCW ckaSampL (fun _ => 1150) R₀.finish + 3100000 := by
  prove_cka_cw ℓ Pt C K Dh encPt encT decT lam hℓ, idOf, B0, R₀,
    compileCkaAtomic, ckaPureAuxBundle, ckaSampMacro, ckaToFig8Adapters, fig8AdaptQ, fig8AdaptR

theorem dynFig8SingleRed_compileCkaDFAtomic_cw_le [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (idOf : Party → IdentityKey) (B0 : ℕ) (R₀) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀))
    sessCWSum(CkaG Pt, ckaTargetIface ℓ Pt, (fun _ => 1100), RS) ≤
      ckaCW ckaSampL (fun _ => 1150) R₀.init + ckaCW ckaSampL (fun _ => 1150) R₀.handle +
        ckaCW ckaSampL (fun _ => 1150) R₀.finish + 3100000 := by
  prove_cka_cw ℓ Pt C K Dh encPt encT decT lam hℓ, idOf, B0, R₀,
    compileCkaDFAtomic, ckaPureAuxBundle, ckaSampMacro, ckaDFToFig8Adapters, fig8AdaptQDF, fig8AdaptRDF

theorem dynFig8SingleRed_compilePrngAtomic_cw_le [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (idOf : Party → IdentityKey) (B0 : ℕ) (R₀) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (compilePrngAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀))
    sessCWSum(PrngG Pt, prngTargetIface ℓ Pt, (fun _ => 1100), RS) ≤
      ckaCW ckaSampL (fun _ => 1150) R₀.init + ckaCW ckaSampL (fun _ => 1150) R₀.handle +
        ckaCW ckaSampL (fun _ => 1150) R₀.finish + 3100000 := by
  prove_cka_cw ℓ Pt C K Dh encPt encT decT lam hℓ, idOf, B0, R₀,
    compilePrngAtomic, prngPureAuxBundle, prngSampMacro, ckaToFig8Adapters, fig8AdaptQ, fig8AdaptR

theorem dynFig8SingleRed_compilePrngDFAtomic_cw_le [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (idOf : Party → IdentityKey) (B0 : ℕ) (R₀) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀))
    sessCWSum(PrngG Pt, prngTargetIface ℓ Pt, (fun _ => 1100), RS) ≤
      ckaCW ckaSampL (fun _ => 1150) R₀.init + ckaCW ckaSampL (fun _ => 1150) R₀.handle +
        ckaCW ckaSampL (fun _ => 1150) R₀.finish + 3100000 := by
  prove_cka_cw ℓ Pt C K Dh encPt encT decT lam hℓ, idOf, B0, R₀,
    compilePrngDFAtomic, prngPureAuxBundle, prngSampMacro, ckaDFToFig8Adapters, fig8AdaptQDF, fig8AdaptRDF

theorem dynFig8SingleRed_compileFsAtomic_cw_le [SampleableType Pt] (hℓ : ℓ < 10 ^ 6)
    (idOf : Party → IdentityKey) (B0 : ℕ) (R₀) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R₀))
    sessCWSum(FsG Pt ℓ, fsaeadHeaderIface ℓ Pt, (fun _ => 1100), RS) ≤
      ckaCW ckaSampL (fun _ => 1150) R₀.init + ckaCW ckaSampL (fun _ => 1150) R₀.handle +
        ckaCW ckaSampL (fun _ => 1150) R₀.finish + 3100000 := by
  prove_cka_cw ℓ Pt C K Dh encPt encT decT lam hℓ, idOf, B0, R₀,
    compileFsAtomic, fsPureAuxBundle, fsSampMacro, ckaToFig8Adapters, fig8AdaptQ, fig8AdaptR

theorem dynFig8SingleRed_dummyFig8SmRed_cw_le [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (hℓ : ℓ < 10 ^ 6) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (chalLen : I.Tag → ℕ) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (dummyFig8SmRed (Pt := Pt) ℓ C Dh encPt encT lam (withAtomicSmp I)))
    sessCWSum(W, I, chalLen, RS) ≤ 200000 := by
  refine (dynFig8SingleRed_sessBase_fig8CW_le (K := K) (decT := decT) (W := W) hℓ I chalLen
    (fun g => chalLen g + 24) (fun _ => le_rfl) _).trans ?_
  dsimp only [dummyFig8SmRed, fig8CW, cWeight, macroCompLen, macroExprLen, compOpW, exprOpW]; omega

theorem dynFig8SingleRed_dummyFig8SmDFRed_cw_le [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (hℓ : ℓ < 10 ^ 6) (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (chalLen : I.Tag → ℕ) :
    let RS := fig8ToSessOps K decT (dynFig8SingleRed (dummyFig8SmDFRed (Pt := Pt) ℓ C Dh encPt encT lam (withAtomicSmp I)))
    sessCWSum(W, I, chalLen, RS) ≤ 200000 := by
  refine (dynFig8SingleRed_sessBase_fig8CW_le (K := K) (decT := decT) (W := W) hℓ I chalLen
    (fun g => chalLen g + 24) (fun _ => le_rfl) _).trans ?_
  dsimp only [dummyFig8SmDFRed, fig8CW, cWeight, macroCompLen, macroExprLen, compOpW, exprOpW]; omega

end SmallHmacAndMacros

/-- Shared tactic macro discharging all 8 fields of `MultiFsSrcBoundsSharp` via `auto_ast`. -/
macro "close_multiFsSharp" : tactic =>
  `(tactic| (
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core.qfCompLen_eq_ast]
      auto_ast [Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core.ckaTOpL_le_ckaOpL6]
    · simp only [Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core.compOpW_eq_ast]; auto_ast
    · simp only [Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core.compQWeight_eq_ast]; auto_ast
    · simp only [Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core.compQWeight_eq_ast]; auto_ast
    · simp only [Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core.compVarOpQ_eq_ast]; auto_ast
    · simp only [Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core.compSmallCtrlNodes_eq_ast]; auto_ast
    · simp only [Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core.compSQWeight_eq_ast]; auto_ast
    · simp only [Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core.compLoopCtrlNodes_eq_ast]; auto_ast))

end Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import compileFsMulti{,DF}AtomicExt / dummyFsStage2AtomicProgExt appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core  -- proof-setup: allow-public-import cka* / qfCompLen / compSmallCtrlNodes / compLoopCtrlNodes appear in exported theorems
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWire
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceSharp
import Computational.Proofs.WordRAM.Session.TightAdviceWeight

/-!
# Tight Multi-FS Router Macro Bounds & Transfers (`TightAdviceRouterMacros`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Proves sharp `qFree`-aware length bounds, `compOpW` bounds, and small-HMAC `CompOps` bounds on
`routerQueryMacroExt` across all 6 `FSHdrTag`s, and exports unified tight/sharp transfers for
`compileFsMulti{,DF}AtomicExt`, `dummyFsStage2AtomicProgExt`, and `dummyFig8Sm{,DF}Red`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.FSAEAD.Thm5 (IndexedOtccaSpec)
open CryptoGames.FSAEAD.Thm5.Costed (callC challengeBody corruptSenderBody decIdxBody
  deliverBody encIdxBody genStepKcBody genUpToBody genUpToC hsTy initHSE injectBody
  prependNewSkippedBody receiveBody stTy transmitBody)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.OTCCA.Costed (otccaOps)
open CryptoGames.PRFPRNG (FSHdrTag prngSMCodec prngSMCodecDF)
open CryptoGames.PRG.Costed (prgOps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicBaseUnif AtomicPureOp B BV256 Comp CostedReduction Expr FSAEADTag
  GameCodec IdKey Iface OTCCATag Ops PlainT PtT Sig Ty U32 U64 Var atomicFig8Ops atomicFsOps
  atomicSessionOps atomicSig bits coinOnlyBaseIface derivedMsgKeysT fig8PubAdT fsRecvStT fsRrT
  fsSendStT fig8SmCodec fig8SmCodecDF fsaeadHeaderIface lctT lpubT slotAdT
  slotOtccaTargetIface wireSaltCtT wireSignalHdrT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros

open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy multiMacroBundle
  prgZeroMacroBundle slotSwMacroBundle swBaseTy)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1
  compilePureComp compilePureExpr)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec exprWkTop1
  idKeyLitExpr lHeaderExpr lPubOfExpr opPtEncPk opPure opSym pkLitExpr saltOfSlotAdExpr
  sampleIdealComp sampleMsgKeyComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux guardRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fig8Tbl fsTbl
  ptEncTbl sessTblL symTbl)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  callAdaptR compilePureAuxComp)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fig8AdaptQ fig8AdaptQDF fig8AdaptR
  fig8AdaptRDF)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp
  emptySaltSlotAtomExpr envFst2 envId1 envSwapFst2 exprWk1 fsMultiPureAuxBundle
  fsMultiSampMacro fsaeadMultiAtomicIface hybSessStTy initRouterStExpr liftEnvMk3 liftFsExpr
  mapRrWithPubExpr realCrStep routerStTy saltSlotStAtomTy slotCrStep slotSessStTy substExpr
  substNoQueryComp substQueryComp substQueryRed toFsTag)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmDFRed dummyFig8SmRed)
open Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables (WireOp)
open Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables (OtccaOp)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (astCompM astCompQF astExprM
  loopCtrlSpec macroLenSpec opWSpec qWeightSpec smallCtrlSpec sqWeightSpec tightLenSpec
  tightLenSpec_compLe_macroLenSpec varCountSpec)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM exprOps_renameM)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdOf dynExtOps dynIdKeyE
  dynPartyIdKeyE elimDynComp elimDynExpr elimDynRed liftStaticC liftStaticE pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (ckaDFToFig8AdaptersExt
  ckaToFig8AdaptersExt compileFsMultiAtomicExt compileFsMultiDFAtomicExt
  compilePureAuxRedLift dummyFsStage2AtomicProgExt ensureSessInitExt fig8SplitInExt
  hybOpMacroExt initHybSessStExprExt initRealSessCompExt initSlotSessCompExt liftBaseSampExt
  liftFsCoinCompExt liftFsExprExt liftFsSlotCompExt liftNoQuerySlotCompExt liftSlotHybStepExt
  liftStaticRed multiMacroBundleExt prgZeroMacroBundleExt realChStepExt realCsStepExt
  realDlStepExt realIjStepExt realTrStepExt routerQueryMacroExt runLazyPubSessExt
  slotChStepExt slotCsStepExt slotDlStepExt slotIjStepExt slotOtccaImplExt
  slotSwMacroBundleExt slotTrStepExt swOpMacroExt)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (compOps_compilePureAuxComp
  compOps_substQueryComp)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps inlOpsRed ptStbl
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmallHmacOpB)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core (addSpec astCompM_addSpec
  ckaOpL ckaOpMacro_liftLen ckaOpMacro_opW ckaOpMacro_qFree ckaOpMacro_tightLen ckaOpMacro_varCount
  ckaOpW ckaQOp ckaSampL ckaTOpL ckaVarC compLeafNodes compLeafNodes_compilePureAuxComp
  compLeafNodes_renameM compLoopCtrlNodes compLoopCtrlNodes_compilePureAuxComp
  compLoopCtrlNodes_eq_ast compLoopCtrlNodes_renameM compOpW_compilePureAuxComp_le compOpW_eq_ast
  compOps_of_opW_zero compQWeight_eq_ast compSQWeight_eq_ast compSmallCtrlNodes
  compSmallCtrlNodes_compilePureAuxComp compSmallCtrlNodes_eq_ast compSmallCtrlNodes_renameM
  compVarCount_eq_ast exprOpW_eq_ast exprOps_ckaOpMacro_smallHmac exprOps_of_opW_zero exprQFree
  exprQFree_renameM exprVarCount_eq_ast f8OpL f8OpQL f8OpW f8Tbl f8WithChalLen
  liftCompLen_compilePureAuxComp_le_qf liftCompLen_fig8ToSessOps liftCompLen_substQueryComp_sharp
  liftCompLen_substQueryComp_ultra liftExprLen_eq_ast liftOpCost qFree_eq_ast qfCompLen
  qfCompLen_eq_ast qfExprLen qfExprLen_renameM tightExprLen_eq_ast two_mul_compLeafNodes_le)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (compOpW_elimDynComp_le compOpW_inlOpsC
  compOpW_renameM dynOpLen dynOpW exprOpW_elimDynExpr_le exprOpW_mono exprOpW_renameM
  isCompMFTbl0Op liftCompLen liftExprLen liftExprLen_of_qFree pureOpLenTight pureOpWTight
  sessOpLenTight sessOpWTight tightExprLen tightExprLen_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (SmallEnvMap compOpW_substQueryComp_le
  compQWeight compSQWeight compVarCount compVarCount_compilePureAuxComp compVarCount_renameM
  dynOpQL dynOpQTbl dynTagQL exprVarCount exprVarCount_renameM liftCompLen_elimDynComp_le
  liftCompLen_mono liftCompLen_renameM liftExprLen_renameM qFree_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (sessBaseTagLenSharp
  sessSymTagLenSharp)

/-! ## §1. `PureMacroBundle` `qFree`-Aware Transfers & Ext-Lift Structural Lemmas -/

section PureMacroHelpers

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
  {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}

private theorem qFree_compilePureExpr {ι' : Type} {T' : OracleSpec ι'}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T') (qOp : O₁.Op → Bool)
    (hOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true) :
    ∀ {Γ t} (e : Expr O₁ Γ t),
      exprQFree qOp e = true → qFree tbl (compilePureExpr M e) = true := by
  intro _ _ e; induction e with
  | op o _ ih =>
    intro h; obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp h
    dsimp only [compilePureExpr, Expr.wkTop1, qFree]
    rw [qFree_renameM, hOp o ho, ih ha]; rfl
  | _ =>
    intro h; simp only [compilePureExpr, exprQFree, qFree, Bool.and_eq_true] at h ⊢
    try tauto

private theorem tightExprLen_compilePureExpr_le_of_qFree (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (opL : O₂.Op → ℕ) (qOp : O₁.Op → Bool) (tOpL : O₁.Op → ℕ)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o) :
    ∀ {Γ t} (e : Expr O₁ Γ t),
      exprQFree qOp e = true →
      tightExprLen opL (compilePureExpr M e) ≤ tightExprLen tOpL e := by
  intro _ _ e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; exact le_rfl
  | op o _ ih =>
    intro h; obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp h
    have := ih ha; have := htOp o ho
    dsimp only [compilePureExpr, Expr.wkTop1, tightExprLen]
    rw [tightExprLen_renameM]; omega
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    intro h; have := ih h; dsimp only [compilePureExpr, tightExprLen]; omega
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2 | pair _ _ i1 i2
  | cons _ _ i1 i2 | take _ _ i1 i2 | appendL _ _ _ i1 i2 | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2
  | mapB _ _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2 =>
    intro h; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have := i1 h1; have := i2 h2; dsimp only [compilePureExpr, tightExprLen]; omega
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3
  | foldrB _ _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 =>
    intro h; obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
    have := i1 h1; have := i2 h2; have := i3 h3
    dsimp only [compilePureExpr, tightExprLen]; omega

private theorem liftExprLen_compilePureExpr_le_qf {ι' : Type} {T' : OracleSpec ι'}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T') (opL : O₂.Op → ℕ)
    (qL_op : {o : O₂.Op // (tbl o).isSome = true} → ℕ)
    (qOp : O₁.Op → Bool) (tOpL mOpL : O₁.Op → ℕ)
    (hqOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o)
    (hmOp : ∀ o, liftExprLen tbl opL qL_op (M.opMacro o) ≤ mOpL o) :
    ∀ {Γ t} (e : Expr O₁ Γ t),
      liftExprLen tbl opL qL_op (compilePureExpr M e) ≤ qfExprLen qOp tOpL mOpL e := by
  intro _ _ e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a iha =>
    conv_rhs => unfold qfExprLen
    split_ifs with hq
    · rw [liftExprLen_of_qFree _ _ _ _ (qFree_compilePureExpr M tbl qOp hqOp (.op o a) hq)]
      exact tightExprLen_compilePureExpr_le_of_qFree M opL qOp tOpL htOp (.op o a) hq
    · have := hmOp o; dsimp only [compilePureExpr, Expr.wkTop1]
      rw [TightAdviceMacro.liftExprLen_letE, liftExprLen_renameM]; omega
  | _ =>
    conv_rhs => unfold qfExprLen
    split_ifs with hq
    · rw [liftExprLen_of_qFree _ _ _ _ (qFree_compilePureExpr M tbl qOp hqOp _ hq)]
      exact tightExprLen_compilePureExpr_le_of_qFree M opL qOp tOpL htOp _ hq
    · dsimp only [compilePureExpr]; conv_lhs => unfold liftExprLen
      split_ifs with h2
      · simp only [qFree, Bool.and_eq_true] at h2
        simp only [tightExprLen]; simp_all only [liftExprLen_of_qFree]; omega
      · dsimp only [mapTy]; omega

private theorem liftCompLen_compilePureComp_le_qf {ι' : Type} {T' : OracleSpec ι'}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (E : TEmbed T T') (tbl : OpQTbl O₂ T')
    (stbl : SampQTbl I₂ T') (opL : O₂.Op → ℕ) (sL : ℕ)
    (qL : (withOpQ I₂ E tbl stbl).Tag → ℕ)
    (qOp : O₁.Op → Bool) (tOpL mOpL : O₁.Op → ℕ) (sW : I₁.smp.Samp → ℕ) (qW : I₁.Tag → ℕ)
    (hqOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o)
    (hmOp : ∀ o, liftExprLen tbl opL (fun g => qL (.inl g)) (M.opMacro o) ≤ mOpL o)
    (hsW : ∀ s, liftCompLen I₂ E tbl stbl opL sL qL (M.sampMacro s) ≤ sW s)
    (hqW : ∀ g, liftCompLen I₂ E tbl stbl opL sL qL (M.queryMacro g) ≤ qW g) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      liftCompLen I₂ E tbl stbl opL sL qL (compilePureComp M c) ≤
        qfCompLen qOp tOpL mOpL sW qW c := by
  intro _ _ c
  have hE := fun {Γ' t'} (e : Expr O₁ Γ' t') =>
    liftExprLen_compilePureExpr_le_qf M tbl opL (fun g => qL (.inl g))
      qOp tOpL mOpL hqOp htOp hmOp e
  induction c with
  | ret e => exact hE e
  | bind _ _ _ _ => dsimp only [compilePureComp, liftCompLen, qfCompLen]; omega
  | sample s e =>
    have := hE e; have := hsW s
    dsimp only [compilePureComp, compWkTop1, liftCompLen, qfCompLen]
    rw [liftCompLen_renameM]; omega
  | query g e =>
    have := hE e; have := hqW g
    dsimp only [compilePureComp, compWkTop1, liftCompLen, qfCompLen]
    rw [liftCompLen_renameM]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _
  | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
    have := hE b; dsimp only [compilePureComp, liftCompLen, qfCompLen]
    cases hq : exprQFree qOp b with
    | true => rw [qFree_compilePureExpr M tbl qOp hqOp b hq]; simp only [↓reduceIte]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
    have := hE l; have := hE mk; dsimp only [compilePureComp, liftCompLen, qfCompLen]
    cases hql : exprQFree qOp l <;> cases hqm : exprQFree qOp mk
    · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]; split_ifs <;> omega
    · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
    · rw [qFree_compilePureExpr M tbl qOp hqOp l hql,
          qFree_compilePureExpr M tbl qOp hqOp mk hqm]
      simp only [Bool.and_self, ↓reduceIte]; omega

private theorem compQWeight_compilePureComp (M : PureMacroBundle O₁ O₂ I₁ I₂) (w : I₂.Tag → ℕ) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      compQWeight w (compilePureComp M c) =
        compSQWeight (fun s => compQWeight w (M.sampMacro s))
          (fun g => compQWeight w (M.queryMacro g)) c := by
  intro _ _ c; induction c <;> simp only [compilePureComp, compWkTop1, compQWeight, compSQWeight,
    TightAdviceMacro.compQWeight_renameM, Nat.zero_add, *]

private theorem compSmallCtrlNodes_compilePureComp (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      compSmallCtrlNodes (compilePureComp M c) =
        compSmallCtrlNodes c +
          compSQWeight (fun s => compSmallCtrlNodes (M.sampMacro s) + 1)
            (fun g => compSmallCtrlNodes (M.queryMacro g) + 1) c := by
  intro _ _ c; induction c <;> simp only [compilePureComp, compWkTop1, compSmallCtrlNodes,
    compSQWeight, compSmallCtrlNodes_renameM] <;> omega

private theorem compLoopCtrlNodes_compilePureComp (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      compLoopCtrlNodes (compilePureComp M c) =
        compLoopCtrlNodes c +
          compSQWeight (fun s => compLoopCtrlNodes (M.sampMacro s))
            (fun g => compLoopCtrlNodes (M.queryMacro g)) c := by
  intro _ _ c; induction c <;> simp only [compilePureComp, compWkTop1, compLoopCtrlNodes,
    compSQWeight, compLoopCtrlNodes_renameM] <;> omega

private theorem exprVarCount_compilePureExpr (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ t} (e : Expr O₁ Γ t),
      exprVarCount (compilePureExpr M e) =
        exprVarCount e + exprOpW (fun o => exprVarCount (M.opMacro o)) e := by
  intro _ _ e; induction e <;> simp only [compilePureExpr, Expr.wkTop1, exprVarCount,
    exprOpW, exprVarCount_renameM] <;> omega

private theorem compVarCount_compilePureComp (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      compVarCount (compilePureComp M c) =
        compVarCount c + compOpW (fun o => exprVarCount (M.opMacro o)) c +
          compSQWeight (fun s => compVarCount (M.sampMacro s))
            (fun g => compVarCount (M.queryMacro g)) c := by
  intro _ _ c; induction c <;> simp only [compilePureComp, compWkTop1, compVarCount, compOpW,
    compSQWeight, exprVarCount_compilePureExpr, compVarCount_renameM] <;> omega

private theorem compOpW_compilePureComp_le (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (opW₂ : O₂.Op → ℕ) (opW₁ : O₁.Op → ℕ) (sW : I₁.smp.Samp → ℕ) (qW : I₁.Tag → ℕ)
    (hOp : ∀ o, exprOpW opW₂ (M.opMacro o) ≤ opW₁ o)
    (hS : ∀ s, compOpW opW₂ (M.sampMacro s) ≤ sW s)
    (hQ : ∀ g, compOpW opW₂ (M.queryMacro g) ≤ qW g) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      compOpW opW₂ (compilePureComp M c) ≤ compOpW opW₁ c + compSQWeight sW qW c := by
  have hE : ∀ {Γ t} (e : Expr O₁ Γ t),
      exprOpW opW₂ (compilePureExpr M e) ≤ exprOpW opW₁ e := by
    intro _ _ e; induction e with
    | op o _ ih =>
      dsimp only [compilePureExpr, Expr.wkTop1, exprOpW]
      rw [exprOpW_renameM]; have := hOp o; omega
    | _ => dsimp only [compilePureExpr, exprOpW]; try omega
  intro _ _ c; induction c with
  | ret e => exact (hE e).trans (Nat.le_add_right _ _)
  | sample s e =>
    dsimp only [compilePureComp, compOpW, compSQWeight, compWkTop1]
    rw [compOpW_renameM]; have := hE e; have := hS s; omega
  | query g e =>
    dsimp only [compilePureComp, compOpW, compSQWeight, compWkTop1]
    rw [compOpW_renameM]; have := hE e; have := hQ g; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _
  | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
    have := hE b; dsimp only [compilePureComp, compOpW, compSQWeight]; omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
    have := hE l; have := hE mk; dsimp only [compilePureComp, compOpW, compSQWeight]; omega
  | bind _ _ _ _ => dsimp only [compilePureComp, compOpW, compSQWeight]; omega

private theorem compOps_compilePureComp (M : PureMacroBundle O₁ O₂ I₁ I₂) (P : O₂.Op → Prop)
    (hOp : ∀ o, ExprOps P (M.opMacro o)) (hS : ∀ s, CompOps P (M.sampMacro s))
    (hQ : ∀ g, CompOps P (M.queryMacro g)) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t), CompOps P (compilePureComp M c) := by
  have hE : ∀ {Γ t} (e : Expr O₁ Γ t), ExprOps P (compilePureExpr M e) := by
    intro _ _ e; induction e with
    | op o _ ih => exact ⟨ih, (exprOps_renameM _ _).2 (hOp o)⟩
    | _ => simp only [compilePureExpr, ExprOps]; try tauto
  intro _ _ c; induction c with
  | ret e => exact hE e
  | sample s e => exact ⟨hE e, (compOps_renameM _ _).2 (hS s)⟩
  | query g e => exact ⟨hE e, (compOps_renameM _ _).2 (hQ g)⟩
  | bind _ _ i1 i2 => exact ⟨i1, i2⟩
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 => exact ⟨hE b, i1, i2⟩
  | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 => exact ⟨hE e, i1⟩
  | consumeFirstM _ l _ mk i1 => exact ⟨hE l, i1, hE mk⟩
  | foldM _ l z _ i1 => exact ⟨hE l, hE z, i1⟩

end PureMacroHelpers

section GenericCompHelpers

private theorem compQWeight_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (w : I₂.Tag → ℕ) :
    ∀ {Γ t} (c : Comp O₁ I₁ Γ t),
      compQWeight w (compilePureAuxComp M c) =
        compSQWeight (fun s => compQWeight w (M.sampMacro s))
          (fun g => compQWeight w (M.queryMacro g)) c := by
  intro _ _ c; induction c <;> simp only [compilePureAuxComp, callMacroAux, compQWeight,
    compSQWeight, TightAdviceMacro.compQWeight_renameM, Nat.zero_add, *]

private theorem compSQWeight_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {s₁ s₂ : I.smp.Samp → ℕ} {q₁ q₂ : I.Tag → ℕ}
    (hs : ∀ s, s₁ s ≤ s₂ s) (hq : ∀ g, q₁ g ≤ q₂ g) :
    ∀ {Γ t} (c : Comp O I Γ t), compSQWeight s₁ q₁ c ≤ compSQWeight s₂ q₂ c := by
  intro _ _ c
  induction c <;> (dsimp only [compSQWeight]; first | exact le_rfl | exact hs _ | exact hq _ | omega)

private theorem compSQWeight_eq_qWeight {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {sW : I.smp.Samp → ℕ} {qW : I.Tag → ℕ} (hs : ∀ s, sW s = 0) :
    ∀ {Γ t} (c : Comp O I Γ t), compSQWeight sW qW c = compQWeight qW c := by
  intro _ _ c; induction c with
  | sample s _ => dsimp only [compSQWeight, compQWeight]; exact hs s
  | _ => simp only [compSQWeight, compQWeight, *]

private theorem compSQWeight_le_smallCtrl {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} : ∀ {Γ t} (c : Comp O I Γ t),
    compSQWeight (fun _ => 1) (fun _ => 1) c ≤ compSmallCtrlNodes c := by
  intro _ _ c; induction c <;> (dsimp only [compSQWeight, compSmallCtrlNodes]; omega)

private theorem qfExprLen_of_qFree_eq {S : Sig} {O : Ops S} (qOp : O.Op → Bool)
    (tOpL mOpL : O.Op → ℕ) {Γ t} (e : Expr O Γ t) (hq : exprQFree qOp e = true) :
    qfExprLen qOp tOpL mOpL e = tightExprLen tOpL e := by
  cases e <;> (unfold qfExprLen; simp only [hq, ↓reduceIte])

end GenericCompHelpers

local macro "ind_exprOps" e:ident "," h:ident "," o:ident "," ih:ident "=>" opT:tacticSeq : tactic =>
  `(tactic| (
    induction $e:ident with
    | var _ | unit | bool _ | nat _ | none | nil => trivial
    | op $o:ident _ $ih:ident => $opT
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
    | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih $h:ident
    | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2
    | pair _ _ i1 i2 | cons _ _ i1 i2 | take _ _ i1 i2 | appendL _ _ _ i1 i2 | findB _ _ _ i1 i2
    | anyB _ _ _ i1 i2 | mapB _ _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2 =>
      exact ⟨i1 (And.left $h:ident), i2 (And.right $h:ident)⟩
    | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3
    | foldrB _ _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 =>
      exact ⟨i1 (And.left $h:ident), i2 (And.left (And.right $h:ident)),
        i3 (And.right (And.right $h:ident))⟩))

local macro "ind_compOps" c:ident "," h:ident "," eLem:term ","
    s:ident "," e:ident "," g:ident "," sampT:tacticSeq "," qryT:tacticSeq : tactic =>
  `(tactic| (
    induction $c:ident with
    | ret e => exact $eLem e $h:ident
    | sample $s:ident $e:ident => $sampT
    | query $g:ident $e:ident => $qryT
    | bind _ _ i1 i2 => exact ⟨i1 (And.left $h:ident), i2 (And.right $h:ident)⟩
    | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 =>
      exact ⟨$eLem b (And.left $h:ident), i1 (And.left (And.right $h:ident)),
        i2 (And.right (And.right $h:ident))⟩
    | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 =>
      exact ⟨$eLem e (And.left $h:ident), i1 (And.right $h:ident)⟩
    | consumeFirstM _ l _ mk i1 =>
      exact ⟨$eLem l (And.left $h:ident), i1 (And.left (And.right $h:ident)),
        $eLem mk (And.right (And.right $h:ident))⟩
    | foldM _ l z _ i1 =>
      exact ⟨$eLem l (And.left $h:ident), $eLem z (And.left (And.right $h:ident)),
        i1 (And.right (And.right $h:ident))⟩))

section LiftStaticHelpers

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
  {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}

@[simp] private theorem exprOpW_liftStaticE (opW : (dynExtOps O).Op → ℕ) :
    ∀ {Γ t} (e : Expr O Γ t),
      exprOpW opW (liftStaticE e) = exprOpW (fun o => opW (.inl o)) e := by
  intro _ _ e; induction e <;> simp only [liftStaticE, exprOpW, *]

@[simp] private theorem exprVarCount_liftStaticE :
    ∀ {Γ t} (e : Expr O Γ t), exprVarCount (liftStaticE e) = exprVarCount e := by
  intro _ _ e; induction e <;> simp only [liftStaticE, exprVarCount, *]

@[simp] private theorem compVarCount_liftStaticC :
    ∀ {Γ t} (c : Comp O I Γ t), compVarCount (liftStaticC c) = compVarCount c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compVarCount, exprVarCount_liftStaticE, *]

private theorem compOpW_liftStaticC (opW : (dynExtOps O).Op → ℕ) :
    ∀ {Γ t} (c : Comp O I Γ t),
      compOpW opW (liftStaticC c) = compOpW (fun o => opW (.inl o)) c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compOpW, exprOpW_liftStaticE, *]

private theorem compQWeight_liftStaticC (w : I.Tag → ℕ) :
    ∀ {Γ t} (c : Comp O I Γ t), compQWeight w (liftStaticC c) = compQWeight w c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compQWeight, *]

private theorem compSmallCtrlNodes_liftStaticC :
    ∀ {Γ t} (c : Comp O I Γ t), compSmallCtrlNodes (liftStaticC c) = compSmallCtrlNodes c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compSmallCtrlNodes, *]

private theorem compLoopCtrlNodes_liftStaticC :
    ∀ {Γ t} (c : Comp O I Γ t), compLoopCtrlNodes (liftStaticC c) = compLoopCtrlNodes c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compLoopCtrlNodes, *]

private theorem compLeafNodes_liftStaticC :
    ∀ {Γ t} (c : Comp O I Γ t), compLeafNodes (liftStaticC c) = compLeafNodes c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compLeafNodes, *]

private theorem exprOps_liftStaticE {P : O.Op → Prop} {Q : (dynExtOps O).Op → Prop}
    (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ t} (e : Expr O Γ t), ExprOps P e → ExprOps Q (liftStaticE e) := by
  intro _ _ e h
  ind_exprOps e, h, o, ih => exact ⟨hPQ o h.1, ih h.2⟩

private theorem compOps_liftStaticC {P : O.Op → Prop} {Q : (dynExtOps O).Op → Prop}
    (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ t} (c : Comp O I Γ t), CompOps P c → CompOps Q (liftStaticC c) := by
  intro _ _ c h
  ind_compOps c, h, exprOps_liftStaticE hPQ, s, e, g,
    exact exprOps_liftStaticE hPQ e h, exact exprOps_liftStaticE hPQ e h

end LiftStaticHelpers

section ExtHelpers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {lam : Pt}

private def fsOpLenS : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpLenTight p
  | .inr _ => 0

private def fsQOp : (atomicFsOps ℓ Pt C encT).Op → Bool
  | .inl _ => true
  | .inr _ => false

private def fsMOpL : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpLenTight p + 6
  | .inr (.inl _) => 218
  | .inr (.inr o) => sessSymTagLenSharp o + 18

private def fsQOpExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → Bool
  | .inl o => fsQOp o
  | .inr _ => true

private def fsMOpLExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsMOpL o
  | .inr (.idKey _) => 27
  | .inr (.lIds66 _) => 342

private def fsOpWS (ℓ : ℕ) : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpWTight ℓ p
  | .inr _ => 0

private def fsOpWSExt (ℓ : ℕ) : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsOpWS ℓ o
  | .inr (.idKey _) => 0
  | .inr (.lIds66 _) => 332

omit [DecidableEq Pt] [Zero Pt] in
private theorem fsOpWSExt_eq_dynOpW :
    (fsOpWSExt (Pt := Pt) (C := C) (encT := encT) ℓ) =
      dynOpW (fsOpWS (Pt := Pt) (C := C) (encT := encT) ℓ) := by
  funext o; rcases o with o | (_ | _) <;> rfl

private def fsOpQLS {ι' : Type} {T' : OracleSpec ι'} {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (g : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) : ℕ :=
  match g.1 with
  | .inl _ => 1100
  | .inr (.inl _) => 200
  | .inr (.inr o) => sessSymTagLenSharp o

private def fsSmallHmacOp : (atomicFsOps ℓ Pt C encT).Op → Prop
  | .inr (.inr (.hmacSha256Op w)) => w.1 < 2 ^ 32
  | _ => True

private def fsSmallHmacOpExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → Prop
  | .inl o => fsSmallHmacOp o
  | .inr _ => True

private def fig8SmallHmacOpExt :
    (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)).Op → Prop
  | .inl o => fig8SmallHmacOpB o = true
  | .inr _ => True

omit [DecidableEq Pt] [Zero Pt] in
private theorem qFree_fsExt_eq {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ {Γ t} (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t),
      qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) e =
        exprQFree (fsQOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) e := by
  intro _ _ e; induction e with
  | op o _ ih =>
    dsimp only [qFree, exprQFree]; rw [ih]; rcases o with (p | (⟨⟩ | o)) | (_ | _) <;> rfl
  | _ => simp only [qFree, exprQFree, *]

omit [DecidableEq Pt] [Zero Pt] in
private theorem liftExprLen_fsExt_eq_qf {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') {Γ t}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
        (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) e =
      qfExprLen (fsQOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
        (dynOpLen fsOpLenS) fsMOpLExt e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    have hq := qFree_fsExt_eq pe a
    rcases o with (p | (⟨⟩ | o)) | (_ | _)
    · change (if (!false && qFree _ a) = true then tightExprLen _ a + pureOpLenTight p
        else liftExprLen _ _ _ a + pureOpLenTight p + 12) =
        (if (true && exprQFree _ a) = true then tightExprLen _ a + pureOpLenTight p
        else qfExprLen _ _ _ a + (pureOpLenTight p + 6) + 6)
      rw [hq, ih]; simp only [Bool.not_false]; split_ifs <;> omega
    · change (if (!true && qFree _ a) = true then _ else liftExprLen _ _ _ a + 200 + 24) =
        (if (false && exprQFree _ a) = true then _ else qfExprLen _ _ _ a + 218 + 6)
      rw [hq, ih]; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · change (if (!true && qFree _ a) = true then _
          else liftExprLen _ _ _ a + sessSymTagLenSharp o + 24) =
        (if (false && exprQFree _ a) = true then _
          else qfExprLen _ _ _ a + (sessSymTagLenSharp o + 18) + 6)
      rw [hq, ih]; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
    · change (if (!false && qFree _ a) = true then tightExprLen _ a + 21
        else liftExprLen _ _ _ a + 21 + 12) =
        (if (true && exprQFree _ a) = true then tightExprLen _ a + 21
        else qfExprLen _ _ _ a + 27 + 6)
      rw [hq, ih]; simp only [Bool.not_false]
    · change (if (!false && qFree _ a) = true then tightExprLen _ a + 336
        else liftExprLen _ _ _ a + 336 + 12) =
        (if (true && exprQFree _ a) = true then tightExprLen _ a + 336
        else qfExprLen _ _ _ a + 342 + 6)
      rw [hq, ih]; simp only [Bool.not_false]
  | _ => unfold liftExprLen qfExprLen; dsimp only; simp only [qFree_fsExt_eq pe, *]

omit [DecidableEq Pt] [Zero Pt] in
private theorem exprQFree_liftStaticE_fs :
    ∀ {Γ t} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      exprQFree (fsQOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (liftStaticE e) =
        exprQFree (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) e := by
  intro _ _ e; induction e <;> simp only [liftStaticE, exprQFree, fsQOpExt, *]

omit [DecidableEq Pt] [Zero Pt] in
private theorem tightExprLen_liftStaticE_fs :
    ∀ {Γ t} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      tightExprLen (dynOpLen fsOpLenS) (liftStaticE e) = tightExprLen fsOpLenS e := by
  intro _ _ e; induction e <;> simp only [liftStaticE, tightExprLen, dynOpLen, *]

omit [DecidableEq Pt] [Zero Pt] in
private theorem qfExprLen_liftStaticE_fs {Γ t} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    qfExprLen (fsQOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
        (dynOpLen fsOpLenS) fsMOpLExt (liftStaticE e) =
      qfExprLen (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) fsOpLenS fsMOpL e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    simp only [liftStaticE, qfExprLen, exprQFree, tightExprLen, exprQFree_liftStaticE_fs,
      tightExprLen_liftStaticE_fs, ih]
    rcases o with p | (⟨⟩ | o) <;>
      (dsimp only [fsQOpExt, fsQOp, dynOpLen, fsOpLenS, fsMOpLExt, fsMOpL]; split_ifs <;> rfl)
  | _ =>
    dsimp only [liftStaticE]; conv_lhs => unfold qfExprLen
    conv_rhs => unfold qfExprLen
    simp only [exprQFree, tightExprLen, exprQFree_liftStaticE_fs, tightExprLen_liftStaticE_fs, *]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

private theorem exprOps_liftFsExprExt {Γ t}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) (h : ExprOps fsSmallHmacOpExt e) :
    ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam)) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) := by
  ind_exprOps e, h, o, ih =>
    rcases o with (p | (⟨⟩ | s)) | (_ | _)
    · exact ⟨rfl, ih h.2⟩
    · exact ⟨rfl, ih h.2⟩
    · refine ⟨?_, ih h.2⟩
      cases s with | hmacSha256Op _ => exact decide_eq_true h.1 | _ => rfl
    · exact ⟨trivial, ih h.2⟩
    · exact ⟨trivial, ih h.2⟩

private theorem compOps_liftFsCoinCompExt [SampleableType Pt] {Γ t}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t)
    (h : CompOps fsSmallHmacOpExt c) :
    CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam)) (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c) := by
  ind_compOps c, h, exprOps_liftFsExprExt, s, e, g,
    (rcases s with _ | _ | b <;>
      first | exact exprOps_liftFsExprExt e h | (cases b <;> exact exprOps_liftFsExprExt e h)),
    exact nomatch g

private theorem compOps_liftFsSlotCompExt [SampleableType Pt] {Γ t}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (h : CompOps fsSmallHmacOpExt c) :
    CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam)) (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) := by
  ind_compOps c, h, exprOps_liftFsExprExt, s, e, g,
    exact exprOps_liftFsExprExt e h, exact exprOps_liftFsExprExt e h

private theorem compOps_liftNoQuerySlotCompExt [SampleableType Pt] {Γ t}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (h : CompOps fsSmallHmacOpExt c) :
    CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam))
      (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c) := by
  ind_compOps c, h, exprOps_liftFsExprExt, s, e, g,
    (rcases s with _ | _ | b <;>
      first | exact exprOps_liftFsExprExt e h | (cases b <;> exact exprOps_liftFsExprExt e h)),
    (cases g <;> trivial)

private theorem exprOps_elimDynExpr_smallHmac {Γ t}
    (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t)
    (h : ExprOps fig8SmallHmacOpExt e) :
    ExprOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true)
      (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) := by
  ind_exprOps e, h, o, ih =>
    rcases o with o | (isB | odd)
    · exact ⟨h.1, ih h.2⟩
    · cases isB <;> exact ⟨ih h.2, trivial⟩
    · cases odd <;> exact ⟨ih h.2, ⟨rfl, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩⟩

private theorem compOps_elimDynComp_smallHmac {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {Γ t}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t)
    (h : CompOps fig8SmallHmacOpExt c) :
    CompOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true)
      (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) := by
  ind_compOps c, h, exprOps_elimDynExpr_smallHmac, s, e, g,
    exact exprOps_elimDynExpr_smallHmac e h, exact exprOps_elimDynExpr_smallHmac e h

private theorem qFree_liftStaticE_f8 {ιW : Type} {W : OracleSpec ιW} :
    ∀ {Γ t} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      qFree (dynOpQTbl (f8Tbl (W := W))) (liftStaticE e) = qFree (f8Tbl (W := W)) e := by
  intro _ _ e; induction e with
  | op _ _ ih => dsimp only [liftStaticE, qFree, dynOpQTbl]; rw [Option.isSome_map, ih]
  | _ => simp only [liftStaticE, qFree, *]

private theorem tightExprLen_liftStaticE_f8 :
    ∀ {Γ t} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      tightExprLen (dynOpLen f8OpL) (liftStaticE e) = tightExprLen f8OpL e := by
  intro _ _ e; induction e <;> simp only [liftStaticE, tightExprLen, dynOpLen, *]

private theorem liftExprLen_liftStaticE_f8 {ιW : Type} {W : OracleSpec ιW} {Γ t}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
        (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftStaticE e) =
      liftExprLen (f8Tbl (W := W)) f8OpL (f8OpQL (W := W)) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    simp only [liftStaticE, liftExprLen, qFree, tightExprLen, qFree_liftStaticE_f8,
      tightExprLen_liftStaticE_f8, ih]
    have hmap : (dynOpQTbl (f8Tbl (W := W)) (.inl o)).isSome = (f8Tbl (W := W) o).isSome := by
      dsimp only [dynOpQTbl]; exact Option.isSome_map
    by_cases hs : (f8Tbl (W := W) o).isSome = true
    · simp only [hs, hmap.trans hs, ↓reduceDIte, dynOpQL, dynOpLen]
    · have hf := Bool.eq_false_iff.mpr hs
      simp only [hf, hmap.trans hf, Bool.false_eq_true, ↓reduceDIte, dynOpLen]
  | _ =>
    dsimp only [liftStaticE]; conv_lhs => unfold liftExprLen
    conv_rhs => unfold liftExprLen
    simp only [qFree, tightExprLen, qFree_liftStaticE_f8, tightExprLen_liftStaticE_f8, *]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

private theorem liftCompLen_liftStaticC_f8 {ι ιW : Type} {T : OracleSpec.{0, 0} ι}
    {W : OracleSpec ιW} (I : Iface (atomicSig ℓ Pt) T)
    (E : TEmbed T (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (stbl : SampQTbl I (unifSpec + (sessPrimSpec ℓ Pt + W))) (sL : ℕ)
    (qL : (withOpQ I E (f8Tbl (W := W)) stbl).Tag → ℕ)
    (hqOp : ∀ g, qL (.inl g) = f8OpQL (W := W) g) :
    ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      liftCompLen I E (dynOpQTbl (f8Tbl (W := W))) stbl (dynOpLen f8OpL) sL
          (dynTagQL I E (f8Tbl (W := W)) stbl qL) (liftStaticC c) =
        liftCompLen I E (f8Tbl (W := W)) stbl f8OpL sL qL c := by
  have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
      dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := funext fun ⟨o, h⟩ => by
    cases o with
    | inl o => dsimp only [dynTagQL, dynOpQL]; exact hqOp _
    | inr o => exact nomatch h
  have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
  intro _ _ c; induction c with
  | bind _ _ i1 i2 => dsimp only [liftStaticC, liftCompLen]; rw [i1, i2]
  | sample s _ =>
    dsimp only [liftStaticC, liftCompLen]
    rw [h1, h2, qFree_liftStaticE_f8, liftExprLen_liftStaticE_f8]
    by_cases hs : (stbl s).isSome = true
    · simp only [hs, ↓reduceDIte, dynTagQL]
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceDIte]
  | _ =>
    dsimp only [liftStaticC, liftCompLen]; rw [h1, h2]
    simp only [qFree_liftStaticE_f8, liftExprLen_liftStaticE_f8, dynTagQL, *]

private theorem qFree_liftFsExprExt {ιW : Type} {W : OracleSpec ιW} {Γ t}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) e := by
  induction e with
  | op o _ ih =>
    rcases o with (p | (⟨⟩ | o)) | (_ | _) <;>
      (dsimp only [liftFsExprExt, qFree]; erw [ih]; rfl)
  | _ => simp only [liftFsExprExt, qFree, *]

private theorem tightExprLen_liftFsExprExt {Γ t}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      tightExprLen (dynOpLen fsOpLenS) e := by
  induction e with
  | op o _ ih =>
    rcases o with (p | (⟨⟩ | o)) | (_ | _) <;>
      (dsimp only [liftFsExprExt, tightExprLen]; erw [ih]; rfl)
  | _ => simp only [liftFsExprExt, tightExprLen, *]

private theorem liftExprLen_liftFsExprExt {ιW : Type} {W : OracleSpec ιW} {Γ t}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
        (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)))
        (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT))
        (dynOpLen fsOpLenS)
        (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    have hq := qFree_liftFsExprExt (W := W) (Dh := Dh) (encPt := encPt) (lam := lam) a
    have ht := tightExprLen_liftFsExprExt (Dh := Dh) (encPt := encPt) (lam := lam) a
    rcases o with (p | (⟨⟩ | o)) | (_ | _) <;> (
      dsimp only [liftFsExprExt, liftExprLen, qFree, tightExprLen, dynOpQTbl, f8Tbl, fig8Tbl,
        fsTbl, OpQTbl.sum, OpQTbl.none', ptEncTbl, symTbl, Option.map, Option.isSome, dynOpLen,
        dynOpQL, f8OpL, fsOpLenS, f8OpQL, fsOpQLS]
      simp only [Bool.false_eq_true, ↓reduceDIte]
      exact ite_congr (by erw [hq]; rfl) (fun _ => by erw [ht]) (fun _ => by erw [ih]; rfl))
  | _ =>
    dsimp only [liftFsExprExt]; conv_lhs => unfold liftExprLen
    conv_rhs => unfold liftExprLen
    simp only [qFree, tightExprLen, qFree_liftFsExprExt, tightExprLen_liftFsExprExt, *]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

private theorem exprOpW_liftFsExprExt {Γ t}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      exprOpW (dynOpW (fsOpWS ℓ)) e := by
  induction e with
  | op o _ ih =>
    rcases o with (p | (⟨⟩ | o)) | (_ | _) <;>
      (dsimp only [liftFsExprExt, exprOpW]; erw [ih]; rfl)
  | _ => simp only [liftFsExprExt, exprOpW, *]

private theorem exprVarCount_liftFsExprExt {Γ t}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    exprVarCount (liftFsExprExt ℓ Pt C Dh encPt encT lam e) = exprVarCount e := by
  induction e with
  | op o _ ih => rcases o with _ | (_ | _) <;> exact ih
  | _ => simp only [liftFsExprExt, exprVarCount, *]

private theorem dynTagQL_f8WithChalLen_inl [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (chalLen : I.Tag → ℕ) :
    (fun g => dynTagQL (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (f8Tbl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        (W := W))
      (ptStbl ℓ Pt W I) (f8WithChalLen I chalLen) (.inl g)) =
    dynOpQL (f8Tbl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) (W := W))
      (f8OpQL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) (W := W)) := rfl

private theorem liftCompLen_liftFsCoinCompExt [SampleableType Pt]
    (sL : ℕ) (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) :
    ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t),
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) sL
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (f8Tbl (W := FsG Pt ℓ))
            (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c) =
        liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
          (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
          (fun _ => none) (dynOpLen fsOpLenS) sL
          (fun | .inl g₁ => dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS g₁
               | .inr (.inl s) => nomatch s.2 | .inr (.inr g₀) => nomatch g₀) c := by
  intro _ _ c; induction c with
  | sample s e =>
    have h1 := dynTagQL_f8WithChalLen_inl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) (W := FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) chalLen
    rcases s with _ | _ | b <;>
      first | (dsimp only [liftFsCoinCompExt, liftBaseSampExt, liftCompLen]; rw [h1]
               dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
               rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e])
            | (cases b <;> (
               dsimp only [liftFsCoinCompExt, liftBaseSampExt, liftCompLen]; rw [h1]
               dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
               rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]))
  | query g _ => exact nomatch g
  | _ =>
    simp only [liftFsCoinCompExt, liftCompLen, dynTagQL_f8WithChalLen_inl,
      qFree_liftFsExprExt, liftExprLen_liftFsExprExt, *]

private theorem compOpW_liftFsCoinCompExt [SampleableType Pt] :
    ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t),
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))) (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c) =
      compOpW (dynOpW (fsOpWS ℓ)) c := by
  intro _ _ c; induction c with
  | sample s _ =>
    rcases s with _ | _ | b <;>
      first | exact exprOpW_liftFsExprExt _ | (cases b <;> exact exprOpW_liftFsExprExt _)
  | query g _ => exact nomatch g
  | _ => simp only [liftFsCoinCompExt, compOpW, exprOpW_liftFsExprExt, *]

private def noQuerySlotQL
    (Eslot : TEmbed (IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ)
        LibsignalCiphertextWithSalt32) (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ))) :
    (withOpQ (slotOtccaTargetIface ℓ Pt) Eslot
      (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
      (fun _ => none)).Tag → ℕ
  | .inl g₁ =>
    dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS g₁
  | .inr (.inl s) => nomatch s.2
  | .inr (.inr _) => 50

private theorem liftCompLen_liftNoQuerySlotCompExt_le [SampleableType Pt]
    (Eslot : TEmbed (IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ)
        LibsignalCiphertextWithSalt32) (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)))
    (sL : ℕ) (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) :
    ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) sL
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (f8Tbl (W := FsG Pt ℓ))
            (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c) ≤
        liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
          (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
          (fun _ => none) (dynOpLen fsOpLenS) sL
          (noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot) c := by
  have h1 := dynTagQL_f8WithChalLen_inl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) (W := FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) chalLen
  have hq : (fun g => noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot (.inl g)) =
      dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS := rfl
  intro _ _ c; induction c with
  | ret e =>
    dsimp only [liftNoQuerySlotCompExt, liftCompLen]
    rw [h1, liftExprLen_liftFsExprExt e]; exact le_rfl
  | sample s e =>
    rcases s with _ | _ | b <;>
      first | (dsimp only [liftNoQuerySlotCompExt, liftBaseSampExt, liftCompLen]; rw [h1]
               dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
               rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]; exact le_rfl)
            | (cases b <;> (
               dsimp only [liftNoQuerySlotCompExt, liftBaseSampExt, liftCompLen]; rw [h1]
               dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
               rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]; exact le_rfl))
  | query g _ =>
    cases g <;> (
      dsimp only [liftNoQuerySlotCompExt, liftCompLen, noQuerySlotQL]
      rw [liftExprLen_renameM]; simp only [liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega)
  | bind _ _ i1 i2 =>
    dsimp only [liftNoQuerySlotCompExt, liftCompLen, exprWk1, Expr.renameM]
    exact Nat.add_le_add_right (Nat.add_le_add i1 i2) 6
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 =>
    dsimp only [liftNoQuerySlotCompExt, liftCompLen, exprWk1, Expr.renameM]
    rw [h1, hq, qFree_liftFsExprExt b, liftExprLen_liftFsExprExt b]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left i1 _) i2) _
  | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 =>
    dsimp only [liftNoQuerySlotCompExt, liftCompLen, exprWk1, Expr.renameM]
    rw [h1, hq, qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]
    exact Nat.add_le_add_right (Nat.add_le_add_left i1 _) _
  | consumeFirstM _ l _ mk i1 =>
    dsimp only [liftNoQuerySlotCompExt, liftCompLen, exprWk1, Expr.renameM]
    rw [h1, hq, qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        qFree_liftFsExprExt mk, liftExprLen_liftFsExprExt mk]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left i1 _) _) _
  | foldM _ l z _ i1 =>
    dsimp only [liftNoQuerySlotCompExt, liftCompLen, exprWk1, Expr.renameM]
    rw [h1, hq, qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        qFree_liftFsExprExt z, liftExprLen_liftFsExprExt z]
    exact Nat.add_le_add_right (Nat.add_le_add_left i1 _) _

private theorem compOpW_liftNoQuerySlotCompExt_le [SampleableType Pt] :
    ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)))
        (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c) ≤
      compOpW (dynOpW (fsOpWS ℓ)) c := by
  intro _ _ c; induction c with
  | ret e => exact le_of_eq (exprOpW_liftFsExprExt e)
  | sample s _ =>
    rcases s with _ | _ | b <;>
      first | exact le_of_eq (exprOpW_liftFsExprExt _)
            | (cases b <;> exact le_of_eq (exprOpW_liftFsExprExt _))
  | query g _ =>
    cases g <;> (
      dsimp only [liftNoQuerySlotCompExt, compOpW]; rw [exprOpW_renameM]; exact Nat.zero_le _)
  | _ => simp only [liftNoQuerySlotCompExt, compOpW, exprOpW_liftFsExprExt]; omega

private theorem liftCompLen_liftFsSlotCompExt {ιW : Type} {W : OracleSpec ιW}
    (E : TEmbed (IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ)
        LibsignalCiphertextWithSalt32) (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (sL : ℕ) (qTag : OTCCATag → ℕ) :
    ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      liftCompLen (slotOtccaTargetIface ℓ Pt) E
          (dynOpQTbl (f8Tbl (W := W))) (fun _ => none) (dynOpLen f8OpL) sL
          (fun | .inl g₁ => dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) g₁
               | .inr (.inl s) => nomatch s.2 | .inr (.inr g₀) => qTag g₀)
          (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) =
        liftCompLen (slotOtccaTargetIface ℓ Pt) E
          (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT))
          (fun _ => none) (dynOpLen fsOpLenS) sL
          (fun | .inl g₁ => dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS g₁
               | .inr (.inl s) => nomatch s.2 | .inr (.inr g₀) => qTag g₀) c := by
  intro _ _ c; induction c with
  | sample _ e =>
    dsimp only [liftFsSlotCompExt, liftCompLen, Option.isSome]
    simp only [Bool.false_eq_true, ↓reduceDIte]
    rw [qFree_liftFsExprExt e]
    exact congrArg (fun x => x + sL +
      if qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) e = true
      then 0 else 12) (liftExprLen_liftFsExprExt e)
  | _ =>
    simp only [liftFsSlotCompExt, liftCompLen, qFree_liftFsExprExt,
      liftExprLen_liftFsExprExt, *]

private theorem compOpW_liftFsSlotCompExt :
    ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))) (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) =
      compOpW (dynOpW (fsOpWS ℓ)) c := by
  intro _ _ c; induction c <;> simp only [liftFsSlotCompExt, compOpW, exprOpW_liftFsExprExt, *]

private theorem compQWeight_liftFsSlotCompExt (w : OTCCATag → ℕ) :
    ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compQWeight w (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compQWeight w c := by
  intro _ _ c; induction c <;> simp only [liftFsSlotCompExt, compQWeight, *]

private theorem compSmallCtrlNodes_liftFsSlotCompExt :
    ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compSmallCtrlNodes (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) =
        compSmallCtrlNodes c := by
  intro _ _ c; induction c <;> simp only [liftFsSlotCompExt, compSmallCtrlNodes, *]

private theorem compLoopCtrlNodes_liftFsSlotCompExt :
    ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compLoopCtrlNodes (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) =
        compLoopCtrlNodes c := by
  intro _ _ c; induction c <;> simp only [liftFsSlotCompExt, compLoopCtrlNodes, *]

private theorem compVarCount_liftFsSlotCompExt :
    ∀ {Γ t} (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compVarCount (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compVarCount c := by
  intro _ _ c
  induction c <;> simp only [liftFsSlotCompExt, compVarCount, exprVarCount_liftFsExprExt, *]

private theorem compQWeight_compilePureAuxComp_fsMulti [SampleableType Pt]
    (idOf : Party → IdentityKey) (qep qR B0 : ℕ) (w : FSHdrTag → ℕ) {Γ t}
    (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ Γ t) :
    compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) w
        (compilePureAuxComp
          (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) c) =
      compQWeight w c := by
  erw [compQWeight_compilePureAuxComp]
  have hS : (fun s => compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) w
      ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s)) =
      fun _ => 0 := funext fun s => by cases s <;> rfl
  have hQ : (fun g => compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) w
      ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g)) =
      w := funext fun g => by cases g <;> rfl
  rw [hS, hQ]; exact compSQWeight_eq_qWeight (fun _ => rfl) c

end ExtHelpers

/-! ## §2. Sharp Macro Caps (`hybOpMacroExt`, `swOpMacroExt`, `sampleIdeal`, `sampleMsgKey`) -/

section SharpFsMacros

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}

private def fsSmallHmacBad : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inr (.inr (.hmacSha256Op w)) => if w.1 < 2 ^ 32 then 0 else 1
  | _ => 0

private def fsSmallHmacBadExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsSmallHmacBad o
  | .inr _ => 0

private theorem compOps_fsSmallHmac_of_zero {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {Γ t} (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t)
    (h : astCompM (opWSpec I (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) c ≤ 0) :
    CompOps fsSmallHmacOp c :=
  compOps_of_opW_zero (I := I) (fun o ho => by
    rcases o with _ | (⟨⟩ | s)
    · trivial
    · trivial
    · cases s with
      | hmacSha256Op _ => dsimp only [fsSmallHmacBad] at ho; split_ifs at ho with hlt; exact hlt
      | _ => trivial) h

private theorem exprOps_fsSmallHmacExt_of_zero {Γ t}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t)
    (h : astExprM (opWSpec (coinOnlyBaseIface ℓ Pt)
        (fsSmallHmacBadExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) e ≤ 0) :
    ExprOps fsSmallHmacOpExt e :=
  exprOps_of_opW_zero (I := coinOnlyBaseIface ℓ Pt) (fun o ho => by
    rcases o with (_ | (⟨⟩ | s)) | _
    · trivial
    · trivial
    · cases s with
      | hmacSha256Op _ =>
        dsimp only [fsSmallHmacBadExt, fsSmallHmacBad] at ho; split_ifs at ho with hlt; exact hlt
      | _ => trivial
    · trivial) h

private theorem astExprM_liftStaticE_fsW ⦃Γ t⦄ (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    astExprM (opWSpec (coinOnlyBaseIface ℓ Pt) (fsOpWSExt ℓ (Pt := Pt) (C := C) (encT := encT)))
      (liftStaticE e) =
    astExprM (opWSpec (coinOnlyBaseIface ℓ Pt) (fsOpWS ℓ (Pt := Pt) (C := C) (encT := encT))) e := by
  rw [← exprOpW_eq_ast, ← exprOpW_eq_ast]; exact exprOpW_liftStaticE (fsOpWSExt ℓ) e

private theorem astExprM_liftStaticE_fsV ⦃Γ t⦄ (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    astExprM (varCountSpec (atomicSig ℓ Pt) (dynExtOps (atomicFsOps ℓ Pt C encT))
      (coinOnlyBaseIface ℓ Pt)) (liftStaticE e) =
    astExprM (varCountSpec (atomicSig ℓ Pt) (atomicFsOps ℓ Pt C encT)
      (coinOnlyBaseIface ℓ Pt)) e := by
  rw [← exprVarCount_eq_ast, ← exprVarCount_eq_ast]; exact exprVarCount_liftStaticE e

private theorem astExprM_liftStaticE_fsBad ⦃Γ t⦄ (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    astExprM (opWSpec (coinOnlyBaseIface ℓ Pt)
        (fsSmallHmacBadExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) (liftStaticE e) =
    astExprM (opWSpec (coinOnlyBaseIface ℓ Pt)
        (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) e := by
  rw [← exprOpW_eq_ast, ← exprOpW_eq_ast]; exact exprOpW_liftStaticE fsSmallHmacBadExt e

private def hybOpQ : Unit ⊕ OtccaOp → Bool
  | .inl () | .inr .enc | .inr .dec | .inr .eqAD => false
  | _ => true

private def hybOpT : Unit ⊕ OtccaOp → ℕ
  | .inr .saltOf | .inr .eqSalt => 20
  | .inr .eqM => 120
  | .inr .eqC => 500
  | _ => 0

private def hybOpM : Unit ⊕ OtccaOp → ℕ
  | .inl () => 1400 | .inr .enc => 4750 | .inr .dec => 6450 | .inr .saltOf => 20
  | .inr .eqAD => 1800 | .inr .eqM => 120 | .inr .eqC => 500 | .inr .eqSalt => 20

private def hybOpWS : Unit ⊕ OtccaOp → ℕ
  | .inl () => 14000 | .inr .enc => 12500 | .inr .dec => 20000 | .inr .saltOf => 0
  | .inr .eqAD => 500 | .inr .eqM => 100 | .inr .eqC => 300 | .inr .eqSalt => 0

private def hybOpVarS : Unit ⊕ OtccaOp → ℕ
  | .inl () => 5 | .inr .enc => 40 | .inr .dec => 90 | .inr .saltOf => 0
  | .inr .eqAD => 30 | .inr .eqM => 5 | .inr .eqC => 10 | .inr .eqSalt => 0

private abbrev SwOpT := OtccaOp ⊕ (OtccaOp ⊕ WireOp)

private def swOpQ : SwOpT → Bool
  | .inl .enc | .inl .dec | .inl .eqAD | .inr (.inl .enc) | .inr (.inl .dec)
  | .inr (.inl .eqAD) | .inr (.inr .hdrOf) => false
  | _ => true

private def swOpT : SwOpT → ℕ
  | .inl .saltOf | .inr (.inl .saltOf) => 70
  | .inl .eqM | .inr (.inl .eqM) | .inl .eqSalt | .inr (.inl .eqSalt)
  | .inr (.inr .fitPlainOp) => 120
  | .inl .eqC | .inr (.inl .eqC) => 500
  | .inr (.inr .idsOf) => 800
  | .inr (.inr .eqHdr) => 1160
  | _ => 0

private def swOpM : SwOpT → ℕ
  | .inl .enc => 3850 | .inl .dec => 5350 | .inl .saltOf => 70 | .inl .eqAD => 2000
  | .inl .eqM => 120 | .inl .eqC => 500 | .inl .eqSalt => 120
  | .inr (.inl .enc) => 4750 | .inr (.inl .dec) => 6450 | .inr (.inl .saltOf) => 70
  | .inr (.inl .eqAD) => 2000 | .inr (.inl .eqM) => 120 | .inr (.inl .eqC) => 500
  | .inr (.inl .eqSalt) => 120 | .inr (.inr .idsOf) => 800 | .inr (.inr .hdrOf) => 1050
  | .inr (.inr .eqHdr) => 1160 | .inr (.inr .fitPlainOp) => 120

private def swOpWS : SwOpT → ℕ
  | .inl .enc => 10500 | .inl .dec => 18000 | .inl .saltOf => 0 | .inl .eqAD => 500
  | .inl .eqM => 100 | .inl .eqC => 300 | .inl .eqSalt => 100
  | .inr (.inl .enc) => 12500 | .inr (.inl .dec) => 20000 | .inr (.inl .saltOf) => 0
  | .inr (.inl .eqAD) => 500 | .inr (.inl .eqM) => 100 | .inr (.inl .eqC) => 300
  | .inr (.inl .eqSalt) => 100 | .inr (.inr .idsOf) => 700 | .inr (.inr .hdrOf) => 9000
  | .inr (.inr .eqHdr) => 600 | .inr (.inr .fitPlainOp) => 65000

private theorem fsExt_tight_compLe_lift {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    (tightLenSpec (coinOnlyBaseIface ℓ Pt)
        (dynOpLen (fsOpLenS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)))
        (fun _ => 0) Empty.elim).CompLe
      (macroLenSpec (coinOnlyBaseIface ℓ Pt)
        (liftOpCost (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
          (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS))
        (fun _ => 0) Empty.elim) :=
  tightLenSpec_compLe_macroLenSpec (fun o => by
    rcases o with (p | (⟨⟩ | s)) | (_ | _) <;> (
      dsimp only [liftOpCost, TightAdviceWeight.liftOpMacroL, dynOpQTbl, fsTbl, OpQTbl.sum,
        OpQTbl.none', ptEncTbl, symTbl, Option.map, Option.isSome, dynOpLen, fsOpLenS, dynOpQL,
        fsOpQLS]
      simp only [Bool.false_eq_true, ↓reduceDIte]; omega))

private theorem hybOpMacroExt_qf [DecidableEq Pt] {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ o,
      let e := hybOpMacroExt ℓ (Pt := Pt) C encT o
      (hybOpQ o = true → qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) e = true) ∧
      (hybOpQ o = true → tightExprLen (dynOpLen fsOpLenS) e + 6 ≤ hybOpT o) ∧
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
        (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) e ≤ hybOpM o ∧
      exprOpW (dynOpW (fsOpWS ℓ)) e ≤ hybOpWS o ∧
      exprVarCount e ≤ hybOpVarS o ∧
      ExprOps fsSmallHmacOpExt e := by
  intro o
  have hTM := fsExt_tight_compLe_lift (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe
  have hW := astExprM_liftStaticE_fsW (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hV := astExprM_liftStaticE_fsV (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hBad := astExprM_liftStaticE_fsBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  refine ⟨?_, ?_, ?_, ?_, ?_, exprOps_fsSmallHmacExt_of_zero _ ?_⟩
  · rcases o with ⟨⟩ | o
    · exact Bool.noConfusion
    · cases o <;> first | exact Bool.noConfusion | (intro _; rw [qFree_eq_ast]; auto_ast)
  · rcases o with ⟨⟩ | o
    · exact Bool.noConfusion
    · cases o <;> first
        | exact Bool.noConfusion
        | (intro _; dsimp only [hybOpT]
           rw [tightExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ (fun _ => 0) Empty.elim]; auto_ast)
  · rcases o with ⟨⟩ | o
    · dsimp only [hybOpM]
      rw [liftExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ _ _ (fun _ => 0) (fun _ => 0)
        Empty.elim Empty.elim]; auto_ast
    · cases o <;> (
        dsimp only [hybOpM]
        rw [liftExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ _ _ (fun _ => 0) (fun _ => 0)
          Empty.elim Empty.elim]; auto_ast)
  · rcases o with ⟨⟩ | o
    · dsimp only [hybOpWS]
      rw [← fsOpWSExt_eq_dynOpW, exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast
    · cases o <;> (
        dsimp only [hybOpWS]
        rw [← fsOpWSExt_eq_dynOpW, exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)
  · rcases o with ⟨⟩ | o
    · dsimp only [hybOpVarS]; rw [exprVarCount_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast
    · cases o <;> (dsimp only [hybOpVarS]; rw [exprVarCount_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)
  · rcases o with ⟨⟩ | o
    · auto_ast
    · cases o <;> auto_ast

private theorem swOpMacroExt_qf [DecidableEq Pt] {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ o,
      let e := swOpMacroExt ℓ (Pt := Pt) C encT o
      (swOpQ o = true → qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) e = true) ∧
      (swOpQ o = true → tightExprLen (dynOpLen fsOpLenS) e + 6 ≤ swOpT o) ∧
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
        (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) e ≤ swOpM o := by
  intro o
  have hTM := fsExt_tight_compLe_lift (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe
  refine ⟨?_, ?_, ?_⟩
  · rcases o with o | o | o <;> cases o <;>
      first | exact Bool.noConfusion | (intro _; rw [qFree_eq_ast]; auto_ast)
  · rcases o with o | o | o <;> cases o <;>
      first | exact Bool.noConfusion
            | (intro _; dsimp only [swOpT]
               rw [tightExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ (fun _ => 0) Empty.elim]; auto_ast)
  · rcases o with o | o | o <;> cases o <;>
      (dsimp only [swOpM]
       rw [liftExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ _ _ (fun _ => 0) (fun _ => 0)
         Empty.elim Empty.elim]; auto_ast)

private theorem swOpMacroExt_opW_ops [DecidableEq Pt] (hℓ : ℓ < 10 ^ 6) :
    ∀ o,
      let e := swOpMacroExt ℓ (Pt := Pt) C encT o
      exprOpW (dynOpW (fsOpWS ℓ)) e ≤ swOpWS o ∧ ExprOps fsSmallHmacOpExt e := by
  intro o
  have hW := astExprM_liftStaticE_fsW (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hBad := astExprM_liftStaticE_fsBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  refine ⟨?_, exprOps_fsSmallHmacExt_of_zero _ ?_⟩
  · rcases o with o | o | o <;> cases o <;>
      (dsimp only [swOpWS]
       rw [← fsOpWSExt_eq_dynOpW, exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)
  · rcases o with o | o | o <;> cases o <;> auto_ast

private theorem rMacro_lPubOf {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (hqc : exprQFree (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) cV = true)
    (hH : ExprOps fsSmallHmacOp cV) :
    exprQFree (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (lPubOfExpr ℓ Pt C encT cV) = true ∧
    tightExprLen (fsOpLenS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (lPubOfExpr ℓ Pt C encT cV) ≤ tightExprLen fsOpLenS cV + 1400 ∧
    exprOpW (fsOpWS ℓ) (lPubOfExpr ℓ Pt C encT cV) ≤ exprOpW (fsOpWS ℓ) cV + 7200 ∧
    ExprOps fsSmallHmacOp (lPubOfExpr ℓ Pt C encT cV) := by
  refine ⟨by dsimp only [lPubOfExpr, opPure, exprQFree, fsQOp]; rw [hqc]; rfl, ?_, ?_,
    ⟨hH, ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩⟩
  · simp only [lPubOfExpr, opPure, tightExprLen, fsOpLenS, pureOpLenTight, isCompMFTbl0Op,
      Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [lPubOfExpr, opPure, exprOpW, fsOpWS, pureOpWTight]; omega

private theorem qf_sampleIdeal {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T')
    (qL : (withOpQ I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none)).Tag → ℕ)
    (hqInl : ∀ g, qL (.inl g) = dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS g)
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hsL : ∀ {Γ} (b : AtomicBaseUnif),
      liftCompLen I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS)
        200 qL (liftStaticC (sampU (Γ := Γ) b)) ≤ 220) :
    liftCompLen I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS)
      200 qL (liftStaticC (sampleIdealComp ℓ Pt C encT sampU)) ≤ 4200 := by
  have hfn : (fun g => qL (.inl g)) = dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS := funext hqInl
  have hsu1 := hsL (Γ := [B 32, slotAdT]) .bv128
  dsimp only [sampleIdealComp, sampleU64Comp, liftStaticC, liftCompLen]; rw [hfn]
  simp only [liftExprLen_fsExt_eq_qf, qFree_fsExt_eq, qfExprLen_liftStaticE_fs,
    exprQFree_liftStaticE_fs]
  dsimp only [saltOfSlotAdExpr, lHeaderExpr, pkLitExpr, signalEncodeSerOnlyExpr, idKeyLitExpr,
    exprWkTop1, opPure, opSym, opPtEncPk]
  simp only [qfExprLen, exprQFree, tightExprLen, exprQFree_renameM, qfExprLen_renameM,
    fsQOp, fsOpLenS, fsMOpL, sessSymTagLenSharp, pureOpLenTight, isCompMFTbl0Op,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]; omega

private theorem qf_sampleMsgKey {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T')
    (qL : (withOpQ I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none)).Tag → ℕ)
    (hqInl : ∀ g, qL (.inl g) = dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS g) {Γ}
    (sampU : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Δ (.base b.sort))
    (hsL : ∀ {Δ} (b : AtomicBaseUnif),
      liftCompLen I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS)
        200 qL (liftStaticC (sampU (Δ := Δ) b)) ≤ 220) :
    liftCompLen I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS)
      200 qL (liftStaticC (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ))) ≤ 750 := by
  have hfn : (fun g => qL (.inl g)) = dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS := funext hqInl
  have h1 := hsL (Δ := Γ) .bv256
  have h2 := hsL (Δ := .base AtomicBaseUnif.bv256.sort :: Γ) .bv128
  have h3 := hsL (Δ := .base AtomicBaseUnif.bv128.sort :: .base AtomicBaseUnif.bv256.sort :: Γ) .bv256
  dsimp only [sampleMsgKeyComp, liftStaticC, liftCompLen]; rw [hfn]
  simp only [liftExprLen_fsExt_eq_qf, qfExprLen_liftStaticE_fs, qfExprLen, exprQFree,
    tightExprLen, Bool.and_true, ↓reduceIte]; omega

private theorem opW_ops_sampleIdeal (_hℓ : ℓ < 10 ^ 6)
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hsW : ∀ {Γ} (b : AtomicBaseUnif), compOpW (fsOpWS ℓ) (sampU (Γ := Γ) b) = 0)
    (hsBad : ∀ {Γ} (b : AtomicBaseUnif),
      compOpW (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
        (sampU (Γ := Γ) b) = 0) :
    compOpW (fsOpWS ℓ) (sampleIdealComp ℓ Pt C encT sampU) ≤ 34000 ∧
    CompOps fsSmallHmacOp (sampleIdealComp ℓ Pt C encT sampU) := by
  have hsW1 : astCompM (opWSpec I (fsOpWS ℓ)) (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 0 := by
    rw [← compOpW_eq_ast]; exact (hsW .bv128).le
  have hBadOf : astCompM
      (opWSpec I (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)))
      (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 0 := by
    rw [← compOpW_eq_ast]; exact (hsBad .bv128).le
  exact ⟨by rw [compOpW_eq_ast]; auto_ast, compOps_fsSmallHmac_of_zero _ (by auto_ast)⟩

private theorem opW_ops_sampleMsgKey {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface (atomicSig ℓ Pt) T} {Γ}
    (sampU : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Δ (.base b.sort))
    (hsW : ∀ {Δ} (b : AtomicBaseUnif), compOpW (fsOpWS ℓ) (sampU (Δ := Δ) b) = 0)
    (hsH : ∀ {Δ} (b : AtomicBaseUnif), CompOps fsSmallHmacOp (sampU (Δ := Δ) b)) :
    compOpW (fsOpWS ℓ) (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) = 0 ∧
    CompOps fsSmallHmacOp (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) :=
  ⟨by dsimp only [sampleMsgKeyComp, compOpW, exprOpW]; rw [hsW, hsW, hsW],
   ⟨hsH _, hsH _, hsH _, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩

end SharpFsMacros

/-! ## §3. Unified Sharp Source Bounds (`HybridCosted` & `slotSalt{Enc,Dec}C`) -/

section SourceBodies

variable {CK MK AD M C : Type}
  [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  [SampleableType MK] [SampleableType CK]
  (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C)
  (G : ℕ → PRGScheme CK (CK × MK))

private abbrev FSig (CK MK AD M C : Type) :=
  CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C

private abbrev FSU :=
  ReductionDsl.unifSamplers (S := FSig CK MK AD M C)
    CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)

private abbrev HOps :=
  ReductionDsl.Ops.sum
    (prgOps (S := FSig CK MK AD M C)
      (Ty.prod Ty.nat (Ty.base .ss)) (Ty.prod (Ty.base .ss) (Ty.base .rs))
      (fun pw => PRGScheme.gen (G (Prod.fst pw)) (Prod.snd pw)) 1)
    (otccaOps (S := FSig CK MK AD M C)
      (Ty.base .rs) (Ty.prod Ty.nat (Ty.base .ad)) (Ty.base .ad)
      (Ty.base .msg) (Ty.base .ct) ae 1 Ty.unit (fun _ => ()))

private abbrev HT (CK MK AD M C : Type) := Ty (FSig CK MK AD M C)

private def slotOtccaLenSharp : OTCCATag → ℕ
  | .enc => 14400
  | .dec => 12000

omit [SampleableType MK] [SampleableType CK] in
private theorem hybOpT_compLe_hybOpM {ι : Type} {T : OracleSpec ι}
    {I : Iface (FSig CK MK AD M C) T} (sL : I.smp.Samp → ℕ) (qL : I.Tag → ℕ) :
    (tightLenSpec (O := HOps ae G) I hybOpT (fun s => sL s + 6) (fun g => qL g + 6)).CompLe
      (macroLenSpec (O := HOps ae G) I (fun o => hybOpM o + 6)
        (fun s => sL s + 6) (fun g => qL g + 6)) :=
  tightLenSpec_compLe_macroLenSpec (fun o => by
    rcases o with ⟨⟩ | o
    · dsimp only [hybOpT, hybOpM]; omega
    · cases o <;> (dsimp only [hybOpT, hybOpM]; omega))

local macro "hyb_close6" ae:term "," G:term "," I:term ","
    sL:term "," sW:term "," sSC:term "," qL:term "," qW:term "," qQ:term "," qSC:term : tactic =>
  `(tactic| (
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [qfCompLen_eq_ast (O := HOps $ae $G) (I := $I) hybOpQ hybOpT hybOpM $sL $qL]; auto_ast
    · rw [compOpW_eq_ast (O := HOps $ae $G) (I := $I) hybOpWS,
          compSQWeight_eq_ast (O := HOps $ae $G) (I := $I) $sW $qW, astCompM_addSpec]; auto_ast
    · rw [compQWeight_eq_ast (O := HOps $ae $G) (I := $I) $qQ]; auto_ast
    · rw [compSmallCtrlNodes_eq_ast (O := HOps $ae $G) (I := $I),
          compSQWeight_eq_ast (O := HOps $ae $G) (I := $I) $sSC $qSC, astCompM_addSpec]; auto_ast
    · rw [compLoopCtrlNodes_eq_ast (O := HOps $ae $G) (I := $I)]; auto_ast
    · rw [compVarCount_eq_ast (O := HOps $ae $G) (I := $I),
          compOpW_eq_ast (O := HOps $ae $G) (I := $I) hybOpVarS, astCompM_addSpec]; auto_ast))

local macro "hyb_to_ast6" h:ident "," ae:term "," G:term "," I:term ","
    sL:term "," sW:term "," sSC:term "," qL:term "," qW:term "," qQ:term "," qSC:term : tactic =>
  `(tactic| (
    refine ⟨fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_,
            fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_⟩
    · rw [← qfCompLen_eq_ast (O := HOps $ae $G) (I := $I) hybOpQ hybOpT hybOpM $sL $qL]
      exact ($h (Δ := Δ)).1
    · rw [← astCompM_addSpec, ← compOpW_eq_ast (O := HOps $ae $G) (I := $I) hybOpWS,
          ← compSQWeight_eq_ast (O := HOps $ae $G) (I := $I) $sW $qW]
      exact ($h (Δ := Δ)).2.1
    · rw [← compQWeight_eq_ast (O := HOps $ae $G) (I := $I) $qQ]; exact ($h (Δ := Δ)).2.2.1
    · rw [← astCompM_addSpec, ← compSmallCtrlNodes_eq_ast (O := HOps $ae $G) (I := $I),
          ← compSQWeight_eq_ast (O := HOps $ae $G) (I := $I) $sSC $qSC]
      exact ($h (Δ := Δ)).2.2.2.1
    · rw [← compLoopCtrlNodes_eq_ast (O := HOps $ae $G) (I := $I)]; exact ($h (Δ := Δ)).2.2.2.2.1
    · rw [← astCompM_addSpec, ← compVarCount_eq_ast (O := HOps $ae $G) (I := $I),
          ← compOpW_eq_ast (O := HOps $ae $G) (I := $I) hybOpVarS]
      exact ($h (Δ := Δ)).2.2.2.2.2))

local macro "hyb_at6" hl:ident "," hw:ident "," hq:ident "," hsc:ident "," hlc:ident "," hv:ident ","
    ae:term "," G:term "," sL:term "," sW:term "," sSC:term "," qL:term "," qW:term "," qQ:term "," qSC:term : tactic =>
  `(tactic| (
    rw [qfCompLen_eq_ast (O := HOps $ae $G) hybOpQ hybOpT hybOpM $sL $qL] at $hl:ident
    rw [compOpW_eq_ast (O := HOps $ae $G) hybOpWS,
        compSQWeight_eq_ast (O := HOps $ae $G) $sW $qW, astCompM_addSpec] at $hw:ident
    rw [compQWeight_eq_ast (O := HOps $ae $G) $qQ] at $hq:ident
    rw [compSmallCtrlNodes_eq_ast (O := HOps $ae $G),
        compSQWeight_eq_ast (O := HOps $ae $G) $sSC $qSC, astCompM_addSpec] at $hsc:ident
    rw [compLoopCtrlNodes_eq_ast (O := HOps $ae $G)] at $hlc:ident
    rw [compVarCount_eq_ast (O := HOps $ae $G),
        compOpW_eq_ast (O := HOps $ae $G) hybOpVarS, astCompM_addSpec] at $hv:ident))

private abbrev HybCap {ι : Type} {T : OracleSpec ι} {I : Iface (FSig CK MK AD M C) T}
    (sL sW sSC : I.smp.Samp → ℕ) (qL qW qQ qSC : I.Tag → ℕ)
    (bL bW bQ bSC bLC bV : ℕ) {Γ t} (c : Comp (HOps ae G) I Γ t) : Prop :=
  qfCompLen hybOpQ hybOpT hybOpM sL qL c ≤ bL ∧
  compOpW hybOpWS c + compSQWeight sW qW c ≤ bW ∧
  compQWeight qQ c ≤ bQ ∧
  compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ bSC ∧
  compLoopCtrlNodes c ≤ bLC ∧
  compVarCount c + compOpW hybOpVarS c ≤ bV

private abbrev HybAstCap {ι : Type} {T : OracleSpec ι} (I : Iface (FSig CK MK AD M C) T)
    (sL sW sSC : I.smp.Samp → ℕ) (qL qW qQ qSC : I.Tag → ℕ)
    (bL bW bQ bSC bLC bV : ℕ) {argTy t : HT CK MK AD M C}
    (f : ∀ ⦃Δ : List (HT CK MK AD M C)⦄, Comp (HOps ae G) I (argTy :: Δ) t) : Prop :=
  (∀ ⦃Δ⦄, astCompQF (fun o => !hybOpQ o)
    (tightLenSpec (O := HOps ae G) I hybOpT (fun s => sL s + 6) (fun g => qL g + 6))
    (macroLenSpec (O := HOps ae G) I (fun o => hybOpM o + 6)
      (fun s => sL s + 6) (fun g => qL g + 6)) (f (Δ := Δ)) ≤ bL) ∧
  (∀ ⦃Δ⦄, astCompM (addSpec (opWSpec (O := HOps ae G) I hybOpWS)
    (sqWeightSpec (O := HOps ae G) I sW qW)) (f (Δ := Δ)) ≤ bW) ∧
  (∀ ⦃Δ⦄, astCompM (qWeightSpec (O := HOps ae G) I qQ) (f (Δ := Δ)) ≤ bQ) ∧
  (∀ ⦃Δ⦄, astCompM (addSpec (smallCtrlSpec _ (HOps ae G) I)
    (sqWeightSpec (O := HOps ae G) I sSC qSC)) (f (Δ := Δ)) ≤ bSC) ∧
  (∀ ⦃Δ⦄, astCompM (loopCtrlSpec _ (HOps ae G) I) (f (Δ := Δ)) ≤ bLC) ∧
  (∀ ⦃Δ⦄, astCompM (addSpec (varCountSpec _ (HOps ae G) I)
    (opWSpec (O := HOps ae G) I hybOpVarS)) (f (Δ := Δ)) ≤ bV)

private abbrev DecSpec {ι : Type} {T : OracleSpec ι} {I : Iface (FSig CK MK AD M C) T}
    (sL sW sSC : I.smp.Samp → ℕ) (qL qW qQ qSC : I.Tag → ℕ)
    (specialDec : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) I Δ (.opt (.base .msg)))) : Prop :=
  ∀ sDec, specialDec = some sDec →
    ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
      HybCap ae G sL sW sSC qL qW qQ qSC
        (qfExprLen hybOpQ hybOpT hybOpM e + 150) (exprOpW hybOpWS e) 12000 5 0
        (exprVarCount e + exprOpW hybOpVarS e + 5) (sDec e)

private abbrev IdealSpec {ι : Type} {T : OracleSpec ι} {I : Iface (FSig CK MK AD M C) T}
    (sL sW sSC : I.smp.Samp → ℕ) (qL qW qQ qSC : I.Tag → ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) →
      Comp (HOps ae G) I Δ (.base .ct)) : Prop :=
  ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
    HybCap ae G sL sW sSC qL qW qQ qSC
      (qfExprLen hybOpQ hybOpT hybOpM e + 4250) (exprOpW hybOpWS e + 34000) 0 11 0
      (exprVarCount e + exprOpW hybOpVarS e + 20) (sampleIdeal e)

private abbrev EncSpec {ι : Type} {T : OracleSpec ι} {I : Iface (FSig CK MK AD M C) T}
    (sL sW sSC : I.smp.Samp → ℕ) (qL qW qQ qSC : I.Tag → ℕ)
    (specialEnc : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps ae G) I Δ (.base .ct))) : Prop :=
  ∀ sEnc, specialEnc = some sEnc →
    ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
      HybCap ae G sL sW sSC qL qW qQ qSC
        (2 * qfExprLen hybOpQ hybOpT hybOpM e + 4550) (2 * exprOpW hybOpWS e + 34000) 14400 17 0
        (2 * (exprVarCount e + exprOpW hybOpVarS e) + 30) (sEnc e)

private theorem rHyb_genUpTo_ast {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (FSig CK MK AD M C) T}
    {sL sW sSC : (I₀.withSamp FSU).smp.Samp → ℕ} {qL qW qQ qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC2 : ∀ b, sSC (.inr (.base b)) ≤ 2) (maxSkip jPos : ℕ) :
    HybAstCap ae G (I₀.withSamp FSU) sL sW sSC qL qW qQ qSC 5650 30000 0 30 2 60
      (fun ⦃Δ⦄ => genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) := by
  let I' := I₀.withSamp FSU
  have hL0 := hs220 false; have hL1 := hs220 true; have hW0 := hsW0 false; have hW1 := hsW0 true
  have hS0 := hsSC2 false; have hS1 := hsSC2 true
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  have hC : ∀ {Δ}, HybCap ae G sL sW sSC qL qW qQ qSC 5650 30000 0 30 2 60
      (genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) := fun {Δ} => by
    refine ⟨?_, ?_, le_rfl, ?_, ?_, ?_⟩
    · rw [qfCompLen_eq_ast (O := HOps ae G) (I := I') hybOpQ hybOpT hybOpM sL qL]; auto_ast
    · rw [compOpW_eq_ast (O := HOps ae G) (I := I') hybOpWS,
          compSQWeight_eq_ast (O := HOps ae G) (I := I') sW qW]; auto_ast
    · rw [compSmallCtrlNodes_eq_ast (O := HOps ae G) (I := I'),
          compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC]; auto_ast
    · rw [compLoopCtrlNodes_eq_ast (O := HOps ae G) (I := I')]; auto_ast
    · rw [compVarCount_eq_ast (O := HOps ae G) (I := I'),
          compOpW_eq_ast (O := HOps ae G) (I := I') hybOpVarS]; auto_ast
  hyb_to_ast6 hC, ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC

omit [SampleableType MK] [SampleableType CK] in
private theorem rHyb_decIdx_ast {ι : Type} {T : OracleSpec ι}
    {I : Iface (FSig CK MK AD M C) T}
    {sL sW sSC : I.smp.Samp → ℕ} {qL qW qQ qSC : I.Tag → ℕ} (mSlot : ℕ)
    (specialDec : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) I Δ (.opt (.base .msg))))
    (hSpec : DecSpec ae G sL sW sSC qL qW qQ qSC specialDec) :
    HybAstCap ae G I sL sW sSC qL qW qQ qSC 8000 21000 12000 15 0 160
      (fun ⦃Δ⦄ => decIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot specialDec) := by
  have hTM := hybOpT_compLe_hybOpM ae G (I := I) sL qL
  have hC : ∀ {Δ}, HybCap ae G sL sW sSC qL qW qQ qSC 8000 21000 12000 15 0 160
      (decIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot specialDec) := fun {Δ} => by
    cases hsp : specialDec with
    | none => hyb_close6 ae, G, I, sL, sW, sSC, qL, qW, qQ, qSC
    | some sDec =>
      let dTy : HT CK MK AD M C :=
        .prod (.prod (.opt (.base .msg)) (.prod .nat (.prod (.base .ad) (.base .ct)))) hsTy
      obtain ⟨hls, hws, hqs, hscs, hlcs, hvs⟩ := hSpec sDec hsp (Δ := dTy :: Δ)
        (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
          (.snd (.snd (.snd (.fst .v0)))))
      have hls : qfCompLen hybOpQ hybOpT hybOpM sL qL (sDec _) ≤ 333 :=
        hls.trans (by
          dsimp only [Expr.v0, qfExprLen, exprQFree, tightExprLen]
          simp only [Bool.and_true, ↓reduceIte]; omega)
      have hws : compOpW hybOpWS (sDec _) + compSQWeight sW qW (sDec _) ≤ 0 :=
        hws.trans (by dsimp only [Expr.v0, exprOpW]; omega)
      have hvs : compVarCount (sDec _) + compOpW hybOpVarS (sDec _) ≤ 8 :=
        hvs.trans (by dsimp only [Expr.v0, exprVarCount, exprOpW]; omega)
      hyb_at6 hls, hws, hqs, hscs, hlcs, hvs, ae, G, sL, sW, sSC, qL, qW, qQ, qSC
      hyb_close6 ae, G, I, sL, sW, sSC, qL, qW, qQ, qSC
  hyb_to_ast6 hC, ae, G, I, sL, sW, sSC, qL, qW, qQ, qSC

omit [SampleableType MK] [SampleableType CK] in
private theorem rHyb_encIdx_ast {ι : Type} {T : OracleSpec ι}
    {I : Iface (FSig CK MK AD M C) T}
    {sL sW sSC : I.smp.Samp → ℕ} {qL qW qQ qSC : I.Tag → ℕ} (mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) →
      Comp (HOps ae G) I Δ (.base .ct))
    (hId : IdealSpec ae G sL sW sSC qL qW qQ qSC sampleIdeal)
    (specialEnc : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps ae G) I Δ (.base .ct)))
    (hSpec : EncSpec ae G sL sW sSC qL qW qQ qSC specialEnc) :
    HybAstCap ae G I sL sW sSC qL qW qQ qSC 19500 120000 14400 45 0 180
      (fun ⦃Δ⦄ => encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) := by
  have hTM := hybOpT_compLe_hybOpM ae G (I := I) sL qL
  have hC : ∀ {Δ}, HybCap ae G sL sW sSC qL qW qQ qSC 19500 120000 14400 45 0 180
      (encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) := fun {Δ} => by
    let eTy : HT CK MK AD M C :=
      .prod (.prod .nat (.prod (.base .ad) (.base .msg))) hsTy
    obtain ⟨hli1, hwi1, hqi1, hsci1, hlci1, hvi1⟩ :=
      hId (Δ := eTy :: Δ) (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))
    dsimp only [] at hli1 hwi1 hqi1 hsci1 hlci1 hvi1
    have hli1 : qfCompLen hybOpQ hybOpT hybOpM sL qL (sampleIdeal _) ≤ 4330 :=
      hli1.trans (by
        dsimp only [Expr.v0, qfExprLen, exprQFree, tightExprLen]
        simp only [Bool.and_true, ↓reduceIte]; omega)
    have hwi1 : compOpW hybOpWS (sampleIdeal _) + compSQWeight sW qW (sampleIdeal _) ≤ 34000 :=
      hwi1.trans (by dsimp only [Expr.v0, exprOpW]; omega)
    have hvi1 : compVarCount (sampleIdeal _) + compOpW hybOpVarS (sampleIdeal _) ≤ 22 :=
      hvi1.trans (by dsimp only [Expr.v0, exprVarCount, exprOpW]; omega)
    hyb_at6 hli1, hwi1, hqi1, hsci1, hlci1, hvi1, ae, G, sL, sW, sSC, qL, qW, qQ, qSC
    cases hsp : specialEnc with
    | none => hyb_close6 ae, G, I, sL, sW, sSC, qL, qW, qQ, qSC
    | some sEnc =>
      obtain ⟨hls, hws, hqs, hscs, hlcs, hvs⟩ := hSpec sEnc hsp (Δ := eTy :: Δ)
        (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))
      have hls : qfCompLen hybOpQ hybOpT hybOpM sL qL (sEnc _) ≤ 4820 :=
        hls.trans (by
          dsimp only [Expr.v0, qfExprLen, exprQFree, tightExprLen]
          simp only [Bool.and_true, ↓reduceIte]; omega)
      have hws : compOpW hybOpWS (sEnc _) + compSQWeight sW qW (sEnc _) ≤ 34000 :=
        hws.trans (by dsimp only [Expr.v0, exprOpW]; omega)
      have hvs : compVarCount (sEnc _) + compOpW hybOpVarS (sEnc _) ≤ 36 :=
        hvs.trans (by dsimp only [Expr.v0, exprVarCount, exprOpW]; omega)
      hyb_at6 hls, hws, hqs, hscs, hlcs, hvs, ae, G, sL, sW, sSC, qL, qW, qQ, qSC
      hyb_close6 ae, G, I, sL, sW, sSC, qL, qW, qQ, qSC
  hyb_to_ast6 hC, ae, G, I, sL, sW, sSC, qL, qW, qQ, qSC

private theorem rHyb_receive_ast {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (FSig CK MK AD M C) T}
    {sL sW sSC : (I₀.withSamp FSU).smp.Samp → ℕ} {qL qW qQ qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC2 : ∀ b, sSC (.inr (.base b)) ≤ 2) (maxSkip jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg))))
    (hSpecD : DecSpec ae G sL sW sSC qL qW qQ qSC specialDec) :
    HybAstCap ae G (I₀.withSamp FSU) sL sW sSC qL qW qQ qSC 24800 85000 24000 90 4 500
      (fun ⦃Δ⦄ => receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) := by
  let I' := I₀.withSamp FSU
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  obtain ⟨hlg, hwg, hqg, hscg, hlcg, hvg⟩ := rHyb_genUpTo_ast ae G (I₀ := I₀)
    (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qQ := qQ) (qSC := qSC)
    hs220 hsW0 hsSC2 maxSkip jPos
  obtain ⟨hld, hwd, hqd, hscd, hlcd, hvd⟩ := rHyb_decIdx_ast ae G (I := I')
    (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qQ := qQ) (qSC := qSC)
    mSlot specialDec hSpecD
  dsimp only [] at hlg hwg hqg hscg hlcg hvg hld hwd hqd hscd hlcd hvd
  have hC : ∀ {Δ}, HybCap ae G sL sW sSC qL qW qQ qSC 24800 85000 24000 90 4 500
      (receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) := fun {Δ} => by
    cases la <;> (hyb_close6 ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC)
  hyb_to_ast6 hC, ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC

private theorem rHyb_trCh_caps {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (FSig CK MK AD M C) T}
    {sL sW sSC : (I₀.withSamp FSU).smp.Samp → ℕ} {qL qW qQ qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC2 : ∀ b, sSC (.inr (.base b)) ≤ 2) (maxSkip jPos mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (hId : IdealSpec ae G sL sW sSC qL qW qQ qSC sampleIdeal)
    (specialEnc : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct)))
    (hSpecE : EncSpec ae G sL sW sSC qL qW qQ qSC specialEnc) :
    ∀ (Γ : List (HT CK MK AD M C)),
      HybCap ae G sL sW sSC qL qW qQ qSC 27000 155000 14400 85 2 320
        (transmitBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc) ∧
      HybCap ae G sL sW sSC qL qW qQ qSC 27500 150000 14400 90 2 320
        (challengeBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc) := by
  intro Γ; let I' := I₀.withSamp FSU
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  obtain ⟨hlg, hwg, hqg, hscg, hlcg, hvg⟩ := rHyb_genUpTo_ast ae G (I₀ := I₀)
    (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qQ := qQ) (qSC := qSC)
    hs220 hsW0 hsSC2 maxSkip jPos
  obtain ⟨hle, hwe, hqe, hsce, hlce, hve⟩ := rHyb_encIdx_ast ae G (I := I')
    (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qQ := qQ) (qSC := qSC)
    mSlot sampleIdeal hId specialEnc hSpecE
  dsimp only [] at hlg hwg hqg hscg hlcg hvg hle hwe hqe hsce hlce hve
  exact ⟨by hyb_close6 ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC,
         by hyb_close6 ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC⟩

private theorem rHyb_corruptSender_caps {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (FSig CK MK AD M C) T}
    {sL sW : (I₀.withSamp FSU).smp.Samp → ℕ} {qL qW : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (qR : ℕ) (la : Bool) :
    ∀ (Γ : List (HT CK MK AD M C)),
      qfCompLen hybOpQ hybOpT hybOpM sL qL
        (corruptSenderBody (I₀ := I₀) (Γ := Γ) ae G 1 1 qR la) ≤ 6500 ∧
      compOpW hybOpWS (corruptSenderBody (I₀ := I₀) (Γ := Γ) ae G 1 1 qR la) +
        compSQWeight sW qW (corruptSenderBody (I₀ := I₀) (Γ := Γ) ae G 1 1 qR la) ≤ 20000 := by
  intro Γ; let I' := I₀.withSamp FSU
  have hL0 := hs220 false; have hL1 := hs220 true; have hW0 := hsW0 false; have hW1 := hsW0 true
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  cases la <;> refine ⟨?_, ?_⟩ <;> first
    | (rw [qfCompLen_eq_ast (O := HOps ae G) (I := I') hybOpQ hybOpT hybOpM sL qL]; auto_ast)
    | (rw [compOpW_eq_ast (O := HOps ae G) (I := I') hybOpWS,
        compSQWeight_eq_ast (O := HOps ae G) (I := I') sW qW]; auto_ast)

private theorem rHyb_dlIj_caps {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (FSig CK MK AD M C) T}
    {sL sW sSC : (I₀.withSamp FSU).smp.Samp → ℕ} {qL qW qQ qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC2 : ∀ b, sSC (.inr (.base b)) ≤ 2) (maxSkip qR jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg))))
    (hSpecD : DecSpec ae G sL sW sSC qL qW qQ qSC specialDec) :
    ∀ (Γ : List (HT CK MK AD M C)),
      HybCap ae G sL sW sSC qL qW qQ qSC 34300 90000 24000 105 4 660
        (deliverBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la specialDec) ∧
      HybCap ae G sL sW sSC qL qW qQ qSC 32800 90000 24000 105 4 650
        (injectBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la specialDec) := by
  intro Γ; let I' := I₀.withSamp FSU
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  obtain ⟨hlr, hwr, hqr, hscr, hlcr, hvr⟩ := rHyb_receive_ast ae G (I₀ := I₀)
    (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qQ := qQ) (qSC := qSC)
    hs220 hsW0 hsSC2 maxSkip jPos mSlot la specialDec hSpecD
  dsimp only [] at hlr hwr hqr hscr hlcr hvr
  exact ⟨by hyb_close6 ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC,
         by hyb_close6 ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC⟩

private theorem compSQWeight_trCh_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (FSig CK MK AD M C) T} {sW : (I₀.withSamp FSU).smp.Samp → ℕ}
    (hs0 : ∀ b, sW (.inr (.base b)) = 0) (maxSkip jPos mSlot : ℕ)
    (sIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (sEnc : ∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (hId : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
      compSQWeight sW (fun _ => 0) (sIdeal e) = 1)
    (hEnc : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
      compSQWeight sW (fun _ => 0) (sEnc e) = 1) :
    ∀ (Γ : List (HT CK MK AD M C)),
      compSQWeight sW (fun _ => 0)
        (transmitBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sIdeal (some sEnc)) ≤ 3 ∧
      compSQWeight sW (fun _ => 0)
        (challengeBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sIdeal (some sEnc)) ≤ 3 := by
  intro Γ
  constructor <;> (
    dsimp only [transmitBody, challengeBody, genUpToC, genUpToBody, genStepKcBody, encIdxBody,
      callC, compSQWeight]; simp only [hs0, hId, hEnc]; omega)

private theorem compSQWeight_dlIj_zero {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (FSig CK MK AD M C) T} {sW : (I₀.withSamp FSU).smp.Samp → ℕ}
    (hs0 : ∀ b, sW (.inr (.base b)) = 0) (maxSkip qR jPos mSlot : ℕ) (la : Bool)
    (sDec : ∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg)))
    (hDec : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
      compSQWeight sW (fun _ => 0) (sDec e) = 0) :
    ∀ (Γ : List (HT CK MK AD M C)),
      compSQWeight sW (fun _ => 0)
        (deliverBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la (some sDec)) = 0 ∧
      compSQWeight sW (fun _ => 0)
        (injectBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la (some sDec)) = 0 := by
  intro Γ
  constructor <;> (
    dsimp only [deliverBody, injectBody, receiveBody, prependNewSkippedBody, genUpToC,
      genUpToBody, genStepKcBody, decIdxBody, callC, compSQWeight]
    simp only [hs0, hDec, Nat.add_zero])

end SourceBodies

section SlotSaltBodies

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)

private def slotSwSampLSharp :
    (CryptoGames.AEAD.Costed.slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl () => 4200 | .inr (.base false) => 750 | .inr _ => 220

private def slotSwSampWS :
    (CryptoGames.AEAD.Costed.slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl () => 34000 | .inr _ => 0

private theorem swOpT_compLe_swOpM :
    (tightLenSpec
        (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1)
        (CryptoGames.AEAD.Costed.slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1)
        swOpT (fun s => slotSwSampLSharp (Pt := Pt) C encT s + 6) (fun _ => 110 + 6)).CompLe
      (macroLenSpec
        (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1)
        (CryptoGames.AEAD.Costed.slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1)
        (fun o => swOpM o + 6) (fun s => slotSwSampLSharp (Pt := Pt) C encT s + 6)
        (fun _ => 110 + 6)) :=
  tightLenSpec_compLe_macroLenSpec (fun o => by
    rcases o with o | o | o <;> cases o <;> (dsimp only [swOpT, swOpM]; omega))

private theorem slotSaltEncC_capsS (qSim : ℕ) :
    let c := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
      (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false qSim
    qfCompLen swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110) c ≤ 13900 ∧
    compOpW swOpWS c + compSQWeight (slotSwSampWS C encT) (fun _ => 0) c ≤ 100000 := by
  have hTM := swOpT_compLe_swOpM (ℓ := ℓ) (Pt := Pt) C encT
  refine ⟨?_, ?_⟩
  · rw [qfCompLen_eq_ast
      (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1)
      swOpQ swOpT swOpM (slotSwSampLSharp C encT) _]; auto_ast
  · rw [compOpW_eq_ast
      (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1)
      swOpWS, compSQWeight_eq_ast
      (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1)
      (slotSwSampWS C encT) _]; auto_ast

private theorem slotSaltDecC_capsS (nf : Bool) (qSim : ℕ) :
    let c := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := [])
      (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 nf false qSim
    qfCompLen swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110) c ≤ 11500 ∧
    compOpW swOpWS c + compSQWeight (slotSwSampWS C encT) (fun _ => 0) c ≤ 100000 := by
  have hTM := swOpT_compLe_swOpM (ℓ := ℓ) (Pt := Pt) C encT
  cases nf <;> refine ⟨?_, ?_⟩ <;> first
    | (rw [qfCompLen_eq_ast
        (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1)
        swOpQ swOpT swOpM (slotSwSampLSharp C encT) _]; auto_ast)
    | (rw [compOpW_eq_ast
        (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1)
        swOpWS, compSQWeight_eq_ast
        (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1)
        (slotSwSampWS C encT) _]; auto_ast)

end SlotSaltBodies

/-! ## §4. Sharp Router Macro Bounds (`routerQueryMacroExt_liftLen_sharp_val`, `routerQueryMacroExt_opW_and_ops`) -/

section RouterMacroBounds

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {lam : Pt}

/-- Sharp per-tag lifted-length cap for `routerQueryMacroExt` (at `sL = 200`, `chalLen = 1100`). -/
@[expose] def routerQLenCap : FSHdrTag → ℕ
  | .tr => 116000 | .ch => 119000 | .cs => 24000 | .cr => 7000 | .dl => 152000 | .ij => 146000

/-- Sharp `qFree`-aware per-tag lifted-length cap values. -/
@[expose] def routerQLenCapSharpVal : FSHdrTag → ℕ
  | .tr => 92000 | .ch => 94000 | .cs => 17000 | .cr => 5000 | .dl => 125000 | .ij => 122000

/-- Sharp per-tag `compOpW` cap for `routerQueryMacroExt`. -/
@[expose] def routerQOpWCap : FSHdrTag → ℕ
  | .tr => 450000 | .ch => 450000 | .cs => 60000 | .cr => 5000 | .dl => 420000 | .ij => 420000

private def slotPhantomTEmbed :
    TEmbed (IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ)
        LibsignalCiphertextWithSalt32)
      (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)) where
  emb | .inl t => .inl t | .inr _ => .inl 0
  cast | .inl _, a => a | .inr (.inl _), _ => none | .inr (.inr _), _ => none

private def multiFsPhantomTEmbed :
    TEmbed (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ))
      (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)) where
  emb | .inl t => .inl t | .inr ⟨_, q⟩ => .inr (.inr q)
  cast | .inl _, a => a | .inr ⟨_, _⟩, a => a

private abbrev f8LiftL (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ)
    {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ t) : ℕ :=
  liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
    (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
    (dynOpLen f8OpL) 200
    (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (f8Tbl (W := FsG Pt ℓ))
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)) c

private abbrev f8OpWExt {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t) : ℕ :=
  compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam))) c

private abbrev f8HmacExt {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t) : Prop :=
  CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam)) c

private abbrev rFSig :=
  FSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart)
    (Plain ℓ) CryptoVerification.LibsignalSession.LCt

private abbrev rHOps :=
  HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)

private abbrev rIprg :=
  (CryptoGames.PRG.Costed.prgIface (rFSig (ℓ := ℓ) (Pt := Pt))).withSamp
    (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)

private abbrev rImul :=
  CryptoGames.OTCCA.Costed.otccaIface (S := rFSig (ℓ := ℓ) (Pt := Pt))
    (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
    (lIdeal C clampedProtoSignalCodec ℓ encT) 1

private abbrev rIprgU := (rIprg (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)).withSamp FSU
private abbrev rImulU := (rImul (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)).withSamp FSU

private def rSLP : (rIprgU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)).smp.Samp → ℕ
  | .inl (.inl e) => nomatch e | .inl (.inr ()) => 4200 | .inr _ => 220

private def rSWP : (rIprgU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)).smp.Samp → ℕ
  | .inl (.inl e) => nomatch e | .inl (.inr ()) => 34000 | .inr _ => 0

private def rSLM : (rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)).smp.Samp → ℕ
  | .inl () => 4200 | .inr _ => 220

private def rSWM : (rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)).smp.Samp → ℕ
  | .inl () => 34000 | .inr _ => 0

private def rSSCM : (rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)).smp.Samp → ℕ
  | .inl () => 10 | .inr _ => 2

private def rSLCM : (rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)).smp.Samp → ℕ
  | .inl () => 1 | .inr _ => 0

private def rQWSlot (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey) :
    (rImul (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)).Tag → ℕ
  | .enc => slotOtccaLenSharp .enc | .dec => slotOtccaLenSharp .dec

private abbrev rIdealP {Δ} (a : Expr (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
    Δ (.prod .nat (.base .ad))) :
    Comp (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (rIprgU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) Δ (.base .ct) :=
  Comp.sample (I := rIprgU) (Sum.inl (Sum.inr ())) a

private abbrev rIdealM {Δ} (a : Expr (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
    Δ (.prod .nat (.base .ad))) :
    Comp (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) Δ (.base .ct) :=
  Comp.sample (I := rImulU) (Sum.inl ()) a

private abbrev rEncM {Δ} (iam : Expr (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
    Δ (.prod (.prod .nat (.base .ad)) (.base .msg))) :
    Comp (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) Δ (.base .ct) :=
  .bind (Comp.query (I := rImulU) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
    (.caseOpt (.var .zero) (rIdealM (.fst (exprWk1 iam))) (.ret (.var .zero)))

private abbrev rDecM {Δ} (iae : Expr (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
    Δ (.prod (.prod .nat (.base .ad)) (.base .ct))) :
    Comp (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) Δ (.opt (.base .msg)) :=
  Comp.query (I := rImulU) CryptoGames.OTCCA.Costed.OtccaTag.dec iae

private abbrev rQLCoin :
    (withOpQ (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
      (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
      (fun _ => none)).Tag → ℕ
  | .inl g₁ =>
    dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS g₁
  | .inr (.inl s) => nomatch s.2
  | .inr (.inr g₀) => nomatch g₀

private abbrev rQL100 :
    (withOpQ (slotOtccaTargetIface ℓ Pt) (slotPhantomTEmbed (ℓ := ℓ) (Pt := Pt))
      (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
      (fun _ => none)).Tag → ℕ
  | .inl g₁ =>
    dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS g₁
  | .inr (.inl s) => nomatch s.2
  | .inr (.inr _) => 100

local notation "rF8L" => f8LiftL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
  (encPt := encPt) (encT := encT) (lam := lam)
local notation "rF8W" => f8OpWExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
  (encPt := encPt) (encT := encT) (lam := lam)
local notation "rF8H" => f8HmacExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
  (encPt := encPt) (encT := encT) (lam := lam)
local notation "rHT" => HT (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart)
  (Plain ℓ) CryptoVerification.LibsignalSession.LCt
local notation "rAe" => lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf
local notation "rG" => lChainPRG C.F

omit [SampleableType Pt] in
private theorem liftStatic_liftFs_eq {Δ t} (e : Expr (atomicFsOps ℓ Pt C encT) Δ t) :
    liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e) =
      liftFsExprExt ℓ Pt C Dh encPt encT lam (liftStaticE e) := by
  induction e with
  | op o _ ih =>
    rcases o with _ | (_ | _) <;>
      (dsimp only [liftStaticE, liftFsExpr, liftFsExprExt]; exact congrArg (Expr.op _) ih)
  | _ => simp only [liftStaticE, liftFsExpr, liftFsExprExt, *]

omit [SampleableType Pt] in
private theorem smallEnv_swapFst2 (qTy : rHT) :
    SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
      (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)))
      (envSwapFst2 (S := atomicSig ℓ Pt)
        (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
        (a := mapTy hybBaseTy qTy) (b := hybSessStTy ℓ Pt) (r := .tbl (saltSlotStAtomTy ℓ Pt))) := by
  intro _ v; cases v with
  | zero =>
    exact ⟨rfl, by change tightExprLen _ (.var .zero) ≤ 15; dsimp only [tightExprLen]; omega,
      rfl, rfl⟩
  | succ w => cases w with
    | zero =>
      exact ⟨rfl, by change tightExprLen _ (.fst (.var (.succ .zero))) ≤ 15
                     dsimp only [tightExprLen]; omega, rfl, rfl⟩
    | succ w' => exact nomatch w'

omit [Zero Pt] [SampleableType Pt] in
private theorem slotSw_samp_liftLen :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
    let Eslot := slotPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
    let qLS := noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot
    (∀ s, liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLS
        ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤
      slotSwSampLSharp C encT s) ∧
    (∀ g, liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLS
        ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) ≤ 110) := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
  let Eslot := slotPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
  let qLS := noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot
  refine ⟨fun s => ?_, fun g => ?_⟩
  · rcases s with ⟨⟩ | s
    · exact qf_sampleIdeal pe _ Eslot qLS (fun _ => rfl)
        (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit)
        (fun b => by cases b <;> (change 4 + 200 + 0 ≤ 220; decide))
    · rcases s with _ | _ | b
      · change 4 + 200 + 0 ≤ 220; decide
      · change 4 + 200 + 0 ≤ 220; decide
      · cases b
        · exact qf_sampleMsgKey pe _ Eslot qLS (fun _ => rfl)
            (fun b' => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b') .unit)
            (fun b' => by cases b' <;> (change 4 + 200 + 0 ≤ 220; decide))
        · change 4 + 200 + 0 ≤ 220; decide
  · cases g <;> (
      dsimp only [slotSwMacroBundleExt, slotSwMacroBundle, liftStaticC, liftStaticE,
        liftCompLen, qLS, noQuerySlotQL, liftExprLen, qFree, tightExprLen]
      simp only [↓reduceIte]; omega)

private theorem slotOtcca_step_liftLen (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ)
    {Γ t} (c : Comp _ _ Γ t) (B : ℕ)
    (hB : qfCompLen swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110) c ≤ B) :
    rF8L chalLen (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) ≤ B := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
  let Eslot := slotPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
  let qLS := noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot
  obtain ⟨hSmp, hQry⟩ := slotSw_samp_liftLen (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  exact (liftCompLen_liftNoQuerySlotCompExt_le Eslot 200 chalLen _).trans
    ((liftCompLen_compilePureComp_le_qf (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) Eslot
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLS
      swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110)
      (fun o hq => (swOpMacroExt_qf pe o).1 hq) (fun o hq => (swOpMacroExt_qf pe o).2.1 hq)
      (fun o => (swOpMacroExt_qf pe o).2.2) hSmp hQry c).trans hB)

private theorem slotOtccaImplExt_liftLen_sharp (stage : Bool) (qSim : ℕ)
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) :
    ∀ g : OTCCATag,
      rF8L chalLen (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim g) ≤
        slotOtccaLenSharp g := fun g => by
  cases g with
  | enc =>
    have hL1 := slotOtcca_step_liftLen (Dh := Dh) (encPt := encPt) (lam := lam) chalLen _ 13900
      (slotSaltEncC_capsS (ℓ := ℓ) (Pt := Pt) C encT qSim).1
    dsimp only [f8LiftL, slotOtccaImplExt, slotOtccaLenSharp, liftCompLen] at hL1 ⊢
    erw [liftCompLen_renameM]
    simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
  | dec =>
    have hL1 := slotOtcca_step_liftLen (Dh := Dh) (encPt := encPt) (lam := lam) chalLen _ 11500
      (slotSaltDecC_capsS (ℓ := ℓ) (Pt := Pt) C encT stage qSim).1
    dsimp only [f8LiftL, slotOtccaImplExt, slotOtccaLenSharp, liftCompLen] at hL1 ⊢
    erw [liftCompLen_renameM]
    simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega

private theorem slotOtccaImplExt_opW_ops (hℓ : ℓ < 10 ^ 6) (stage : Bool) (qSim : ℕ) :
    ∀ g : OTCCATag,
      rF8W (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim g) ≤ 105000 ∧
      rF8H (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim g) := by
  have hId := opW_ops_sampleIdeal (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
    (I := slotOtccaTargetIface ℓ Pt)
    (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit)
    (fun b => by cases b <;> rfl) (fun b => by cases b <;> rfl)
  have hMK := opW_ops_sampleMsgKey (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
    (I := slotOtccaTargetIface ℓ Pt) (Γ := [.unit])
    (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit)
    (fun b => by cases b <;> rfl) (fun b => by cases b <;> trivial)
  have hSmp : ∀ s,
      compOpW (dynOpW (fsOpWS ℓ)) ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤
        slotSwSampWS C encT s ∧
      CompOps fsSmallHmacOpExt ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) := by
    intro s; rcases s with ⟨⟩ | s
    · exact ⟨(le_of_eq (compOpW_liftStaticC (dynOpW (fsOpWS ℓ)) _)).trans hId.1,
        compOps_liftStaticC (fun _ h => h) _ hId.2⟩
    · rcases s with _ | _ | b
      · exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
      · exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
      · cases b
        · exact ⟨(le_of_eq (compOpW_liftStaticC (dynOpW (fsOpWS ℓ)) _)).trans hMK.1.le,
            compOps_liftStaticC (fun _ h => h) _ hMK.2⟩
        · exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
  have hStep : ∀ {Γ t} (c : Comp _ _ Γ t),
      compOpW swOpWS c + compSQWeight (slotSwSampWS C encT) (fun _ => 0) c ≤ 100000 →
      rF8W (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
        (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) ≤ 100000 ∧
      rF8H (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
        (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) := fun c hW =>
    ⟨(compOpW_liftNoQuerySlotCompExt_le _).trans
      ((compOpW_compilePureComp_le (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (dynOpW (fsOpWS ℓ)) swOpWS (slotSwSampWS C encT) (fun _ => 0)
        (fun o => (swOpMacroExt_opW_ops hℓ o).1) (fun s => (hSmp s).1)
        (fun g => by cases g <;> rfl) c).trans hW),
     compOps_liftNoQuerySlotCompExt _ (compOps_compilePureComp
       (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) fsSmallHmacOpExt
       (fun o => (swOpMacroExt_opW_ops hℓ o).2) (fun s => (hSmp s).2)
       (fun g => by cases g <;> exact compOps_liftStaticC (fun _ h => h) _ trivial) c)⟩
  intro g; cases g with
  | enc =>
    obtain ⟨hW, hH⟩ := hStep _ (slotSaltEncC_capsS (ℓ := ℓ) (Pt := Pt) C encT qSim).2
    refine ⟨by dsimp only [f8OpWExt, slotOtccaImplExt, compOpW, exprOpW] at hW ⊢
               erw [compOpW_renameM]; omega,
      ⟨⟨trivial, trivial⟩, (compOps_renameM _ _).2 hH, trivial, trivial, trivial, trivial⟩⟩
  | dec =>
    obtain ⟨hW, hH⟩ := hStep _ (slotSaltDecC_capsS (ℓ := ℓ) (Pt := Pt) C encT stage qSim).2
    refine ⟨by dsimp only [f8OpWExt, slotOtccaImplExt, compOpW, exprOpW] at hW ⊢
               erw [compOpW_renameM]; omega,
      ⟨⟨trivial, trivial⟩, (compOps_renameM _ _).2 hH, trivial, trivial, trivial, trivial⟩⟩

omit [Zero Pt] [SampleableType Pt] in
private theorem routerQueryMacroExt_common_steps :
    let Ip := rIprgU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
    let Im := rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
    let qws := rQWSlot ℓ Pt C encT
    IdealSpec (I := Ip) rAe rG rSLP rSWP (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 1) rIdealP ∧
    EncSpec (I := Ip) rAe rG rSLP rSWP (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 1) (some (fun x => rIdealP (.fst x))) ∧
    DecSpec (I := Ip) rAe rG rSLP rSWP (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 1) (some (fun _ => .ret .none)) ∧
    IdealSpec (I := Im) rAe rG rSLM rSWM rSSCM (fun _ => 110) (fun _ => 0) qws (fun _ => 2)
      rIdealM ∧
    EncSpec (I := Im) rAe rG rSLM rSWM rSSCM (fun _ => 110) (fun _ => 0) qws (fun _ => 2)
      (some rEncM) ∧
    DecSpec (I := Im) rAe rG rSLM rSWM rSSCM (fun _ => 110) (fun _ => 0) qws (fun _ => 2)
      (some rDecM) := by
  have hFstQf : ∀ {Δ a b}
      (x : Expr (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) Δ (.prod a b)),
      qfExprLen hybOpQ hybOpT hybOpM (.fst x) ≤ qfExprLen hybOpQ hybOpT hybOpM x + 21 := by
    intro _ _ _ x
    change (if exprQFree hybOpQ x = true then tightExprLen hybOpT x + 9
      else qfExprLen hybOpQ hybOpT hybOpM x + 21) ≤ _
    split_ifs with hq
    · rw [qfExprLen_of_qFree_eq hybOpQ hybOpT hybOpM x hq]; omega
    · omega
  refine ⟨fun e => ⟨by change qfExprLen _ _ _ e + 4200 + 6 ≤ _; omega,
      by change exprOpW _ e + 34000 ≤ _; exact le_rfl, le_rfl, by show 1 + 1 ≤ 11; decide,
      le_rfl, Nat.le_add_right _ _⟩, ?_, ?_,
    fun e => ⟨by change qfExprLen _ _ _ e + 4200 + 6 ≤ _; omega,
      by change exprOpW _ e + 34000 ≤ _; exact le_rfl, le_rfl, by show 1 + 10 ≤ 11; decide,
      le_rfl, Nat.le_add_right _ _⟩, ?_, ?_⟩
  · intro _ h _ e; cases h; have := hFstQf e
    exact ⟨by change qfExprLen _ _ _ (.fst e) + 4200 + 6 ≤ _; omega,
      by change exprOpW _ e + 34000 ≤ _; omega, Nat.zero_le _, by show 1 + 1 ≤ 17; decide,
      le_rfl, by show exprVarCount e + exprOpW _ e ≤ _; omega⟩
  · intro _ h _ _; cases h
    exact ⟨by show 4 ≤ _ + 150; omega, Nat.zero_le _, Nat.zero_le _,
      by show 1 + 0 ≤ 5; decide, le_rfl, Nat.zero_le _⟩
  · intro _ h Δ e; cases h
    let ρ : ∀ ⦃u⦄, Var Δ u → Var (.opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) u :=
      fun _ v => .succ v
    have hR := qfExprLen_renameM hybOpQ hybOpT hybOpM ρ e
    have hFst := (hFstQf (Expr.renameM ρ e)).trans (by rw [hR])
    have hRV := exprVarCount_renameM ρ e
    have hRO := exprOpW_renameM hybOpVarS ρ e
    have hRW := exprOpW_renameM hybOpWS ρ e
    refine ⟨?_, ?_, by show 14400 + (0 + 0) ≤ 14400; omega, by show 5 + 12 ≤ 17; decide,
      le_rfl, ?_⟩
    · dsimp only [qfCompLen, exprWk1]
      exact (by omega : (qfExprLen hybOpQ hybOpT hybOpM e + 110 + 6) +
        (6 + (qfExprLen hybOpQ hybOpT hybOpM (Expr.renameM ρ e).fst + 4200 + 6) + 6 + 21) + 6 ≤
        2 * qfExprLen hybOpQ hybOpT hybOpM e + 4550)
    · dsimp only [compOpW, exprOpW, compSQWeight, exprWk1]
      exact (by rw [hRW]; omega :
        exprOpW hybOpWS e + (0 + exprOpW hybOpWS (Expr.renameM ρ e) + 0) + (0 + (34000 + 0)) ≤
        2 * exprOpW hybOpWS e + 34000)
    · dsimp only [compVarCount, exprVarCount, compOpW, exprOpW, exprWk1]
      exact (by rw [hRV, hRO]; omega :
        (exprVarCount e + (1 + exprVarCount (Expr.renameM ρ e) + 1)) +
        (exprOpW hybOpVarS e + (0 + exprOpW hybOpVarS (Expr.renameM ρ e) + 0)) ≤
        2 * (exprVarCount e + exprOpW hybOpVarS e) + 30)
  · intro _ h _ e; cases h
    exact ⟨by change qfExprLen _ _ _ e + 110 + 6 ≤ _; omega, by change exprOpW _ e + 0 ≤ _; omega,
      by show 12000 ≤ 12000; exact le_rfl, by show 1 + 2 ≤ 5; decide, le_rfl, Nat.le_add_right _ _⟩

private theorem router_wrapL {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'}
    {I' : Iface S' T'} {a b t : Ty S'} (qOp : O'.Op → Bool) (tOpL mOpL : O'.Op → ℕ)
    (sL : I'.smp.Samp → ℕ) (qL : I'.Tag → ℕ) (c : Comp O' I' [.prod a b, a, b] t) :
    qfCompLen qOp tOpL mOpL sL qL (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) ≤
      qfCompLen qOp tOpL mOpL sL qL c + 50 := by
  dsimp only [qfCompLen]; simp only [qfExprLen, exprQFree, tightExprLen, Bool.and_true, ↓reduceIte]
  omega

private theorem router_wrap1L {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'}
    {I' : Iface S' T'} {a b t : Ty S'} (qOp : O'.Op → Bool) (tOpL mOpL : O'.Op → ℕ)
    (sL : I'.smp.Samp → ℕ) (qL : I'.Tag → ℕ) (c : Comp O' I' [b, a, b] t) :
    qfCompLen qOp tOpL mOpL sL qL (.bind (.ret (.var (.succ .zero))) c) ≤
      qfCompLen qOp tOpL mOpL sL qL c + 20 := by
  dsimp only [qfCompLen]; simp only [qfExprLen, exprQFree, tightExprLen, ↓reduceIte]
  omega

omit [Zero Pt] [SampleableType Pt] in
private theorem router_prgSmpL :
    ∀ s, liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
        (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
        (fun _ => none) (dynOpLen fsOpLenS) 200
        (rQLCoin (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
        ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤
      rSLP (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) s := by
  intro s; rcases s with (e | ⟨⟩) | s
  · exact nomatch e
  · exact qf_sampleIdeal (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) _ _ rQLCoin (fun _ => rfl)
      (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (.base b) .unit)
      (fun b => by cases b <;> (change 4 + 200 + 0 ≤ 220; decide))
  · rcases s with _ | _ | b <;>
      first | (change 4 + 200 + 0 ≤ 220; decide) | (cases b <;> (change 4 + 200 + 0 ≤ 220; decide))

omit [Zero Pt] [SampleableType Pt] in
private theorem router_multiSmpL :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
    let Eslot := slotPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
    ∀ s,
      liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot (dynOpQTbl (fsTbl ℓ Pt pe C encT))
          (fun _ => none) (dynOpLen fsOpLenS) 200
          (rQL100 (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
          ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ rSLM s ∧
      compQWeight slotOtccaLenSharp ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = 0 ∧
      compSmallCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) + 1 ≤ rSSCM s ∧
      compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = rSLCM s ∧
      compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ 2 * rSSCM s := by
  intro pe Eslot s; rcases s with u | s
  · cases u
    refine ⟨qf_sampleIdeal pe _ Eslot rQL100 (fun _ => rfl)
        (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit)
        (fun b => by cases b <;> (change 4 + 200 + 0 ≤ 220; decide)),
      rfl, by dsimp only [multiMacroBundleExt, multiMacroBundle]; erw [compSmallCtrlNodes_liftStaticC]
              dsimp only [sampleIdealComp, sampleU64Comp, compSmallCtrlNodes, rSSCM]; omega,
      rfl, ?_⟩
    change compVarCount (liftStaticC (sampleIdealComp ℓ Pt C encT
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit))) ≤ 2 * 10
    rw [compVarCount_liftStaticC]
    dsimp only [sampleIdealComp, sampleU64Comp, saltOfSlotAdExpr, lHeaderExpr, pkLitExpr,
      signalEncodeSerOnlyExpr, idKeyLitExpr, exprWkTop1, opPure, opSym, opPtEncPk]
    simp only [compVarCount, exprVarCount, exprVarCount_renameM]; omega
  · have hBase : ∀ {Γ} (s0 : (slotOtccaTargetIface ℓ Pt).smp.Samp),
        let c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ _ :=
          Comp.sample (I := slotOtccaTargetIface ℓ Pt) s0 .unit
        liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot (dynOpQTbl (fsTbl ℓ Pt pe C encT))
            (fun _ => none) (dynOpLen fsOpLenS) 200 rQL100 (liftStaticC c) ≤ 220 ∧
        compQWeight slotOtccaLenSharp (liftStaticC c) = 0 ∧
        compSmallCtrlNodes (liftStaticC c) + 1 ≤ 2 ∧
        compLoopCtrlNodes (liftStaticC c) = 0 ∧ compVarCount (liftStaticC c) ≤ 4 := fun _ =>
      ⟨by dsimp only [liftStaticC, liftStaticE, liftCompLen, Option.isSome]
          simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]
          omega,
       rfl, by dsimp only [liftStaticC, compSmallCtrlNodes]; omega, rfl,
       by dsimp only [liftStaticC, liftStaticE, compVarCount, exprVarCount]; omega⟩
    rcases s with _ | _ | b <;> first | exact hBase _ | (cases b <;> exact hBase _)

omit [Zero Pt] [SampleableType Pt] in
private theorem router_multiQryL :
    let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
    let Eslot := slotPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
    ∀ g,
      liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot (dynOpQTbl (fsTbl ℓ Pt pe C encT))
          (fun _ => none) (dynOpLen fsOpLenS) 200
          (rQL100 (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
          ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) ≤ 110 ∧
      compQWeight slotOtccaLenSharp ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) =
        rQWSlot ℓ Pt C encT g ∧
      compSmallCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) + 1 = 2 ∧
      compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = 0 ∧
      compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = 1 := fun g => by
  cases g <;> exact ⟨by
      dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, liftStaticE,
        liftCompLen, rQL100, liftExprLen, qFree, tightExprLen]; simp only [↓reduceIte]; omega,
    rfl, by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, compSmallCtrlNodes],
    rfl, by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, liftStaticE,
      compVarCount, exprVarCount]⟩

omit [Zero Pt] [SampleableType Pt] in
private theorem router_sqVar_le {O' : Ops _} {Γ t}
    (c : Comp O' (rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) Γ t) :
    compSQWeight (fun s => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
      (fun g' => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g')) c ≤
    2 * compSQWeight rSSCM (fun _ => 2) c := by
  induction c with
  | ret _ => exact Nat.zero_le _
  | sample s _ =>
    have := (router_multiSmpL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) s).2.2.2.2
    simp only [compSQWeight]; omega
  | query g' _ =>
    have := (router_multiQryL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) g').2.2.2.2
    simp only [compSQWeight]; omega
  | _ => dsimp only [compSQWeight]; omega

omit [Zero Pt] [SampleableType Pt] in
private theorem compQWeight_rQWSlot_div {Γ t}
    (c : Comp (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) Γ t) :
    12000 * compQWeight (I := rImulU) (fun _ => 1) c ≤
      compQWeight (I := rImulU) (rQWSlot ℓ Pt C encT) c := by
  induction c with
  | query g _ => cases g <;> (dsimp only [compQWeight, rQWSlot, slotOtccaLenSharp]; omega)
  | _ => dsimp only [compQWeight]; omega

private theorem router_realLiftL (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) {Γ t} {L0 : ℕ}
    (src : Comp (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (rIprgU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) Γ t)
    (hL0 : qfCompLen hybOpQ hybOpT hybOpM rSLP (fun _ => 0) src ≤ L0) :
    rF8L chalLen (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
      (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤ L0 := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
  dsimp only [f8LiftL]; rw [liftCompLen_liftFsCoinCompExt]
  exact (le_of_eq (congrArg (fun f =>
      liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 f _)
    (funext fun g => by
      rcases g with _ | (s | g₀)
      · rfl
      · exact nomatch s.2
      · exact nomatch g₀))).trans
    ((liftCompLen_compilePureComp_le_qf (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
      (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 rQLCoin
      hybOpQ hybOpT hybOpM rSLP (fun _ => 0)
      (fun o hq => (hybOpMacroExt_qf pe o).1 hq) (fun o hq => (hybOpMacroExt_qf pe o).2.1 hq)
      (fun o => (hybOpMacroExt_qf pe o).2.2.1) router_prgSmpL (fun g => nomatch g) src).trans hL0)

private theorem router_slotLiftL (stage : Bool) (qSim : ℕ)
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) {qTy rTy : rHT} {L0 QL0 SC0 LC0 V0 : ℕ}
    (src : Comp (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) [qTy, stTy] (.prod rTy stTy))
    (hL0 : qfCompLen hybOpQ hybOpT hybOpM rSLM (fun _ => 110) src ≤ L0)
    (hQ0 : compQWeight (I := rImulU) (rQWSlot ℓ Pt C encT) src ≤ QL0)
    (hSC0 : compSmallCtrlNodes src + compSQWeight rSSCM (fun _ => 2) src ≤ SC0)
    (hLC0 : compLoopCtrlNodes src + compSQWeight rSLCM (fun _ => 0) src ≤ LC0)
    (hV0 : compVarCount src + compOpW hybOpVarS src +
      compSQWeight (fun s => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
        (fun g => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) src ≤ V0) :
    rF8L chalLen (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam stage qSim
      (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤
      L0 + QL0 + 9 * V0 + 105 * SC0 + 915 * LC0 + 300 := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
  let Eslot := slotPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
  let cMid := liftFsSlotCompExt ℓ Pt C Dh encPt encT lam
    (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)
  have hSmp := router_multiSmpL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hQry := router_multiQryL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hSubL := liftCompLen_substQueryComp_sharp
    (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
    Eslot (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
    (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (fun _ => rfl)
    (dynOpLen f8OpL) (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam))) 200
    (fun | .inl g₁ => dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ)) g₁
         | .inr (.inl s) => nomatch s.2 | .inr (.inr _) => 100)
    (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
    (fun _ => rfl) (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
    (fun s _ e => by
      rcases s with _ | _ | b
      · dsimp only [liftBaseSampExt, liftCompLen, ptStbl, Option.isSome]
        simp only [Bool.false_eq_true, ↓reduceDIte]; omega
      · dsimp only [liftBaseSampExt, liftCompLen, ptStbl, Option.isSome]
        simp only [Bool.false_eq_true, ↓reduceDIte]; omega
      · cases b <;> (
          dsimp only [liftBaseSampExt, liftCompLen, ptStbl, Option.isSome]
          simp only [Bool.false_eq_true, ↓reduceDIte]; omega))
    (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim) slotOtccaLenSharp
    (slotOtccaImplExt_liftLen_sharp stage qSim chalLen) 15 le_rfl (smallEnv_swapFst2 qTy)
    (by rw [liftExprLen_of_qFree _ _ _
          (Expr.snd (Expr.var (Γ := [mapTy hybBaseTy qTy, slotSessStTy ℓ Pt]) (.succ .zero))) rfl]
        dsimp only [tightExprLen]; omega) cMid
  have hMidL : liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
      (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (dynOpLen f8OpL) 200
      (fun | .inl g₁ => dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ)) g₁
           | .inr (.inl s) => nomatch s.2 | .inr (.inr _) => 100) cMid ≤ L0 := by
    dsimp only [cMid]
    have hL1 := liftCompLen_liftFsSlotCompExt (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ)
      (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) Eslot 200 (fun _ => 100)
      (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)
    refine (le_of_eq ((congrArg (fun f => liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (dynOpLen f8OpL) 200 f _)
      (funext fun g => by rcases g with _ | s | _ <;> first | rfl | exact nomatch s.2)).trans hL1)).trans ?_
    exact (le_of_eq (congrArg (fun f => liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 f _)
      (funext fun g => by rcases g with _ | s | _ <;> first | rfl | exact nomatch s.2))).trans
      ((liftCompLen_compilePureComp_le_qf (multiMacroBundleExt (Pt := Pt) ℓ C encT) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 rQL100
        hybOpQ hybOpT hybOpM rSLM (fun _ => 110)
        (fun o hq => (hybOpMacroExt_qf pe o).1 hq) (fun o hq => (hybOpMacroExt_qf pe o).2.1 hq)
        (fun o => (hybOpMacroExt_qf pe o).2.2.1)
        (fun s => (hSmp s).1) (fun g => (hQry g).1) src).trans hL0)
  have hMidQ : compQWeight slotOtccaLenSharp cMid ≤ QL0 := by
    dsimp only [cMid]; rw [compQWeight_liftFsSlotCompExt, compQWeight_compilePureComp]
    rw [congrArg (fun f => compSQWeight f _ src) (funext fun s => (hSmp s).2.1),
        congrArg (fun f => compSQWeight _ f src) (funext fun g => (hQry g).2.1)]
    exact (compSQWeight_eq_qWeight (I := rImulU) (fun _ => rfl) src).trans_le hQ0
  have hMidSC : compSmallCtrlNodes cMid ≤ SC0 := by
    dsimp only [cMid]; rw [compSmallCtrlNodes_liftFsSlotCompExt, compSmallCtrlNodes_compilePureComp]
    exact (Nat.add_le_add_left (compSQWeight_mono (fun s => (hSmp s).2.2.1)
      (fun g => le_of_eq (hQry g).2.2.1) src) _).trans hSC0
  have hMidLC : compLoopCtrlNodes cMid ≤ LC0 := by
    dsimp only [cMid]; rw [compLoopCtrlNodes_liftFsSlotCompExt, compLoopCtrlNodes_compilePureComp]
    rw [congrArg (fun f => compSQWeight f _ src) (funext fun s => (hSmp s).2.2.2.1),
        congrArg (fun f => compSQWeight _ f src) (funext fun g => (hQry g).2.2.2.1)]
    exact hLC0
  have hMidV : compVarCount cMid ≤ V0 := by
    dsimp only [cMid]; rw [compVarCount_liftFsSlotCompExt, compVarCount_compilePureComp]
    exact (Nat.add_le_add_right (Nat.add_le_add_left
      (TightAdviceCore.compOpW_mono (fun o => (hybOpMacroExt_qf pe o).2.2.2.2.1) src) _) _).trans hV0
  have hSubLBound := hSubL.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    hMidL hMidQ) (Nat.mul_le_mul_left 9 hMidV)) (Nat.mul_le_mul_left 105 hMidSC))
    (Nat.mul_le_mul_left 915 hMidLC))
  dsimp only [cMid] at hSubLBound; dsimp only [f8LiftL, liftSlotHybStepExt, liftCompLen]
  simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
  refine (Nat.add_le_add_right (Nat.add_le_add_right hSubLBound _) _).trans ?_; omega

private theorem router_wrap_slotLiftL (stage : Bool) (qSim : ℕ)
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) {qTy rTy : rHT} {L0 W0 Q0 SC0 LC0 SQ0 V0 : ℕ}
    (body : Comp (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      [.prod qTy stTy, qTy, stTy] (.prod rTy stTy))
    (hB : HybCap rAe rG rSLM rSWM rSSCM (fun _ => 110) (fun _ => 0) (rQWSlot ℓ Pt C encT)
      (fun _ => 2) L0 W0 Q0 SC0 LC0 V0 body)
    (hSQ : compSQWeight rSLCM (fun _ => 0) body ≤ SQ0) :
    rF8L chalLen (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam stage qSim
      (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT)
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))) ≤
      (L0 + 50) + Q0 + 9 * ((V0 + 2) + 2 * SC0) + 105 * (SC0 + 2) + 915 * (LC0 + SQ0) + 300 := by
  obtain ⟨hl, _, hq, hsc, hlc, hv⟩ := hB
  refine router_slotLiftL stage qSim chalLen _
    ((router_wrapL _ _ _ _ _ body).trans (Nat.add_le_add_right hl 50))
    ((Nat.zero_add _).le.trans hq) ?_ ?_ ?_
  · dsimp only [compSmallCtrlNodes, compSQWeight]; omega
  · dsimp only [compLoopCtrlNodes, compSQWeight]; omega
  · have h1 : compVarCount (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body) +
        compOpW hybOpVarS (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body) ≤
        V0 + 2 := by dsimp only [compVarCount, exprVarCount, compOpW, exprOpW]; omega
    have h2 := router_sqVar_le (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
      (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body)
    have h3 : compSQWeight rSSCM (fun _ => 2)
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body) ≤ SC0 := by
      dsimp only [compSQWeight]; omega
    omega

private theorem router_initL (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) :
    rF8L chalLen (initRealSessCompExt ℓ Pt C Dh encPt encT lam) ≤ 700 ∧
    rF8L chalLen (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) ≤ 700 :=
  ⟨by dsimp only [f8LiftL, initRealSessCompExt, initHybSessStExprExt, initHSE, compilePureExpr,
        liftFsExprExt, liftCompLen, ptStbl, Option.isSome]
      simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen,
        Bool.and_true, ↓reduceIte]; omega,
   by dsimp only [f8LiftL, initSlotSessCompExt, initHybSessStExprExt, emptySaltSlotAtomExpr,
        liftStaticE, initHSE, compilePureExpr, liftFsExprExt, liftCompLen, ptStbl, Option.isSome]
      simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen,
        Bool.and_true, ↓reduceIte]; omega⟩

omit [SampleableType Pt] in
private theorem router_pubL {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (hqc : exprQFree fsQOp cV = true) (hhc : ExprOps fsSmallHmacOp cV)
    (htc : tightExprLen fsOpLenS cV ≤ 50) :
    liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)))
      (dynOpLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)))
      (dynOpQL (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam))
        (f8OpQL (W := FsG Pt ℓ) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam)))
      (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (lPubOfExpr ℓ Pt C encT cV))) ≤ 1450 := by
  rw [liftStatic_liftFs_eq, liftExprLen_liftFsExprExt,
      liftExprLen_fsExt_eq_qf, qfExprLen_liftStaticE_fs]
  obtain ⟨hqp, htp, _, _⟩ := rMacro_lPubOf (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) cV hqc hhc
  unfold qfExprLen; simp only [hqp, ↓reduceIte]; omega

private theorem router_mapL (qTag : FSAEADTag) (sTy : Ty (atomicSig ℓ Pt)) :
    let Γm : List (Ty (atomicSig ℓ Pt)) :=
      [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) sTy, .prod fig8PubAdT lctT, sTy,
        .opt sTy, lpubT, (fsaeadHeaderIface ℓ Pt).dom qTag, .prod .bool (.opt sTy)]
    let e := liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm) (.var .zero)
      (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    tightExprLen (dynOpLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam))) e ≤ 400 ∧
    qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam))) e = true :=
  ⟨by rw [tightExprLen_liftStaticE_f8]
      simp only [mapRrWithPubExpr, exprWk1, tightExprLen, tightExprLen_renameM]; omega,
   by rw [qFree_liftStaticE_f8]
      simp only [mapRrWithPubExpr, exprWk1, qFree, qFree_renameM, Bool.and_self]⟩

local macro "close_rtr_trChL" stg:ident "," hIR:ident "," hIS:ident ","
    hR:ident "," hS:ident : tactic =>
  `(tactic| (
    cases $stg:ident <;> (
      simp only [Bool.false_eq_true, ↓reduceIte] at $hR:ident
      dsimp only [f8LiftL, routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
        toFsTag, routerQLenCapSharpVal] at $hIR:ident $hIS:ident $hR:ident $hS:ident ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
        dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]; omega)))

local macro "close_rtr_dlIjL" g:term "," stg:ident "," hIR:ident "," hIS:ident ","
    hR:ident "," hS:ident "," hq:ident "," chL:ident : tactic =>
  `(tactic| (
    have hPR := router_pubL (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (Γ := [(fsaeadHeaderIface ℓ Pt).dom $g, .prod .bool (.opt (hybSessStTy ℓ Pt))])
      (.snd (.snd (.var .zero))) rfl trivial (by dsimp only [tightExprLen]; omega)
    have hPS := router_pubL (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (Γ := [(fsaeadHeaderIface ℓ Pt).dom $g, .prod .bool (.opt (slotSessStTy ℓ Pt))])
      (.snd (.snd (.var .zero))) rfl trivial (by dsimp only [tightExprLen]; omega)
    have hMR := router_mapL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) $g (hybSessStTy ℓ Pt)
    have hMS := router_mapL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) $g (slotSessStTy ℓ Pt)
    cases $stg:ident <;> (
      simp only [Bool.false_eq_true, ↓reduceIte] at $hR:ident
      dsimp only [f8LiftL, routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
        toFsTag, routerQLenCapSharpVal] at $hIR:ident $hIS:ident $hR:ident $hS:ident ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
        dynTagQL_f8WithChalLen_inl]
      have hMR' := hMR.1; have hMS' := hMS.1; have hMQ1 := hMR.2; have hMQ2 := hMS.2
      simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, hMQ1, hMQ2, ↓reduceIte]
      have := $hq (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (liftStaticE (liftFsExpr (Dh := Dh)
        (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
          (Γ := [(fsaeadHeaderIface ℓ Pt).dom $g, .prod .bool (.opt (hybSessStTy ℓ Pt))])
          (.snd (.snd (.var .zero)))))))
      have := $hq (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (liftStaticE (liftFsExpr (Dh := Dh)
        (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
          (Γ := [(fsaeadHeaderIface ℓ Pt).dom $g, .prod .bool (.opt (slotSessStTy ℓ Pt))])
          (.snd (.snd (.var .zero)))))))
      have hQChal : dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) (fsaeadHeaderIface ℓ Pt) $chL)
          (.inr (.inr $g)) = $chL $g := rfl
      rw [hQChal]; omega)))

private theorem router_liftLen_trCh (stage la : Bool) (j qR : ℕ)
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) (hCh : ∀ g, chalLen g ≤ 1100) :
    rF8L chalLen (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .tr) ≤
      routerQLenCapSharpVal .tr ∧
    rF8L chalLen (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .ch) ≤
      routerQLenCapSharpVal .ch := by
  let N := authHopCutoff maxForwardJumps qR la; let qSim := 2 * qR + 4
  let jPosR := if stage then N else 0; let mSlotR := if stage then N else 0
  obtain ⟨hInitR, hInitS⟩ := router_initL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) chalLen
  obtain ⟨hIdP, hSpecP, _, hIdM, hSpecM, _⟩ :=
    routerQueryMacroExt_common_steps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hR := rHyb_trCh_caps rAe rG (I₀ := rIprg) (sL := rSLP) (sW := rSWP) (sSC := fun _ => 1)
    (qL := fun _ => 0) (qW := fun _ => 0) (qQ := fun _ => 0) (qSC := fun _ => 1)
    (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps jPosR mSlotR _ hIdP _ hSpecP
  have hS := rHyb_trCh_caps rAe rG (I₀ := rImul) (sL := rSLM) (sW := rSWM) (sSC := rSSCM)
    (qL := fun _ => 110) (qW := fun _ => 0) (qQ := rQWSlot ℓ Pt C encT) (qSC := fun _ => 2)
    (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps N N _ hIdM _ hSpecM
  have hSQ := compSQWeight_trCh_le rAe rG (I₀ := rImul) (sW := rSLCM) (fun _ => rfl)
    maxForwardJumps N N rIdealM rEncM (fun _ => rfl) (fun _ => rfl)
  constructor
  · have hChG := hCh .tr
    have hRL : rF8L chalLen (realTrStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) ≤ 27000 + 50 :=
      router_realLiftL chalLen _ ((router_wrapL _ _ _ _ _ _).trans (Nat.add_le_add_right
        (hR [.prod (.base .ad) (.base .msg), stTy]).1.1 50))
    have hSL : rF8L chalLen (slotTrStepExt ℓ Pt C Dh encPt encT lam stage qSim N) ≤
        (27000 + 50) + 14400 + 9 * ((320 + 2) + 2 * 85) + 105 * (85 + 2) + 915 * (2 + 3) + 300 :=
      router_wrap_slotLiftL stage qSim chalLen _ (hS [.prod (.base .ad) (.base .msg), stTy]).1
        (hSQ [.prod (.base .ad) (.base .msg), stTy]).1
    dsimp only [N, qSim, jPosR, mSlotR] at hRL hSL
    close_rtr_trChL stage, hInitR, hInitS, hRL, hSL
  · have hChG := hCh .ch
    have hRL : rF8L chalLen (realChStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) ≤ 27500 + 50 :=
      router_realLiftL chalLen _ ((router_wrapL _ _ _ _ _ _).trans (Nat.add_le_add_right
        (hR [.prod (.base .ad) (.prod (.base .msg) (.base .msg)), stTy]).2.1 50))
    have hSL : rF8L chalLen (slotChStepExt ℓ Pt C Dh encPt encT lam stage qSim N) ≤
        (27500 + 50) + 14400 + 9 * ((320 + 2) + 2 * 90) + 105 * (90 + 2) + 915 * (2 + 3) + 300 :=
      router_wrap_slotLiftL stage qSim chalLen _
        (hS [.prod (.base .ad) (.prod (.base .msg) (.base .msg)), stTy]).2
        (hSQ [.prod (.base .ad) (.prod (.base .msg) (.base .msg)), stTy]).2
    dsimp only [N, qSim, jPosR, mSlotR] at hRL hSL
    close_rtr_trChL stage, hInitR, hInitS, hRL, hSL

private theorem router_liftLen_csCr (stage la : Bool) (j qR : ℕ)
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) (hCh : ∀ g, chalLen g ≤ 1100) :
    rF8L chalLen (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .cs) ≤
      routerQLenCapSharpVal .cs ∧
    rF8L chalLen (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .cr) ≤
      routerQLenCapSharpVal .cr := by
  let qSim := 2 * qR + 4
  obtain ⟨hInitR, hInitS⟩ := router_initL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) chalLen
  constructor
  · have hChG := hCh .cs
    have hlR := (rHyb_corruptSender_caps rAe rG
      (I₀ := rIprg (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (sL := rSLP) (sW := rSWP) (qL := fun _ => 0) (qW := fun _ => 0)
      (fun _ => le_rfl) (fun _ => rfl) qSim la [.unit, stTy]).1
    have hRL : rF8L chalLen (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la) ≤ 6500 + 20 :=
      router_realLiftL chalLen _ ((router_wrap1L _ _ _ _ _ _).trans (Nat.add_le_add_right hlR 20))
    dsimp only [qSim] at hRL
    cases stage <;> (
      dsimp only [f8LiftL, routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
        slotCsStepExt, toFsTag, routerQLenCapSharpVal] at hInitR hInitS hRL ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
        dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]; omega)
  · have hChG := hCh .cr
    cases stage <;> (
      dsimp only [f8LiftL, routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
        realCrStep, slotCrStep, liftStaticC, liftStaticE, toFsTag,
        routerQLenCapSharpVal] at hInitR hInitS ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
        dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]; omega)

private theorem router_liftLen_dlIj (stage la : Bool) (j qR : ℕ)
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) (hCh : ∀ g, chalLen g ≤ 1100) :
    rF8L chalLen (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .dl) ≤
      routerQLenCapSharpVal .dl ∧
    rF8L chalLen (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .ij) ≤
      routerQLenCapSharpVal .ij := by
  let N := authHopCutoff maxForwardJumps qR la; let qSim := 2 * qR + 4
  let jPosR := if stage then N else 0; let mSlotR := if stage then N else 0
  obtain ⟨hInitR, hInitS⟩ := router_initL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) chalLen
  obtain ⟨_, _, hDecP, _, _, hDecM⟩ :=
    routerQueryMacroExt_common_steps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hR := rHyb_dlIj_caps rAe rG (I₀ := rIprg) (sL := rSLP) (sW := rSWP) (sSC := fun _ => 1)
    (qL := fun _ => 0) (qW := fun _ => 0) (qQ := fun _ => 0) (qSC := fun _ => 1)
    (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps qSim jPosR mSlotR la _ hDecP
  have hS := rHyb_dlIj_caps rAe rG (I₀ := rImul) (sL := rSLM) (sW := rSWM) (sSC := rSSCM)
    (qL := fun _ => 110) (qW := fun _ => 0) (qQ := rQWSlot ℓ Pt C encT) (qSC := fun _ => 2)
    (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps qSim N N la _ hDecM
  have hSQ := compSQWeight_dlIj_zero rAe rG (I₀ := rImul) (sW := rSLCM) (fun _ => rfl)
    maxForwardJumps qSim N N la rDecM (fun _ => rfl)
  have hqP : ∀ b : Bool, (if b = true then 21 else 33) ≤ 33 := fun b => by cases b <;> simp
  constructor
  · have hChG := hCh .dl
    have hRL : rF8L chalLen (realDlStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) ≤
        34300 + 50 :=
      router_realLiftL chalLen _ ((router_wrapL _ _ _ _ _ _).trans (Nat.add_le_add_right
        (hR [.prod (.base .ad) (.prod .nat (.base .ct)), stTy]).1.1 50))
    have hSL : rF8L chalLen (slotDlStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) ≤
        (34300 + 50) + 24000 + 9 * ((660 + 2) + 2 * 105) + 105 * (105 + 2) + 915 * (4 + 0) + 300 :=
      router_wrap_slotLiftL stage qSim chalLen _
        (hS [.prod (.base .ad) (.prod .nat (.base .ct)), stTy]).1
        (le_of_eq (hSQ [.prod (.base .ad) (.prod .nat (.base .ct)), stTy]).1)
    dsimp only [N, qSim, jPosR, mSlotR] at hRL hSL
    close_rtr_dlIjL FSAEADTag.dl, stage, hInitR, hInitS, hRL, hSL, hqP, chalLen
  · have hChG := hCh .ij
    have hRL : rF8L chalLen (realIjStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) ≤
        32800 + 50 :=
      router_realLiftL chalLen _ ((router_wrapL _ _ _ _ _ _).trans (Nat.add_le_add_right
        (hR [.prod (.base .ad) (.prod .nat (.base .ct)), stTy]).2.1 50))
    have hSL : rF8L chalLen (slotIjStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) ≤
        (32800 + 50) + 24000 + 9 * ((650 + 2) + 2 * 105) + 105 * (105 + 2) + 915 * (4 + 0) + 300 :=
      router_wrap_slotLiftL stage qSim chalLen _
        (hS [.prod (.base .ad) (.prod .nat (.base .ct)), stTy]).2
        (le_of_eq (hSQ [.prod (.base .ad) (.prod .nat (.base .ct)), stTy]).2)
    dsimp only [N, qSim, jPosR, mSlotR] at hRL hSL
    close_rtr_dlIjL FSAEADTag.ij, stage, hInitR, hInitS, hRL, hSL, hqP, chalLen

private theorem routerQueryMacroExt_liftLen_sharp_val (stage la : Bool) (j qR : ℕ)
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) (hCh : ∀ g, chalLen g ≤ 1100) (g : FSHdrTag) :
    rF8L chalLen (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) ≤
      routerQLenCapSharpVal g := by
  cases g with
  | tr => exact (router_liftLen_trCh stage la j qR chalLen hCh).1
  | ch => exact (router_liftLen_trCh stage la j qR chalLen hCh).2
  | cs => exact (router_liftLen_csCr stage la j qR chalLen hCh).1
  | cr => exact (router_liftLen_csCr stage la j qR chalLen hCh).2
  | dl => exact (router_liftLen_dlIj stage la j qR chalLen hCh).1
  | ij => exact (router_liftLen_dlIj stage la j qR chalLen hCh).2

private theorem router_realWO (hℓ : ℓ < 10 ^ 6) {Γ t} {W0 : ℕ}
    (src : Comp (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (rIprgU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) Γ t)
    (hW : compOpW hybOpWS src + compSQWeight rSWP (fun _ => 0) src ≤ W0) :
    rF8W (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
      (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤ W0 ∧
    rF8H (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
      (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)) := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
  have hId := opW_ops_sampleIdeal (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
    (I := coinOnlyBaseIface ℓ Pt)
    (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (.base b) .unit)
    (fun b => by cases b <;> rfl) (fun b => by cases b <;> rfl)
  have hSmp : ∀ s, compOpW (dynOpW (fsOpWS ℓ))
        ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ rSWP s ∧
      CompOps fsSmallHmacOpExt ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) := by
    intro s; rcases s with (e | ⟨⟩) | s
    · exact nomatch e
    · exact ⟨(le_of_eq (compOpW_liftStaticC (dynOpW (fsOpWS ℓ)) _)).trans hId.1,
        compOps_liftStaticC (fun _ h => h) _ hId.2⟩
    · rcases s with _ | _ | b <;>
        first | exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
              | (cases b <;> exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩)
  exact ⟨(le_of_eq (compOpW_liftFsCoinCompExt _)).trans ((compOpW_compilePureComp_le
      (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) (dynOpW (fsOpWS ℓ)) hybOpWS rSWP (fun _ => 0)
      (fun o => (hybOpMacroExt_qf pe o).2.2.2.1) (fun s => (hSmp s).1) (fun g => nomatch g) src).trans hW),
    compOps_liftFsCoinCompExt _ (compOps_compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
      fsSmallHmacOpExt (fun o => (hybOpMacroExt_qf pe o).2.2.2.2.2) (fun s => (hSmp s).2)
      (fun g => nomatch g) src)⟩

private theorem router_slotWO (hℓ : ℓ < 10 ^ 6) (stage : Bool) (qSim : ℕ)
    {qTy rTy : rHT} {W0 Q0 : ℕ}
    (src : Comp (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) [qTy, stTy] (.prod rTy stTy))
    (hW0 : compOpW hybOpWS src + compSQWeight rSWM (fun _ => 0) src ≤ W0)
    (hQ0 : compQWeight (I := rImulU) (rQWSlot ℓ Pt C encT) src ≤ 12000 * Q0 + 11999) :
    rF8W (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam stage qSim
      (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤ W0 + 105000 * Q0 ∧
    rF8H (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam stage qSim
      (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)) := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
  let cMid := liftFsSlotCompExt ℓ Pt C Dh encPt encT lam
    (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)
  have hId := opW_ops_sampleIdeal (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
    (I := slotOtccaTargetIface ℓ Pt)
    (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit)
    (fun b => by cases b <;> rfl) (fun b => by cases b <;> rfl)
  have hSmp : ∀ s, compOpW (dynOpW (fsOpWS ℓ))
        ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ rSWM s ∧
      CompOps fsSmallHmacOpExt ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) := by
    intro s; rcases s with ⟨⟩ | s
    · exact ⟨(le_of_eq (compOpW_liftStaticC (dynOpW (fsOpWS ℓ)) _)).trans hId.1,
        compOps_liftStaticC (fun _ h => h) _ hId.2⟩
    · rcases s with _ | _ | b <;>
        first | exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
              | (cases b <;> exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩)
  have hSlot := slotOtccaImplExt_opW_ops (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) hℓ stage qSim
  have hQ1 : compQWeight (I := rImulU) (fun _ => 1) src ≤ Q0 := by
    have := compQWeight_rQWSlot_div src; omega
  have hSubW := compOpW_substQueryComp_le
    (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
    (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
    (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
    (fun s _ _ => by rcases s with _ | _ | b <;> first | exact le_rfl | (cases b <;> exact le_rfl))
    (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim) 0 (smallEnv_swapFst2 qTy)
    (rExpr := Expr.snd (Expr.var (Γ := [mapTy hybBaseTy qTy, slotSessStTy ℓ Pt]) (.succ .zero)))
    le_rfl cMid
  have hMidW : compOpW (dynOpW f8OpW) cMid ≤ W0 := (le_of_eq (compOpW_liftFsSlotCompExt _)).trans
    ((compOpW_compilePureComp_le (multiMacroBundleExt (Pt := Pt) ℓ C encT)
      (dynOpW (fsOpWS ℓ)) hybOpWS rSWM (fun _ => 0)
      (fun o => (hybOpMacroExt_qf pe o).2.2.2.1) (fun s => (hSmp s).1)
      (fun g => by cases g <;> rfl) src).trans hW0)
  have hMidQ : compQWeight (fun g => compOpW (dynOpW f8OpW)
      (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim g)) cMid ≤ 105000 * Q0 := by
    have hle : ∀ {Γ' t'} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
        (slotOtccaTargetIface ℓ Pt) Γ' t'),
        compQWeight (fun g => compOpW (dynOpW f8OpW)
          (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim g)) c ≤
        105000 * compQWeight (fun _ => 1) c := by
      intro _ _ c; induction c with
      | ret _ | sample _ _ => exact Nat.zero_le _
      | query g _ => have := (hSlot g).1; dsimp only [compQWeight]; omega
      | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
        dsimp only [compQWeight]; rw [Nat.mul_add]; exact Nat.add_le_add i1 i2
      | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
      | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
    have hq : compQWeight (fun _ => 1) cMid = compQWeight (I := rImulU) (fun _ => 1) src := by
      dsimp only [cMid]; rw [compQWeight_liftFsSlotCompExt, compQWeight_compilePureComp]
      have hS : (fun s => compQWeight (fun _ => 1)
          ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s)) = fun _ => (0 : ℕ) :=
        funext fun s => by
          rcases s with ⟨⟩ | s <;>
            first | rfl | (rcases s with _ | _ | b <;> first | rfl | (cases b <;> rfl))
      have hQ : (fun g => compQWeight (fun _ => 1)
          ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) = fun _ => (1 : ℕ) :=
        funext fun g => by cases g <;> rfl
      rw [hS, hQ]; exact compSQWeight_eq_qWeight (fun _ => rfl) src
    exact (hle cMid).trans (by rw [hq]; exact Nat.mul_le_mul_left 105000 hQ1)
  refine ⟨?_, ?_⟩
  · dsimp only [f8OpWExt, liftSlotHybStepExt, compOpW, exprOpW]
    simp only [Nat.add_zero, Nat.mul_zero] at hSubW ⊢
    exact hSubW.trans (Nat.add_le_add hMidW hMidQ)
  · refine ⟨compOps_substQueryComp (I₁ := slotOtccaTargetIface ℓ Pt)
      (I₂ := fsaeadHeaderIface ℓ Pt)
      (mapSamp := fun s _ e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
      (fun s _ _ he => by rcases s with _ | _ | b <;> first | exact he | (cases b <;> exact he))
      (fun g => (hSlot g).2)
      (Expr.snd (Expr.var (Γ := [mapTy hybBaseTy qTy, slotSessStTy ℓ Pt]) (.succ .zero)))
      (fun _ v => by
        cases v with
        | zero => trivial
        | succ w => cases w with | zero => trivial | succ w' => exact nomatch w')
      (by dsimp only [ExprOps]) cMid (compOps_liftFsSlotCompExt _ (compOps_compilePureComp
        (multiMacroBundleExt (Pt := Pt) ℓ C encT) fsSmallHmacOpExt
        (fun o => (hybOpMacroExt_qf pe o).2.2.2.2.2) (fun s => (hSmp s).2)
        (fun g => by cases g <;> exact compOps_liftStaticC (fun _ h => h) _ trivial) src)),
      by dsimp only [CompOps, ExprOps]; repeat' constructor⟩

private theorem router_initWO :
    rF8W (initRealSessCompExt ℓ Pt C Dh encPt encT lam) = 0 ∧
    rF8H (initRealSessCompExt ℓ Pt C Dh encPt encT lam) ∧
    rF8W (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) = 0 ∧
    rF8H (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) :=
  ⟨rfl, by dsimp only [f8HmacExt, initRealSessCompExt, initHybSessStExprExt, initHSE,
      compilePureExpr, liftFsExprExt, CompOps, ExprOps]; repeat' constructor,
   rfl, by dsimp only [f8HmacExt, initSlotSessCompExt, initHybSessStExprExt, emptySaltSlotAtomExpr,
      liftStaticE, initHSE, compilePureExpr, liftFsExprExt, CompOps, ExprOps]; repeat' constructor⟩

omit [SampleableType Pt] in
private theorem router_pubWO {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (hqc : exprQFree fsQOp cV = true) (hhc : ExprOps fsSmallHmacOp cV)
    (hwc : exprOpW (fsOpWS ℓ) cV = 0) :
    exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)))
      (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (lPubOfExpr ℓ Pt C encT cV))) ≤ 7200 ∧
    ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam))
      (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (lPubOfExpr ℓ Pt C encT cV))) := by
  obtain ⟨_, _, hwP, hhP⟩ := rMacro_lPubOf (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) cV hqc hhc
  exact ⟨by rw [liftStatic_liftFs_eq, exprOpW_liftFsExprExt, exprOpW_liftStaticE]
            exact hwP.trans (by omega),
    by rw [liftStatic_liftFs_eq]
       exact exprOps_liftFsExprExt _ (exprOps_liftStaticE (fun _ h => h) _ hhP)⟩

private theorem router_mapWO (qTag : FSAEADTag) (sTy : Ty (atomicSig ℓ Pt)) :
    let Γm : List (Ty (atomicSig ℓ Pt)) :=
      [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) sTy, .prod fig8PubAdT lctT, sTy,
        .opt sTy, lpubT, (fsaeadHeaderIface ℓ Pt).dom qTag, .prod .bool (.opt sTy)]
    let e := liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm) (.var .zero)
      (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam))) e = 0 ∧
    ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam)) e :=
  ⟨by rw [exprOpW_liftStaticE]; rfl,
   exprOps_liftStaticE (fun _ h => h) _
     (by dsimp only [mapRrWithPubExpr, exprWk1, ExprOps]; repeat' constructor)⟩

local macro "close_rtr_trChWO" stg:ident "," hIRW:ident "," hISW:ident "," hIR:ident ","
    hIS:ident "," hRW:ident "," hRH:ident "," hSW:ident "," hSH:ident : tactic =>
  `(tactic| (
    refine ⟨by cases $stg:ident <;> (
        simp only [Bool.false_eq_true, ↓reduceIte] at $hRW:ident
        dsimp only [f8OpWExt, routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          toFsTag, routerQOpWCap] at $hIRW:ident $hISW:ident $hRW:ident $hSW:ident ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]; omega),
      by cases $stg:ident <;> (
        simp only [Bool.false_eq_true, ↓reduceIte] at $hRH:ident
        dsimp only [f8HmacExt, routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          toFsTag] at $hIR:ident $hIS:ident $hRH:ident $hSH:ident ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps, compOps_renameM,
          $hIR:ident, $hIS:ident, $hRH:ident, $hSH:ident, and_self])⟩))

local macro "close_rtr_dlIjWO" g:term "," stg:ident "," hIR:ident "," hIS:ident ","
    hRW:ident "," hRH:ident "," hSW:ident "," hSH:ident : tactic =>
  `(tactic| (
    have hPR := router_pubWO (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (Γ := [(fsaeadHeaderIface ℓ Pt).dom $g, .prod .bool (.opt (hybSessStTy ℓ Pt))])
      (.snd (.snd (.var .zero))) rfl trivial rfl
    have hPS := router_pubWO (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (Γ := [(fsaeadHeaderIface ℓ Pt).dom $g, .prod .bool (.opt (slotSessStTy ℓ Pt))])
      (.snd (.snd (.var .zero))) rfl trivial rfl
    have hMR := router_mapWO (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) $g (hybSessStTy ℓ Pt)
    have hMS := router_mapWO (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) $g (slotSessStTy ℓ Pt)
    refine ⟨by cases $stg:ident <;> (
        simp only [Bool.false_eq_true, ↓reduceIte] at $hRW:ident
        dsimp only [f8OpWExt, routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          toFsTag, routerQOpWCap] at $hRW:ident $hSW:ident ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW,
          hMR.1, hMS.1]
        have := hPR.1; have := hPS.1; omega),
      by cases $stg:ident <;> (
        simp only [Bool.false_eq_true, ↓reduceIte] at $hRH:ident
        dsimp only [f8HmacExt, routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          toFsTag] at $hIR:ident $hIS:ident $hRH:ident $hSH:ident ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps, compOps_renameM,
          $hIR:ident, $hIS:ident, $hRH:ident, $hSH:ident, hPR.2, hPS.2, hMR.2, hMS.2, and_self])⟩))

private theorem router_wrap_realWO (hℓ : ℓ < 10 ^ 6) {qTy rTy : rHT} {W0 : ℕ}
    (body : Comp (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (rIprgU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      [.prod qTy stTy, qTy, stTy] (.prod rTy stTy))
    (hW0 : compOpW hybOpWS body + compSQWeight rSWP (fun _ => 0) body ≤ W0) :
    let c := liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
      (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))
    rF8W c ≤ W0 ∧ rF8H c :=
  router_realWO (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) hℓ _
    (by dsimp only [compOpW, exprOpW, compSQWeight]; omega)

private theorem router_wrap_slotWO (hℓ : ℓ < 10 ^ 6) (stage : Bool) (qSim : ℕ)
    {qTy rTy : rHT} {W0 Q0 : ℕ}
    (body : Comp (rHOps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (rImulU (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      [.prod qTy stTy, qTy, stTy] (.prod rTy stTy))
    (hW0 : compOpW hybOpWS body + compSQWeight rSWM (fun _ => 0) body ≤ W0)
    (hQ0 : compQWeight (I := rImulU) (rQWSlot ℓ Pt C encT) body < 12000 * (Q0 + 1)) :
    let c := liftSlotHybStepExt ℓ Pt C Dh encPt encT lam stage qSim
      (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT)
        (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))
    rF8W c ≤ W0 + 105000 * Q0 ∧ rF8H c :=
  router_slotWO (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) hℓ stage qSim _
    (by dsimp only [compOpW, exprOpW, compSQWeight]; omega)
    (by have := compQWeight_rQWSlot_div body; dsimp only [compQWeight]; omega)

private theorem router_opW_trCh (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (j qR : ℕ) :
    (rF8W (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .tr) ≤ routerQOpWCap .tr ∧
      rF8H (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .tr)) ∧
    (rF8W (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .ch) ≤ routerQOpWCap .ch ∧
      rF8H (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .ch)) := by
  let N := authHopCutoff maxForwardJumps qR la; let qSim := 2 * qR + 4
  let jPosR := if stage then N else 0; let mSlotR := if stage then N else 0
  obtain ⟨hInitRW, hInitR, hInitSW, hInitS⟩ := router_initWO (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  obtain ⟨hIdP, hSpecP, _, hIdM, hSpecM, _⟩ :=
    routerQueryMacroExt_common_steps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hR := rHyb_trCh_caps rAe rG (I₀ := rIprg) (sL := rSLP) (sW := rSWP) (sSC := fun _ => 1)
    (qL := fun _ => 0) (qW := fun _ => 0) (qQ := fun _ => 0) (qSC := fun _ => 1)
    (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps jPosR mSlotR _ hIdP _ hSpecP
  have hS := rHyb_trCh_caps rAe rG (I₀ := rImul) (sL := rSLM) (sW := rSWM) (sSC := rSSCM)
    (qL := fun _ => 110) (qW := fun _ => 0) (qQ := rQWSlot ℓ Pt C encT) (qSC := fun _ => 2)
    (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps N N _ hIdM _ hSpecM
  constructor
  · have ⟨hRW, hRH⟩ : rF8W (realTrStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) ≤ 155000 ∧
        rF8H (realTrStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) := by
      dsimp only [realTrStepExt]
      exact router_wrap_realWO hℓ _ (hR [.prod (.base .ad) (.base .msg), stTy]).1.2.1
    have ⟨hSW, hSH⟩ :
        rF8W (slotTrStepExt ℓ Pt C Dh encPt encT lam stage qSim N) ≤ 155000 + 105000 * 1 ∧
        rF8H (slotTrStepExt ℓ Pt C Dh encPt encT lam stage qSim N) := by
      dsimp only [slotTrStepExt]
      exact router_wrap_slotWO hℓ stage qSim _ (hS [.prod (.base .ad) (.base .msg), stTy]).1.2.1
        (Nat.lt_of_le_of_lt (hS [.prod (.base .ad) (.base .msg), stTy]).1.2.2.1 (by decide))
    dsimp only [N, qSim, jPosR, mSlotR] at hRW hRH hSW hSH
    close_rtr_trChWO stage, hInitRW, hInitSW, hInitR, hInitS, hRW, hRH, hSW, hSH
  · have ⟨hRW, hRH⟩ : rF8W (realChStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) ≤ 150000 ∧
        rF8H (realChStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) := by
      dsimp only [realChStepExt]
      exact router_wrap_realWO hℓ _
        (hR [.prod (.base .ad) (.prod (.base .msg) (.base .msg)), stTy]).2.2.1
    have ⟨hSW, hSH⟩ :
        rF8W (slotChStepExt ℓ Pt C Dh encPt encT lam stage qSim N) ≤ 150000 + 105000 * 1 ∧
        rF8H (slotChStepExt ℓ Pt C Dh encPt encT lam stage qSim N) := by
      dsimp only [slotChStepExt]
      exact router_wrap_slotWO hℓ stage qSim _
        (hS [.prod (.base .ad) (.prod (.base .msg) (.base .msg)), stTy]).2.2.1
        (Nat.lt_of_le_of_lt
          (hS [.prod (.base .ad) (.prod (.base .msg) (.base .msg)), stTy]).2.2.2.1 (by decide))
    dsimp only [N, qSim, jPosR, mSlotR] at hRW hRH hSW hSH
    close_rtr_trChWO stage, hInitRW, hInitSW, hInitR, hInitS, hRW, hRH, hSW, hSH

private theorem router_opW_csCr (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (j qR : ℕ) :
    (rF8W (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .cs) ≤ routerQOpWCap .cs ∧
      rF8H (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .cs)) ∧
    (rF8W (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .cr) ≤ routerQOpWCap .cr ∧
      rF8H (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .cr)) := by
  let qSim := 2 * qR + 4
  obtain ⟨hInitRW, hInitR, hInitSW, hInitS⟩ := router_initWO (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  constructor
  · have hwR := (rHyb_corruptSender_caps rAe rG
      (I₀ := rIprg (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (sL := rSLP) (sW := rSWP) (qL := fun _ => 0) (qW := fun _ => 0)
      (fun _ => le_rfl) (fun _ => rfl) qSim la [.unit, stTy]).2
    have ⟨hRW, hRH⟩ : rF8W (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la) ≤ 20000 ∧
        rF8H (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la) := by
      dsimp only [realCsStepExt]
      exact router_realWO (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) hℓ _
        (by dsimp only [compOpW, exprOpW, compSQWeight]; simp only [Nat.zero_add]; exact hwR)
    dsimp only [qSim] at hRW hRH
    refine ⟨by cases stage <;> (
        dsimp only [f8OpWExt, routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          slotCsStepExt, toFsTag, routerQOpWCap] at hInitRW hInitSW hRW ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]; omega),
      by cases stage <;> (
        dsimp only [f8HmacExt, routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          slotCsStepExt, toFsTag] at hInitR hInitS hRH ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps, compOps_renameM,
          hInitR, hInitS, hRH, and_self])⟩
  · refine ⟨by cases stage <;> (
        dsimp only [f8OpWExt, routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          realCrStep, slotCrStep, liftStaticC, liftStaticE, toFsTag,
          routerQOpWCap] at hInitRW hInitSW ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]; omega),
      by cases stage <;> (
        dsimp only [f8HmacExt, routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          realCrStep, slotCrStep, liftStaticC, liftStaticE, toFsTag] at hInitR hInitS ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps, compOps_renameM,
          hInitR, hInitS, and_self])⟩

private theorem router_opW_dlIj (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (j qR : ℕ) :
    (rF8W (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .dl) ≤ routerQOpWCap .dl ∧
      rF8H (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .dl)) ∧
    (rF8W (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .ij) ≤ routerQOpWCap .ij ∧
      rF8H (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR .ij)) := by
  let N := authHopCutoff maxForwardJumps qR la; let qSim := 2 * qR + 4
  let jPosR := if stage then N else 0; let mSlotR := if stage then N else 0
  obtain ⟨hInitRW, hInitR, hInitSW, hInitS⟩ := router_initWO (ℓ := ℓ) (Pt := Pt) (C := C)
    (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
  obtain ⟨_, _, hDecP, _, _, hDecM⟩ :=
    routerQueryMacroExt_common_steps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hR := rHyb_dlIj_caps rAe rG (I₀ := rIprg) (sL := rSLP) (sW := rSWP) (sSC := fun _ => 1)
    (qL := fun _ => 0) (qW := fun _ => 0) (qQ := fun _ => 0) (qSC := fun _ => 1)
    (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps qSim jPosR mSlotR la _ hDecP
  have hS := rHyb_dlIj_caps rAe rG (I₀ := rImul) (sL := rSLM) (sW := rSWM) (sSC := rSSCM)
    (qL := fun _ => 110) (qW := fun _ => 0) (qQ := rQWSlot ℓ Pt C encT) (qSC := fun _ => 2)
    (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps qSim N N la _ hDecM
  constructor
  · have ⟨hRW, hRH⟩ :
        rF8W (realDlStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) ≤ 90000 ∧
        rF8H (realDlStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) := by
      dsimp only [realDlStepExt]
      exact router_wrap_realWO hℓ _ (hR [.prod (.base .ad) (.prod .nat (.base .ct)), stTy]).1.2.1
    have ⟨hSW, hSH⟩ :
        rF8W (slotDlStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) ≤ 90000 + 105000 * 2 ∧
        rF8H (slotDlStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) := by
      dsimp only [slotDlStepExt]
      exact router_wrap_slotWO hℓ stage qSim _
        (hS [.prod (.base .ad) (.prod .nat (.base .ct)), stTy]).1.2.1
        (Nat.lt_of_le_of_lt
          (hS [.prod (.base .ad) (.prod .nat (.base .ct)), stTy]).1.2.2.1 (by decide))
    dsimp only [N, qSim, jPosR, mSlotR] at hRW hRH hSW hSH; dsimp only [f8OpWExt] at hInitRW hInitSW
    close_rtr_dlIjWO FSAEADTag.dl, stage, hInitR, hInitS, hRW, hRH, hSW, hSH
  · have ⟨hRW, hRH⟩ :
        rF8W (realIjStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) ≤ 90000 ∧
        rF8H (realIjStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) := by
      dsimp only [realIjStepExt]
      exact router_wrap_realWO hℓ _ (hR [.prod (.base .ad) (.prod .nat (.base .ct)), stTy]).2.2.1
    have ⟨hSW, hSH⟩ :
        rF8W (slotIjStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) ≤ 90000 + 105000 * 2 ∧
        rF8H (slotIjStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) := by
      dsimp only [slotIjStepExt]
      exact router_wrap_slotWO hℓ stage qSim _
        (hS [.prod (.base .ad) (.prod .nat (.base .ct)), stTy]).2.2.1
        (Nat.lt_of_le_of_lt
          (hS [.prod (.base .ad) (.prod .nat (.base .ct)), stTy]).2.2.2.1 (by decide))
    dsimp only [N, qSim, jPosR, mSlotR] at hRW hRH hSW hSH; dsimp only [f8OpWExt] at hInitRW hInitSW
    close_rtr_dlIjWO FSAEADTag.ij, stage, hInitR, hInitS, hRW, hRH, hSW, hSH

private theorem routerQueryMacroExt_opW_and_ops (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (j qR : ℕ)
    (g : FSHdrTag) :
    rF8W (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) ≤ routerQOpWCap g ∧
    rF8H (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) := by
  cases g with
  | tr => exact (router_opW_trCh hℓ stage la j qR).1
  | ch => exact (router_opW_trCh hℓ stage la j qR).2
  | cs => exact (router_opW_csCr hℓ stage la j qR).1
  | cr => exact (router_opW_csCr hℓ stage la j qR).2
  | dl => exact (router_opW_dlIj hℓ stage la j qR).1
  | ij => exact (router_opW_dlIj hℓ stage la j qR).2

end RouterMacroBounds

/-! ## §5. Exported Multi-FS Tight & Sharp Transfers -/

section MultiFsTransfers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "multiFsAdIface" =>
  fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

local notation "multiFsPrngCodec" =>
  prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

local notation "multiFsPrngCodecDF" =>
  prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

local notation "sessFsLSum(" RS ")" =>
  liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) (CostedReduction.init RS) +
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) (CostedReduction.handle RS) +
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) (CostedReduction.finish RS)

local notation "sessOpWSum(" RS ")" =>
  compOpW (sessOpWTight ℓ) (CostedReduction.init RS) +
    compOpW (sessOpWTight ℓ) (CostedReduction.handle RS) +
    compOpW (sessOpWTight ℓ) (CostedReduction.finish RS)

local notation "fig8SmallHmac(" R ")" =>
  RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) o = true) R

/-- Bundled 7-tuple of sharp source bounds on a multi-session FS-AEAD shallow reduction `R₀`. -/
structure MultiFsSrcBounds {κ : Type} {G : OracleSpec κ} {CG : GameCodec _ G}
    (B0 L W QL QW V SC LC : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      multiFsAdIface G CG .unit .unit .bool .bool) : Prop where
  qfLen :
    qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish ≤ L
  opW : compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ W
  qLen :
    compQWeight routerQLenCap R₀.init + compQWeight routerQLenCap R₀.handle +
      compQWeight routerQLenCap R₀.finish ≤ QL
  qOpW :
    compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
      compQWeight routerQOpWCap R₀.finish ≤ QW
  varC :
    (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle +
        compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish +
        compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ V
  smallCtrl :
    compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC
  loopCtrl :
    compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle + compLoopCtrlNodes R₀.finish ≤ LC

private abbrev sessFsL {Γ t}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ t) : ℕ :=
  liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
    (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
    (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
    sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) c

private abbrev f8FsStaticL (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) {Γ t}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ t) : ℕ :=
  liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
    (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
    f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen) c

private theorem bind4_le {a b c d x y B : ℕ} (hx : x ≤ y)
    (h : a + (b + (c + (y + d))) ≤ B) : a + (b + (c + (x + d))) ≤ B := by omega

private theorem bind4_k_le {a b c d k x y B : ℕ} (hx : x ≤ y)
    (h : a + (b + (c + (y + d + k) + k) + k) + k ≤ B) :
    a + (b + (c + (x + d + k) + k) + k) + k ≤ B := by omega

private theorem liftCompLen_elimDynComp_f8 (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ)
    {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) Γ t) :
    f8FsStaticL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      chalLen (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) ≤
      f8LiftL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
        chalLen c :=
  (liftCompLen_elimDynComp_le (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
    (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
    (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
    f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)
    (fun _ => by dsimp only [pureOpLiftFig8, qFree]; exact Bool.true_and _)
    (fun _ => by
      dsimp only [pureOpLiftFig8, tightExprLen]
      exact Nat.add_le_add_left (by dsimp only [f8OpL, pureOpLenTight, isCompMFTbl0Op]; decide) _)
    (fun _ => by
      dsimp only [pureOpLiftFig8, tightExprLen]
      exact Nat.add_le_add_left (by dsimp only [f8OpL, pureOpLenTight, isCompMFTbl0Op]; decide) _) c).trans
    (liftCompLen_mono _ _ _ _ (fun _ => le_rfl) (by decide : 75 ≤ 200) (fun _ => le_rfl) c)

private theorem compOpW_elimDynComp_f8 {Γ t}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) Γ t) :
    compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) ≤
      f8OpWExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) c :=
  compOpW_elimDynComp_le (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) f8OpW
    (fun _ => by
      dsimp only [pureOpLiftFig8, exprOpW]; rw [Nat.add_comm]
      exact Nat.add_le_add_left (by dsimp only [f8OpW, pureOpWTight, AtomicPureOp.cost]; decide) _)
    (fun _ => by
      dsimp only [pureOpLiftFig8, exprOpW]; rw [Nat.add_comm]
      exact Nat.add_le_add_left (by dsimp only [f8OpW, pureOpWTight, AtomicPureOp.cost]; decide) _) c

private theorem compLeafNodes_compilePureAuxComp_fsMulti_le (qep qR B0 : ℕ)
    {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t) :
    compLeafNodes (compilePureAuxComp
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))) c) ≤
      compSmallCtrlNodes c + compLoopCtrlNodes c + 1 := by
  rw [compLeafNodes_compilePureAuxComp]
  have hsq : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
      compSQWeight
        (fun s => compLeafNodes
          ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s))
        (fun g => compLeafNodes
          ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g)) c' ≤
      compLeafNodes c' := by
    intro _ _ c'; induction c' with
    | ret _ => exact Nat.zero_le _
    | sample s _ =>
      cases s <;> (dsimp only [fsMultiPureAuxBundle, fsMultiSampMacro, compSQWeight, compLeafNodes]; omega)
    | query g _ => cases g <;> (dsimp only [fsMultiPureAuxBundle, compSQWeight, compLeafNodes]; omega)
    | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      exact Nat.add_le_add i1 i2
    | iter _ _ _ i1 | findM _ _ _ i1 | anyM _ _ _ i1 | mapM _ _ _ i1
    | consumeFirstM _ _ _ _ i1 | foldM _ _ _ _ i1 => exact i1
  have := hsq c; have := two_mul_compLeafNodes_le c; omega

private theorem compSmallCtrlNodes_compilePureAuxComp_fsMulti_sharp (qep qR B0 : ℕ)
    {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t) :
    compSmallCtrlNodes (compilePureAuxComp
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))) c) ≤
      compSmallCtrlNodes c + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) c := by
  rw [compSmallCtrlNodes_compilePureAuxComp]
  have hsq : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
      compSQWeight
        (fun s => compSmallCtrlNodes
          ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s) + 1)
        (fun g => compSmallCtrlNodes
          ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g) + 1) c' ≤
      2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) c' := by
    intro _ _ c'; induction c' with
    | ret _ => exact Nat.zero_le _
    | sample s _ =>
      cases s <;>
        (dsimp only [fsMultiPureAuxBundle, fsMultiSampMacro, compSQWeight, compSmallCtrlNodes]; omega)
    | query g _ =>
      cases g <;> (dsimp only [fsMultiPureAuxBundle, compSQWeight, compSmallCtrlNodes]; omega)
    | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      dsimp only [compSQWeight]; rw [Nat.mul_add]; exact Nat.add_le_add i1 i2
    | iter _ _ _ i1 | findM _ _ _ i1 | anyM _ _ _ i1 | mapM _ _ _ i1
    | consumeFirstM _ _ _ _ i1 | foldM _ _ _ _ i1 => exact i1
  have := hsq c; omega

private theorem compLoopCtrlNodes_compilePureAuxComp_fsMulti (qep qR B0 : ℕ)
    {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t) :
    compLoopCtrlNodes (compilePureAuxComp
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))) c) =
      compLoopCtrlNodes c := by
  rw [compLoopCtrlNodes_compilePureAuxComp]
  have hsq : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
      compSQWeight
        (fun s => compLoopCtrlNodes
          ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s))
        (fun g => compLoopCtrlNodes
          ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g)) c' = 0 := by
    intro _ _ c'; induction c' with
    | ret _ => rfl | sample s _ => cases s <;> rfl | query g _ => cases g <;> rfl
    | _ => simp only [compSQWeight, *]
  rw [hsq c, Nat.add_zero]

private theorem liftCompLen_elimDynRed_f8 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ)
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out) :
    let E := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R
    f8FsStaticL chalLen E.init + f8FsStaticL chalLen E.handle + f8FsStaticL chalLen E.finish ≤
      f8LiftL chalLen R.init + f8LiftL chalLen R.handle + f8LiftL chalLen R.finish + 400 := by
  have hI := liftCompLen_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) chalLen R.init
  have hH := liftCompLen_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) chalLen R.handle
  have hF := liftCompLen_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) chalLen R.finish
  dsimp only [f8FsStaticL, f8LiftL, elimDynRed, liftCompLen,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hI hH hF ⊢
  rw [liftCompLen_renameM, liftCompLen_renameM, liftCompLen_renameM]
  simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega

private theorem compOpW_elimDynRed_f8 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (fsaeadHeaderIface ℓ Pt) G Cd rIn aIn aOut out) :
    let E := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R
    compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        E.init +
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        E.handle +
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        E.finish ≤
      f8OpWExt R.init + f8OpWExt R.handle + f8OpWExt R.finish := by
  have hI := compOpW_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) R.init
  have hH := compOpW_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) R.handle
  have hF := compOpW_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) R.finish
  dsimp only [f8OpWExt, elimDynRed, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hI hH hF ⊢
  rw [compOpW_renameM, compOpW_renameM, compOpW_renameM]; omega

private theorem fig8ToSessOps_liftLen_eq {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out) :
    let RS := fig8ToSessOps K decT R
    sessFsL RS.init + sessFsL RS.handle + sessFsL RS.finish =
      f8FsStaticL (fun _ => 1100) R.init + f8FsStaticL (fun _ => 1100) R.handle +
        f8FsStaticL (fun _ => 1100) R.finish := by
  dsimp only [sessFsL, f8FsStaticL, fig8ToSessOps, inlOpsRed]
  rw [liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
      liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
      liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)]

private theorem fig8ToSessOps_opW_eq {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (fsaeadHeaderIface ℓ Pt) G Cd rIn aIn aOut out) :
    let RS := fig8ToSessOps K decT R
    sessOpWSum(RS) =
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R.init +
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R.handle +
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R.finish := by
  dsimp only [fig8ToSessOps, inlOpsRed]
  rw [compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC]
  have hopW : (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) =
      f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) := by
    funext o; rcases o with (p | (_ | _)) | _ <;> rfl
  rw [hopW]

private theorem redOps_elimDynRed_smallHmac {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (fsaeadHeaderIface ℓ Pt) G Cd rIn aIn aOut out)
    (hI : f8HmacExt R.init) (hH : f8HmacExt R.handle) (hF : f8HmacExt R.finish) :
    fig8SmallHmac(elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R) :=
  ⟨⟨trivial, trivial, (compOps_renameM _ _).2 (compOps_elimDynComp_smallHmac R.init hI),
      by dsimp only [CompOps, ExprOps]; repeat' constructor⟩,
   ⟨trivial, trivial, trivial, (compOps_renameM _ _).2 (compOps_elimDynComp_smallHmac R.handle hH),
      by dsimp only [CompOps, ExprOps]; repeat' constructor⟩,
   ⟨trivial, trivial, trivial, (compOps_renameM _ _).2 (compOps_elimDynComp_smallHmac R.finish hF)⟩⟩

private structure AdapterBounds {S₁ : Sig} {fSort : S₁.Base → Ty (atomicSig ℓ Pt)}
    {κ : Type} {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (A : PureAuxAdapters fSort (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool) : Prop where
  splitIn_eq : A.splitIn = fig8SplitInExt ℓ Pt C Dh encPt encT lam
  adaptAIn_eq : A.adaptAIn = .unit
  adaptAOut_eq : A.adaptAOut = .var .zero
  adaptOut_eq : A.adaptOut = .var .zero
  qL : tightExprLen (dynOpLen f8OpL) A.adaptQ ≤ 700
  rL : tightExprLen (dynOpLen f8OpL) A.adaptR ≤ 3000
  qW : exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam))) A.adaptQ = 0
  rW : exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam))) A.adaptR = 0
  qV : exprVarCount A.adaptQ ≤ 40
  rV : exprVarCount A.adaptR ≤ 100
  qF : qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) A.adaptQ = true
  rF : qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) A.adaptR = true
  qOps : ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam)) A.adaptQ
  rOps : ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam)) A.adaptR

local macro "close_adapter_bounds" ad:ident "," qf:ident "," rf:ident : tactic =>
  `(tactic| (
    exact ⟨rfl, rfl, rfl, rfl,
      by dsimp only [$ad:ident]; rw [tightExprLen_liftStaticE_f8]
         dsimp only [$qf:ident, fig8AdaptQ, tightExprLen]; omega,
      by dsimp only [$ad:ident]; rw [tightExprLen_liftStaticE_f8]
         dsimp only [$rf:ident, fig8AdaptR, tightExprLen]; omega,
      by dsimp only [$ad:ident]; rw [exprOpW_liftStaticE]
         dsimp only [$qf:ident, fig8AdaptQ, exprOpW, dynOpW],
      by dsimp only [$ad:ident]; rw [exprOpW_liftStaticE]
         dsimp only [$rf:ident, fig8AdaptR, exprOpW, dynOpW],
      by dsimp only [$ad:ident]; rw [exprVarCount_liftStaticE]
         dsimp only [$qf:ident, fig8AdaptQ, exprVarCount]; omega,
      by dsimp only [$ad:ident]; rw [exprVarCount_liftStaticE]
         dsimp only [$rf:ident, fig8AdaptR, exprVarCount]; omega,
      by dsimp only [$ad:ident]; rw [qFree_liftStaticE_f8]; rfl,
      by dsimp only [$ad:ident]; rw [qFree_liftStaticE_f8]; rfl,
      by dsimp only [$ad:ident]
         exact exprOps_liftStaticE (fun _ h => h) _
           (by dsimp only [$qf:ident, fig8AdaptQ, ExprOps]; repeat' constructor),
      by dsimp only [$ad:ident]
         exact exprOps_liftStaticE (fun _ h => h) _
           (by dsimp only [$rf:ident, fig8AdaptR, ExprOps]; repeat' constructor)⟩))

omit [SampleableType Pt] in
private theorem ckaToFig8AdaptersExt_bounds :
    AdapterBounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) := by
  close_adapter_bounds ckaToFig8AdaptersExt, fig8AdaptQ, fig8AdaptR

omit [SampleableType Pt] in
private theorem ckaDFToFig8AdaptersExt_bounds :
    AdapterBounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) := by
  close_adapter_bounds ckaDFToFig8AdaptersExt, fig8AdaptQDF, fig8AdaptRDF

private theorem elimDynRed_multiFs_core {κ : Type} {G : OracleSpec κ} {C₁ : GameCodec _ G}
    {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (j qep qR B0 L W QL QW V SC SQ LC : ℕ)
    (A : PureAuxAdapters (fSortCKA ℓ Pt) (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (hA : AdapterBounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) A)
    (qCap : FSHdrTag → ℕ) (hqCap : ∀ g, routerQLenCapSharpVal g ≤ qCap g)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      multiFsAdIface G C₁ .unit .unit .bool .bool)
    (hQF : qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish ≤ L)
    (hW : compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ W)
    (hQL : compQWeight qCap R₀.init + compQWeight qCap R₀.handle + compQWeight qCap R₀.finish ≤ QL)
    (hQW : compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
      compQWeight routerQOpWCap R₀.finish ≤ QW)
    (hV : (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ V)
    (hLC : compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle + compLoopCtrlNodes R₀.finish ≤ LC) :
    let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Cmid := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (fSortCKA ℓ Pt) A R₀.σ
      (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle) (compilePureAuxComp M₀ R₀.finish)
    let Rraw := substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
      (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) Cmid
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) Rraw
    let RS := fig8ToSessOps K decT R
    ((compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC →
      sessFsL RS.init + sessFsL RS.handle + sessFsL RS.finish ≤
        L + QL + 9 * V + 215 * SC + 1180 * LC + 12000) ∧
     (2 * compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC →
      2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init +
        compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle +
        compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ SQ →
      sessFsL RS.init + sessFsL RS.handle + sessFsL RS.finish ≤
        L + QL + 9 * V + 105 * SC + 210 * SQ + 1000 * LC + 15000)) ∧
    sessOpWSum(RS) ≤ W + QW ∧ fig8SmallHmac(R) := by
  intro M₀ Cmid Rraw R RS
  have hRtrL : ∀ g, f8LiftL (fun _ => 1100)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) ≤ qCap g := fun g =>
    (routerQueryMacroExt_liftLen_sharp_val stage la j qR (fun _ => 1100) (fun _ => le_rfl) g).trans (hqCap g)
  have hRtrWO := routerQueryMacroExt_opW_and_ops (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) hℓ stage la j qR
  let E1 := multiFsPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
  let qL1 : (withOpQ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1
      (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)) (fun _ => none)).Tag → ℕ
    | .inl g₁ => f8OpQL (W := FsG Pt ℓ) g₁ | .inr (.inl s) => nomatch s.2 | .inr (.inr _) => 100
  let Lmid {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (fsaeadMultiAtomicIface ℓ Pt qep qR B0) Γ t) : ℕ :=
    liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
      (fun _ => none) (dynOpLen f8OpL) 200
      (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) c
  have hBase : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
      let c' := liftStaticC (compilePureAuxComp M₀ c)
      Lmid c' ≤ qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) c ∧
      compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap c' = compQWeight qCap c ∧
      compVarCount c' ≤ compVarCount c + compOpW ckaVarC c + compQWeight (fun _ : FSHdrTag => 1) c ∧
      compLeafNodes c' ≤ compSmallCtrlNodes c + compLoopCtrlNodes c + 1 ∧
      compSmallCtrlNodes c' ≤
        compSmallCtrlNodes c + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) c ∧
      compLoopCtrlNodes c' = compLoopCtrlNodes c := fun c => by
    refine ⟨(le_of_eq (liftCompLen_liftStaticC_f8 _ E1 (fun _ => none) 200 qL1 (fun _ => rfl) _)).trans
        (liftCompLen_compilePureAuxComp_le_qf M₀ _ _ _ _ _ _ ckaQOp ckaTOpL ckaOpL (fun _ => 210) (fun _ => 115)
          (fun o hq => ckaOpMacro_qFree (W := FsG Pt ℓ) defaultIdOf B0 o hq)
          (fun o hq => ckaOpMacro_tightLen defaultIdOf B0 o hq)
          (fun o => ckaOpMacro_liftLen (W := FsG Pt ℓ) defaultIdOf B0 o)
          (fun s => by
            cases s <;> (
              dsimp only [M₀, fsMultiPureAuxBundle, fsMultiSampMacro, liftCompLen,
                liftExprLen, qFree, tightExprLen, Option.isSome]
              simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; omega))
          (fun g => by
            cases g <;> (dsimp only [M₀, fsMultiPureAuxBundle, liftCompLen, liftExprLen,
              qFree, tightExprLen, qL1]; simp only [↓reduceIte]; omega)) c),
      (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap _).trans
        (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 qCap c), ?_,
      (le_of_eq (compLeafNodes_liftStaticC _)).trans (compLeafNodes_compilePureAuxComp_fsMulti_le qep qR B0 c),
      (le_of_eq (compSmallCtrlNodes_liftStaticC _)).trans
        (compSmallCtrlNodes_compilePureAuxComp_fsMulti_sharp qep qR B0 c),
      (compLoopCtrlNodes_liftStaticC _).trans (compLoopCtrlNodes_compilePureAuxComp_fsMulti qep qR B0 c)⟩
    rw [compVarCount_liftStaticC, compVarCount_compilePureAuxComp]
    have h1 := TightAdviceCore.compOpW_mono (ckaOpMacro_varCount (ℓ := ℓ) (Pt := Pt) (C := C)
      (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) defaultIdOf B0) c
    have h2 : compSQWeight (fun s => compVarCount (M₀.sampMacro s))
        (fun g => compVarCount (M₀.queryMacro g)) c = compQWeight (fun _ : FSHdrTag => 1) c := by
      have hS : (fun s => compVarCount (M₀.sampMacro s)) = fun _ => (0 : ℕ) :=
        funext fun s => by cases s <;> rfl
      have hQ : (fun g => compVarCount (M₀.queryMacro g)) = fun _ => (1 : ℕ) :=
        funext fun g => by cases g <;> rfl
      rw [hS, hQ]; exact compSQWeight_eq_qWeight (fun _ => rfl) c
    dsimp only [M₀, fsMultiPureAuxBundle] at *; rw [h2]; omega
  have hMapSampL : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ}
      (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Δ _),
      f8LiftL (fun _ => 1100) (Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) ≤
      liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (fun g => dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (f8Tbl (W := FsG Pt ℓ))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) (.inl g)) e + 200 +
        (if qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) e = true then 0 else 12) := by
    intro s _ e; dsimp only [f8LiftL, liftCompLen]
    by_cases hst : (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) s).isSome = true
    · simp only [hst, ↓reduceDIte, dynTagQL, f8WithChalLen]; omega
    · simp only [Bool.eq_false_iff.mpr hst, Bool.false_eq_true, ↓reduceDIte]; omega
  have hInitRE : liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
      (fun g => dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (f8Tbl (W := FsG Pt ℓ))
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) (.inl g))
      (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]))) ≤ 100 := by
    change liftExprLen _ _ (dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ))) _ ≤ 100
    rw [liftExprLen_liftStaticE_f8, liftExprLen_of_qFree _ _ _ _ rfl]
    dsimp only [initRouterStExpr, tightExprLen]; omega
  have hSndRE : ∀ (b : Ty (atomicSig ℓ Pt)),
      liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (fun g => dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (f8Tbl (W := FsG Pt ℓ))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) (.inl g))
        (Expr.snd (Expr.var (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
          (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), b]) .zero)) ≤ 15 := fun b => by
    simp only [liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega
  have hEnvI : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
      (envId1 (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (a := .unit)) := by
    intro _ v; cases v with
    | zero => exact ⟨rfl, by simp only [envId1, tightExprLen]; omega, rfl, rfl⟩
    | succ w => exact nomatch w
  have hEnvFst : ∀ {b : Ty (atomicSig ℓ Pt)},
      SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
        (envFst2 (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
          (a := Cmid.σ) (b := b) (r := routerStTy ℓ Pt)) := by
    intro _ _ v; cases v with
    | zero => exact ⟨rfl, by simp only [envFst2, tightExprLen]; omega, rfl, rfl⟩
    | succ w => cases w with
      | zero => exact ⟨rfl, by simp only [envFst2, tightExprLen]; omega, rfl, rfl⟩
      | succ w' => exact nomatch w'
  have hSubU := fun {Γ Δ t} (env : _) (rE : _) (hr : _) (hE : _) (c : _) =>
    liftCompLen_substQueryComp_ultra E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200 (dynTagQL _ E1 _ (fun _ => none) qL1)
      (dynTagQL _ _ _ _ (f8WithChalLen _ (fun _ => 1100))) (fun _ => rfl)
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) qCap hRtrL
      100 (by decide) (Γ := Γ) (Δ := Δ) (t := t) (envMap := env) (rExpr := rE) hE hr c
  have hSubS := fun {Γ Δ t} (env : _) (rE : _) (K : ℕ) (hK : _) (hr : _) (hE : _) (c : _) =>
    liftCompLen_substQueryComp_sharp E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200 (dynTagQL _ E1 _ (fun _ => none) qL1)
      (dynTagQL _ _ _ _ (f8WithChalLen _ (fun _ => 1100))) (fun _ => rfl)
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) qCap hRtrL
      K hK (Γ := Γ) (Δ := Δ) (t := t) (envMap := env) (rExpr := rE) hE hr c
  have hCmidI : Lmid Cmid.init ≤
        qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init + 400 ∧
      compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap Cmid.init = compQWeight qCap R₀.init ∧
      compVarCount Cmid.init ≤
        compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init + 10 ∧
      compLeafNodes Cmid.init ≤ compSmallCtrlNodes R₀.init + compLoopCtrlNodes R₀.init + 6 ∧
      compSmallCtrlNodes Cmid.init ≤
        compSmallCtrlNodes R₀.init + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init + 10 ∧
      compLoopCtrlNodes Cmid.init = compLoopCtrlNodes R₀.init := by
    obtain ⟨hL, hQW', hV', hLf, hSC, hLC'⟩ := hBase R₀.init
    dsimp only [Lmid] at hL
    dsimp only [Lmid, Cmid, compilePureAuxRedLift, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1, callAdaptR,
      liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    rw [hA.splitIn_eq, hA.adaptAIn_eq]
    refine ⟨?_, ?_, ?_, by rw [compLeafNodes_renameM]; exact bind4_le hLf (by omega),
      by rw [compSmallCtrlNodes_renameM]; exact bind4_k_le hSC (by omega),
      by rw [compLoopCtrlNodes_renameM]; simp only [Nat.zero_add, Nat.add_zero]; exact hLC'⟩
    · rw [liftCompLen_renameM]; dsimp only [Expr.renameM, fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE]
      simp only [liftExprLen, qFree, dynOpQTbl, tightExprLen, dynOpLen, Option.isSome,
        Bool.not_false, Bool.and_true, ↓reduceIte]; exact bind4_k_le hL (by omega)
    · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap]
      simp only [Nat.zero_add, Nat.add_zero]; exact hQW'
    · rw [compVarCount_renameM]; dsimp only [Expr.renameM, fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE]
      simp only [exprVarCount]; exact bind4_le hV' (by omega)
  have hCmidH : Lmid Cmid.handle ≤
        qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle + 4000 ∧
      compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap Cmid.handle = compQWeight qCap R₀.handle ∧
      compVarCount Cmid.handle ≤
        compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle + 150 ∧
      compLeafNodes Cmid.handle ≤ compSmallCtrlNodes R₀.handle + compLoopCtrlNodes R₀.handle + 6 ∧
      compSmallCtrlNodes Cmid.handle ≤
        compSmallCtrlNodes R₀.handle + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle + 10 ∧
      compLoopCtrlNodes Cmid.handle = compLoopCtrlNodes R₀.handle := by
    obtain ⟨hL, hQW', hV', hLf, hSC, hLC'⟩ := hBase R₀.handle
    have hQLA := hA.qL; have hRLA := hA.rL; have hQVA := hA.qV; have hRVA := hA.rV
    have hQFA := hA.qF; have hRFA := hA.rF
    dsimp only [Lmid] at hL
    dsimp only [Lmid, Cmid, compilePureAuxRedLift, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1, callAdaptR,
      liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    refine ⟨?_, ?_, ?_, by rw [compLeafNodes_renameM]; exact bind4_le hLf (by omega),
      by rw [compSmallCtrlNodes_renameM]; exact bind4_k_le hSC (by omega),
      by rw [compLoopCtrlNodes_renameM]; simp only [Nat.zero_add, Nat.add_zero]; exact hLC'⟩
    · rw [liftCompLen_renameM]; simp only [liftExprLen, qFree, tightExprLen]
      rw [qFree_renameM, qFree_renameM, hQFA, hRFA, tightExprLen_renameM, tightExprLen_renameM]
      simp only [Bool.and_true, ↓reduceIte]; exact bind4_k_le hL (by omega)
    · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap]
      simp only [Nat.zero_add, Nat.add_zero]; exact hQW'
    · rw [compVarCount_renameM]; simp only [exprVarCount]
      rw [exprVarCount_renameM, exprVarCount_renameM]; exact bind4_le hV' (by omega)
  have hCmidF : Lmid Cmid.finish ≤
        qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish + 400 ∧
      compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap Cmid.finish = compQWeight qCap R₀.finish ∧
      compVarCount Cmid.finish ≤
        compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish + 20 ∧
      compLeafNodes Cmid.finish ≤ compSmallCtrlNodes R₀.finish + compLoopCtrlNodes R₀.finish + 6 ∧
      compSmallCtrlNodes Cmid.finish ≤
        compSmallCtrlNodes R₀.finish + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish + 10 ∧
      compLoopCtrlNodes Cmid.finish = compLoopCtrlNodes R₀.finish := by
    obtain ⟨hL, hQW', hV', hLf, hSC, hLC'⟩ := hBase R₀.finish
    dsimp only [Lmid] at hL
    dsimp only [Lmid, Cmid, compilePureAuxRedLift, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1, callAdaptR,
      liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    rw [hA.adaptAOut_eq, hA.adaptOut_eq]
    refine ⟨?_, ?_, ?_, by rw [compLeafNodes_renameM]; exact bind4_le hLf (by omega),
      by rw [compSmallCtrlNodes_renameM]; exact bind4_k_le hSC (by omega),
      by rw [compLoopCtrlNodes_renameM]; simp only [Nat.zero_add, Nat.add_zero]; exact hLC'⟩
    · rw [liftCompLen_renameM]; dsimp only [Expr.renameM]
      simp only [liftExprLen, qFree, tightExprLen, Bool.true_and, ↓reduceIte]
      exact bind4_k_le hL (by omega)
    · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap]
      simp only [Nat.zero_add, Nat.add_zero]; exact hQW'
    · rw [compVarCount_renameM]; dsimp only [Expr.renameM]; simp only [exprVarCount]
      exact bind4_le hV' (by omega)
  refine ⟨⟨fun hSC => ?_, fun hSC hSQ => ?_⟩, ?_, ?_⟩
  · rw [fig8ToSessOps_liftLen_eq]; refine (liftCompLen_elimDynRed_f8 (fun _ => 1100) Rraw).trans ?_
    have hSubI := hSubU _ _ hInitRE hEnvI Cmid.init
    have hSubH := hSubU _ _ ((hSndRE C₂.Q).trans (by decide)) hEnvFst Cmid.handle
    have hSubF := hSubU _ _ ((hSndRE .bool).trans (by decide)) hEnvFst Cmid.finish
    have hSQI : compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init ≤
        compSmallCtrlNodes R₀.init := compSQWeight_le_smallCtrl R₀.init
    have hSQH : compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle ≤
        compSmallCtrlNodes R₀.handle := compSQWeight_le_smallCtrl R₀.handle
    have hSQF : compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤
        compSmallCtrlNodes R₀.finish := compSQWeight_le_smallCtrl R₀.finish
    dsimp only [Lmid] at hCmidI hCmidH hCmidF
    have hComb := fun {a b c a' b' c' d e f g : ℕ}
        (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c')
        (h : (a' + d + 6) + (b' + e + 6) + (c' + f + 6) + 400 ≤ g) =>
      (by omega : (a + d + 6) + (b + e + 6) + (c + f + 6) + 400 ≤ g)
    dsimp only [f8LiftL, Rraw, substQueryRed, liftCompLen]
    simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
    refine hComb hSubI hSubH hSubF ?_
    have hU := fun {l q v lf sc lc l' q' v' lf' sc' lc' : ℕ}
        (hl : l ≤ l') (hq : q = q') (hv : v ≤ v') (hlf : lf ≤ lf') (hsc : sc ≤ sc') (hlc : lc = lc') =>
      (by omega : l + q + 9 * v + (78 + 100) * lf + 12 * sc + (900 + 100) * lc ≤
        l' + q' + 9 * v' + 178 * lf' + 12 * sc' + 1000 * lc')
    have hCI := hU hCmidI.1 hCmidI.2.1 hCmidI.2.2.1 hCmidI.2.2.2.1 hCmidI.2.2.2.2.1 hCmidI.2.2.2.2.2
    have hCH := hU hCmidH.1 hCmidH.2.1 hCmidH.2.2.1 hCmidH.2.2.2.1 hCmidH.2.2.2.2.1 hCmidH.2.2.2.2.2
    have hCF := hU hCmidF.1 hCmidF.2.1 hCmidF.2.2.1 hCmidF.2.2.2.1 hCmidF.2.2.2.2.1 hCmidF.2.2.2.2.2
    exact hComb hCI hCH hCF (by omega)
  · rw [fig8ToSessOps_liftLen_eq]; refine (liftCompLen_elimDynRed_f8 (fun _ => 1100) Rraw).trans ?_
    have hSubI := hSubS _ _ 100 (by decide) hInitRE hEnvI Cmid.init
    have hSubH := hSubS _ _ 15 le_rfl (hSndRE C₂.Q) hEnvFst Cmid.handle
    have hSubF := hSubS _ _ 15 le_rfl (hSndRE .bool) hEnvFst Cmid.finish
    dsimp only [Lmid] at hCmidI hCmidH hCmidF
    have hComb := fun {a b c a' b' c' d e f g : ℕ}
        (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c')
        (h : (a' + d + 6) + (b' + e + 6) + (c' + f + 6) + 400 ≤ g) =>
      (by omega : (a + d + 6) + (b + e + 6) + (c + f + 6) + 400 ≤ g)
    dsimp only [f8LiftL, Rraw, substQueryRed, liftCompLen]
    simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
    refine hComb hSubI hSubH hSubF ?_
    have hS := fun {K l q v sc lc l' q' v' sc' lc' : ℕ}
        (hl : l ≤ l') (hq : q = q') (hv : v ≤ v') (hsc : sc ≤ sc') (hlc : lc = lc') =>
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hl (le_of_eq hq))
        (Nat.mul_le_mul_left 9 hv)) (Nat.mul_le_mul_left (90 + K) hsc))
        (le_of_eq (congrArg ((900 + K) * ·) hlc))
    have hCI := hS (K := 100) hCmidI.1 hCmidI.2.1 hCmidI.2.2.1 hCmidI.2.2.2.2.1 hCmidI.2.2.2.2.2
    have hCH := hS (K := 15) hCmidH.1 hCmidH.2.1 hCmidH.2.2.1 hCmidH.2.2.2.2.1 hCmidH.2.2.2.2.2
    have hCF := hS (K := 15) hCmidF.1 hCmidF.2.1 hCmidF.2.2.1 hCmidF.2.2.2.2.1 hCmidF.2.2.2.2.2
    exact hComb hCI hCH hCF (by omega)
  · rw [fig8ToSessOps_opW_eq]; refine (compOpW_elimDynRed_f8 Rraw).trans ?_
    have hSubW := fun {Γ Δ t} (env : _) (rE : _) (hE : _) (hr : _) (c : _) =>
      compOpW_substQueryComp_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
        (dynOpLen f8OpL) (dynOpW f8OpW) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (fun _ _ _ => le_rfl) (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) 0
        (envMap := env) (rExpr := rE) hE hr (Γ := Γ) (Δ := Δ) (t := t) c
    have hSubI := hSubW _ (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam)) hEnvI
      (by rw [exprOpW_liftStaticE]; rfl) Cmid.init
    have hSubH := hSubW _ (Expr.snd (.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), C₂.Q]) .zero))
      hEnvFst le_rfl Cmid.handle
    have hSubF := hSubW _ (Expr.snd (.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero))
      hEnvFst le_rfl Cmid.finish
    have hQMono : ∀ {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
        (fsaeadMultiAtomicIface ℓ Pt qep qR B0) Γ t),
        compQWeight (fun g => compOpW (dynOpW f8OpW)
          (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g)) c ≤
        compQWeight routerQOpWCap c := by
      intro _ _ c; induction c with
      | query g _ => exact (hRtrWO g).1
      | _ => dsimp only [compQWeight]; omega
    have hQFW : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
        f8OpWExt (liftStaticC (compilePureAuxComp M₀ c)) ≤ compOpW ckaOpW c := fun c =>
      (le_of_eq (compOpW_liftStaticC (dynOpW f8OpW) _)).trans
        (compOpW_compilePureAuxComp_le M₀ f8OpW ckaOpW (ckaOpMacro_opW hℓ defaultIdOf B0)
          (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl) c)
    have hCmidW : f8OpWExt Cmid.init ≤ compOpW ckaOpW R₀.init ∧
        f8OpWExt Cmid.handle ≤ compOpW ckaOpW R₀.handle ∧
        f8OpWExt Cmid.finish ≤ compOpW ckaOpW R₀.finish ∧
        compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.init =
          compQWeight routerQOpWCap R₀.init ∧
        compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.handle =
          compQWeight routerQOpWCap R₀.handle ∧
        compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.finish =
          compQWeight routerQOpWCap R₀.finish := by
      have hWI := hQFW R₀.init; have hWH := hQFW R₀.handle; have hWF := hQFW R₀.finish
      have hQOf := fun {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t) =>
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap c)
      have hQI := hQOf R₀.init; have hQH := hQOf R₀.handle; have hQF' := hQOf R₀.finish
      dsimp only [f8OpWExt, Cmid, compilePureAuxRedLift, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1,
        callAdaptR, compOpW, exprOpW, compQWeight] at hWI hWH hWF ⊢
      rw [hA.splitIn_eq, hA.adaptAIn_eq, hA.adaptAOut_eq, hA.adaptOut_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [compOpW_renameM, exprOpW_renameM]
        dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, exprOpW, dynOpW]
        exact bind4_le hWI (by omega)
      · rw [compOpW_renameM, exprOpW_renameM, exprOpW_renameM, hA.qW, hA.rW]
        exact bind4_le hWH (by omega)
      · rw [compOpW_renameM, exprOpW_renameM, exprOpW_renameM]; dsimp only [exprOpW]
        exact bind4_le hWF (by omega)
      · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]
        simp only [Nat.zero_add, Nat.add_zero]; exact hQI
      · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]
        simp only [Nat.zero_add, Nat.add_zero]; exact hQH
      · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]
        simp only [Nat.zero_add, Nat.add_zero]; exact hQF'
    have hQI := hQMono Cmid.init; have hQH := hQMono Cmid.handle; have hQF' := hQMono Cmid.finish
    dsimp only [f8OpWExt, Rraw, substQueryRed, compOpW, exprOpW] at hCmidW ⊢
    simp only [Nat.mul_zero, Nat.add_zero] at hSubI hSubH hSubF ⊢
    have hAdd3 := fun {a b c a' b' c' B : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c')
        (h : a' + b' + c' ≤ B) => (by omega : a + b + c ≤ B)
    exact hAdd3 hSubI hSubH hSubF
      (hAdd3 (Nat.add_le_add hCmidW.1 hQI) (Nat.add_le_add hCmidW.2.1 hQH)
        (Nat.add_le_add hCmidW.2.2.1 hQF') (by omega))
  · have hCmidOps : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
        f8HmacExt (liftStaticC (compilePureAuxComp M₀ c)) := fun c =>
      compOps_liftStaticC (fun _ h => h) _
        (compOps_compilePureAuxComp M₀ (P := fun o => fig8SmallHmacOpB o = true)
          (exprOps_ckaOpMacro_smallHmac defaultIdOf B0)
          (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial) c)
    have hSubO := fun {Γ Δ t} (env : _) (rE : _) (hE : _) (hr : _) (c : _) (hc : _) =>
      compOps_substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := fsaeadHeaderIface ℓ Pt)
        (mapSamp := fun s _ e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (fun _ _ _ he => by dsimp only [CompOps]; exact he) (fun g => (hRtrWO g).2)
        (envMap := env) (rExpr := rE) hE hr (Γ := Γ) (Δ := Δ) (t := t) c hc
    refine redOps_elimDynRed_smallHmac Rraw ?_ ?_ ?_
    · dsimp only [f8HmacExt, Rraw, substQueryRed]
      exact ⟨hSubO _ _ (fun _ v => by cases v with | zero => trivial | succ w => exact nomatch w)
        (by dsimp only [initRouterStExpr, liftStaticE, ExprOps]; repeat' constructor) Cmid.init
        ⟨by rw [hA.splitIn_eq]; dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, ExprOps]; trivial,
         trivial, trivial, (compOps_renameM _ _).2 (hCmidOps _),
         by rw [hA.adaptAIn_eq]; dsimp only [Expr.wkTop1, Expr.renameM, CompOps, ExprOps]; repeat' constructor⟩,
        by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
    · dsimp only [f8HmacExt, Rraw, substQueryRed]
      exact ⟨hSubO _ _ (fun _ v => by
          cases v with
          | zero => trivial
          | succ w => cases w with | zero => trivial | succ w' => exact nomatch w')
        (by dsimp only [ExprOps]) Cmid.handle
        ⟨trivial, ⟨trivial, (exprOps_renameM _ _).2 hA.qOps⟩,
         trivial, (compOps_renameM _ _).2 (hCmidOps _),
         ⟨⟨trivial, (exprOps_renameM _ _).2 hA.rOps⟩,
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩⟩,
        by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
    · dsimp only [f8HmacExt, Rraw, substQueryRed]
      exact ⟨hSubO _ _ (fun _ v => by
          cases v with
          | zero => trivial
          | succ w => cases w with | zero => trivial | succ w' => exact nomatch w')
        (by dsimp only [ExprOps]) Cmid.finish
        ⟨trivial, by rw [hA.adaptAOut_eq]; dsimp only [Expr.wkTop1, Expr.renameM, CompOps, ExprOps]; repeat' constructor,
         trivial, (compOps_renameM _ _).2 (hCmidOps _),
         by rw [hA.adaptOut_eq]; dsimp only [Expr.wkTop1, Expr.renameM, CompOps, ExprOps]; repeat' constructor⟩,
        by dsimp only [CompOps, ExprOps]⟩

private theorem elimDynRed_fb_tight {κ : Type} {G : OracleSpec κ} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (R_fb : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (fsaeadHeaderIface ℓ Pt) G C₂ .unit .unit .bool .bool)
    (hL : f8LiftL (fun _ => 1100) R_fb.init + f8LiftL (fun _ => 1100) R_fb.handle +
      f8LiftL (fun _ => 1100) R_fb.finish ≤ 600)
    (hW : f8OpWExt R_fb.init + f8OpWExt R_fb.handle + f8OpWExt R_fb.finish = 0)
    (hO : f8HmacExt R_fb.init ∧ f8HmacExt R_fb.handle ∧ f8HmacExt R_fb.finish) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb
    let RS := fig8ToSessOps K decT R
    sessFsL RS.init + sessFsL RS.handle + sessFsL RS.finish ≤ 1000 ∧
    sessOpWSum(RS) = 0 ∧ fig8SmallHmac(R) := by
  refine ⟨?_, ?_, redOps_elimDynRed_smallHmac R_fb hO.1 hO.2.1 hO.2.2⟩
  · rw [fig8ToSessOps_liftLen_eq]; exact (liftCompLen_elimDynRed_f8 (fun _ => 1100) R_fb).trans (by omega)
  · rw [fig8ToSessOps_opW_eq]; exact Nat.eq_zero_of_le_zero ((compOpW_elimDynRed_f8 R_fb).trans hW.le)

private theorem elimDynRed_fb_none {κ : Type} {G : OracleSpec κ} {a b : Ty (atomicSig ℓ Pt)}
    {C₂ : GameCodec (atomicSig ℓ Pt) G} (hR : C₂.R = .sum (.opt a) b) :
    let R_fb : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (fsaeadHeaderIface ℓ Pt) G C₂ .unit .unit .bool .bool :=
      { σ := .unit, init := .ret (.pair .unit .unit),
        handle := hR ▸ .ret (.pair (.inl .none) .unit), finish := .ret (.bool false) }
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb
    let RS := fig8ToSessOps K decT R
    sessFsL RS.init + sessFsL RS.handle + sessFsL RS.finish ≤ 1000 ∧
    sessOpWSum(RS) = 0 ∧ fig8SmallHmac(R) := by
  cases C₂ with
  | mk Q_ R_ cQ cR =>
    dsimp only at hR; subst hR
    exact elimDynRed_fb_tight (K := K) (decT := decT) _
      (by dsimp only [f8LiftL, liftCompLen]
          simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega)
      rfl ⟨by dsimp only [f8HmacExt, CompOps, ExprOps]; repeat' constructor,
           by dsimp only [f8HmacExt, CompOps, ExprOps]; repeat' constructor,
           by dsimp only [f8HmacExt, CompOps, ExprOps]⟩

/-- Generic tight transfer for `elimDynRed LiftF (compileFsMultiAtomicExt ...)` (`redFSAuth`). -/
theorem elimDynRed_compileFsMultiAtomicExt_tight_le (hℓ : ℓ < 10 ^ 6)
    (stage la : Bool) (j qep qR B0 L W QL QW V SC LC : ℕ)
    (hqep : qep < 2 ^ 95) (hB0 : B0 < 2 ^ 95)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      multiFsAdIface (Fig8G Pt ℓ) multiFsPrngCodec .unit .unit .bool .bool)
    (hB : MultiFsSrcBounds B0 L W QL QW V SC LC R₀) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
    let RS := fig8ToSessOps K decT R
    sessFsLSum(RS) ≤ L + QL + 9 * V + 215 * SC + 1180 * LC + 12000 ∧
    sessOpWSum(RS) ≤ W + QW ∧ fig8SmallHmac(R) := by
  have _ := hqep; have _ := hB0; intro R RS
  by_cases hG : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0
  · let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Cmid := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (fSortCKA ℓ Pt)
      (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
      (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle) (compilePureAuxComp M₀ R₀.finish)
    have hDef : compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ =
        substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
          (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) Cmid := by
      dsimp only [compileFsMultiAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    obtain ⟨⟨hLc, _⟩, hW, hO⟩ := elimDynRed_multiFs_core (K := K) (decT := decT) hℓ stage la j qep qR B0
      L W QL QW V SC 0 LC (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) ckaToFig8AdaptersExt_bounds
      routerQLenCap (fun g => by cases g <;> decide) R₀ hB.qfLen hB.opW hB.qLen hB.qOpW hB.varC hB.loopCtrl
    exact ⟨hLc hB.smallCtrl, hW, hO⟩
  · let R_fb : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
        (fsaeadHeaderIface ℓ Pt) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
      { σ := .unit, init := .ret (.pair .unit .unit),
        handle := .ret (.pair (.inl .none) .unit), finish := .ret (.bool false) }
    have hDef : compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ = R_fb := by
      dsimp only [compileFsMultiAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    obtain ⟨hL, hW, hO⟩ := elimDynRed_fb_none (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (C₂ := fig8SmCodec ℓ Pt) rfl
    exact ⟨hL.trans (by omega), hW.le.trans (Nat.zero_le _), hO⟩

/-- Unconditional sharp `qFree`-aware DF transfer core. -/
theorem elimDynRed_compileFsMultiDFAtomicExt_sharp_core (hℓ : ℓ < 10 ^ 6) (stage la : Bool)
    (j qep qR B0 : ℕ) {L W QL QW V SC SQ LC : ℕ}
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      multiFsAdIface (Fig8DFG Pt ℓ) multiFsPrngCodecDF .unit .unit .bool .bool)
    (hQF : qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish ≤ L)
    (hW : compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ W)
    (hQL : compQWeight routerQLenCapSharpVal R₀.init + compQWeight routerQLenCapSharpVal R₀.handle +
      compQWeight routerQLenCapSharpVal R₀.finish ≤ QL)
    (hQW : compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
      compQWeight routerQOpWCap R₀.finish ≤ QW)
    (hV : (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ V)
    (hSC : 2 * compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC)
    (hSQ : 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init +
      compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle +
      compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ SQ)
    (hLC : compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle + compLoopCtrlNodes R₀.finish ≤ LC) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
    let RS := fig8ToSessOps K decT R
    sessFsLSum(RS) ≤ L + QL + 9 * V + 105 * SC + 210 * SQ + 1000 * LC + 15000 ∧
    sessOpWSum(RS) ≤ W + QW ∧ fig8SmallHmac(R) := by
  intro R RS
  by_cases hG : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0
  · let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Cmid := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (fSortCKA ℓ Pt)
      (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
      (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle) (compilePureAuxComp M₀ R₀.finish)
    have hDef : compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ =
        substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
          (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) Cmid := by
      dsimp only [compileFsMultiDFAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    obtain ⟨⟨_, hLs⟩, hW', hO⟩ := elimDynRed_multiFs_core (K := K) (decT := decT) hℓ stage la j qep qR B0
      L W QL QW V SC SQ LC (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) ckaDFToFig8AdaptersExt_bounds
      routerQLenCapSharpVal (fun _ => le_rfl) R₀ hQF hW hQL hQW hV hLC
    exact ⟨hLs hSC hSQ, hW', hO⟩
  · let R_fb : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
        (fsaeadHeaderIface ℓ Pt) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
      { σ := .unit, init := .ret (.pair .unit .unit),
        handle := .ret (.pair (.inl .none) .unit), finish := .ret (.bool false) }
    have hDef : compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ = R_fb := by
      dsimp only [compileFsMultiDFAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    obtain ⟨hL, hW', hO⟩ := elimDynRed_fb_none (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (C₂ := fig8SmCodecDF ℓ Pt) rfl
    exact ⟨hL.trans (by omega), hW'.le.trans (Nat.zero_le _), hO⟩

/-- Tight bound for `elimDynRed LiftF dummyFsStage2AtomicProgExt` (fallback branch). -/
theorem elimDynRed_dummyFsStage2AtomicProgExt_tight_le :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam)
    let RS := fig8ToSessOps K decT R
    sessFsLSum(RS) ≤ 6000 ∧ sessOpWSum(RS) = 0 ∧ fig8SmallHmac(R) := by
  intro R RS
  by_cases hG : ℓ < 10 ^ 6
  · let R_pos := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (I₂ := fsaeadHeaderIface ℓ Pt)
      (C₁ := multiFsPrngCodecDF)
      (fSortCKA ℓ Pt) (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) .unit (.ret (.pair .unit .unit))
      (.caseSum (.var (.succ .zero)) (.caseSum (.var .zero) (.caseSum (.var .zero)
        (.caseSum (.var .zero) (.caseSum (.var .zero)
          (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) .unit))
          (.ret (.pair (.inl (.inl (.inl (.inl (.inr .none))))) .unit)))
        (.ret (.pair (.inl (.inl (.inl (.inr .none)))) .unit)))
        (.ret (.pair (.inl (.inl (.inr .none))) .unit)))
        (.ret (.pair (.inl (.inr .none)) .unit)))
        (.ret (.pair (.inr .none) .unit))) (.ret (.bool false))
    have hDef : dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam = R_pos := by
      dsimp only [dummyFsStage2AtomicProgExt, guardRed]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    have hA := ckaDFToFig8AdaptersExt_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam)
    have hQL := hA.qL; have hRL := hA.rL; have hQFQ := hA.qF; have hQFR := hA.rF
    have hQW := hA.qW; have hRW := hA.rW
    dsimp only [ckaDFToFig8AdaptersExt] at hQL hRL hQFQ hQFR hQW hRW
    refine ⟨?_, ?_, ?_⟩
    · rw [fig8ToSessOps_liftLen_eq]; refine (liftCompLen_elimDynRed_f8 (fun _ => 1100) R_pos).trans ?_
      dsimp only [f8LiftL, R_pos, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2,
        Comp.wkTop3, Expr.wkTop1, callAdaptR, liftStaticC, liftCompLen]
      rw [liftCompLen_renameM, liftCompLen_renameM, liftCompLen_renameM]
      dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, dynOpQTbl, dynOpLen]
      simp only [liftCompLen, liftExprLen, qFree, tightExprLen]
      rw [qFree_renameM, qFree_renameM, qFree_renameM, qFree_renameM, qFree_renameM, hQFQ, hQFR,
        tightExprLen_renameM, tightExprLen_renameM, tightExprLen_renameM, tightExprLen_renameM,
        tightExprLen_renameM]
      simp only [liftExprLen, qFree, dynOpQTbl, tightExprLen, dynOpLen, liftStaticE, Option.isSome,
        Bool.not_false, Bool.and_true, ↓reduceIte]; omega
    · rw [fig8ToSessOps_opW_eq]
      refine Nat.eq_zero_of_le_zero ((compOpW_elimDynRed_f8 R_pos).trans ?_)
      dsimp only [f8OpWExt, R_pos, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2,
        Comp.wkTop3, Expr.wkTop1, callAdaptR, liftStaticC]
      simp only [compOpW, exprOpW, compOpW_renameM, exprOpW_renameM, hQW, hRW]
      dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, liftStaticE, exprOpW, dynOpW]; omega
    · refine redOps_elimDynRed_smallHmac R_pos ?_ ?_ ?_
      · exact ⟨by dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, ExprOps]; trivial,
          trivial, trivial, (compOps_renameM _ _).2
            (by dsimp only [liftStaticC, liftStaticE, CompOps, ExprOps]; repeat' constructor),
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
      · exact ⟨trivial, ⟨trivial, (exprOps_renameM _ _).2 hA.qOps⟩,
          trivial, (compOps_renameM _ _).2
            (by dsimp only [liftStaticC, liftStaticE, CompOps, ExprOps]; repeat' constructor),
          ⟨⟨trivial, (exprOps_renameM _ _).2 hA.rOps⟩,
            by dsimp only [CompOps, ExprOps]; repeat' constructor⟩⟩
      · exact ⟨trivial, by dsimp only [ckaDFToFig8AdaptersExt, Expr.wkTop1, CompOps, ExprOps]; repeat' constructor,
          trivial, (compOps_renameM _ _).2
            (by dsimp only [liftStaticC, liftStaticE, CompOps, ExprOps]),
          by dsimp only [ckaDFToFig8AdaptersExt, Expr.wkTop1, CompOps, ExprOps]; repeat' constructor⟩
  · let R_fb : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
        (fsaeadHeaderIface ℓ Pt) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
      { σ := .unit, init := .ret (.pair .unit .unit),
        handle := .ret (.pair (.inl .none) .unit), finish := .ret (.bool false) }
    have hDef : dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam = R_fb := by
      dsimp only [dummyFsStage2AtomicProgExt, guardRed]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    obtain ⟨hL, hW, hO⟩ := elimDynRed_fb_none (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (C₂ := fig8SmCodecDF ℓ Pt) rfl
    exact ⟨hL.trans (by omega), hW, hO⟩

/-- Tight bound for `elimDynRed LiftF (liftStaticRed (dummyFig8SmRed ...))`. -/
theorem elimDynRed_liftStaticRed_dummyFig8SmRed_tight_le :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (liftStaticRed (dummyFig8SmRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)))
    let RS := fig8ToSessOps K decT R
    sessFsLSum(RS) ≤ 1000 ∧ sessOpWSum(RS) = 0 ∧ fig8SmallHmac(R) :=
  elimDynRed_fb_tight (K := K) (decT := decT) _
    (by dsimp only [f8LiftL, liftStaticRed, dummyFig8SmRed, liftStaticC, liftStaticE, liftCompLen]
        simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega)
    rfl ⟨by dsimp only [f8HmacExt, liftStaticRed, dummyFig8SmRed, liftStaticC, liftStaticE,
              CompOps, ExprOps]; repeat' constructor,
         by dsimp only [f8HmacExt, liftStaticRed, dummyFig8SmRed, liftStaticC, liftStaticE,
              CompOps, ExprOps]; repeat' constructor, trivial⟩

/-- Tight bound for `elimDynRed LiftF (liftStaticRed (dummyFig8SmDFRed ...))`. -/
theorem elimDynRed_liftStaticRed_dummyFig8SmDFRed_tight_le :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (liftStaticRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)))
    let RS := fig8ToSessOps K decT R
    sessFsLSum(RS) ≤ 1000 ∧ sessOpWSum(RS) = 0 ∧ fig8SmallHmac(R) :=
  elimDynRed_fb_tight (K := K) (decT := decT) _
    (by dsimp only [f8LiftL, liftStaticRed, dummyFig8SmDFRed, liftStaticC, liftStaticE, liftCompLen]
        simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega)
    rfl ⟨by dsimp only [f8HmacExt, liftStaticRed, dummyFig8SmDFRed, liftStaticC, liftStaticE,
              CompOps, ExprOps]; repeat' constructor,
         by dsimp only [f8HmacExt, liftStaticRed, dummyFig8SmDFRed, liftStaticC, liftStaticE,
              CompOps, ExprOps]; repeat' constructor, trivial⟩

end MultiFsTransfers

end Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros

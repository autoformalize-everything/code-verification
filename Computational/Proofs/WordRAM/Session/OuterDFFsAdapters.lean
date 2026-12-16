/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthBody  -- proof-setup: allow-public-import isWireOnly, noOpExpr, RouterQueryCert, and wire helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap  -- proof-setup: allow-public-import primAnsOk_fs_opCap, primQueryBnd_fs_opCap, and shiftedBfs*OpCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters  -- proof-setup: allow-public-import fig8SrcRDFT, adaptQDFVal, adaptRDFVal, Fig8DFROutBound appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import DFPkgFs and outerDFQinOf appear in exported signatures
public import Computational.Proofs.WordRAM.Session.KitDFSimBridge  -- proof-setup: allow-public-import DFSimPkg.of_kitTriple appears in exported bridges
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs  -- proof-setup: allow-public-import ckaCoinBranchDFRed and multi-FS DF atomic programs appear in exported signatures
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits

/-!
# Multi-Session FS-AEAD `DeliverForge` Adapter & Operator Bridge (`OuterDFFsAdapters`, `#56` & `#59`)

**Not trusted.** Shared foundation for closing **`#56` (`SESS-ODF-6`, `B_fs2` & `B_fs3`)** and
**`#59` (`SESS-ODF-9`, `B_fs_u`)**:
* §1: Wire-substitution invariance (`SessOK.liftReE_substExpr_wire`) & `SubstSrcOK` combinators.
* §2: Multi-session FS-AEAD `CKAOp` certificate bundle (`FsMultiOpCerts`).
* §3: `compileFsMultiDFAtomic` adapter peeling, `ckaCoinBranchDFRed` combinators, & `DFPkgFs`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun ckaSMCodecDF ckaSig)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag prngSMCodecDF prngSig)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface healEpoch)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.E2E.RAM (Fig8DFG FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase BV256 Comp CostedReduction Env Expr FSAEADTag
  IdKey Iface Ops PlainT PtT Sig Ty UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig
  ckaStT fig8SmCodecDF fsRecvStT fsSendStT fsaeadHeaderIface lctT liftRen lpubT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFFsAdapters

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr idKeyLitExpr_eval)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy mapVarAux)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callAdaptR callAdaptR_eval
  callPureMacroAux compilePureAuxComp compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaDFToFig8Adapters fSortCKA
  fig8AdaptQDF fig8AdaptRDF fig8SplitIn fig8SrcQDFT fig8SrcRDFT)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (ckaOpMacro fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiDFAtomic envFst2
  envId1 evalEnvMap exprWk1 fsMultiPureAuxBundle fsaeadMultiAtomicIface initRouterStExpr liftEnv1
  liftEnv2 liftEnvFold liftEnvFst liftEnvMk3 liftEnvPred2 routerQueryMacro routerStTy
  substExpr substExpr_eval substNoQueryComp substQueryComp substQueryRed toFsTag)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed coinBranchRed
  redFSAuthDFCasePaperMultiAtomicProg redFSAuthDFPaperMultiBucketAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg_eq_compile redFSAuthDFShiftedDir2PaperMultiAtomicProg
  redFSAuthDFShiftedPaperMultiAtomicProg renSkip1 renWk1)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC dropSamplePtSamp inlOpsC
  inlOpsE isSamplePt noSamp ptStbl sessBaseIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LExprOK SessOK.liftRe_ret
  SessOK.liftRe_sample_bool)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsChalQC_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.KitDFSimBridge (DFSimPkg.of_kitTriple)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftRe_sample_bv256
  SessOK.liftRe_sample_pt)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (adaptQDFVal
  adaptRDFVal fig8AdaptQDF_eval_eq fig8AdaptRDF_eval_eq fig8AdaptRDF_match_and_outBound sessReI)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg Fig8DFROutBound
  valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.OuterDFEnginePureSOK (EngineWordFit)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimAnsOk PrimQueryBnd
  ckaInitAExpr_ok ckaInitBExpr_ok ckaRecvExpr_ok ckaSendExpr_ok defaultEExpr_ok eqEExpr_ok
  eqMExpr_ok eqPtExpr_ok fits_mono fsInitRecvExpr_ok fsInitSendExpr_ok fsSendExpr_ok lamIExpr_ok
  optBytesLen prngInitExpr_ok prngUpExpr_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (fitsBytesHead_of_ramWidthOK
  primAnsOk_fs_opCap primQueryBnd_fs_opCap primQueryBnd_opCap_eqs sessOpByteCap sessOpByteCap_eq
  shiftedBfsRecvOpCap shiftedBfsSendOpCap shiftedFsRecvPost shiftedFsRecvPre shiftedFsSendPost
  shiftedFsSendPre shiftedRsInitPost shiftedSsInitPost)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv (ckaOpMacro_fsReceive_ok)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (redOps_compileFsMultiDFAtomic)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (DFPkgFs outerDFQinOf
  outerDFQinOf_hQin outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerPrimCap)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (exprFitsW_of_isWireOnly
  exprFitsW_substExpr exprWork_fig8SplitIn_le exprWork_of_noOpExpr isWireOnly isWireOnly_envFst2
  isWireOnly_liftEnv1 isWireOnly_liftEnvFst isWireOnly_renameM isWireOnly_substExpr
  lExprOK_pair_noOp lExprOK_substPair_wire liftQFree_of_noOpExpr noOpExpr noOpExpr_compilePureAuxExpr
  noOpExpr_of_isWireOnly)
open Computational.Proofs.WordRAM.Session.RedFSAuthPkg (RouterQueryCert exprFitsW_idKeyLitExpr
  exprFitsW_initRouterStExpr initRouterSt_valFitsW)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK kitSessTriple_substQueryRed)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SubstSrcOK fsMultiSampMacro_subst_sessOK)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  fs_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)

/-! ## §1. Wire-Substitution Invariance (`SessOK.liftReE_substExpr_wire`) & `SubstSrcOK` Helpers -/

section WireSubst

/-- Conjoins `ValFitsW w enc t y` to any `SessOK` postcondition at **zero** cost. -/
theorem SessOK.withValFitsW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SessOK w enc A W P cm Q B) :
    SessOK w enc A W P cm (fun ρ y => Q ρ y ∧ ValFitsW w enc t y) B where
  fits := h.fits
  post ρ hp hρ y hy := ⟨h.post ρ hp hρ y hy, h.valFitsW hp hρ hy⟩
  dyn := h.dyn

/-- Map `substExpr envMap` across every embedded `Expr` leaf of a `Comp`. -/
@[expose] def substCompExpr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ Δ : List (Ty S)} → {t : Ty S} → (∀ ⦃u⦄, Var Γ u → Expr O Δ u) → Comp O I Γ t → Comp O I Δ t
  | _, _, _, em, .ret e => .ret (substExpr em e)
  | _, _, _, em, .bind c k => .bind (substCompExpr em c) (substCompExpr (liftEnv1 em) k)
  | _, _, _, em, .ite b c d => .ite (substExpr em b) (substCompExpr em c) (substCompExpr em d)
  | _, _, _, em, .caseOpt e n s =>
      .caseOpt (substExpr em e) (substCompExpr em n) (substCompExpr (liftEnv1 em) s)
  | _, _, _, em, .caseSum e l r =>
      .caseSum (substExpr em e) (substCompExpr (liftEnv1 em) l) (substCompExpr (liftEnv1 em) r)
  | _, _, _, em, .sample s e => .sample s (substExpr em e)
  | _, _, _, em, .query g e => .query g (substExpr em e)
  | _, _, _, em, .iter n e body => .iter n (substExpr em e) (substCompExpr (liftEnv1 em) body)
  | _, _, _, em, .findM K l p => .findM K (substExpr em l) (substCompExpr (liftEnv1 em) p)
  | _, _, _, em, .anyM K l p => .anyM K (substExpr em l) (substCompExpr (liftEnv1 em) p)
  | _, _, _, em, .mapM K l f => .mapM K (substExpr em l) (substCompExpr (liftEnv1 em) f)
  | _, _, _, em, .consumeFirstM K l p mk =>
      .consumeFirstM K (substExpr em l) (substCompExpr (liftEnv1 em) p) (substExpr (liftEnv1 em) mk)
  | _, _, _, em, .foldM K l z f =>
      .foldM K (substExpr em l) (substExpr em z) (substCompExpr (liftEnv2 em) f)

section GenericSyntax

variable {S : Sig} {O : Ops S}

private theorem evalEnvMap_exprWk1 :
    ∀ {Γ Δ : List (Ty S)} {a : Ty S} (em : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (x : a.denote) (ρ : Env Δ),
      evalEnvMap (fun ⦃_⦄ v => exprWk1 (em v)) (.cons x ρ) = evalEnvMap em ρ
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, _, em, x, ρ =>
      congrArg₂ Env.cons (Expr.renameM_eval (em .zero) fun _ _ => rfl)
        (evalEnvMap_exprWk1 (fun ⦃_⦄ v => em (.succ v)) x ρ)

private theorem evalEnvMap_liftEnv1 {Γ Δ : List (Ty S)} {a : Ty S}
    (em : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (x : a.denote) (ρ : Env Δ) :
    evalEnvMap (liftEnv1 em) (.cons x ρ) = .cons x (evalEnvMap em ρ) :=
  congrArg (Env.cons x) (evalEnvMap_exprWk1 em x ρ)

private theorem liftEnv2_eq {Γ Δ : List (Ty S)} {a b : Ty S}
    (em : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) :
    liftEnv2 (a := a) (b := b) em = liftEnv1 (liftEnv1 em) := by
  funext u v; rcases v with _ | _ | v <;> rfl

private theorem evalEnvMap_liftEnv2 {Γ Δ : List (Ty S)} {a b : Ty S}
    (em : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (x : a.denote) (y : b.denote) (ρ : Env Δ) :
    evalEnvMap (liftEnv2 em) (.cons x (.cons y ρ)) = .cons x (.cons y (evalEnvMap em ρ)) := by
  rw [liftEnv2_eq, evalEnvMap_liftEnv1, evalEnvMap_liftEnv1]

theorem isWireOnly_liftEnv2 {Γ Δ : List (Ty S)} {a b : Ty S}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), isWireOnly (liftEnv2 envMap v) = true
  | _, .zero | _, .succ .zero => rfl
  | _, .succ (.succ v) => (isWireOnly_renameM _ _).trans ((isWireOnly_renameM _ _).trans (h v))

theorem noOpExpr_liftEnv2 {Γ Δ : List (Ty S)} {a b : Ty S}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), noOpExpr (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), noOpExpr (liftEnv2 envMap v) = true
  | _, .zero | _, .succ .zero => rfl
  | _, .succ (.succ v) =>
      (RedFSAuthBody.noOpExpr_renameM _ _).trans ((RedFSAuthBody.noOpExpr_renameM _ _).trans (h v))

/-- `exprWork` is invariant under `substExpr` whenever every substituted expression is op-free. -/
theorem exprWork_substExpr_noOp (wf : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), noOpExpr (envMap v) = true) →
      (e : Expr O Γ t) → (ρ : Env Δ) →
      exprWork wf (substExpr envMap e) ρ = exprWork wf e (evalEnvMap envMap ρ) := by
  intro Γ Δ t envMap hNo e ρ
  induction e generalizing Δ with
  | var v => exact exprWork_of_noOpExpr wf (envMap v) (hNo v) ρ
  | caseOpt e n s ihe ihn ihs =>
      simp only [substExpr, exprWork, substExpr_eval, ihe envMap hNo ρ]
      cases e.eval (evalEnvMap envMap ρ) with
      | none => exact congrArg (_ + ·) (ihn envMap hNo ρ)
      | some x =>
          dsimp only [Option.elim]
          rw [ihs _ (RedFSAuthBody.noOpExpr_liftEnv1 hNo), evalEnvMap_liftEnv1]
  | caseSum e l r ihe ihl ihr =>
      simp only [substExpr, exprWork, substExpr_eval, ihe envMap hNo ρ]
      cases e.eval (evalEnvMap envMap ρ) with
      | inl x =>
          dsimp only [Sum.elim]
          rw [ihl _ (RedFSAuthBody.noOpExpr_liftEnv1 hNo), evalEnvMap_liftEnv1]
      | inr y =>
          dsimp only [Sum.elim]
          rw [ihr _ (RedFSAuthBody.noOpExpr_liftEnv1 hNo), evalEnvMap_liftEnv1]
  | letE e b ihe ihb =>
      simp only [substExpr, exprWork, substExpr_eval, ihe envMap hNo ρ]
      rw [ihb _ (RedFSAuthBody.noOpExpr_liftEnv1 hNo), evalEnvMap_liftEnv1]
  | findB _ l p ihl ihp | anyB _ l p ihl ihp | mapB _ l p ihl ihp =>
      have hp : (fun x => exprWork wf (substExpr (liftEnv1 envMap) p) (.cons x ρ)) =
          (fun x => exprWork wf p (.cons x (evalEnvMap envMap ρ))) :=
        funext fun x => by rw [ihp _ (RedFSAuthBody.noOpExpr_liftEnv1 hNo), evalEnvMap_liftEnv1]
      simp only [substExpr, exprWork, substExpr_eval, ihl envMap hNo ρ, hp]
  | foldrB _ l z f ihl ihz ihf =>
      have hfE : (fun y a => (substExpr (liftEnv2 envMap) f).eval (.cons y (.cons a ρ))) =
          (fun y a => f.eval (.cons y (.cons a (evalEnvMap envMap ρ)))) :=
        funext fun y => funext fun a => by rw [substExpr_eval, evalEnvMap_liftEnv2]
      have hfW : (fun y a => exprWork wf (substExpr (liftEnv2 envMap) f) (.cons y (.cons a ρ))) =
          (fun y a => exprWork wf f (.cons y (.cons a (evalEnvMap envMap ρ)))) :=
        funext fun y => funext fun a => by rw [ihf _ (noOpExpr_liftEnv2 hNo), evalEnvMap_liftEnv2]
      dsimp only [substExpr, exprWork]
      rw [substExpr_eval, substExpr_eval, ihl envMap hNo ρ, ihz envMap hNo ρ, hfE, hfW]
  | _ => simp [substExpr, exprWork, substExpr_eval, *]

theorem wireEval_substCompExpr {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (c : Comp O I Γ t) (ρ : Env Δ),
      wireEval (substCompExpr envMap c) ρ = wireEval c (evalEnvMap envMap ρ) := by
  intro Γ Δ t envMap c ρ
  induction c generalizing Δ with
  | ret e | sample _ e | query _ e => dsimp only [substCompExpr, wireEval]; rw [substExpr_eval]
  | bind c k ihc ihk =>
      simp only [substCompExpr, wireEval, ihc envMap ρ]
      exact bind_congr fun x => by rw [ihk (liftEnv1 envMap) (.cons x ρ), evalEnvMap_liftEnv1]
  | ite b c d ihc ihd =>
      simp only [substCompExpr, wireEval, substExpr_eval, ihc envMap ρ, ihd envMap ρ]
  | caseOpt e n s ihn ihs =>
      simp only [substCompExpr, wireEval, substExpr_eval]
      cases e.eval (evalEnvMap envMap ρ) with
      | none => exact ihn envMap ρ
      | some x => dsimp only; rw [ihs (liftEnv1 envMap) (.cons x ρ), evalEnvMap_liftEnv1]
  | caseSum e l r ihl ihr =>
      simp only [substCompExpr, wireEval, substExpr_eval]
      cases e.eval (evalEnvMap envMap ρ) with
      | inl x => dsimp only; rw [ihl (liftEnv1 envMap) (.cons x ρ), evalEnvMap_liftEnv1]
      | inr y => dsimp only; rw [ihr (liftEnv1 envMap) (.cons y ρ), evalEnvMap_liftEnv1]
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
      have hb : (fun x => wireEval (substCompExpr (liftEnv1 envMap) body) (.cons x ρ)) =
          (fun x => wireEval body (.cons x (evalEnvMap envMap ρ))) :=
        funext fun x => by rw [ih (liftEnv1 envMap) (.cons x ρ), evalEnvMap_liftEnv1]
      simp only [substCompExpr, wireEval, substExpr_eval, hb]
  | consumeFirstM _ l p mk ih =>
      have hp : (fun x => wireEval (substCompExpr (liftEnv1 envMap) p) (.cons x ρ)) =
          (fun x => wireEval p (.cons x (evalEnvMap envMap ρ))) :=
        funext fun x => by rw [ih (liftEnv1 envMap) (.cons x ρ), evalEnvMap_liftEnv1]
      have hmk : (fun x => (substExpr (liftEnv1 envMap) mk).eval (.cons x ρ)) =
          (fun x => mk.eval (.cons x (evalEnvMap envMap ρ))) :=
        funext fun x => by rw [substExpr_eval, evalEnvMap_liftEnv1]
      dsimp only [substCompExpr, wireEval]; rw [substExpr_eval, hp, hmk]
  | foldM _ l z f ih =>
      have hf : (fun x a => wireEval (substCompExpr (liftEnv2 envMap) f) (.cons x (.cons a ρ))) =
          (fun x a => wireEval f (.cons x (.cons a (evalEnvMap envMap ρ)))) :=
        funext fun x => funext fun a => by
          rw [ih (liftEnv2 envMap) (.cons x (.cons a ρ)), evalEnvMap_liftEnv2]
      simp only [substCompExpr, wireEval, substExpr_eval, hf]

theorem envFitsW_evalEnvMap_wire (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) →
      ∀ {ρ : Env Δ}, EnvFitsW w enc ρ → EnvFitsW w enc (evalEnvMap envMap ρ)
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, em, hw, _, hρ =>
      ⟨exprFitsW_val w enc (em .zero) _ hρ (exprFitsW_of_isWireOnly w enc (em .zero) (hw .zero) _),
       envFitsW_evalEnvMap_wire w enc (fun _ v => em (.succ v)) (fun _ v => hw (.succ v)) hρ⟩

theorem compFitsW_substCompExpr_wire {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) →
      (c : Comp O I Γ t) → (ρ : Env Δ) →
      compFitsW w enc A c (evalEnvMap envMap ρ) →
      compFitsW w enc A (substCompExpr envMap c) ρ := by
  intro Γ Δ t envMap hw c ρ hc
  have hEF : ∀ {Γ' Δ' t'} (em : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u)
      (_ : ∀ ⦃u⦄ (v : Var Γ' u), isWireOnly (em v) = true) (e : Expr O Γ' t') (ρ' : Env Δ'),
      exprFitsW w enc e (evalEnvMap em ρ') → exprFitsW w enc (substExpr em e) ρ' :=
    fun em hwm e ρ' h =>
      exprFitsW_substExpr w enc em e ρ' (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w enc _ (hwm v) ρ') h
  induction c generalizing Δ with
  | ret e => exact hEF envMap hw e ρ hc
  | sample _ e | query _ e =>
      dsimp only [substCompExpr, compFitsW] at hc ⊢; rw [substExpr_eval]
      exact ⟨hEF envMap hw e ρ hc.1, hc.2⟩
  | bind c k ihc ihk =>
      dsimp only [substCompExpr, compFitsW] at hc ⊢; rw [wireEval_substCompExpr]
      exact ⟨ihc envMap hw ρ hc.1, fun x hx => ⟨(hc.2 x hx).1,
        ihk _ (isWireOnly_liftEnv1 hw) (.cons x ρ) (by rw [evalEnvMap_liftEnv1]; exact (hc.2 x hx).2)⟩⟩
  | ite b c d ihc ihd =>
      dsimp only [substCompExpr, compFitsW] at hc ⊢; rw [substExpr_eval]
      refine ⟨hEF envMap hw b ρ hc.1, ?_⟩
      cases hb : b.eval (evalEnvMap envMap ρ) <;>
        (rw [hb] at hc; first | exact ihd envMap hw ρ hc.2 | exact ihc envMap hw ρ hc.2)
  | caseOpt e n s ihn ihs =>
      dsimp only [substCompExpr, compFitsW] at hc ⊢; rw [substExpr_eval]
      refine ⟨hEF envMap hw e ρ hc.1, ?_⟩
      cases he : e.eval (evalEnvMap envMap ρ) with
      | none => rw [he] at hc; exact ihn envMap hw ρ hc.2
      | some x =>
          rw [he] at hc; dsimp only at hc ⊢
          exact ihs _ (isWireOnly_liftEnv1 hw) (.cons x ρ) (by rw [evalEnvMap_liftEnv1]; exact hc.2)
  | caseSum e l r ihl ihr =>
      dsimp only [substCompExpr, compFitsW] at hc ⊢; rw [substExpr_eval]
      refine ⟨hEF envMap hw e ρ hc.1, ?_⟩
      cases he : e.eval (evalEnvMap envMap ρ) with
      | inl x =>
          rw [he] at hc; dsimp only at hc ⊢
          exact ihl _ (isWireOnly_liftEnv1 hw) (.cons x ρ) (by rw [evalEnvMap_liftEnv1]; exact hc.2)
      | inr y =>
          rw [he] at hc; dsimp only at hc ⊢
          exact ihr _ (isWireOnly_liftEnv1 hw) (.cons y ρ) (by rw [evalEnvMap_liftEnv1]; exact hc.2)
  | iter _ e body ih =>
      have hb : (fun a => wireEval (substCompExpr (liftEnv1 envMap) body) (.cons a ρ)) =
          (fun a => wireEval body (.cons a (evalEnvMap envMap ρ))) :=
        funext fun a => by rw [wireEval_substCompExpr, evalEnvMap_liftEnv1]
      dsimp only [substCompExpr, compFitsW] at hc ⊢; rw [substExpr_eval, hb]
      exact ⟨hc.1, hEF envMap hw e ρ hc.2.1, fun j hj a ha => ⟨(hc.2.2 j hj a ha).1,
        ih _ (isWireOnly_liftEnv1 hw) (.cons a ρ)
          (by rw [evalEnvMap_liftEnv1]; exact (hc.2.2 j hj a ha).2)⟩⟩
  | findM _ l p ih | anyM _ l p ih | mapM _ l p ih =>
      dsimp only [substCompExpr, compFitsW] at hc ⊢; rw [substExpr_eval]
      exact ⟨hc.1, hEF envMap hw l ρ hc.2.1, fun x hx =>
        ih _ (isWireOnly_liftEnv1 hw) (.cons x ρ) (by rw [evalEnvMap_liftEnv1]; exact hc.2.2 x hx)⟩
  | consumeFirstM _ l p mk ih =>
      dsimp only [substCompExpr, compFitsW] at hc ⊢; rw [substExpr_eval]
      exact ⟨hc.1, hEF envMap hw l ρ hc.2.1, fun x hx =>
        ⟨ih _ (isWireOnly_liftEnv1 hw) (.cons x ρ)
            (by rw [evalEnvMap_liftEnv1]; exact (hc.2.2 x hx).1),
         hEF _ (isWireOnly_liftEnv1 hw) mk (.cons x ρ)
            (by rw [evalEnvMap_liftEnv1]; exact (hc.2.2 x hx).2)⟩⟩
  | foldM _ l z f ih =>
      have hf : (fun x a => wireEval (substCompExpr (liftEnv2 envMap) f) (.cons x (.cons a ρ))) =
          (fun x a => wireEval f (.cons x (.cons a (evalEnvMap envMap ρ)))) :=
        funext fun x => funext fun a => by rw [wireEval_substCompExpr, evalEnvMap_liftEnv2]
      dsimp only [substCompExpr, compFitsW] at hc ⊢; rw [substExpr_eval, substExpr_eval, hf]
      exact ⟨hc.1, hEF envMap hw l ρ hc.2.1, hEF envMap hw z ρ hc.2.2.1, fun j hj x hx a ha =>
        ⟨(hc.2.2.2 j hj x hx a ha).1, ih _ (isWireOnly_liftEnv2 hw) (.cons x (.cons a ρ))
          (by rw [evalEnvMap_liftEnv2]; exact (hc.2.2.2 j hj x hx a ha).2)⟩⟩

theorem dynX_substCompExpr_noOp {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) (W : SiteD O I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u),
      (∀ ⦃u⦄ (v : Var Γ u), noOpExpr (envMap v) = true) →
      (c : Comp O I Γ t) → (ρ : Env Δ) →
      dynX A W (substCompExpr envMap c) ρ = dynX A W c (evalEnvMap envMap ρ) := by
  intro Γ Δ t envMap hNo c ρ
  induction c generalizing Δ with
  | ret e => exact exprWork_substExpr_noOp W.f envMap hNo e ρ
  | sample _ e | query _ e =>
      simp only [substCompExpr, dynX, substExpr_eval, exprWork_substExpr_noOp W.f envMap hNo e ρ]
  | bind c k ihc ihk =>
      have hk : (fun x => dynX A W (substCompExpr (liftEnv1 envMap) k) (.cons x ρ)) =
          (fun x => dynX A W k (.cons x (evalEnvMap envMap ρ))) :=
        funext fun x => by rw [ihk _ (RedFSAuthBody.noOpExpr_liftEnv1 hNo), evalEnvMap_liftEnv1]
      simp only [substCompExpr, dynX, wireEval_substCompExpr, ihc envMap hNo ρ, hk]
  | ite b c d ihc ihd =>
      simp only [substCompExpr, dynX, substExpr_eval, exprWork_substExpr_noOp W.f envMap hNo b ρ,
        ihc envMap hNo ρ, ihd envMap hNo ρ]
  | caseOpt e n s ihn ihs =>
      simp only [substCompExpr, dynX, substExpr_eval, exprWork_substExpr_noOp W.f envMap hNo e ρ]
      cases e.eval (evalEnvMap envMap ρ) with
      | none => exact congrArg (_ + ·) (ihn envMap hNo ρ)
      | some x =>
          dsimp only [Option.elim]
          rw [ihs _ (RedFSAuthBody.noOpExpr_liftEnv1 hNo), evalEnvMap_liftEnv1]
  | caseSum e l r ihl ihr =>
      simp only [substCompExpr, dynX, substExpr_eval, exprWork_substExpr_noOp W.f envMap hNo e ρ]
      cases e.eval (evalEnvMap envMap ρ) with
      | inl x =>
          dsimp only [Sum.elim]
          rw [ihl _ (RedFSAuthBody.noOpExpr_liftEnv1 hNo), evalEnvMap_liftEnv1]
      | inr y =>
          dsimp only [Sum.elim]
          rw [ihr _ (RedFSAuthBody.noOpExpr_liftEnv1 hNo), evalEnvMap_liftEnv1]
  | iter n e body ih =>
      have hbW : (fun a => wireEval (substCompExpr (liftEnv1 envMap) body) (.cons a ρ)) =
          (fun a => wireEval body (.cons a (evalEnvMap envMap ρ))) :=
        funext fun a => by rw [wireEval_substCompExpr, evalEnvMap_liftEnv1]
      dsimp only [substCompExpr, dynX]
      rw [exprWork_substExpr_noOp W.f envMap hNo e ρ, substExpr_eval]
      refine congrArg (_ + ·) (congrArg (n * ·) (congrArg sSup (Set.ext fun v =>
        exists_congr fun _ => and_congr_right fun _ => by
          rw [hbW]; exact exists_congr fun a => and_congr_right fun _ => by
            rw [ih _ (RedFSAuthBody.noOpExpr_liftEnv1 hNo), evalEnvMap_liftEnv1])))
  | findM _ l p ih | anyM _ l p ih | mapM _ l p ih =>
      have hp : (fun x => dynX A W (substCompExpr (liftEnv1 envMap) p) (.cons x ρ)) =
          (fun x => dynX A W p (.cons x (evalEnvMap envMap ρ))) :=
        funext fun x => by rw [ih _ (RedFSAuthBody.noOpExpr_liftEnv1 hNo), evalEnvMap_liftEnv1]
      simp only [substCompExpr, dynX, substExpr_eval, exprWork_substExpr_noOp W.f envMap hNo l ρ, hp]
  | consumeFirstM _ l p mk ih =>
      have hp : (fun x => dynX A W (substCompExpr (liftEnv1 envMap) p) (.cons x ρ) +
            exprWork W.f (substExpr (liftEnv1 envMap) mk) (.cons x ρ)) =
          (fun x => dynX A W p (.cons x (evalEnvMap envMap ρ)) +
            exprWork W.f mk (.cons x (evalEnvMap envMap ρ))) :=
        funext fun x => by
          rw [ih _ (RedFSAuthBody.noOpExpr_liftEnv1 hNo),
            exprWork_substExpr_noOp W.f _ (RedFSAuthBody.noOpExpr_liftEnv1 hNo), evalEnvMap_liftEnv1]
      simp only [substCompExpr, dynX, substExpr_eval, exprWork_substExpr_noOp W.f envMap hNo l ρ, hp]
  | foldM K l z f ih =>
      have hfW : (fun x a => wireEval (substCompExpr (liftEnv2 envMap) f) (.cons x (.cons a ρ))) =
          (fun x a => wireEval f (.cons x (.cons a (evalEnvMap envMap ρ)))) :=
        funext fun x => funext fun a => by rw [wireEval_substCompExpr, evalEnvMap_liftEnv2]
      dsimp only [substCompExpr, dynX]
      rw [exprWork_substExpr_noOp W.f envMap hNo l ρ, exprWork_substExpr_noOp W.f envMap hNo z ρ,
        substExpr_eval, substExpr_eval]
      refine congrArg ((exprWork W.f l (evalEnvMap envMap ρ) +
          exprWork W.f z (evalEnvMap envMap ρ)) + ·)
        (congrArg (K * ·) (congrArg sSup (Set.ext fun v =>
          exists_congr fun _ => and_congr_right fun _ => exists_congr fun x =>
            and_congr_right fun _ => by
              rw [hfW]; exact exists_congr fun a => and_congr_right fun _ => by
                rw [ih _ (noOpExpr_liftEnv2 hNo), evalEnvMap_liftEnv2])))

/-- `SessOK` transfers along `substCompExpr envMap` for any `isWireOnly` environment map. -/
theorem SessOK.substCompExpr_wire {ι : Type} {T : OracleSpec ι} {J : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J} {Wd : SiteD O J}
    {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (hw : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    {P : Env Γ → Prop} {c : Comp O J Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd (fun ρ => P (evalEnvMap envMap ρ)) (substCompExpr envMap c)
      (fun ρ y => Q (evalEnvMap envMap ρ) y) B where
  fits ρ hp hρ := compFitsW_substCompExpr_wire w enc A envMap hw c ρ
    (h.fits (evalEnvMap envMap ρ) hp (envFitsW_evalEnvMap_wire w enc envMap hw hρ))
  post ρ hp hρ y hy := by
    rw [wireEval_substCompExpr] at hy
    exact h.post (evalEnvMap envMap ρ) hp (envFitsW_evalEnvMap_wire w enc envMap hw hρ) y hy
  dyn ρ hp hρ := by
    rw [dynX_substCompExpr_noOp A Wd envMap (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (hw v)) c ρ]
    exact h.dyn (evalEnvMap envMap ρ) hp (envFitsW_evalEnvMap_wire w enc envMap hw hρ)

/-! ### Syntactic commutation of `liftReE` with `substCompExpr` on `isWireOnly` maps -/

private theorem isWireOnly_inlOpsE {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₁ Γ t) (h : isWireOnly e = true) : isWireOnly (inlOpsE (O₂ := O₂) e) = true := by
  induction e <;> simp_all [isWireOnly, inlOpsE]

private theorem inlOpsE_renameM {O₁ O₂ : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O₁ Γ t) :
    inlOpsE (O₂ := O₂) (e.renameM ξ) = (inlOpsE (O₂ := O₂) e).renameM ξ := by
  induction e generalizing Δ with
  | op _ _ ih => exact congrArg (Expr.op _) (ih ξ)
  | _ => simp [Expr.renameM, inlOpsE, *]

private theorem liftEnv1_inlOpsE {O₁ O₂ : Ops S} {Γ Δ : List (Ty S)} {a : Ty S}
    (em : ∀ ⦃u⦄, Var Γ u → Expr O₁ Δ u) :
    (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (liftEnv1 (a := a) em v)) =
      liftEnv1 (a := a) (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (em v)) := by
  funext u v; cases v with | zero => rfl | succ v => exact inlOpsE_renameM (O₂ := O₂) _ (em v)

private theorem liftEnv2_inlOpsE {O₁ O₂ : Ops S} {Γ Δ : List (Ty S)} {a b : Ty S}
    (em : ∀ ⦃u⦄, Var Γ u → Expr O₁ Δ u) :
    (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (liftEnv2 (a := a) (b := b) em v)) =
      liftEnv2 (a := a) (b := b) (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (em v)) := by
  rw [liftEnv2_eq, liftEnv2_eq, liftEnv1_inlOpsE, liftEnv1_inlOpsE]

private theorem inlOpsE_substExpr {O₁ O₂ : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (em : ∀ ⦃u⦄, Var Γ u → Expr O₁ Δ u) (e : Expr O₁ Γ t) :
    inlOpsE (O₂ := O₂) (substExpr em e) =
      substExpr (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (em v)) (inlOpsE (O₂ := O₂) e) := by
  induction e generalizing Δ with
  | op _ _ ih => exact congrArg (Expr.op _) (ih em)
  | _ => simp [substExpr, inlOpsE, liftEnv1_inlOpsE, liftEnv2_inlOpsE, *]

private theorem qFree_of_noOpExpr {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : noOpExpr e = true) :
    qFree tbl e = true := by
  induction e <;> simp_all [noOpExpr, qFree]

private theorem qFree_of_isWireOnly {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : isWireOnly e = true) :
    qFree tbl e = true :=
  qFree_of_noOpExpr tbl e (noOpExpr_of_isWireOnly e h)

private theorem qFree_substExpr_wire {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    {Γ Δ : List (Ty S)} {t : Ty S} (em : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (hw : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (em v) = true) (e : Expr O Γ t) :
    qFree tbl (substExpr em e) = qFree tbl e := by
  induction e generalizing Δ <;>
    simp [substExpr, qFree, qFree_of_isWireOnly, isWireOnly_liftEnv1, isWireOnly_liftEnv2, *]

private theorem liftRen_comp_eq {Γ₁ Γ₂ Γ₃ : List (Ty S)} {a : Ty S}
    {ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u}
    {ξ₃ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u} (h : ∀ ⦃u⦄ (v : Var Γ₁ u), ξ₂ (ξ₁ v) = ξ₃ v) :
    ∀ ⦃u⦄ (v : Var (a :: Γ₁) u), liftRen ξ₂ (liftRen ξ₁ v) = liftRen ξ₃ v
  | _, .zero => rfl
  | _, .succ v => congrArg Var.succ (h v)

private theorem expr_renameM_comp_eq {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S}
    {ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u}
    {ξ₃ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u} (h : ∀ ⦃u⦄ (v : Var Γ₁ u), ξ₂ (ξ₁ v) = ξ₃ v)
    (e : Expr O Γ₁ t) : (e.renameM ξ₁).renameM ξ₂ = e.renameM ξ₃ := by
  induction e generalizing Γ₂ Γ₃ <;> simp [Expr.renameM, liftRen_comp_eq, *]

private theorem comp_renameM_comp_eq {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S} {ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u}
    {ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u} {ξ₃ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₃ u}
    (h : ∀ ⦃u⦄ (v : Var Γ₁ u), ξ₂ (ξ₁ v) = ξ₃ v) (c : Comp O I Γ₁ t) :
    (c.renameM ξ₁).renameM ξ₂ = c.renameM ξ₃ := by
  induction c generalizing Γ₂ Γ₃ <;> simp [Comp.renameM, expr_renameM_comp_eq, liftRen_comp_eq, *]

private theorem expr_renameM_eq_of_comp {Γ₁ Γ₂ Γ₂' Γ₃ : List (Ty S)} {t : Ty S}
    {ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u}
    {ζ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂' u} {ζ₂ : ∀ ⦃u⦄, Var Γ₂' u → Var Γ₃ u}
    (e : Expr O Γ₁ t) (h : ∀ ⦃u⦄ (v : Var Γ₁ u), ξ₂ (ξ₁ v) = ζ₂ (ζ₁ v)) :
    (e.renameM ξ₁).renameM ξ₂ = (e.renameM ζ₁).renameM ζ₂ :=
  (expr_renameM_comp_eq (ξ₃ := fun ⦃_⦄ v => ζ₂ (ζ₁ v)) h e).trans
    (expr_renameM_comp_eq (fun _ _ => rfl) e).symm

private theorem expr_renameM3_eq {Γ₁ Γ₂ Γ₃ Γ₄ : List (Ty S)} {t : Ty S}
    (ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u)
    (ξ₃ : ∀ ⦃u⦄, Var Γ₃ u → Var Γ₄ u) (ζ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₄ u)
    (h : ∀ ⦃u⦄ (v : Var Γ₁ u), ξ₃ (ξ₂ (ξ₁ v)) = ζ v) (e : Expr O Γ₁ t) :
    ((e.renameM ξ₁).renameM ξ₂).renameM ξ₃ = e.renameM ζ :=
  (congrArg (Expr.renameM ξ₃) (expr_renameM_comp_eq (ξ₃ := fun ⦃_⦄ v => ξ₂ (ξ₁ v))
    (fun _ _ => rfl) e)).trans (expr_renameM_comp_eq h e)

private theorem expr_renameM3_eq_of_comp {Γ₁ Γ₂ Γ₃ Γ₂' Γ₃' Γ₄ : List (Ty S)} {t : Ty S}
    {ξ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ξ₂ : ∀ ⦃u⦄, Var Γ₂ u → Var Γ₃ u}
    {ξ₃ : ∀ ⦃u⦄, Var Γ₃ u → Var Γ₄ u} {ζ₁ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂' u}
    {ζ₂ : ∀ ⦃u⦄, Var Γ₂' u → Var Γ₃' u} {ζ₃ : ∀ ⦃u⦄, Var Γ₃' u → Var Γ₄ u}
    (e : Expr O Γ₁ t) (h : ∀ ⦃u⦄ (v : Var Γ₁ u), ξ₃ (ξ₂ (ξ₁ v)) = ζ₃ (ζ₂ (ζ₁ v))) :
    ((e.renameM ξ₁).renameM ξ₂).renameM ξ₃ = ((e.renameM ζ₁).renameM ζ₂).renameM ζ₃ :=
  (expr_renameM3_eq ξ₁ ξ₂ ξ₃ (fun ⦃_⦄ v => ζ₃ (ζ₂ (ζ₁ v))) h e).trans
    (expr_renameM3_eq ζ₁ ζ₂ ζ₃ _ (fun _ _ => rfl) e).symm

private theorem liftEnv1_renameM_comm {Γ Γ' Δ Δ' : List (Ty S)} {a : Ty S}
    {env1 : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u} {ren1 : ∀ ⦃u⦄, Var Γ u → Var Γ' u}
    {ren2 : ∀ ⦃u⦄, Var Δ u → Var Δ' u} {env2 : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (hc : ∀ ⦃u⦄ (v : Var Γ u), env1 (ren1 v) = (env2 v).renameM ren2) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), liftEnv1 env1 (liftRen ren1 v) = (liftEnv1 env2 v).renameM (liftRen ren2)
  | _, .zero => rfl
  | _, .succ v => by
      change exprWk1 (env1 (ren1 v)) = (exprWk1 (env2 v)).renameM (liftRen ren2)
      dsimp only [exprWk1]; rw [hc v]; exact expr_renameM_eq_of_comp (env2 v) (fun _ _ => rfl)

private theorem liftEnv2_renameM_comm {Γ Γ' Δ Δ' : List (Ty S)} {a b : Ty S}
    {env1 : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u} {ren1 : ∀ ⦃u⦄, Var Γ u → Var Γ' u}
    {ren2 : ∀ ⦃u⦄, Var Δ u → Var Δ' u} {env2 : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (hc : ∀ ⦃u⦄ (v : Var Γ u), env1 (ren1 v) = (env2 v).renameM ren2) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u),
      liftEnv2 env1 (liftRen (liftRen ren1) v) = (liftEnv2 env2 v).renameM (liftRen (liftRen ren2))
  | _, .zero | _, .succ .zero => rfl
  | _, .succ (.succ v) => by
      change exprWk1 (exprWk1 (env1 (ren1 v))) =
        (exprWk1 (exprWk1 (env2 v))).renameM (liftRen (liftRen ren2))
      dsimp only [exprWk1]; rw [hc v]; exact expr_renameM3_eq_of_comp (env2 v) (fun _ _ => rfl)

private theorem substExpr_renameM_comm {Γ Γ' Δ Δ' : List (Ty S)} {t : Ty S}
    (env1 : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u) (ren1 : ∀ ⦃u⦄, Var Γ u → Var Γ' u)
    (ren2 : ∀ ⦃u⦄, Var Δ u → Var Δ' u) (env2 : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (hc : ∀ ⦃u⦄ (v : Var Γ u), env1 (ren1 v) = (env2 v).renameM ren2) (e : Expr O Γ t) :
    substExpr env1 (e.renameM ren1) = (substExpr env2 e).renameM ren2 := by
  induction e generalizing Γ' Δ Δ' with
  | var v => exact hc v
  | _ =>
      dsimp only [Expr.renameM, substExpr]; try rfl
      all_goals (congr 1; all_goals first
        | (apply_assumption; exact hc)
        | (apply_assumption; exact liftEnv1_renameM_comm hc)
        | (apply_assumption; exact liftEnv2_renameM_comm hc))

private theorem substCompExpr_renameM_comm {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Γ' Δ Δ' : List (Ty S)} {t : Ty S}
    (env1 : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u) (ren1 : ∀ ⦃u⦄, Var Γ u → Var Γ' u)
    (ren2 : ∀ ⦃u⦄, Var Δ u → Var Δ' u) (env2 : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (hc : ∀ ⦃u⦄ (v : Var Γ u), env1 (ren1 v) = (env2 v).renameM ren2) (c : Comp O I Γ t) :
    substCompExpr env1 (c.renameM ren1) = (substCompExpr env2 c).renameM ren2 := by
  induction c generalizing Γ' Δ Δ' <;>
    (dsimp only [Comp.renameM, substCompExpr]; congr 1 <;> (first
      | exact substExpr_renameM_comm _ _ _ _ hc _
      | exact substExpr_renameM_comm _ _ _ _ (liftEnv1_renameM_comm hc) _
      | (apply_assumption; exact hc)
      | (apply_assumption; exact liftEnv1_renameM_comm hc)
      | (apply_assumption; exact liftEnv2_renameM_comm hc)))

private theorem substCompExpr_wk1_comm {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {a t : Ty S} (em : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (m : Comp O I Γ t) :
    substCompExpr (liftEnv1 (a := a) em) (m.renameM (fun ⦃_⦄ v => Var.succ (u := a) v)) =
      (substCompExpr em m).renameM (fun ⦃_⦄ v => Var.succ (u := a) v) :=
  substCompExpr_renameM_comm _ _ _ em (fun _ _ => rfl) m

private theorem substCompExpr_wk2_comm {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {a b t : Ty S} (em : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (m : Comp O I Γ t) :
    substCompExpr (liftEnv1 (a := a) (liftEnv1 (a := b) em))
        (m.renameM (fun ⦃_⦄ v => Var.succ (u := a) (Var.succ (u := b) v))) =
      (substCompExpr em m).renameM (fun ⦃_⦄ v => Var.succ (u := a) (Var.succ (u := b) v)) :=
  substCompExpr_renameM_comm _ _ _ em
    (fun _ v => expr_renameM_comp_eq (fun _ _ => rfl) (em v)) m

private theorem substCompExpr_liftRen_wk1_comm {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {a b t : Ty S}
    (em : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (m : Comp O I (a :: Γ) t) :
    substCompExpr (liftEnv1 (a := a) (liftEnv1 (a := b) em))
        (m.renameM (liftRen (a := a) (fun ⦃_⦄ v => Var.succ (u := b) v))) =
      (substCompExpr (liftEnv1 (a := a) em) m).renameM
        (liftRen (a := a) (fun ⦃_⦄ v => Var.succ (u := b) v)) :=
  substCompExpr_renameM_comm _ _ _ (liftEnv1 (a := a) em)
    (fun _ v => by cases v with
      | zero => rfl
      | succ v => exact expr_renameM_eq_of_comp (em v) (fun _ _ => rfl)) m

private theorem substCompExpr_liftRen2_wk3_comm {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {a b c₁ c₂ c₃ t : Ty S}
    (em : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (m : Comp O I (a :: b :: Γ) t) :
    substCompExpr
        (liftEnv2 (a := a) (b := b) (liftEnv1 (a := c₁) (liftEnv1 (a := c₂) (liftEnv1 (a := c₃) em))))
        (m.renameM (liftRen (a := a) (liftRen (a := b)
          (fun ⦃_⦄ v => Var.succ (u := c₁) (Var.succ (u := c₂) (Var.succ (u := c₃) v)))))) =
      (substCompExpr (liftEnv2 (a := a) (b := b) em) m).renameM
        (liftRen (a := a) (liftRen (a := b)
          (fun ⦃_⦄ v => Var.succ (u := c₁) (Var.succ (u := c₂) (Var.succ (u := c₃) v))))) :=
  substCompExpr_renameM_comm _ _ _ (liftEnv2 (a := a) (b := b) em)
    (fun _ v => by
      rcases v with _ | _ | v
      · rfl
      · rfl
      · change exprWk1 (exprWk1 (exprWk1 (exprWk1 (exprWk1 (em v))))) =
          (exprWk1 (exprWk1 (em v))).renameM _
        dsimp only [exprWk1]
        rw [expr_renameM3_eq (fun ⦃_⦄ w => Var.succ (u := c₃) w) (fun ⦃_⦄ w => Var.succ (u := c₂) w)
          (fun ⦃_⦄ w => Var.succ (u := c₁) w)
          (fun ⦃_⦄ w => Var.succ (u := c₁) (Var.succ (u := c₂) (Var.succ (u := c₃) w)))
          (fun _ _ => rfl) (em v)]
        exact expr_renameM3_eq_of_comp (em v) (fun _ _ => rfl)) m

private theorem liftEnv1_id_ren {Γ₀ Γ Δ : List (Ty S)} {a : Ty S}
    {ξ₁ : ∀ ⦃u⦄, Var Γ₀ u → Var Γ u} {ξ₂ : ∀ ⦃u⦄, Var Γ₀ u → Var Δ u}
    {σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (h : ∀ ⦃u⦄ (v : Var Γ₀ u), σ (ξ₁ v) = .var (ξ₂ v)) :
    ∀ ⦃u⦄ (v : Var (a :: Γ₀) u), liftEnv1 σ (liftRen ξ₁ v) = .var (liftRen ξ₂ v)
  | _, .zero => rfl
  | _, .succ v => by simp [liftEnv1, liftRen, exprWk1, h v]; rfl

private theorem liftEnv2_id_ren {Γ₀ Γ Δ : List (Ty S)} {a b : Ty S}
    {ξ₁ : ∀ ⦃u⦄, Var Γ₀ u → Var Γ u} {ξ₂ : ∀ ⦃u⦄, Var Γ₀ u → Var Δ u}
    {σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} (h : ∀ ⦃u⦄ (v : Var Γ₀ u), σ (ξ₁ v) = .var (ξ₂ v)) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ₀) u),
      liftEnv2 σ (liftRen (liftRen ξ₁) v) = .var (liftRen (liftRen ξ₂) v)
  | _, .zero | _, .succ .zero => rfl
  | _, .succ (.succ v) => by simp [liftEnv2, liftRen, exprWk1, h v]; rfl

private theorem substExpr_renameM_id {Γ₀ Γ Δ : List (Ty S)} {t : Ty S}
    (ξ₁ : ∀ ⦃u⦄, Var Γ₀ u → Var Γ u) (ξ₂ : ∀ ⦃u⦄, Var Γ₀ u → Var Δ u)
    (σ : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (e : Expr O Γ₀ t)
    (h : ∀ ⦃u⦄ (v : Var Γ₀ u), σ (ξ₁ v) = .var (ξ₂ v)) :
    substExpr σ (e.renameM ξ₁) = e.renameM ξ₂ := by
  induction e generalizing Γ Δ <;> simp [Expr.renameM, substExpr, liftEnv1_id_ren, liftEnv2_id_ren, *]

private theorem liftE_of_isWireOnly {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : isWireOnly e = true) :
    liftE I E tbl stbl e = .ret e := by
  have hqf := qFree_of_isWireOnly tbl e he
  cases e <;> try cases he
  all_goals simp [liftE, guardQ, hqf]

private theorem guardQ_substExpr_wire {ι₀ ι' : Type} {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    {I' : Iface S T₀} (tbl : OpQTbl O T') {Γ Δ : List (Ty S)} {t : Ty S}
    (em : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (hw : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (em v) = true)
    {e' : Expr O Δ t} (e : Expr O Γ t) {c₁ : Comp O I' Δ t} {c₂ : Comp O I' Γ t}
    (he : e' = substExpr em e) (hc : c₁ = substCompExpr em c₂) :
    guardQ tbl e' c₁ = substCompExpr em (guardQ tbl e c₂) := by
  subst he; dsimp only [guardQ]; rw [qFree_substExpr_wire tbl em hw e, hc]; cases qFree tbl e <;> rfl

private theorem liftE_substExpr_wire {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ Δ : List (Ty S)} {t : Ty S} (em : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (hw : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (em v) = true) (e : Expr O Γ t) :
    liftE I E tbl stbl (substExpr em e) = substCompExpr em (liftE I E tbl stbl e) := by
  induction e generalizing Δ with
  | var v => exact liftE_of_isWireOnly I E tbl stbl (em v) (hw v)
  | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
      have ha := iha em hw; dsimp only [substExpr, liftE]; split_ifs with h
      · dsimp only [substCompExpr, withOpQ]; rw [ha]
        refine congrArg (Comp.bind _) (congrArg (Comp.bind _) (congrArg Comp.ret ?_))
        dsimp only [Computational.Proofs.ReductionDsl.OpQuery.OpQ.postE]
        exact (substExpr_renameM_id ReductionDsl.top2Ren ReductionDsl.top2Ren (liftEnv1 (liftEnv1 em))
          ((tbl o).get h).post fun _ v => by
            rcases v with _ | _ | v
            · rfl
            · simp [ReductionDsl.top2Ren, liftEnv1, exprWk1, Expr.renameM]
            · exact nomatch v).symm
      · refine guardQ_substExpr_wire _ em hw _ rfl ?_; simp [substCompExpr, substExpr, liftEnv1, ha]
  | caseOpt _ _ _ ih1 ih2 ih3 =>
      dsimp only [substExpr, liftE]; refine guardQ_substExpr_wire _ em hw _ rfl ?_
      simp [Comp.wk1, substCompExpr, substExpr, substCompExpr_wk1_comm, substCompExpr_liftRen_wk1_comm,
        ih1 em hw, ih2 em hw, ih3 (liftEnv1 em) (isWireOnly_liftEnv1 hw), liftEnv1]
  | caseSum _ _ _ ih1 ih2 ih3 =>
      dsimp only [substExpr, liftE]; refine guardQ_substExpr_wire _ em hw _ rfl ?_
      simp [substCompExpr, substExpr, substCompExpr_liftRen_wk1_comm, ih1 em hw,
        ih2 (liftEnv1 em) (isWireOnly_liftEnv1 hw), ih3 (liftEnv1 em) (isWireOnly_liftEnv1 hw), liftEnv1]
  | letE _ _ ih1 ih2 =>
      dsimp only [substExpr, liftE]; refine guardQ_substExpr_wire _ em hw _ rfl ?_
      simp [substCompExpr, ih1 em hw, ih2 (liftEnv1 em) (isWireOnly_liftEnv1 hw)]
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      dsimp only [substExpr, liftE]; refine guardQ_substExpr_wire _ em hw _ rfl ?_
      simp [substCompExpr, substExpr, substCompExpr_liftRen_wk1_comm,
        ih1 em hw, ih2 (liftEnv1 em) (isWireOnly_liftEnv1 hw), liftEnv1]
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
      dsimp only [substExpr, liftE]; refine guardQ_substExpr_wire _ em hw _ rfl ?_
      simp [substCompExpr, substExpr, substCompExpr_wk2_comm, substCompExpr_liftRen2_wk3_comm,
        ih1 em hw, ih2 em hw, ih3 (liftEnv2 em) (isWireOnly_liftEnv2 hw),
        liftEnv1, liftEnv2, exprWk1, Expr.renameM]
  | _ =>
      dsimp only [substExpr, liftE]; refine guardQ_substExpr_wire _ em hw _ rfl ?_
      simp [Comp.wk1, Comp.wk2, substCompExpr, substExpr, substCompExpr_wk1_comm,
        substCompExpr_wk2_comm, *]
      all_goals try simp [liftEnv1, exprWk1, Expr.renameM]

private theorem reSampC_substCompExpr {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    {Γ Δ : List (Ty S)} {t : Ty S} (em : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (c : Comp O I Γ t) :
    reSampC f (substCompExpr em c) = substCompExpr em (reSampC f c) := by
  induction c generalizing Δ with
  | sample _ _ | query _ _ => rfl
  | _ => simp [substCompExpr, reSampC, *]

private theorem evalEnvMap_inlOpsE {O₁ O₂ : Ops S} :
    ∀ {Γ Δ : List (Ty S)} (em : ∀ ⦃u⦄, Var Γ u → Expr O₁ Δ u) (ρ : Env Δ),
      evalEnvMap (fun ⦃_⦄ v => inlOpsE (O₂ := O₂) (em v)) ρ = evalEnvMap em ρ
  | [], _, _, _ => rfl
  | _ :: _, _, em, ρ => by
      dsimp only [evalEnvMap]
      rw [Fig8Compile.inlOpsE_eval, evalEnvMap_inlOpsE (fun _ v => em (.succ v)) ρ]

private theorem liftEnv1_comp_liftRen {a : Ty S} {Γ Γ' Δ : List (Ty S)}
    (em : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftEnv1 em (liftRen ren v)) = liftEnv1 (fun ⦃_⦄ v => em (ren v)) := by
  funext u v; cases v <;> rfl

private theorem liftEnv2_comp_liftRen {a b : Ty S} {Γ Γ' Δ : List (Ty S)}
    (em : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: b :: Γ) _) => liftEnv2 em (liftRen (liftRen ren) v)) =
      liftEnv2 (fun ⦃_⦄ v => em (ren v)) := by
  funext u v; rcases v with _ | _ | v <;> rfl

private theorem liftEnvFst_comp_liftRen {a rStTy : Ty S} {Γ Γ' Δ : List (Ty S)}
    (em : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftEnvFst (rStTy := rStTy) em (liftRen ren v)) =
      liftEnvFst (rStTy := rStTy) (fun ⦃_⦄ v => em (ren v)) := by
  funext u v; cases v <;> rfl

private theorem liftEnvFold_comp_liftRen {a b rStTy : Ty S} {Γ Γ' Δ : List (Ty S)}
    (em : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: b :: Γ) _) => liftEnvFold (rStTy := rStTy) em (liftRen (liftRen ren) v)) =
      liftEnvFold (rStTy := rStTy) (fun ⦃_⦄ v => em (ren v)) := by
  funext u v; rcases v with _ | _ | v <;> rfl

private theorem liftEnvPred2_comp_liftRen {a x : Ty S} {Γ Γ' Δ : List (Ty S)}
    (em : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftEnvPred2 (x := x) em (liftRen ren v)) =
      liftEnvPred2 (x := x) (fun ⦃_⦄ v => em (ren v)) := by
  funext u v; cases v <;> rfl

private theorem liftEnvMk3_comp_liftRen {a y x : Ty S} {Γ Γ' Δ : List (Ty S)}
    (em : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftEnvMk3 (y := y) (x := x) em (liftRen ren v)) =
      liftEnvMk3 (y := y) (x := x) (fun ⦃_⦄ v => em (ren v)) := by
  funext u v; cases v <;> rfl

/-- Syntactic commutation of `substExpr` with `Expr.renameM`. -/
theorem substExpr_renameM {Γ Γ' Δ : List (Ty S)} {t : Ty S}
    (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (e : Expr O Γ t) :
    substExpr envMap (e.renameM ren) = substExpr (fun ⦃_⦄ v => envMap (ren v)) e := by
  induction e generalizing Γ' Δ <;>
    simp [Expr.renameM, substExpr, liftEnv1_comp_liftRen, liftEnv2_comp_liftRen, *]

private theorem comp_queries_renameM {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Γ' : List (Ty S)} {t : Ty S} (qc : I.Tag → ℕ) (sc : I.smp.Samp → ℕ)
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (c : Comp O I Γ t) :
    (c.renameM ren).queries qc sc = c.queries qc sc := by
  induction c generalizing Γ' <;> simp [Comp.renameM, Comp.queries, *]

private theorem substNoQueryComp_renameM {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    {Γ Γ' Δ : List (Ty S)} {t : Ty S} (em : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u)
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (c : Comp O I₁ Γ t)
    (h : (c.renameM ren).queries (fun _ => 1) (fun _ => 0) = 0) :
    substNoQueryComp mapSamp em (c.renameM ren) h =
      substNoQueryComp mapSamp (fun ⦃_⦄ v => em (ren v)) c (by rwa [comp_queries_renameM] at h) := by
  induction c generalizing Γ' Δ with
  | query _ _ => simp [Comp.renameM, Comp.queries] at h
  | iter n _ _ _ | foldM n _ _ _ _ | findM n _ _ _ | anyM n _ _ _ | mapM n _ _ _
  | consumeFirstM n _ _ _ _ =>
      cases n <;> simp [Comp.renameM, substNoQueryComp, substExpr_renameM,
        liftEnv1_comp_liftRen, liftEnv2_comp_liftRen, *]
  | _ => simp [Comp.renameM, substNoQueryComp, substExpr_renameM, liftEnv1_comp_liftRen, *]

/-- Syntactic commutation of `substQueryComp` with `Comp.renameM`. -/
theorem substQueryComp_renameM {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    {Γ Γ' Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ' u → Expr O Δ u)
    (rExpr : Expr O Δ rStTy) (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (c : Comp O I₁ Γ t) :
    substQueryComp mapSamp qImpl envMap rExpr (c.renameM ren) =
      substQueryComp mapSamp qImpl (fun ⦃_⦄ v => envMap (ren v)) rExpr c := by
  induction c generalizing Γ' Δ with
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
      cases K with
      | zero => rfl
      | succ K =>
          dsimp only [Comp.renameM, substQueryComp]; split_ifs with h1 h2 h2
          · refine congrArg (fun x => Comp.bind x _) ?_
            first
              | simpa only [Comp.renameM] using substNoQueryComp_renameM mapSamp envMap ren
                  (Comp.findM (K + 1) l p) (by simpa only [Comp.renameM] using h1)
              | simpa only [Comp.renameM] using substNoQueryComp_renameM mapSamp envMap ren
                  (Comp.anyM (K + 1) l p) (by simpa only [Comp.renameM] using h1)
              | simpa only [Comp.renameM] using substNoQueryComp_renameM mapSamp envMap ren
                  (Comp.mapM (K + 1) l p) (by simpa only [Comp.renameM] using h1)
          · exact absurd ((comp_queries_renameM (fun _ => 1) (fun _ => 0) ren _).symm.trans h1) h2
          · exact absurd ((comp_queries_renameM (fun _ => 1) (fun _ => 0) ren _).trans h2) h1
          · simp only [substExpr_renameM, ih, liftEnvPred2_comp_liftRen]
  | consumeFirstM K l p mk ih =>
      cases K with
      | zero => rfl
      | succ K =>
          dsimp only [Comp.renameM, substQueryComp]; split_ifs with h1 h2 h2
          · refine congrArg (fun x => Comp.bind x _) ?_
            simpa only [Comp.renameM] using substNoQueryComp_renameM mapSamp envMap ren
              (Comp.consumeFirstM (K + 1) l p mk) (by simpa only [Comp.renameM] using h1)
          · exact absurd ((comp_queries_renameM (fun _ => 1) (fun _ => 0) ren _).symm.trans h1) h2
          · exact absurd ((comp_queries_renameM (fun _ => 1) (fun _ => 0) ren _).trans h2) h1
          · simp only [substExpr_renameM, ih, liftEnvPred2_comp_liftRen, liftEnvMk3_comp_liftRen]
  | _ =>
      simp [Comp.renameM, substQueryComp, substExpr_renameM, liftEnv1_comp_liftRen,
        liftEnvFst_comp_liftRen, liftEnvFold_comp_liftRen, *]

end GenericSyntax

private theorem dropSamplePtC_substCompExpr {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (em : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (c : Comp O (withAtomicSmp J) Γ t)
    (h1 : noSamp isSamplePt (substCompExpr em c) = true) (h2 : noSamp isSamplePt c = true) :
    dropSamplePtC (substCompExpr em c) h1 = substCompExpr em (dropSamplePtC c h2) := by
  induction c generalizing Δ with
  | ret _ | query _ _ => rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | nomatch h2
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [substCompExpr, dropSamplePtC]; rw [ih1 _ _ _, ih2 _ _ _]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [substCompExpr, noSamp] at h1 h2
      dsimp only [substCompExpr, dropSamplePtC]; rw [ih _ h1 h2]

private theorem sessOK_conseqF {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P P' : Env Γ → Prop} {cm : Comp O I Γ t} {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : SessOK w enc A W P cm Q B) (hP : ∀ ρ, P' ρ → EnvFitsW w enc ρ → P ρ)
    (hQ : ∀ ρ y, P' ρ → EnvFitsW w enc ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') :
    SessOK w enc A W P' cm Q' B' where
  fits ρ hp hρ := h.fits ρ (hP ρ hp hρ) hρ
  post ρ hp hρ y hy := hQ ρ y hp hρ (h.post ρ (hP ρ hp hρ) hρ y hy)
  dyn ρ hp hρ := (h.dyn ρ (hP ρ hp hρ) hρ).trans hB

/-- Lifts a source context renaming `ren : Var Γ u → Var Γ' u` to `mapCtx f auxT`. -/
@[expose] def mapRenAux {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂) :
    ∀ {Γ Γ' : List (Ty S₁)} (_ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) ⦃u : Ty S₂⦄,
      Var (mapCtx f auxT Γ) u → Var (mapCtx f auxT Γ') u
  | [], Γ', _, _, .zero => auxVar f auxT Γ'
  | _ :: _, _, ren, _, .zero => mapVarAux f auxT (ren .zero)
  | _ :: _, _, ren, _, .succ v => mapRenAux f auxT (fun ⦃_⦄ w => ren (.succ w)) v

private theorem mapRenAux_mapVarAux {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂) :
    ∀ {Γ Γ' : List (Ty S₁)} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) {u : Ty S₁} (v : Var Γ u),
      mapRenAux f auxT ren (mapVarAux f auxT v) = mapVarAux f auxT (ren v)
  | _ :: _, _, _, _, .zero => rfl
  | _ :: _, _, ren, _, .succ v => mapRenAux_mapVarAux f auxT (fun ⦃_⦄ w => ren (.succ w)) v

private theorem mapRenAux_auxVar {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂) :
    ∀ {Γ Γ' : List (Ty S₁)} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u),
      mapRenAux f auxT ren (auxVar f auxT Γ) = auxVar f auxT Γ'
  | [], _, _ => rfl
  | _ :: _, _, ren => mapRenAux_auxVar f auxT (fun ⦃_⦄ w => ren (.succ w))

private theorem mapRenAux_succ_right {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂) (a : Ty S₁) :
    ∀ {Γ Γ' : List (Ty S₁)} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) {u : Ty S₂}
      (v : Var (mapCtx f auxT Γ) u),
      mapRenAux f auxT (fun ⦃_⦄ w => Var.succ (u := a) (ren w)) v =
        Var.succ (u := mapTy f a) (mapRenAux f auxT ren v)
  | [], _, _, _, .zero | _ :: _, _, _, _, .zero => rfl
  | _ :: _, _, ren, _, .succ v => mapRenAux_succ_right f auxT a (fun ⦃_⦄ w => ren (.succ w)) v

private theorem mapRenAux_liftRen {S₁ S₂ : Sig} (f : S₁.Base → Ty S₂) (auxT : Ty S₂)
    {Γ Γ' : List (Ty S₁)} {a : Ty S₁} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) :
    mapRenAux f auxT (liftRen (a := a) ren) = liftRen (mapRenAux f auxT ren) := by
  funext u v; cases v with | zero => rfl | succ v => exact mapRenAux_succ_right f auxT a ren v

private theorem compilePureAuxExpr_rename {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ Γ' : List (Ty S₁)} {t : Ty S₁} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (e : Expr O₁ Γ t) :
    compilePureAuxExpr M (e.renameM ren) =
      (compilePureAuxExpr M e).renameM (mapRenAux M.fSort auxT ren) := by
  induction e generalizing Γ' with
  | var v => exact (congrArg Expr.var (mapRenAux_mapVarAux M.fSort auxT ren v)).symm
  | op o a iha =>
      dsimp only [Expr.renameM, compilePureAuxExpr, callPureMacroAux]
      refine congrArg₂ Expr.letE (iha ren)
        (expr_renameM_comp_eq (fun _ v => ?_) (M.opMacro o)).symm
      rcases v with _ | _ | ⟨⟨⟩⟩
      · rfl
      · exact congrArg Var.succ (mapRenAux_auxVar M.fSort auxT ren)
  | _ => simp [Expr.renameM, compilePureAuxExpr, mapRenAux_liftRen, *]

private theorem compilePureAuxComp_rename {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    {Γ Γ' : List (Ty S₁)} {t : Ty S₁} (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (c : Comp O₁ I₁ Γ t) :
    compilePureAuxComp M (c.renameM ren) =
      (compilePureAuxComp M c).renameM (mapRenAux M.fSort auxT ren) := by
  induction c generalizing Γ' with
  | sample s e | query s e =>
      dsimp only [Comp.renameM, compilePureAuxComp, callMacroAux]
      refine congrArg₂ Comp.bind (congrArg Comp.ret (compilePureAuxExpr_rename M ren e))
        (comp_renameM_comp_eq (fun _ v => ?_) _).symm
      rcases v with _ | _ | ⟨⟨⟩⟩
      · rfl
      · exact congrArg Var.succ (mapRenAux_auxVar M.fSort auxT ren)
  | _ => simp [Comp.renameM, compilePureAuxComp, compilePureAuxExpr_rename, mapRenAux_liftRen, *]

section SubstVars

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}

local notation "sSig" => atomicSig ℓ Pt
local notation "aFig8" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "aSess" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sEnc" => aEnc ℓ Pt
local notation "reIw" => reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
  (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)

/-- Conjoins `ValFitsW` on `(v.1, v.2)` to any `SubstSrcOK` postcondition at **zero** cost. -/
theorem SubstSrcOK.withValFitsW
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool} {A : AnsPred reIw} {Wd : SiteD aSess reIw}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface sSig T₁} {auxT rStTy : Ty sSig}
    {M : PureAuxBundle S₁ sSig O₁ aFig8 I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty sSig)},
      Expr aFig8 Δ (I₂.smp.sDom s) → Comp aFig8 (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp aFig8 (withAtomicSmp I) [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty sSig)} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr aFig8 Δ u}
    {rExpr : Expr aFig8 Δ rStTy} {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (h : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q B) :
    SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c
      (fun ρ v => Q ρ v ∧ ValFitsW w enc (.prod (mapTy M.fSort t) rStTy) v) B :=
  .direct (.direct (SessOK.withValFitsW h.sessOK))

/-- Monotonicity of work bound on `SubstSrcOK` keeping `P` and `Q` fixed. -/
theorem SubstSrcOK.le_work
    {Ans : AnsPred reIw} {Wd : SiteD aSess reIw}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface sSig T₁} {auxT rStTy : Ty sSig}
    {M : PureAuxBundle S₁ sSig O₁ aFig8 I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty sSig)},
      Expr aFig8 Δ (I₂.smp.sDom s) → Comp aFig8 (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp aFig8 (withAtomicSmp I) [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty sSig)} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr aFig8 Δ u}
    {rExpr : Expr aFig8 Δ rStTy} {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B B' : ℕ} (hB : B ≤ B')
    (h : SubstSrcOK K decT hw0 sEnc Ans Wd M mapSamp qImpl envMap rExpr P c Q B) :
    SubstSrcOK K decT hw0 sEnc Ans Wd M mapSamp qImpl envMap rExpr P c Q B' :=
  h.conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB

/-- **Master `liftReE` wire-substitution transfer theorem:** transfers any `SessOK` certificate on
`liftReE … e` with **zero** overhead along any `isWireOnly` `envMap`. -/
theorem SessOK.liftReE_substExpr_wire
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool} {A : AnsPred reIw} {Wd : SiteD aSess reIw}
    {Γ Δ : List (Ty sSig)} {t : Ty sSig}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr aFig8 Δ u)
    (hw : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    {P : Env Γ → Prop} {e : Expr aFig8 Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Q B) :
    SessOK w enc A Wd (fun ρ => P (evalEnvMap envMap ρ))
      (liftReE C K Dh encPt encT decT lam I hw0 (substExpr envMap e))
      (fun ρ y => Q (evalEnvMap envMap ρ) y) B := by
  let envS : ∀ ⦃u⦄, Var Γ u → Expr aSess Δ u := fun _ v => inlOpsE (inlOpsE (envMap v))
  have hwS : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envS v) = true :=
    fun ⦃_⦄ v => isWireOnly_inlOpsE _ (isWireOnly_inlOpsE _ (hw v))
  have hEq : liftReE C K Dh encPt encT decT lam I hw0 (substExpr envMap e) =
      substCompExpr envS (liftReE C K Dh encPt encT decT lam I hw0 e) := by
    unfold liftReE liftReC; dsimp only [inlOpsC, liftC]
    have hL : liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (inlOpsE (inlOpsE (substExpr envMap e))) =
        substCompExpr envS (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (inlOpsE (inlOpsE e))) := by
      rw [inlOpsE_substExpr, inlOpsE_substExpr]; exact liftE_substExpr_wire _ _ _ _ envS hwS _
    have hD : ∀ (c1 : Comp aSess (withAtomicSmp (Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Δ t)
        (c2 : Comp aSess (withAtomicSmp (Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Γ t)
        (_ : c1 = substCompExpr envS c2) (h1 : noSamp isSamplePt c1 = true)
        (h2 : noSamp isSamplePt c2 = true),
        dropSamplePtC c1 h1 = substCompExpr envS (dropSamplePtC c2 h2) := by
      rintro _ c2 rfl h1 h2; exact dropSamplePtC_substCompExpr envS c2 h1 h2
    exact (congrArg (reSampC _) (hD _ _ hL _ _)).trans (reSampC_substCompExpr _ _ _)
  rw [hEq]
  have hev : ∀ ρ, evalEnvMap envS ρ = evalEnvMap envMap ρ := fun ρ => by
    dsimp only [envS]; rw [evalEnvMap_inlOpsE, evalEnvMap_inlOpsE]
  exact (SessOK.substCompExpr_wire envS hwS h).conseq
    (fun ρ hp => by rw [hev]; exact hp) (fun ρ y _ hq => by rw [hev] at hq; exact hq) le_rfl

/-- Direct `SubstSrcOK.ret` constructor from a `SessOK` proof on `liftReE (compilePureAuxExpr M e)`. -/
theorem SubstSrcOK.ret_pureAux
    {Ans : AnsPred reIw} {Wd : SiteD aSess reIw}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface sSig T₁} {auxT rStTy : Ty sSig}
    (M : PureAuxBundle S₁ sSig O₁ aFig8 I₁ I₂ auxT)
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty sSig)},
      Expr aFig8 Δ (I₂.smp.sDom s) → Comp aFig8 (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp aFig8 (withAtomicSmp I) [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty sSig)} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr aFig8 Δ u}
    {rExpr : Expr aFig8 Δ rStTy}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (hwR : isWireOnly rExpr = true) {P₀ : Env (mapCtx M.fSort auxT Γ) → Prop} {e : Expr O₁ Γ t}
    {Q₀ : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (he : SessOK w sEnc Ans Wd P₀ (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M e)) Q₀ B)
    (hPre : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → P₀ (evalEnvMap envMap ρ))
    (hPost : ∀ ρ y, P ρ → EnvFitsW w sEnc ρ → Q₀ (evalEnvMap envMap ρ) y → Q ρ (y, rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 sEnc Ans Wd M mapSamp qImpl envMap rExpr P (.ret e) Q B := by
  have heSub := sessOK_conseqF (SessOK.liftReE_substExpr_wire envMap hwEnv he) hPre
    (fun _ _ _ _ hq => hq) le_rfl
  have hrSub : SessOK w sEnc Ans Wd P (liftReE C K Dh encPt encT decT lam I hw0 rExpr)
      (fun ρ r => r = rExpr.eval ρ) 0 :=
    SessOK.liftRe_ret rExpr (liftQFree_of_noOpExpr rExpr (noOpExpr_of_isWireOnly rExpr hwR))
      (fun ρ _ _ => exprFitsW_of_isWireOnly w sEnc rExpr hwR ρ) (fun _ _ _ => rfl)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ rExpr (noOpExpr_of_isWireOnly rExpr hwR) ρ))
  exact .ret (sessOK_conseqF (RouterSubstExt.SessOK.liftReE_pair _ _ heSub hrSub) (fun _ hp _ => hp)
    (fun ρ ⟨y, _⟩ hp hρ ⟨hq, hr⟩ => by subst hr; exact hPost ρ y hp hρ hq) (Nat.add_zero B).le)

/-- Direct `0`-work `SubstSrcOK.ret` constructor for any op-free source expression (`noOpExpr e`). -/
theorem SubstSrcOK.ret_noOp
    {Ans : AnsPred reIw} {Wd : SiteD aSess reIw}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface sSig T₁} {auxT rStTy : Ty sSig}
    (M : PureAuxBundle S₁ sSig O₁ aFig8 I₁ I₂ auxT)
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty sSig)},
      Expr aFig8 Δ (I₂.smp.sDom s) → Comp aFig8 (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp aFig8 (withAtomicSmp I) [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty sSig)} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr aFig8 Δ u}
    {rExpr : Expr aFig8 Δ rStTy}
    (hwEnv : ∀ ⦃u⦄ (v : Var (mapCtx M.fSort auxT Γ) u), isWireOnly (envMap v) = true)
    (hwR : isWireOnly rExpr = true) {P : Env Δ → Prop} (e : Expr O₁ Γ t)
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} (hNo : noOpExpr e = true)
    (hFit : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      exprFitsW w sEnc (compilePureAuxExpr M e) (evalEnvMap envMap ρ))
    (hPost : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      Q ρ ((compilePureAuxExpr M e).eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 sEnc Ans Wd M mapSamp qImpl envMap rExpr P (.ret e) Q 0 := by
  have hPairNo : noOpExpr (.pair (substExpr envMap (compilePureAuxExpr M e)) rExpr) = true := by
    simp only [noOpExpr, Bool.and_eq_true]
    exact ⟨RedFSAuthBody.noOpExpr_substExpr envMap (fun ⦃_⦄ v => noOpExpr_of_isWireOnly _ (hwEnv v)) _
      (noOpExpr_compilePureAuxExpr M e hNo), noOpExpr_of_isWireOnly _ hwR⟩
  exact .ret (SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ hPairNo)
    (fun ρ hp hρ => ⟨exprFitsW_substExpr w sEnc envMap _ ρ
      (fun ⦃_⦄ v => exprFitsW_of_isWireOnly w sEnc _ (hwEnv v) ρ) (hFit ρ hp hρ),
      exprFitsW_of_isWireOnly w sEnc rExpr hwR ρ⟩)
    (fun ρ hp hρ => by dsimp only [Expr.eval]; rw [substExpr_eval]; exact hPost ρ hp hρ)
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hPairNo ρ)))

/-- Universal `SubstOK.renameM` rule (`0` overhead). -/
theorem SubstOK.renameM
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool} {Ans : AnsPred reIw} {Wd : SiteD aSess reIw}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface sSig T₁} {rStTy : Ty sSig}
    {mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty sSig)},
      Expr aFig8 Δ (I₁.smp.sDom s) → Comp aFig8 (withAtomicSmp I) Δ (I₁.smp.sTy s)}
    {qImpl : (g : I₁.Tag) → Comp aFig8 (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)}
    {Γ Γ' Δ : List (Ty sSig)} {t : Ty sSig}
    {envMap : ∀ ⦃u⦄, Var Γ' u → Expr aFig8 Δ u} {rExpr : Expr aFig8 Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} {B : ℕ}
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) {c : Comp aFig8 I₁ Γ t}
    (h : SubstOK K decT hw0 enc Ans Wd mapSamp qImpl (fun ⦃_⦄ v => envMap (ren v)) rExpr P c Q B) :
    SubstOK K decT hw0 enc Ans Wd mapSamp qImpl envMap rExpr P (c.renameM ren) Q B :=
  .direct (by rw [substQueryComp_renameM]; exact h.sessOK)

/-- Universal `SubstSrcOK.renameM` rule (`0` overhead). -/
theorem SubstSrcOK.renameM
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool} {Ans : AnsPred reIw} {Wd : SiteD aSess reIw}
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface sSig T₁} {auxT rStTy : Ty sSig}
    (M : PureAuxBundle S₁ sSig O₁ aFig8 I₁ I₂ auxT)
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty sSig)},
      Expr aFig8 Δ (I₂.smp.sDom s) → Comp aFig8 (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp aFig8 (withAtomicSmp I) [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ Γ' : List (Ty S₁)} {Δ : List (Ty sSig)} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ') u → Expr aFig8 Δ u}
    {rExpr : Expr aFig8 Δ rStTy} {P : Env Δ → Prop}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (ren : ∀ ⦃u⦄, Var Γ u → Var Γ' u) {c : Comp O₁ I₁ Γ t}
    (h : SubstSrcOK K decT hw0 enc Ans Wd M mapSamp qImpl
      (fun ⦃_⦄ v => envMap (mapRenAux M.fSort auxT ren v)) rExpr P c Q B) :
    SubstSrcOK K decT hw0 enc Ans Wd M mapSamp qImpl envMap rExpr P (c.renameM ren) Q B :=
  .direct (by rw [compilePureAuxComp_rename]; exact SubstOK.renameM (mapRenAux M.fSort auxT ren) h.substOK)

end SubstVars

section FsMultiHelpers

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sSig" => atomicSig ℓ Pt
local notation "aFig8" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "aSess" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sEnc" => aEnc ℓ Pt
local notation "fsReI" hw0:arg =>
  sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation "fsIf" => fsaeadMultiHeaderAdIface (BitVec 256)
  (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
  (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
  (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
  ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))

/-- Per-sampler `Ans` guard for `CKASamp` (nontrivial only on `.i`, which resamples `Pt`). -/
@[expose] def ckaSampAns {hw0 : 0 < w} (Ans : AnsPred (fsReI hw0)) :
    (s : CKASamp) → (mapTy (fSortCKA ℓ Pt) ((fsIf).smp.sTy s)).denote → Prop
  | .i, y => Ans (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () y
  | .bit, _ | .kr, _ | .kc, _ | .ccoins, _ | .k, _ => True

/-- Direct `SubstSrcOK` rule for `.sample s .unit` on `fsMultiPureAuxBundle` (`0` extra work). -/
theorem SubstSrcOK.sample_fsMulti {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (fsReI hw0)} {Wd : SiteD aSess (fsReI hw0)}
    (stage la : Bool) (sIdx qep' qR B0 : ℕ) {Γ : List _} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃u⦄, Var (mapCtx (fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ) u → Expr aFig8 Δ u)
    (rExpr : Expr aFig8 Δ (routerStTy ℓ Pt)) {P : Env Δ → Prop}
    (hrWire : isWireOnly rExpr = true) (s : CKASamp) {Bs : ℕ}
    (hS : ∀ ρ, P ρ → EnvFitsW w sEnc ρ →
      match s with
      | .bit => Wd.s UniformSamplerTag.bool () ≤ Bs
      | .kr | .kc | .ccoins | .k =>
          Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs ∧
          (∀ y ∈ support ((fsReI hw0).smp.samp (UniformSamplerTag.base AtomicBaseUnif.bv256) ()),
            ValFitsW w sEnc (.base .bv256) y)
      | .i =>
          Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ Bs ∧
          (∀ y, Ans (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () y →
            ValFitsW w sEnc (.base .pt) y))
    (Q : Env Δ → (Ty.prod (mapTy (fSortCKA ℓ Pt) ((fsIf).smp.sTy s)) (routerStTy ℓ Pt)).denote → Prop)
    (hQ : ∀ ρ y, P ρ → EnvFitsW w sEnc ρ → ckaSampAns Ans s y → Q ρ (y, rExpr.eval ρ)) :
    SubstSrcOK K decT hw0 sEnc Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s' {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := Γ) envMap rExpr P (.sample s .unit) Q Bs := by
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
  have hrNo := noOpExpr_of_isWireOnly rExpr hrWire
  have hPairNo : noOpExpr (.pair (substExpr envMap (compilePureAuxExpr M .unit)) rExpr) = true := by
    simp [compilePureAuxExpr, substExpr, noOpExpr, hrNo]
  have he : SessOK w sEnc Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.pair (substExpr envMap (compilePureAuxExpr M .unit)) rExpr))
      (fun ρ v => v = ((), rExpr.eval ρ)) 0 :=
    SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ hPairNo)
      (fun ρ _ _ => ⟨trivial, exprFitsW_of_isWireOnly w sEnc rExpr hrWire ρ⟩) (fun _ _ _ => rfl)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ hPairNo ρ))
  have hTlFits : ∀ {a : Ty sSig} {ρ' : Env (a :: Δ)},
      EnvFitsW w sEnc ρ' → EnvFitsW w sEnc (envTl ρ') := by intro _ ρ' h; cases ρ'; exact h.2
  let mapSamp : ∀ (s' : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty sSig)},
      Expr aFig8 Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s') →
        Comp aFig8 (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s') :=
    fun s' {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s' e
  let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
  refine (SubstSrcOK.sample (M := M) (mapSamp := mapSamp) (qImpl := qImpl)
    (e := .unit) s _ he ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bs).le
  cases s with
  | bit =>
      refine SubstOK.conseq (SubstOK.sample _ (fun ρ' y => Q (envTl ρ') (y, rExpr.eval (envTl ρ')))
        (SessOK.conseq (SessOK.liftRe_sample_bool (Be := 0) .unit rfl
            (fun ρ' hp hρ' => ⟨trivial, Nat.zero_le _, hS (envTl ρ') hp.1 (hTlFits hρ')⟩)
            (fun ρ' hp hρ' y _ => ⟨trivial, hQ (envTl ρ') y hp.1 (hTlFits hρ') trivial⟩))
          (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bs).le)
        ⟨rfl, fun ρ'' hp'' _ => ⟨⟨trivial, trivial⟩, le_rfl, by
          rcases ρ'' with _ | ⟨y, _ | ⟨⟨_, rVal⟩, ρ⟩⟩
          have hrEq : rVal = rExpr.eval ρ := congrArg Prod.snd hp''.1.2
          subst hrEq; exact hp''.2⟩⟩) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bs).le
  | kr | kc | ccoins | k =>
      refine SubstOK.conseq (SubstOK.sample _ (fun ρ' y => Q (envTl ρ') (y, rExpr.eval (envTl ρ')))
        (SessOK.conseq (SessOK.liftRe_sample_bv256 (Be := 0) .unit rfl
            (fun ρ' hp hρ' => ⟨trivial, Nat.zero_le _, (hS (envTl ρ') hp.1 (hTlFits hρ')).1⟩)
            (fun ρ' hp hρ' y hy =>
              ⟨(hS (envTl ρ') hp.1 (hTlFits hρ')).2 y hy, hQ (envTl ρ') y hp.1 (hTlFits hρ') trivial⟩))
          (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bs).le)
        ⟨rfl, fun ρ'' hp'' _ => ⟨⟨trivial, trivial⟩, le_rfl, by
          rcases ρ'' with _ | ⟨y, _ | ⟨⟨_, rVal⟩, ρ⟩⟩
          have hrEq : rVal = rExpr.eval ρ := congrArg Prod.snd hp''.1.2
          subst hrEq; exact hp''.2⟩⟩) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bs).le
  | i =>
      refine SubstOK.conseq (SubstOK.sample _ (fun ρ' y => Q (envTl ρ') (y, rExpr.eval (envTl ρ')))
        (SessOK.conseq (SessOK.liftRe_sample_pt (Be := 0) .unit rfl
            (fun ρ' hp hρ' => ⟨trivial, Nat.zero_le _, (hS (envTl ρ') hp.1 (hTlFits hρ')).1⟩)
            (fun ρ' hp hρ' y hy =>
              ⟨(hS (envTl ρ') hp.1 (hTlFits hρ')).2 y hy, hQ (envTl ρ') y hp.1 (hTlFits hρ') hy⟩))
          (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add Bs).le)
        ⟨rfl, fun ρ'' hp'' _ => ⟨⟨trivial, trivial⟩, le_rfl, by
          rcases ρ'' with _ | ⟨y, _ | ⟨⟨_, rVal⟩, ρ⟩⟩
          have hrEq : rVal = rExpr.eval ρ := congrArg Prod.snd hp''.1.2
          subst hrEq; exact hp''.2⟩⟩) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bs).le

/-- Definitional per-tag domain identity for `fsaeadMultiHeaderAdIface` → `fsaeadHeaderIface`. -/
@[expose] def toFsMultiDom {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] :
    (g : FSHdrTag) → (mapTy (fSortCKA ℓ Pt)
        ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
          ($ᵗ (BitVec 256))).dom g)).denote →
      (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote
  | .tr, x | .ch, x | .cs, x | .cr, x | .dl, x | .ij, x => x

/-- Definitional per-tag codomain identity for `fsaeadMultiHeaderAdIface` → `fsaeadHeaderIface`. -/
@[expose] def toFsMultiCod {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] :
    (g : FSHdrTag) → (mapTy (fSortCKA ℓ Pt)
        ((fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
          (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
          ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt)
          ($ᵗ (BitVec 256))).cod g)).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote
  | .tr, y | .ch, y | .cs, y | .cr, y | .dl, y | .ij, y => y

/-- Direct `SubstSrcOK` rule for `.query g e` via `RouterQueryCert` when `e` is op-free. -/
theorem SubstSrcOK.query_router_noOp {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (fsReI hw0)} {Wd : SiteD aSess (fsReI hw0)}
    {stage la : Bool} {sIdx qep' qR B0 : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ} (hc : RouterQueryCert idOf hw0 Ans Wd stage la sIdx qR RInv QPre QPost qB)
    (g : FSHdrTag) (u : ℕ) {Γ : List _} {Δ : List (Ty sSig)}
    (envMap : ∀ ⦃v⦄, Var _ v → Expr aFig8 Δ v) (rExpr : Expr aFig8 Δ (routerStTy ℓ Pt)) (e : _)
    {P : Env Δ → Prop} {Q : Env Δ → _ → Prop}
    (hwEnv : ∀ ⦃v⦄ (x : Var _ v), isWireOnly (envMap x) = true)
    (heNo : noOpExpr e = true) (hrWire : isWireOnly rExpr = true)
    (hFit : ∀ ρ, P ρ → exprFitsW w sEnc
      (compilePureAuxExpr (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) e)
      (evalEnvMap envMap ρ))
    (hPre : ∀ ρ, P ρ → QPre g u (toFsMultiDom g ((compilePureAuxExpr
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) e).eval
        (evalEnvMap envMap ρ))) ∧ RInv u (rExpr.eval ρ))
    (hPost : ∀ ρ y, P ρ → QPost g u (toFsMultiDom g ((compilePureAuxExpr
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))) e).eval
        (evalEnvMap envMap ρ))) (toFsMultiCod g y.1) →
      RInv (u + 1) y.2 → Q ρ y) :
    SubstSrcOK K decT hw0 sEnc Ans Wd
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e')
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := Γ) envMap rExpr P (.query g e) Q (qB g) := by
  let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
  let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty sSig)},
      Expr aFig8 Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
        Comp aFig8 (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
          ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
    fun s {_} e' => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e'
  let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
  have hePair := lExprOK_pair_noOp (K := K) (decT := decT) (hw0 := hw0) (Wd := Wd)
    (envMap := envMap) (e := compilePureAuxExpr M e) (rExpr := rExpr) (P := P)
    (Q := fun ρ v => v.1 = (compilePureAuxExpr M e).eval (evalEnvMap envMap ρ) ∧
      (QPre g u (toFsMultiDom g v.1) ∧ RInv u v.2))
    (fun ⦃_⦄ x => noOpExpr_of_isWireOnly _ (hwEnv x)) (noOpExpr_compilePureAuxExpr M e heNo)
    (noOpExpr_of_isWireOnly _ hrWire)
    (fun ρ hp => ⟨fun ⦃_⦄ x => exprFitsW_of_isWireOnly w sEnc _ (hwEnv x) ρ,
      hFit ρ hp, exprFitsW_of_isWireOnly w sEnc _ hrWire ρ⟩)
    (fun ρ hp => ⟨rfl, hPre ρ hp⟩)
  have heSess : SessOK w sEnc Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.pair (substExpr envMap (compilePureAuxExpr M e)) rExpr))
      (fun ρ v => v.1 = (compilePureAuxExpr M e).eval (evalEnvMap envMap ρ) ∧
        (QPre g u (toFsMultiDom g v.1) ∧ RInv u v.2)) 0 :=
    SessOK.liftRe_ret _ hePair.1
      (fun ρ hp hρ => (hePair.2 ρ hp hρ).1) (fun ρ hp hρ => (hePair.2 ρ hp hρ).2.2)
      (fun ρ hp hρ => (hePair.2 ρ hp hρ).2.1)
  refine (SubstSrcOK.query (M := M) (mapSamp := mapSamp) (qImpl := qImpl) (e := e) g _ heSess ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add (qB g)).le
  cases g <;> (
    refine SubstOK.conseq ?_ (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
    exact hc.substQuery _ u (qep := qep') (B0 := B0)
      ⟨rfl, fun ρ' hp' _ => ⟨⟨trivial, trivial⟩, le_rfl, by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hp'.2.2⟩⟩
      (fun ρ' y hp' hqp hri => by
        rcases ρ' with _ | ⟨⟨qv, rv⟩, ρ⟩
        have hqvEq : qv = (compilePureAuxExpr M e).eval (evalEnvMap envMap ρ) := hp'.2.1
        subst hqvEq; exact hPost ρ y hp'.1 hqp hri))

end FsMultiHelpers

end WireSubst

/-! ## §2. Multi-Session FS-AEAD `CKAOp` Certificate Bundle (`FsMultiOpCerts`) -/

section FsMultiOps

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation:max "fsReI" hw0:arg =>
  sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation:max "opOK" hw0:arg Ans:arg Wd:arg idOf:arg B0:arg P:arg o:arg Q:arg B:arg =>
  SessOK w (aEnc ℓ Pt) Ans Wd P
    (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o)) Q B

/-- Complete `SessOK` operator certificate bundle for all 16 `CKAOp`s on `fsaeadHeaderIface ℓ Pt`. -/
structure FsMultiOpCerts (hw0 : 0 < w)
    (Ans : AnsPred (fsReI hw0))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fsReI hw0))
    (idOf : Party → IdentityKey) (B0 B pqB addrB serB mEqE hEqE mEqM hEqM : ℕ) : Prop where
  ckaInitA : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [BV256, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    .ckaInitA (fun _ _ => True) 6300000
  ckaInitB : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [BV256, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    .ckaInitB (fun _ _ => True) 0
  ckaSend : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [.prod ckaStT BV256, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    .ckaSend (fun _ _ => True) 9500000
  ckaReceive : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [.prod ckaStT PtT, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    .ckaReceive (fun _ _ => True) 3200000
  prngInit : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [BV256, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    .prngInit (fun _ _ => True) 0
  prngUp : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [.prod BV256 PtT, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    .prngUp (fun _ _ => True) 6350000
  fsInitSender : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [BV256, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    .fsInitSender (fun _ ss => shiftedSsInitPost ss) 0
  fsInitReceiver : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [BV256, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    .fsInitReceiver (fun _ rs => shiftedRsInitPost rs) 0
  fsSend : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [_, .prod IdKey IdKey] =>
      shiftedFsSendPre pqB addrB (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    .fsSend (fun ρ res => shiftedFsSendPost (sessOpByteCap ℓ) (envHd ρ) res)
    (shiftedBfsSendOpCap ℓ pqB addrB)
  fsReceive : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [_, .prod IdKey IdKey] =>
      shiftedFsRecvPre serB (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (.fsReceive B) (fun ρ res => shiftedFsRecvPost B0 B serB (envHd ρ) res)
    (shiftedBfsRecvOpCap ℓ w serB)
  eqT : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [.prod PtT PtT, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    .eqT (fun _ _ => True) 3250000
  eqI : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [.prod PtT PtT, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    .eqI (fun _ _ => True) 3250000
  eqE : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [.prod lctT lctT, .prod IdKey IdKey] =>
      min (envHd ρ).1.2.1.1.length (envHd ρ).2.2.1.1.length ≤ mEqE ∧
      (envHd ρ).1.2.1.1.length ≤ hEqE ∧ (envHd ρ).2.2.1.1.length ≤ hEqE)
    .eqE (fun _ _ => True) (1377 * (mEqE / w) + 120000)
  eqM : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [.prod (.prod lpubT PlainT) (.prod lpubT PlainT), .prod IdKey IdKey] =>
      min (envHd ρ).1.1.2.1.length (envHd ρ).2.1.2.1.length +
        min (optBytesLen (envHd ρ).1.1.2.2.2) (optBytesLen (envHd ρ).2.1.2.2.2) ≤ mEqM ∧
      (envHd ρ).1.1.2.1.length ≤ hEqM ∧ (envHd ρ).2.1.2.1.length ≤ hEqM ∧
      optBytesLen (envHd ρ).1.1.2.2.2 ≤ hEqM ∧ optBytesLen (envHd ρ).2.1.2.2.2 ≤ hEqM)
    .eqM (fun _ _ => True) (1377 * (3 * (ℓ / 32)) + 1377 * (mEqM / w) + 230000)
  lamI : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [.unit, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    .lamI (fun _ _ => True) 3100000
  defaultE : opOK hw0 Ans Wd idOf B0
    (fun ρ : Env [.unit, .prod IdKey IdKey] => envHd (envTl ρ) = (idOf .A, idOf .B))
    .defaultE (fun _ e => e.1 = 0 ∧ e.2.1.1 = []) 65000

/-- Zero-residual instantiation of `FsMultiOpCerts` on `fsChalAnsA_opCap` & `fsSessQueryCode_opCap`. -/
theorem fsMultiOpCerts_opCap {capNat : ℕ}
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (capTag : FSAEADTag → ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI hw0)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag capNat))
    (idOf : Party → IdentityKey) (B0 B pqB addrB serB mEqE hEqE mEqM hEqM : ℕ)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    (hHeadSend : FitsBytesHead w ℓ (max (sessOpByteCap ℓ + pqB + addrB) (sessOpByteCap ℓ)))
    (hHeadRecv : FitsBytesHead w ℓ (2 * serB + 80)) (hHeadEqE : FitsBytesHead w ℓ (2 * hEqE))
    (hHeadEqM : FitsBytesHead w ℓ (2 * hEqM)) :
    FsMultiOpCerts (ℓ := ℓ) (w := w) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) capTag capNat)
      (sessDynKit hw64 hw192 RAMMacros.none hfin
        (fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) capTag capNat)).W
      idOf B0 B pqB addrB serB mEqE hEqE mEqM hEqM := by
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt p).trans (by decide)
  let pa := primAnsOk_fs_opCap (ℓ := ℓ) (capNat := capNat) C K Dh encPt encT decT lam hw0 capTag
  let qb := primQueryBnd_fs_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (capNat := capNat) hw0 hw64 hw192 capTag hfin hPt768
  have hbc := sessOpByteCap_eq ℓ
  refine
    { ckaInitA := (ckaInitAExpr_ok hw64 hPt768 qb _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
      ckaInitB := ckaInitBExpr_ok _
      ckaSend := (ckaSendExpr_ok hw64 hPt768 qb _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
      ckaReceive := (ckaRecvExpr_ok hw64 hPt768 qb _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
      prngInit := prngInitExpr_ok _
      prngUp := (prngUpExpr_ok hw64 qb _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
      fsInitSender := fsInitSendExpr_ok hw64 _
      fsInitReceiver := fsInitRecvExpr_ok hw64 _
      fsSend := (fsSendExpr_ok hw64 qb pa (fun _ h => h.1.1) (fun _ h => h.1.2) hHeadSend).conseq
        (fun _ h => h) (fun _ _ _ hy => hy) ?_
      fsReceive := ckaOpMacro_fsReceive_ok hw64 idOf qb B0 B serB (shiftedBfsRecvOpCap ℓ w serB)
        hB0 hB hHeadRecv (fun _ h => h) (fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 => ⟨h1, h2, h3, h4, h5, h6⟩)
        (fun _ _ => trivial) ?_
      eqT := (eqPtExpr_ok qb _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
      eqI := (eqPtExpr_ok qb _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
      eqE := eqEExpr_ok hw64 qb (fun _ h => h) hHeadEqE
      eqM := eqMExpr_ok hw64 qb (fun _ h => h) hHeadEqM
      lamI := (lamIExpr_ok hw64 hPt768 qb _).conseq (fun _ h => h) (fun _ _ _ _ => trivial) ?_
      defaultE := defaultEExpr_ok hw64 qb _ } <;>
    (dsimp only [shiftedBfsSendOpCap, shiftedBfsRecvOpCap, qb, primQueryBnd_fs_opCap,
      OuterDFPrngOpsOpCap.primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]; (try rw [hbc]); omega)

end FsMultiOps

/-! ## §3. `compileFsMultiDFAtomic` Adapter Peeling & `ckaCoinBranchDFRed` Combinators -/

section DFAdapterPeeling

/-- Source signature of `FsMultiCkaDFRed` (`prngSig` at Libsignal message/ciphertext types). -/
abbrev prngSigAt (ℓ : ℕ) (Pt : Type) : Sig :=
  prngSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Sort mapping `fSortCKA` specialized to `prngSigAt ℓ Pt`. -/
abbrev mapTyCKA (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] :
    Ty (prngSigAt ℓ Pt) → Ty (atomicSig ℓ Pt) :=
  mapTy (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt)

/-- Source game codec abbreviation for multi-session `SM.specDF` reductions. -/
abbrev ckaCodecDF (ℓ : ℕ) (Pt : Type) :=
  prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

/-- Source type of any multi-session `fsaeadMultiHeaderAdIface` 6-oracle `SM.specDF` reduction. -/
abbrev FsMultiCkaDFRed (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
    (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
    (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (ckaCodecDF ℓ Pt) .unit .unit .bool .bool

theorem outerDFQinOf_valFitsW {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (Fig8DFG Pt ℓ).Domain) (ht : outerDFQinOf Pt ℓ w n t) :
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) := by
  have hQ := outerDFQinOf_hQin t ht
  exact valFitsW_qenc_of_natFieldsFit_and_fits t hQ.1 (lt_of_le_of_lt hQ.2 (outerDF_qMaxFit hWin hℓ hW))

/-- Concrete `envMap` for `R.init` after stripping `Comp.wkTop2`. -/
@[expose] def envInitTop2 {S : Sig} {O : Ops S} {auxT rStTy : Ty S} :
    ∀ ⦃u⦄, Var [.unit, auxT] u →
      Expr O [.prod .unit rStTy, .prod auxT rStTy, .prod (.prod .unit auxT) rStTy, .unit] u
  | _, .zero => .fst (.var .zero)
  | _, .succ .zero => .fst (.var (.succ .zero))

theorem isWireOnly_envInitTop2 {S : Sig} {O : Ops S} {auxT rStTy : Ty S} :
    ∀ ⦃u⦄ (v : Var [.unit, auxT] u),
      isWireOnly (envInitTop2 (O := O) (auxT := auxT) (rStTy := rStTy) v) = true
  | _, .zero | _, .succ .zero => rfl

/-- Concrete `envMap` for `R.handle` / `R.finish` after stripping `Comp.wkTop3`. -/
@[expose] def envTop3 {S : Sig} {O : Ops S} {a b d x y rStTy : Ty S} :
    ∀ ⦃u⦄, Var [a, b, d] u →
      Expr O [.prod a rStTy, .prod b rStTy, .prod d rStTy, .prod x rStTy, y] u
  | _, .zero => .fst (.var .zero)
  | _, .succ .zero => .fst (.var (.succ .zero))
  | _, .succ (.succ .zero) => .fst (.var (.succ (.succ .zero)))

theorem isWireOnly_envTop3 {S : Sig} {O : Ops S} {a b d x y rStTy : Ty S} :
    ∀ ⦃u⦄ (v : Var [a, b, d] u),
      isWireOnly (envTop3 (O := O) (a := a) (b := b) (d := d) (x := x) (y := y) (rStTy := rStTy) v) = true
  | _, .zero | _, .succ .zero | _, .succ (.succ .zero) => rfl

section PeelingCore

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey}

local notation "sSig" => atomicSig ℓ Pt
local notation "aFig8" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "aSess" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sEnc" => aEnc ℓ Pt
local notation "rStT" => routerStTy ℓ Pt
local notation "rStD" => Ty.denote (routerStTy ℓ Pt)
local notation "rQM" => routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
local notation "fsReI" hw0:arg =>
  sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation "fsMB" qep:arg qR:arg B0:arg =>
  fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
local notation "fsAd" => ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
local notation "fsMS" => fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e

private theorem lExprOK_substPair_wire_eval {ιW : Type} {W : OracleSpec ιW}
    {I : Iface sSig (unifSpec + W)} {hw0 : 0 < w}
    {Wd : SiteD aSess (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ Δ : List (Ty sSig)} {t rStTy : Ty sSig}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr aFig8 Δ u} {e : Expr aFig8 Γ t} {rExpr : Expr aFig8 Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    (he : isWireOnly e = true) (hr : isWireOnly rExpr = true)
    (hQ : ∀ ρ, P ρ → Q ρ (e.eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    LExprOK K decT hw0 sEnc Wd P (.pair (substExpr envMap e) rExpr) Q 0 :=
  lExprOK_substPair_wire henv he hr fun ρ hP => by rw [substExpr_eval]; exact hQ ρ hP

private theorem substOK_wkTop2_of_src {ιW : Type} {W : OracleSpec ιW}
    {I : Iface sSig (unifSpec + W)} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD aSess (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₀ : Sig} {O₀ : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₀ : Iface S₀ T₀} {I₁ : Iface sSig T₀} {auxT rStTy : Ty sSig} {outT : Ty S₀}
    (M : PureAuxBundle S₀ sSig O₀ aFig8 I₀ I₁ auxT)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty sSig)},
      Expr aFig8 Δ (I₁.smp.sDom s) → Comp aFig8 (withAtomicSmp I) Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp aFig8 (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (cInit : Comp O₀ I₀ [.unit] outT)
    {P : Env [.prod .unit rStTy, .prod auxT rStTy, .prod (.prod .unit auxT) rStTy, .unit] → Prop}
    {Q : Env [.prod .unit rStTy, .prod auxT rStTy, .prod (.prod .unit auxT) rStTy, .unit] →
      (Ty.prod (mapTy M.fSort outT) rStTy).denote → Prop} {B : ℕ}
    (hSrc : SubstSrcOK K decT hw0 sEnc Ans Wd M mapSamp qImpl (Γ := [.unit])
      (envInitTop2 (auxT := auxT) (rStTy := rStTy)) (.snd (.var .zero)) P cInit Q B) :
    SubstOK K decT hw0 sEnc Ans Wd mapSamp qImpl
      (liftEnvFst (a := .unit) (rStTy := rStTy) (liftEnvFst (a := auxT) (rStTy := rStTy)
        (liftEnvFst (a := .prod .unit auxT) (rStTy := rStTy) (envId1 (O := aFig8) (a := .unit)))))
      (.snd (.var .zero)) P (Comp.wkTop2 (compilePureAuxComp M cInit)) Q B := by
  dsimp only [Comp.wkTop2]
  exact SubstOK.renameM _ (Eq.ndrec
    (motive := fun em => SubstOK K decT hw0 sEnc Ans Wd mapSamp qImpl em (.snd (.var .zero))
      P (compilePureAuxComp M cInit) Q B)
    hSrc.substOK (by funext u v; rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl))

private theorem substOK_wkTop3_of_src {ιW : Type} {W : OracleSpec ιW}
    {I : Iface sSig (unifSpec + W)} {hw0 : 0 < w}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD aSess (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {S₀ : Sig} {O₀ : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₀ : Iface S₀ T₀} {I₁ : Iface sSig T₀} {sT bT outT : Ty S₀} {auxT x y rStTy : Ty sSig}
    (M : PureAuxBundle S₀ sSig O₀ aFig8 I₀ I₁ auxT)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty sSig)},
      Expr aFig8 Δ (I₁.smp.sDom s) → Comp aFig8 (withAtomicSmp I) Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp aFig8 (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (c : Comp O₀ I₀ [sT, bT] outT)
    {P : Env [.prod (mapTy M.fSort sT) rStTy, .prod (mapTy M.fSort bT) rStTy,
      .prod auxT rStTy, .prod x rStTy, y] → Prop}
    {Q : Env [.prod (mapTy M.fSort sT) rStTy, .prod (mapTy M.fSort bT) rStTy,
      .prod auxT rStTy, .prod x rStTy, y] → (Ty.prod (mapTy M.fSort outT) rStTy).denote → Prop}
    {B : ℕ}
    (hSrc : SubstSrcOK K decT hw0 sEnc Ans Wd M mapSamp qImpl (Γ := [sT, bT])
      (envTop3 (a := mapTy M.fSort sT) (b := mapTy M.fSort bT) (d := auxT) (x := x) (y := y)
        (rStTy := rStTy)) (.snd (.var .zero)) P c Q B) :
    SubstOK K decT hw0 sEnc Ans Wd mapSamp qImpl
      (liftEnvFst (a := mapTy M.fSort sT) (rStTy := rStTy)
        (liftEnvFst (a := mapTy M.fSort bT) (rStTy := rStTy)
          (liftEnvFst (a := auxT) (rStTy := rStTy) (envFst2 (O := aFig8) (a := x) (b := y) (r := rStTy)))))
      (.snd (.var .zero)) P (Comp.wkTop3 (compilePureAuxComp M c)) Q B := by
  dsimp only [Comp.wkTop3]
  exact SubstOK.renameM _ (Eq.ndrec
    (motive := fun em => SubstOK K decT hw0 sEnc Ans Wd mapSamp qImpl em (.snd (.var .zero))
      P (compilePureAuxComp M c) Q B)
    hSrc.substOK (by funext u v; rcases v with _ | _ | _ | ⟨⟨⟩⟩ <;> rfl))

/-- Peels `ckaDFToFig8Adapters` off **`init`** inside `substQueryComp` (`bSplit + bCore` work). -/
theorem substOK_compilePureAuxDFRed_init {hw0 : 0 < w} {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (fsReI hw0)} {Wd : SiteD aSess (fsReI hw0)}
    (stage la : Bool) (j qep qR B0 : ℕ) (R : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    {rSt : rStD → Prop}
    {Reach : ((mapTyCKA ℓ Pt R.σ).denote × (IdentityKey × IdentityKey)) × rStD → Prop}
    {bSplit bCore : ℕ}
    (hbSplit : ∀ ρ : Env [.unit], exprWork (fun o x => Wd.f (.inl (.inl o)) x)
      (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ ≤ bSplit)
    (hInitR : rSt (fun _ => (false, none), fun _ => (false, none)))
    (hCore : SubstSrcOK K decT hw0 sEnc Ans Wd (fsMB qep qR B0) fsMS (rQM stage la j qR)
      (Γ := [.unit]) (envInitTop2 (auxT := .prod IdKey IdKey) (rStTy := rStT)) (.snd (.var .zero))
      (fun ρ : Env [.prod .unit rStT, .prod (.prod IdKey IdKey) rStT,
          .prod (.prod .unit (.prod IdKey IdKey)) rStT, .unit] =>
        (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ rSt (envHd ρ).2)
      R.init (fun _ (v : (Ty.prod (.prod .unit (mapTyCKA ℓ Pt R.σ)) rStT).denote) =>
        Reach ((v.1.2, (idOf .A, idOf .B)), v.2)) bCore) :
    SessOK w sEnc Ans Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          fsMS (rQM stage la j qR) envId1 (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (compilePureAuxRed (fsMB qep qR B0) fsAd R).init))
      (fun _ v => Reach (v.1.2, v.2)) (bSplit + bCore) := by
  let M := fsMB qep qR B0
  have hE0 : ∀ ⦃u⦄ (v : Var [.unit] u), isWireOnly (envId1 (O := aFig8) (a := .unit) v) = true :=
    fun | _, .zero => rfl
  have hE1 := isWireOnly_liftEnvFst (a := .prod .unit (.prod IdKey IdKey)) (rStTy := rStT) hE0
  have hE2 := isWireOnly_liftEnvFst (a := .prod IdKey IdKey) (rStTy := rStT) hE1
  have hE3 := isWireOnly_liftEnvFst (a := .unit) (rStTy := rStT) hE2
  have hE4 := isWireOnly_liftEnvFst (a := .prod .unit (mapTyCKA ℓ Pt R.σ)) (rStTy := rStT) hE3
  have hS : SubstOK (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) K decT hw0 sEnc Ans Wd
      fsMS (rQM stage la j qR) envId1
      (initRouterStExpr ℓ Pt C Dh encPt encT lam) (fun _ => True)
      (compilePureAuxRed M fsAd R).init (fun _ v => Reach (v.1.2, v.2))
      (bSplit + (0 + (0 + (bCore + 0)))) := by
    refine .bind (fun _ v => v.1 = ((), (idOf .A, idOf .B)) ∧ rSt v.2) (.ret ⟨rfl, fun ρ _ _ => ?_⟩) ?_
    · refine ⟨⟨⟨trivial, exprFitsW_idKeyLitExpr hw64 hw192 (idOf .A) ρ,
            exprFitsW_idKeyLitExpr hw64 hw192 (idOf .B) ρ⟩, exprFitsW_initRouterStExpr sEnc ρ⟩,
        by change exprWork _ (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ + 0 ≤ bSplit
           have := hbSplit ρ; omega,
        ⟨by dsimp only [Expr.eval]; rw [substExpr_eval]; rcases ρ with _ | ⟨⟨⟩, ρ⟩
            change ((), ((idKeyLitExpr ℓ Pt C Dh encPt encT lam (idOf .A)).eval _,
              (idKeyLitExpr ℓ Pt C Dh encPt encT lam (idOf .B)).eval _)) = _
            rw [idKeyLitExpr_eval, idKeyLitExpr_eval], hInitR⟩⟩
    · refine .bind (fun _ v => v.1 = (idOf .A, idOf .B) ∧ rSt v.2) (.ret (lExprOK_substPair_wire hE1 rfl rfl
        fun ρ₁ ⟨_, h1, h2⟩ => by rcases ρ₁ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨congrArg Prod.snd h1, h2⟩)) ?_
      refine .bind (fun ρ₂ v => (envHd ρ₂).1 = (idOf .A, idOf .B) ∧ rSt v.2) (.ret (lExprOK_substPair_wire hE2 rfl rfl
        fun ρ₂ ⟨_, h1, h2⟩ => by rcases ρ₂ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨h1, h2⟩)) ?_
      refine .bind (fun _ v => Reach ((v.1.2, (idOf .A, idOf .B)), v.2))
        ((substOK_wkTop2_of_src (I := fsaeadHeaderIface ℓ Pt) M fsMS (rQM stage la j qR) R.init hCore).conseq
          (fun _ hp => hp.2) (fun _ _ _ h => h) le_rfl) ?_
      exact .ret (lExprOK_substPair_wire hE4 rfl rfl fun ρ₄ ⟨⟨⟨⟨_, _⟩, h1, _⟩, _⟩, hR⟩ => by
        rcases ρ₄ with _ | ⟨⟨u4, r4⟩, _ | ⟨⟨u3, r3⟩, _ | ⟨⟨u2, r2⟩, _ | ⟨⟨u1, r1⟩, _⟩⟩⟩⟩
        change Reach ((u4.2, u2), r4); rw [show u2 = (idOf .A, idOf .B) from h1]; exact hR)
  exact hS.sessOK.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Peels `ckaDFToFig8Adapters` off **`handle`** inside `substQueryComp` (**zero** extra work). -/
theorem substOK_compilePureAuxDFRed_handle {hw0 : 0 < w}
    {Ans : AnsPred (fsReI hw0)} {Wd : SiteD aSess (fsReI hw0)}
    (stage la : Bool) (j qep qR B0 : ℕ) (R : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Pre Post : ((mapTyCKA ℓ Pt R.σ).denote × (IdentityKey × IdentityKey)) × rStD → Prop)
    (SrcOut : (fig8SrcRDFT ℓ Pt).denote → Prop) (WireOut : (fig8SmCodecDF ℓ Pt).R.denote → Prop)
    (tq : (Fig8DFG Pt ℓ).Domain) {bCore : ℕ} (hAuxEq : ∀ s r, Pre (s, r) → s.2 = (idOf .A, idOf .B))
    (hOut : ∀ r₂, SrcOut r₂ → WireOut (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)))
    (hCore : SubstSrcOK K decT hw0 sEnc Ans Wd (fsMB qep qR B0) fsMS (rQM stage la j qR)
      (Γ := [R.σ, (ckaCodecDF ℓ Pt).Q])
      (envTop3 (O := aFig8) (a := mapTyCKA ℓ Pt R.σ) (b := fig8SrcQDFT ℓ Pt)
        (d := .prod IdKey IdKey) (x := (compilePureAuxRed (fsMB qep qR B0) fsAd R).σ)
        (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := rStT)) (.snd (.var .zero))
      (fun ρ => Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl ρ)).1 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) ∧
        (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
      R.handle (fun _ (v : (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (mapTyCKA ℓ Pt R.σ)) rStT).denote) =>
        Post ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ SrcOut v.1.1) bCore) :
    SessOK w sEnc Ans Wd (fun ρ => Pre (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc tq)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          fsMS (rQM stage la j qR) envFst2 (.snd (.var .zero))
          (compilePureAuxRed (fsMB qep qR B0) fsAd R).handle))
      (fun _ v => Post (v.1.2, v.2) ∧ WireOut v.1.1) bCore := by
  let M := fsMB qep qR B0
  have hE0 := isWireOnly_envFst2 (O := aFig8) (a := (compilePureAuxRed M fsAd R).σ)
    (b := (fig8SmCodecDF ℓ Pt).Q) (r := rStT)
  have hE1 := isWireOnly_liftEnvFst (a := .prod IdKey IdKey) (rStTy := rStT) hE0
  have hE2 := isWireOnly_liftEnvFst (a := fig8SrcQDFT ℓ Pt) (rStTy := rStT) hE1
  have hE3 := isWireOnly_liftEnvFst (a := mapTy M.fSort R.σ) (rStTy := rStT) hE2
  have hE4 := isWireOnly_liftEnvFst (a := mapTy M.fSort (.prod (ckaCodecDF ℓ Pt).R R.σ)) (rStTy := rStT) hE3
  have hS : SubstOK (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) K decT hw0 sEnc Ans Wd
      fsMS (rQM stage la j qR)
      (envFst2 (O := aFig8) (a := (compilePureAuxRed M fsAd R).σ) (b := (fig8SmCodecDF ℓ Pt).Q) (r := rStT))
      (.snd (.var .zero)) (fun ρ => Pre (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodecDF ℓ Pt).qenc tq)
      (compilePureAuxRed M fsAd R).handle (fun _ v => Post (v.1.2, v.2) ∧ WireOut v.1.1)
      (0 + (0 + (0 + (bCore + 0)))) := by
    refine .bind (fun ρ v => v.1 = (envHd ρ).1.2 ∧ v.2 = (envHd ρ).2)
      (.ret (lExprOK_substPair_wire_eval hE0 rfl rfl fun ρ _ => by
        rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun ρ₁ v => v.1 = adaptQDFVal (envHd (envTl (envTl ρ₁))) ∧ v.2 = (envHd ρ₁).2)
      (.ret (lExprOK_substPair_wire_eval hE1
        (show (true && isWireOnly (Expr.wkTop1 (fig8AdaptQDF ℓ Pt C Dh encPt encT lam))) = true from
          (isWireOnly_renameM _ (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)).trans rfl) rfl fun ρ₁ _ => by
        rcases ρ₁ with _ | ⟨⟨a₁, r₁⟩, _ | ⟨⟨s₀, r₀⟩, _ | ⟨q₂, ρ⟩⟩⟩
        exact ⟨(Expr.renameM_eval (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) fun _ v => by
          cases v with | zero => rfl | succ w => nomatch w).trans
            (fig8AdaptQDF_eval_eq C Dh encPt encT lam q₂), rfl⟩)) ?_
    refine .bind (fun ρ₂ v => v.1 = (envHd (envTl (envTl ρ₂))).1.1 ∧ v.2 = (envHd ρ₂).2)
      (.ret (lExprOK_substPair_wire_eval hE2 rfl rfl fun ρ₂ _ => by
        rcases ρ₂ with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun _ (v : (Ty.prod (mapTy M.fSort (.prod (ckaCodecDF ℓ Pt).R R.σ)) rStT).denote) =>
        Post ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ SrcOut v.1.1)
      ((substOK_wkTop3_of_src (I := fsaeadHeaderIface ℓ Pt) M fsMS (rQM stage la j qR) R.handle hCore).conseq
        (fun ρ₃ ⟨⟨⟨⟨hPre, hQ⟩, hA1, hR1⟩, hAq, hR2⟩, hS1, hR3⟩ => by
          rcases ρ₃ with _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨qa, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨q2, ρ⟩⟩⟩⟩⟩
          change Pre (s0, rs0) at hPre; change q2 = _ at hQ; change ax = s0.2 at hA1; change rs1 = rs0 at hR1
          change qa = adaptQDFVal q2 at hAq; change rs2 = rs1 at hR2; change sr = s0.1 at hS1; change rs3 = rs2 at hR3
          exact ⟨by change Pre ((sr, ax), rs3); rw [hS1, hA1, hR3, hR2, hR1]; exact hPre,
            by change qa = _; rw [hAq, hQ], hA1.trans (hAuxEq s0 rs0 hPre)⟩)
        (fun _ _ _ h => h) le_rfl) ?_
    exact .ret (lExprOK_substPair_wire_eval hE4
      (by change (true && isWireOnly (callAdaptR (fig8AdaptRDF ℓ Pt C Dh encPt encT lam))) &&
            ((true : Bool) && (true : Bool)) = true
          exact (Bool.and_eq_true _ _).mpr
            ⟨(Bool.and_eq_true _ _).mpr ⟨rfl, (isWireOnly_renameM _ (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)).trans rfl⟩, rfl⟩)
      rfl fun ρ₄ ⟨⟨⟨⟨⟨hPre, hQ⟩, hA1, _⟩, _, _⟩, _, _⟩, hPost, hSrc⟩ => by
        rcases ρ₄ with _ | ⟨⟨out, rs4⟩, _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨qa, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨q2, ρ⟩⟩⟩⟩⟩⟩
        change Pre (s0, rs0) at hPre; change q2 = _ at hQ; change ax = s0.2 at hA1
        change Post ((out.2, (idOf .A, idOf .B)), rs4) at hPost; change SrcOut out.1 at hSrc
        have hax : ax = (idOf .A, idOf .B) := hA1.trans (hAuxEq s0 rs0 hPre)
        refine ⟨by change Post ((out.2, ax), rs4); rw [hax]; exact hPost, ?_⟩
        cases ρ
        have hev := (callAdaptR_eval (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) out.1 out sr qa ax s0 q2).trans
          (fig8AdaptRDF_eval_eq C Dh encPt encT lam out.1 q2)
        change WireOut ((callAdaptR (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)).eval
          (.cons out.1 (.cons out (.cons sr (.cons qa (.cons ax (.cons s0 (.cons q2 .nil))))))))
        rw [hev, hQ]; exact hOut out.1 hSrc)
  exact hS.sessOK.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Peels `ckaDFToFig8Adapters` off **`finish`** inside `substQueryComp` (**zero** extra work). -/
theorem substOK_compilePureAuxDFRed_finish {hw0 : 0 < w}
    {Ans : AnsPred (fsReI hw0)} {Wd : SiteD aSess (fsReI hw0)}
    (stage la : Bool) (j qep qR B0 : ℕ) (R : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Pre : ((mapTyCKA ℓ Pt R.σ).denote × (IdentityKey × IdentityKey)) × rStD → Prop)
    {bCore : ℕ} (hAuxEq : ∀ s r, Pre (s, r) → s.2 = (idOf .A, idOf .B))
    (hCore : SubstSrcOK K decT hw0 sEnc Ans Wd (fsMB qep qR B0) fsMS (rQM stage la j qR)
      (Γ := [R.σ, .bool])
      (envTop3 (O := aFig8) (a := mapTyCKA ℓ Pt R.σ) (b := .bool) (d := .prod IdKey IdKey)
        (x := (compilePureAuxRed (fsMB qep qR B0) fsAd R).σ) (y := .bool) (rStTy := rStT))
      (.snd (.var .zero))
      (fun ρ => Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
        (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B)) R.finish (fun _ _ => True) bCore) :
    SessOK w sEnc Ans Wd (fun ρ => Pre (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          fsMS (rQM stage la j qR) envFst2 (.snd (.var .zero))
          (compilePureAuxRed (fsMB qep qR B0) fsAd R).finish))
      (fun _ _ => True) bCore := by
  let M := fsMB qep qR B0
  have hE0 := isWireOnly_envFst2 (O := aFig8) (a := (compilePureAuxRed M fsAd R).σ) (b := .bool) (r := rStT)
  have hE1 := isWireOnly_liftEnvFst (a := .prod IdKey IdKey) (rStTy := rStT) hE0
  have hE2 := isWireOnly_liftEnvFst (a := .bool) (rStTy := rStT) hE1
  have hE3 := isWireOnly_liftEnvFst (a := mapTyCKA ℓ Pt R.σ) (rStTy := rStT) hE2
  have hE4 := isWireOnly_liftEnvFst (a := .bool) (rStTy := rStT) hE3
  have hS : SubstOK (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) K decT hw0 sEnc Ans Wd
      fsMS (rQM stage la j qR)
      (envFst2 (O := aFig8) (a := (compilePureAuxRed M fsAd R).σ) (b := .bool) (r := rStT))
      (.snd (.var .zero)) (fun ρ => Pre (envHd ρ)) (compilePureAuxRed M fsAd R).finish
      (fun _ _ => True) (0 + (0 + (0 + (bCore + 0)))) := by
    refine .bind (fun ρ v => v.1 = (envHd ρ).1.2 ∧ v.2 = (envHd ρ).2)
      (.ret (lExprOK_substPair_wire hE0 rfl rfl fun ρ _ => by
        rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun ρ₁ v => v.2 = (envHd ρ₁).2)
      (.ret (lExprOK_substPair_wire hE1 rfl rfl fun ρ₁ _ => by rcases ρ₁ with _ | ⟨⟨_, _⟩, _⟩; rfl)) ?_
    refine .bind (fun ρ₂ v => v.1 = (envHd (envTl (envTl ρ₂))).1.1 ∧ v.2 = (envHd ρ₂).2)
      (.ret (lExprOK_substPair_wire hE2 rfl rfl fun ρ₂ _ => by
        rcases ρ₂ with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun _ _ => True)
      ((substOK_wkTop3_of_src (I := fsaeadHeaderIface ℓ Pt) M fsMS (rQM stage la j qR) R.finish hCore).conseq
      (fun ρ₃ ⟨⟨⟨hPre, hA1, hR1⟩, hR2⟩, hS1, hR3⟩ => by
        rcases ρ₃ with _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨bo, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨b, ρ⟩⟩⟩⟩⟩
        change Pre (s0, rs0) at hPre; change ax = s0.2 at hA1; change rs1 = rs0 at hR1
        change rs2 = rs1 at hR2; change sr = s0.1 at hS1; change rs3 = rs2 at hR3
        exact ⟨by change Pre ((sr, ax), rs3); rw [hS1, hA1, hR3, hR2, hR1]; exact hPre,
          hA1.trans (hAuxEq s0 rs0 hPre)⟩) (fun _ _ _ _ => trivial) le_rfl) ?_
    exact .ret (lExprOK_substPair_wire hE4 rfl rfl fun _ _ => trivial)
  exact hS.sessOK.conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

end PeelingCore

section OneShotAndCoinBranch

local notation:max "fsAnsAt" ℓ:arg w:arg n:arg q:arg Pt:arg C:arg K:arg Dh:arg encPt:arg encT:arg decT:arg lam:arg =>
  fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
local notation:max "fsFinAt" ℓ:arg w:arg n:arg q:arg Pt:arg C:arg K:arg Dh:arg encPt:arg encT:arg decT:arg lam:arg hLaw:arg hw0:arg =>
  (fs_gsuppFiniteAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat) (capMax := outerPrimCap ℓ)
    hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n)
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0) :
    GsuppFiniteAll (sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0)
      (fsAnsAt ℓ w n q Pt C K Dh encPt encT decT lam))
local notation:max "fsQCAt" ℓ:arg w:arg n:arg q:arg Pt:arg C:arg K:arg Dh:arg encPt:arg encT:arg decT:arg lam:arg hw0:arg =>
  fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
set_option quotPrecheck false in
local notation:max "fsWdAt" ℓ:arg w:arg n:arg q:arg Pt:arg C:arg K:arg Dh:arg encPt:arg encT:arg decT:arg lam:arg hWin:arg hLaw:arg =>
  (sessDynKit (And.left hWin) (And.right hWin) RAMMacros.none
    (A := fsAnsAt ℓ w n q Pt C K Dh encPt encT decT lam)
    (fsFinAt ℓ w n q Pt C K Dh encPt encT decT lam hLaw (pos_of_ramWordWindow hWin))
    (fsQCAt ℓ w n q Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))).W

/-- One-shot `DFPkgFs` constructor for `compileFsMultiDFAtomic … R`. -/
noncomputable def dfPkgFs_of_compileFsMultiDFAtomic
    {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (C : Crypto) (K : MlKem) (idOf : Party → IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (stage la : Bool) (sIdx qep' qR B0 : ℕ)
    (R : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    (hGuard : sIdx ≤ (qep' + 2) * B0 + B0 * B0 ∧ qR ≤ B0) {rSt : (routerStTy ℓ Pt).denote → Prop}
    (hInitR : rSt (fun _ => (false, none), fun _ => (false, none)))
    (Reach : ℕ → (((mapTyCKA ℓ Pt R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote) → Prop)
    (hFits : ∀ k s, k ≤ q → Reach k s → ValFitsW w (aEnc ℓ Pt) (mapTyCKA ℓ Pt R.σ) s.1.1 ∧
      s.1.2 = (idOf .A, idOf .B) ∧ ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) s.2)
    {bInit xDI xDS xDF : ℕ} (hxDI : 2 ^ 20 + bInit ≤ xDI)
    (hInit : SubstSrcOK K decT (pos_of_ramWordWindow hWin) (aEnc ℓ Pt)
      (fsAnsAt ℓ w n q Pt C K Dh encPt encT decT lam)
      (fsWdAt ℓ w n q Pt C K Dh encPt encT decT lam hWin hLaw)
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (Γ := [.unit]) (envInitTop2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (auxT := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)) (.snd (.var .zero))
      (fun ρ : Env [.prod .unit (routerStTy ℓ Pt), .prod (.prod IdKey IdKey) (routerStTy ℓ Pt),
          .prod (.prod .unit (.prod IdKey IdKey)) (routerStTy ℓ Pt), .unit] =>
        (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ rSt (envHd ρ).2)
      R.init (fun _ (v : (Ty.prod (.prod .unit (mapTyCKA ℓ Pt R.σ)) (routerStTy ℓ Pt)).denote) =>
        Reach q ((v.1.2, (idOf .A, idOf .B)), v.2)) bInit)
    (hStep : ∀ (k : ℕ), k < q → ∀ (tq : (Fig8DFG Pt ℓ).Domain), outerDFQinOf Pt ℓ w n tq →
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
      let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
      ∃ SrcOut : (fig8SrcRDFT ℓ Pt).denote → Prop,
        (∀ r₂, SrcOut r₂ → Fig8DFRMatch tq (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq)) ∧
          Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q (adaptRDFVal r₂ ((fig8SmCodecDF ℓ Pt).qenc tq))) ∧
        SubstSrcOK K decT (pos_of_ramWordWindow hWin) (aEnc ℓ Pt)
          (fsAnsAt ℓ w n q Pt C K Dh encPt encT decT lam)
          (fsWdAt ℓ w n q Pt C K Dh encPt encT decT lam hWin hLaw)
          M (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
          (Γ := [R.σ, (ckaCodecDF ℓ Pt).Q])
          (envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := mapTyCKA ℓ Pt R.σ)
            (b := fig8SrcQDFT ℓ Pt) (d := .prod IdKey IdKey) (x := (compilePureAuxRed M Ad R).σ)
            (y := (fig8SmCodecDF ℓ Pt).Q) (rStTy := routerStTy ℓ Pt)) (.snd (.var .zero))
          (fun ρ => Reach (k + 1) (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
            (envHd (envTl ρ)).1 = adaptQDFVal ((fig8SmCodecDF ℓ Pt).qenc tq) ∧
            (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
          R.handle (fun _ (v : (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (mapTyCKA ℓ Pt R.σ)) (routerStTy ℓ Pt)).denote) =>
            Reach k ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ SrcOut v.1.1) xDS)
    (hFin : ∀ k ≤ q,
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
      let Ad := ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
      SubstSrcOK K decT (pos_of_ramWordWindow hWin) (aEnc ℓ Pt)
        (fsAnsAt ℓ w n q Pt C K Dh encPt encT decT lam)
        (fsWdAt ℓ w n q Pt C K Dh encPt encT decT lam hWin hLaw)
        M (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
        (Γ := [R.σ, .bool])
        (envTop3 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := mapTyCKA ℓ Pt R.σ) (b := .bool)
          (d := .prod IdKey IdKey) (x := (compilePureAuxRed M Ad R).σ) (y := .bool) (rStTy := routerStTy ℓ Pt))
        (.snd (.var .zero))
        (fun ρ => Reach k (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B)) R.finish (fun _ _ => True) xDF) :
    DFPkgFs ℓ w n hWin C K Dh encPt encT decT lam q xDI xDS xDF
      (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la sIdx qep' qR B0 R) := by
  have hw0 := pos_of_ramWordWindow hWin
  have hP : ℓ < 10 ^ 6 ∧ sIdx ≤ (qep' + 2) * B0 + B0 * B0 ∧ qR ≤ B0 := ⟨hℓ, hGuard.1, hGuard.2⟩
  have hOps₀ := redOps_compileFsMultiDFAtomic (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) stage la sIdx qep' qR B0 R
  unfold DFPkgFs; dsimp only [compileFsMultiDFAtomic] at hOps₀ ⊢; rw [ite_eq_left hP] at hOps₀ ⊢
  let Ans := fsAnsAt ℓ w n q Pt C K Dh encPt encT decT lam
  let hfin := fsFinAt ℓ w n q Pt C K Dh encPt encT decT lam hLaw hw0
  let qc := fsQCAt ℓ w n q Pt C K Dh encPt encT decT lam hw0
  have hAuxFits : ValFitsW w (aEnc ℓ Pt) (.prod IdKey IdKey) (idOf .A, idOf .B) :=
    ⟨OuterDFPrngOps.valFitsW_idKey hWin.1 (idOf .A), OuterDFPrngOps.valFitsW_idKey hWin.1 (idOf .B)⟩
  exact DFSimPkg.of_kitTriple hWin.1 hWin.2 hfin qc _ hOps₀ (outerDFQinOf_valFitsW hWin hℓ hW) Reach
    (kitSessTriple_substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I := fsaeadHeaderIface ℓ Pt)
      (hw64 := hWin.1) (hw192 := hWin.2) (Ans := Ans) (hfin := hfin) (qc := qc)
      (initRouterStExpr ℓ Pt C Dh encPt encT lam) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR)
      (compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256)))
        (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R)
      Reach (outerDFQinOf Pt ℓ w n) (fun t r => Fig8DFRMatch t r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      q xDI xDS xDF
      (fun k s hk hs => let ⟨hs1, hEq, hs2⟩ := hFits k s hk hs; ⟨⟨hs1, hEq.symm ▸ hAuxFits⟩, hs2⟩)
      ((substOK_compilePureAuxDFRed_init (hw0 := hw0) (hw64 := hWin.1) (hw192 := hWin.2)
        stage la sIdx qep' qR B0 R (exprWork_fig8SplitIn_le hWin.1 hWin.2 hfin qc idOf) hInitR hInit).conseq
        (fun _ h => h) (fun _ _ _ h => h) hxDI)
      (fun k hk tq htq => let ⟨SrcOut, hOut, hCoreS⟩ := hStep k hk tq htq
        substOK_compilePureAuxDFRed_handle stage la sIdx qep' qR B0 R (Reach (k + 1)) (Reach k) SrcOut
          (fun r => Fig8DFRMatch tq r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r) tq
          (fun s r hs => (hFits (k + 1) (s, r) (by omega) hs).2.1) hOut hCoreS)
      (fun k hk => substOK_compilePureAuxDFRed_finish stage la sIdx qep' qR B0 R (Reach k)
        (fun s r hs => (hFits k (s, r) hk hs).2.1) (hFin k hk)))

/-! ### `ckaCoinBranchDFRed` (`coinBranchRed`) `SubstSrcOK` Combinators (`#59` `B_fs_u`) -/

section CoinBranch

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey}

local notation "sSig" => atomicSig ℓ Pt
local notation "aFig8" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "aSess" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sEnc" => aEnc ℓ Pt
local notation "rStT" => routerStTy ℓ Pt
local notation "rStD" => Ty.denote (routerStTy ℓ Pt)
local notation "rQM" => routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
local notation "fsReI" hw0:arg =>
  sessReI ℓ w Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
local notation "fsMB" qep':arg qR:arg B0:arg =>
  fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
local notation "fsMS" => fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
set_option quotPrecheck false in
local notation:max "BranchInit" hw0:arg hw64:arg hw192:arg Ans:arg hfin:arg qc:arg stage:arg la:arg
    sIdx:arg qep':arg qR:arg B0:arg envMap:arg rExpr:arg P:arg c':arg Q':arg bInit:arg =>
  ∀ {Δ' : List (Ty sSig)} (env' : ∀ ⦃u⦄, Var [.unit, .prod IdKey IdKey] u → Expr aFig8 Δ' u)
    (r' : Expr aFig8 Δ' rStT) (P' : Env Δ' → Prop),
    (∀ ⦃u⦄ (v : Var [.unit, .prod IdKey IdKey] u), isWireOnly (env' v) = true) →
    isWireOnly r' = true →
    (∀ ρ', P' ρ' → ∃ ρ, P ρ ∧ evalEnvMap env' ρ' = evalEnvMap envMap ρ ∧ Expr.eval r' ρ' = Expr.eval rExpr ρ) →
    SubstSrcOK K decT hw0 sEnc Ans (sessDynKit hw64 hw192 RAMMacros.none (A := Ans) hfin qc).W
      (fsMB qep' qR B0) fsMS (rQM stage la sIdx qR) (Γ := [.unit]) env' r' P' c'
      (fun ρ' v => ∀ ρ, P ρ → evalEnvMap env' ρ' = evalEnvMap envMap ρ →
        Expr.eval r' ρ' = Expr.eval rExpr ρ → Q' ρ v) bInit

/-- `SubstSrcOK` combinator for `(ckaCoinBranchDFRed … Rtrue Rfalse).init`. -/
theorem ckaCoinBranchDFRed_init_substSrcOK {hw0 : 0 < w} {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (fsReI hw0)} {hfin : GsuppFiniteAll (fsReI hw0) Ans}
    {qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))}
    (stage la : Bool) (sIdx qep' qR B0 : ℕ)
    (Rtrue Rfalse : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0)
    {Δ : List (Ty sSig)} {envMap : ∀ ⦃u⦄, Var [.unit, .prod IdKey IdKey] u → Expr aFig8 Δ u}
    {rExpr : Expr aFig8 Δ rStT}
    (hwEnv : ∀ ⦃u⦄ (v : Var [.unit, .prod IdKey IdKey] u), isWireOnly (envMap v) = true)
    (hwR : isWireOnly rExpr = true) {P : Env Δ → Prop}
    {Qtrue : Env Δ → (Ty.prod (.prod .unit (mapTyCKA ℓ Pt Rtrue.σ)) rStT).denote → Prop}
    {Qfalse : Env Δ → (Ty.prod (.prod .unit (mapTyCKA ℓ Pt Rfalse.σ)) rStT).denote → Prop}
    {Q : Env Δ → (Ty.prod (.prod .unit (.sum (mapTyCKA ℓ Pt Rtrue.σ) (mapTyCKA ℓ Pt Rfalse.σ))) rStT).denote → Prop}
    {bInit : ℕ}
    (hTrue : BranchInit hw0 hw64 hw192 Ans hfin qc stage la sIdx qep' qR B0 envMap rExpr P Rtrue.init Qtrue bInit)
    (hFalse : BranchInit hw0 hw64 hw192 Ans hfin qc stage la sIdx qep' qR B0 envMap rExpr P Rfalse.init Qfalse bInit)
    (hQTrue : ∀ ρ v, P ρ → Qtrue ρ v → Q ρ ((v.1.1, Sum.inl v.1.2), v.2))
    (hQFalse : ∀ ρ v, P ρ → Qfalse ρ v → Q ρ ((v.1.1, Sum.inr v.1.2), v.2)) :
    SubstSrcOK K decT hw0 sEnc Ans (sessDynKit hw64 hw192 RAMMacros.none (A := Ans) hfin qc).W
      (fsMB qep' qR B0) fsMS (rQM stage la sIdx qR) (Γ := [.unit]) envMap rExpr P
      (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse).init
      (fun ρ (v : (Ty.prod (.prod .unit (.sum (mapTyCKA ℓ Pt Rtrue.σ) (mapTyCKA ℓ Pt Rfalse.σ))) rStT).denote) =>
        Q ρ v) (6 + bInit) := by
  let M := fsMB qep' qR B0
  dsimp only [ckaCoinBranchDFRed, coinBranchRed]
  have hCoin := SubstSrcOK.sample_fsMulti (idOf := idOf) (K := K) (decT := decT) (hw0 := hw0)
    (Ans := Ans) (Wd := (sessDynKit hw64 hw192 RAMMacros.none (A := Ans) hfin qc).W)
    stage la sIdx qep' qR B0 (Γ := [.unit]) envMap rExpr (P := P) hwR .bit (Bs := 6)
    (fun _ _ _ => le_rfl) (fun ρ yr => yr.2 = rExpr.eval ρ) (fun _ _ _ _ _ => rfl)
  refine SubstSrcOK.bind (Bk := bInit) (fun ρ yr => yr.2 = rExpr.eval ρ) hCoin ?_
  have hCond : SessOK w sEnc Ans (sessDynKit hw64 hw192 RAMMacros.none (A := Ans) hfin qc).W
      (fun ρ' : Env (.prod .bool rStT :: Δ) => P (envTl ρ') ∧ (envHd ρ').2 = rExpr.eval (envTl ρ'))
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substExpr (liftEnvFst envMap) (compilePureAuxExpr M (Γ := [.bool, .unit]) (.var .zero))))
      (fun ρ' b => b = (envHd ρ').1) 0 :=
    SessOK.liftRe_ret _ rfl (fun _ _ _ => trivial)
      (fun ρ' _ _ => by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; rfl) (fun _ _ _ => le_rfl)
  have hBranch : ∀ {σ' : Ty (prngSigAt ℓ Pt)} {c' : Comp _ _ [.unit] (.prod .unit σ')} {bVal : Bool}
      {Q' : Env Δ → (Ty.prod (.prod .unit (mapTyCKA ℓ Pt σ')) rStT).denote → Prop},
      BranchInit hw0 hw64 hw192 Ans hfin qc stage la sIdx qep' qR B0 envMap rExpr P c' Q' bInit →
      SubstSrcOK K decT hw0 sEnc Ans (sessDynKit hw64 hw192 RAMMacros.none (A := Ans) hfin qc).W
        M fsMS (rQM stage la sIdx qR) (Γ := [.bool, .unit]) (liftEnvFst envMap) (.snd (.var .zero))
        (fun ρ' : Env (.prod .bool rStT :: Δ) =>
          (P (envTl ρ') ∧ (envHd ρ').2 = rExpr.eval (envTl ρ')) ∧ bVal = (envHd ρ').1)
        (c'.renameM (renWk1 (a := .unit) (b := .bool))) (fun ρ' v => Q' (envTl ρ') v) bInit := by
    intro σ' c' bVal Q' hB
    have hEval : ∀ (ρ' : Env (.prod .bool rStT :: Δ)),
        evalEnvMap (fun ⦃_⦄ v => liftEnvFst envMap (mapRenAux M.fSort (.prod IdKey IdKey)
          (renWk1 (a := .unit) (b := .bool)) v)) ρ' = evalEnvMap envMap (envTl ρ') := fun ρ' => by
      rcases ρ' with _ | ⟨⟨_, _⟩, ρ⟩
      exact congrArg₂ Env.cons (Expr.renameM_eval (envMap .zero) fun _ _ => rfl)
        (congrArg (fun x => Env.cons x .nil) (Expr.renameM_eval (envMap (.succ .zero)) fun _ _ => rfl))
    exact SubstSrcOK.renameM M (renWk1 (a := .unit) (b := .bool))
      ((hB _ (.snd (.var .zero)) _ (fun ⦃_⦄ v => by
          rcases v with _ | _ | ⟨⟨⟩⟩
          · exact isWireOnly_liftEnvFst hwEnv (.succ .zero)
          · exact isWireOnly_liftEnvFst hwEnv (.succ (.succ .zero))) rfl
        (fun ρ' hp' => ⟨envTl ρ', hp'.1.1, hEval ρ', by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hp'.1.2⟩)).conseq
        (fun _ h => h) (fun ρ' v hp' hv => hv (envTl ρ') hp'.1.1 (hEval ρ')
          (by rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; exact hp'.1.2)) le_rfl)
  refine (SubstSrcOK.ite (Bb := 0) (Bc := bInit) (Bd := bInit) hCond ?_ ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · refine (SubstSrcOK.bind (M := M) (a := .prod .unit Rtrue.σ) (Bk := 0) (fun ρ' v => Qtrue (envTl ρ') v)
      (hBranch hTrue) ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero bInit).le
    exact SubstSrcOK.ret_noOp M (Γ := [.prod .unit Rtrue.σ, .bool, .unit])
      (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ'' hp'' _ => by rcases ρ'' with _ | ⟨v, ρ'⟩; exact hQTrue (envTl ρ') v hp''.1.1.1 hp''.2)
  · refine (SubstSrcOK.bind (M := M) (a := .prod .unit Rfalse.σ) (Bk := 0) (fun ρ' v => Qfalse (envTl ρ') v)
      (hBranch hFalse) ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero bInit).le
    exact SubstSrcOK.ret_noOp M (Γ := [.prod .unit Rfalse.σ, .bool, .unit])
      (isWireOnly_liftEnvFst (isWireOnly_liftEnvFst hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ'' hp'' _ => by rcases ρ'' with _ | ⟨v, ρ'⟩; exact hQFalse (envTl ρ') v hp''.1.1.1 hp''.2)

/-- `SubstSrcOK` combinator for `(ckaCoinBranchDFRed … Rtrue Rfalse).handle` (`0` extra work). -/
theorem ckaCoinBranchDFRed_handle_substSrcOK {hw0 : 0 < w}
    {Ans : AnsPred (fsReI hw0)} {Wd : SiteD aSess (fsReI hw0)}
    (stage la : Bool) (sIdx qep' qR B0 : ℕ)
    (Rtrue Rfalse : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0) {Δ : List (Ty sSig)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      [.sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q]) u → Expr aFig8 Δ u}
    {rExpr : Expr aFig8 Δ rStT}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) (_hwR : isWireOnly rExpr = true)
    {P : Env Δ → Prop}
    {Qtrue : Env Δ → (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (mapTyCKA ℓ Pt Rtrue.σ)) rStT).denote → Prop}
    {Qfalse : Env Δ → (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (mapTyCKA ℓ Pt Rfalse.σ)) rStT).denote → Prop}
    {Q : Env Δ → (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (.sum (mapTyCKA ℓ Pt Rtrue.σ) (mapTyCKA ℓ Pt Rfalse.σ))) rStT).denote → Prop}
    {bStep : ℕ}
    (hTrue : SubstSrcOK K decT hw0 sEnc Ans Wd (fsMB qep' qR B0) fsMS (rQM stage la sIdx qR)
      (Γ := [Rtrue.σ, (ckaCodecDF ℓ Pt).Q])
      (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (renSkip1 (a := Rtrue.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := (ckaCodecDF ℓ Pt).Q)) v))
      (exprWk1 rExpr)
      (fun ρ' : Env (mapTyCKA ℓ Pt Rtrue.σ :: Δ) => P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inl (envHd ρ'))
      Rtrue.handle (fun ρ' v => Qtrue (envTl ρ') v) bStep)
    (hFalse : SubstSrcOK K decT hw0 sEnc Ans Wd (fsMB qep' qR B0) fsMS (rQM stage la sIdx qR)
      (Γ := [Rfalse.σ, (ckaCodecDF ℓ Pt).Q])
      (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (renSkip1 (a := Rfalse.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := (ckaCodecDF ℓ Pt).Q)) v))
      (exprWk1 rExpr)
      (fun ρ' : Env (mapTyCKA ℓ Pt Rfalse.σ :: Δ) => P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inr (envHd ρ'))
      Rfalse.handle (fun ρ' v => Qfalse (envTl ρ') v) bStep)
    (hQTrue : ∀ ρ v, P ρ → Qtrue ρ v → Q ρ ((v.1.1, Sum.inl v.1.2), v.2))
    (hQFalse : ∀ ρ v, P ρ → Qfalse ρ v → Q ρ ((v.1.1, Sum.inr v.1.2), v.2)) :
    SubstSrcOK K decT hw0 sEnc Ans Wd (fsMB qep' qR B0) fsMS (rQM stage la sIdx qR)
      (Γ := [.sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q]) envMap rExpr P
      (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse).handle
      (fun ρ (v : (Ty.prod (.prod (fig8SrcRDFT ℓ Pt) (.sum (mapTyCKA ℓ Pt Rtrue.σ) (mapTyCKA ℓ Pt Rfalse.σ))) rStT).denote) =>
        Q ρ v) bStep := by
  let M := fsMB qep' qR B0
  dsimp only [ckaCoinBranchDFRed, coinBranchRed]
  have hScrut : SessOK w sEnc Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substExpr envMap (compilePureAuxExpr M (Γ := [.sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q]) (.var .zero))))
      (fun ρ v => (envMap .zero).eval ρ = v) 0 :=
    SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ (noOpExpr_of_isWireOnly _ (hwEnv .zero)))
      (fun ρ _ _ => exprFitsW_of_isWireOnly w sEnc _ (hwEnv .zero) ρ) (fun _ _ _ => rfl)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ (noOpExpr_of_isWireOnly _ (hwEnv .zero)) ρ))
  refine (SubstSrcOK.caseSum (Be := 0) (Bl := bStep) (Br := bStep) hScrut ?_ ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · refine (SubstSrcOK.bind (M := M) (a := .prod (ckaCodecDF ℓ Pt).R Rtrue.σ) (Bk := 0)
      (fun ρ' v => Qtrue (envTl ρ') v)
      (SubstSrcOK.renameM M (renSkip1 (a := Rtrue.σ) (mid := .sum Rtrue.σ Rfalse.σ)
        (b := (ckaCodecDF ℓ Pt).Q)) hTrue) ?_).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero bStep).le
    exact SubstSrcOK.ret_noOp M
      (Γ := [.prod (ckaCodecDF ℓ Pt).R Rtrue.σ, Rtrue.σ, .sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q])
      (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ'' hp'' _ => by rcases ρ'' with _ | ⟨v, ρ'⟩; exact hQTrue (envTl ρ') v hp''.1.1 hp''.2)
  · refine (SubstSrcOK.bind (M := M) (a := .prod (ckaCodecDF ℓ Pt).R Rfalse.σ) (Bk := 0)
      (fun ρ' v => Qfalse (envTl ρ') v)
      (SubstSrcOK.renameM M (renSkip1 (a := Rfalse.σ) (mid := .sum Rtrue.σ Rfalse.σ)
        (b := (ckaCodecDF ℓ Pt).Q)) hFalse) ?_).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero bStep).le
    exact SubstSrcOK.ret_noOp M
      (Γ := [.prod (ckaCodecDF ℓ Pt).R Rfalse.σ, Rfalse.σ, .sum Rtrue.σ Rfalse.σ, (ckaCodecDF ℓ Pt).Q])
      (isWireOnly_liftEnvFst (isWireOnly_liftEnv1 hwEnv)) rfl _ rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ'' hp'' _ => by rcases ρ'' with _ | ⟨v, ρ'⟩; exact hQFalse (envTl ρ') v hp''.1.1 hp''.2)

/-- `SubstSrcOK` combinator for `(ckaCoinBranchDFRed … Rtrue Rfalse).finish` (`0` extra work). -/
theorem ckaCoinBranchDFRed_finish_substSrcOK {hw0 : 0 < w}
    {Ans : AnsPred (fsReI hw0)} {Wd : SiteD aSess (fsReI hw0)}
    (stage la : Bool) (sIdx qep' qR B0 : ℕ)
    (Rtrue Rfalse : FsMultiCkaDFRed ℓ Pt C Dh encPt encT idOf lam B0) {Δ : List (Ty sSig)}
    {envMap : ∀ ⦃u⦄, Var (mapCtx (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
      [.sum Rtrue.σ Rfalse.σ, .bool]) u → Expr aFig8 Δ u}
    {rExpr : Expr aFig8 Δ rStT}
    (hwEnv : ∀ ⦃u⦄ v, isWireOnly (envMap (u := u) v) = true) {P : Env Δ → Prop} {bFin : ℕ}
    (hTrue : SubstSrcOK K decT hw0 sEnc Ans Wd (fsMB qep' qR B0) fsMS (rQM stage la sIdx qR)
      (Γ := [Rtrue.σ, .bool])
      (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (renSkip1 (a := Rtrue.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := .bool)) v))
      (exprWk1 rExpr)
      (fun ρ' : Env (mapTyCKA ℓ Pt Rtrue.σ :: Δ) => P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inl (envHd ρ'))
      Rtrue.finish (fun _ _ => True) bFin)
    (hFalse : SubstSrcOK K decT hw0 sEnc Ans Wd (fsMB qep' qR B0) fsMS (rQM stage la sIdx qR)
      (Γ := [Rfalse.σ, .bool])
      (fun ⦃_⦄ v => liftEnv1 envMap (mapRenAux (S₁ := prngSigAt ℓ Pt) (fSortCKA ℓ Pt) (.prod IdKey IdKey)
        (renSkip1 (a := Rfalse.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := .bool)) v))
      (exprWk1 rExpr)
      (fun ρ' : Env (mapTyCKA ℓ Pt Rfalse.σ :: Δ) => P (envTl ρ') ∧ (envMap .zero).eval (envTl ρ') = Sum.inr (envHd ρ'))
      Rfalse.finish (fun _ _ => True) bFin) :
    SubstSrcOK K decT hw0 sEnc Ans Wd (fsMB qep' qR B0) fsMS (rQM stage la sIdx qR)
      (Γ := [.sum Rtrue.σ Rfalse.σ, .bool]) envMap rExpr P
      (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse).finish
      (fun _ _ => True) bFin := by
  let M := fsMB qep' qR B0
  dsimp only [ckaCoinBranchDFRed, coinBranchRed]
  have hScrut : SessOK w sEnc Ans Wd P (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substExpr envMap (compilePureAuxExpr M (Γ := [.sum Rtrue.σ Rfalse.σ, .bool]) (.var .zero))))
      (fun ρ v => (envMap .zero).eval ρ = v) 0 :=
    SessOK.liftRe_ret _ (liftQFree_of_noOpExpr _ (noOpExpr_of_isWireOnly _ (hwEnv .zero)))
      (fun ρ _ _ => exprFitsW_of_isWireOnly w sEnc _ (hwEnv .zero) ρ) (fun _ _ _ => rfl)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpExpr _ _ (noOpExpr_of_isWireOnly _ (hwEnv .zero)) ρ))
  exact (SubstSrcOK.caseSum (Q := fun _ _ => True) (Be := 0) (Bl := bFin) (Br := bFin) hScrut
    (SubstSrcOK.renameM M (Q := fun _ _ => True)
      (renSkip1 (a := Rtrue.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := .bool)) hTrue)
    (SubstSrcOK.renameM M (Q := fun _ _ => True)
      (renSkip1 (a := Rfalse.σ) (mid := .sum Rtrue.σ Rfalse.σ) (b := .bool)) hFalse)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

end CoinBranch

end OneShotAndCoinBranch

end DFAdapterPeeling

end Computational.Proofs.WordRAM.Session.OuterDFFsAdapters

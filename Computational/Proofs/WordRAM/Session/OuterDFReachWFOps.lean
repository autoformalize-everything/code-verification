/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in exported RedOps and RedGenOK1 theorems
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import fig8UnliftedOpB, sessUnliftedOpB, sessPureOpB, and RedGenOK1 helpers appear in exported theorems
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted

/-!
# `RedOps` Coverage and `RedGenOK1` Corollaries for `OuterDF` Reductions (`OuterDFReachWFOps`)

**Not trusted.** Discharges pre-lift `fig8CodeCapOpB` and `fig8UnliftedOpB` operator coverage
(`RedOps`) across `guardRed`, `compilePureAuxRed`, `substQueryRed`, `compileFsMultiDFAtomic`,
all 7 `DeliverForge` families of `v1SessionRedsHaltedClamped`, and the `simFig8`/`simDeliverForge`
halted wrappers.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open ReductionDsl (Sig Ty Var Ops Expr Comp Iface GameCodec CostedReduction
  AtomicPureOp AtomicBaseUnif UniformSamplerTag FSAEADTag
  atomicSig atomicFsOps atomicFig8Ops fsaeadHeaderIface
  coinOnlyBaseIface slotOtccaTargetIface)
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.Ratchet.LibsignalInst (lIds)
open CryptoVerification.E2E (Bytes v1SessionRedsPaper v1SessionRedsHaltedRaw
  v1SessionRedsHaltedRaw_eq v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq)
open CryptoVerification.LibsignalSpqrV1 (MlKem)

namespace Computational.Proofs.WordRAM.Session.OuterDFReachWFOps

open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB compLitK)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono
  exprOps_renameM compOps_renameM)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB)
open Computational.Proofs.WordRAM.Session.FsExtCode (exprOps_compilePureExpr
  compOps_compilePureComp)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux guardRed)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle PureAuxAdapters
  callPureMacroAux compilePureAuxExpr compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (prgZeroMacroBundle multiMacroBundle
  slotSwMacroBundle)
open Computational.Proofs.SessionCostedHalt (clampDFRed clampDFFsRed
  clampSessionCostedReductions clampSessionCostedReductionFamily
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductionFamily_of_gt)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fig8SplitIn fig8AdaptQDF fig8AdaptRDF)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (smOpMacro ckaOpMacro
  compileSmDFAtomic compileCkaDFAtomic compilePrngDFAtomic compileFsDFAtomic)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (exprWk1 liftEnv1 liftEnv2
  liftEnvFst liftEnvFold liftEnvPred2 liftEnvMk3 envId1 envFst2 envSwapFst2
  substExpr substNoQueryComp substQueryComp substQueryRed
  liftFsExpr liftBaseSamp liftFsCoinComp liftFsSlotComp liftNoQuerySlotComp
  hybSessStTy toFsTag initHybSessStExpr realTrStep realChStep realCsStep realCrStep
  realDlStep realIjStep slotOtccaImpl liftSlotHybStep slotTrStep slotChStep slotCsStep
  slotCrStep slotDlStep slotIjStep ensureSessInit initRealSessComp
  initSlotSessComp mapRrWithPubExpr runLazyPubSess routerQueryMacro compileFsMultiDFAtomic)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (redCKAAuthDFCasePaperAtomicProg
  redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsStage2AtomicProg
  dummyPrngStage2AtomicProg redCKAAuthDFPaperBucketAtomicProg
  redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (
  redFSAuthDFCasePaperMultiAtomicProg redFSAuthDFPaperMultiBucketAtomicProg
  redFSAuthDFPaperMultiAtomicProg redFSAuthDFShiftedPaperMultiAtomicProg
  redFSAuthDFShiftedDir2PaperMultiAtomicProg)

/-! ## 1. Parametric Compiler `RedOps` Combinators -/

section GenericCombinators

theorem redOps_guardRed {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {P : O.Op → Prop} (cond : Prop) [Decidable cond] (R : CostedReduction O I G Cd rIn aIn aOut out)
    (dAIn : Expr O [] aIn) (dR : Expr O [] Cd.R) (dOut : Expr O [] out)
    (hR : RedOps P R) (hdAIn : ExprOps P dAIn) (hdR : ExprOps P dR) (hdOut : ExprOps P dOut) :
    RedOps P (guardRed cond R dAIn dR dOut) := by
  unfold guardRed; split_ifs
  · exact hR
  · exact ⟨⟨(exprOps_renameM dAIn _).2 hdAIn, trivial⟩,
      ⟨(exprOps_renameM dR _).2 hdR, trivial⟩, (exprOps_renameM dOut _).2 hdOut⟩

theorem exprOps_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {P : O₂.Op → Prop} (hOp : ∀ o, ExprOps P (M.opMacro o)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      ExprOps P (compilePureAuxExpr M e) := fun e => by
  induction e <;> simp [compilePureAuxExpr, callPureMacroAux, ExprOps, exprOps_renameM, *]

theorem compOps_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {P : O₂.Op → Prop} (hOp : ∀ o, ExprOps P (M.opMacro o))
    (hSamp : ∀ s, CompOps P (M.sampMacro s)) (hQuery : ∀ g, CompOps P (M.queryMacro g)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      CompOps P (compilePureAuxComp M c) := fun c => by
  induction c <;>
    simp [compilePureAuxComp, callMacroAux, CompOps, compOps_renameM, exprOps_compilePureAuxExpr, *]

theorem redOps_compilePureAuxRed {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT : Ty S₂}
    {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty S₂} (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (Ad : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁) {P : O₂.Op → Prop} (hOp : ∀ o, ExprOps P (M.opMacro o))
    (hSamp : ∀ s, CompOps P (M.sampMacro s)) (hQuery : ∀ g, CompOps P (M.queryMacro g))
    (hSplit : ExprOps P Ad.splitIn) (hAIn : ExprOps P Ad.adaptAIn) (hQ : ExprOps P Ad.adaptQ)
    (hR : ExprOps P Ad.adaptR) (hAOut : ExprOps P Ad.adaptAOut) (hOut : ExprOps P Ad.adaptOut) :
    RedOps P (compilePureAuxRed M Ad R) :=
  ⟨⟨hSplit, trivial, trivial,
    (compOps_renameM _ _).2 (compOps_compilePureAuxComp M hOp hSamp hQuery R.init),
    ⟨trivial, (exprOps_renameM Ad.adaptAIn _).2 hAIn⟩, trivial, trivial⟩,
   ⟨trivial, ⟨trivial, (exprOps_renameM Ad.adaptQ _).2 hQ⟩, trivial,
    (compOps_renameM _ _).2 (compOps_compilePureAuxComp M hOp hSamp hQuery R.handle),
    ⟨trivial, (exprOps_renameM Ad.adaptR _).2 hR⟩, trivial, trivial⟩,
   ⟨trivial, ⟨trivial, (exprOps_renameM Ad.adaptAOut _).2 hAOut⟩, trivial,
    (compOps_renameM _ _).2 (compOps_compilePureAuxComp M hOp hSamp hQuery R.finish),
    trivial, (exprOps_renameM Ad.adaptOut _).2 hOut⟩⟩

section EnvOps
variable {S : Sig} {O : Ops S} {P : O.Op → Prop}

private theorem exprOps_exprWk1 {a t : Ty S} {Γ : List (Ty S)} {e : Expr O Γ t}
    (he : ExprOps P e) : ExprOps P (exprWk1 (a := a) e) := (exprOps_renameM e _).2 he

private theorem envMap_lift1 {a : Ty S} {Γ Δ : List (Ty S)} {env : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ v, ExprOps P (env (u := u) v)) : ∀ ⦃u⦄ v, ExprOps P (liftEnv1 (a := a) env (u := u) v)
  | _, .zero => trivial
  | _, .succ w => exprOps_exprWk1 (h w)

private theorem envMap_lift2 {a b : Ty S} {Γ Δ : List (Ty S)} {env : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ v, ExprOps P (env (u := u) v)) : ∀ ⦃u⦄ v, ExprOps P (liftEnv2 (a := a) (b := b) env (u := u) v)
  | _, .zero | _, .succ .zero => trivial
  | _, .succ (.succ w) => exprOps_exprWk1 (exprOps_exprWk1 (h w))

private theorem envMap_liftFst {a rStTy : Ty S} {Γ Δ : List (Ty S)} {env : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ v, ExprOps P (env (u := u) v)) : ∀ ⦃u⦄ v, ExprOps P (liftEnvFst (a := a) (rStTy := rStTy) env (u := u) v)
  | _, .zero => trivial
  | _, .succ w => exprOps_exprWk1 (h w)

private theorem envMap_liftFold {a b rStTy : Ty S} {Γ Δ : List (Ty S)} {env : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ v, ExprOps P (env (u := u) v)) :
    ∀ ⦃u⦄ v, ExprOps P (liftEnvFold (a := a) (b := b) (rStTy := rStTy) env (u := u) v)
  | _, .zero | _, .succ .zero => trivial
  | _, .succ (.succ w) => exprOps_exprWk1 (exprOps_exprWk1 (h w))

private theorem envMap_liftPred2 {a x : Ty S} {Γ Δ : List (Ty S)} {env : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ v, ExprOps P (env (u := u) v)) : ∀ ⦃u⦄ v, ExprOps P (liftEnvPred2 (a := a) (x := x) env (u := u) v)
  | _, .zero => trivial
  | _, .succ w => exprOps_exprWk1 (exprOps_exprWk1 (h w))

private theorem envMap_liftMk3 {a y x : Ty S} {Γ Δ : List (Ty S)} {env : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (h : ∀ ⦃u⦄ v, ExprOps P (env (u := u) v)) :
    ∀ ⦃u⦄ v, ExprOps P (liftEnvMk3 (a := a) (y := y) (x := x) env (u := u) v)
  | _, .zero => trivial
  | _, .succ w => exprOps_exprWk1 (exprOps_exprWk1 (exprOps_exprWk1 (h w)))

private theorem exprOps_snd_var {a b : Ty S} {Γ : List (Ty S)} (v : Var Γ (.prod a b)) :
    ExprOps (O := O) P (.snd (.var v)) := trivial

end EnvOps

theorem exprOps_substExpr {S : Sig} {O : Ops S} {P : O.Op → Prop}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : ExprOps P e) :
    ∀ {Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (_ : ∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v)),
      ExprOps P (substExpr envMap e) := by
  induction e <;> intro Δ env hEnv <;>
    simp_all [substExpr, ExprOps, envMap_lift1, envMap_lift2]

theorem compOps_substNoQueryComp {S : Sig} {O : Ops S} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {P : O.Op → Prop}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)} (e : Expr O Δ (I₁.smp.sDom s)),
      ExprOps P e → CompOps P (mapSamp s e)) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (_ : ∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v))
      (c : Comp O I₁ Γ t) (hc0 : c.queries (fun _ => 1) (fun _ => 0) = 0),
      CompOps P c → CompOps P (substNoQueryComp mapSamp envMap c hc0) := by
  intro Γ Δ t envMap hEnv c hc0 hc
  induction c generalizing Δ with
  | query _ _ => simp [Comp.queries] at hc0
  | iter k _ _ _ | findM k _ _ _ | anyM k _ _ _ | mapM k _ _ _ | foldM k _ _ _ _
  | consumeFirstM k _ _ _ _ =>
    cases k <;>
      simp_all [substNoQueryComp, CompOps, ExprOps, exprOps_substExpr, envMap_lift1, envMap_lift2]
  | _ => simp_all [substNoQueryComp, CompOps, exprOps_substExpr, envMap_lift1]

theorem compOps_substQueryComp {S : Sig} {O : Ops S} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {rStTy : Ty S} {P : O.Op → Prop}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)} (e : Expr O Δ (I₁.smp.sDom s)),
      ExprOps P e → CompOps P (mapSamp s e))
    (hQImpl : ∀ g, CompOps P (qImpl g)) : ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (_ : ∀ ⦃u⦄ (v : Var Γ u), ExprOps P (envMap v))
      (rExpr : Expr O Δ rStTy) (_ : ExprOps P rExpr)
      (c : Comp O I₁ Γ t),
      CompOps P c → CompOps P (substQueryComp mapSamp qImpl envMap rExpr c) := by
  intro Γ Δ t envMap hEnv rExpr hrE c hc
  induction c generalizing Δ with
  | query g _ =>
    exact ⟨⟨exprOps_substExpr _ hc envMap hEnv, hrE⟩, trivial, trivial, (compOps_renameM _ _).2 (hQImpl g)⟩
  | bind _ _ ih1 ih2 =>
    exact ⟨ih1 envMap hEnv rExpr hrE hc.1, ih2 _ (envMap_liftFst hEnv) _ trivial hc.2⟩
  | iter _ _ _ ih =>
    exact ⟨⟨exprOps_substExpr _ hc.1 envMap hEnv, hrE⟩, ih _ (envMap_liftFst hEnv) _ trivial hc.2⟩
  | foldM _ _ _ _ ih =>
    exact ⟨exprOps_substExpr _ hc.1 envMap hEnv, ⟨exprOps_substExpr _ hc.2.1 envMap hEnv, hrE⟩,
      ih _ (envMap_liftFold hEnv) _ trivial hc.2.2⟩
  | findM k _ _ ih | anyM k _ _ ih | mapM k _ _ ih | consumeFirstM k _ _ _ ih =>
    cases k with
    | zero => simp [substQueryComp, CompOps, ExprOps, hrE]
    | succ _ =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact ⟨compOps_substNoQueryComp mapSamp hSamp envMap hEnv _ hc0 hc, trivial, exprOps_exprWk1 hrE⟩
      · simp_all [CompOps, ExprOps, exprOps_substExpr, envMap_liftMk3]
        exact ih _ (envMap_liftPred2 hEnv) _ (exprOps_snd_var (.succ .zero))
  | _ => simp_all [substQueryComp, CompOps, ExprOps, exprOps_substExpr, exprOps_exprWk1, envMap_lift1]

theorem redOps_substQueryRed {S : Sig} {O : Ops S} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {κ : Type} {G : OracleSpec κ} {C_game : GameCodec S G}
    {rIn aIn aOut out rStTy : Ty S} {P : O.Op → Prop} (rInit : Expr O [rIn] rStTy)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (R : CostedReduction O I₁ G C_game rIn aIn aOut out) (hrInit : ExprOps P rInit)
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)} (e : Expr O Δ (I₁.smp.sDom s)),
      ExprOps P e → CompOps P (mapSamp s e))
    (hQImpl : ∀ g, CompOps P (qImpl g)) (hR : RedOps P R) : RedOps P (substQueryRed rInit mapSamp qImpl R) := by
  have henv1 : ∀ ⦃u⦄ (v : Var [rIn] u), ExprOps P (envId1 v) | _, .zero => trivial
  have henv2 : ∀ {b : Ty S} ⦃u⦄ (v : Var [R.σ, b] u), ExprOps P (envFst2 (r := rStTy) v)
    | _, _, .zero | _, _, .succ .zero => trivial
  exact ⟨⟨compOps_substQueryComp mapSamp qImpl hSamp hQImpl envId1 henv1 rInit hrInit R.init hR.1, trivial, trivial, trivial⟩,
    ⟨compOps_substQueryComp mapSamp qImpl hSamp hQImpl envFst2 henv2 (.snd (.var .zero)) (exprOps_snd_var .zero) R.handle hR.2.1,
      trivial, trivial, trivial⟩,
    ⟨compOps_substQueryComp mapSamp qImpl hSamp hQImpl envFst2 henv2 (.snd (.var .zero)) (exprOps_snd_var .zero) R.finish hR.2.2,
      trivial⟩⟩

end GenericCombinators

/-! ## 2. Code-Cap and `fig8UnliftedOpB` Coverage for `BundlesCompilers` and `BundlesMultiFsBase` -/

/-- `ℓ`/`Pt`-independent decidable predicate on `AtomicPureOp` bounding byte-width
parameters by `200` alongside `compMFOpB`. -/
@[expose] def pureCodeCapB : AtomicPureOp → Bool
  | .pbytesLit w v | .bytesLit w v => decide ((w : ℕ) ≤ 200 ∧ v.length ≤ compLitK)
  | .pbytesCat m n | .pbytesEq m n | .bytesCat m n | .bytesEq m n | .bytesLtOp m n =>
      decide ((m : ℕ) ≤ 200 ∧ (n : ℕ) ≤ 200)
  | .pbytesCons _ w | .pbytesTake w | .pbytesDrop w | .bytesCons _ w | .bytesTake w
  | .bytesDrop w | .pbytesLen w | .bytesLen w | .pbytesToBytes w | .bytesToPbytes w =>
      decide ((w : ℕ) ≤ 200)
  | .pbytesWiden w d | .bytesWiden w d => decide ((w : ℕ) ≤ 200 ∧ (d : ℕ) ≤ 200)
  | .pbytesTakeK w k | .bytesTakeK w k => decide ((w : ℕ) ≤ 200 ∧ (k : ℕ) ≤ 200)
  | o => compMFOpB o

/-- Operator predicate on `atomicFsOps` combining `pureCodeCapB` with `w.1 < 2 ^ 32`
on `.hmacSha256Op w`. -/
@[expose] def fsCodeCapOpB {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → Bool
  | .inl p => pureCodeCapB p
  | .inr (.inr (.hmacSha256Op w)) => decide (w.1 < 2 ^ 32)
  | .inr _ => true

/-- Operator predicate on `atomicFig8Ops` combining `pureCodeCapB` with `w.1 < 2 ^ 32`
on `.hmacSha256Op w`. -/
@[expose] def fig8CodeCapOpB {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] {C : Crypto}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt} :
    (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Bool
  | .inl (.inl p) => pureCodeCapB p
  | .inl (.inr (.inr (.hmacSha256Op w))) => decide (w.1 < 2 ^ 32)
  | _ => true

theorem pureCodeCapB_imp_compMFOpB {p : AtomicPureOp} (hp : pureCodeCapB p = true) :
    compMFOpB p = true := by
  cases p <;> simp only [pureCodeCapB, compMFOpB,
    Computational.Proofs.WordRAM.Compile.CompMFTable.baseMFOpB, decide_eq_true_eq] at hp ⊢ <;>
    first | rfl | exact hp | exact hp.2

theorem fig8CodeCapOpB_imp_unlifted {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] {C : Crypto}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) (ho : fig8CodeCapOpB o = true) :
    fig8UnliftedOpB o = true := by
  rcases o with (p | _) | _
  · exact pureCodeCapB_imp_compMFOpB ho
  · rfl
  · rfl

private theorem redOps_cap_to_unlifted {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I G Cd rIn aIn aOut out}
    (h : RedOps (fun o => fig8CodeCapOpB o = true) R) :
    RedOps (fun o => fig8UnliftedOpB o = true) R :=
  ⟨CompOps.mono fig8CodeCapOpB_imp_unlifted _ h.1,
   CompOps.mono fig8CodeCapOpB_imp_unlifted _ h.2.1,
   CompOps.mono fig8CodeCapOpB_imp_unlifted _ h.2.2⟩

private theorem pureCap_pbytes32 (bs : List.Vector (BitVec 8) 32) :
    pureCodeCapB (.pbytesLit 32 (CryptoVerification.E2E.vecU8 bs)) = true := by
  simp [pureCodeCapB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, bs.toList_length]

private theorem pureCap_bytesLit1 (b : BitVec 8) : pureCodeCapB (.bytesLit 1 [b]) = true := by
  simp [pureCodeCapB, compLitK]

private theorem pureCap_zero8 : pureCodeCapB (.bytesLit 8 (List.replicate 8 0#8)) = true := by
  simp [pureCodeCapB, compLitK]

section Fig8Macros

open Computational.Proofs.ReductionDsl.Fig8Atomic (opPure opPtEncPk opSym
  pkLitExpr idKeyLitExpr optBytesEqExpr lPubOfExpr chainGenExpr
  aeadEncExpr aeadDecExpr appAux unitsPowExpr fsSendExpr fsRecvExpr eqMExpr lctEqBody)

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "Fig8Cap" => (fun o : (aFig8Ops).Op => fig8CodeCapOpB o = true)
local notation "Fig8OpOK" => (fun o : (aFig8Ops).Op => fig8UnliftedOpB o = true)
local notation "FsCap" => (fun o : (atomicFsOps ℓ Pt C encT).Op => fsCodeCapOpB o = true)

private theorem fig8Cap_pkLit {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps Fig8Cap (pkLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) pk) :=
  ⟨rfl, pureCap_pbytes32 pk.bytes, trivial⟩

private theorem fig8Cap_optBytesEq {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (aFig8Ops) Γ (.opt (.base (.bytes 32)))) (hx : ExprOps Fig8Cap x) (hy : ExprOps Fig8Cap y) :
    ExprOps Fig8Cap (optBytesEqExpr ℓ Pt C Dh encPt encT lam x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, rfl, trivial, trivial⟩⟩

private theorem fig8Cap_chainGen {Γ : List (Ty (atomicSig ℓ Pt))} (ck : Expr (aFig8Ops) Γ ReductionDsl.BV256)
    (hck : ExprOps Fig8Cap ck) : ExprOps Fig8Cap (chainGenExpr ℓ Pt C Dh encPt encT lam ck) :=
  ⟨hck, ⟨rfl, trivial, pureCap_bytesLit1 _, trivial⟩, rfl, trivial, pureCap_bytesLit1 _, trivial⟩

private theorem fig8Cap_aeadEnc : ExprOps Fig8Cap (aeadEncExpr ℓ Pt C Dh encPt encT lam) := by
  dsimp only [aeadEncExpr, opSym, opPure, opPtEncPk, ExprOps]
  repeat' first | exact fig8Cap_pkLit _ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fig8Cap_aeadDec : ExprOps Fig8Cap (aeadDecExpr ℓ Pt C Dh encPt encT lam) := by
  dsimp only [aeadDecExpr, opSym, opPure, opPtEncPk, ExprOps]
  repeat' first
    | exact fig8Cap_pkLit _ | exact fig8Cap_optBytesEq _ _ trivial trivial
    | exact pureCap_zero8 | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fig8Cap_unitsPow : ∀ (k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))},
    ExprOps Fig8Cap (unitsPowExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) k)
  | 0, _ => ⟨trivial, trivial⟩
  | k + 1, _ => ⟨fig8Cap_unitsPow k, trivial, trivial⟩

private theorem fig8Cap_eqM : ExprOps Fig8Cap (eqMExpr ℓ Pt C Dh encPt encT lam) :=
  ⟨⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    fig8Cap_optBytesEq _ _ trivial trivial, rfl, trivial, trivial⟩

private theorem fig8Cap_lctEqBody {Γ : List (Ty (atomicSig ℓ Pt))} (c1 c2 : Expr (aFig8Ops) Γ ReductionDsl.lctT)
    (h1 : ExprOps Fig8Cap c1) (h2 : ExprOps Fig8Cap c2) :
    ExprOps Fig8Cap (lctEqBody ℓ Pt C Dh encPt encT lam c1 c2) :=
  ⟨⟨h1, h2⟩, ⟨rfl, h1, h2⟩, ⟨rfl, h1, h2⟩, rfl, h1, h2⟩

private theorem exprOps_smOpMacro_cap (o) : ExprOps Fig8Cap (smOpMacro ℓ Pt C Dh encPt encT lam o) := by
  cases o with
  | init | send | receive _ | injOK | stOK | relabelSt => trivial
  | eqMsg => exact fig8Cap_eqM
  | eqCt => exact ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, rfl, trivial, trivial⟩⟩,
      fig8Cap_lctEqBody _ _ trivial trivial⟩
  | blank => exact ⟨trivial, rfl, trivial⟩

theorem exprOps_smOpMacro (o) : ExprOps Fig8OpOK (smOpMacro ℓ Pt C Dh encPt encT lam o) :=
  ExprOps.mono fig8CodeCapOpB_imp_unlifted _ (exprOps_smOpMacro_cap o)

private theorem exprOps_ckaOpMacro_cap (B0 : ℕ) (o) :
    ExprOps Fig8Cap (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) := by
  cases o with
  | ckaInitA => exact ⟨rfl, trivial, rfl, trivial⟩
  | ckaInitB | prngInit => trivial
  | ckaSend =>
    exact ⟨trivial, ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial, trivial⟩,
      ⟨trivial, ⟨rfl, trivial, rfl, trivial⟩, rfl, trivial⟩⟩
  | ckaReceive => exact ⟨trivial, ⟨trivial, rfl, trivial⟩, ⟨trivial, rfl, trivial, trivial⟩⟩
  | prngUp => exact ⟨rfl, rfl, trivial⟩
  | fsInitSender => exact ⟨trivial, trivial⟩
  | fsInitReceiver => exact ⟨trivial, trivial, trivial⟩
  | fsSend =>
    dsimp only [ckaOpMacro, fsSendExpr, appAux, ExprOps]
    exact ⟨fig8Cap_chainGen _ trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩,
      ⟨⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, (exprOps_renameM _ _).2 fig8Cap_aeadEnc⟩⟩
  | fsReceive B =>
    dsimp only [ckaOpMacro, fsRecvExpr, lPubOfExpr, opPure, appAux, ExprOps]
    repeat' first
      | exact pureCap_zero8 | exact fig8Cap_unitsPow 15 | exact fig8Cap_chainGen _ trivial
      | exact (exprOps_renameM _ _).2 fig8Cap_aeadDec | refine ⟨?_, ?_⟩ | rfl | trivial
  | eqT | eqI | lamI => exact ⟨rfl, trivial⟩
  | eqM => exact fig8Cap_eqM
  | eqE => exact fig8Cap_lctEqBody _ _ trivial trivial
  | defaultE =>
    exact ⟨trivial, ⟨⟨(by show pureCodeCapB (.bytesLit 32 []) = true; simp [pureCodeCapB, compLitK]),
      trivial⟩, ⟨rfl, trivial⟩⟩, rfl, trivial⟩

theorem exprOps_ckaOpMacro (B0 : ℕ) (o) : ExprOps Fig8OpOK (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 o) :=
  ExprOps.mono fig8CodeCapOpB_imp_unlifted _ (exprOps_ckaOpMacro_cap B0 o)

private theorem fig8Cap_splitIn : ExprOps Fig8Cap (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) :=
  ⟨trivial, ⟨rfl, pureCap_pbytes32 _, trivial⟩, ⟨rfl, pureCap_pbytes32 _, trivial⟩⟩

local macro "df_compile_ops " hOp:term : tactic =>
  `(tactic| exact redOps_guardRed _ _ _ _ _
    (redOps_compilePureAuxRed _ _ _ $hOp (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial)
      fig8Cap_splitIn trivial (by dsimp only [fig8AdaptQDF, ExprOps]; trivial)
      (by dsimp only [fig8AdaptRDF, ExprOps]; trivial) trivial trivial) trivial trivial trivial)

private theorem redOps_compileSmDFAtomic_cap [SampleableType Pt] (R) :
    RedOps Fig8Cap (compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R) := by
  df_compile_ops exprOps_smOpMacro_cap

private theorem redOps_compileCkaDFAtomic_cap [SampleableType Pt] (B0 : ℕ) (R) :
    RedOps Fig8Cap (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) := by
  df_compile_ops (exprOps_ckaOpMacro_cap B0)

private theorem redOps_compilePrngDFAtomic_cap [SampleableType Pt] (B0 : ℕ) (R) :
    RedOps Fig8Cap (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) := by
  df_compile_ops (exprOps_ckaOpMacro_cap B0)

private theorem redOps_compileFsDFAtomic_cap [SampleableType Pt] (B0 : ℕ) (R) :
    RedOps Fig8Cap (compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) := by
  df_compile_ops (exprOps_ckaOpMacro_cap B0)

theorem redOps_compileSmDFAtomic [SampleableType Pt] (R) :
    RedOps Fig8OpOK (compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R) :=
  redOps_cap_to_unlifted (redOps_compileSmDFAtomic_cap R)

theorem redOps_compileCkaDFAtomic [SampleableType Pt] (B0 : ℕ) (R) :
    RedOps Fig8OpOK (compileCkaDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_cap_to_unlifted (redOps_compileCkaDFAtomic_cap B0 R)

theorem redOps_compilePrngDFAtomic [SampleableType Pt] (B0 : ℕ) (R) :
    RedOps Fig8OpOK (compilePrngDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_cap_to_unlifted (redOps_compilePrngDFAtomic_cap B0 R)

theorem redOps_compileFsDFAtomic [SampleableType Pt] (B0 : ℕ) (R) :
    RedOps Fig8OpOK (compileFsDFAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redOps_cap_to_unlifted (redOps_compileFsDFAtomic_cap B0 R)

/-! ### `BundlesMultiFsBase` (`compileFsMultiDFAtomic`) `RedOps` -/

private theorem exprOps_liftFsExpr_cap {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (h : ExprOps FsCap e) :
    ExprOps Fig8Cap (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e) := by
  induction e with
  | op o _ ih =>
    rcases o with _ | (_ | symOp)
    · exact ⟨h.1, ih h.2⟩
    · exact ⟨rfl, ih h.2⟩
    · exact ⟨by cases symOp <;> exact h.1, ih h.2⟩
  | _ => simp_all [liftFsExpr, ExprOps]

private theorem compOps_liftBaseSamp_cap [SampleableType Pt] {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : UniformSamplerTag AtomicBaseUnif) (e : Expr (aFig8Ops) Γ ((ReductionDsl.atomicBaseSamplers ℓ Pt).sDom s))
    (he : ExprOps Fig8Cap e) : CompOps Fig8Cap (liftBaseSamp s e) := by
  rcases s with _ | _ | (_ | _ | _) <;> exact he

private theorem compOps_liftFsCoinComp_cap [SampleableType Pt] {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t)
    (h : CompOps FsCap c) :
    CompOps Fig8Cap (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c) := by
  induction c with
  | sample s e => exact compOps_liftBaseSamp_cap s _ (exprOps_liftFsExpr_cap e h)
  | query g _ => exact nomatch g
  | _ => simp_all [liftFsCoinComp, CompOps, exprOps_liftFsExpr_cap]

private theorem compOps_liftFsSlotComp_cap [SampleableType Pt] {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (h : CompOps FsCap c) :
    CompOps Fig8Cap (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c) := by
  induction c <;> simp_all [liftFsSlotComp, CompOps, exprOps_liftFsExpr_cap]

private theorem compOps_liftNoQuerySlotComp_cap [SampleableType Pt] {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (dflt : Expr (aFig8Ops) [] (.opt ReductionDsl.wireSaltCtT))
    (dfltM : Expr (aFig8Ops) [] (.opt ReductionDsl.PlainT))
    (hd : ExprOps Fig8Cap dflt) (hdM : ExprOps Fig8Cap dfltM)
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) (h : CompOps FsCap c) :
    CompOps Fig8Cap (liftNoQuerySlotComp dflt dfltM c) := by
  induction c with
  | sample s e => exact compOps_liftBaseSamp_cap s _ (exprOps_liftFsExpr_cap e h)
  | query g _ => cases g <;> [exact (exprOps_renameM dflt _).2 hd; exact (exprOps_renameM dfltM _).2 hdM]
  | _ => simp_all [liftNoQuerySlotComp, CompOps, exprOps_liftFsExpr_cap]

end Fig8Macros

section FsHelpers

open Computational.Proofs.ReductionDsl.FsAtomicOps (pkLitExpr idKeyLitExpr optBytesEqExpr
  optPtEqExpr eqFig8PubAdExpr eqSlotAdExpr eqWireSaltCtExpr lPubOfExpr chainGenExpr lIdsExpr
  lHeaderExpr eqWireSignalHdrExpr aeadKEncExpr aeadKDecExpr aeadREncExpr aeadRDecExpr
  signalEncodeSerOnlyExpr sampleIdealComp sampleU64Comp saltOfSlotAdExpr opPure opSym opPtEncPk)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybOpMacro swOpMacro)

variable {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

local notation "sSig" => atomicSig ℓ Pt
local notation "FsCap" => (fun o : (atomicFsOps ℓ Pt C encT).Op => fsCodeCapOpB o = true)

private theorem fsCap_pkLit {Γ : List (Ty sSig)} (pk : PublicKey) :
    ExprOps FsCap (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) := ⟨rfl, pureCap_pbytes32 pk.bytes, trivial⟩

private theorem fsCap_idKeyLit {Γ : List (Ty sSig)} (ik : IdentityKey) :
    ExprOps FsCap (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) := ⟨rfl, pureCap_pbytes32 ik.publicKey.bytes, trivial⟩

private theorem fsCap_optBytesEq {Γ : List (Ty sSig)}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (.base (.bytes 32))))
    (hx : ExprOps FsCap x) (hy : ExprOps FsCap y) : ExprOps FsCap (optBytesEqExpr ℓ Pt C encT x y) :=
  ⟨hx, ⟨hy, trivial, trivial⟩, ⟨(exprOps_renameM y _).2 hy, trivial, rfl, trivial, trivial⟩⟩

private theorem fsCap_eqFig8PubAd {Γ : List (Ty sSig)}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.fig8PubAdT)
    (hx : ExprOps FsCap x) (hy : ExprOps FsCap y) : ExprOps FsCap (eqFig8PubAdExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨trivial, trivial⟩,
    ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, rfl, ⟨rfl, trivial⟩, rfl, trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
      ⟨rfl, trivial, trivial⟩, fsCap_optBytesEq C encT _ _ trivial trivial⟩⟩

private theorem fsCap_lPubOf {Γ : List (Ty sSig)}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.wireSaltCtT) (hc : ExprOps FsCap cV) :
    ExprOps FsCap (lPubOfExpr ℓ Pt C encT cV) :=
  ⟨hc, ⟨rfl, rfl, trivial, (by show pureCodeCapB (.bytesLit 8 _) = true; simp [pureCodeCapB, compLitK]),
    trivial⟩, trivial, trivial, trivial, trivial, trivial⟩

private theorem fsCap_lHeader {Γ : List (Ty sSig)}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.slotAdT) (ha : ExprOps FsCap aE) :
    ExprOps FsCap (lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [lHeaderExpr, opPure, opPtEncPk, ExprOps]
  refine ⟨ha, ?_⟩; repeat' first | exact fsCap_pkLit C encT _ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fsCap_eqWireSignalHdr {Γ : List (Ty sSig)}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ ReductionDsl.wireSignalHdrT)
    (hx : ExprOps FsCap x) (hy : ExprOps FsCap y) : ExprOps FsCap (eqWireSignalHdrExpr ℓ Pt C encT x y) :=
  ⟨⟨hx, hy⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩,
    ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, fsCap_optBytesEq C encT _ _ trivial trivial⟩

private theorem fsCap_aeadKEnc : ExprOps FsCap (aeadKEncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr, opPure, opSym, opPtEncPk, ExprOps]
  repeat' first | exact fsCap_pkLit C encT _ | exact fsCap_idKeyLit C encT _ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fsCap_aeadKDec : ExprOps FsCap (aeadKDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKDecExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact fsCap_idKeyLit C encT _
    | exact fsCap_eqWireSignalHdr C encT _ _ trivial (fsCap_lHeader C encT _ trivial)
    | exact pureCap_zero8 | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fsCap_aeadREnc : ExprOps FsCap (aeadREncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadREncExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKEncExpr ℓ Pt C encT idOf) _).2 (fsCap_aeadKEnc C encT idOf)
    | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fsCap_aeadRDec : ExprOps FsCap (aeadRDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadRDecExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact (exprOps_renameM (aeadKDecExpr ℓ Pt C encT idOf) _).2 (fsCap_aeadKDec C encT idOf)
    | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fsCap_sampleIdeal {ι : Type} {T : OracleSpec ι} {I : Iface sSig T}
    (sampU : ∀ {Γ : List (Ty sSig)} (b : AtomicBaseUnif), Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty sSig)} (b : AtomicBaseUnif), CompOps FsCap (sampU (Γ := Γ) b)) :
    CompOps FsCap (sampleIdealComp ℓ Pt C encT sampU) := by
  have hSer : ExprOps FsCap (signalEncodeSerOnlyExpr ℓ Pt C encT) := by
    dsimp only [signalEncodeSerOnlyExpr, opPure, opSym, ExprOps]
    repeat' first | exact fsCap_idKeyLit C encT _ | refine ⟨?_, ?_⟩ | rfl | trivial
  dsimp only [sampleIdealComp, sampleU64Comp, saltOfSlotAdExpr, opPure, CompOps, ExprOps]
  repeat' first
    | exact hU _ | exact fsCap_lHeader C encT _ trivial
    | exact (exprOps_renameM (signalEncodeSerOnlyExpr ℓ Pt C encT) _).2 hSer
    | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem fsCap_hybOpMacro [DecidableEq Pt] (o) :
    ExprOps FsCap (hybOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · exact ⟨trivial, ⟨rfl, trivial, pureCap_bytesLit1 _, trivial⟩, rfl, trivial, pureCap_bytesLit1 _, trivial⟩
  · exact fsCap_aeadREnc C encT idOf
  · exact fsCap_aeadRDec C encT idOf
  · trivial
  · exact fsCap_eqFig8PubAd C encT _ _ trivial trivial
  · exact ⟨rfl, trivial, trivial⟩
  · exact ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, rfl, trivial, trivial⟩
  · trivial

private theorem fsCap_swOpMacro [DecidableEq Pt] (o) :
    ExprOps FsCap (swOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _)) <;>
    first
      | exact fsCap_aeadKEnc C encT idOf | exact fsCap_aeadKDec C encT idOf
      | exact fsCap_aeadREnc C encT idOf | exact fsCap_aeadRDec C encT idOf
      | exact fsCap_lHeader C encT _ trivial | exact fsCap_eqWireSignalHdr C encT _ _ trivial trivial
      | exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, fsCap_eqFig8PubAd C encT _ _ trivial trivial⟩
      | exact ⟨⟨trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, rfl, trivial, trivial⟩
      | exact ⟨rfl, trivial, trivial⟩ | exact ⟨rfl, trivial⟩ | trivial
      | (have hl : ∀ i, pureCodeCapB (.bytesLit 66 (lIds idOf i).toList) = true :=
           fun i => by simp [pureCodeCapB, compLitK, (lIds idOf i).toList_length]
         exact ⟨⟨trivial, trivial⟩, ⟨hl 1, trivial⟩, hl 0, trivial⟩)

private theorem fsCap_compilePrgZero [DecidableEq Pt] {Γ t} (c) :
    CompOps FsCap (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) (Γ := Γ) (t := t) c) :=
  compOps_compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) (fsCap_hybOpMacro C encT idOf) (fun s => by
    rcases s with (e | ⟨⟩) | (_ | _ | (_ | _))
    · exact nomatch e
    · dsimp only [prgZeroMacroBundle]; exact fsCap_sampleIdeal (ℓ := ℓ) C encT _ (fun _ => trivial)
    all_goals trivial) (fun g => nomatch g) c

private theorem fsCap_compileMulti [DecidableEq Pt] {Γ t} (c) :
    CompOps FsCap (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) (Γ := Γ) (t := t) c) :=
  compOps_compilePureComp _ (fsCap_hybOpMacro C encT idOf) (fun s => by
    rcases s with ⟨⟩ | (_ | _ | (_ | _))
    · dsimp only [multiMacroBundle]; exact fsCap_sampleIdeal (ℓ := ℓ) C encT _ (fun _ => trivial)
    all_goals trivial) (fun g => by cases g <;> trivial) c

private theorem fsCap_compileSlotSw [DecidableEq Pt] {Γ t} (c) :
    CompOps FsCap (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) (Γ := Γ) (t := t) c) :=
  compOps_compilePureComp _ (fsCap_swOpMacro C encT idOf) (fun s => by
    rcases s with ⟨⟩ | (_ | _ | (_ | _))
    · dsimp only [slotSwMacroBundle]; exact fsCap_sampleIdeal (ℓ := ℓ) C encT _ (fun _ => trivial)
    · trivial
    · trivial
    · exact ⟨trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial⟩
    · trivial) (fun g => by cases g <;> trivial) c

end FsHelpers

section MultiFsRouter

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}

local notation "Fig8Cap" => (fun o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op => fig8CodeCapOpB o = true)
local notation "Fig8OpOK" => (fun o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op => fig8UnliftedOpB o = true)
local notation "FsCap" => (fun o : (atomicFsOps ℓ Pt C encT).Op => fsCodeCapOpB o = true)

omit [SampleableType Pt] in
private theorem fig8Cap_initHybSessSt : ExprOps Fig8Cap (initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam) :=
  exprOps_liftFsExpr_cap _ (exprOps_compilePureExpr _ (fsCap_hybOpMacro C encT idOf) _)

private theorem fig8Cap_slotOtccaImpl (nf : Bool) (qSim : ℕ) (g) :
    CompOps Fig8Cap (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim g) := by
  have h1 : ExprOps Fig8Cap (.none : Expr _ [] (.opt ReductionDsl.wireSaltCtT)) := trivial
  have h2 : ExprOps Fig8Cap (.none : Expr _ [] (.opt ReductionDsl.PlainT)) := trivial
  cases g <;> exact ⟨⟨trivial, trivial⟩, (compOps_renameM _ _).2
    (compOps_liftNoQuerySlotComp_cap .none .none h1 h2 _ (fsCap_compileSlotSw C encT idOf _)),
    trivial, trivial, trivial, trivial⟩

private theorem fig8Cap_liftSlotHybStep {qTy rTy : Ty (atomicSig ℓ Pt)} (nf : Bool) (qSim : ℕ)
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) [qTy, hybSessStTy ℓ Pt]
      (.prod rTy (hybSessStTy ℓ Pt)))
    (hc : CompOps FsCap c) :
    CompOps Fig8Cap (liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim c) :=
  ⟨compOps_substQueryComp (fun s {_} e => liftBaseSamp s e)
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
      (fun s {_} e he => compOps_liftBaseSamp_cap s e he) (fig8Cap_slotOtccaImpl nf qSim)
      envSwapFst2 (fun _ v => by rcases v with _ | (_ | ⟨⟨⟩⟩) <;> trivial)
      (.snd (.var (.succ .zero))) (exprOps_snd_var (.succ .zero))
      (liftFsSlotComp c) (compOps_liftFsSlotComp_cap c hc), trivial, trivial, trivial⟩

private theorem fig8Cap_runLazyPubSess {sTy : Ty (atomicSig ℓ Pt)}
    (mkInit : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt) [] sTy)
    (trS chS csS crS dlS ijS) (hInit : CompOps Fig8Cap mkInit)
    (hTr : CompOps Fig8Cap trS) (hCh : CompOps Fig8Cap chS) (hCs : CompOps Fig8Cap csS)
    (hCr : CompOps Fig8Cap crS) (hDl : CompOps Fig8Cap dlS) (hIj : CompOps Fig8Cap ijS) (g : FSAEADTag) :
    CompOps Fig8Cap (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g) := by
  have hens : CompOps Fig8Cap (ensureSessInit ℓ Pt C Dh encPt encT lam mkInit) :=
    ⟨trivial, (compOps_renameM mkInit _).2 hInit, trivial⟩
  have hMap : ∀ {Γ} (e1 : Expr _ Γ _) (e2 : Expr _ Γ _),
      ExprOps Fig8Cap e1 → ExprOps Fig8Cap e2 → ExprOps Fig8Cap (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam e1 e2) :=
    fun _ _ h1 h2 => ⟨h1, trivial, trivial, trivial, trivial, trivial, trivial,
      exprOps_exprWk1 (exprOps_exprWk1 (exprOps_exprWk1 h2)), trivial⟩
  cases g with
  | tr => exact ⟨trivial, (compOps_renameM _ _).2 hens, ⟨⟨trivial, trivial⟩, trivial⟩,
            (compOps_renameM trS _).2 hTr, trivial, trivial, trivial⟩
  | ch => exact ⟨trivial, (compOps_renameM _ _).2 hens, ⟨⟨trivial, trivial⟩, trivial, trivial⟩,
            (compOps_renameM chS _).2 hCh, trivial, trivial, trivial⟩
  | cs => exact ⟨trivial, (compOps_renameM _ _).2 hens, (compOps_renameM csS _).2 hCs, trivial, trivial, trivial⟩
  | cr => exact ⟨trivial, (compOps_renameM _ _).2 hens, (compOps_renameM crS _).2 hCr,
            trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  | dl => exact ⟨exprOps_liftFsExpr_cap _ (fsCap_lPubOf C encT _ trivial), ⟨trivial, trivial⟩, trivial,
            (compOps_renameM _ _).2 hens, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM dlS _).2 hDl,
            trivial, hMap _ _ trivial trivial, trivial, trivial⟩
  | ij => exact ⟨exprOps_liftFsExpr_cap _ (fsCap_lPubOf C encT _ trivial), ⟨⟨trivial, trivial, trivial⟩, trivial⟩,
            trivial, (compOps_renameM _ _).2 hens, ⟨⟨trivial, trivial⟩, trivial⟩, (compOps_renameM ijS _).2 hIj,
            trivial, hMap _ _ trivial trivial, trivial, trivial⟩

private theorem fig8Cap_routerQueryMacro (stage la : Bool) (j qR : ℕ) (g) : CompOps Fig8Cap
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g) := by
  have hcsReal : CompOps Fig8Cap (realCsStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) la) :=
    compOps_liftFsCoinComp_cap _ (fsCap_compilePrgZero C encT idOf _)
  have hrealStep := fun (jP mS : ℕ) => fig8Cap_runLazyPubSess (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
    (realTrStep ℓ Pt C Dh encPt encT idOf lam jP mS) (realChStep ℓ Pt C Dh encPt encT idOf lam jP mS)
    (realCsStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) la) (realCrStep ℓ Pt C Dh encPt encT lam)
    (realDlStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jP mS la)
    (realIjStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jP mS la) ⟨trivial, fig8Cap_initHybSessSt⟩
    (compOps_liftFsCoinComp_cap _ (fsCap_compilePrgZero C encT idOf _))
    (compOps_liftFsCoinComp_cap _ (fsCap_compilePrgZero C encT idOf _)) hcsReal ⟨trivial, trivial⟩
    (compOps_liftFsCoinComp_cap _ (fsCap_compilePrgZero C encT idOf _))
    (compOps_liftFsCoinComp_cap _ (fsCap_compilePrgZero C encT idOf _)) (toFsTag g)
  have hslotStep := fun (nf : Bool) (N : ℕ) => fig8Cap_runLazyPubSess
    (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam))
    (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N)
    (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N)
    (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) (2 * qR + 4) la)
    (slotCrStep ℓ Pt C Dh encPt encT lam)
    (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N la)
    (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N la)
    ⟨trivial, fig8Cap_initHybSessSt, trivial, trivial⟩
    (fig8Cap_liftSlotHybStep nf _ _ (fsCap_compileMulti C encT idOf _))
    (fig8Cap_liftSlotHybStep nf _ _ (fsCap_compileMulti C encT idOf _))
    ⟨trivial, (compOps_renameM _ _).2 hcsReal, trivial, trivial, trivial⟩ ⟨trivial, trivial⟩
    (fig8Cap_liftSlotHybStep nf _ _ (fsCap_compileMulti C encT idOf _))
    (fig8Cap_liftSlotHybStep nf _ _ (fsCap_compileMulti C encT idOf _)) (toFsTag g)
  dsimp only [routerQueryMacro]
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, ?_, ?_⟩
  all_goals
    cases stage <;> first
      | exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hslotStep _ _),
          trivial, trivial, trivial, trivial, trivial⟩
      | exact ⟨⟨trivial, trivial⟩, trivial, (compOps_renameM _ _).2 (hrealStep _ _),
          trivial, ⟨trivial, trivial, trivial⟩, trivial⟩

private theorem redOps_compileFsMultiDFAtomic_cap (stage la : Bool) (j qep qR B0 : ℕ) (R) :
    RedOps Fig8Cap (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R) := by
  dsimp only [compileFsMultiDFAtomic]; split_ifs
  · exact redOps_substQueryRed _ _ _ _ ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
      (fun _ {_} _ he => he) (fig8Cap_routerQueryMacro stage la j qR)
      (redOps_compilePureAuxRed _ _ R (exprOps_ckaOpMacro_cap B0)
        (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial)
        fig8Cap_splitIn trivial (by dsimp only [fig8AdaptQDF, ExprOps]; trivial)
        (by dsimp only [fig8AdaptRDF, ExprOps]; trivial) trivial trivial)
  · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩

theorem redOps_compileFsMultiDFAtomic (stage la : Bool) (j qep qR B0 : ℕ) (R) :
    RedOps Fig8OpOK (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R) :=
  redOps_cap_to_unlifted (redOps_compileFsMultiDFAtomic_cap stage la j qep qR B0 R)

end MultiFsRouter

/-! ## 3. Unconditional `RedOps` (`fig8CodeCapOpB` & `fig8UnliftedOpB`) for All 7 `DeliverForge` Families -/

section DeliverForgeClamped

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

local macro "clamped_capOps_tac" : tactic =>
  `(tactic| (
    rw [v1SessionRedsHaltedClamped_eq]
    dsimp only [clampSessionCostedReductionFamily]; split_ifs
    all_goals (
      try dsimp only [clampSessionCostedReductions, clampDFRed, clampDFFsRed]
      repeat' split_ifs
      all_goals first
        | exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩
        | (rw [v1SessionRedsHaltedRaw_eq]
           dsimp only [v1SessionRedsPaper, redCKAAuthDFCasePaperAtomicProg,
             redPRNGAuthDFCasePaperAtomicProg, redCKAAuthDFPaperBucketAtomicProg,
             redFSAuthDFCasePaperMultiAtomicProg, redFSAuthDFShiftedDir2PaperMultiAtomicProg,
             redFSAuthDFShiftedPaperMultiAtomicProg, redFSAuthDFPaperMultiAtomicProg,
             redPRNGAuthDFPaperBucketHybridAtomicProg, redFSAuthDFPaperMultiBucketAtomicProg,
             dummyPrngStage2AtomicProg, dummyFsStage2AtomicProg]
           repeat' split_ifs
           all_goals first
             | exact redOps_compileSmDFAtomic_cap (Pt := Pt) _
             | exact redOps_compileCkaDFAtomic_cap (Pt := Pt) _ _
             | exact redOps_compilePrngDFAtomic_cap (Pt := Pt) _ _
             | exact redOps_compileFsMultiDFAtomic_cap (Pt := Pt) _ _ _ _ _ _ _
             | exact redOps_compileFsDFAtomic_cap (Pt := Pt) 0 _))))

theorem v1SessionRedsHaltedClamped_challSimDF_capOps : RedOps (fun o => fig8CodeCapOpB o = true)
      (v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF := by
  clamped_capOps_tac

theorem v1SessionRedsHaltedClamped_B_cka_capOps (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka tL t) := by
  clamped_capOps_tac

theorem v1SessionRedsHaltedClamped_B_prng_capOps (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng tL t) := by
  clamped_capOps_tac

theorem v1SessionRedsHaltedClamped_B_fs_capOps (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs stage la j tL t) := by
  clamped_capOps_tac

theorem v1SessionRedsHaltedClamped_B_cka_u_capOps (tL : Option ℕ) (par : Bool) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) := by
  clamped_capOps_tac

theorem v1SessionRedsHaltedClamped_B_prng_u_capOps (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u tL par t) := by
  clamped_capOps_tac

theorem v1SessionRedsHaltedClamped_B_fs_u_capOps (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u stage la j tL par t) := by
  clamped_capOps_tac

theorem v1SessionRedsHaltedClamped_challSimDF_redOps : RedOps (fun o => fig8UnliftedOpB o = true)
      (v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).challSimDF :=
  redOps_cap_to_unlifted (v1SessionRedsHaltedClamped_challSimDF_capOps C K idA idB Dh encPt encT decT lam qep q)

theorem v1SessionRedsHaltedClamped_B_cka_redOps (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka tL t) :=
  redOps_cap_to_unlifted (v1SessionRedsHaltedClamped_B_cka_capOps C K idA idB Dh encPt encT decT lam qep q tL t)

theorem v1SessionRedsHaltedClamped_B_prng_redOps (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng tL t) :=
  redOps_cap_to_unlifted (v1SessionRedsHaltedClamped_B_prng_capOps C K idA idB Dh encPt encT decT lam qep q tL t)

theorem v1SessionRedsHaltedClamped_B_fs_redOps (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs stage la j tL t) :=
  redOps_cap_to_unlifted (v1SessionRedsHaltedClamped_B_fs_capOps C K idA idB Dh encPt encT decT lam qep q stage la j tL t)

theorem v1SessionRedsHaltedClamped_B_cka_u_redOps (tL : Option ℕ) (par : Bool) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka_u tL par) :=
  redOps_cap_to_unlifted (v1SessionRedsHaltedClamped_B_cka_u_capOps C K idA idB Dh encPt encT decT lam qep q tL par)

theorem v1SessionRedsHaltedClamped_B_prng_u_redOps (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_prng_u tL par t) :=
  redOps_cap_to_unlifted (v1SessionRedsHaltedClamped_B_prng_u_capOps C K idA idB Dh encPt encT decT lam qep q tL par t)

theorem v1SessionRedsHaltedClamped_B_fs_u_redOps (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      ((v1SessionRedsHaltedClamped ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u stage la j tL par t) :=
  redOps_cap_to_unlifted (v1SessionRedsHaltedClamped_B_fs_u_capOps C K idA idB Dh encPt encT decT lam qep q stage la j tL par t)

end DeliverForgeClamped

/-! ## 4. `simFig8` and `simDeliverForge` Outer Wrapper `RedOps` Reduction -/

section SimWrappers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (lam : Pt) (qep q : ℕ)

local macro "clamped_sim_eq_tac" : tactic =>
  `(tactic| (
    rw [v1SessionRedsHaltedClamped_eq]
    by_cases hle : qep ≤ q + 4
    · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hle,
        Nat.min_eq_left hle, v1SessionRedsHaltedRaw_eq]
    · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hle),
        Nat.min_eq_right (Nat.le_of_not_ge hle)]; simp [v1SessionRedsHaltedRaw_eq]))

/-- Clamped `simFig8` equals `simFig8RedProgHalted` at `min qep (q + 4)`. -/
theorem v1SessionRedsHaltedClamped_simFig8_eq : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).simFig8 =
    Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted.simFig8RedProgHalted
      (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q := by
  clamped_sim_eq_tac

/-- Clamped `simDeliverForge` equals `simDeliverForgeRedProgHalted` at `min qep (q + 4)`. -/
theorem v1SessionRedsHaltedClamped_simDeliverForge_eq : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ
      C K idA idB Dh encPt encT decT lam qep q).simDeliverForge =
    Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted.simDeliverForgeRedProgHalted
      (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (min qep (q + 4)) q := by
  clamped_sim_eq_tac

end SimWrappers

end Computational.Proofs.WordRAM.Session.OuterDFReachWFOps

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdBase
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import HybridCosted/OTCCA/PRG costed types appear in public HybPolyCast theorems
public import Computational.Proofs.ReductionDsl.FsAtomicMacros  -- proof-setup: allow-public-import compilePureExpr/Comp/Red/TwoStageRed appear in public SharedCombinators theorems
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import PureAuxBundle/compilePureAuxComp appear in public compilePureAuxComp_castCkaC
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2  -- proof-setup: allow-public-import redFSAuthDFShiftedPaperMultiGenProg appears in public GeniusCast theorems
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import ExprOps/CompOps/RedOps appear in public SharedCombinators theorems
public import Computational.Proofs.WordRAM.Compile.CodeSizeFuel  -- proof-setup: allow-public-import Red2Ops appears in public red2Ops_elimDynRed2_of_inst
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.WordRAM.Compile.LiftOpsOn

/-!
# Shared Dynamic-ID Combinators, Substitution, HybPoly Cast, and CKA Genius Cast (`DynSpkRegimeIdsBase`)

**Not trusted.** Compact shared foundation for `DynIdsCompile` and `DynIdsFsSim` providing:
* `SharedCombinators`: `liftStaticRed{,2}`, reverse-instantiation `RedOps`/`Red2Ops`,
  `castOps{E,C,R,2R}`, and `instDyn*` across `compilePure{Expr,Comp,Red,TwoStageRed}`.
* `HybPolyCast`: polymorphic `hybOpsPoly`/`hybOpMap`/`hybDomEqPoly`/`hybCodEqPoly` and
  `castOps2R_*_poly` / `castOpsC_*_poly` identities.
* `SubstDyn`: `instDyn*` commutation across `substExpr`, `substNoQueryComp`, `substQueryComp`,
  and `substQueryRed`.
* `GeniusCast`: zero-cast `castCka{E,C,R}`, `castHooksC`, `castConfigEC`, and shared engine /
  multi-FS reduction cast proofs (0 `maxHeartbeats`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (CKAOp CKASort ckaHdrCtTy ckaHdrTy ckaSMQ ckaSMQDF)
open CryptoGames.LibsignalSession (IdentityKey)
open CryptoGames.SM.Construction (Header Mode bucketAuthCfgEC bucketModeHandleDFPaperC
  bucketParPaperAuthCfgEC fsMultiDFBucketHsTy fsMultiDFBucketModeRevealC fsMultiHsTy fsMultiVpTy
  hooksFSMultiC hooksFSMultiDFBucketPaperModeC isHonestHdrMultiDFBucketE
  redFSAuthDFPaperMultiBucketModeProg redFSAuthDFPaperMultiBucketModeProgGen
  redFSAuthDFPaperMultiProg)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cGsTy cRecTy challEC corrDoomE corrEC
  corrECPaper corrECShiftedPaper deliverEC deliverForgeEC deliverForgeECGen esTy implEC
  implECDFPaper implECDFShiftedPaperGen implECPaper implECShiftedPaperGen injectEC injectECGen
  leakDoomE modeCfgEC transmitEC vSendC vpTblTy)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops Sig
  TwoStageCostedReduction Ty Var atomicSig unifSamplers)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (fsMultiBucketAuthRevealC
  fsMultiBucketHsTy hooksFSMultiBucketAuthC isHonestHdrMultiBucketE redFSAuthMultiBucketProg)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
  (redFSAuthDFShiftedPaperMultiGenProg)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle castHandlePre
  castResume compWkTop1 compilePureComp compilePureExpr compilePureRed compilePureTwoStageRed
  mapPureCtx)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp envFst2 envId1
  exprWk1 liftEnv1 liftEnv2 liftEnvFold liftEnvFst liftEnvMk3 liftEnvPred2 substExpr
  substNoQueryComp substQueryComp substQueryRed)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (coinBranchRed)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift dynExtOps elimDynRed elimDynRed2
  instDynComp instDynComp_renameM instDynExpr instDynExpr_liftStaticE instDynExpr_renameM
  instDynRed instDynRed2 liftStaticC liftStaticE red2Ops_elimDynRed2 redOps_elimDynRed)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeIdsBase

/-! ## §1. Shared Combinators -/

section SharedCombinators

section LiftStatic
variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
  {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
  {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}

/-- Embed a static 1-stage `CostedReduction` over `O` into `dynExtOps O`. -/
@[expose, reducible] def liftStaticRed
    (R : CostedReduction O I G Cd rIn aIn aOut out) :
    CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out where
  σ := R.σ; init := liftStaticC R.init
  handle := liftStaticC R.handle; finish := liftStaticC R.finish

/-- Embed a static 2-stage `TwoStageCostedReduction` over `O` into `dynExtOps O`. -/
@[expose, reducible] def liftStaticRed2 {ch rIn2 : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction (dynExtOps O) I G Cd rIn aIn aOut ch rIn2 out where
  σ := R.σ; π := R.π; init := liftStaticC R.init; handlePre := liftStaticC R.handlePre
  chDone := liftStaticC R.chDone; resume := liftStaticC R.resume
  handlePost := liftStaticC R.handlePost; finish := liftStaticC R.finish

@[simp] theorem instDynRed_liftStaticRed (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    (R : CostedReduction O I G Cd rIn aIn aOut out) :
    instDynRed L idA idB (liftStaticRed R) = R := by
  cases R; simp [instDynRed, liftStaticRed]

private theorem instDynExpr_wkClosed (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    {Δ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (e : Expr O [] u) :
    instDynExpr L idA idB (Expr.wkClosed (Γ := Δ) (liftStaticE e)) =
      Expr.wkClosed (Γ := Δ) e := by
  change instDynExpr L idA idB (Expr.renameM _ (liftStaticE e)) = Expr.renameM _ e
  rw [instDynExpr_renameM, instDynExpr_liftStaticE]

theorem instDynRed2_guardTwoStageRed (L : PureOpLift ℓ Pt O) {ch rIn2 : Ty (atomicSig ℓ Pt)}
    (cond : Prop) [Decidable cond] (idA idB : IdentityKey)
    (R : TwoStageCostedReduction (dynExtOps O) I G Cd rIn aIn aOut ch rIn2 out)
    (dAIn : Expr O [] aIn) (dR : Expr O [] Cd.R) (dCh : Expr O [] ch) (dOut : Expr O [] out) :
    instDynRed2 L idA idB
        (guardTwoStageRed cond R (liftStaticE dAIn) (liftStaticE dR)
          (liftStaticE dCh) (liftStaticE dOut)) =
      guardTwoStageRed cond (instDynRed2 L idA idB R) dAIn dR dCh dOut := by
  unfold guardTwoStageRed; split_ifs
  · rfl
  · simp only [instDynRed2, dummyTwoStageRed, instDynComp, instDynExpr, instDynExpr_wkClosed]

private theorem exprOps_of_instDynExpr (L : PureOpLift ℓ Pt O) {P : O.Op → Prop}
    (hUnmk : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
      (a : Expr O Γ (p.dom ℓ Pt)), ExprOps P (L.mkPure p a) → ExprOps P a)
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps O) Γ t),
      ExprOps P (instDynExpr L idA idB e) → ExprOps (Sum.elim P (fun _ => True)) e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op (Sum.inl _) a, h => ⟨h.1, exprOps_of_instDynExpr L hUnmk idA idB a h.2⟩
  | _, _, .op (Sum.inr (.idKey _)) a, h =>
    ⟨trivial, exprOps_of_instDynExpr L hUnmk idA idB a (hUnmk _ _ (hUnmk _ _ h))⟩
  | _, _, .op (Sum.inr (.lIds66 _)) a, h =>
    ⟨trivial, exprOps_of_instDynExpr L hUnmk idA idB a (hUnmk _ _ h)⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
    exprOps_of_instDynExpr L hUnmk idA idB a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h =>
    ⟨exprOps_of_instDynExpr L hUnmk idA idB a h.1,
      exprOps_of_instDynExpr L hUnmk idA idB b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .foldrB _ c a b, h | _, _, .tset c a b, h =>
    ⟨exprOps_of_instDynExpr L hUnmk idA idB c h.1,
      exprOps_of_instDynExpr L hUnmk idA idB a h.2.1,
      exprOps_of_instDynExpr L hUnmk idA idB b h.2.2⟩

theorem compOps_of_instDynComp (L : PureOpLift ℓ Pt O) {P : O.Op → Prop}
    (hUnmk : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
      (a : Expr O Γ (p.dom ℓ Pt)), ExprOps P (L.mkPure p a) → ExprOps P a)
    (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps O) I Γ t),
      CompOps P (instDynComp L idA idB c) → CompOps (Sum.elim P (fun _ => True)) c
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h =>
    exprOps_of_instDynExpr L hUnmk idA idB e h
  | _, _, .bind c k, h =>
    ⟨compOps_of_instDynComp L hUnmk idA idB c h.1,
      compOps_of_instDynComp L hUnmk idA idB k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
    ⟨exprOps_of_instDynExpr L hUnmk idA idB b h.1,
      compOps_of_instDynComp L hUnmk idA idB c h.2.1,
      compOps_of_instDynComp L hUnmk idA idB d h.2.2⟩
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h
  | _, _, .anyM _ e body, h | _, _, .mapM _ e body, h =>
    ⟨exprOps_of_instDynExpr L hUnmk idA idB e h.1,
      compOps_of_instDynComp L hUnmk idA idB body h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
    ⟨exprOps_of_instDynExpr L hUnmk idA idB l h.1,
      compOps_of_instDynComp L hUnmk idA idB p h.2.1,
      exprOps_of_instDynExpr L hUnmk idA idB mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
    ⟨exprOps_of_instDynExpr L hUnmk idA idB l h.1,
      exprOps_of_instDynExpr L hUnmk idA idB z h.2.1,
      compOps_of_instDynComp L hUnmk idA idB f h.2.2⟩

theorem redOps_elimDynRed_of_inst (L : PureOpLift ℓ Pt O) {P : O.Op → Prop}
    (hPure : ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps P (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)))
    (hUnmk : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
      (a : Expr O Γ (p.dom ℓ Pt)), ExprOps P (L.mkPure p a) → ExprOps P a)
    (idA idB : IdentityKey) {R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out}
    (hInst : RedOps P (instDynRed L idA idB R)) :
    RedOps P (elimDynRed L R) :=
  redOps_elimDynRed L hPure
    ⟨compOps_of_instDynComp L hUnmk idA idB R.init hInst.1,
      compOps_of_instDynComp L hUnmk idA idB R.handle hInst.2.1,
      compOps_of_instDynComp L hUnmk idA idB R.finish hInst.2.2⟩

theorem red2Ops_elimDynRed2_of_inst (L : PureOpLift ℓ Pt O) {ch rIn2 : Ty (atomicSig ℓ Pt)}
    {P : O.Op → Prop}
    (hPure : ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps P (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)))
    (hUnmk : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
      (a : Expr O Γ (p.dom ℓ Pt)), ExprOps P (L.mkPure p a) → ExprOps P a)
    (idA idB : IdentityKey)
    {R : TwoStageCostedReduction (dynExtOps O) I G Cd rIn aIn aOut ch rIn2 out}
    (hInst : Red2Ops P (instDynRed2 L idA idB R)) :
    Red2Ops P (elimDynRed2 L R) :=
  red2Ops_elimDynRed2 L hPure
    ⟨compOps_of_instDynComp L hUnmk idA idB R.init hInst.1,
      compOps_of_instDynComp L hUnmk idA idB R.handlePre hInst.2.1,
      compOps_of_instDynComp L hUnmk idA idB R.chDone hInst.2.2.1,
      compOps_of_instDynComp L hUnmk idA idB R.resume hInst.2.2.2.1,
      compOps_of_instDynComp L hUnmk idA idB R.handlePost hInst.2.2.2.2.1,
      compOps_of_instDynComp L hUnmk idA idB R.finish hInst.2.2.2.2.2⟩

end LiftStatic

/-- Re-index a 1-variable expression along domain/codomain equalities. -/
@[expose, reducible] def castExpr1 {S : Sig} {O : Ops S} {a₁ a₂ b₁ b₂ : Ty S}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (e : Expr O [a₁] b₁) : Expr O [a₂] b₂ :=
  Eq.rec (motive := fun a _ => Expr O [a] b₂)
    (Eq.rec (motive := fun b _ => Expr O [a₁] b) e hb) ha

section CastOpsGen
variable {S : Sig} {O₁ O₂ : Ops S} (fOp : O₁.Op → O₂.Op)
  (hDom : ∀ o, O₁.dom o = O₂.dom (fOp o)) (hCod : ∀ o, O₁.cod o = O₂.cod (fOp o))

/-- Re-index an expression across `O₁, O₂ : Ops S` connected by `(fOp, hDom, hCod)`. -/
@[expose] def castOpsE : {Γ : List (Ty S)} → {t : Ty S} → Expr O₁ Γ t → Expr O₂ Γ t
  | _, _, .var v => .var v
  | _, _, .unit => .unit
  | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n
  | _, _, .add a b => .add (castOpsE a) (castOpsE b)
  | _, _, .sub a b => .sub (castOpsE a) (castOpsE b)
  | _, _, .mulK k a => .mulK k (castOpsE a)
  | _, _, .divK k a => .divK k (castOpsE a)
  | _, _, .modK k a => .modK k (castOpsE a)
  | _, _, .lt a b => .lt (castOpsE a) (castOpsE b)
  | _, _, .eqN a b => .eqN (castOpsE a) (castOpsE b)
  | _, _, .not a => .not (castOpsE a)
  | _, _, .and a b => .and (castOpsE a) (castOpsE b)
  | _, _, .ite c a b => .ite (castOpsE c) (castOpsE a) (castOpsE b)
  | _, _, .pair a b => .pair (castOpsE a) (castOpsE b)
  | _, _, .fst a => .fst (castOpsE a)
  | _, _, .snd a => .snd (castOpsE a)
  | _, _, .inl a => .inl (castOpsE a)
  | _, _, .inr a => .inr (castOpsE a)
  | _, _, .none => .none
  | _, _, .some a => .some (castOpsE a)
  | _, _, .caseOpt e n s => .caseOpt (castOpsE e) (castOpsE n) (castOpsE s)
  | _, _, .caseSum e l r => .caseSum (castOpsE e) (castOpsE l) (castOpsE r)
  | _, _, .letE e b => .letE (castOpsE e) (castOpsE b)
  | Γ, _, .op o a =>
    Eq.rec (motive := fun c _ => Expr O₂ Γ c)
      (@Expr.op S O₂ Γ (fOp o)
        (Eq.rec (motive := fun d _ => Expr O₂ Γ d) (castOpsE a) (hDom o)))
      (hCod o).symm
  | _, _, .nil => .nil
  | _, _, .cons x l => .cons (castOpsE x) (castOpsE l)
  | _, _, .len l => .len (castOpsE l)
  | _, _, .take n l => .take (castOpsE n) (castOpsE l)
  | _, _, .appendL K a b => .appendL K (castOpsE a) (castOpsE b)
  | _, _, .findB K l p => .findB K (castOpsE l) (castOpsE p)
  | _, _, .anyB K l p => .anyB K (castOpsE l) (castOpsE p)
  | _, _, .mapB K l f => .mapB K (castOpsE l) (castOpsE f)
  | _, _, .foldrB K l z f => .foldrB K (castOpsE l) (castOpsE z) (castOpsE f)
  | _, _, .tconst a => .tconst (castOpsE a)
  | _, _, .tget m i => .tget (castOpsE m) (castOpsE i)
  | _, _, .tset m i a => .tset (castOpsE m) (castOpsE i) (castOpsE a)

/-- Re-index a computation across `O₁, O₂ : Ops S` connected by `(fOp, hDom, hCod)`. -/
@[expose] def castOpsC {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O₁ I Γ t → Comp O₂ I Γ t
  | _, _, .ret e => .ret (castOpsE fOp hDom hCod e)
  | _, _, .bind c k => .bind (castOpsC c) (castOpsC k)
  | _, _, .ite b c d => .ite (castOpsE fOp hDom hCod b) (castOpsC c) (castOpsC d)
  | _, _, .caseOpt e n s => .caseOpt (castOpsE fOp hDom hCod e) (castOpsC n) (castOpsC s)
  | _, _, .caseSum e l r => .caseSum (castOpsE fOp hDom hCod e) (castOpsC l) (castOpsC r)
  | _, _, .sample s e => .sample s (castOpsE fOp hDom hCod e)
  | _, _, .query g e => .query g (castOpsE fOp hDom hCod e)
  | _, _, .iter n e body => .iter n (castOpsE fOp hDom hCod e) (castOpsC body)
  | _, _, .findM K l p => .findM K (castOpsE fOp hDom hCod l) (castOpsC p)
  | _, _, .anyM K l p => .anyM K (castOpsE fOp hDom hCod l) (castOpsC p)
  | _, _, .mapM K l f => .mapM K (castOpsE fOp hDom hCod l) (castOpsC f)
  | _, _, .consumeFirstM K l p mk =>
    .consumeFirstM K (castOpsE fOp hDom hCod l) (castOpsC p) (castOpsE fOp hDom hCod mk)
  | _, _, .foldM K l z f =>
    .foldM K (castOpsE fOp hDom hCod l) (castOpsE fOp hDom hCod z) (castOpsC f)

/-- Re-index a 1-stage `CostedReduction` across `(fOp, hDom, hCod)`. -/
@[expose, reducible] def castOpsR {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O₁ I G Cd rIn aIn aOut out) :
    CostedReduction O₂ I G Cd rIn aIn aOut out where
  σ := R.σ; init := castOpsC fOp hDom hCod R.init
  handle := castOpsC fOp hDom hCod R.handle; finish := castOpsC fOp hDom hCod R.finish

/-- Re-index a 2-stage `TwoStageCostedReduction` across `(fOp, hDom, hCod)`. -/
@[expose, reducible] def castOps2R {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O₁ I G Cd rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction O₂ I G Cd rIn aIn aOut ch rIn2 out where
  σ := R.σ; π := R.π; init := castOpsC fOp hDom hCod R.init
  handlePre := castOpsC fOp hDom hCod R.handlePre; chDone := castOpsC fOp hDom hCod R.chDone
  resume := castOpsC fOp hDom hCod R.resume; handlePost := castOpsC fOp hDom hCod R.handlePost
  finish := castOpsC fOp hDom hCod R.finish

end CastOpsGen

private theorem compilePureExpr_eqRec {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (B : PureMacroBundle O₁ O₂ I₁ I₂) {Γ : List (Ty S₁)} {t₁ t₂ : Ty S₁}
    (ht : t₁ = t₂) (e : Expr O₁ Γ t₁) :
    compilePureExpr B (Eq.rec (motive := fun d _ => Expr O₁ Γ d) e ht) =
      Eq.rec (motive := fun d _ => Expr O₂ (mapPureCtx B.baseTy Γ) d)
        (compilePureExpr B e) (congrArg (mapTy B.baseTy) ht) := by
  subst ht; rfl

private theorem letE_wkTop1_castExpr1 {S₂ : Sig} {O₂ : Ops S₂} {Γ : List (Ty S₂)}
    {d₁ d₂ c₁ c₂ : Ty S₂} (hd : d₁ = d₂) (hc : c₁ = c₂)
    (x₁ : Expr O₂ Γ d₁) (x₂ : Expr O₂ Γ d₂)
    (hx : Eq.rec (motive := fun d _ => Expr O₂ Γ d) x₁ hd = x₂)
    (m₁ : Expr O₂ [d₁] c₁) (m₂ : Expr O₂ [d₂] c₂)
    (hm : castExpr1 hd hc m₁ = m₂) (hc' : c₂ = c₁) :
    Expr.letE x₁ (Expr.wkTop1 m₁) =
      Eq.rec (motive := fun c _ => Expr O₂ Γ c) (Expr.letE x₂ (Expr.wkTop1 m₂)) hc' := by
  subst hd; subst hc; subst hx; subst hm; rfl

section CompilePureInst
variable {S₁ : Sig} {ℓ : ℕ} {Pt : Type}
  {O₁ O₁' : Ops S₁} (fOp : O₁.Op → O₁'.Op)
  (hDom : ∀ o, O₁.dom o = O₁'.dom (fOp o)) (hCod : ∀ o, O₁.cod o = O₁'.cod (fOp o))
  {O₂ : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O₂) (idA idB : IdentityKey)
  {ι : Type} {T : OracleSpec.{0, 0} ι}
  {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
  (baseTy : S₁.Base → Ty (atomicSig ℓ Pt))
  (toDen : (b : S₁.Base) → S₁.den b → (baseTy b).denote)
  (opM₁ : (o : O₁.Op) →
    Expr (dynExtOps O₂) [mapTy baseTy (O₁.dom o)] (mapTy baseTy (O₁.cod o)))
  (opM₂ : (o : O₁'.Op) →
    Expr O₂ [mapTy baseTy (O₁'.dom o)] (mapTy baseTy (O₁'.cod o)))
  (sampM₁ : (s : I₁.smp.Samp) →
    Comp (dynExtOps O₂) I₂ [mapTy baseTy (I₁.smp.sDom s)] (mapTy baseTy (I₁.smp.sTy s)))
  (sampM₂ : (s : I₁.smp.Samp) →
    Comp O₂ I₂ [mapTy baseTy (I₁.smp.sDom s)] (mapTy baseTy (I₁.smp.sTy s)))
  (queryM₁ : (g : I₁.Tag) →
    Comp (dynExtOps O₂) I₂ [mapTy baseTy (I₁.dom g)] (mapTy baseTy (I₁.cod g)))
  (queryM₂ : (g : I₁.Tag) →
    Comp O₂ I₂ [mapTy baseTy (I₁.dom g)] (mapTy baseTy (I₁.cod g)))
  (hOp : ∀ o, castExpr1 (congrArg (mapTy baseTy) (hDom o)) (congrArg (mapTy baseTy) (hCod o))
    (instDynExpr L idA idB (opM₁ o)) = opM₂ (fOp o))

include hOp in
theorem instDynExpr_compilePureExpr :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      instDynExpr L idA idB (compilePureExpr ⟨baseTy, toDen, opM₁, sampM₁, queryM₁⟩ e) =
        compilePureExpr ⟨baseTy, toDen, opM₂, sampM₂, queryM₂⟩ (castOpsE fOp hDom hCod e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _
  | _, _, .none | _, _, .nil => rfl
  | Γ, _, .op o a => by
    have iha := instDynExpr_compilePureExpr a
    dsimp only [castOpsE, compilePureExpr, instDynExpr]
    have hw : instDynExpr L idA idB (Expr.wkTop1 (Γ := mapPureCtx baseTy Γ) (opM₁ o)) =
        Expr.wkTop1 (Γ := mapPureCtx baseTy Γ) (instDynExpr L idA idB (opM₁ o)) :=
      instDynExpr_renameM L idA idB _ (opM₁ o)
    rw [hw, compilePureExpr_eqRec ⟨baseTy, toDen, opM₂, sampM₂, queryM₂⟩ (Γ := Γ) (hCod o).symm]
    exact letE_wkTop1_castExpr1 (congrArg (mapTy baseTy) (hDom o))
      (congrArg (mapTy baseTy) (hCod o)) _ _
      (by rw [iha, compilePureExpr_eqRec ⟨baseTy, toDen, opM₂, sampM₂, queryM₂⟩
        (Γ := Γ) (hDom o)]) _ _ (hOp o) _
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
    simp only [castOpsE, compilePureExpr, instDynExpr, instDynExpr_compilePureExpr a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
    simp only [castOpsE, compilePureExpr, instDynExpr,
      instDynExpr_compilePureExpr a, instDynExpr_compilePureExpr b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .foldrB _ c a b
  | _, _, .tset c a b => by
    simp only [castOpsE, compilePureExpr, instDynExpr,
      instDynExpr_compilePureExpr c, instDynExpr_compilePureExpr a,
      instDynExpr_compilePureExpr b]

include hOp in
theorem instDynComp_compilePureComp
    (hSamp : ∀ s, instDynComp L idA idB (sampM₁ s) = sampM₂ s)
    (hQuery : ∀ g, instDynComp L idA idB (queryM₁ g) = queryM₂ g)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    instDynComp L idA idB (compilePureComp ⟨baseTy, toDen, opM₁, sampM₁, queryM₁⟩ c) =
      compilePureComp ⟨baseTy, toDen, opM₂, sampM₂, queryM₂⟩ (castOpsC fOp hDom hCod c) := by
  have hE := fun {Γ' t'} (e : Expr O₁ Γ' t') =>
    instDynExpr_compilePureExpr fOp hDom hCod L idA idB baseTy toDen opM₁ opM₂
      sampM₁ sampM₂ queryM₁ queryM₂ hOp e
  induction c with
  | ret _ => simp only [castOpsC, compilePureComp, instDynComp, hE]
  | bind _ _ ih₁ ih₂ => simp only [castOpsC, compilePureComp, instDynComp, ih₁, ih₂]
  | sample _ _ =>
    simp only [castOpsC, compilePureComp, instDynComp, compWkTop1, instDynComp_renameM, hE, hSamp]
  | query _ _ =>
    simp only [castOpsC, compilePureComp, instDynComp, compWkTop1, instDynComp_renameM, hE, hQuery]
  | _ => simp only [castOpsC, compilePureComp, instDynComp, *]

include hOp in
theorem instDynRed_compilePureRed {κ : Type} {G : OracleSpec.{0, 0} κ}
    {C₁ : GameCodec S₁ G} (C₂ : GameCodec (atomicSig ℓ Pt) G)
    (hSamp : ∀ s, instDynComp L idA idB (sampM₁ s) = sampM₂ s)
    (hQuery : ∀ g, instDynComp L idA idB (queryM₁ g) = queryM₂ g)
    {rIn₁ : Ty S₁} (R : CostedReduction O₁ I₁ G C₁ rIn₁ .unit .bool .bool)
    (hQ : mapTy baseTy C₁.Q = C₂.Q) (hR : mapTy baseTy C₁.R = C₂.R) :
    instDynRed L idA idB (compilePureRed C₂ ⟨baseTy, toDen, opM₁, sampM₁, queryM₁⟩ R hQ hR) =
      compilePureRed C₂ ⟨baseTy, toDen, opM₂, sampM₂, queryM₂⟩
        (castOpsR fOp hDom hCod R) hQ hR := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, cc₂⟩; dsimp only at hQ hR; subst hQ; subst hR
  dsimp only [instDynRed, compilePureRed, castHandle, castOpsR]
  congr 1 <;> exact instDynComp_compilePureComp fOp hDom hCod L idA idB baseTy toDen opM₁ opM₂
    sampM₁ sampM₂ queryM₁ queryM₂ hOp hSamp hQuery _

include hOp in
theorem instDynRed2_compilePureTwoStageRed {κ : Type} {G : OracleSpec.{0, 0} κ}
    {C₁ : GameCodec S₁ G} (C₂ : GameCodec (atomicSig ℓ Pt) G)
    (hSamp : ∀ s, instDynComp L idA idB (sampM₁ s) = sampM₂ s)
    (hQuery : ∀ g, instDynComp L idA idB (queryM₁ g) = queryM₂ g)
    {rIn₁ : Ty S₁} (R : TwoStageCostedReduction O₁ I₁ G C₁ rIn₁ .unit .bool .unit .unit .bool)
    (hQ : mapTy baseTy C₁.Q = C₂.Q) (hR : mapTy baseTy C₁.R = C₂.R) :
    instDynRed2 L idA idB
        (compilePureTwoStageRed C₂ ⟨baseTy, toDen, opM₁, sampM₁, queryM₁⟩ R hQ hR) =
      compilePureTwoStageRed C₂ ⟨baseTy, toDen, opM₂, sampM₂, queryM₂⟩
        (castOps2R fOp hDom hCod R) hQ hR := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, cc₂⟩; dsimp only at hQ hR; subst hQ; subst hR
  dsimp only [instDynRed2, compilePureTwoStageRed, castHandle, castHandlePre, castResume, castOps2R]
  congr 1 <;> exact instDynComp_compilePureComp fOp hDom hCod L idA idB baseTy toDen opM₁ opM₂
    sampM₁ sampM₂ queryM₁ queryM₂ hOp hSamp hQuery _

end CompilePureInst

end SharedCombinators

/-! ## §2. Polymorphic `HybPoly` Ops & Router Casts -/

section HybPolyCast

@[expose, reducible] def hybOpsPoly {CK MK AD M Ct : Type}
    [DecidableEq AD] [DecidableEq M] [DecidableEq Ct]
    (ae : CryptoGames.AEADScheme MK (ℕ × AD) M Ct)
    (G : ℕ → PRGScheme CK (CK × MK)) :=
  Ops.sum
    (CryptoGames.PRG.Costed.prgOps
      (S := CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M Ct)
      (.prod .nat (.base .ss)) (.prod (.base .ss) (.base .rs))
      (fun pw => (G pw.1).gen pw.2) 1)
    (CryptoGames.OTCCA.Costed.otccaOps
      (S := CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M Ct)
      (.base .rs) (.prod .nat (.base .ad)) (.base .ad) (.base .msg) (.base .ct)
      ae 1 .unit (fun _ => ()))

@[expose, reducible] def hybOpMap :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) →
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) :=
  fun x => x

variable {CK MK AD M Ct : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq Ct]
  (ae₁ ae₂ : CryptoGames.AEADScheme MK (ℕ × AD) M Ct) (G : ℕ → PRGScheme CK (CK × MK))

theorem hybDomEqPoly
    (o : Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) :
    (hybOpsPoly ae₁ G).dom o = (hybOpsPoly ae₂ G).dom (hybOpMap o) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _) <;> exact Eq.refl _

theorem hybCodEqPoly
    (o : Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) :
    (hybOpsPoly ae₁ G).cod o = (hybOpsPoly ae₂ G).cod (hybOpMap o) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _) <;> exact Eq.refl _

variable [SampleableType MK] [SampleableType CK]

local notation "FSigP" => CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M Ct
local notation "HybE" => castOpsE (O₁ := hybOpsPoly ae₁ G) (O₂ := hybOpsPoly ae₂ G)
  hybOpMap (hybDomEqPoly ae₁ ae₂ G) (hybCodEqPoly ae₁ ae₂ G)
local notation "HybC" => castOpsC (O₁ := hybOpsPoly ae₁ G) (O₂ := hybOpsPoly ae₂ G)
  hybOpMap (hybDomEqPoly ae₁ ae₂ G) (hybCodEqPoly ae₁ ae₂ G)
local notation "Hyb2R" => castOps2R (O₁ := hybOpsPoly ae₁ G) (O₂ := hybOpsPoly ae₂ G)
  hybOpMap (hybDomEqPoly ae₁ ae₂ G) (hybCodEqPoly ae₁ ae₂ G)
local notation "fsSt" => CryptoGames.FSAEAD.Thm5.Costed.stTy
local notation "fsBt" => CryptoGames.FSAEAD.Costed.bt

private theorem castOpsE_renameM_op {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (o : O.Op) {d₁ c₁ : Ty S}
    (hd : d₁ = O.dom o) (hc : c₁ = O.cod o) (a : Expr O Γ d₁) :
    (Eq.rec (motive := fun c _ => Expr O Γ c)
      (@Expr.op S O Γ o (Eq.rec (motive := fun d _ => Expr O Γ d) a hd)) hc.symm).renameM ξ =
    Eq.rec (motive := fun c _ => Expr O Δ c)
      (@Expr.op S O Δ o (Eq.rec (motive := fun d _ => Expr O Δ d) (a.renameM ξ) hd)) hc.symm := by
  cases hd; cases hc; rfl

private theorem castOpsE_renameM {S : Sig} {O₁ O₂ : Ops S} (fOp : O₁.Op → O₂.Op)
    (hDom : ∀ o, O₁.dom o = O₂.dom (fOp o)) (hCod : ∀ o, O₁.cod o = O₂.cod (fOp o))
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∀ {t : Ty S} (e : Expr O₁ Γ t),
      castOpsE fOp hDom hCod (e.renameM ξ) = (castOpsE fOp hDom hCod e).renameM ξ
  | _, .var _ | _, .unit | _, .bool _ | _, .nat _ | _, .none | _, .nil => rfl
  | _, .op o a => by
      dsimp only [Expr.renameM, castOpsE]
      rw [castOpsE_renameM fOp hDom hCod ξ a, castOpsE_renameM_op (hd := hDom o) (hc := hCod o)]
  | _, .mulK _ a | _, .divK _ a | _, .modK _ a | _, .not a | _, .fst a | _, .snd a
  | _, .inl a | _, .inr a | _, .some a | _, .len a | _, .tconst a => by
      dsimp only [Expr.renameM, castOpsE]; rw [castOpsE_renameM fOp hDom hCod ξ a]
  | _, .add a b | _, .sub a b | _, .lt a b | _, .eqN a b | _, .and a b | _, .pair a b
  | _, .cons a b | _, .take a b | _, .appendL _ a b | _, .tget a b => by
      dsimp only [Expr.renameM, castOpsE]
      rw [castOpsE_renameM fOp hDom hCod ξ a, castOpsE_renameM fOp hDom hCod ξ b]
  | _, .letE a b | _, .findB _ a b | _, .anyB _ a b | _, .mapB _ a b => by
      dsimp only [Expr.renameM, castOpsE]
      rw [castOpsE_renameM fOp hDom hCod ξ a, castOpsE_renameM fOp hDom hCod (ReductionDsl.liftRen ξ) b]
  | _, .ite c a b | _, .tset c a b => by
      dsimp only [Expr.renameM, castOpsE]
      rw [castOpsE_renameM fOp hDom hCod ξ c, castOpsE_renameM fOp hDom hCod ξ a,
        castOpsE_renameM fOp hDom hCod ξ b]
  | _, .caseOpt c a b => by
      dsimp only [Expr.renameM, castOpsE]
      rw [castOpsE_renameM fOp hDom hCod ξ c, castOpsE_renameM fOp hDom hCod ξ a,
        castOpsE_renameM fOp hDom hCod (ReductionDsl.liftRen ξ) b]
  | _, .caseSum c a b => by
      dsimp only [Expr.renameM, castOpsE]
      rw [castOpsE_renameM fOp hDom hCod ξ c, castOpsE_renameM fOp hDom hCod (ReductionDsl.liftRen ξ) a,
        castOpsE_renameM fOp hDom hCod (ReductionDsl.liftRen ξ) b]
  | _, .foldrB _ c a b => by
      dsimp only [Expr.renameM, castOpsE]
      rw [castOpsE_renameM fOp hDom hCod ξ c, castOpsE_renameM fOp hDom hCod ξ a,
        castOpsE_renameM fOp hDom hCod (ReductionDsl.liftRen (ReductionDsl.liftRen ξ)) b]

private theorem castOpsE_exprWk1 {S : Sig} {O₁ O₂ : Ops S} (fOp : O₁.Op → O₂.Op)
    (hDom : ∀ o, O₁.dom o = O₂.dom (fOp o)) (hCod : ∀ o, O₁.cod o = O₂.cod (fOp o))
    {Γ : List (Ty S)} {a t : Ty S} (e : Expr O₁ Γ t) :
    castOpsE fOp hDom hCod (exprWk1 (a := a) e) = exprWk1 (a := a) (castOpsE fOp hDom hCod e) :=
  castOpsE_renameM fOp hDom hCod (fun _ v => .succ v) e

private theorem mkTwoStageRed_eq {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out σ π : Ty S}
    {i₁ i₂ : Comp O I [rIn] (.prod aIn σ)}
    {p₁ p₂ : Comp O I [σ, Cd.Q] (.sum (.prod Cd.R σ) (.prod ch (.prod π σ)))}
    {cd₁ cd₂ : Comp O I [σ, aOut] ch}
    {r₁ r₂ : Comp O I [σ, π, rIn2] (.prod Cd.R σ)}
    {po₁ po₂ : Comp O I [σ, Cd.Q] (.prod Cd.R σ)}
    {f₁ f₂ : Comp O I [σ, aOut, rIn2] out}
    (hi : i₁ = i₂) (hp : p₁ = p₂) (hcd : cd₁ = cd₂) (hr : r₁ = r₂) (hpo : po₁ = po₂) (hf : f₁ = f₂) :
    (TwoStageCostedReduction.mk (S := S) (O := O) (I := I) (G := G) (C := Cd)
      (rIn := rIn) (aIn := aIn) (aOut := aOut) (ch := ch) (rIn2 := rIn2) (out := out)
      σ π i₁ p₁ cd₁ r₁ po₁ f₁) =
    TwoStageCostedReduction.mk σ π i₂ p₂ cd₂ r₂ po₂ f₂ := by
  subst hi hp hcd hr hpo hf; rfl

omit [SampleableType MK] [SampleableType CK] in
private def OptFnCastEq {ι : Type} {T : OracleSpec ι} {I : Iface FSigP T} {t₁ t₂ : Ty FSigP}
    (f₁ : Option (∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ t₁ → Comp (hybOpsPoly ae₁ G) I Δ t₂))
    (f₂ : Option (∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ t₁ → Comp (hybOpsPoly ae₂ G) I Δ t₂)) : Prop :=
  match f₁, f₂ with
  | none, none => True
  | some g₁, some g₂ => ∀ {Δ} e, HybC (g₁ (Δ := Δ) e) = g₂ (HybE e)
  | _, _ => False

private theorem castOpsC_genUpToC_poly {ι : Type} {T : OracleSpec ι} {I₀ : Iface FSigP T} {Γ}
    (maxSkip jPos : ℕ) (nE : Expr (hybOpsPoly ae₁ G) Γ .nat) (sE : Expr (hybOpsPoly ae₁ G) Γ fsSt) :
    HybC (CryptoGames.FSAEAD.Thm5.Costed.genUpToC (I₀ := I₀) ae₁ G 1 1 maxSkip jPos nE sE) =
      CryptoGames.FSAEAD.Thm5.Costed.genUpToC (I₀ := I₀) ae₂ G 1 1 maxSkip jPos (HybE nE) (HybE sE) :=
  Eq.refl _

omit [SampleableType MK] [SampleableType CK] in
private theorem castOpsC_encIdxBody_poly {ι : Type} {T : OracleSpec ι} {I : Iface FSigP T} {Γ}
    (mSlot : ℕ)
    (s₁ : ∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ (.prod .nat (fsBt .ad)) → Comp (hybOpsPoly ae₁ G) I Δ (fsBt .ct))
    (s₂ : ∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ (.prod .nat (fsBt .ad)) → Comp (hybOpsPoly ae₂ G) I Δ (fsBt .ct))
    (hs : ∀ {Δ} e, HybC (s₁ (Δ := Δ) e) = s₂ (HybE e))
    (enc₁ : Option (∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .msg)) →
      Comp (hybOpsPoly ae₁ G) I Δ (fsBt .ct)))
    (enc₂ : Option (∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .msg)) →
      Comp (hybOpsPoly ae₂ G) I Δ (fsBt .ct)))
    (hEnc : OptFnCastEq ae₁ ae₂ G enc₁ enc₂) :
    HybC (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Γ) ae₁ G 1 1 mSlot s₁ enc₁) =
      CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Γ) ae₂ G 1 1 mSlot s₂ enc₂ := by
  cases enc₁ with
  | none =>
      cases enc₂ with
      | none =>
          dsimp only [CryptoGames.FSAEAD.Thm5.Costed.encIdxBody, castOpsC]
          simp only [hs]; exact Eq.refl _
      | some _ => exact False.elim hEnc
  | some f₁ =>
      cases enc₂ with
      | none => exact False.elim hEnc
      | some f₂ =>
          dsimp only [OptFnCastEq] at hEnc
          dsimp only [CryptoGames.FSAEAD.Thm5.Costed.encIdxBody, castOpsC]
          erw [hs, hEnc]; exact Eq.refl _

omit [SampleableType MK] [SampleableType CK] in
private theorem castOpsC_decIdxBody_poly {ι : Type} {T : OracleSpec ι} {I : Iface FSigP T} {Γ}
    (mSlot : ℕ)
    (dec₁ : Option (∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .ct)) →
      Comp (hybOpsPoly ae₁ G) I Δ (.opt (fsBt .msg))))
    (dec₂ : Option (∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .ct)) →
      Comp (hybOpsPoly ae₂ G) I Δ (.opt (fsBt .msg))))
    (hDec : OptFnCastEq ae₁ ae₂ G dec₁ dec₂) :
    HybC (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I) (Γ := Γ) ae₁ G 1 1 mSlot dec₁) =
      CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I) (Γ := Γ) ae₂ G 1 1 mSlot dec₂ := by
  cases dec₁ with
  | none =>
      cases dec₂ with
      | none => exact Eq.refl _
      | some _ => exact False.elim hDec
  | some f₁ =>
      cases dec₂ with
      | none => exact False.elim hDec
      | some f₂ =>
          dsimp only [OptFnCastEq] at hDec
          dsimp only [CryptoGames.FSAEAD.Thm5.Costed.decIdxBody, castOpsC]
          erw [hDec]; exact Eq.refl _

private theorem castOpsC_transmitBody_poly {ι : Type} {T : OracleSpec ι} {I₀ : Iface FSigP T} {Γ}
    (maxSkip jPos mSlot : ℕ)
    (s₁ : ∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ (.prod .nat (fsBt .ad)) →
      Comp (hybOpsPoly ae₁ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (fsBt .ct))
    (s₂ : ∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ (.prod .nat (fsBt .ad)) →
      Comp (hybOpsPoly ae₂ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (fsBt .ct))
    (hs : ∀ {Δ} e, HybC (s₁ (Δ := Δ) e) = s₂ (HybE e))
    (enc₁ : Option (∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .msg)) →
      Comp (hybOpsPoly ae₁ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (fsBt .ct)))
    (enc₂ : Option (∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .msg)) →
      Comp (hybOpsPoly ae₂ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (fsBt .ct)))
    (hEnc : OptFnCastEq ae₁ ae₂ G enc₁ enc₂) :
    HybC (CryptoGames.FSAEAD.Thm5.Costed.transmitBody (I₀ := I₀) (Γ := Γ) ae₁ G 1 1 maxSkip jPos mSlot s₁ enc₁) =
      CryptoGames.FSAEAD.Thm5.Costed.transmitBody (I₀ := I₀) (Γ := Γ) ae₂ G 1 1 maxSkip jPos mSlot s₂ enc₂ := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.transmitBody, CryptoGames.FSAEAD.Thm5.Costed.callC, castOpsC]
  erw [castOpsC_genUpToC_poly, castOpsC_encIdxBody_poly ae₁ ae₂ G mSlot s₁ s₂ hs enc₁ enc₂ hEnc]; exact Eq.refl _

private theorem castOpsC_challengeBody_poly {ι : Type} {T : OracleSpec ι} {I₀ : Iface FSigP T} {Γ}
    (maxSkip jPos mSlot : ℕ)
    (s₁ : ∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ (.prod .nat (fsBt .ad)) →
      Comp (hybOpsPoly ae₁ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (fsBt .ct))
    (s₂ : ∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ (.prod .nat (fsBt .ad)) →
      Comp (hybOpsPoly ae₂ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (fsBt .ct))
    (hs : ∀ {Δ} e, HybC (s₁ (Δ := Δ) e) = s₂ (HybE e))
    (enc₁ : Option (∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .msg)) →
      Comp (hybOpsPoly ae₁ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (fsBt .ct)))
    (enc₂ : Option (∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .msg)) →
      Comp (hybOpsPoly ae₂ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (fsBt .ct)))
    (hEnc : OptFnCastEq ae₁ ae₂ G enc₁ enc₂) :
    HybC (CryptoGames.FSAEAD.Thm5.Costed.challengeBody (I₀ := I₀) (Γ := Γ) ae₁ G 1 1 maxSkip jPos mSlot s₁ enc₁) =
      CryptoGames.FSAEAD.Thm5.Costed.challengeBody (I₀ := I₀) (Γ := Γ) ae₂ G 1 1 maxSkip jPos mSlot s₂ enc₂ := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.challengeBody, CryptoGames.FSAEAD.Thm5.Costed.callC, castOpsC]
  erw [castOpsC_genUpToC_poly, castOpsC_encIdxBody_poly ae₁ ae₂ G mSlot s₁ s₂ hs enc₁ enc₂ hEnc]; exact Eq.refl _

private theorem castOpsC_receiveBody_poly {ι : Type} {T : OracleSpec ι} {I₀ : Iface FSigP T} {Γ}
    (maxSkip jPos mSlot : ℕ) (la : Bool)
    (dec₁ : Option (∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .ct)) →
      Comp (hybOpsPoly ae₁ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.opt (fsBt .msg))))
    (dec₂ : Option (∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .ct)) →
      Comp (hybOpsPoly ae₂ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.opt (fsBt .msg))))
    (hDec : OptFnCastEq ae₁ ae₂ G dec₁ dec₂) :
    HybC (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Γ) ae₁ G 1 1 maxSkip jPos mSlot la dec₁) =
      CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Γ) ae₂ G 1 1 maxSkip jPos mSlot la dec₂ := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.receiveBody, CryptoGames.FSAEAD.Thm5.Costed.callC, castOpsC]
  erw [castOpsC_genUpToC_poly, castOpsC_decIdxBody_poly ae₁ ae₂ G mSlot dec₁ dec₂ hDec,
    castOpsC_decIdxBody_poly ae₁ ae₂ G mSlot dec₁ dec₂ hDec]; exact Eq.refl _

private theorem castOpsC_deliverBody_poly {ι : Type} {T : OracleSpec ι} {I₀ : Iface FSigP T} {Γ}
    (maxSkip qSim jPos mSlot : ℕ) (la : Bool)
    (dec₁ : Option (∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .ct)) →
      Comp (hybOpsPoly ae₁ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.opt (fsBt .msg))))
    (dec₂ : Option (∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .ct)) →
      Comp (hybOpsPoly ae₂ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.opt (fsBt .msg))))
    (hDec : OptFnCastEq ae₁ ae₂ G dec₁ dec₂) :
    HybC (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := I₀) (Γ := Γ) ae₁ G 1 1 maxSkip qSim jPos mSlot la dec₁) =
      CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := I₀) (Γ := Γ) ae₂ G 1 1 maxSkip qSim jPos mSlot la dec₂ := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.deliverBody, CryptoGames.FSAEAD.Thm5.Costed.callC, castOpsC]
  erw [castOpsC_receiveBody_poly ae₁ ae₂ G maxSkip jPos mSlot la dec₁ dec₂ hDec]; exact Eq.refl _

private theorem castOpsC_injectBody_poly {ι : Type} {T : OracleSpec ι} {I₀ : Iface FSigP T} {Γ}
    (maxSkip qSim jPos mSlot : ℕ) (la : Bool)
    (dec₁ : Option (∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .ct)) →
      Comp (hybOpsPoly ae₁ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.opt (fsBt .msg))))
    (dec₂ : Option (∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .ct)) →
      Comp (hybOpsPoly ae₂ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.opt (fsBt .msg))))
    (hDec : OptFnCastEq ae₁ ae₂ G dec₁ dec₂) :
    HybC (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := I₀) (Γ := Γ) ae₁ G 1 1 maxSkip qSim jPos mSlot la dec₁) =
      CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := I₀) (Γ := Γ) ae₂ G 1 1 maxSkip qSim jPos mSlot la dec₂ := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.injectBody, CryptoGames.FSAEAD.Thm5.Costed.callC, castOpsC]
  erw [castOpsC_receiveBody_poly ae₁ ae₂ G maxSkip jPos mSlot la dec₁ dec₂ hDec]; exact Eq.refl _

private theorem castOpsC_corruptSenderBody_poly {ι : Type} {T : OracleSpec ι} {I₀ : Iface FSigP T} {Γ}
    (qSim : ℕ) (la : Bool) :
    HybC (CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody (I₀ := I₀) (Γ := Γ) ae₁ G 1 1 qSim la) =
      CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody (I₀ := I₀) (Γ := Γ) ae₂ G 1 1 qSim la :=
  Eq.refl _

private theorem castOpsC_hybResumeC_poly {ι : Type} {T : OracleSpec ι} {I₀ : Iface FSigP T}
    (maxSkip qSim : ℕ) (la : Bool) :
    HybC (CryptoGames.FSAEAD.Thm5.Costed.hybResumeC (I₀ := I₀) ae₁ G 1 1 maxSkip qSim la) =
      CryptoGames.FSAEAD.Thm5.Costed.hybResumeC (I₀ := I₀) ae₂ G 1 1 maxSkip qSim la :=
  Eq.refl _

private theorem castOpsC_hybHandlePreC_poly {ι : Type} {T : OracleSpec ι} {I₀ : Iface FSigP T}
    (maxSkip qSim jPos mSlot : ℕ) (la : Bool)
    (s₁ : ∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ (.prod .nat (fsBt .ad)) →
      Comp (hybOpsPoly ae₁ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (fsBt .ct))
    (s₂ : ∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ (.prod .nat (fsBt .ad)) →
      Comp (hybOpsPoly ae₂ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (fsBt .ct))
    (hs : ∀ {Δ} e, HybC (s₁ (Δ := Δ) e) = s₂ (HybE e))
    (enc₁ : Option (∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .msg)) →
      Comp (hybOpsPoly ae₁ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (fsBt .ct)))
    (enc₂ : Option (∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .msg)) →
      Comp (hybOpsPoly ae₂ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (fsBt .ct)))
    (hEnc : OptFnCastEq ae₁ ae₂ G enc₁ enc₂)
    (dec₁ : Option (∀ {Δ}, Expr (hybOpsPoly ae₁ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .ct)) →
      Comp (hybOpsPoly ae₁ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.opt (fsBt .msg))))
    (dec₂ : Option (∀ {Δ}, Expr (hybOpsPoly ae₂ G) Δ (.prod (.prod .nat (fsBt .ad)) (fsBt .ct)) →
      Comp (hybOpsPoly ae₂ G) (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.opt (fsBt .msg))))
    (hDec : OptFnCastEq ae₁ ae₂ G dec₁ dec₂) :
    HybC (CryptoGames.FSAEAD.Thm5.Costed.hybHandlePreC (I₀ := I₀) ae₁ G 1 1 maxSkip qSim jPos mSlot la s₁ enc₁ dec₁) =
      CryptoGames.FSAEAD.Thm5.Costed.hybHandlePreC (I₀ := I₀) ae₂ G 1 1 maxSkip qSim jPos mSlot la s₂ enc₂ dec₂ := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybHandlePreC, CryptoGames.FSAEAD.Thm5.Costed.callC, castOpsC]
  erw [castOpsC_transmitBody_poly ae₁ ae₂ G maxSkip jPos mSlot s₁ s₂ hs enc₁ enc₂ hEnc,
    castOpsC_challengeBody_poly ae₁ ae₂ G maxSkip jPos mSlot s₁ s₂ hs enc₁ enc₂ hEnc,
    castOpsC_corruptSenderBody_poly ae₁ ae₂ G qSim la,
    castOpsC_deliverBody_poly ae₁ ae₂ G maxSkip qSim jPos mSlot la dec₁ dec₂ hDec,
    castOpsC_injectBody_poly ae₁ ae₂ G maxSkip qSim jPos mSlot la dec₁ dec₂ hDec]
  exact Eq.refl _

theorem castOpsC_realCsSrc_poly {ι : Type} {T : OracleSpec ι} {I₀ : Iface FSigP T}
    (qSim : ℕ) (la : Bool) :
    HybC (Comp.bind (Γ := [.unit, fsSt]) (.ret (.var (.succ .zero)))
        (CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody (I₀ := I₀) ae₁ G 1 1 qSim la)) =
      Comp.bind (.ret (.var (.succ .zero)))
        (CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody (I₀ := I₀) ae₂ G 1 1 qSim la) := by
  dsimp only [castOpsC]; rw [castOpsC_corruptSenderBody_poly]; exact Eq.refl _

theorem castOpsC_realDlSrc_poly {ι : Type} {T : OracleSpec ι} {I₀ : Iface FSigP T}
    (maxSkip qSim jPos mSlot : ℕ) (la : Bool) :
    HybC (Comp.bind (Γ := [.prod (fsBt .ad) (.prod .nat (fsBt .ct)), fsSt])
        (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := I₀) ae₁ G 1 1
          maxSkip qSim jPos mSlot la (some (fun _ => .ret .none)))) =
      Comp.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := I₀) ae₂ G 1 1
          maxSkip qSim jPos mSlot la (some (fun _ => .ret .none))) := by
  dsimp only [castOpsC]
  rw [castOpsC_deliverBody_poly ae₁ ae₂ G maxSkip qSim jPos mSlot la
    (some (fun _ => .ret .none)) (some (fun _ => .ret .none)) (fun _ => Eq.refl _)]
  exact Eq.refl _

theorem castOpsC_realIjSrc_poly {ι : Type} {T : OracleSpec ι} {I₀ : Iface FSigP T}
    (maxSkip qSim jPos mSlot : ℕ) (la : Bool) :
    HybC (Comp.bind (Γ := [.prod (fsBt .ad) (.prod .nat (fsBt .ct)), fsSt])
        (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := I₀) ae₁ G 1 1
          maxSkip qSim jPos mSlot la (some (fun _ => .ret .none)))) =
      Comp.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := I₀) ae₂ G 1 1
          maxSkip qSim jPos mSlot la (some (fun _ => .ret .none))) := by
  dsimp only [castOpsC]
  rw [castOpsC_injectBody_poly ae₁ ae₂ G maxSkip qSim jPos mSlot la
    (some (fun _ => .ret .none)) (some (fun _ => .ret .none)) (fun _ => Eq.refl _)]
  exact Eq.refl _

variable (ideal : ℕ × AD → ProbComp Ct)

theorem castOps2R_prgRedZeroProg_poly (qR maxSkip j : ℕ) :
    Hyb2R (CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg ae₁ G 1 1 ideal 1 qR maxSkip j) =
      CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg ae₂ G 1 1 ideal 1 qR maxSkip j :=
  mkTwoStageRed_eq (Eq.refl _)
    (castOpsC_hybHandlePreC_poly ae₁ ae₂ G maxSkip qR (j / 2) 0 _ _ _ (fun _ => Eq.refl _) none none trivial none none trivial)
    (Eq.refl _) (castOpsC_hybResumeC_poly ae₁ ae₂ G maxSkip qR _) (Eq.refl _) (Eq.refl _)

theorem castOps2R_prgRedAuthProg_poly (qR maxSkip j : ℕ) :
    Hyb2R (CryptoGames.FSAEAD.Thm5.Costed.prgRedAuthProg ae₁ G 1 1 ideal 1 qR maxSkip j) =
      CryptoGames.FSAEAD.Thm5.Costed.prgRedAuthProg ae₂ G 1 1 ideal 1 qR maxSkip j :=
  mkTwoStageRed_eq (Eq.refl _)
    (castOpsC_hybHandlePreC_poly ae₁ ae₂ G maxSkip qR (j / 2) 0 _ _ _ (fun _ => Eq.refl _) none none trivial none none trivial)
    (Eq.refl _) (castOpsC_hybResumeC_poly ae₁ ae₂ G maxSkip qR _) (Eq.refl _) (Eq.refl _)

theorem castOps2R_multiRedProg_poly (qR maxSkip N : ℕ) (la : Bool) :
    Hyb2R (CryptoGames.FSAEAD.Thm5.Costed.multiRedProg ae₁ G 1 1 ideal 1 qR maxSkip N la) =
      CryptoGames.FSAEAD.Thm5.Costed.multiRedProg ae₂ G 1 1 ideal 1 qR maxSkip N la :=
  mkTwoStageRed_eq (Eq.refl _)
    (castOpsC_hybHandlePreC_poly ae₁ ae₂ G maxSkip qR N N la _ _ (fun _ => Eq.refl _)
      (some _) (some _) (fun _ => Eq.refl _) (some _) (some _) (fun _ => Eq.refl _))
    (Eq.refl _) (castOpsC_hybResumeC_poly ae₁ ae₂ G maxSkip qR la) (Eq.refl _) (Eq.refl _)

theorem castOps2R_multiRedAuthProg_poly (qR maxSkip N : ℕ) (la : Bool) :
    Hyb2R (CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg ae₁ G 1 1 ideal 1 qR maxSkip N la) =
      CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg ae₂ G 1 1 ideal 1 qR maxSkip N la :=
  mkTwoStageRed_eq (Eq.refl _)
    (castOpsC_hybHandlePreC_poly ae₁ ae₂ G maxSkip qR N N la _ _ (fun _ => Eq.refl _)
      (some _) (some _) (fun _ => Eq.refl _) (some _) (some _) (fun _ => Eq.refl _))
    (Eq.refl _) (castOpsC_hybResumeC_poly ae₁ ae₂ G maxSkip qR la) (Eq.refl _) (Eq.refl _)

theorem castOpsC_realTrSrc_poly (maxSkip jPos mSlot : ℕ) :
    let I₀ := Iface.withSamp (CryptoGames.PRG.Costed.prgIface FSigP)
      (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (fsBt .ad)) (fsBt .ct) ideal 1)
    let s₁ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
      Comp.sample (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) (Sum.inl (Sum.inr ())) a
    let s₂ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
      Comp.sample (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) (Sum.inl (Sum.inr ())) a
    HybC (Comp.bind (Γ := [.prod (fsBt .ad) (fsBt .msg), fsSt])
        (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.transmitBody ae₁ G 1 1
          maxSkip jPos mSlot s₁ (some (fun x => s₁ (.fst x))))) =
      Comp.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.transmitBody ae₂ G 1 1
          maxSkip jPos mSlot s₂ (some (fun x => s₂ (.fst x)))) := by
  intro I₀ s₁ s₂; dsimp only [castOpsC]
  erw [castOpsC_transmitBody_poly ae₁ ae₂ G maxSkip jPos mSlot s₁ s₂ (fun _ => Eq.refl _)
    (some (fun x => s₁ (.fst x))) (some (fun x => s₂ (.fst x))) (fun _ => Eq.refl _)]; exact Eq.refl _

theorem castOpsC_realChSrc_poly (maxSkip jPos mSlot : ℕ) :
    let I₀ := Iface.withSamp (CryptoGames.PRG.Costed.prgIface FSigP)
      (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (fsBt .ad)) (fsBt .ct) ideal 1)
    let s₁ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
      Comp.sample (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) (Sum.inl (Sum.inr ())) a
    let s₂ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
      Comp.sample (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) (Sum.inl (Sum.inr ())) a
    HybC (Comp.bind (Γ := [.prod (fsBt .ad) (.prod (fsBt .msg) (fsBt .msg)), fsSt])
        (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.challengeBody ae₁ G 1 1
          maxSkip jPos mSlot s₁ (some (fun x => s₁ (.fst x))))) =
      Comp.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.challengeBody ae₂ G 1 1
          maxSkip jPos mSlot s₂ (some (fun x => s₂ (.fst x)))) := by
  intro I₀ s₁ s₂; dsimp only [castOpsC]
  erw [castOpsC_challengeBody_poly ae₁ ae₂ G maxSkip jPos mSlot s₁ s₂ (fun _ => Eq.refl _)
    (some (fun x => s₁ (.fst x))) (some (fun x => s₂ (.fst x))) (fun _ => Eq.refl _)]; exact Eq.refl _

theorem castOpsC_slotTrSrc_poly (maxSkip N : ℕ) :
    let I₀ := CryptoGames.OTCCA.Costed.otccaIface (S := FSigP)
      (.prod .nat (fsBt .ad)) (fsBt .msg) (fsBt .ct) ideal 1
    let s₁ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
      Comp.sample (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) (Sum.inl ()) a
    let s₂ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
      Comp.sample (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) (Sum.inl ()) a
    let e₁ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun iam =>
      .bind (Comp.query (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
        (.caseOpt (.var .zero) (s₁ (.fst (exprWk1 iam))) (.ret (.var .zero)))
    let e₂ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun iam =>
      .bind (Comp.query (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
        (.caseOpt (.var .zero) (s₂ (.fst (exprWk1 iam))) (.ret (.var .zero)))
    HybC (Comp.bind (Γ := [.prod (fsBt .ad) (fsBt .msg), fsSt])
        (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.transmitBody ae₁ G 1 1 maxSkip N N s₁ (some e₁))) =
      Comp.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.transmitBody ae₂ G 1 1 maxSkip N N s₂ (some e₂)) := by
  intro I₀ s₁ s₂ e₁ e₂; dsimp only [castOpsC]
  erw [castOpsC_transmitBody_poly ae₁ ae₂ G maxSkip N N s₁ s₂ (fun _ => Eq.refl _)
    (some e₁) (some e₂) (fun e => by
      dsimp only [e₁, e₂, s₁, s₂, castOpsC, castOpsE]
      exact congrArg (Comp.bind _) (congrArg (fun x => Comp.caseOpt _ (Comp.sample _ (Expr.fst x)) _)
        (castOpsE_exprWk1 (O₁ := hybOpsPoly ae₁ G) (O₂ := hybOpsPoly ae₂ G)
          hybOpMap (hybDomEqPoly ae₁ ae₂ G) (hybCodEqPoly ae₁ ae₂ G) e)))]
  exact Eq.refl _

theorem castOpsC_slotChSrc_poly (maxSkip N : ℕ) :
    let I₀ := CryptoGames.OTCCA.Costed.otccaIface (S := FSigP)
      (.prod .nat (fsBt .ad)) (fsBt .msg) (fsBt .ct) ideal 1
    let s₁ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
      Comp.sample (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) (Sum.inl ()) a
    let s₂ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun a =>
      Comp.sample (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) (Sum.inl ()) a
    let e₁ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun iam =>
      .bind (Comp.query (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
        (.caseOpt (.var .zero) (s₁ (.fst (exprWk1 iam))) (.ret (.var .zero)))
    let e₂ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun iam =>
      .bind (Comp.query (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
        (.caseOpt (.var .zero) (s₂ (.fst (exprWk1 iam))) (.ret (.var .zero)))
    HybC (Comp.bind (Γ := [.prod (fsBt .ad) (.prod (fsBt .msg) (fsBt .msg)), fsSt])
        (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.challengeBody ae₁ G 1 1 maxSkip N N s₁ (some e₁))) =
      Comp.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.challengeBody ae₂ G 1 1 maxSkip N N s₂ (some e₂)) := by
  intro I₀ s₁ s₂ e₁ e₂; dsimp only [castOpsC]
  erw [castOpsC_challengeBody_poly ae₁ ae₂ G maxSkip N N s₁ s₂ (fun _ => Eq.refl _)
    (some e₁) (some e₂) (fun e => by
      dsimp only [e₁, e₂, s₁, s₂, castOpsC, castOpsE]
      exact congrArg (Comp.bind _) (congrArg (fun x => Comp.caseOpt _ (Comp.sample _ (Expr.fst x)) _)
        (castOpsE_exprWk1 (O₁ := hybOpsPoly ae₁ G) (O₂ := hybOpsPoly ae₂ G)
          hybOpMap (hybDomEqPoly ae₁ ae₂ G) (hybCodEqPoly ae₁ ae₂ G) e)))]
  exact Eq.refl _

theorem castOpsC_slotDlSrc_poly (maxSkip qSim N : ℕ) (la : Bool) :
    let I₀ := CryptoGames.OTCCA.Costed.otccaIface (S := FSigP)
      (.prod .nat (fsBt .ad)) (fsBt .msg) (fsBt .ct) ideal 1
    let d₁ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun iae =>
      Comp.query (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) CryptoGames.OTCCA.Costed.OtccaTag.dec iae
    let d₂ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun iae =>
      Comp.query (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) CryptoGames.OTCCA.Costed.OtccaTag.dec iae
    HybC (Comp.bind (Γ := [.prod (fsBt .ad) (.prod .nat (fsBt .ct)), fsSt])
        (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.deliverBody ae₁ G 1 1 maxSkip qSim N N la (some d₁))) =
      Comp.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.deliverBody ae₂ G 1 1 maxSkip qSim N N la (some d₂)) := by
  intro I₀ d₁ d₂; dsimp only [castOpsC]
  rw [castOpsC_deliverBody_poly ae₁ ae₂ G maxSkip qSim N N la (some d₁) (some d₂) (fun _ => Eq.refl _)]
  exact Eq.refl _

theorem castOpsC_slotIjSrc_poly (maxSkip qSim N : ℕ) (la : Bool) :
    let I₀ := CryptoGames.OTCCA.Costed.otccaIface (S := FSigP)
      (.prod .nat (fsBt .ad)) (fsBt .msg) (fsBt .ct) ideal 1
    let d₁ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun iae =>
      Comp.query (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) CryptoGames.OTCCA.Costed.OtccaTag.dec iae
    let d₂ : ∀ {Δ}, Expr _ Δ _ → Comp _ _ Δ _ := fun iae =>
      Comp.query (I := I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort
        (fun _ => 1))) CryptoGames.OTCCA.Costed.OtccaTag.dec iae
    HybC (Comp.bind (Γ := [.prod (fsBt .ad) (.prod .nat (fsBt .ct)), fsSt])
        (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.injectBody ae₁ G 1 1 maxSkip qSim N N la (some d₁))) =
      Comp.bind (.ret (.pair (.var .zero) (.var (.succ .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.injectBody ae₂ G 1 1 maxSkip qSim N N la (some d₂)) := by
  intro I₀ d₁ d₂; dsimp only [castOpsC]
  rw [castOpsC_injectBody_poly ae₁ ae₂ G maxSkip qSim N N la (some d₁) (some d₂) (fun _ => Eq.refl _)]
  exact Eq.refl _

end HybPolyCast

/-! ## §3. Dynamic-ID Commutation Across Query Substitution (`SubstDyn`) -/

section SubstDyn

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)

private theorem instDynComp_queries {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (instDynComp L idA idB c).queries w ws = c.queries w ws := by
  induction c <;> simp only [instDynComp, Comp.queries, *]

private theorem instDynExpr_exprWk1 (idA idB : IdentityKey)
    {a t : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr (dynExtOps O) Γ t) :
    instDynExpr L idA idB (exprWk1 (a := a) e) = exprWk1 (instDynExpr L idA idB e) :=
  instDynExpr_renameM L idA idB _ e

section LiftEnvs
variable (idA idB : IdentityKey) {Γ Δ : List (Ty (atomicSig ℓ Pt))}
  {envExt : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
  {env : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
  (henv : ∀ ⦃u⦄ (v : Var Γ u), instDynExpr L idA idB (envExt v) = env v)
include henv

private theorem instDynExpr_liftEnv1 {a : Ty (atomicSig ℓ Pt)} :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), instDynExpr L idA idB (liftEnv1 envExt v) = liftEnv1 env v
  | _, .zero => rfl
  | _, .succ w => by simp only [liftEnv1, instDynExpr_exprWk1, henv w]

private theorem instDynExpr_liftEnv2 {a b : Ty (atomicSig ℓ Pt)} :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), instDynExpr L idA idB (liftEnv2 envExt v) = liftEnv2 env v
  | _, .zero | _, .succ .zero => rfl
  | _, .succ (.succ w) => by simp only [liftEnv2, instDynExpr_exprWk1, henv w]

private theorem instDynExpr_liftEnvFst {a rStTy : Ty (atomicSig ℓ Pt)} :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u),
      instDynExpr L idA idB (liftEnvFst (rStTy := rStTy) envExt v) = liftEnvFst env v
  | _, .zero => rfl
  | _, .succ w => by simp only [liftEnvFst, instDynExpr_exprWk1, henv w]

private theorem instDynExpr_liftEnvFold {a b rStTy : Ty (atomicSig ℓ Pt)} :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u),
      instDynExpr L idA idB (liftEnvFold (rStTy := rStTy) envExt v) = liftEnvFold env v
  | _, .zero | _, .succ .zero => rfl
  | _, .succ (.succ w) => by simp only [liftEnvFold, instDynExpr_exprWk1, henv w]

private theorem instDynExpr_liftEnvPred2 {a x : Ty (atomicSig ℓ Pt)} :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u),
      instDynExpr L idA idB (liftEnvPred2 (x := x) envExt v) = liftEnvPred2 env v
  | _, .zero => rfl
  | _, .succ w => by simp only [liftEnvPred2, instDynExpr_exprWk1, henv w]

private theorem instDynExpr_liftEnvMk3 {a y x : Ty (atomicSig ℓ Pt)} :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u),
      instDynExpr L idA idB (liftEnvMk3 (y := y) (x := x) envExt v) = liftEnvMk3 env v
  | _, .zero => rfl
  | _, .succ w => by simp only [liftEnvMk3, instDynExpr_exprWk1, henv w]
end LiftEnvs

section SubstComm
variable (hSubstPure : ∀ {Γ' Δ'} (env' : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u) (p : AtomicPureOp)
    (x : Expr O Γ' (p.dom ℓ Pt)),
    substExpr env' (L.mkPure p x) = L.mkPure p (substExpr env' x))
include hSubstPure

private theorem instDynExpr_substExpr (idA idB : IdentityKey) {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {envExt : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u} {env : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), instDynExpr L idA idB (envExt v) = env v)
    {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t) :
    instDynExpr L idA idB (substExpr envExt e) = substExpr env (instDynExpr L idA idB e) := by
  induction e generalizing Δ with
  | var v => exact henv v
  | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 => simp only [substExpr, instDynExpr, ih1 henv, ih2 henv]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => simp only [substExpr, instDynExpr, ih henv]
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    simp only [substExpr, instDynExpr, ih1 henv, ih2 henv, ih3 henv]
  | caseOpt _ _ _ ih1 ih2 ih3 =>
    simp only [substExpr, instDynExpr, ih1 henv, ih2 henv,
      ih3 (instDynExpr_liftEnv1 L idA idB henv)]
  | caseSum _ _ _ ih1 ih2 ih3 =>
    simp only [substExpr, instDynExpr, ih1 henv,
      ih2 (instDynExpr_liftEnv1 L idA idB henv), ih3 (instDynExpr_liftEnv1 L idA idB henv)]
  | letE _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
    simp only [substExpr, instDynExpr, ih1 henv, ih2 (instDynExpr_liftEnv1 L idA idB henv)]
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
    simp only [substExpr, instDynExpr, ih1 henv, ih2 henv,
      ih3 (instDynExpr_liftEnv2 L idA idB henv)]
  | op o a iha =>
    rcases o with o | (_ | _)
    · simp only [substExpr, instDynExpr, iha henv]
    · dsimp only [substExpr, instDynExpr]; rw [hSubstPure, hSubstPure, iha henv]
    · dsimp only [substExpr, instDynExpr]; rw [hSubstPure, iha henv]

private theorem instDynComp_substNoQueryComp
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁}
    {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂} (idA idB : IdentityKey)
    (mapSampExt : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (dynExtOps O) Δ (I₁.smp.sDom s) → Comp (dynExtOps O) I₂ Δ (I₁.smp.sTy s))
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))}
      (e : Expr (dynExtOps O) Δ (I₁.smp.sDom s)),
      instDynComp L idA idB (mapSampExt s e) = mapSamp s (instDynExpr L idA idB e))
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {envExt : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u} {env : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), instDynExpr L idA idB (envExt v) = env v)
    (c : Comp (dynExtOps O) I₁ Γ t) (hc0 : c.queries (fun _ => 1) (fun _ => 0) = 0) :
    instDynComp L idA idB (substNoQueryComp mapSampExt envExt c hc0) =
      substNoQueryComp mapSamp env (instDynComp L idA idB c)
        (by rw [instDynComp_queries]; exact hc0) := by
  have hSE := fun {Γ' Δ'} {e1 : ∀ ⦃u⦄, Var Γ' u → Expr (dynExtOps O) Δ' u}
      {e2 : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u}
      (he : ∀ ⦃u⦄ (v : Var Γ' u), instDynExpr L idA idB (e1 v) = e2 v)
      {u} (e : Expr (dynExtOps O) Γ' u) => instDynExpr_substExpr L hSubstPure idA idB he e
  induction c generalizing Δ with
  | ret e => simp only [substNoQueryComp, instDynComp, hSE henv e]
  | bind _ _ ihc ihk =>
    simp only [substNoQueryComp, instDynComp, ihc henv, ihk (instDynExpr_liftEnv1 L idA idB henv)]
  | ite b _ _ ihc ihd => simp only [substNoQueryComp, instDynComp, hSE henv b, ihc henv, ihd henv]
  | caseOpt e _ _ ihn ihs =>
    simp only [substNoQueryComp, instDynComp, hSE henv e, ihn henv,
      ihs (instDynExpr_liftEnv1 L idA idB henv)]
  | caseSum e _ _ ihl ihr =>
    simp only [substNoQueryComp, instDynComp, hSE henv e,
      ihl (instDynExpr_liftEnv1 L idA idB henv), ihr (instDynExpr_liftEnv1 L idA idB henv)]
  | sample _ e => simp only [substNoQueryComp, instDynComp, hSamp, hSE henv e]
  | query _ _ => exfalso; simp [Comp.queries] at hc0
  | iter n e _ ihb | findM n e _ ihb | anyM n e _ ihb =>
    cases n with
    | zero => simp only [substNoQueryComp, instDynComp, hSE henv e]; rfl
    | succ _ =>
      simp only [substNoQueryComp, instDynComp, hSE henv e,
        ihb (instDynExpr_liftEnv1 L idA idB henv)]
  | foldM K l z _ ihf =>
    cases K with
    | zero => simp only [substNoQueryComp, instDynComp, hSE henv l, hSE henv z]; rfl
    | succ _ =>
      simp only [substNoQueryComp, instDynComp, hSE henv l, hSE henv z,
        ihf (instDynExpr_liftEnv2 L idA idB henv)]
  | mapM K l _ ihf =>
    cases K with
    | zero => rfl
    | succ _ =>
      simp only [substNoQueryComp, instDynComp, hSE henv l,
        ihf (instDynExpr_liftEnv1 L idA idB henv)]
  | consumeFirstM K l _ mk ihp =>
    cases K with
    | zero => rfl
    | succ _ =>
      simp only [substNoQueryComp, instDynComp, hSE henv l,
        ihp (instDynExpr_liftEnv1 L idA idB henv), hSE (instDynExpr_liftEnv1 L idA idB henv) mk]

theorem instDynComp_substQueryComp
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁}
    {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    {rStTy : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (mapSampExt : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (dynExtOps O) Δ (I₁.smp.sDom s) → Comp (dynExtOps O) I₂ Δ (I₁.smp.sTy s))
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImplExt : (g : I₁.Tag) →
      Comp (dynExtOps O) I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))}
      (e : Expr (dynExtOps O) Δ (I₁.smp.sDom s)),
      instDynComp L idA idB (mapSampExt s e) = mapSamp s (instDynExpr L idA idB e))
    (hQ : ∀ g : I₁.Tag, instDynComp L idA idB (qImplExt g) = qImpl g)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {envExt : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u} {env : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), instDynExpr L idA idB (envExt v) = env v)
    {rExprExt : Expr (dynExtOps O) Δ rStTy} {rExpr : Expr O Δ rStTy}
    (hr : instDynExpr L idA idB rExprExt = rExpr) (c : Comp (dynExtOps O) I₁ Γ t) :
    instDynComp L idA idB (substQueryComp mapSampExt qImplExt envExt rExprExt c) =
      substQueryComp mapSamp qImpl env rExpr (instDynComp L idA idB c) := by
  have hSE := fun {Γ' Δ'} {e1 : ∀ ⦃u⦄, Var Γ' u → Expr (dynExtOps O) Δ' u}
      {e2 : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u}
      (he : ∀ ⦃u⦄ (v : Var Γ' u), instDynExpr L idA idB (e1 v) = e2 v)
      {u} (e : Expr (dynExtOps O) Γ' u) => instDynExpr_substExpr L hSubstPure idA idB he e
  induction c generalizing Δ with
  | ret e => simp only [substQueryComp, instDynComp, instDynExpr, hSE henv e, hr]
  | bind _ _ ihc ihk =>
    simp only [substQueryComp, instDynComp, instDynExpr, ihc henv hr,
      ihk (instDynExpr_liftEnvFst L idA idB henv) rfl]
  | ite b _ _ ihc ihd =>
    simp only [substQueryComp, instDynComp, hSE henv b, ihc henv hr, ihd henv hr]
  | caseOpt e _ _ ihn ihs =>
    simp only [substQueryComp, instDynComp, hSE henv e, ihn henv hr,
      ihs (instDynExpr_liftEnv1 L idA idB henv) (by rw [instDynExpr_exprWk1, hr])]
  | caseSum e _ _ ihl ihr =>
    simp only [substQueryComp, instDynComp, hSE henv e,
      ihl (instDynExpr_liftEnv1 L idA idB henv) (by rw [instDynExpr_exprWk1, hr]),
      ihr (instDynExpr_liftEnv1 L idA idB henv) (by rw [instDynExpr_exprWk1, hr])]
  | sample _ e =>
    simp only [substQueryComp, instDynComp, instDynExpr, hSamp, hSE henv e,
      instDynExpr_exprWk1, hr]
  | query g e =>
    simp only [substQueryComp, callBinaryComp, instDynComp, instDynExpr, hSE henv e, hr,
      instDynComp_renameM, hQ g]
  | iter _ e _ ihb =>
    simp only [substQueryComp, instDynComp, instDynExpr, hSE henv e, hr,
      ihb (instDynExpr_liftEnvFst L idA idB henv) rfl]
  | foldM _ l z _ ihf =>
    simp only [substQueryComp, instDynComp, instDynExpr, hSE henv l, hSE henv z, hr,
      ihf (instDynExpr_liftEnvFold L idA idB henv) rfl]
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    cases K with
    | zero => simp only [substQueryComp, instDynComp, instDynExpr, hr]
    | succ K =>
      dsimp only [instDynComp, substQueryComp]; split_ifs with h1 h2 h2
      · simp only [instDynComp, instDynExpr, instDynExpr_exprWk1, hr]
        exact congrArg (fun x => Comp.bind x _)
          (instDynComp_substNoQueryComp L hSubstPure idA idB mapSampExt mapSamp hSamp henv _ h1)
      · exact False.elim (h2 ((instDynComp_queries L idA idB _ _ _).trans h1))
      · exact False.elim (h1 ((instDynComp_queries L idA idB _ _ _).symm.trans h2))
      · simp only [instDynComp, instDynExpr, hSE henv l, hr,
          ihp (instDynExpr_liftEnvPred2 L idA idB henv) rfl]
  | consumeFirstM K l p mk ihp =>
    cases K with
    | zero => simp only [substQueryComp, instDynComp, instDynExpr, hr]
    | succ K =>
      dsimp only [instDynComp, substQueryComp]; split_ifs
      · simp only [instDynComp, instDynExpr, instDynExpr_exprWk1, hr]
        exact congrArg (fun x => Comp.bind x _)
          (instDynComp_substNoQueryComp L hSubstPure idA idB mapSampExt mapSamp hSamp henv
            (.consumeFirstM (K + 1) l p mk) ‹_›)
      · exact False.elim
          (‹¬ _› ((instDynComp_queries L idA idB (.consumeFirstM (K + 1) l p mk) _ _).trans ‹_›))
      · exact False.elim
          (‹¬ _› ((instDynComp_queries L idA idB (.consumeFirstM (K + 1) l p mk) _ _).symm.trans
            ‹_›))
      · simp only [instDynComp, instDynExpr, hSE henv l, hr,
          ihp (instDynExpr_liftEnvPred2 L idA idB henv) rfl,
          hSE (instDynExpr_liftEnvMk3 L idA idB henv) mk]

theorem instDynRed_substQueryRed
    {ι₁ ι₂ κ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁}
    {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out rStTy : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (rInitExt : Expr (dynExtOps O) [rIn] rStTy) (rInit : Expr O [rIn] rStTy)
    (hrInit : instDynExpr L idA idB rInitExt = rInit)
    (mapSampExt : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (dynExtOps O) Δ (I₁.smp.sDom s) → Comp (dynExtOps O) I₂ Δ (I₁.smp.sTy s))
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImplExt : (g : I₁.Tag) →
      Comp (dynExtOps O) I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))}
      (e : Expr (dynExtOps O) Δ (I₁.smp.sDom s)),
      instDynComp L idA idB (mapSampExt s e) = mapSamp s (instDynExpr L idA idB e))
    (hQ : ∀ g : I₁.Tag, instDynComp L idA idB (qImplExt g) = qImpl g)
    (R : CostedReduction (dynExtOps O) I₁ G Cd rIn aIn aOut out) :
    instDynRed L idA idB (substQueryRed rInitExt mapSampExt qImplExt R) =
      substQueryRed rInit mapSamp qImpl (instDynRed L idA idB R) := by
  have henv1 : ∀ ⦃u⦄ (v : Var [rIn] u), instDynExpr L idA idB (envId1 v) = envId1 v := by
    intro _ v; cases v with | zero => rfl | succ z => exact nomatch z
  have henv2 : ∀ {b : Ty (atomicSig ℓ Pt)} ⦃u⦄ (v : Var [R.σ, b] u),
      instDynExpr L idA idB (envFst2 (r := rStTy) v) = envFst2 v := by
    intro _ _ v; cases v with
    | zero => rfl | succ w => cases w with | zero => rfl | succ z => exact nomatch z
  dsimp only [substQueryRed, instDynRed]
  congr 1 <;> simp only [instDynComp, instDynExpr,
    instDynComp_substQueryComp L hSubstPure idA idB mapSampExt mapSamp qImplExt qImpl hSamp hQ
      henv1 hrInit,
    instDynComp_substQueryComp L hSubstPure idA idB mapSampExt mapSamp qImplExt qImpl hSamp hQ
      henv2 rfl]
end SubstComm

end SubstDyn

/-! ## §4. Zero-Cast `castCka{E,C,R}` & Shared Engine/Multi-FS Casts (`GeniusCast`) -/

section GeniusCast

variable {KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀ : Type}
  {ckaIA : KC → Γ₀} {ckaIB : KC → Γ₀}
  {ckaS : Γ₀ → CCoins → Γ₀ × T₀ × I₀} {ckaR : Γ₀ → T₀ → Γ₀ × I₀}
  {pI : KR → RSt} {pU : RSt → I₀ → RSt × K₀}
  {eqT : T₀ → T₀ → Bool} {eqI : I₀ → I₀ → Bool}
  {eqM : M₀ → M₀ → Bool} {eqE : E₀ → E₀ → Bool}
  {lam₀ : I₀} {dE : E₀}

local notation "SCKA" => CryptoGames.CKA.ckaSig KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
local notation "OCKA(" fsIS ", " fsIR ", " fsS ", " fsR ")" =>
  CryptoGames.CKA.ckaOps ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE

@[expose] def castCkaE
    {fsIS₁ fsIS₂ : K₀ → SS} {fsIR₁ fsIR₂ : K₀ → RS}
    {fsS₁ fsS₂ : SS → Header T₀ → M₀ → SS × E₀}
    {fsR₁ fsR₂ : RS → Header T₀ → E₀ → Option (RS × ℕ × M₀)} :
    {Γ : List (Ty SCKA)} → {t : Ty SCKA} →
      Expr OCKA(fsIS₁, fsIR₁, fsS₁, fsR₁) Γ t → Expr OCKA(fsIS₂, fsIR₂, fsS₂, fsR₂) Γ t
  | _, _, .var v => .var v
  | _, _, .unit => .unit
  | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n
  | _, _, .add a b => .add (castCkaE a) (castCkaE b)
  | _, _, .sub a b => .sub (castCkaE a) (castCkaE b)
  | _, _, .mulK k a => .mulK k (castCkaE a)
  | _, _, .divK k a => .divK k (castCkaE a)
  | _, _, .modK k a => .modK k (castCkaE a)
  | _, _, .lt a b => .lt (castCkaE a) (castCkaE b)
  | _, _, .eqN a b => .eqN (castCkaE a) (castCkaE b)
  | _, _, .not a => .not (castCkaE a)
  | _, _, .and a b => .and (castCkaE a) (castCkaE b)
  | _, _, .ite c a b => .ite (castCkaE c) (castCkaE a) (castCkaE b)
  | _, _, .pair a b => .pair (castCkaE a) (castCkaE b)
  | _, _, .fst a => .fst (castCkaE a)
  | _, _, .snd a => .snd (castCkaE a)
  | _, _, .inl a => .inl (castCkaE a)
  | _, _, .inr a => .inr (castCkaE a)
  | _, _, .none => .none
  | _, _, .some a => .some (castCkaE a)
  | _, _, .caseOpt e n s => .caseOpt (castCkaE e) (castCkaE n) (castCkaE s)
  | _, _, .caseSum e l r => .caseSum (castCkaE e) (castCkaE l) (castCkaE r)
  | _, _, .letE e b => .letE (castCkaE e) (castCkaE b)
  | _, _, .op o a =>
    @Expr.op _ OCKA(fsIS₂, fsIR₂, fsS₂, fsR₂) _ o
      (castCkaE (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂) a)
  | _, _, .nil => .nil
  | _, _, .cons x l => .cons (castCkaE x) (castCkaE l)
  | _, _, .len l => .len (castCkaE l)
  | _, _, .take n l => .take (castCkaE n) (castCkaE l)
  | _, _, .appendL K a b => .appendL K (castCkaE a) (castCkaE b)
  | _, _, .findB K l p => .findB K (castCkaE l) (castCkaE p)
  | _, _, .anyB K l p => .anyB K (castCkaE l) (castCkaE p)
  | _, _, .mapB K l f => .mapB K (castCkaE l) (castCkaE f)
  | _, _, .foldrB K l z f => .foldrB K (castCkaE l) (castCkaE z) (castCkaE f)
  | _, _, .tconst a => .tconst (castCkaE a)
  | _, _, .tget m i => .tget (castCkaE m) (castCkaE i)
  | _, _, .tset m i a => .tset (castCkaE m) (castCkaE i) (castCkaE a)

@[expose] def castCkaC
    {fsIS₁ fsIS₂ : K₀ → SS} {fsIR₁ fsIR₂ : K₀ → RS}
    {fsS₁ fsS₂ : SS → Header T₀ → M₀ → SS × E₀}
    {fsR₁ fsR₂ : RS → Header T₀ → E₀ → Option (RS × ℕ × M₀)}
    {ι : Type} {T : OracleSpec ι} {I : Iface SCKA T} :
    {Γ : List (Ty SCKA)} → {t : Ty SCKA} →
      Comp OCKA(fsIS₁, fsIR₁, fsS₁, fsR₁) I Γ t → Comp OCKA(fsIS₂, fsIR₂, fsS₂, fsR₂) I Γ t
  | _, _, .ret e => .ret (castCkaE e)
  | _, _, .bind c k => .bind (castCkaC c) (castCkaC k)
  | _, _, .ite b c d => .ite (castCkaE b) (castCkaC c) (castCkaC d)
  | _, _, .caseOpt e n s => .caseOpt (castCkaE e) (castCkaC n) (castCkaC s)
  | _, _, .caseSum e l r => .caseSum (castCkaE e) (castCkaC l) (castCkaC r)
  | _, _, .sample s e => .sample s (castCkaE e)
  | _, _, .query g e => .query g (castCkaE e)
  | _, _, .iter n e body => .iter n (castCkaE e) (castCkaC body)
  | _, _, .findM K l p => .findM K (castCkaE l) (castCkaC p)
  | _, _, .anyM K l p => .anyM K (castCkaE l) (castCkaC p)
  | _, _, .mapM K l f => .mapM K (castCkaE l) (castCkaC f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K (castCkaE l) (castCkaC p) (castCkaE mk)
  | _, _, .foldM K l z f => .foldM K (castCkaE l) (castCkaE z) (castCkaC f)

@[expose, reducible] def castCkaR
    {fsIS₁ fsIS₂ : K₀ → SS} {fsIR₁ fsIR₂ : K₀ → RS}
    {fsS₁ fsS₂ : SS → Header T₀ → M₀ → SS × E₀}
    {fsR₁ fsR₂ : RS → Header T₀ → E₀ → Option (RS × ℕ × M₀)}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface SCKA T}
    {G : OracleSpec κ} {Cd : GameCodec SCKA G} {rIn aIn aOut out : Ty SCKA}
    (R : CostedReduction OCKA(fsIS₁, fsIR₁, fsS₁, fsR₁) I G Cd rIn aIn aOut out) :
    CostedReduction OCKA(fsIS₂, fsIR₂, fsS₂, fsR₂) I G Cd rIn aIn aOut out where
  σ := R.σ; init := castCkaC R.init; handle := castCkaC R.handle; finish := castCkaC R.finish

theorem mkCostedReduction_eq {S : Sig} {O : Ops S}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {σ rIn aIn aOut out : Ty S}
    {i₁ i₂ : Comp O I [rIn] (.prod aIn σ)}
    {h₁ h₂ : Comp O I [σ, Cd.Q] (.prod Cd.R σ)}
    {f₁ f₂ : Comp O I [σ, aOut] out}
    (hi : i₁ = i₂) (hh : h₁ = h₂) (hf : f₁ = f₂) :
    (⟨σ, i₁, h₁, f₁⟩ : CostedReduction O I G Cd rIn aIn aOut out) = ⟨σ, i₂, h₂, f₂⟩ := by
  rw [hi, hh, hf]

theorem castCkaE_idem
    {fsIS₁ fsIS₂ fsIS₃ : K₀ → SS} {fsIR₁ fsIR₂ fsIR₃ : K₀ → RS}
    {fsS₁ fsS₂ fsS₃ : SS → Header T₀ → M₀ → SS × E₀}
    {fsR₁ fsR₂ fsR₃ : RS → Header T₀ → E₀ → Option (RS × ℕ × M₀)}
    {Γ : List (Ty SCKA)} {t : Ty SCKA}
    (e : Expr OCKA(fsIS₁, fsIR₁, fsS₁, fsR₁) Γ t) :
    castCkaE (fsIS₂ := fsIS₃) (fsIR₂ := fsIR₃) (fsS₂ := fsS₃) (fsR₂ := fsR₃)
      (castCkaE (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂) e) =
    castCkaE (fsIS₂ := fsIS₃) (fsIR₂ := fsIR₃) (fsS₂ := fsS₃) (fsR₂ := fsR₃) e := by
  induction e <;> simp only [castCkaE, *]

theorem castCkaE_self
    {fsIS₁ : K₀ → SS} {fsIR₁ : K₀ → RS}
    {fsS₁ : SS → Header T₀ → M₀ → SS × E₀}
    {fsR₁ : RS → Header T₀ → E₀ → Option (RS × ℕ × M₀)}
    {Γ : List (Ty SCKA)} {t : Ty SCKA}
    (e : Expr OCKA(fsIS₁, fsIR₁, fsS₁, fsR₁) Γ t) :
    castCkaE (fsIS₂ := fsIS₁) (fsIR₂ := fsIR₁) (fsS₂ := fsS₁) (fsR₂ := fsR₁) e = e := by
  induction e <;> simp only [castCkaE, *]

section PairCast
variable {fsIS₁ fsIS₂ : K₀ → SS} {fsIR₁ fsIR₂ : K₀ → RS}
  {fsS₁ fsS₂ : SS → Header T₀ → M₀ → SS × E₀}
  {fsR₁ fsR₂ : RS → Header T₀ → E₀ → Option (RS × ℕ × M₀)}

local notation "O₁" => OCKA(fsIS₁, fsIR₁, fsS₁, fsR₁)
local notation "O₂" => OCKA(fsIS₂, fsIR₂, fsS₂, fsR₂)
local notation "CE₁₂" => castCkaE (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂)
local notation "CE₂₁" => castCkaE (fsIS₂ := fsIS₁) (fsIR₂ := fsIR₁) (fsS₂ := fsS₁) (fsR₂ := fsR₁)
local notation "CC₁₂" => castCkaC (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂)
local notation "CR₁₂" => castCkaR (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂)
local notation "VpTbl" => fun γvT svT ssvT rsvT =>
  @vpTblTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀ γvT svT ssvT rsvT

private theorem castCkaC_renameM {ι : Type} {T : OracleSpec ι} {I : Iface SCKA T}
    {Γ Δ} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t} (c : Comp O₁ I Γ t) :
    CC₁₂ (c.renameM ξ) = (CC₁₂ c).renameM ξ := by
  have hE : ∀ {Γ' Δ'} (ζ : ∀ ⦃u⦄, Var Γ' u → Var Δ' u) {u} (e : Expr O₁ Γ' u),
      CE₁₂ (e.renameM ζ) = (CE₁₂ e).renameM ζ := by
    intro Γ' Δ' ζ u e; induction e generalizing Δ' <;> simp only [Expr.renameM, castCkaE, *]
  induction c generalizing Δ <;> simp only [Comp.renameM, castCkaC, *]

theorem compilePureAuxComp_castCkaC
    {S₂ : Sig} {O₂' : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface SCKA T} {I₂ : Iface S₂ T} {aux : Ty S₂}
    (fSort : CKASort → Ty S₂)
    (opM₁ opM₂ : (o : CKAOp) →
      Expr O₂' [mapTy fSort ((O₁).dom o), aux] (mapTy fSort ((O₁).cod o)))
    (hOp : ∀ o, opM₂ o = opM₁ o)
    (sampM : (s : I₁.smp.Samp) →
      Comp O₂' I₂ [mapTy fSort (I₁.smp.sDom s), aux] (mapTy fSort (I₁.smp.sTy s)))
    (queryM : (g : I₁.Tag) →
      Comp O₂' I₂ [mapTy fSort (I₁.dom g), aux] (mapTy fSort (I₁.cod g)))
    {Γ : List (Ty SCKA)} {t : Ty SCKA} (c : Comp O₁ I₁ Γ t) :
    compilePureAuxComp
        (M := ({ fSort := fSort, opMacro := opM₂, sampMacro := sampM, queryMacro := queryM } :
          PureAuxBundle SCKA S₂ O₂ O₂' I₁ I₂ aux)) (CC₁₂ c) =
      compilePureAuxComp
        (M := ({ fSort := fSort, opMacro := opM₁, sampMacro := sampM, queryMacro := queryM } :
          PureAuxBundle SCKA S₂ O₁ O₂' I₁ I₂ aux)) c := by
  have hOpEq : opM₂ = opM₁ := funext hOp; subst hOpEq
  have hE : ∀ {Δ : List (Ty SCKA)} {u : Ty SCKA} (e : Expr O₁ Δ u),
      compilePureAuxExpr
          (M := ({ fSort := fSort, opMacro := opM₂, sampMacro := sampM, queryMacro := queryM } :
            PureAuxBundle SCKA S₂ O₂ O₂' I₁ I₂ aux)) (CE₁₂ e) =
        compilePureAuxExpr
          (M := ({ fSort := fSort, opMacro := opM₂, sampMacro := sampM, queryMacro := queryM } :
            PureAuxBundle SCKA S₂ O₁ O₂' I₁ I₂ aux)) e := by
    intro Δ u e; induction e <;> simp only [castCkaE, compilePureAuxExpr, *]
  induction c <;> simp only [castCkaC, compilePureAuxComp, *]

@[expose] def castHooksC {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC O₁ I' γvT svT ssvT rsvT hsT) : HooksC O₂ I' γvT svT ssvT rsvT hsT where
  startSend h ctx p t γ σ r :=
    CC₁₂ (hk.startSend (CE₂₁ h) (CE₂₁ ctx) (CE₂₁ p) (CE₂₁ t) (CE₂₁ γ) (CE₂₁ σ) (CE₂₁ r))
  startRecv h ctx p t γ σ Tn :=
    CC₁₂ (hk.startRecv (CE₂₁ h) (CE₂₁ ctx) (CE₂₁ p) (CE₂₁ t) (CE₂₁ γ) (CE₂₁ σ) (CE₂₁ Tn))
  fsSend h ctx p t v hdr m pair :=
    CC₁₂ (hk.fsSend (CE₂₁ h) (CE₂₁ ctx) (CE₂₁ p) (CE₂₁ t) (CE₂₁ v) (CE₂₁ hdr) (CE₂₁ m) (CE₂₁ pair))
  fsRecv h ctx p t v hdr ct rec_ :=
    CC₁₂ (hk.fsRecv (CE₂₁ h) (CE₂₁ ctx) (CE₂₁ p) (CE₂₁ t) (CE₂₁ v) (CE₂₁ hdr) (CE₂₁ ct) (CE₂₁ rec_))
  commit h s p old new :=
    CC₁₂ (hk.commit (CE₂₁ h) (CE₂₁ s) (CE₂₁ p) (CE₂₁ old) (CE₂₁ new))
  reveal h s p vp := CC₁₂ (hk.reveal (CE₂₁ h) (CE₂₁ s) (CE₂₁ p) (CE₂₁ vp))

@[expose] def castConfigEC (cfg : ConfigEC O₁) : ConfigEC O₂ where
  deliverWin := cfg.deliverWin
  injectFullE e := CE₁₂ (cfg.injectFullE (CE₂₁ e))
  challOKE e := CE₁₂ (cfg.challOKE (CE₂₁ e))
  challMsgE e b m₀ m₁ := CE₁₂ (cfg.challMsgE (CE₂₁ e) (CE₂₁ b) (CE₂₁ m₀) (CE₂₁ m₁))

theorem castConfigEC_modeCfgEC (mo : Mode) :
    castConfigEC (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂)
      (modeCfgEC O₁ mo) = modeCfgEC O₂ mo := by
  rcases mo with ⟨⟨⟩, _, _⟩ <;>
    (dsimp only [castConfigEC, modeCfgEC]; congr 1 <;> funext Γ' e <;>
      simp only [↓reduceIte, Bool.false_eq_true, castCkaE, castCkaE_idem, castCkaE_self])

theorem castConfigEC_bucketAuthCfgEC (Δcka : ℕ) (tL : Option ℕ) :
    castConfigEC (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂)
        (bucketAuthCfgEC Δcka tL : ConfigEC O₁) = (bucketAuthCfgEC Δcka tL : ConfigEC O₂) := by
  cases tL <;>
    (dsimp only [castConfigEC, bucketAuthCfgEC]; congr 1 <;> funext Γ' e <;>
      simp only [CryptoGames.SM.validGuessE, CryptoGames.SM.healedByE,
        CryptoGames.SM.Engine.optNatLit, CryptoGames.SM.leN, Expr.v0, Expr.v1,
        castCkaE, castCkaE_idem, castCkaE_self])

theorem castConfigEC_bucketParPaperAuthCfgEC (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) :
    castConfigEC (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂)
        (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC O₁) =
      (bucketParPaperAuthCfgEC Δbucket tL par : ConfigEC O₂) := by
  cases par <;> cases tL <;>
    (dsimp only [castConfigEC, bucketParPaperAuthCfgEC]; congr 1 <;> funext Γ' e <;>
      simp only [CryptoGames.SM.Construction.validGuessBucketParPaperE,
        CryptoGames.SM.validGuessE, CryptoGames.SM.healedByE, CryptoGames.SM.Engine.optNatLit,
        CryptoGames.SM.leN, CryptoGames.SM.senderOfE, Expr.v0, Expr.v1,
        castCkaE, castCkaE_idem, castCkaE_self])

theorem castCkaE_leakDoomE {vpT : Ty SCKA} (L : ℕ) (π : Policy) {Γ'}
    (g g' : Expr O₁ Γ' (cGsTy vpT)) :
    CE₁₂ (leakDoomE L π g g') = leakDoomE L π (CE₁₂ g) (CE₁₂ g') :=
  match π with | ⟨_, none, _⟩ => Eq.refl _ | ⟨_, some _, _⟩ => Eq.refl _

theorem castCkaE_corrDoomE {vpT : Ty SCKA} (π : Policy) {Γ'}
    (g : Expr O₁ Γ' (cGsTy vpT)) (p : Expr O₁ Γ' .bool) :
    CE₁₂ (corrDoomE π g p) = corrDoomE π (CE₁₂ g) (CE₁₂ p) :=
  match π with
  | ⟨true, none, _⟩ | ⟨true, some _, _⟩ | ⟨false, none, _⟩ | ⟨false, some _, _⟩ => Eq.refl _

theorem castCkaE_cCorrAllowedPaperE {vpT : Ty SCKA} (L : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (p : Expr O₁ Γ' .bool) :
    CE₁₂ (CryptoGames.SM.Engine.cCorrAllowedPaperE L s p) =
      CryptoGames.SM.Engine.cCorrAllowedPaperE L (CE₁₂ s) (CE₁₂ p) := Eq.refl _

theorem castCkaE_cAfterCorrE {vpT : Ty SCKA} (L : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (p : Expr O₁ Γ' .bool) :
    CE₁₂ (CryptoGames.SM.Engine.cAfterCorrE L s p) =
      CryptoGames.SM.Engine.cAfterCorrE L (CE₁₂ s) (CE₁₂ p) := Eq.refl _

theorem castCkaE_cAfterCorrShiftedE {vpT : Ty SCKA} (L l : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (p : Expr O₁ Γ' .bool) :
    CE₁₂ (CryptoGames.SM.Engine.cAfterCorrShiftedE L l s p) =
      CryptoGames.SM.Engine.cAfterCorrShiftedE L l (CE₁₂ s) (CE₁₂ p) := Eq.refl _

theorem castCkaE_cEpMgmtE {vpT : Ty SCKA} (Δ qep : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (p bad : Expr O₁ Γ' .bool) :
    CE₁₂ (CryptoGames.SM.Engine.cEpMgmtE Δ qep s p bad) =
      CryptoGames.SM.Engine.cEpMgmtE Δ qep (CE₁₂ s) (CE₁₂ p) (CE₁₂ bad) := Eq.refl _

theorem castCkaE_cRecordE {vpT : Ty SCKA} (L Δ : ℕ) {Γ'} (s : Expr O₁ Γ' (cGsTy vpT))
    (p : Expr O₁ Γ' .bool) (st' : Expr O₁ Γ' vpT)
    (r : Expr O₁ Γ' (@cRecTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀))
    (isCh : Expr O₁ Γ' .bool) :
    CE₁₂ (CryptoGames.SM.Engine.cRecordE L Δ s p st' r isCh) =
      CryptoGames.SM.Engine.cRecordE L Δ (CE₁₂ s) (CE₁₂ p) (CE₁₂ st') (CE₁₂ r) (CE₁₂ isCh) :=
  Eq.refl _

theorem castCkaE_cCorrAllowedE {vpT : Ty SCKA} (L : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (p : Expr O₁ Γ' .bool) :
    CE₁₂ (CryptoGames.SM.Engine.cCorrAllowedE L s p) =
      CryptoGames.SM.Engine.cCorrAllowedE L (CE₁₂ s) (CE₁₂ p) := Eq.refl _

local macro "dsimp_corr" : tactic =>
  `(tactic| dsimp only [corrEC, corrECPaper, corrECShiftedPaper, castCkaC, castCkaE,
    CryptoGames.SM.orE, CryptoGames.SM.pGet, CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH,
    CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.esSetAbort, CryptoGames.SM.Engine.esMk,
    CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsSt, Expr.v0, Expr.v1, Expr.v2])

private theorem castCkaE_cAuthOKE {vpT : Ty SCKA} (L Δ : ℕ) {Γ'}
    (tLE : Expr O₁ Γ' (.opt .nat)) (tE : Expr O₁ Γ' .nat) (g : Expr O₁ Γ' (cGsTy vpT)) :
    CE₁₂ (CryptoGames.SM.Engine.cAuthOKE L Δ tLE tE g) =
      CryptoGames.SM.Engine.cAuthOKE L Δ (CE₁₂ tLE) (CE₁₂ tE) (CE₁₂ g) := Eq.refl _

section EngineCasts
variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (CryptoGames.CKA.ckaSig KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)
    (unifSpec + TSpec)}
  {γvT svT ssvT rsvT hsT : Ty (CryptoGames.CKA.ckaSig KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)}
  (hk : HooksC (CryptoGames.CKA.ckaOps ckaIA ckaIB ckaS ckaR pI pU fsIS₁ fsIR₁ fsS₁ fsR₁
    eqT eqI eqM eqE lam₀ dE) I' γvT svT ssvT rsvT hsT)

private theorem castCkaE_cInTransitE {vpT : Ty SCKA} (L : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (p : Expr O₁ Γ' .bool)
    (c : Expr O₁ Γ' (ckaHdrCtTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)) :
    CE₁₂ (CryptoGames.SM.Engine.cInTransitE L s p c) =
      CryptoGames.SM.Engine.cInTransitE L (CE₁₂ s) (CE₁₂ p) (CE₁₂ c) := Eq.refl _

private theorem castCkaE_cMustBeCorrectE {vpT : Ty SCKA} (L maxSkip : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (p : Expr O₁ Γ' .bool)
    (r : Expr O₁ Γ' (@cRecTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)) :
    CE₁₂ (CryptoGames.SM.Engine.cMustBeCorrectE L maxSkip s p r) =
      CryptoGames.SM.Engine.cMustBeCorrectE L maxSkip (CE₁₂ s) (CE₁₂ p) (CE₁₂ r) := Eq.refl _

private theorem castCkaE_cTrivialE {vpT : Ty SCKA} (L Δ : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (pos : Expr O₁ Γ' (.prod .bool (.prod .nat .nat))) :
    CE₁₂ (CryptoGames.SM.Engine.cTrivialE L Δ s pos) =
      CryptoGames.SM.Engine.cTrivialE L Δ (CE₁₂ s) (CE₁₂ pos) := Eq.refl _

private theorem castCkaE_cSafeInjE {vpT : Ty SCKA} (Δ : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) :
    CE₁₂ (CryptoGames.SM.Engine.cSafeInjE Δ s) =
      CryptoGames.SM.Engine.cSafeInjE Δ (CE₁₂ s) := Eq.refl _

private theorem castCkaE_cSafeChE {vpT : Ty SCKA} (Δ : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (p : Expr O₁ Γ' .bool) :
    CE₁₂ (CryptoGames.SM.Engine.cSafeChE Δ s p) =
      CryptoGames.SM.Engine.cSafeChE Δ (CE₁₂ s) (CE₁₂ p) := Eq.refl _

private theorem castCkaE_cChallContainsE {vpT : Ty SCKA} (L : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (pos : Expr O₁ Γ' (.prod .bool (.prod .nat .nat))) :
    CE₁₂ (CryptoGames.SM.Engine.cChallContainsE L s pos) =
      CryptoGames.SM.Engine.cChallContainsE L (CE₁₂ s) (CE₁₂ pos) := Eq.refl _

private theorem castCkaE_cAcceptE {vpT : Ty SCKA} (L : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (p : Expr O₁ Γ' .bool)
    (st' : Expr O₁ Γ' vpT) (pos : Expr O₁ Γ' (.prod .bool (.prod .nat .nat))) :
    CE₁₂ (CryptoGames.SM.Engine.cAcceptE L s p st' pos) =
      CryptoGames.SM.Engine.cAcceptE L (CE₁₂ s) (CE₁₂ p) (CE₁₂ st') (CE₁₂ pos) := Eq.refl _

private theorem castCkaE_cGsSetWin {vpT : Ty SCKA} {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (w : Expr O₁ Γ' .bool) :
    CE₁₂ (CryptoGames.SM.Engine.cGsSetWin s w) =
      CryptoGames.SM.Engine.cGsSetWin (CE₁₂ s) (CE₁₂ w) := Eq.refl _

private theorem castCkaE_cGsSetStP {vpT : Ty SCKA} {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (p : Expr O₁ Γ' .bool) (st' : Expr O₁ Γ' vpT) :
    CE₁₂ (CryptoGames.SM.Engine.cGsSetStP s p st') =
      CryptoGames.SM.Engine.cGsSetStP (CE₁₂ s) (CE₁₂ p) (CE₁₂ st') := Eq.refl _

private theorem castCkaE_cCompContainsE {vpT : Ty SCKA} (L : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (pos : Expr O₁ Γ' (.prod .bool (.prod .nat .nat))) :
    CE₁₂ (CryptoGames.SM.Engine.cCompContainsE L s pos) =
      CryptoGames.SM.Engine.cCompContainsE L (CE₁₂ s) (CE₁₂ pos) := Eq.refl _

private theorem castCkaE_cTrivialB1E {vpT : Ty SCKA} (L tStar : ℕ) {Γ'}
    (s : Expr O₁ Γ' (cGsTy vpT)) (pos : Expr O₁ Γ' (.prod .bool (.prod .nat .nat))) :
    CE₁₂ (CryptoGames.SM.Engine.cTrivialB1E L tStar s pos) =
      CryptoGames.SM.Engine.cTrivialB1E L tStar (CE₁₂ s) (CE₁₂ pos) := Eq.refl _

private theorem castCkaE_hdrEqE {Γ'}
    (h1 h2 : Expr O₁ Γ' (ckaHdrCtTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)) :
    CE₁₂ (CryptoGames.SM.Engine.hdrEqE h1 h2) =
      CryptoGames.SM.Engine.hdrEqE (CE₁₂ h1) (CE₁₂ h2) := Eq.refl _

theorem castCkaC_vSendC {Γ'} (h ctx p s m pair r) :
    CC₁₂ (vSendC hk (Γ' := Γ') h ctx p s m pair r) =
      vSendC (castHooksC hk) (CE₁₂ h) (CE₁₂ ctx) (CE₁₂ p) (CE₁₂ s)
        (CE₁₂ m) (CE₁₂ pair) (CE₁₂ r) := Eq.refl _

private theorem castCkaC_vRecvC {Γ'} (h ctx p s c rec_) :
    CC₁₂ (CryptoGames.SM.Engine.vRecvC hk (Γ' := Γ') h ctx p s c rec_) =
      CryptoGames.SM.Engine.vRecvC (castHooksC hk) (CE₁₂ h) (CE₁₂ ctx) (CE₁₂ p) (CE₁₂ s)
        (CE₁₂ c) (CE₁₂ rec_) := Eq.refl _

private theorem castCkaC_commitEC (L : ℕ) {Γ'} (es s p old new pos) :
    CC₁₂ (CryptoGames.SM.Engine.commitEC hk L (Γ' := Γ') es s p old new pos) =
      CryptoGames.SM.Engine.commitEC (castHooksC hk) L (CE₁₂ es) (CE₁₂ s) (CE₁₂ p)
        (CE₁₂ old) (CE₁₂ new) (CE₁₂ pos) := by
  dsimp only [CryptoGames.SM.Engine.commitEC, castCkaC, castCkaE, CryptoGames.SM.Engine.esG,
    CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.esMk,
    Expr.v0, Expr.v1, Expr.v2]
  simp only [castCkaE_cAcceptE, castCkaE_cGsSetStP, castHooksC, castCkaE]

attribute [local irreducible]
  CryptoGames.SM.Engine.cEpMgmtE CryptoGames.SM.Engine.cRecordE
  CryptoGames.SM.Engine.cCorrAllowedE CryptoGames.SM.Engine.cCorrAllowedPaperE
  CryptoGames.SM.Engine.cAfterCorrE CryptoGames.SM.Engine.cAfterCorrShiftedE
  CryptoGames.SM.Engine.cAuthOKE CryptoGames.SM.Engine.cInTransitE
  CryptoGames.SM.Engine.cMustBeCorrectE CryptoGames.SM.Engine.cTrivialE
  CryptoGames.SM.Engine.cSafeInjE CryptoGames.SM.Engine.cSafeChE
  CryptoGames.SM.Engine.cChallContainsE CryptoGames.SM.Engine.cAcceptE
  CryptoGames.SM.Engine.cGsSetWin CryptoGames.SM.Engine.cGsSetStP
  CryptoGames.SM.Engine.cCompContainsE CryptoGames.SM.Engine.cTrivialB1E
  CryptoGames.SM.Engine.hdrEqE
  leakDoomE corrDoomE vSendC CryptoGames.SM.Engine.vRecvC CryptoGames.SM.Engine.commitEC

section FstArms
variable {remT : Ty (CryptoGames.CKA.ckaSig KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)}
  {Γ' : List (Ty (CryptoGames.CKA.ckaSig KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀))}
  (vP0 : Var Γ' (.prod (esTy (@vpTblTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
    γvT svT ssvT rsvT) hsT) remT))

theorem castCkaC_transmitEC_fst (L Δ qep : ℕ) (π : Policy)
    (vArg : Var Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))) :
    CC₁₂ (transmitEC hk L Δ qep π (.fst (.var vP0)) (.var vArg)) =
      transmitEC (castHooksC hk) L Δ qep π (.fst (.var vP0)) (.var vArg) := by
  dsimp only [transmitEC, castCkaC, castCkaE, CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
    CryptoGames.SM.pGet, CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH,
    CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.esSetAbort, CryptoGames.SM.Engine.esMk,
    CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.Engine.cGsEpoch,
    CryptoGames.SM.Engine.cGsIdx, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [castCkaE_cEpMgmtE, castCkaE_leakDoomE, castCkaC_vSendC, castCkaE_cRecordE, castCkaE]

theorem castCkaC_challEC_fst (L Δ qep : ℕ) (cfg : ConfigEC O₁) (π : Policy)
    (vArg : Var Γ' (.prod .bool
      (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))) :
    CC₁₂ (challEC hk L Δ qep cfg π (.fst (.var vP0)) (.var vArg)) =
      challEC (castHooksC hk) L Δ qep (castConfigEC cfg) π (.fst (.var vP0)) (.var vArg) := by
  dsimp only [challEC, castCkaC, castCkaE, castConfigEC, CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
    CryptoGames.SM.pGet, CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH,
    CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.esSetAbort, CryptoGames.SM.Engine.esMk,
    CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.Engine.cGsEpoch,
    CryptoGames.SM.Engine.cGsIdx, CryptoGames.SM.Engine.cGsB, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [castCkaE_cEpMgmtE, castCkaE_cSafeChE, castCkaE_leakDoomE, castCkaC_vSendC,
    castCkaE_cRecordE, castCkaE]

theorem castCkaC_deliverEC_fst (L maxSkip : ℕ) (cfg : ConfigEC O₁)
    (vArg : Var Γ' (.prod .bool (ckaHdrCtTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀))) :
    CC₁₂ (deliverEC hk L maxSkip cfg (.fst (.var vP0)) (.var vArg)) =
      deliverEC (castHooksC hk) L maxSkip (castConfigEC cfg) (.fst (.var vP0)) (.var vArg) := by
  dsimp only [deliverEC, castCkaC, castCkaE, castConfigEC, CryptoGames.SM.orE, CryptoGames.SM.otherE,
    CryptoGames.SM.pGet, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx,
    CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.esAbort,
    CryptoGames.SM.Engine.esMk, CryptoGames.SM.Engine.esSetH, CryptoGames.SM.Engine.esSetG,
    CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.Engine.cRecPos,
    CryptoGames.SM.Engine.cRecMsg, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  simp only [castCkaE_cInTransitE, castCkaC_vRecvC, castCkaE_cMustBeCorrectE, castCkaE_cGsSetWin,
    castCkaC_commitEC, castCkaE_cChallContainsE, castCkaE]

theorem castCkaC_injectEC_fst (L Δ qep : ℕ) (cfg : ConfigEC O₁)
    (vArg : Var Γ' (.prod .bool (ckaHdrCtTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀))) :
    CC₁₂ (injectEC hk L Δ qep cfg (.fst (.var vP0)) (.var vArg)) =
      injectEC (castHooksC hk) L Δ qep (castConfigEC cfg) (.fst (.var vP0)) (.var vArg) := by
  dsimp only [injectEC, castCkaC, castCkaE, castConfigEC, CryptoGames.SM.orE, CryptoGames.SM.isSomeE,
    CryptoGames.SM.otherE, CryptoGames.SM.pGet, CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH,
    CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.esMk, CryptoGames.SM.Engine.esSetH,
    CryptoGames.SM.Engine.esSetG, CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsSt,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  simp only [castCkaE_cInTransitE, castCkaE_cSafeInjE, castCkaC_vRecvC, castCkaE_cTrivialE,
    castCkaC_commitEC, castCkaE_cGsSetWin, castCkaE]

theorem castCkaC_injectECGen_fst (b1 : Bool) (L Δ qep tStar : ℕ) (cfg : ConfigEC O₁)
    (vArg : Var Γ' (.prod .bool (ckaHdrCtTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀))) :
    CC₁₂ (injectECGen b1 hk L Δ qep tStar cfg (.fst (.var vP0)) (.var vArg)) =
      injectECGen b1 (castHooksC hk) L Δ qep tStar (castConfigEC cfg)
        (.fst (.var vP0)) (.var vArg) := by
  cases b1 with
  | false => exact castCkaC_injectEC_fst hk vP0 L Δ qep cfg vArg
  | true =>
      change CC₁₂ (CryptoGames.SM.Engine.injectECB1 hk L qep tStar cfg (.fst (.var vP0)) (.var vArg)) =
        CryptoGames.SM.Engine.injectECB1 (castHooksC hk) L qep tStar (castConfigEC cfg)
          (.fst (.var vP0)) (.var vArg)
      dsimp only [CryptoGames.SM.Engine.injectECB1, castCkaC, castCkaE, castConfigEC,
        CryptoGames.SM.orE, CryptoGames.SM.isSomeE, CryptoGames.SM.otherE, CryptoGames.SM.pGet,
        CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.esAbort,
        CryptoGames.SM.Engine.esMk, CryptoGames.SM.Engine.esSetH, CryptoGames.SM.Engine.esSetG,
        CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsSt,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
      simp only [castCkaE_cInTransitE, castCkaE_cSafeInjE, castCkaC_vRecvC,
        castCkaE_cTrivialB1E, castCkaC_commitEC, castCkaE_cGsSetWin, castCkaE]

theorem castCkaC_corrEC_fst (L : ℕ) (π : Policy) (vArg : Var Γ' .bool) :
    CC₁₂ (corrEC hk L π (.fst (.var vP0)) (.var vArg)) =
      corrEC (castHooksC hk) L π (.fst (.var vP0)) (.var vArg) := by
  dsimp_corr
  simp only [castCkaE_cCorrAllowedE, castCkaE_cAfterCorrE, castCkaE_leakDoomE,
    castCkaE_corrDoomE, castHooksC, castCkaE]

theorem castCkaC_corrECPaper_fst (L : ℕ) (π : Policy) (vArg : Var Γ' .bool) :
    CC₁₂ (corrECPaper hk L π (.fst (.var vP0)) (.var vArg)) =
      corrECPaper (castHooksC hk) L π (.fst (.var vP0)) (.var vArg) := by
  dsimp_corr
  simp only [castCkaE_cCorrAllowedPaperE, castCkaE_cAfterCorrE, castCkaE_leakDoomE,
    castCkaE_corrDoomE, castHooksC, castCkaE]

theorem castCkaC_corrECShiftedPaper_fst (L l : ℕ) (π : Policy) (vArg : Var Γ' .bool) :
    CC₁₂ (corrECShiftedPaper hk L l π (.fst (.var vP0)) (.var vArg)) =
      corrECShiftedPaper (castHooksC hk) L l π (.fst (.var vP0)) (.var vArg) := by
  dsimp_corr
  simp only [castCkaE_cCorrAllowedPaperE, castCkaE_cAfterCorrShiftedE, castCkaE_leakDoomE,
    castCkaE_corrDoomE, castHooksC, castCkaE]

theorem castCkaC_deliverForgeEC_fst (L Δ qep : ℕ) (cfg : ConfigEC O₁)
    (vArg : Var Γ' (.prod .bool (.prod (ckaHdrCtTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)
      (ckaHdrCtTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)))) :
    CC₁₂ (deliverForgeEC hk L Δ qep cfg (.fst (.var vP0)) (.var vArg)) =
      deliverForgeEC (castHooksC hk) L Δ qep (castConfigEC cfg) (.fst (.var vP0)) (.var vArg) := by
  dsimp only [deliverForgeEC, castCkaC, castCkaE, castConfigEC, CryptoGames.SM.orE,
    CryptoGames.SM.isSomeE, CryptoGames.SM.otherE, CryptoGames.SM.pGet, CryptoGames.SM.posEpoch,
    CryptoGames.SM.Engine.esG, CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.esAbort,
    CryptoGames.SM.Engine.esMk, CryptoGames.SM.Engine.esSetH, CryptoGames.SM.Engine.esSetG,
    CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.Engine.cRecPos,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  simp only [castCkaE_cInTransitE, castCkaE_cCompContainsE, castCkaE_hdrEqE, castCkaC_vRecvC,
    castCkaE_cTrivialE, castCkaC_commitEC, castCkaE_cGsSetWin, castCkaE]

theorem castCkaC_deliverForgeECGen_fst (b1 : Bool) (L Δ qep tStar : ℕ) (cfg : ConfigEC O₁)
    (vArg : Var Γ' (.prod .bool (.prod (ckaHdrCtTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)
      (ckaHdrCtTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)))) :
    CC₁₂ (deliverForgeECGen b1 hk L Δ qep tStar cfg (.fst (.var vP0)) (.var vArg)) =
      deliverForgeECGen b1 (castHooksC hk) L Δ qep tStar (castConfigEC cfg)
        (.fst (.var vP0)) (.var vArg) := by
  cases b1 with
  | false => exact castCkaC_deliverForgeEC_fst hk vP0 L Δ qep cfg vArg
  | true =>
      change CC₁₂ (CryptoGames.SM.Engine.deliverForgeECB1 hk L qep tStar cfg (.fst (.var vP0)) (.var vArg)) =
        CryptoGames.SM.Engine.deliverForgeECB1 (castHooksC hk) L qep tStar (castConfigEC cfg)
          (.fst (.var vP0)) (.var vArg)
      dsimp only [CryptoGames.SM.Engine.deliverForgeECB1, castCkaC, castCkaE,
        castConfigEC, CryptoGames.SM.orE, CryptoGames.SM.isSomeE, CryptoGames.SM.otherE,
        CryptoGames.SM.pGet, CryptoGames.SM.posEpoch, CryptoGames.SM.Engine.esG,
        CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.esMk,
        CryptoGames.SM.Engine.esSetH, CryptoGames.SM.Engine.esSetG, CryptoGames.SM.Engine.cGsWin,
        CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.Engine.cRecPos, Expr.v0, Expr.v1, Expr.v2,
        Expr.v3, Expr.v4, Expr.v5, Expr.v6]
      simp only [castCkaE_cInTransitE, castCkaE_cCompContainsE,
        castCkaE_hdrEqE, castCkaC_vRecvC, castCkaE_cTrivialB1E, castCkaC_commitEC,
        castCkaE_cGsSetWin, castCkaE]
end FstArms

attribute [local irreducible] deliverEC injectEC injectECGen deliverForgeEC deliverForgeECGen

theorem castCkaC_implEC (L Δ qep maxSkip : ℕ) (cfg : ConfigEC O₁) (π : Policy) {Γ'}
    (es : Expr O₁ Γ' (esTy (VpTbl γvT svT ssvT rsvT) hsT))
    (q : Expr O₁ Γ' (ckaSMQ KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)) :
    CC₁₂ (implEC hk L Δ qep maxSkip cfg π es q) =
      implEC (castHooksC hk) L Δ qep maxSkip (castConfigEC cfg) π (CE₁₂ es) (CE₁₂ q) := by
  dsimp only [implEC, castCkaC, castCkaE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  simp only [castCkaC_transmitEC_fst, castCkaC_challEC_fst, castCkaC_deliverEC_fst,
    castCkaC_injectEC_fst, castCkaC_corrEC_fst]

theorem castCkaC_implECDFPaper (L Δ qep maxSkip : ℕ) (cfg : ConfigEC O₁) (π : Policy) {Γ'}
    (es : Expr O₁ Γ' (esTy (VpTbl γvT svT ssvT rsvT) hsT))
    (q : Expr O₁ Γ' (ckaSMQDF KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)) :
    CC₁₂ (implECDFPaper hk L Δ qep maxSkip cfg π es q) =
      implECDFPaper (castHooksC hk) L Δ qep maxSkip (castConfigEC cfg) π (CE₁₂ es) (CE₁₂ q) := by
  dsimp only [implECDFPaper, implECPaper, castCkaC, castCkaE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  simp only [castCkaC_transmitEC_fst, castCkaC_challEC_fst, castCkaC_deliverEC_fst,
    castCkaC_injectEC_fst, castCkaC_corrECPaper_fst, castCkaC_deliverForgeEC_fst]

theorem castCkaC_implECDFShiftedPaperGen (b1 : Bool) (L l Δ qep maxSkip tStar : ℕ)
    (cfg : ConfigEC O₁) (π : Policy) {Γ'}
    (es : Expr O₁ Γ' (esTy (VpTbl γvT svT ssvT rsvT) hsT))
    (q : Expr O₁ Γ' (ckaSMQDF KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)) :
    CC₁₂ (implECDFShiftedPaperGen b1 hk L l Δ qep maxSkip tStar cfg π es q) =
      implECDFShiftedPaperGen b1 (castHooksC hk) L l Δ qep maxSkip tStar
        (castConfigEC cfg) π (CE₁₂ es) (CE₁₂ q) := by
  dsimp only [implECDFShiftedPaperGen, implECShiftedPaperGen, castCkaC, castCkaE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  simp only [castCkaC_transmitEC_fst, castCkaC_challEC_fst, castCkaC_deliverEC_fst,
    castCkaC_injectECGen_fst, castCkaC_corrECShiftedPaper_fst, castCkaC_deliverForgeECGen_fst]
end EngineCasts

theorem castField4 {ι : Type} {T : OracleSpec ι} {I : Iface SCKA T} {t₁ t₂ t₃ t₄ r : Ty SCKA}
    (f₁ : ∀ {Γ'}, Expr O₁ Γ' t₁ → Expr O₁ Γ' t₂ → Expr O₁ Γ' t₃ → Expr O₁ Γ' t₄ → Comp O₁ I Γ' r)
    (f₂ : ∀ {Γ'}, Expr O₂ Γ' t₁ → Expr O₂ Γ' t₂ → Expr O₂ Γ' t₃ → Expr O₂ Γ' t₄ → Comp O₂ I Γ' r)
    (hf : ∀ {Γ'} a₁ a₂ a₃ a₄,
      CC₁₂ (f₁ (Γ' := Γ') a₁ a₂ a₃ a₄) = f₂ (CE₁₂ a₁) (CE₁₂ a₂) (CE₁₂ a₃) (CE₁₂ a₄)) :
    (fun {Γ'} (a₁ : Expr O₂ Γ' t₁) a₂ a₃ a₄ =>
        CC₁₂ (f₁ (Γ' := Γ') (CE₂₁ a₁) (CE₂₁ a₂) (CE₂₁ a₃) (CE₂₁ a₄))) =
      fun {Γ'} a₁ a₂ a₃ a₄ => f₂ (Γ' := Γ') a₁ a₂ a₃ a₄ := by
  funext Γ' a₁ a₂ a₃ a₄; simp only [hf, castCkaE_idem, castCkaE_self]

theorem castField5 {ι : Type} {T : OracleSpec ι} {I : Iface SCKA T} {t₁ t₂ t₃ t₄ t₅ r : Ty SCKA}
    (f₁ : ∀ {Γ'}, Expr O₁ Γ' t₁ → Expr O₁ Γ' t₂ → Expr O₁ Γ' t₃ → Expr O₁ Γ' t₄ →
      Expr O₁ Γ' t₅ → Comp O₁ I Γ' r)
    (f₂ : ∀ {Γ'}, Expr O₂ Γ' t₁ → Expr O₂ Γ' t₂ → Expr O₂ Γ' t₃ → Expr O₂ Γ' t₄ →
      Expr O₂ Γ' t₅ → Comp O₂ I Γ' r)
    (hf : ∀ {Γ'} a₁ a₂ a₃ a₄ a₅,
      CC₁₂ (f₁ (Γ' := Γ') a₁ a₂ a₃ a₄ a₅) =
        f₂ (CE₁₂ a₁) (CE₁₂ a₂) (CE₁₂ a₃) (CE₁₂ a₄) (CE₁₂ a₅)) :
    (fun {Γ'} (a₁ : Expr O₂ Γ' t₁) a₂ a₃ a₄ a₅ =>
        CC₁₂ (f₁ (Γ' := Γ') (CE₂₁ a₁) (CE₂₁ a₂) (CE₂₁ a₃) (CE₂₁ a₄) (CE₂₁ a₅))) =
      fun {Γ'} a₁ a₂ a₃ a₄ a₅ => f₂ (Γ' := Γ') a₁ a₂ a₃ a₄ a₅ := by
  funext Γ' a₁ a₂ a₃ a₄ a₅; simp only [hf, castCkaE_idem, castCkaE_self]

theorem castField7 {ι : Type} {T : OracleSpec ι} {I : Iface SCKA T}
    {t₁ t₂ t₃ t₄ t₅ t₆ t₇ r : Ty SCKA}
    (f₁ : ∀ {Γ'}, Expr O₁ Γ' t₁ → Expr O₁ Γ' t₂ → Expr O₁ Γ' t₃ → Expr O₁ Γ' t₄ →
      Expr O₁ Γ' t₅ → Expr O₁ Γ' t₆ → Expr O₁ Γ' t₇ → Comp O₁ I Γ' r)
    (f₂ : ∀ {Γ'}, Expr O₂ Γ' t₁ → Expr O₂ Γ' t₂ → Expr O₂ Γ' t₃ → Expr O₂ Γ' t₄ →
      Expr O₂ Γ' t₅ → Expr O₂ Γ' t₆ → Expr O₂ Γ' t₇ → Comp O₂ I Γ' r)
    (hf : ∀ {Γ'} a₁ a₂ a₃ a₄ a₅ a₆ a₇,
      CC₁₂ (f₁ (Γ' := Γ') a₁ a₂ a₃ a₄ a₅ a₆ a₇) =
        f₂ (CE₁₂ a₁) (CE₁₂ a₂) (CE₁₂ a₃) (CE₁₂ a₄) (CE₁₂ a₅) (CE₁₂ a₆) (CE₁₂ a₇)) :
    (fun {Γ'} (a₁ : Expr O₂ Γ' t₁) a₂ a₃ a₄ a₅ a₆ a₇ =>
        CC₁₂ (f₁ (Γ' := Γ') (CE₂₁ a₁) (CE₂₁ a₂) (CE₂₁ a₃) (CE₂₁ a₄)
          (CE₂₁ a₅) (CE₂₁ a₆) (CE₂₁ a₇))) =
      fun {Γ'} a₁ a₂ a₃ a₄ a₅ a₆ a₇ => f₂ (Γ' := Γ') a₁ a₂ a₃ a₄ a₅ a₆ a₇ := by
  funext Γ' a₁ a₂ a₃ a₄ a₅ a₆ a₇; simp only [hf, castCkaE_idem, castCkaE_self]

theorem castField8 {ι : Type} {T : OracleSpec ι} {I : Iface SCKA T}
    {t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ r : Ty SCKA}
    (f₁ : ∀ {Γ'}, Expr O₁ Γ' t₁ → Expr O₁ Γ' t₂ → Expr O₁ Γ' t₃ → Expr O₁ Γ' t₄ →
      Expr O₁ Γ' t₅ → Expr O₁ Γ' t₆ → Expr O₁ Γ' t₇ → Expr O₁ Γ' t₈ → Comp O₁ I Γ' r)
    (f₂ : ∀ {Γ'}, Expr O₂ Γ' t₁ → Expr O₂ Γ' t₂ → Expr O₂ Γ' t₃ → Expr O₂ Γ' t₄ →
      Expr O₂ Γ' t₅ → Expr O₂ Γ' t₆ → Expr O₂ Γ' t₇ → Expr O₂ Γ' t₈ → Comp O₂ I Γ' r)
    (hf : ∀ {Γ'} a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈,
      CC₁₂ (f₁ (Γ' := Γ') a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) =
        f₂ (CE₁₂ a₁) (CE₁₂ a₂) (CE₁₂ a₃) (CE₁₂ a₄) (CE₁₂ a₅) (CE₁₂ a₆) (CE₁₂ a₇) (CE₁₂ a₈)) :
    (fun {Γ'} (a₁ : Expr O₂ Γ' t₁) a₂ a₃ a₄ a₅ a₆ a₇ a₈ =>
        CC₁₂ (f₁ (Γ' := Γ') (CE₂₁ a₁) (CE₂₁ a₂) (CE₂₁ a₃) (CE₂₁ a₄)
          (CE₂₁ a₅) (CE₂₁ a₆) (CE₂₁ a₇) (CE₂₁ a₈))) =
      fun {Γ'} a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ => f₂ (Γ' := Γ') a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ := by
  funext Γ' a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈; simp only [hf, castCkaE_idem, castCkaE_self]

section AllFourReductions
variable {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I₀} {sampK : ProbComp K₀}

local notation "II_m" => CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface
  KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀ sampKR sampKC sampCCoins sampI sampK
local notation "HsBA" => @fsMultiBucketHsTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
local notation "HsDF" => fsMultiDFBucketHsTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
local notation "VpM" => fsMultiVpTy KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀

local macro "mk_hk7" nm:ident " | " hk:term " | " fld:ident " := " prf:term : command =>
  `(private theorem $nm {Γ'} (a1 a2 a3 a4 a5 a6 a7) :
      CC₁₂ (($hk : HooksC O₁ II_m _ _ _ _ _).$fld (Γ' := Γ') a1 a2 a3 a4 a5 a6 a7) =
        ($hk : HooksC O₂ II_m _ _ _ _ _).$fld
          (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) (CE₁₂ a6) (CE₁₂ a7) := $prf)

local macro "mk_hk8" nm:ident " | " hk:term " | " fld:ident " := " prf:term : command =>
  `(private theorem $nm {Γ'} (a1 a2 a3 a4 a5 a6 a7 a8) :
      CC₁₂ (($hk : HooksC O₁ II_m _ _ _ _ _).$fld (Γ' := Γ') a1 a2 a3 a4 a5 a6 a7 a8) =
        ($hk : HooksC O₂ II_m _ _ _ _ _).$fld
          (CE₁₂ a1) (CE₁₂ a2) (CE₁₂ a3) (CE₁₂ a4) (CE₁₂ a5) (CE₁₂ a6) (CE₁₂ a7) (CE₁₂ a8) := $prf)

section HmFields
variable (L B Δcka : ℕ) (mo : Mode) (gMain la : Bool)
mk_hk7 hm_ss | hooksFSMultiC L B Δcka mo gMain la | startSend := Eq.refl _
mk_hk7 hm_sr | hooksFSMultiC L B Δcka mo gMain la | startRecv := Eq.refl _
mk_hk8 hm_fs | hooksFSMultiC L B Δcka mo gMain la | fsSend :=
  match la with | true => Eq.refl _ | false => Eq.refl _
mk_hk8 hm_fr | hooksFSMultiC L B Δcka mo gMain la | fsRecv :=
  match la with | true => Eq.refl _ | false => Eq.refl _

private theorem castHooksC_hooksFSMultiC :
    castHooksC (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂)
        (hooksFSMultiC L B Δcka mo gMain la : HooksC O₁ II_m _ _ _ _ _) =
      (hooksFSMultiC L B Δcka mo gMain la : HooksC O₂ II_m _ _ _ _ _) := by
  dsimp only [castHooksC]; congr 1
  · exact castField7 _ _ (hm_ss L B Δcka mo gMain la)
  · exact castField7 _ _ (hm_sr L B Δcka mo gMain la)
  · exact castField8 _ _ (hm_fs L B Δcka mo gMain la)
  · exact castField8 _ _ (hm_fr L B Δcka mo gMain la)
  · exact castField5 _ _ (fun _ _ _ _ _ => Eq.refl _)
  · exact castField4 _ _ (fun _ _ _ _ => match la with | true => Eq.refl _ | false => Eq.refl _)
end HmFields

section HbaFields
variable (L B Δcka qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
mk_hk7 hba_ss | hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la | startSend :=
  match tL with | none => Eq.refl _ | some _ => Eq.refl _
mk_hk7 hba_sr | hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la | startRecv :=
  match tL with | none => Eq.refl _ | some _ => Eq.refl _
mk_hk8 hba_fs | hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la | fsSend := Eq.refl _
mk_hk8 hba_fr | hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la | fsRecv := Eq.refl _

private theorem hba_rv {Γ'} (h : Expr O₁ Γ' HsBA) (s : Expr O₁ Γ' (cGsTy VpM))
    (p : Expr O₁ Γ' .bool) (vp : Expr O₁ Γ' VpM) :
    CC₁₂ (fsMultiBucketAuthRevealC L gMain la tL h s p vp : Comp O₁ II_m _ _) =
      (fsMultiBucketAuthRevealC L gMain la tL (CE₁₂ h) (CE₁₂ s) (CE₁₂ p) (CE₁₂ vp) :
        Comp O₂ II_m _ _) :=
  match gMain, la with | true, true | true, false | false, true | false, false => Eq.refl _

private theorem castHooksC_hooksFSMultiBucketAuthC :
    castHooksC (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂)
        (hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la : HooksC O₁ II_m _ _ _ _ _) =
      (hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la : HooksC O₂ II_m _ _ _ _ _) := by
  dsimp only [castHooksC]; congr 1
  · exact castField7 _ _ (hba_ss L B Δcka qep gMain tL par la)
  · exact castField7 _ _ (hba_sr L B Δcka qep gMain tL par la)
  · exact castField8 _ _ (hba_fs L B Δcka qep gMain tL par la)
  · exact castField8 _ _ (hba_fr L B Δcka qep gMain tL par la)
  · exact castField5 _ _ (fun _ _ _ _ _ => Eq.refl _)
  · exact castField4 _ _ (hba_rv L gMain tL la)
end HbaFields

section HdfFields
variable (L B Δcka Δbucket qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
mk_hk7 hdf_ss | hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep gMain tL par la | startSend :=
  match tL with | none => Eq.refl _ | some _ => Eq.refl _
mk_hk7 hdf_sr | hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep gMain tL par la | startRecv :=
  match gMain, tL with | true, none | true, some _ | false, none | false, some _ => Eq.refl _
mk_hk8 hdf_fs | hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep gMain tL par la | fsSend :=
  match la with | true => Eq.refl _ | false => Eq.refl _
mk_hk8 hdf_fr | hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep gMain tL par la | fsRecv :=
  Eq.refl _

private theorem hdf_rv {Γ'} (h : Expr O₁ Γ' HsDF) (s : Expr O₁ Γ' (cGsTy VpM))
    (p : Expr O₁ Γ' .bool) (vp : Expr O₁ Γ' VpM) :
    CC₁₂ (fsMultiDFBucketModeRevealC L gMain la tL h s p vp : Comp O₁ II_m _ _) =
      (fsMultiDFBucketModeRevealC L gMain la tL (CE₁₂ h) (CE₁₂ s) (CE₁₂ p) (CE₁₂ vp) :
        Comp O₂ II_m _ _) :=
  match gMain, la with | true, true | true, false | false, true | false, false => Eq.refl _

private theorem castHooksC_hooksFSMultiDFBucketPaperModeC :
    castHooksC (fsIS₂ := fsIS₂) (fsIR₂ := fsIR₂) (fsS₂ := fsS₂) (fsR₂ := fsR₂)
        (hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep gMain tL par la :
          HooksC O₁ II_m _ _ _ _ _) =
      (hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep gMain tL par la :
        HooksC O₂ II_m _ _ _ _ _) := by
  dsimp only [castHooksC]; congr 1
  · exact castField7 _ _ (hdf_ss L B Δcka Δbucket qep gMain tL par la)
  · exact castField7 _ _ (hdf_sr L B Δcka Δbucket qep gMain tL par la)
  · exact castField8 _ _ (hdf_fs L B Δcka Δbucket qep gMain tL par la)
  · exact castField8 _ _ (hdf_fr L B Δcka Δbucket qep gMain tL par la)
  · exact castField5 _ _ (fun _ _ _ _ _ => Eq.refl _)
  · exact castField4 _ _ (hdf_rv L gMain tL la)
end HdfFields

local macro "dsimp_bkt" : tactic =>
  `(tactic| dsimp only [redFSAuthMultiBucketProg, redFSAuthDFPaperMultiBucketModeProg,
    redFSAuthDFPaperMultiBucketModeProgGen, bucketModeHandleDFPaperC, castCkaC, castCkaE,
    CryptoGames.SM.orE, CryptoGames.SM.isSomeE, CryptoGames.SM.pGet, CryptoGames.SM.Engine.esG,
    CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.esMk,
    CryptoGames.SM.Engine.cGsWin, CryptoGames.SM.Engine.cGsSt, CryptoGames.SM.Engine.cGsEpoch,
    CryptoGames.SM.Engine.cGsIdx, CryptoGames.SM.Engine.vpTcurNat, Expr.v0, Expr.v1, Expr.v2,
    Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7])

theorem castCkaR_redFSAuthDFPaperMulti (L B0 Δcka qep maxSkip : ℕ) (la : Bool)
    (tL : Option ℕ) (t : ℕ) :
    CR₁₂ (@redFSAuthDFPaperMultiProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS₁ fsIR₁ fsS₁ fsR₁ eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B0 Δcka qep maxSkip la tL t) =
      @redFSAuthDFPaperMultiProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS₂ fsIR₂ fsS₂ fsR₂ eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B0 Δcka qep maxSkip la tL t :=
  mkCostedReduction_eq (Eq.refl _)
    (by dsimp only [redFSAuthDFPaperMultiProg]
        rw [castCkaC_implECDFPaper, castHooksC_hooksFSMultiC, castConfigEC_modeCfgEC]; rfl)
    (match la, tL with | true, _ | false, none | false, some _ => Eq.refl _)

theorem castCkaR_redFSAuthDFShiftedGen (L B0 Δcka qep maxSkip l tStar : ℕ) (authH la : Bool) :
    CR₁₂ (@redFSAuthDFShiftedPaperMultiGenProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS₁ fsIR₁ fsS₁ fsR₁ eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B0 Δcka qep maxSkip l tStar authH la) =
      @redFSAuthDFShiftedPaperMultiGenProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS₂ fsIR₂ fsS₂ fsR₂ eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B0 Δcka qep maxSkip l tStar authH la :=
  mkCostedReduction_eq (Eq.refl _)
    (by dsimp only [redFSAuthDFShiftedPaperMultiGenProg]
        rw [castCkaC_implECDFShiftedPaperGen, castHooksC_hooksFSMultiC,
          castConfigEC_modeCfgEC]; rfl)
    (match la with | true => Eq.refl _ | false => Eq.refl _)

theorem castCkaR_redFSAuthMultiBucket (L B0 Δcka qep maxSkip : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) :
    CR₁₂ (@redFSAuthMultiBucketProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS₁ fsIR₁ fsS₁ fsR₁ eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B0 Δcka qep maxSkip gMain la tL par) =
      @redFSAuthMultiBucketProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS₂ fsIR₂ fsS₂ fsR₂ eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B0 Δcka qep maxSkip gMain la tL par := by
  have hIsHon : ∀ {Γ'} (hE : Expr O₁ Γ' _) (hdrE : Expr O₁ Γ' _),
      CE₁₂ (isHonestHdrMultiBucketE (Γ' := Γ') hE hdrE : Expr O₁ Γ' _) =
        (isHonestHdrMultiBucketE (CE₁₂ hE) (CE₁₂ hdrE) : Expr O₂ Γ' _) := fun _ _ => Eq.refl _
  refine mkCostedReduction_eq
    (match gMain, tL with | true, none | true, some _ | false, none | false, some _ => Eq.refl _)
    ?_ ?_
  · dsimp_bkt
    simp only [castCkaE_cEpMgmtE, castCkaE_cRecordE, castCkaE_cCorrAllowedE, castCkaE_cAfterCorrE,
      castCkaC_vSendC, castCkaC_deliverEC_fst, castCkaC_injectEC_fst,
      castHooksC_hooksFSMultiBucketAuthC, castConfigEC_bucketAuthCfgEC,
      hba_rv L gMain tL la, hIsHon, castCkaE]
  · dsimp only [redFSAuthMultiBucketProg, castCkaC, castCkaE, CryptoGames.SM.Engine.esG,
      CryptoGames.SM.Engine.esH, CryptoGames.SM.Engine.esAbort, CryptoGames.SM.Engine.cGsWin,
      CryptoGames.SM.senderOfE,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.mbHsLfWin,
      Expr.v0, Expr.v1, Expr.v2]
    cases tL <;> simp only [CryptoGames.SM.Engine.optNatLit, castCkaE_cAuthOKE, castCkaE]

theorem castCkaR_redFSAuthDFPaperMultiBucketMode (L B0 Δcka Δbucket qep maxSkip : ℕ)
    (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    CR₁₂ (@redFSAuthDFPaperMultiBucketModeProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS₁ fsIR₁ fsS₁ fsR₁ eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B0 Δcka Δbucket qep maxSkip gMain la tL par) =
      @redFSAuthDFPaperMultiBucketModeProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS₂ fsIR₂ fsS₂ fsR₂ eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B0 Δcka Δbucket qep maxSkip gMain la tL par := by
  have hIsHon : ∀ {Γ'} (hE : Expr O₁ Γ' _) (hdrE : Expr O₁ Γ' _),
      CE₁₂ (isHonestHdrMultiDFBucketE (Γ' := Γ') hE hdrE : Expr O₁ Γ' _) =
        (isHonestHdrMultiDFBucketE (CE₁₂ hE) (CE₁₂ hdrE) : Expr O₂ Γ' _) := fun _ _ => Eq.refl _
  refine mkCostedReduction_eq
    (match tL with | none => Eq.refl _ | some _ => Eq.refl _)
    ?_ (match tL with | none => Eq.refl _ | some _ => Eq.refl _)
  dsimp_bkt
  simp only [castCkaE_cEpMgmtE, castCkaE_cRecordE, castCkaE_cCorrAllowedPaperE,
    castCkaE_cAfterCorrE, castCkaC_vSendC, castCkaC_deliverEC_fst, castCkaC_injectEC_fst,
    castCkaC_deliverForgeEC_fst, castHooksC_hooksFSMultiDFBucketPaperModeC,
    castConfigEC_bucketParPaperAuthCfgEC,
    hdf_rv L gMain tL la, hIsHon, castCkaE]

end AllFourReductions

theorem castCkaR_coinBranchRed {ι κ : Type} {T : OracleSpec ι} {I : Iface SCKA T}
    {G : OracleSpec κ} {Cd : GameCodec SCKA G} {rIn aIn aOut out : Ty SCKA}
    (cCoin₁ : Comp O₁ I [rIn] .bool) (cCoin₂ : Comp O₂ I [rIn] .bool)
    (hCoin : CC₁₂ cCoin₁ = cCoin₂) (R₁ R₂ : CostedReduction O₁ I G Cd rIn aIn aOut out) :
    CR₁₂ (coinBranchRed cCoin₁ R₁ R₂) = coinBranchRed cCoin₂ (CR₁₂ R₁) (CR₁₂ R₂) :=
  mkCostedReduction_eq
    (by dsimp only [coinBranchRed, castCkaR, castCkaC, castCkaE]
        rw [hCoin, castCkaC_renameM, castCkaC_renameM])
    (by dsimp only [coinBranchRed, castCkaR, castCkaC, castCkaE]
        rw [castCkaC_renameM, castCkaC_renameM])
    (by dsimp only [coinBranchRed, castCkaR, castCkaC, castCkaE]
        rw [castCkaC_renameM, castCkaC_renameM])

end PairCast

end GeniusCast

end Computational.Proofs.WordRAM.Session.DynSpkRegimeIdsBase

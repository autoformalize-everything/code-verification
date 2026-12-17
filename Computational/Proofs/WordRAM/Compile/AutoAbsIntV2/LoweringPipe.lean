/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`AutoOKRel`, `AutoOKRelAcc` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
-- proof-setup: allow-public-import (`cDepth` in exported signatures)
public import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
-- proof-setup: allow-public-import (`advQuerySitesAux`, `advHaltSitesAux` in exported signatures)
public import Computational.Proofs.WordRAM.Link.TransducerLink2
-- proof-setup: allow-public-import (`AstCostSpec`, `astExprM`, `astCompM` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
-- proof-setup: allow-public-import (`ExtCodeC`, `compLen`, `compileComp` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CompCompile
-- proof-setup: allow-public-import (`PhaseCode`, `compilePhase` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CompileRed
-- proof-setup: allow-public-import (`exprOpW`, `compOpW` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
-- proof-setup: allow-public-import (`exprLitW`, `compLitW`, `exprNodes`, `compNodes`)
public import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Composable Lowering Pipeline Transport (`Compile/AutoAbsIntV2/LoweringPipe`, untrusted). -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe

open OracleComp OracleSpec
open _root_.MainSecurity (RAMProgram)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty bits)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompM_reSampC astExprM)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoOKRelAcc)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compileComp)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprLen)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (gsupp_query_iff
  mem_gsupp_bind_iff mem_gsupp_pure_iff)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW gsupp wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cDepth)

/-! ## §1. Static Metric Specs & Site-Count Bridge -/

section StaticMetrics

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def compOpWSpec (opW : O.Op → Nat) : AstCostSpec S O I where cOp := opW

theorem astExprM_compOpWSpec (opW : O.Op → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (I := I) (compOpWSpec opW) e = exprOpW opW e := fun e => by
  induction e <;> simp_all only [astExprM, exprOpW, compOpWSpec, Nat.zero_add]

theorem astCompM_compOpWSpec (opW : O.Op → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (compOpWSpec opW) c = compOpW opW c := fun c => by
  induction c <;> simp_all only [astCompM, compOpW, astExprM_compOpWSpec] <;>
    simp only [compOpWSpec, Nat.zero_add]

@[expose] def compLitWSpec : AstCostSpec S O I where
  cNat n := 2 * bits n + 2; cMulK k := 2 * bits k + 2; cDivK k := 2 * bits k + 2
  cModK k := 2 * bits k + 2; cAppendL k := 2 * bits k + 2; cFindB k := 2 * bits k + 2
  cAnyB k := 2 * bits k + 2; cMapB k := 2 * bits k + 2; cFoldrB k := 2 * bits k + 2
  cIter k := 2 * bits k + 2; cFindM k := 2 * bits k + 2; cAnyM k := 2 * bits k + 2
  cMapM k := 2 * bits k + 2; cConsumeFirstM k := 2 * bits k + 2; cFoldM k := 2 * bits k + 2

theorem astExprM_compLitWSpec :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (I := I) compLitWSpec e = exprLitW e := fun e => by
  induction e <;> simp_all only [astExprM, exprLitW, compLitWSpec, Nat.zero_add]

theorem astCompM_compLitWSpec :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM compLitWSpec c = compLitW c := fun c => by
  induction c <;> simp_all only [astCompM, compLitW, astExprM_compLitWSpec] <;>
    simp only [compLitWSpec, Nat.zero_add]

@[expose] def compNodesSpec : AstCostSpec S O I where
  cVar := 1; cUnit := 1; cBool := 1; cNat _ := 1; cNone := 1; cNil := 1
  cOp _ := 1; cNot := 1; cFst := 1; cSnd := 1; cInl := 1; cInr := 1
  cSome := 1; cLen := 1; cTconst := 1; cMulK _ := 1; cDivK _ := 1; cModK _ := 1
  cAdd := 1; cSub := 1; cLt := 1; cEqN := 1; cAnd := 1; cPair := 1
  cCons := 1; cTake := 1; cTget := 1; cLetE := 1; cAppendL _ := 1
  cFindB _ := 1; cAnyB _ := 1; cMapB _ := 1; cIte := 1; cCaseOpt := 1
  cCaseSum := 1; cTset := 1; cFoldrB _ := 1; cRet := 1; cBind := 1
  cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1; cSample _ := 1; cQuery _ := 1
  cIter _ := 1; cFindM _ := 1; cAnyM _ := 1; cMapM _ := 1
  cConsumeFirstM _ := 1; cFoldM _ := 1

theorem astExprM_compNodesSpec :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (I := I) compNodesSpec e = exprNodes e := fun e => by
  induction e <;> simp_all only [astExprM, exprNodes, compNodesSpec]

theorem astCompM_compNodesSpec :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM compNodesSpec c = compNodes c := fun c => by
  induction c <;> simp_all only [astCompM, compNodes, astExprM_compNodesSpec] <;> rfl

structure ExtLenDom (E : ExtCode O) (EC : ExtCodeC O I) (sp : AstCostSpec S O I) : Prop where
  leVar : 6 ≤ sp.cVar
  leUnit : 4 ≤ sp.cUnit
  leBool : 4 ≤ sp.cBool
  leNat : ∀ n, 4 ≤ sp.cNat n
  leNone : 4 ≤ sp.cNone
  leNil : 11 ≤ sp.cNil
  leAdd : 10 ≤ sp.cAdd
  leSub : 10 ≤ sp.cSub
  leMulK : ∀ k, 8 ≤ sp.cMulK k
  leDivK : ∀ k, 8 ≤ sp.cDivK k
  leModK : ∀ k, 8 ≤ sp.cModK k
  leLt : 11 ≤ sp.cLt
  leEqN : 15 ≤ sp.cEqN
  leNot : 8 ≤ sp.cNot
  leAnd : 10 ≤ sp.cAnd
  leIte : 6 ≤ sp.cIte
  lePair : 18 ≤ sp.cPair
  leFst : 9 ≤ sp.cFst
  leSnd : 9 ≤ sp.cSnd
  leInl : 16 ≤ sp.cInl
  leInr : 16 ≤ sp.cInr
  leSome : 16 ≤ sp.cSome
  leCaseOpt : 21 ≤ sp.cCaseOpt
  leCaseSum : 39 ≤ sp.cCaseSum
  leLetE : 6 ≤ sp.cLetE
  leCons : 28 ≤ sp.cCons
  leLen : 5 ≤ sp.cLen
  leTake : 19 ≤ sp.cTake
  leAppendL : ∀ k, 37 ≤ sp.cAppendL k
  leTconst : 13 ≤ sp.cTconst
  leTget : 26 ≤ sp.cTget
  leTset : 52 ≤ sp.cTset
  leOp : ∀ o la, E.opLen o la ≤ sp.cOp o + la
  leFindB : ∀ k ll lp, E.findBLen k ll lp ≤ sp.cFindB k + ll + lp
  leAnyB : ∀ k ll lp, E.anyBLen k ll lp ≤ sp.cAnyB k + ll + lp
  leMapB : ∀ k ll lf, E.mapBLen k ll lf ≤ sp.cMapB k + ll + lf
  leFoldrB : ∀ k ll lz lf, E.foldrBLen k ll lz lf ≤ sp.cFoldrB k + ll + lz + lf
  leBind : 6 ≤ sp.cBind
  leCIte : ∀ lb lc ld, EC.iteLen lb lc ld ≤ sp.cCIte + lb + lc + ld
  leCCaseOpt : ∀ le ln ls, EC.caseOptLen le ln ls ≤ sp.cCCaseOpt + le + ln + ls
  leCCaseSum : ∀ le ll lr, EC.caseSumLen le ll lr ≤ sp.cCCaseSum + le + ll + lr
  leSample : ∀ s le, EC.sampleLen s le ≤ sp.cSample s + le
  leQuery : ∀ g le, EC.queryLen g le ≤ sp.cQuery g + le
  leIter : ∀ k le lb, EC.iterLen k le lb ≤ sp.cIter k + le + lb
  leFindM : ∀ k ll lp, EC.findMLen k ll lp ≤ sp.cFindM k + ll + lp
  leAnyM : ∀ k ll lp, EC.anyMLen k ll lp ≤ sp.cAnyM k + ll + lp
  leMapM : ∀ k ll lf, EC.mapMLen k ll lf ≤ sp.cMapM k + ll + lf
  leConsumeFirstM : ∀ k ll lp lm, EC.consumeFirstMLen k ll lp lm ≤ sp.cConsumeFirstM k + ll + lp + lm
  leFoldM : ∀ k ll lz lf, EC.foldMLen k ll lz lf ≤ sp.cFoldM k + ll + lz + lf

theorem exprLen_le_astExprM {E : ExtCode O} {EC : ExtCodeC O I} {sp : AstCostSpec S O I}
    (hD : ExtLenDom E EC sp) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprLen E e ≤ astExprM sp e := by
  intro Γ t e
  have ⟨_, _, _, h4, _, _, _, _, h9, h10, h11, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    h29, _, _, _, h33, h34, h35, h36, h37, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hD
  induction e with
  | nat n => exact h4 n
  | mulK k _ _ => have := h9 k; dsimp only [exprLen, astExprM]; omega
  | divK k _ _ => have := h10 k; dsimp only [exprLen, astExprM]; omega
  | modK k _ _ => have := h11 k; dsimp only [exprLen, astExprM]; omega
  | appendL k _ _ _ _ => have := h29 k; dsimp only [exprLen, astExprM]; omega
  | op o a _ => have := h33 o (exprLen E a); dsimp only [exprLen, astExprM]; omega
  | findB k l p _ _ => have := h34 k (exprLen E l) (exprLen E p); dsimp only [exprLen, astExprM]; omega
  | anyB k l p _ _ => have := h35 k (exprLen E l) (exprLen E p); dsimp only [exprLen, astExprM]; omega
  | mapB k l f _ _ => have := h36 k (exprLen E l) (exprLen E f); dsimp only [exprLen, astExprM]; omega
  | foldrB k l z f _ _ _ => have := h37 k (exprLen E l) (exprLen E z) (exprLen E f); dsimp only [exprLen, astExprM]; omega
  | _ => dsimp only [exprLen, astExprM]; omega

theorem compLen_le_astCompM {E : ExtCode O} {EC : ExtCodeC O I} {sp : AstCostSpec S O I}
    (hD : ExtLenDom E EC sp) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compLen E EC c ≤ astCompM sp c := by
  intro Γ t c; have hE := @exprLen_le_astExprM _ _ _ _ _ _ _ _ hD
  induction c with
  | ret e => have := hE e; simp only [compLen, compileComp.compLen, astCompM]; omega
  | bind c k _ _ => have := hD.leBind; simp only [compLen, compileComp.compLen, astCompM] at *; omega
  | ite b c d _ _ =>
      have := hE b; have := hD.leCIte (exprLen E b) (compLen E EC c) (compLen E EC d)
      simp only [compLen, compileComp.compLen, astCompM] at *; omega
  | caseOpt e n s _ _ =>
      have := hE e; have := hD.leCCaseOpt (exprLen E e) (compLen E EC n) (compLen E EC s)
      simp only [compLen, compileComp.compLen, astCompM] at *; omega
  | caseSum e l r _ _ =>
      have := hE e; have := hD.leCCaseSum (exprLen E e) (compLen E EC l) (compLen E EC r)
      simp only [compLen, compileComp.compLen, astCompM] at *; omega
  | sample s e =>
      have := hE e; have := hD.leSample s (exprLen E e)
      simp only [compLen, compileComp.compLen, astCompM] at *; omega
  | query g e =>
      have := hE e; have := hD.leQuery g (exprLen E e)
      simp only [compLen, compileComp.compLen, astCompM] at *; omega
  | iter k e b _ =>
      have := hE e; have := hD.leIter k (exprLen E e) (compLen E EC b)
      simp only [compLen, compileComp.compLen, astCompM] at *; omega
  | findM k l p _ =>
      have := hE l; have := hD.leFindM k (exprLen E l) (compLen E EC p)
      simp only [compLen, compileComp.compLen, astCompM] at *; omega
  | anyM k l p _ =>
      have := hE l; have := hD.leAnyM k (exprLen E l) (compLen E EC p)
      simp only [compLen, compileComp.compLen, astCompM] at *; omega
  | mapM k l f _ =>
      have := hE l; have := hD.leMapM k (exprLen E l) (compLen E EC f)
      simp only [compLen, compileComp.compLen, astCompM] at *; omega
  | consumeFirstM k l p m _ =>
      have := hE l; have := hE m
      have := hD.leConsumeFirstM k (exprLen E l) (compLen E EC p) (exprLen E m)
      simp only [compLen, compileComp.compLen, astCompM] at *; omega
  | foldM k l z f _ =>
      have := hE l; have := hE z
      have := hD.leFoldM k (exprLen E l) (exprLen E z) (compLen E EC f)
      simp only [compLen, compileComp.compLen, astCompM] at *; omega

@[expose] def countQuery {r : ℕ} : RAMProgram r → ℕ
  | [] => 0 | .query _ _ _ _ :: rest => countQuery rest + 1 | _ :: rest => countQuery rest

@[expose] def countHalt {r : ℕ} : RAMProgram r → ℕ
  | [] => 0 | .halt _ _ :: rest => countHalt rest + 1 | _ :: rest => countHalt rest

theorem countQuery_append {r : ℕ} (xs ys : RAMProgram r) :
    countQuery (xs ++ ys) = countQuery xs + countQuery ys := by
  induction xs with | nil => simp [countQuery] | cons x _ ih => cases x <;> simp [countQuery, ih, Nat.add_right_comm]

theorem countHalt_append {r : ℕ} (xs ys : RAMProgram r) :
    countHalt (xs ++ ys) = countHalt xs + countHalt ys := by
  induction xs with | nil => simp [countHalt] | cons x _ ih => cases x <;> simp [countHalt, ih, Nat.add_right_comm]

theorem advQuerySitesAux_length_eq_countQuery {r : ℕ} :
    ∀ (pc : ℕ) (xs : RAMProgram r), (advQuerySitesAux pc xs).length = countQuery xs
  | _, [] => rfl
  | pc, x :: rest => by
      have ih := advQuerySitesAux_length_eq_countQuery (pc + 1) rest
      cases x <;> simp only [advQuerySitesAux, countQuery, List.length_cons, ih]

theorem advHaltSitesAux_length_eq_countHalt {r : ℕ} :
    ∀ (pc : ℕ) (xs : RAMProgram r), (advHaltSitesAux pc xs).length = countHalt xs
  | _, [] => rfl
  | pc, x :: rest => by
      have ih := advHaltSitesAux_length_eq_countHalt (pc + 1) rest
      cases x <;> simp only [advHaltSitesAux, countHalt, List.length_cons, ih]

@[expose] def qSitesSpec (qPer : I.Tag → ℕ) : AstCostSpec S O I where cQuery := qPer
@[expose] def hSitesSpec (hPer : I.Tag → ℕ) : AstCostSpec S O I where cQuery := hPer

structure CompSiteBound (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (spQ spH : AstCostSpec S O I) : Prop where
  qBound : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (offs : List ℕ) (dst o : ℕ),
    countQuery (compileComp w E EC c offs dst o) ≤ astCompM spQ c
  hBound : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (offs : List ℕ) (dst o : ℕ),
    countHalt (compileComp w E EC c offs dst o) ≤ astCompM spH c

theorem compilePhase_qSites_le {w : ℕ} {E : ExtCode O} {EC : ExtCodeC O I}
    {spQ spH : AstCostSpec S O I} (hB : CompSiteBound w E EC spQ spH) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) {qCap : ℕ}
    (hq : countQuery pc.pre + astCompM spQ cm + countQuery pc.suf ≤ qCap) :
    (advQuerySitesAux 0 (compilePhase w E EC pc cm)).length ≤ qCap := by
  rw [advQuerySitesAux_length_eq_countQuery]
  simp only [compilePhase, phaseProg, countQuery_append, countQuery, Nat.add_zero]
  have := hB.qBound cm pc.offs pc.dst pc.pre.length; omega

theorem compilePhase_hSites_le {w : ℕ} {E : ExtCode O} {EC : ExtCodeC O I}
    {spQ spH : AstCostSpec S O I} (hB : CompSiteBound w E EC spQ spH) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) {hCap : ℕ}
    (hh : countHalt pc.pre + astCompM spH cm + countHalt pc.suf + 1 ≤ hCap) :
    (advHaltSitesAux 0 (compilePhase w E EC pc cm)).length ≤ hCap := by
  rw [advHaltSitesAux_length_eq_countHalt]
  simp only [compilePhase, phaseProg, countHalt_append, countHalt, Nat.zero_add]
  have := hB.hBound cm pc.offs pc.dst pc.pre.length; omega

end StaticMetrics

/-! ## §2. Generalized Composable `PipeBundle` & 1-Shot Transport -/

section PipeBundleDef

structure PipeBundle (S₁ S₂ : Sig) (O₁ : Ops S₁) (O₂ : Ops S₂)
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    (I₁ : Iface S₁ T₁) (I₂ : Iface S₂ T₂) where
  Pre : ∀ {Γ : List (Ty S₁)} {t : Ty S₁}, Comp O₁ I₁ Γ t → Prop
  mapCtx : List (Ty S₁) → List (Ty S₂)
  mapTy : Ty S₁ → Ty S₂
  mapEnv : ∀ {Γ : List (Ty S₁)}, Env Γ → Env (mapCtx Γ)
  mapVal : ∀ (t : Ty S₁), t.denote → (mapTy t).denote
  liftComp : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t), Pre c →
    Comp O₂ I₂ (mapCtx Γ) (mapTy t)
  pullAns : AnsPred I₂ → AnsPred I₁
  pullQDom : (∀ g : I₂.Tag, (I₂.dom g).denote → Prop) → (∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
  pullSiteD : SiteD O₂ I₂ → SiteD O₁ I₁
  pullAst : AstCostSpec S₂ O₂ I₂ → AstCostSpec S₁ O₁ I₁
  EncRel : ℕ → ((b : S₁.Base) → S₁.den b → List Bool) → ((b : S₂.Base) → S₂.den b → List Bool) → Prop
  fitQ : ℕ → ((b : S₁.Base) → S₁.den b → List Bool) → ((b : S₂.Base) → S₂.den b → List Bool) →
    ∀ g : I₁.Tag, (I₁.dom g).denote → Prop := fun _ _ _ _ _ => True
  depthMul : ℕ := 1
  depthAdd : ℕ := 0
  pullQWt : (I₂.Tag → ℕ) → (I₂.smp.Samp → ℕ) → (I₁.Tag → ℕ)
  pullSWt : (I₂.Tag → ℕ) → (I₂.smp.Samp → ℕ) → (I₁.smp.Samp → ℕ)
  envFitsW_transport : ∀ {w : ℕ} {enc₁ : (b : S₁.Base) → S₁.den b → List Bool}
    {enc₂ : (b : S₂.Base) → S₂.den b → List Bool} {Γ : List (Ty S₁)}, EncRel w enc₁ enc₂ →
    ∀ (ρ : Env Γ), EnvFitsW w enc₁ ρ → EnvFitsW w enc₂ (mapEnv ρ)
  gsupp_transport : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (A₂ : AnsPred I₂)
    (c : Comp O₁ I₁ Γ t) (hp : Pre c) (ρ : Env Γ) (y₂ : (mapTy t).denote),
    y₂ ∈ gsupp I₂ A₂ (wireEval (liftComp c hp) (mapEnv ρ)) →
    ∃ y₁ ∈ gsupp I₁ (pullAns A₂) (wireEval c ρ), y₂ = mapVal t y₁
  compFitsW_transport : ∀ {w : ℕ} {enc₁ : (b : S₁.Base) → S₁.den b → List Bool}
    {enc₂ : (b : S₂.Base) → S₂.den b → List Bool} {Γ : List (Ty S₁)} {t : Ty S₁},
    EncRel w enc₁ enc₂ → ∀ (A₂ : AnsPred I₂) (c : Comp O₁ I₁ Γ t) (hp : Pre c) (ρ : Env Γ),
    EnvFitsW w enc₁ ρ → compFitsW w enc₁ (pullAns A₂) c ρ →
    compQFit (pullAns A₂) (fitQ w enc₁ enc₂) c ρ →
    compFitsW w enc₂ A₂ (liftComp c hp) (mapEnv ρ)
  compQFit_transport : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (A₂ : AnsPred I₂)
    (Q₂ : ∀ g : I₂.Tag, (I₂.dom g).denote → Prop) (c : Comp O₁ I₁ Γ t) (hp : Pre c) (ρ : Env Γ),
    compQFit (pullAns A₂) (pullQDom Q₂) c ρ → compQFit A₂ Q₂ (liftComp c hp) (mapEnv ρ)
  dynX_transport : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (A₂ : AnsPred I₂) (W₂ : SiteD O₂ I₂)
    (c : Comp O₁ I₁ Γ t) (hp : Pre c) (ρ : Env Γ),
    dynX A₂ W₂ (liftComp c hp) (mapEnv ρ) ≤ dynX (pullAns A₂) (pullSiteD W₂) c ρ
  astCompM_transport : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (sp₂ : AstCostSpec S₂ O₂ I₂)
    (c : Comp O₁ I₁ Γ t) (hp : Pre c), astCompM sp₂ (liftComp c hp) ≤ astCompM (pullAst sp₂) c
  cDepth_transport : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : Pre c),
    cDepth (liftComp c hp) ≤ depthMul * cDepth c + depthAdd
  queries_transport : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (wt₂ : I₂.Tag → ℕ)
    (ws₂ : I₂.smp.Samp → ℕ) (c : Comp O₁ I₁ Γ t) (hp : Pre c),
    (liftComp c hp).queries wt₂ ws₂ ≤ c.queries (pullQWt wt₂ ws₂) (pullSWt wt₂ ws₂)

theorem compQFit_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q₁ g x → Q₂ g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q₁ c ρ → compQFit A Q₂ c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g e, ρ, h => hQ g (e.eval ρ) h
  | _, _, .bind c k, ρ, h => ⟨compQFit_mono hQ c ρ h.1, fun x hx => compQFit_mono hQ k (.cons x ρ) (h.2 x hx)⟩
  | _, _, .ite _ c d, ρ, h => by
      dsimp only [compQFit] at h ⊢; split_ifs at h ⊢ <;> [exact compQFit_mono hQ c ρ h; exact compQFit_mono hQ d ρ h]
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [compQFit] at h ⊢; cases he : e.eval ρ <;> rw [he] at h
      · exact compQFit_mono hQ n ρ h
      · exact compQFit_mono hQ s (.cons _ ρ) h
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [compQFit] at h ⊢; cases he : e.eval ρ <;> rw [he] at h
      · exact compQFit_mono hQ l (.cons _ ρ) h
      · exact compQFit_mono hQ r (.cons _ ρ) h
  | _, _, .iter _ _ body, ρ, h => fun k hk a ha => compQFit_mono hQ body (.cons a ρ) (h k hk a ha)
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h
  | _, _, .mapM _ _ p, ρ, h | _, _, .consumeFirstM _ _ p _, ρ, h => fun x hx => compQFit_mono hQ p (.cons x ρ) (h x hx)
  | _, _, .foldM _ _ _ f, ρ, h => fun k hk x hx acc hacc => compQFit_mono hQ f (.cons x (.cons acc ρ)) (h k hk x hx acc hacc)

theorem compQFit_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A (fun _ _ => True) c ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, ρ => ⟨compQFit_true A c ρ, fun x _ => compQFit_true A k (.cons x ρ)⟩
  | _, _, .ite _ c d, ρ => by dsimp only [compQFit]; split_ifs <;> [exact compQFit_true A c ρ; exact compQFit_true A d ρ]
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [compQFit]; cases e.eval ρ <;> [exact compQFit_true A n ρ; exact compQFit_true A s (.cons _ ρ)]
  | _, _, .caseSum e l r, ρ => by
      dsimp only [compQFit]; cases e.eval ρ <;> [exact compQFit_true A l (.cons _ ρ); exact compQFit_true A r (.cons _ ρ)]
  | _, _, .iter _ _ body, ρ => fun _ _ a _ => compQFit_true A body (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ
  | _, _, .mapM _ _ p, ρ | _, _, .consumeFirstM _ _ p _, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .foldM _ _ _ f, ρ => fun _ _ x _ acc _ => compQFit_true A f (.cons x (.cons acc ρ))

@[expose] def PipeBundle.id (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) : PipeBundle S S O O I I where
  Pre _ := True; mapCtx := _root_.id; mapTy := _root_.id; mapEnv := _root_.id
  mapVal _ := _root_.id; liftComp c _ := c; pullAns := _root_.id; pullQDom := _root_.id
  pullSiteD := _root_.id; pullAst := _root_.id; EncRel _ enc₁ enc₂ := enc₁ = enc₂
  pullQWt wt _ := wt; pullSWt _ ws := ws
  envFitsW_transport hEnc _ hE := hEnc ▸ hE
  gsupp_transport _ _ _ _ y hy := ⟨y, hy, rfl⟩
  compFitsW_transport hEnc _ _ _ _ _ hF _ := hEnc ▸ hF
  compQFit_transport _ _ _ _ _ hQ := hQ
  dynX_transport _ _ _ _ _ := le_rfl
  astCompM_transport _ _ _ := le_rfl
  cDepth_transport _ _ := by simp
  queries_transport _ _ _ _ := le_rfl

@[expose] def PipeBundle.comp {S₁ S₂ S₃ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {O₃ : Ops S₃}
    {ι₁ ι₂ ι₃ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {T₃ : OracleSpec ι₃}
    {I₁ : Iface S₁ T₁} {I₂ : Iface S₂ T₂} {I₃ : Iface S₃ T₃}
    (P₁ : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂) (P₂ : PipeBundle S₂ S₃ O₂ O₃ I₂ I₃) :
    PipeBundle S₁ S₃ O₁ O₃ I₁ I₃ where
  Pre c := ∃ hp₁ : P₁.Pre c, P₂.Pre (P₁.liftComp c hp₁)
  mapCtx Γ := P₂.mapCtx (P₁.mapCtx Γ)
  mapTy t := P₂.mapTy (P₁.mapTy t)
  mapEnv ρ := P₂.mapEnv (P₁.mapEnv ρ)
  mapVal t x := P₂.mapVal (P₁.mapTy t) (P₁.mapVal t x)
  liftComp c hp := P₂.liftComp (P₁.liftComp c hp.1) hp.2
  pullAns A₃ := P₁.pullAns (P₂.pullAns A₃)
  pullQDom Q₃ := P₁.pullQDom (P₂.pullQDom Q₃)
  pullSiteD W₃ := P₁.pullSiteD (P₂.pullSiteD W₃)
  pullAst sp₃ := P₁.pullAst (P₂.pullAst sp₃)
  EncRel w enc₁ enc₃ := ∃ enc₂, P₁.EncRel w enc₁ enc₂ ∧ P₂.EncRel w enc₂ enc₃
  fitQ w enc₁ enc₃ g x := ∀ enc₂, P₁.EncRel w enc₁ enc₂ → P₂.EncRel w enc₂ enc₃ →
    P₁.fitQ w enc₁ enc₂ g x ∧ P₁.pullQDom (P₂.fitQ w enc₂ enc₃) g x
  depthMul := P₂.depthMul * P₁.depthMul
  depthAdd := P₂.depthMul * P₁.depthAdd + P₂.depthAdd
  pullQWt wt₃ ws₃ := P₁.pullQWt (P₂.pullQWt wt₃ ws₃) (P₂.pullSWt wt₃ ws₃)
  pullSWt wt₃ ws₃ := P₁.pullSWt (P₂.pullQWt wt₃ ws₃) (P₂.pullSWt wt₃ ws₃)
  envFitsW_transport := fun ⟨_, hE₁, hE₂⟩ ρ hEnv =>
    P₂.envFitsW_transport hE₂ (P₁.mapEnv ρ) (P₁.envFitsW_transport hE₁ ρ hEnv)
  gsupp_transport A₃ c hp ρ y₃ hy₃ := by
    obtain ⟨y₂, hy₂, rfl⟩ := P₂.gsupp_transport A₃ (P₁.liftComp c hp.1) hp.2 (P₁.mapEnv ρ) y₃ hy₃
    obtain ⟨y₁, hy₁, rfl⟩ := P₁.gsupp_transport (P₂.pullAns A₃) c hp.1 ρ y₂ hy₂
    exact ⟨y₁, hy₁, rfl⟩
  compFitsW_transport := fun ⟨enc₂, hE₁, hE₂⟩ A₃ c hp ρ hEnv hF hQF =>
    P₂.compFitsW_transport hE₂ A₃ (P₁.liftComp c hp.1) hp.2 (P₁.mapEnv ρ)
      (P₁.envFitsW_transport hE₁ ρ hEnv)
      (P₁.compFitsW_transport hE₁ (P₂.pullAns A₃) c hp.1 ρ hEnv hF
        (compQFit_mono (fun _ _ h => (h enc₂ hE₁ hE₂).1) c ρ hQF))
      (P₁.compQFit_transport (P₂.pullAns A₃) (P₂.fitQ _ enc₂ _) c hp.1 ρ
        (compQFit_mono (fun _ _ h => (h enc₂ hE₁ hE₂).2) c ρ hQF))
  compQFit_transport A₃ Q₃ c hp ρ hQ :=
    P₂.compQFit_transport A₃ Q₃ (P₁.liftComp c hp.1) hp.2 (P₁.mapEnv ρ)
      (P₁.compQFit_transport (P₂.pullAns A₃) (P₂.pullQDom Q₃) c hp.1 ρ hQ)
  dynX_transport A₃ W₃ c hp ρ :=
    (P₂.dynX_transport A₃ W₃ (P₁.liftComp c hp.1) hp.2 (P₁.mapEnv ρ)).trans
      (P₁.dynX_transport (P₂.pullAns A₃) (P₂.pullSiteD W₃) c hp.1 ρ)
  astCompM_transport sp₃ c hp :=
    (P₂.astCompM_transport sp₃ (P₁.liftComp c hp.1) hp.2).trans
      (P₁.astCompM_transport (P₂.pullAst sp₃) c hp.1)
  cDepth_transport c hp := by
    have h2 := P₂.cDepth_transport (P₁.liftComp c hp.1) hp.2
    have h1 := P₁.cDepth_transport c hp.1
    have h3 : P₂.depthMul * cDepth (P₁.liftComp c hp.1) ≤
        P₂.depthMul * (P₁.depthMul * cDepth c + P₁.depthAdd) := by bound_solve
    have hmul : P₂.depthMul * (P₁.depthMul * cDepth c + P₁.depthAdd) =
        P₂.depthMul * P₁.depthMul * cDepth c + P₂.depthMul * P₁.depthAdd := by nat_ring
    omega
  queries_transport wt₃ ws₃ c hp :=
    (P₂.queries_transport wt₃ ws₃ (P₁.liftComp c hp.1) hp.2).trans
      (P₁.queries_transport (P₂.pullQWt wt₃ ws₃) (P₂.pullSWt wt₃ ws₃) c hp.1)

namespace PipeBundle

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
  {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {I₁ : Iface S₁ T₁} {I₂ : Iface S₂ T₂}

theorem autoOKRelAcc_of_source (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {w : ℕ} {enc₁ : (b : S₁.Base) → S₁.den b → List Bool}
    {enc₂ : (b : S₂.Base) → S₂.den b → List Bool} (hEnc : P.EncRel w enc₁ enc₂)
    {A₂ : AnsPred I₂} {Q₂ : ∀ g : I₂.Tag, (I₂.dom g).denote → Prop}
    {W₂ : SiteD O₂ I₂} {base₁ : BaseAbs S₁ enc₁} {base₂ : BaseAbs S₂ enc₂}
    {Γ : List (Ty S₁)} {t : Ty S₁} {Δ₁ : AbsEnv base₁ Γ} {Rel₁ : Env Γ → Prop}
    {Δ₂ : AbsEnv base₂ (P.mapCtx Γ)} {Rel₂ : Env (P.mapCtx Γ) → Prop}
    {c : Comp O₁ I₁ Γ t} (hp : P.Pre c) {res₁ : AbsVal base₁ t} {Post₁ : Env Γ → t.denote → Prop}
    {res₂ : AbsVal base₂ (P.mapTy t)} {Post₂ : Env (P.mapCtx Γ) → (P.mapTy t).denote → Prop}
    {acc work : ℕ}
    (hPullEnv : ∀ ρ₂ : Env (P.mapCtx Γ), EnvFitsW w enc₂ ρ₂ → AbsEnv.Sat base₂ w Δ₂ ρ₂ → Rel₂ ρ₂ →
      ∃ ρ₁ : Env Γ, ρ₂ = P.mapEnv ρ₁ ∧ EnvFitsW w enc₁ ρ₁ ∧ AbsEnv.Sat base₁ w Δ₁ ρ₁ ∧ Rel₁ ρ₁)
    (hVal : ∀ (ρ₁ : Env Γ) (y₁ : t.denote),
      AbsVal.Sat base₁ w t res₁ y₁ → Post₁ ρ₁ y₁ →
      AbsVal.Sat base₂ w (P.mapTy t) res₂ (P.mapVal t y₁) ∧ Post₂ (P.mapEnv ρ₁) (P.mapVal t y₁))
    (hAuto : AutoOKRelAcc w enc₁ base₁ (P.pullAns A₂)
      (fun g x => P.pullQDom Q₂ g x ∧ P.fitQ w enc₁ enc₂ g x) (P.pullSiteD W₂)
      Δ₁ Rel₁ c res₁ Post₁ acc work) :
    AutoOKRelAcc w enc₂ base₂ A₂ Q₂ W₂ Δ₂ Rel₂ (P.liftComp c hp) res₂ Post₂ acc work := by
  intro ρ₂ hEnv₂ hSat₂ hRel₂
  obtain ⟨ρ₁, rfl, hEnv₁, hSat₁, hRel₁⟩ := hPullEnv ρ₂ hEnv₂ hSat₂ hRel₂
  obtain ⟨hFits, hOut, hQBoth, hDyn⟩ := hAuto ρ₁ hEnv₁ hSat₁ hRel₁
  refine ⟨P.compFitsW_transport hEnc A₂ c hp ρ₁ hEnv₁ hFits (compQFit_mono (fun _ _ h => h.2) c ρ₁ hQBoth),
    fun y₂ hy₂ => by
      obtain ⟨y₁, hy₁, rfl⟩ := P.gsupp_transport A₂ c hp ρ₁ y₂ hy₂
      obtain ⟨hsat, hpost⟩ := hOut y₁ hy₁; exact hVal ρ₁ y₁ hsat hpost,
    P.compQFit_transport A₂ Q₂ c hp ρ₁ (compQFit_mono (fun _ _ h => h.1) c ρ₁ hQBoth),
    by have := P.dynX_transport A₂ W₂ c hp ρ₁; bound_solve⟩

theorem compOpW_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂) (opW₂ : O₂.Op → ℕ)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : ℕ}
    (h : astCompM (P.pullAst (compOpWSpec opW₂)) c ≤ B) : compOpW opW₂ (P.liftComp c hp) ≤ B := by
  rw [← astCompM_compOpWSpec opW₂]; exact (P.astCompM_transport (compOpWSpec opW₂) c hp).trans h

theorem compLitW_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : ℕ}
    (h : astCompM (P.pullAst compLitWSpec) c ≤ B) : compLitW (P.liftComp c hp) ≤ B := by
  rw [← astCompM_compLitWSpec]; exact (P.astCompM_transport compLitWSpec c hp).trans h

theorem compNodes_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {B : ℕ}
    (h : astCompM (P.pullAst compNodesSpec) c ≤ B) : compNodes (P.liftComp c hp) ≤ B := by
  rw [← astCompM_compNodesSpec]; exact (P.astCompM_transport compNodesSpec c hp).trans h

theorem compLen_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {E₂ : ExtCode O₂} {EC₂ : ExtCodeC O₂ I₂} {sp₂ : AstCostSpec S₂ O₂ I₂}
    (hD : ExtLenDom E₂ EC₂ sp₂) {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t)
    (hp : P.Pre c) {B : ℕ} (h : astCompM (P.pullAst sp₂) c ≤ B) :
    compLen E₂ EC₂ (P.liftComp c hp) ≤ B :=
  (compLen_le_astCompM hD (P.liftComp c hp)).trans ((P.astCompM_transport sp₂ c hp).trans h)

theorem phase_qSites_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {w : ℕ} {E₂ : ExtCode O₂} {EC₂ : ExtCodeC O₂ I₂} {spQ spH : AstCostSpec S₂ O₂ I₂}
    (hB : CompSiteBound w E₂ EC₂ spQ spH) (pc : PhaseCode) {Γ : List (Ty S₁)} {t : Ty S₁}
    (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {qCap : ℕ}
    (hq : countQuery pc.pre + astCompM (P.pullAst spQ) c + countQuery pc.suf ≤ qCap) :
    (advQuerySitesAux 0 (compilePhase w E₂ EC₂ pc (P.liftComp c hp))).length ≤ qCap :=
  compilePhase_qSites_le hB pc (P.liftComp c hp)
    (by have := P.astCompM_transport spQ c hp; bound_solve)

theorem phase_hSites_transport (P : PipeBundle S₁ S₂ O₁ O₂ I₁ I₂)
    {w : ℕ} {E₂ : ExtCode O₂} {EC₂ : ExtCodeC O₂ I₂} {spQ spH : AstCostSpec S₂ O₂ I₂}
    (hB : CompSiteBound w E₂ EC₂ spQ spH) (pc : PhaseCode) {Γ : List (Ty S₁)} {t : Ty S₁}
    (c : Comp O₁ I₁ Γ t) (hp : P.Pre c) {hCap : ℕ}
    (hh : countHalt pc.pre + astCompM (P.pullAst spH) c + countHalt pc.suf + 1 ≤ hCap) :
    (advHaltSitesAux 0 (compilePhase w E₂ EC₂ pc (P.liftComp c hp))).length ≤ hCap :=
  compilePhase_hSites_le hB pc (P.liftComp c hp)
    (by have := P.astCompM_transport spH c hp; bound_solve)

end PipeBundle

end PipeBundleDef

/-! ## §3. `reSampC` Transport Primitives -/

section ReSampTransport

theorem cDepth_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), cDepth (reSampC f c) = cDepth c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by simp only [reSampC, cDepth, cDepth_reSampC f c, cDepth_reSampC f k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [reSampC, cDepth, cDepth_reSampC f c, cDepth_reSampC f d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp only [reSampC, cDepth, cDepth_reSampC f b]

@[expose] def unReSampAst {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {f : SampFn I} (sp : AstCostSpec S O (reSampI I f)) : AstCostSpec S O I where
  cVar := sp.cVar; cUnit := sp.cUnit; cBool := sp.cBool; cNat := sp.cNat; cOp := sp.cOp
  cNot := sp.cNot; cFst := sp.cFst; cSnd := sp.cSnd; cInl := sp.cInl; cInr := sp.cInr
  cSome := sp.cSome; cLen := sp.cLen; cTconst := sp.cTconst; cNone := sp.cNone; cNil := sp.cNil
  cMulK := sp.cMulK; cDivK := sp.cDivK; cModK := sp.cModK; cAdd := sp.cAdd; cSub := sp.cSub
  cLt := sp.cLt; cEqN := sp.cEqN; cAnd := sp.cAnd; cPair := sp.cPair; cCons := sp.cCons
  cTake := sp.cTake; cTget := sp.cTget; cLetE := sp.cLetE; cAppendL := sp.cAppendL
  cFindB := sp.cFindB; cAnyB := sp.cAnyB; cMapB := sp.cMapB; cIte := sp.cIte
  cCaseOpt := sp.cCaseOpt; cCaseSum := sp.cCaseSum; cTset := sp.cTset; cFoldrB := sp.cFoldrB
  cRet := sp.cRet; cBind := sp.cBind; cCIte := sp.cCIte; cCCaseOpt := sp.cCCaseOpt
  cCCaseSum := sp.cCCaseSum; cSample := sp.cSample; cQuery := sp.cQuery; cIter := sp.cIter
  cFindM := sp.cFindM; cAnyM := sp.cAnyM; cMapM := sp.cMapM; cConsumeFirstM := sp.cConsumeFirstM
  cFoldM := sp.cFoldM

theorem astCompM_reSampC_inv {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (sp : AstCostSpec S O (reSampI I f))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    astCompM sp (reSampC f c) = astCompM (unReSampAst sp) c :=
  astCompM_reSampC (unReSampAst sp) f c

@[expose] def unReSampSiteD {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {f : SampFn I} (W : SiteD O (reSampI I f)) : SiteD O I := ⟨W.f, W.s, W.q⟩

@[expose] def SampSuppSub {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) : Prop :=
  ∀ s x y, y ∈ support (f s x) → y ∈ support (I.smp.samp s x)

theorem gsupp_coins_eq_support_local {S : Sig} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (A : AnsPred I) {α : Type} (p : ProbComp α) :
    gsupp I A (simulateQ (wireCoins I) p) = support p := by
  refine Set.Subset.antisymm (gsupp_coins_subset A p) ?_
  induction p using OracleComp.inductionOn with
  | pure x =>
      intro y hy; rw [mem_support_pure_iff] at hy; subst hy; exact (mem_gsupp_pure_iff y y).2 rfl
  | query_bind u _ ih =>
      intro y hy; obtain ⟨v, -, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
      rw [simulateQ_query_bind, mem_gsupp_bind_iff]
      refine ⟨v, ?_, ih v hy⟩
      show (some v : Option (unifSpec.Range u)) ∈
        support (simulateQ (Computational.Proofs.WordRAM.Compile.Interface.ansGuard I A)
          (query (spec := unifSpec + wireSpec I) (.inl u))).run
      rw [simulateQ_HasQuery_query]
      simp only [Computational.Proofs.WordRAM.Compile.Interface.ansGuard, OptionT.run_lift,
        mem_support_bind_iff, mem_support_pure_iff]
      exact ⟨v, by simp, rfl⟩

theorem gsupp_reSampC_subset {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hSub : SampSuppSub f) (A : AnsPred (reSampI I f)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) (y : t.denote),
      y ∈ gsupp (reSampI I f) A (wireEval (reSampC f c) ρ) → y ∈ gsupp I A (wireEval c ρ) := by
  have hPure : ∀ {α : Type} (a y : α), y ∈ gsupp (reSampI I f) A (pure a) → y ∈ gsupp I A (pure a) :=
    fun a y h => (mem_gsupp_pure_iff a y).2 ((mem_gsupp_pure_iff a y).1 h)
  have hBind : ∀ {α β : Type} {oa₁ : OracleComp (unifSpec + wireSpec (reSampI I f)) α}
      {oa₂ : OracleComp (unifSpec + wireSpec I) α}
      {k₁ : α → OracleComp (unifSpec + wireSpec (reSampI I f)) β}
      {k₂ : α → OracleComp (unifSpec + wireSpec I) β},
      (∀ x, x ∈ gsupp (reSampI I f) A oa₁ → x ∈ gsupp I A oa₂) →
      (∀ x y, y ∈ gsupp (reSampI I f) A (k₁ x) → y ∈ gsupp I A (k₂ x)) → ∀ y,
      y ∈ gsupp (reSampI I f) A (oa₁ >>= k₁) → y ∈ gsupp I A (oa₂ >>= k₂) :=
    fun hoa hk y hy => by
      obtain ⟨x, hx, hyx⟩ := (mem_gsupp_bind_iff _ _ _).1 hy
      exact (mem_gsupp_bind_iff _ _ _).2 ⟨x, hoa x hx, hk x y hyx⟩
  intro Γ t c; induction c with
  | ret e => exact fun ρ y hy => hPure (e.eval ρ) y hy
  | sample s e =>
      intro ρ y hy
      change y ∈ gsupp (reSampI I f) A (simulateQ (wireCoins (reSampI I f)) (f s (e.eval ρ))) at hy
      change y ∈ gsupp I A (simulateQ (wireCoins I) (I.smp.samp s (e.eval ρ)))
      rw [gsupp_coins_eq_support_local (reSampI I f) A] at hy
      rw [gsupp_coins_eq_support_local I A]; exact hSub s (e.eval ρ) y hy
  | query g e =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      exact (gsupp_query_iff A g (e.eval ρ) y).2 ((gsupp_query_iff A g (e.eval ρ) y).1 hy)
  | bind _ _ ihc ihk => exact fun ρ y hy => hBind (ihc ρ) (fun x => ihk (.cons x ρ)) y hy
  | ite _ _ _ ihc ihd =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      split_ifs at hy ⊢ <;> [exact ihc ρ y hy; exact ihd ρ y hy]
  | caseOpt e _ _ ihn ihs =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      cases he : e.eval ρ <;> rw [he] at hy <;> [exact ihn ρ y hy; exact ihs (.cons _ ρ) y hy]
  | caseSum e _ _ ihl ihr =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      cases he : e.eval ρ <;> rw [he] at hy <;> [exact ihl (.cons _ ρ) y hy; exact ihr (.cons _ ρ) y hy]
  | iter n e _ ihb =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢; generalize e.eval ρ = x0 at hy ⊢
      induction n generalizing x0 y with
      | zero => exact hPure x0 y hy
      | succ _ ih => exact hBind (ihb (.cons x0 ρ)) (fun a y' => ih y' a) y hy
  | findM K l _ ihp =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure none y hy
      | cons x _ ih =>
          exact hBind (ihp (.cons x ρ))
            (fun b y' hy' => by cases b <;> [exact ih y' hy'; exact hPure (some x) y' hy']) y hy
  | anyM K l _ ihp =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure false y hy
      | cons x _ ih =>
          exact hBind (ihp (.cons x ρ))
            (fun b y' hy' => by cases b <;> [exact ih y' hy'; exact hPure true y' hy']) y hy
  | mapM K l _ ihf =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure [] y hy
      | cons x _ ih => exact hBind (ihf (.cons x ρ)) (fun y1 => hBind ih (fun ys => hPure (y1 :: ys))) y hy
  | consumeFirstM K l _ mk ihp =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢; generalize (l.eval ρ).take K = xs at hy ⊢
      induction xs generalizing y with
      | nil => exact hPure (false, []) y hy
      | cons x xs ih =>
          exact hBind (ihp (.cons x ρ)) (fun b => by
            cases b <;> [exact hBind ih (fun r => hPure (r.1, x :: r.2));
              exact hPure (true, mk.eval (.cons x ρ) :: xs)]) y hy
  | foldM K l z _ ihf =>
      intro ρ y hy; dsimp only [reSampC, wireEval] at hy ⊢
      generalize (l.eval ρ).take K = xs at hy ⊢; generalize z.eval ρ = z0 at hy ⊢
      induction xs generalizing z0 y with
      | nil => exact hPure z0 y hy
      | cons x _ ih => exact hBind (ihf (.cons x (.cons z0 ρ))) (fun a y' => ih y' a) y hy

private theorem gsupp_reSampC_iter_sub {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hSub : SampSuppSub f) (A : AnsPred (reSampI I f))
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (body : Comp O I (t :: Γ) t)
    (ρ : Env Γ) (k : ℕ) (a : t.denote) :
    a ∈ gsupp (reSampI I f) A
      (_root_.ReductionDsl.iterM (fun x => wireEval (reSampC f body) (.cons x ρ)) k (e.eval ρ)) →
    a ∈ gsupp I A (_root_.ReductionDsl.iterM (fun x => wireEval body (.cons x ρ)) k (e.eval ρ)) :=
  gsupp_reSampC_subset f hSub A (.iter k e body) ρ a

private theorem gsupp_reSampC_fold_sub {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hSub : SampSuppSub f) (A : AnsPred (reSampI I f))
    {Γ : List (Ty S)} {a u : Ty S} (l : Expr O Γ (.list a)) (z : Expr O Γ u)
    (body : Comp O I (a :: u :: Γ) u) (ρ : Env Γ) (k : ℕ) (acc : u.denote) :
    acc ∈ gsupp (reSampI I f) A
      (_root_.ReductionDsl.foldML (fun x b => wireEval (reSampC f body) (.cons x (.cons b ρ)))
        (z.eval ρ) ((l.eval ρ).take k)) →
    acc ∈ gsupp I A
      (_root_.ReductionDsl.foldML (fun x b => wireEval body (.cons x (.cons b ρ)))
        (z.eval ρ) ((l.eval ρ).take k)) := by
  simpa only [reSampC, wireEval, Expr.eval, List.take_take, min_self] using
    gsupp_reSampC_subset f hSub A (.foldM k (.take (.nat k) l) z body) ρ acc

theorem compFitsW_reSampC_of {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hSub : SampSuppSub f) {w : ℕ}
    {enc : (b : S.Base) → S.den b → List Bool} (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compFitsW w enc A c ρ → compFitsW w enc (I := reSampI I f) A (reSampC f c) ρ
  | _, _, .ret _, _, h | _, _, .query _ _, _, h => h
  | _, _, .sample s e, ρ, h => ⟨h.1, fun y hy => h.2 y (hSub s (e.eval ρ) y hy)⟩
  | _, _, .bind c k, ρ, h =>
      ⟨compFitsW_reSampC_of f hSub A c ρ h.1, fun x hx =>
        let ⟨hvf, hfk⟩ := h.2 x (gsupp_reSampC_subset f hSub A c ρ x hx)
        ⟨hvf, compFitsW_reSampC_of f hSub A k (.cons x ρ) hfk⟩⟩
  | _, _, .ite _ c d, ρ, h => by
      dsimp only [reSampC, compFitsW] at h ⊢; refine ⟨h.1, ?_⟩
      split_ifs at h ⊢ <;> [exact compFitsW_reSampC_of f hSub A c ρ h.2; exact compFitsW_reSampC_of f hSub A d ρ h.2]
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [reSampC, compFitsW] at h ⊢; refine ⟨h.1, ?_⟩
      cases he : e.eval ρ <;> (have h2 := h.2; rw [he] at h2) <;>
        [exact compFitsW_reSampC_of f hSub A n ρ h2; exact compFitsW_reSampC_of f hSub A s (.cons _ ρ) h2]
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [reSampC, compFitsW] at h ⊢; refine ⟨h.1, ?_⟩
      cases he : e.eval ρ <;> (have h2 := h.2; rw [he] at h2) <;>
        [exact compFitsW_reSampC_of f hSub A l (.cons _ ρ) h2; exact compFitsW_reSampC_of f hSub A r (.cons _ ρ) h2]
  | _, _, .iter _ e body, ρ, h =>
      ⟨h.1, h.2.1, fun k hk a ha =>
        let ⟨hvf, hfb⟩ := h.2.2 k hk a (gsupp_reSampC_iter_sub f hSub A e body ρ k a ha)
        ⟨hvf, compFitsW_reSampC_of f hSub A body (.cons a ρ) hfb⟩⟩
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h | _, _, .mapM _ _ p, ρ, h =>
      ⟨h.1, h.2.1, fun x hx => compFitsW_reSampC_of f hSub A p (.cons x ρ) (h.2.2 x hx)⟩
  | _, _, .consumeFirstM _ _ p _, ρ, h =>
      ⟨h.1, h.2.1, fun x hx => ⟨compFitsW_reSampC_of f hSub A p (.cons x ρ) (h.2.2 x hx).1, (h.2.2 x hx).2⟩⟩
  | _, _, .foldM _ l z body, ρ, h =>
      ⟨h.1, h.2.1, h.2.2.1, fun k hk x hx acc hacc =>
        let ⟨hvf, hfb⟩ := h.2.2.2 k hk x hx acc (gsupp_reSampC_fold_sub f hSub A l z body ρ k acc hacc)
        ⟨hvf, compFitsW_reSampC_of f hSub A body (.cons x (.cons acc ρ)) hfb⟩⟩

theorem compQFit_reSampC_of {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hSub : SampSuppSub f) (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q c ρ → compQFit (I := reSampI I f) A Q (reSampC f c) ρ
  | _, _, .ret _, _, h | _, _, .sample _ _, _, h | _, _, .query _ _, _, h => h
  | _, _, .bind c k, ρ, h =>
      ⟨compQFit_reSampC_of f hSub A Q c ρ h.1, fun x hx =>
        compQFit_reSampC_of f hSub A Q k (.cons x ρ) (h.2 x (gsupp_reSampC_subset f hSub A c ρ x hx))⟩
  | _, _, .ite _ c d, ρ, h => by
      dsimp only [reSampC, compQFit] at h ⊢
      split_ifs at h ⊢ <;> [exact compQFit_reSampC_of f hSub A Q c ρ h; exact compQFit_reSampC_of f hSub A Q d ρ h]
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [reSampC, compQFit] at h ⊢; cases he : e.eval ρ <;> rw [he] at h <;>
        [exact compQFit_reSampC_of f hSub A Q n ρ h; exact compQFit_reSampC_of f hSub A Q s (.cons _ ρ) h]
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [reSampC, compQFit] at h ⊢; cases he : e.eval ρ <;> rw [he] at h <;>
        [exact compQFit_reSampC_of f hSub A Q l (.cons _ ρ) h; exact compQFit_reSampC_of f hSub A Q r (.cons _ ρ) h]
  | _, _, .iter _ e body, ρ, h => fun k hk a ha =>
      compQFit_reSampC_of f hSub A Q body (.cons a ρ) (h k hk a (gsupp_reSampC_iter_sub f hSub A e body ρ k a ha))
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h
  | _, _, .mapM _ _ p, ρ, h | _, _, .consumeFirstM _ _ p _, ρ, h =>
      fun x hx => compQFit_reSampC_of f hSub A Q p (.cons x ρ) (h x hx)
  | _, _, .foldM _ l z body, ρ, h => fun k hk x hx acc hacc =>
      compQFit_reSampC_of f hSub A Q body (.cons x (.cons acc ρ))
        (h k hk x hx acc (gsupp_reSampC_fold_sub f hSub A l z body ρ k acc hacc))

theorem sSup_nat_mono {S₁ S₂ : Set ℕ} (hSub : ∀ a ∈ S₁, ∃ b ∈ S₂, a ≤ b) (hBdd : BddAbove S₂) :
    sSup S₁ ≤ sSup S₂ := by
  by_cases hne : S₁.Nonempty
  · exact csSup_le hne fun a ha => let ⟨b, hb, hab⟩ := hSub a ha; hab.trans (le_csSup hBdd hb)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, csSup_empty]; exact Nat.zero_le _

theorem dynX_reSampC_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (hSub : SampSuppSub f) (A : AnsPred I)
    (hfin : Computational.Proofs.WordRAM.Compile.GsuppFiniteA.GsuppFiniteAll I A)
    (W : SiteD O (reSampI I f)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      dynX (I := reSampI I f) A W (reSampC f c) ρ ≤ dynX A (unReSampSiteD W) c ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => le_rfl
  | _, _, .bind c k, ρ => by
      dsimp only [reSampC, dynX]
      exact Nat.add_le_add (dynX_reSampC_le f hSub A hfin W c ρ) (sSup_nat_mono
        (by rintro v ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, gsupp_reSampC_subset f hSub A c ρ x hx, rfl⟩,
          dynX_reSampC_le f hSub A hfin W k (.cons x ρ)⟩) (((hfin (wireEval c ρ)).image _).bddAbove))
  | _, _, .ite _ c d, ρ => by
      dsimp only [reSampC, dynX]; split_ifs
      · exact Nat.add_le_add_left (dynX_reSampC_le f hSub A hfin W c ρ) _
      · exact Nat.add_le_add_left (dynX_reSampC_le f hSub A hfin W d ρ) _
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [reSampC, dynX]; cases e.eval ρ with
      | none => exact Nat.add_le_add_left (dynX_reSampC_le f hSub A hfin W n ρ) _
      | some x => exact Nat.add_le_add_left (dynX_reSampC_le f hSub A hfin W s (.cons x ρ)) _
  | _, _, .caseSum e l r, ρ => by
      dsimp only [reSampC, dynX]; cases e.eval ρ with
      | inl x => exact Nat.add_le_add_left (dynX_reSampC_le f hSub A hfin W l (.cons x ρ)) _
      | inr y => exact Nat.add_le_add_left (dynX_reSampC_le f hSub A hfin W r (.cons y ρ)) _
  | _, _, .iter n e body, ρ => by
      dsimp only [reSampC, dynX]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left n (sSup_nat_mono ?_ ?_)) _
      · rintro v ⟨k, hk, a, ha, rfl⟩
        exact ⟨_, ⟨k, hk, a, gsupp_reSampC_iter_sub f hSub A e body ρ k a ha, rfl⟩,
          dynX_reSampC_le f hSub A hfin W body (.cons a ρ)⟩
      · refine Set.Finite.bddAbove ((Set.finite_Iio n).biUnion fun k _ =>
          (hfin (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ))).image
            (fun a => dynX A (unReSampSiteD W) body (.cons a ρ))) |>.mono ?_
        rintro v ⟨k, hk, a, ha, rfl⟩; exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩
  | _, _, .findM K l p, ρ | _, _, .anyM K l p, ρ | _, _, .mapM K l p, ρ => by
      dsimp only [reSampC, dynX]
      exact Nat.add_le_add_left (Computational.Proofs.WordRAM.Compile.DynSites.loopX_mono K
        (l.eval ρ) _ _ fun x _ => dynX_reSampC_le f hSub A hfin W p (.cons x ρ)) _
  | _, _, .consumeFirstM K l p _, ρ => by
      dsimp only [reSampC, dynX]
      exact Nat.add_le_add_left (Computational.Proofs.WordRAM.Compile.DynSites.loopX_mono K
        (l.eval ρ) _ _ fun x _ => Nat.add_le_add_right (dynX_reSampC_le f hSub A hfin W p (.cons x ρ)) _) _
  | _, _, .foldM K l z body, ρ => by
      dsimp only [reSampC, dynX]
      refine Nat.add_le_add_left (Nat.mul_le_mul_left K (sSup_nat_mono ?_ ?_)) _
      · rintro v ⟨k, hk, x, hx, acc, hacc, rfl⟩
        exact ⟨_, ⟨k, hk, x, hx, acc, gsupp_reSampC_fold_sub f hSub A l z body ρ k acc hacc, rfl⟩,
          dynX_reSampC_le f hSub A hfin W body (.cons x (.cons acc ρ))⟩
      · refine Set.Finite.bddAbove ((Set.finite_Iio K).biUnion fun k _ =>
          (List.finite_toSet ((l.eval ρ).take K)).biUnion fun x _ =>
            (hfin (_root_.ReductionDsl.foldML (fun a b => wireEval body (.cons a (.cons b ρ)))
              (z.eval ρ) ((l.eval ρ).take k))).image
              (fun acc => dynX A (unReSampSiteD W) body (.cons x (.cons acc ρ)))) |>.mono ?_
        rintro v ⟨k, hk, x, hx, acc, hacc, rfl⟩
        exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, hacc, rfl⟩)

end ReSampTransport

end Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.LoweringPipe

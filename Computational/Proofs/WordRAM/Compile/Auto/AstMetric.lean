/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`Expr.renameM`/`Comp.renameM` in exported signatures)
public import Computational.Proofs.ReductionDsl.MacroLift
-- proof-setup: allow-public-import (`Comp.inlR`/`RestQ`/`qFree` in exported signatures)
public import Computational.Proofs.ReductionDsl.OpQuery
-- proof-setup: allow-public-import (`Comp.inlR` in exported signatures)
public import Computational.Proofs.ReductionDsl.OpQueryRest
-- proof-setup: allow-public-import (`reSampC`/`reSampI` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.ReSamp
-- proof-setup: allow-public-import (`CompOps`/`ExprOps` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth

/-!
# Generic Additive & `qFree`-Aware AST Metric Engine (`Compile/Auto/AstMetric`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any Reduction-DSL signature `S`,
operator table `O`, and interface `I`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.AstMetric

open OracleSpec
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ qFree)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)

/-! ## §1. Parametric Additive AST Metric (`AstCostSpec`, `astExprM`, `astCompM`) -/

structure AstCostSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) where
  cVar : Nat := 0
  cUnit : Nat := 0
  cBool : Nat := 0
  cNat : Nat → Nat := fun _ => 0
  cOp : O.Op → Nat := fun _ => 0
  cNot : Nat := 0
  cFst : Nat := 0
  cSnd : Nat := 0
  cInl : Nat := 0
  cInr : Nat := 0
  cSome : Nat := 0
  cLen : Nat := 0
  cTconst : Nat := 0
  cNone : Nat := 0
  cNil : Nat := 0
  cMulK : Nat → Nat := fun _ => 0
  cDivK : Nat → Nat := fun _ => 0
  cModK : Nat → Nat := fun _ => 0
  cAdd : Nat := 0
  cSub : Nat := 0
  cLt : Nat := 0
  cEqN : Nat := 0
  cAnd : Nat := 0
  cPair : Nat := 0
  cCons : Nat := 0
  cTake : Nat := 0
  cTget : Nat := 0
  cLetE : Nat := 0
  cAppendL : Nat → Nat := fun _ => 0
  cFindB : Nat → Nat := fun _ => 0
  cAnyB : Nat → Nat := fun _ => 0
  cMapB : Nat → Nat := fun _ => 0
  cIte : Nat := 0
  cCaseOpt : Nat := 0
  cCaseSum : Nat := 0
  cTset : Nat := 0
  cFoldrB : Nat → Nat := fun _ => 0
  cRet : Nat := 0
  cBind : Nat := 0
  cCIte : Nat := 0
  cCCaseOpt : Nat := 0
  cCCaseSum : Nat := 0
  cSample : I.smp.Samp → Nat := fun _ => 0
  cQuery : I.Tag → Nat := fun _ => 0
  cIter : Nat → Nat := fun _ => 0
  cFindM : Nat → Nat := fun _ => 0
  cAnyM : Nat → Nat := fun _ => 0
  cMapM : Nat → Nat := fun _ => 0
  cConsumeFirstM : Nat → Nat := fun _ => 0
  cFoldM : Nat → Nat := fun _ => 0

structure AstCostSpec.ExprLe {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sp₁ sp₂ : AstCostSpec S O I) : Prop where
  leVar : sp₁.cVar ≤ sp₂.cVar
  leUnit : sp₁.cUnit ≤ sp₂.cUnit
  leBool : sp₁.cBool ≤ sp₂.cBool
  leNat : ∀ n, sp₁.cNat n ≤ sp₂.cNat n
  leNone : sp₁.cNone ≤ sp₂.cNone
  leNil : sp₁.cNil ≤ sp₂.cNil
  leOp : ∀ o, sp₁.cOp o ≤ sp₂.cOp o
  leNot : sp₁.cNot ≤ sp₂.cNot
  leFst : sp₁.cFst ≤ sp₂.cFst
  leSnd : sp₁.cSnd ≤ sp₂.cSnd
  leInl : sp₁.cInl ≤ sp₂.cInl
  leInr : sp₁.cInr ≤ sp₂.cInr
  leSome : sp₁.cSome ≤ sp₂.cSome
  leLen : sp₁.cLen ≤ sp₂.cLen
  leTconst : sp₁.cTconst ≤ sp₂.cTconst
  leMulK : ∀ k, sp₁.cMulK k ≤ sp₂.cMulK k
  leDivK : ∀ k, sp₁.cDivK k ≤ sp₂.cDivK k
  leModK : ∀ k, sp₁.cModK k ≤ sp₂.cModK k
  leAdd : sp₁.cAdd ≤ sp₂.cAdd
  leSub : sp₁.cSub ≤ sp₂.cSub
  leLt : sp₁.cLt ≤ sp₂.cLt
  leEqN : sp₁.cEqN ≤ sp₂.cEqN
  leAnd : sp₁.cAnd ≤ sp₂.cAnd
  lePair : sp₁.cPair ≤ sp₂.cPair
  leCons : sp₁.cCons ≤ sp₂.cCons
  leTake : sp₁.cTake ≤ sp₂.cTake
  leTget : sp₁.cTget ≤ sp₂.cTget
  leLetE : sp₁.cLetE ≤ sp₂.cLetE
  leAppendL : ∀ k, sp₁.cAppendL k ≤ sp₂.cAppendL k
  leFindB : ∀ k, sp₁.cFindB k ≤ sp₂.cFindB k
  leAnyB : ∀ k, sp₁.cAnyB k ≤ sp₂.cAnyB k
  leMapB : ∀ k, sp₁.cMapB k ≤ sp₂.cMapB k
  leIte : sp₁.cIte ≤ sp₂.cIte
  leCaseOpt : sp₁.cCaseOpt ≤ sp₂.cCaseOpt
  leCaseSum : sp₁.cCaseSum ≤ sp₂.cCaseSum
  leTset : sp₁.cTset ≤ sp₂.cTset
  leFoldrB : ∀ k, sp₁.cFoldrB k ≤ sp₂.cFoldrB k

structure AstCostSpec.CompLe {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (sp₁ sp₂ : AstCostSpec S O I) : Prop extends sp₁.ExprLe sp₂ where
  leCIte : sp₁.cCIte ≤ sp₂.cCIte
  leCCaseOpt : sp₁.cCCaseOpt ≤ sp₂.cCCaseOpt
  leCCaseSum : sp₁.cCCaseSum ≤ sp₂.cCCaseSum
  leIter : ∀ k, sp₁.cIter k ≤ sp₂.cIter k
  leFindM : ∀ k, sp₁.cFindM k ≤ sp₂.cFindM k
  leAnyM : ∀ k, sp₁.cAnyM k ≤ sp₂.cAnyM k
  leMapM : ∀ k, sp₁.cMapM k ≤ sp₂.cMapM k
  leConsumeFirstM : ∀ k, sp₁.cConsumeFirstM k ≤ sp₂.cConsumeFirstM k
  leFoldM : ∀ k, sp₁.cFoldM k ≤ sp₂.cFoldM k

section MetricDefs

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def astExprM (sp : AstCostSpec S O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ => sp.cVar | _, _, .unit => sp.cUnit | _, _, .bool _ => sp.cBool
  | _, _, .nat n => sp.cNat n | _, _, .none => sp.cNone | _, _, .nil => sp.cNil
  | _, _, .op o a => sp.cOp o + astExprM sp a | _, _, .not a => sp.cNot + astExprM sp a
  | _, _, .fst a => sp.cFst + astExprM sp a | _, _, .snd a => sp.cSnd + astExprM sp a
  | _, _, .inl a => sp.cInl + astExprM sp a | _, _, .inr a => sp.cInr + astExprM sp a
  | _, _, .some a => sp.cSome + astExprM sp a | _, _, .len a => sp.cLen + astExprM sp a
  | _, _, .tconst a => sp.cTconst + astExprM sp a
  | _, _, .mulK k a => sp.cMulK k + astExprM sp a | _, _, .divK k a => sp.cDivK k + astExprM sp a
  | _, _, .modK k a => sp.cModK k + astExprM sp a
  | _, _, .add a b => sp.cAdd + astExprM sp a + astExprM sp b
  | _, _, .sub a b => sp.cSub + astExprM sp a + astExprM sp b
  | _, _, .lt a b => sp.cLt + astExprM sp a + astExprM sp b
  | _, _, .eqN a b => sp.cEqN + astExprM sp a + astExprM sp b
  | _, _, .and a b => sp.cAnd + astExprM sp a + astExprM sp b
  | _, _, .pair a b => sp.cPair + astExprM sp a + astExprM sp b
  | _, _, .cons a b => sp.cCons + astExprM sp a + astExprM sp b
  | _, _, .take a b => sp.cTake + astExprM sp a + astExprM sp b
  | _, _, .tget a b => sp.cTget + astExprM sp a + astExprM sp b
  | _, _, .letE a b => sp.cLetE + astExprM sp a + astExprM sp b
  | _, _, .appendL k a b => sp.cAppendL k + astExprM sp a + astExprM sp b
  | _, _, .findB k a b => sp.cFindB k + astExprM sp a + astExprM sp b
  | _, _, .anyB k a b => sp.cAnyB k + astExprM sp a + astExprM sp b
  | _, _, .mapB k a b => sp.cMapB k + astExprM sp a + astExprM sp b
  | _, _, .ite c a b => sp.cIte + astExprM sp c + astExprM sp a + astExprM sp b
  | _, _, .caseOpt e n s => sp.cCaseOpt + astExprM sp e + astExprM sp n + astExprM sp s
  | _, _, .caseSum e l r => sp.cCaseSum + astExprM sp e + astExprM sp l + astExprM sp r
  | _, _, .tset m i v => sp.cTset + astExprM sp m + astExprM sp i + astExprM sp v
  | _, _, .foldrB k l z f => sp.cFoldrB k + astExprM sp l + astExprM sp z + astExprM sp f

@[expose] def astCompM (sp : AstCostSpec S O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e => sp.cRet + astExprM sp e
  | _, _, .bind c k => sp.cBind + astCompM sp c + astCompM sp k
  | _, _, .ite b c d => sp.cCIte + astExprM sp b + astCompM sp c + astCompM sp d
  | _, _, .caseOpt e n s => sp.cCCaseOpt + astExprM sp e + astCompM sp n + astCompM sp s
  | _, _, .caseSum e l r => sp.cCCaseSum + astExprM sp e + astCompM sp l + astCompM sp r
  | _, _, .sample s e => sp.cSample s + astExprM sp e
  | _, _, .query g e => sp.cQuery g + astExprM sp e
  | _, _, .iter n e b => sp.cIter n + astExprM sp e + astCompM sp b
  | _, _, .findM k l p => sp.cFindM k + astExprM sp l + astCompM sp p
  | _, _, .anyM k l p => sp.cAnyM k + astExprM sp l + astCompM sp p
  | _, _, .mapM k l f => sp.cMapM k + astExprM sp l + astCompM sp f
  | _, _, .consumeFirstM k l p mk =>
      sp.cConsumeFirstM k + astExprM sp l + astCompM sp p + astExprM sp mk
  | _, _, .foldM k l z f => sp.cFoldM k + astExprM sp l + astExprM sp z + astCompM sp f

/-! ## §2. Generic `qFree`-Aware AST Metric (`exprQFree`, `astExprQF`, `astCompQF`) -/

@[expose] def exprQFree (qOp : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => !qOp o && exprQFree qOp a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a =>
      exprQFree qOp a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      exprQFree qOp a && exprQFree qOp b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => exprQFree qOp c && exprQFree qOp a && exprQFree qOp b

@[expose] def astExprQF (qOp : O.Op → Bool) (spT spM : AstCostSpec S O I)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : Nat :=
  if exprQFree qOp e then astExprM spT e else
  match e with
  | .var _ => spM.cVar | .unit => spM.cUnit | .bool _ => spM.cBool
  | .nat n => spM.cNat n | .none => spM.cNone | .nil => spM.cNil
  | .op o a => spM.cOp o + astExprQF qOp spT spM a
  | .not a => spM.cNot + astExprQF qOp spT spM a
  | .fst a => spM.cFst + astExprQF qOp spT spM a
  | .snd a => spM.cSnd + astExprQF qOp spT spM a
  | .inl a => spM.cInl + astExprQF qOp spT spM a
  | .inr a => spM.cInr + astExprQF qOp spT spM a
  | .some a => spM.cSome + astExprQF qOp spT spM a
  | .len a => spM.cLen + astExprQF qOp spT spM a
  | .tconst a => spM.cTconst + astExprQF qOp spT spM a
  | .mulK k a => spM.cMulK k + astExprQF qOp spT spM a
  | .divK k a => spM.cDivK k + astExprQF qOp spT spM a
  | .modK k a => spM.cModK k + astExprQF qOp spT spM a
  | .add a b => spM.cAdd + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .sub a b => spM.cSub + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .lt a b => spM.cLt + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .eqN a b => spM.cEqN + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .and a b => spM.cAnd + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .pair a b => spM.cPair + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .cons a b => spM.cCons + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .take a b => spM.cTake + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .tget a b => spM.cTget + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .letE a b => spM.cLetE + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .appendL k a b => spM.cAppendL k + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .findB k a b => spM.cFindB k + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .anyB k a b => spM.cAnyB k + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .mapB k a b => spM.cMapB k + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .ite c a b =>
      spM.cIte + astExprQF qOp spT spM c + astExprQF qOp spT spM a + astExprQF qOp spT spM b
  | .caseOpt e n s =>
      spM.cCaseOpt + astExprQF qOp spT spM e + astExprQF qOp spT spM n + astExprQF qOp spT spM s
  | .caseSum e l r =>
      spM.cCaseSum + astExprQF qOp spT spM e + astExprQF qOp spT spM l + astExprQF qOp spT spM r
  | .tset m i v =>
      spM.cTset + astExprQF qOp spT spM m + astExprQF qOp spT spM i + astExprQF qOp spT spM v
  | .foldrB k l z f =>
      spM.cFoldrB k + astExprQF qOp spT spM l + astExprQF qOp spT spM z + astExprQF qOp spT spM f

@[expose] def astCompQF (qOp : O.Op → Bool) (spT spM : AstCostSpec S O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e => spM.cRet + astExprQF qOp spT spM e
  | _, _, .bind c k => spM.cBind + astCompQF qOp spT spM c + astCompQF qOp spT spM k
  | _, _, .ite b c d => (if exprQFree qOp b then spT.cCIte else spM.cCIte) +
      astExprQF qOp spT spM b + astCompQF qOp spT spM c + astCompQF qOp spT spM d
  | _, _, .caseOpt e n s => (if exprQFree qOp e then spT.cCCaseOpt else spM.cCCaseOpt) +
      astExprQF qOp spT spM e + astCompQF qOp spT spM n + astCompQF qOp spT spM s
  | _, _, .caseSum e l r => (if exprQFree qOp e then spT.cCCaseSum else spM.cCCaseSum) +
      astExprQF qOp spT spM e + astCompQF qOp spT spM l + astCompQF qOp spT spM r
  | _, _, .sample s e => spM.cSample s + astExprQF qOp spT spM e
  | _, _, .query g e => spM.cQuery g + astExprQF qOp spT spM e
  | _, _, .iter n e b => (if exprQFree qOp e then spT.cIter n else spM.cIter n) +
      astExprQF qOp spT spM e + astCompQF qOp spT spM b
  | _, _, .findM k l p => (if exprQFree qOp l then spT.cFindM k else spM.cFindM k) +
      astExprQF qOp spT spM l + astCompQF qOp spT spM p
  | _, _, .anyM k l p => (if exprQFree qOp l then spT.cAnyM k else spM.cAnyM k) +
      astExprQF qOp spT spM l + astCompQF qOp spT spM p
  | _, _, .mapM k l f => (if exprQFree qOp l then spT.cMapM k else spM.cMapM k) +
      astExprQF qOp spT spM l + astCompQF qOp spT spM f
  | _, _, .consumeFirstM k l p mk =>
      (if exprQFree qOp l && exprQFree qOp mk then spT.cConsumeFirstM k else spM.cConsumeFirstM k) +
        astExprQF qOp spT spM l + astCompQF qOp spT spM p + astExprQF qOp spT spM mk
  | _, _, .foldM k l z f =>
      (if exprQFree qOp l && exprQFree qOp z then spT.cFoldM k else spM.cFoldM k) +
        astExprQF qOp spT spM l + astExprQF qOp spT spM z + astCompQF qOp spT spM f

theorem astExprM_le_astExprQF {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    (hTM : spT.ExprLe spM) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM spT e ≤ astExprQF qOp spT spM e := by
  intro Γ t e; induction e <;> (unfold astExprQF; split_ifs)
  all_goals try exact Nat.le_refl _
  all_goals dsimp only [astExprM]; repeat apply Nat.add_le_add
  all_goals first
    | assumption | exact hTM.leVar | exact hTM.leUnit | exact hTM.leBool | exact hTM.leNat _
    | exact hTM.leNone | exact hTM.leNil | exact hTM.leOp _ | exact hTM.leNot | exact hTM.leFst
    | exact hTM.leSnd | exact hTM.leInl | exact hTM.leInr | exact hTM.leSome | exact hTM.leLen
    | exact hTM.leTconst | exact hTM.leMulK _ | exact hTM.leDivK _ | exact hTM.leModK _
    | exact hTM.leAdd | exact hTM.leSub | exact hTM.leLt | exact hTM.leEqN | exact hTM.leAnd
    | exact hTM.lePair | exact hTM.leCons | exact hTM.leTake | exact hTM.leTget
    | exact hTM.leLetE | exact hTM.leAppendL _ | exact hTM.leFindB _ | exact hTM.leAnyB _
    | exact hTM.leMapB _ | exact hTM.leIte | exact hTM.leCaseOpt | exact hTM.leCaseSum
    | exact hTM.leTset | exact hTM.leFoldrB _

/-! ## §3. Universal Preservation Across `renameM`, `reSampC`, `qFree`, & `ExprOps`/`CompOps` -/

theorem astExprM_renameM (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      astExprM sp (e.renameM r) = astExprM sp e := by
  intro Γ Δ r t e; revert r
  induction e generalizing Δ <;> intro r <;> dsimp only [Expr.renameM, astExprM] <;> simp only [*]

theorem astCompM_renameM (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (c : Comp O I Γ t),
      astCompM sp (c.renameM r) = astCompM sp c := by
  intro Γ Δ r t c; revert r
  induction c generalizing Δ <;> intro r <;>
    dsimp only [Comp.renameM, astCompM] <;> simp only [astExprM_renameM, *]

theorem exprQFree_renameM (qOp : O.Op → Bool) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      exprQFree qOp (e.renameM r) = exprQFree qOp e := by
  intro Γ Δ r t e; revert r
  induction e generalizing Δ <;> intro r <;> dsimp only [Expr.renameM, exprQFree] <;> simp only [*]

theorem astExprQF_renameM (qOp : O.Op → Bool) (spT spM : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      astExprQF qOp spT spM (e.renameM r) = astExprQF qOp spT spM e := by
  intro Γ Δ r t e; revert r
  induction e generalizing Δ <;> intro r <;>
    (unfold astExprQF; rw [exprQFree_renameM]; split_ifs)
  all_goals try exact astExprM_renameM spT r _
  all_goals (dsimp only [Expr.renameM]; try simp only [*]; try rfl)

theorem astCompQF_renameM (qOp : O.Op → Bool) (spT spM : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (c : Comp O I Γ t),
      astCompQF qOp spT spM (c.renameM r) = astCompQF qOp spT spM c := by
  intro Γ Δ r t c; revert r
  induction c generalizing Δ <;> intro r <;>
    dsimp only [Comp.renameM, astCompQF] <;> simp only [exprQFree_renameM, astExprQF_renameM, *]

@[expose] def AstCostSpec.reSamp (sp : AstCostSpec S O I) (f : SampFn I) :
    AstCostSpec S O (reSampI I f) where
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

theorem astExprM_reSamp (sp : AstCostSpec S O I) (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), astExprM (sp.reSamp f) e = astExprM sp e := by
  intro Γ t e; induction e <;> (dsimp only [astExprM]; try simp only [*]); all_goals rfl

theorem astCompM_reSampC (sp : AstCostSpec S O I) (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (sp.reSamp f) (reSampC f c) = astCompM sp c := by
  intro Γ t c
  induction c with
  | sample s e => exact congrArg (sp.cSample s + ·) (astExprM_reSamp sp f e)
  | query g e => exact congrArg (sp.cQuery g + ·) (astExprM_reSamp sp f e)
  | _ => simp only [reSampC, astCompM, astExprM_reSamp, *]; rfl

theorem qFree_renameM {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      qFree tbl (e.renameM r) = qFree tbl e := by
  intro Γ Δ r t e; revert r
  induction e generalizing Δ <;> intro r <;> dsimp only [Expr.renameM, qFree] <;> simp only [*]

theorem exprOps_renameM {P : O.Op → Prop} :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (e : Expr O Γ t),
      ExprOps P (e.renameM r) ↔ ExprOps P e := by
  intro Γ Δ r t e; revert r
  induction e generalizing Δ <;> intro r <;> dsimp only [Expr.renameM, ExprOps] <;> simp only [*]

theorem compOps_renameM {P : O.Op → Prop} :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, Var Γ t → Var Δ t) {t : Ty S} (c : Comp O I Γ t),
      CompOps P (c.renameM r) ↔ CompOps P c := by
  intro Γ Δ r t c; revert r
  induction c generalizing Δ <;> intro r <;>
    dsimp only [Comp.renameM, CompOps] <;> simp only [exprOps_renameM, *]

/-! ## §4. O(1) Structural Cut & Branch-Max Lemmas for `MetaM` O(|DAG|) Tactic Synthesis -/

theorem nat_le_of_ble {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

theorem nat_add1_le {c x nc nx n : Nat} (hc : c ≤ nc) (hx : x ≤ nx) (hs : nc + nx ≤ n) :
    c + x ≤ n := Nat.le_trans (Nat.add_le_add hc hx) hs

theorem nat_add2_le {c x y nc nx ny n : Nat} (hc : c ≤ nc) (hx : x ≤ nx) (hy : y ≤ ny)
    (hs : nc + nx + ny ≤ n) : c + x + y ≤ n :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add hc hx) hy) hs

theorem nat_add3_le {c x y z nc nx ny nz n : Nat}
    (hc : c ≤ nc) (hx : x ≤ nx) (hy : y ≤ ny) (hz : z ≤ nz) (hs : nc + nx + ny + nz ≤ n) :
    c + x + y + z ≤ n :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc hx) hy) hz) hs

theorem metric_ite_le {α : Type _} (f : α → Nat) {P : Prop} [Decidable P] {a b : α} {n1 n2 n : Nat}
    (h1 : f a ≤ n1) (h2 : f b ≤ n2) (hm1 : n1 ≤ n) (hm2 : n2 ≤ n) :
    f (if P then a else b) ≤ n := by
  split_ifs; · exact Nat.le_trans h1 hm1
  · exact Nat.le_trans h2 hm2

theorem metric_dite_le {α : Type _} (f : α → Nat) {P : Prop} [Decidable P]
    {a : P → α} {b : ¬ P → α} {n1 n2 n : Nat}
    (h1 : ∀ h, f (a h) ≤ n1) (h2 : ∀ h, f (b h) ≤ n2) (hm1 : n1 ≤ n) (hm2 : n2 ≤ n) :
    f (if h : P then a h else b h) ≤ n := by
  split_ifs with h; · exact Nat.le_trans (h1 h) hm1
  · exact Nat.le_trans (h2 h) hm2

theorem metric_cond_le {α : Type _} (f : α → Nat) {b : Bool} {a1 a2 : α} {n1 n2 n : Nat}
    (h1 : f a1 ≤ n1) (h2 : f a2 ≤ n2) (hm1 : n1 ≤ n) (hm2 : n2 ≤ n) :
    f (cond b a1 a2) ≤ n := by
  cases b; · exact Nat.le_trans h2 hm2
  · exact Nat.le_trans h1 hm1

theorem metric_bool_casesOn_le {α : Type _} (f : α → Nat) (b : Bool) {a0 a1 : α} {n0 n1 n : Nat}
    (h0 : f a0 ≤ n0) (h1 : f a1 ≤ n1) (hm0 : n0 ≤ n) (hm1 : n1 ≤ n) :
    f (Bool.casesOn (motive := fun _ => α) b a0 a1) ≤ n := by
  cases b; · exact Nat.le_trans h0 hm0
  · exact Nat.le_trans h1 hm1

theorem metric_option_casesOn_le {β α : Type _} (f : α → Nat) (o : Option β)
    {a0 : α} {a1 : β → α} {n0 n1 n : Nat}
    (h0 : f a0 ≤ n0) (h1 : ∀ x, f (a1 x) ≤ n1) (hm0 : n0 ≤ n) (hm1 : n1 ≤ n) :
    f (Option.casesOn (motive := fun _ => α) o a0 a1) ≤ n := by
  cases o with
  | none => exact Nat.le_trans h0 hm0
  | some x => exact Nat.le_trans (h1 x) hm1

theorem metric_sum_casesOn_le {β γ α : Type _} (f : α → Nat) (s : β ⊕ γ)
    {a0 : β → α} {a1 : γ → α} {n0 n1 n : Nat}
    (h0 : ∀ x, f (a0 x) ≤ n0) (h1 : ∀ y, f (a1 y) ≤ n1) (hm0 : n0 ≤ n) (hm1 : n1 ≤ n) :
    f (Sum.casesOn (motive := fun _ => α) s a0 a1) ≤ n := by
  cases s with
  | inl x => exact Nat.le_trans (h0 x) hm0
  | inr y => exact Nat.le_trans (h1 y) hm1

theorem astExprM_renameM_le {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {e : Expr O Γ t} {n : Nat}
    (h : astExprM sp e ≤ n) : astExprM sp (e.renameM r) ≤ n := by rw [astExprM_renameM]; exact h

theorem astCompM_renameM_le {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {c : Comp O I Γ t} {n : Nat}
    (h : astCompM sp c ≤ n) : astCompM sp (c.renameM r) ≤ n := by rw [astCompM_renameM]; exact h

theorem astExprQF_renameM_le {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    {Γ Δ : List (Ty S)} {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {e : Expr O Γ t} {n : Nat}
    (h : astExprQF qOp spT spM e ≤ n) : astExprQF qOp spT spM (e.renameM r) ≤ n := by
  rw [astExprQF_renameM]; exact h

theorem astCompQF_renameM_le {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    {Γ Δ : List (Ty S)} {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {c : Comp O I Γ t} {n : Nat}
    (h : astCompQF qOp spT spM c ≤ n) : astCompQF qOp spT spM (c.renameM r) ≤ n := by
  rw [astCompQF_renameM]; exact h

theorem exprQFree_renameM_true {qOp : O.Op → Bool} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃t⦄, Var Γ t → Var Δ t} {t : Ty S} {e : Expr O Γ t}
    (h : exprQFree qOp e = true) : exprQFree qOp (e.renameM r) = true := by
  rw [exprQFree_renameM]; exact h

theorem exprQFree_op_true {qOp : O.Op → Bool} {Γ} {o : O.Op} {a : Expr O Γ (O.dom o)}
    (ho : qOp o = false) (ha : exprQFree qOp a = true) : exprQFree qOp (.op o a) = true := by
  dsimp only [exprQFree]; rw [ho, ha]; rfl

theorem exprQFree_and2_true {b1 b2 : Bool} (h1 : b1 = true) (h2 : b2 = true) :
    (b1 && b2) = true := by rw [h1, h2]; rfl

theorem exprQFree_and3_true {b1 b2 b3 : Bool} (h1 : b1 = true) (h2 : b2 = true) (h3 : b3 = true) :
    (b1 && b2 && b3) = true := by rw [h1, h2, h3]; rfl

theorem exprQFree_ite_true {qOp : O.Op → Bool} {Γ : List (Ty S)} {t : Ty S}
    (p : Prop) [Decidable p] {a b : Expr O Γ t}
    (ha : exprQFree qOp a = true) (hb : exprQFree qOp b = true) :
    exprQFree qOp (if p then a else b) = true := by split_ifs <;> assumption

theorem exprQFree_cond_true {qOp : O.Op → Bool} {Γ : List (Ty S)} {t : Ty S}
    (c : Bool) {a b : Expr O Γ t}
    (ha : exprQFree qOp a = true) (hb : exprQFree qOp b = true) :
    exprQFree qOp (cond c a b) = true := by cases c <;> assumption

theorem astExprQF_of_qFree_le {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I}
    {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {n : Nat}
    (hqf : exprQFree qOp e = true) (ht : astExprM spT e ≤ n) :
    astExprQF qOp spT spM e ≤ n := by unfold astExprQF; rw [hqf]; exact ht

private theorem astExprQF_ite1_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM)
    {Γ Γ₁ t t₁} {e : Expr O Γ t} {a : Expr O Γ₁ t₁} {cT cM nc na n : Nat}
    (hct : cT ≤ cM) (hc : cM ≤ nc) (ha : astExprQF (I := I) qOp spT spM a ≤ na) (hs : nc + na ≤ n)
    (heq : astExprQF (I := I) qOp spT spM e =
      if exprQFree qOp e then cT + astExprM spT a else cM + astExprQF qOp spT spM a) :
    astExprQF qOp spT spM e ≤ n := by
  rw [heq]; split_ifs
  · exact Nat.le_trans (Nat.add_le_add hct (astExprM_le_astExprQF hTM a)) (nat_add1_le hc ha hs)
  · exact nat_add1_le hc ha hs

private theorem astExprQF_ite2_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM)
    {Γ Γ₁ Γ₂ t t₁ t₂} {e : Expr O Γ t} {a₁ : Expr O Γ₁ t₁} {a₂ : Expr O Γ₂ t₂}
    {cT cM nc n₁ n₂ n : Nat} (hct : cT ≤ cM) (hc : cM ≤ nc)
    (h₁ : astExprQF (I := I) qOp spT spM a₁ ≤ n₁) (h₂ : astExprQF qOp spT spM a₂ ≤ n₂)
    (hs : nc + n₁ + n₂ ≤ n)
    (heq : astExprQF (I := I) qOp spT spM e =
      if exprQFree qOp e then cT + astExprM spT a₁ + astExprM spT a₂
      else cM + astExprQF qOp spT spM a₁ + astExprQF qOp spT spM a₂) :
    astExprQF qOp spT spM e ≤ n := by
  rw [heq]; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hct (astExprM_le_astExprQF hTM a₁))
      (astExprM_le_astExprQF hTM a₂)) (nat_add2_le hc h₁ h₂ hs)
  · exact nat_add2_le hc h₁ h₂ hs

private theorem astExprQF_ite3_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM)
    {Γ Γ₁ Γ₂ Γ₃ t t₁ t₂ t₃} {e : Expr O Γ t} {a₁ : Expr O Γ₁ t₁} {a₂ : Expr O Γ₂ t₂}
    {a₃ : Expr O Γ₃ t₃} {cT cM nc n₁ n₂ n₃ n : Nat} (hct : cT ≤ cM) (hc : cM ≤ nc)
    (h₁ : astExprQF (I := I) qOp spT spM a₁ ≤ n₁) (h₂ : astExprQF qOp spT spM a₂ ≤ n₂)
    (h₃ : astExprQF qOp spT spM a₃ ≤ n₃) (hs : nc + n₁ + n₂ + n₃ ≤ n)
    (heq : astExprQF (I := I) qOp spT spM e =
      if exprQFree qOp e then cT + astExprM spT a₁ + astExprM spT a₂ + astExprM spT a₃
      else cM + astExprQF qOp spT spM a₁ + astExprQF qOp spT spM a₂ + astExprQF qOp spT spM a₃) :
    astExprQF qOp spT spM e ≤ n := by
  rw [heq]; split_ifs
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hct
      (astExprM_le_astExprQF hTM a₁)) (astExprM_le_astExprQF hTM a₂))
      (astExprM_le_astExprQF hTM a₃)) (nat_add3_le hc h₁ h₂ h₃ hs)
  · exact nat_add3_le hc h₁ h₂ h₃ hs

private theorem ite_cost_le {b : Bool} {cT cM nc : Nat} (hct : cT ≤ cM) (hc : cM ≤ nc) :
    (if b then cT else cM) ≤ nc := by split_ifs; · exact Nat.le_trans hct hc
                                      · exact hc

local macro "mk_qf1" nm:ident cf:ident lf:ident a:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nm {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) $bs* {nc na n : Nat}
      (hc : spM.$cf ≤ nc) (ha : astExprQF (I := I) qOp spT spM $a ≤ na)
      (hs : nc + na ≤ n) : astExprQF qOp spT spM $e ≤ n :=
    astExprQF_ite1_le hTM hTM.$lf hc ha hs rfl)

local macro "mk_qf1k" nm:ident cf:ident lf:ident k:ident a:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nm {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) $bs* {nc na n : Nat}
      (hc : spM.$cf $k ≤ nc) (ha : astExprQF (I := I) qOp spT spM $a ≤ na)
      (hs : nc + na ≤ n) : astExprQF qOp spT spM $e ≤ n :=
    astExprQF_ite1_le hTM (hTM.$lf $k) hc ha hs rfl)

local macro "mk_qf2" nm:ident cf:ident lf:ident a:ident b:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nm {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) $bs* {nc na nb n : Nat}
      (hc : spM.$cf ≤ nc) (ha : astExprQF (I := I) qOp spT spM $a ≤ na)
      (hb : astExprQF qOp spT spM $b ≤ nb) (hs : nc + na + nb ≤ n) :
      astExprQF qOp spT spM $e ≤ n :=
    astExprQF_ite2_le hTM hTM.$lf hc ha hb hs rfl)

local macro "mk_qf2k" nm:ident cf:ident lf:ident k:ident a:ident b:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nm {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) $bs* {nc na nb n : Nat}
      (hc : spM.$cf $k ≤ nc) (ha : astExprQF (I := I) qOp spT spM $a ≤ na)
      (hb : astExprQF qOp spT spM $b ≤ nb) (hs : nc + na + nb ≤ n) :
      astExprQF qOp spT spM $e ≤ n :=
    astExprQF_ite2_le hTM (hTM.$lf $k) hc ha hb hs rfl)

local macro "mk_qf3" nm:ident cf:ident lf:ident a:ident b:ident c:ident bs:bracketedBinder* ":" e:term : command => `(
  theorem $nm {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM) $bs* {nk na nb nc n : Nat}
      (hk : spM.$cf ≤ nk) (ha : astExprQF (I := I) qOp spT spM $a ≤ na)
      (hb : astExprQF qOp spT spM $b ≤ nb) (hc : astExprQF qOp spT spM $c ≤ nc)
      (hsum : nk + na + nb + nc ≤ n) : astExprQF qOp spT spM $e ≤ n :=
    astExprQF_ite3_le hTM hTM.$lf hk ha hb hc hsum rfl)

mk_qf1k astExprQF_op_le cOp leOp o a {Γ} {o : O.Op} {a : Expr O Γ (O.dom o)} : (.op o a)
mk_qf1 astExprQF_not_le cNot leNot a {Γ} {a : Expr O Γ .bool} : (.not a)
mk_qf1 astExprQF_fst_le cFst leFst a {Γ t₁ t₂} {a : Expr O Γ (.prod t₁ t₂)} : (.fst a)
mk_qf1 astExprQF_snd_le cSnd leSnd a {Γ t₁ t₂} {a : Expr O Γ (.prod t₁ t₂)} : (.snd a)
mk_qf1 astExprQF_inl_le cInl leInl a {Γ t₁ t₂} {a : Expr O Γ t₁} : (.inl (u := t₂) a)
mk_qf1 astExprQF_inr_le cInr leInr a {Γ t₁ t₂} {a : Expr O Γ t₂} : (.inr (t := t₁) a)
mk_qf1 astExprQF_some_le cSome leSome a {Γ t} {a : Expr O Γ t} : (.some a)
mk_qf1 astExprQF_len_le cLen leLen a {Γ t} {a : Expr O Γ (.list t)} : (.len a)
mk_qf1 astExprQF_tconst_le cTconst leTconst a {Γ t} {a : Expr O Γ t} : (.tconst a)
mk_qf1k astExprQF_mulK_le cMulK leMulK k a {Γ} {k : Nat} {a : Expr O Γ .nat} : (.mulK k a)
mk_qf1k astExprQF_divK_le cDivK leDivK k a {Γ} {k : Nat} {a : Expr O Γ .nat} : (.divK k a)
mk_qf1k astExprQF_modK_le cModK leModK k a {Γ} {k : Nat} {a : Expr O Γ .nat} : (.modK k a)
mk_qf2 astExprQF_add_le cAdd leAdd a b {Γ} {a b : Expr O Γ .nat} : (.add a b)
mk_qf2 astExprQF_sub_le cSub leSub a b {Γ} {a b : Expr O Γ .nat} : (.sub a b)
mk_qf2 astExprQF_lt_le cLt leLt a b {Γ} {a b : Expr O Γ .nat} : (.lt a b)
mk_qf2 astExprQF_eqN_le cEqN leEqN a b {Γ} {a b : Expr O Γ .nat} : (.eqN a b)
mk_qf2 astExprQF_and_le cAnd leAnd a b {Γ} {a b : Expr O Γ .bool} : (.and a b)
mk_qf2 astExprQF_pair_le cPair lePair a b {Γ t₁ t₂} {a : Expr O Γ t₁} {b : Expr O Γ t₂} : (.pair a b)
mk_qf2 astExprQF_cons_le cCons leCons a b {Γ t} {a : Expr O Γ t} {b : Expr O Γ (.list t)} : (.cons a b)
mk_qf2 astExprQF_take_le cTake leTake a b {Γ t} {a : Expr O Γ .nat} {b : Expr O Γ (.list t)} : (.take a b)
mk_qf2 astExprQF_tget_le cTget leTget m i {Γ t} {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} : (.tget m i)
mk_qf2 astExprQF_letE_le cLetE leLetE a b {Γ t₁ t₂} {a : Expr O Γ t₁} {b : Expr O (t₁ :: Γ) t₂} : (.letE a b)
mk_qf2k astExprQF_appendL_le cAppendL leAppendL k a b {Γ t} {k : Nat} {a b : Expr O Γ (.list t)} : (.appendL k a b)
mk_qf2k astExprQF_findB_le cFindB leFindB k l p {Γ t} {k : Nat} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool} : (.findB k l p)
mk_qf2k astExprQF_anyB_le cAnyB leAnyB k l p {Γ t} {k : Nat} {l : Expr O Γ (.list t)} {p : Expr O (t :: Γ) .bool} : (.anyB k l p)
mk_qf2k astExprQF_mapB_le cMapB leMapB k l f {Γ t₁ t₂} {k : Nat} {l : Expr O Γ (.list t₁)} {f : Expr O (t₁ :: Γ) t₂} : (.mapB k l f)
mk_qf3 astExprQF_ite_le cIte leIte c a b {Γ t} {c : Expr O Γ .bool} {a b : Expr O Γ t} : (.ite c a b)
mk_qf3 astExprQF_caseOpt_le cCaseOpt leCaseOpt e en es {Γ t u} {e : Expr O Γ (.opt t)} {en : Expr O Γ u} {es : Expr O (t :: Γ) u} : (.caseOpt e en es)
mk_qf3 astExprQF_caseSum_le cCaseSum leCaseSum e el er {Γ t₁ t₂ u} {e : Expr O Γ (.sum t₁ t₂)} {el : Expr O (t₁ :: Γ) u} {er : Expr O (t₂ :: Γ) u} : (.caseSum e el er)
mk_qf3 astExprQF_tset_le cTset leTset m i v {Γ t} {m : Expr O Γ (.tbl t)} {i : Expr O Γ .nat} {v : Expr O Γ t} : (.tset m i v)

theorem astExprQF_foldrB_le {qOp spT spM} (hTM : AstCostSpec.ExprLe spT spM)
    {Γ t u} {k : Nat} {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Expr O (t :: u :: Γ) u}
    {nk nl nz nf n : Nat} (hk : spM.cFoldrB k ≤ nk) (hl : astExprQF (I := I) qOp spT spM l ≤ nl)
    (hz : astExprQF qOp spT spM z ≤ nz) (hf : astExprQF qOp spT spM f ≤ nf)
    (hsum : nk + nl + nz + nf ≤ n) : astExprQF qOp spT spM (.foldrB k l z f) ≤ n :=
  astExprQF_ite3_le hTM (hTM.leFoldrB k) hk hl hz hf hsum rfl

local macro "mk_cqf_branch" nmT:ident nmG:ident cf:ident lf:ident e:ident c1:ident c2:ident
    bs:bracketedBinder* ":" cm:term : command => `(
  theorem $nmT {qOp spT spM} $bs* {nk ne n1 n2 n : Nat} (hqf : exprQFree qOp $e = true)
      (hk : spT.$cf ≤ nk) (he : astExprM spT $e ≤ ne)
      (h1 : astCompQF qOp spT spM $c1 ≤ n1) (h2 : astCompQF qOp spT spM $c2 ≤ n2)
      (hsum : nk + ne + n1 + n2 ≤ n) : astCompQF qOp spT spM $cm ≤ n := by
    dsimp only [astCompQF]; simp only [hqf, ↓reduceIte]
    exact nat_add3_le hk (astExprQF_of_qFree_le hqf he) h1 h2 hsum
  theorem $nmG {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) $bs* {nk ne n1 n2 n : Nat}
      (hk : spM.$cf ≤ nk) (he : astExprQF qOp spT spM $e ≤ ne)
      (h1 : astCompQF qOp spT spM $c1 ≤ n1) (h2 : astCompQF qOp spT spM $c2 ≤ n2)
      (hsum : nk + ne + n1 + n2 ≤ n) : astCompQF qOp spT spM $cm ≤ n :=
    nat_add3_le (ite_cost_le hTM.$lf hk) he h1 h2 hsum)

local macro "mk_cqf_loop" nmT:ident nmG:ident cf:ident lf:ident k:ident e:ident b:ident
    bs:bracketedBinder* ":" cm:term : command => `(
  theorem $nmT {qOp spT spM} $bs* {nk ne nb n : Nat} (hqf : exprQFree qOp $e = true)
      (hk : spT.$cf $k ≤ nk) (he : astExprM spT $e ≤ ne)
      (hb : astCompQF qOp spT spM $b ≤ nb) (hs : nk + ne + nb ≤ n) :
      astCompQF qOp spT spM $cm ≤ n := by
    dsimp only [astCompQF]; simp only [hqf, ↓reduceIte]
    exact nat_add2_le hk (astExprQF_of_qFree_le hqf he) hb hs
  theorem $nmG {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) $bs* {nk ne nb n : Nat}
      (hk : spM.$cf $k ≤ nk) (he : astExprQF qOp spT spM $e ≤ ne)
      (hb : astCompQF qOp spT spM $b ≤ nb) (hs : nk + ne + nb ≤ n) :
      astCompQF qOp spT spM $cm ≤ n :=
    nat_add2_le (ite_cost_le (hTM.$lf $k) hk) he hb hs)

mk_cqf_branch astCompQF_ite_true_le astCompQF_ite_le cCIte leCIte b c d
  {Γ t} {b : Expr O Γ .bool} {c d : Comp O I Γ t} : (.ite b c d)
mk_cqf_branch astCompQF_caseOpt_true_le astCompQF_caseOpt_le cCCaseOpt leCCaseOpt e cn cs
  {Γ t u} {e : Expr O Γ (.opt t)} {cn : Comp O I Γ u} {cs : Comp O I (t :: Γ) u} : (.caseOpt e cn cs)
mk_cqf_branch astCompQF_caseSum_true_le astCompQF_caseSum_le cCCaseSum leCCaseSum e cl cr
  {Γ t₁ t₂ u} {e : Expr O Γ (.sum t₁ t₂)} {cl : Comp O I (t₁ :: Γ) u} {cr : Comp O I (t₂ :: Γ) u} : (.caseSum e cl cr)

mk_cqf_loop astCompQF_iter_true_le astCompQF_iter_le cIter leIter nIter e b
  {Γ t} {nIter : Nat} {e : Expr O Γ t} {b : Comp O I (t :: Γ) t} : (.iter nIter e b)
mk_cqf_loop astCompQF_findM_true_le astCompQF_findM_le cFindM leFindM k l p
  {Γ t} {k : Nat} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool} : (.findM k l p)
mk_cqf_loop astCompQF_anyM_true_le astCompQF_anyM_le cAnyM leAnyM k l p
  {Γ t} {k : Nat} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool} : (.anyM k l p)
mk_cqf_loop astCompQF_mapM_true_le astCompQF_mapM_le cMapM leMapM k l f
  {Γ t₁ t₂} {k : Nat} {l : Expr O Γ (.list t₁)} {f : Comp O I (t₁ :: Γ) t₂} : (.mapM k l f)

theorem astCompQF_consumeFirstM_true_le {qOp spT spM} {Γ t} {k : Nat} {l : Expr O Γ (.list t)}
    {p : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t} {nk nl np nm n : Nat}
    (hqfl : exprQFree qOp l = true) (hqfm : exprQFree qOp mk = true)
    (hk : spT.cConsumeFirstM k ≤ nk) (hl : astExprM spT l ≤ nl)
    (hp : astCompQF qOp spT spM p ≤ np) (hm : astExprM spT mk ≤ nm)
    (hs : nk + nl + np + nm ≤ n) : astCompQF qOp spT spM (.consumeFirstM k l p mk) ≤ n := by
  dsimp only [astCompQF]; simp only [hqfl, hqfm, Bool.and_self, ↓reduceIte]
  exact nat_add3_le hk (astExprQF_of_qFree_le hqfl hl) hp (astExprQF_of_qFree_le hqfm hm) hs

theorem astCompQF_consumeFirstM_le {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) {Γ t} {k : Nat}
    {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t}
    {nk nl np nm n : Nat} (hk : spM.cConsumeFirstM k ≤ nk)
    (hl : astExprQF qOp spT spM l ≤ nl) (hp : astCompQF qOp spT spM p ≤ np)
    (hm : astExprQF qOp spT spM mk ≤ nm) (hs : nk + nl + np + nm ≤ n) :
    astCompQF qOp spT spM (.consumeFirstM k l p mk) ≤ n :=
  nat_add3_le (ite_cost_le (hTM.leConsumeFirstM k) hk) hl hp hm hs

theorem astCompQF_foldM_true_le {qOp spT spM} {Γ t u} {k : Nat} {l : Expr O Γ (.list t)}
    {z : Expr O Γ u} {f : Comp O I (t :: u :: Γ) u} {nk nl nz nf n : Nat}
    (hqfl : exprQFree qOp l = true) (hqfz : exprQFree qOp z = true)
    (hk : spT.cFoldM k ≤ nk) (hl : astExprM spT l ≤ nl) (hz : astExprM spT z ≤ nz)
    (hf : astCompQF qOp spT spM f ≤ nf) (hs : nk + nl + nz + nf ≤ n) :
    astCompQF qOp spT spM (.foldM k l z f) ≤ n := by
  dsimp only [astCompQF]; simp only [hqfl, hqfz, Bool.and_self, ↓reduceIte]
  exact nat_add3_le hk (astExprQF_of_qFree_le hqfl hl) (astExprQF_of_qFree_le hqfz hz) hf hs

theorem astCompQF_foldM_le {qOp spT spM} (hTM : AstCostSpec.CompLe spT spM) {Γ t u} {k : Nat}
    {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Comp O I (t :: u :: Γ) u}
    {nk nl nz nf n : Nat} (hk : spM.cFoldM k ≤ nk) (hl : astExprQF qOp spT spM l ≤ nl)
    (hz : astExprQF qOp spT spM z ≤ nz) (hf : astCompQF qOp spT spM f ≤ nf)
    (hs : nk + nl + nz + nf ≤ n) : astCompQF qOp spT spM (.foldM k l z f) ≤ n :=
  nat_add3_le (ite_cost_le (hTM.leFoldM k) hk) hl hz hf hs

-- Standard `AstCostSpec` constructors for all common Reduction-DSL metrics:
@[expose] def varCountSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where cVar := 1

@[expose] def opWSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) : AstCostSpec S O I where cOp := opW

@[expose] def qWeightSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (qW : I.Tag → Nat) : AstCostSpec S O I where cQuery := qW

@[expose] def sqWeightSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) : AstCostSpec S O I where
  cSample := sW; cQuery := qW

@[expose] def smallCtrlSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cRet := 1; cBind := 1; cCIte := 1; cCCaseOpt := 1; cCCaseSum := 1
  cSample := fun _ => 1; cQuery := fun _ => 1

@[expose] def loopCtrlSpec (S : Sig) (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) :
    AstCostSpec S O I where
  cIter := fun _ => 1; cFindM := fun _ => 1; cAnyM := fun _ => 1
  cMapM := fun _ => 1; cConsumeFirstM := fun _ => 1; cFoldM := fun _ => 1

@[expose] def tightLenSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opL : O.Op → Nat) (sL : I.smp.Samp → Nat) (qL : I.Tag → Nat) : AstCostSpec S O I where
  cVar := 6; cUnit := 4; cBool := 4; cNat := fun _ => 4; cNone := 4; cNil := 11; cOp := opL
  cNot := 8; cFst := 9; cSnd := 9; cInl := 16; cInr := 16; cSome := 16; cLen := 5; cTconst := 13
  cMulK := fun _ => 8; cDivK := fun _ => 8; cModK := fun _ => 8
  cAdd := 10; cSub := 10; cLt := 11; cEqN := 15; cAnd := 10
  cPair := 18; cCons := 28; cTake := 19; cTget := 26; cLetE := 6
  cAppendL := fun _ => 37; cFindB := fun _ => 49; cAnyB := fun _ => 52; cMapB := fun _ => 52
  cIte := 6; cCaseOpt := 21; cCaseSum := 39; cTset := 52; cFoldrB := fun _ => 38
  cRet := 0; cBind := 6; cCIte := 6; cCCaseOpt := 21; cCCaseSum := 39; cSample := sL; cQuery := qL
  cIter := fun _ => 28; cFindM := fun _ => 47; cAnyM := fun _ => 47; cMapM := fun _ => 52
  cConsumeFirstM := fun _ => 104; cFoldM := fun _ => 47

@[expose] def macroLenSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) : AstCostSpec S O I where
  cVar := 6; cUnit := 4; cBool := 4; cNat := fun _ => 4; cNone := 4; cNil := 11; cOp := opW
  cNot := 20; cFst := 21; cSnd := 21; cInl := 28; cInr := 28; cSome := 28; cLen := 17; cTconst := 25
  cMulK := fun _ => 20; cDivK := fun _ => 20; cModK := fun _ => 20
  cAdd := 34; cSub := 34; cLt := 35; cEqN := 39; cAnd := 34
  cPair := 42; cCons := 52; cTake := 43; cTget := 50; cLetE := 6
  cAppendL := fun _ => 61; cFindB := fun _ => 59; cAnyB := fun _ => 59; cMapB := fun _ => 64
  cIte := 18; cCaseOpt := 33; cCaseSum := 51; cTset := 88; cFoldrB := fun _ => 181
  cRet := 0; cBind := 6; cCIte := 18; cCCaseOpt := 33; cCCaseSum := 51; cSample := sW; cQuery := qW
  cIter := fun _ => 40; cFindM := fun _ => 59; cAnyM := fun _ => 59; cMapM := fun _ => 64
  cConsumeFirstM := fun _ => 406; cFoldM := fun _ => 71

theorem tightLenSpec_compLe_macroLenSpec {opL opW : O.Op → Nat} {sL sW : I.smp.Samp → Nat}
    {qL qW : I.Tag → Nat} (hop : ∀ o, opL o ≤ opW o) :
    (tightLenSpec I opL sL qL).CompLe (macroLenSpec I opW sW qW) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hop, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intros; exact Nat.le_of_ble_eq_true rfl

/-! ## §5. Generic Bad-Op Filter & Max/Loop-Weighted Work Metric (`astExprW`, `astCompW`) -/

@[expose] def badOpSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (p : O.Op → Bool) : AstCostSpec S O I where cOp o := if p o then 0 else 1

theorem exprOps_of_badOp_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      astExprM (badOpSpec I p) e ≤ 0 → ExprOps (fun o => p o = true) e := by
  intro Γ t e h; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih =>
      dsimp only [astExprM, badOpSpec] at h
      exact ⟨by cases hb : p o <;> simp [hb] at h ⊢, ih (Nat.le_trans (Nat.le_add_left _ _) h)⟩
  | _ =>
      dsimp only [astExprM, badOpSpec, ExprOps] at h ⊢
      simp only [Nat.zero_add, Nat.le_zero, Nat.add_eq_zero_iff] at h
      first | exact ‹∀ _, _› h.le | exact ⟨‹∀ _, _› h.1.le, ‹∀ _, _› h.2.le⟩
            | exact ⟨‹∀ _, _› h.1.1.le, ‹∀ _, _› h.1.2.le, ‹∀ _, _› h.2.le⟩

theorem compOps_of_badOp_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      astCompM (badOpSpec I p) c ≤ 0 → CompOps (fun o => p o = true) c := by
  intro Γ t c h
  induction c <;> dsimp only [astCompM, badOpSpec, CompOps] at h ⊢ <;>
    simp only [Nat.zero_add, Nat.le_zero, Nat.add_eq_zero_iff] at h
  all_goals first
    | exact exprOps_of_badOp_zero (I := I) p _ h.le
    | exact ⟨‹∀ _, _› h.1.le, ‹∀ _, _› h.2.le⟩
    | exact ⟨exprOps_of_badOp_zero (I := I) p _ h.1.le, ‹∀ _, _› h.2.le⟩
    | exact ⟨exprOps_of_badOp_zero (I := I) p _ h.1.1.le, ‹∀ _, _› h.1.2.le, ‹∀ _, _› h.2.le⟩
    | exact ⟨exprOps_of_badOp_zero (I := I) p _ h.1.1.le, ‹∀ _, _› h.1.2.le,
        exprOps_of_badOp_zero (I := I) p _ h.2.le⟩
    | exact ⟨exprOps_of_badOp_zero (I := I) p _ h.1.1.le,
        exprOps_of_badOp_zero (I := I) p _ h.1.2.le, ‹∀ _, _› h.2.le⟩

@[expose] def astExprW (sp : AstCostSpec S O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Nat
  | _, _, .var _ => sp.cVar | _, _, .unit => sp.cUnit | _, _, .bool _ => sp.cBool
  | _, _, .nat n => sp.cNat n | _, _, .none => sp.cNone | _, _, .nil => sp.cNil
  | _, _, .op o a => sp.cOp o + astExprW sp a | _, _, .not a => sp.cNot + astExprW sp a
  | _, _, .fst a => sp.cFst + astExprW sp a | _, _, .snd a => sp.cSnd + astExprW sp a
  | _, _, .inl a => sp.cInl + astExprW sp a | _, _, .inr a => sp.cInr + astExprW sp a
  | _, _, .some a => sp.cSome + astExprW sp a | _, _, .len a => sp.cLen + astExprW sp a
  | _, _, .tconst a => sp.cTconst + astExprW sp a
  | _, _, .mulK k a => sp.cMulK k + astExprW sp a | _, _, .divK k a => sp.cDivK k + astExprW sp a
  | _, _, .modK k a => sp.cModK k + astExprW sp a
  | _, _, .add a b => sp.cAdd + astExprW sp a + astExprW sp b
  | _, _, .sub a b => sp.cSub + astExprW sp a + astExprW sp b
  | _, _, .lt a b => sp.cLt + astExprW sp a + astExprW sp b
  | _, _, .eqN a b => sp.cEqN + astExprW sp a + astExprW sp b
  | _, _, .and a b => sp.cAnd + astExprW sp a + astExprW sp b
  | _, _, .pair a b => sp.cPair + astExprW sp a + astExprW sp b
  | _, _, .cons a b => sp.cCons + astExprW sp a + astExprW sp b
  | _, _, .take a b => sp.cTake + astExprW sp a + astExprW sp b
  | _, _, .tget a b => sp.cTget + astExprW sp a + astExprW sp b
  | _, _, .letE a b => sp.cLetE + astExprW sp a + astExprW sp b
  | _, _, .appendL k a b => sp.cAppendL k + astExprW sp a + astExprW sp b
  | _, _, .findB k a b => sp.cFindB k + astExprW sp a + k * astExprW sp b
  | _, _, .anyB k a b => sp.cAnyB k + astExprW sp a + k * astExprW sp b
  | _, _, .mapB k a b => sp.cMapB k + astExprW sp a + k * astExprW sp b
  | _, _, .ite a b c => sp.cIte + astExprW sp a + max (astExprW sp b) (astExprW sp c)
  | _, _, .caseOpt a b c => sp.cCaseOpt + astExprW sp a + max (astExprW sp b) (astExprW sp c)
  | _, _, .caseSum a b c => sp.cCaseSum + astExprW sp a + max (astExprW sp b) (astExprW sp c)
  | _, _, .tset a b c => sp.cTset + astExprW sp a + astExprW sp b + astExprW sp c
  | _, _, .foldrB k a b c => sp.cFoldrB k + astExprW sp a + astExprW sp b + k * astExprW sp c

@[expose] def astCompW (sp : AstCostSpec S O I) :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → Nat
  | _, _, .ret e => sp.cRet + astExprW sp e
  | _, _, .bind c k => sp.cBind + astCompW sp c + astCompW sp k
  | _, _, .sample s e => sp.cSample s + astExprW sp e
  | _, _, .query g e => sp.cQuery g + astExprW sp e
  | _, _, .ite e c d => sp.cCIte + astExprW sp e + max (astCompW sp c) (astCompW sp d)
  | _, _, .caseOpt e c d => sp.cCCaseOpt + astExprW sp e + max (astCompW sp c) (astCompW sp d)
  | _, _, .caseSum e c d => sp.cCCaseSum + astExprW sp e + max (astCompW sp c) (astCompW sp d)
  | _, _, .iter k e b => sp.cIter k + astExprW sp e + k * astCompW sp b
  | _, _, .findM k e b => sp.cFindM k + astExprW sp e + k * astCompW sp b
  | _, _, .anyM k e b => sp.cAnyM k + astExprW sp e + k * astCompW sp b
  | _, _, .mapM k e b => sp.cMapM k + astExprW sp e + k * astCompW sp b
  | _, _, .consumeFirstM k l p mk =>
      sp.cConsumeFirstM k + astExprW sp l + k * (astCompW sp p + astExprW sp mk)
  | _, _, .foldM k l z f => sp.cFoldM k + astExprW sp l + astExprW sp z + k * astCompW sp f

theorem astExprW_renameM (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      astExprW sp (e.renameM r) = astExprW sp e := by
  intro Γ Δ r t e; revert r
  induction e generalizing Δ <;> intro r <;> dsimp only [Expr.renameM, astExprW] <;> simp only [*]

theorem astCompW_renameM (sp : AstCostSpec S O I) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      astCompW sp (c.renameM r) = astCompW sp c := by
  intro Γ Δ r t c; revert r
  induction c generalizing Δ <;> intro r <;>
    dsimp only [Comp.renameM, astCompW] <;> simp only [astExprW_renameM, *]

theorem astExprW_renameM_le {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S} {e : Expr O Γ t} {n : Nat}
    (h : astExprW sp e ≤ n) : astExprW sp (e.renameM r) ≤ n := by rw [astExprW_renameM]; exact h

theorem astCompW_renameM_le {sp : AstCostSpec S O I} {Γ Δ : List (Ty S)}
    {r : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S} {c : Comp O I Γ t} {n : Nat}
    (h : astCompW sp c ≤ n) : astCompW sp (c.renameM r) ≤ n := by rw [astCompW_renameM]; exact h

theorem nat_add_max2_le {c e a b nc ne na nb nm n : Nat}
    (hc : c ≤ nc) (he : e ≤ ne) (ha : a ≤ na) (hb : b ≤ nb)
    (hm1 : na ≤ nm) (hm2 : nb ≤ nm) (hs : nc + ne + nm ≤ n) : c + e + max a b ≤ n :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add hc he)
    (Nat.max_le.2 ⟨Nat.le_trans ha hm1, Nat.le_trans hb hm2⟩)) hs

theorem nat_add_mul_le {c e b nc ne k nb n : Nat}
    (hc : c ≤ nc) (he : e ≤ ne) (hb : b ≤ nb) (hs : nc + ne + k * nb ≤ n) :
    c + e + k * b ≤ n :=
  Nat.le_trans (Nat.add_le_add (Nat.add_le_add hc he) (Nat.mul_le_mul_left k hb)) hs

theorem nat_add2_mul_le {c e1 e2 b nc n1 n2 k nb n : Nat}
    (hc : c ≤ nc) (h1 : e1 ≤ n1) (h2 : e2 ≤ n2) (hb : b ≤ nb) (hs : nc + n1 + n2 + k * nb ≤ n) :
    c + e1 + e2 + k * b ≤ n :=
  Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc h1) h2) (Nat.mul_le_mul_left k hb)) hs

theorem nat_add_mul_add_le {c l p mk nc nl k np nmk n : Nat}
    (hc : c ≤ nc) (hl : l ≤ nl) (hp : p ≤ np) (hmk : mk ≤ nmk)
    (hs : nc + nl + k * (np + nmk) ≤ n) : c + l + k * (p + mk) ≤ n :=
  Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add hc hl) (Nat.mul_le_mul_left k (Nat.add_le_add hp hmk))) hs

end MetricDefs

end Computational.Proofs.WordRAM.Compile.Auto.AstMetric

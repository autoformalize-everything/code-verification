/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsAssembly  -- proof-setup: allow-public-import statements use fsTblAdv/fsTblCoin
public import Computational.Proofs.ReductionDsl.OpQueryCost  -- proof-setup: allow-public-import statements use ovE/ovC/postC
public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import statements use PureMacroBundle/fsCostedRedsInst
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.ReductionDsl.FsAtomicBoundsSaltWire
import Computational.Proofs.ReductionDsl.FsAtomicMacrosCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifted `totalCost` discharges (`hcost`) for FS reductions (`FsLiftCost`)

Untrusted, proofs only. Provides generic `OpQueryCost` + `PureMacroBundle` combinators
(`ovE_le_nine_mul_size`, `ovE_compilePureExpr_le`, `ovC_compilePureComp_le`,
`liftE_compilePureExpr_cost_le5`, `liftC_compilePureComp_cost_le5`,
`liftRed_compilePureRed_totalCost_le5`) and unconditional `hcost` discharges (`pubRed_hcost`,
`lSaltRed_hcost`, `lWireRed_hcost`) for `fsCostedRedsInst`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.FsLiftCost

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Var Ops Expr Comp Iface GameCodec CostedReduction
  UniformSamplerTag bits one_le_bits atomicSig AtomicBaseUnif atomicFsOps B U64 BV256 slotAdT
  saltPrfTargetIface wireOtccaTargetIface fsaeadPubTargetIface fsaeadPubCodec slotOtccaCodec)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl OpQ qFree guardQ liftE
  liftC liftRed liftRed_init liftRed_handle liftRed_finish withOpQ_uCost postC ovE ovG ovC
  liftE_cost_le_add liftC_cost_le_add liftRed_totalCost_le_add)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fsTbl noStbl)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureExpr
  compilePureComp exprCostBound compCostBound compilePureExpr_cost_le castHandle compilePureRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (opPure opPtEncPk eqSlotAdExpr
  eqWireSaltCtExpr eqPlainExpr eqSaltExpr saltOfSlotAdExpr lIdsExpr lHeaderExpr
  eqWireSignalHdrExpr fitPlainExpr exprWkTop1 signalEncodeSerOnlyExpr sampleU64Comp
  sampleIdealComp optPtEqExpr eqLpubExpr optBytesEqExpr pkLitExpr eqFig8PubAdExpr)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (pubBaseTy pubMacroBundle swOpMacro
  lSaltMacroBundle lWireMacroBundle fsPubRedAtomic fsLSaltRedAtomic fsLWireRedAtomic
  fsCostedRedsBoundedWitness fsCostedRedsInst)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (pubOpC swOpCU lSaltSC lSaltQC lWireSC
  lWireQC pubOpMacro_cost_le pubOpMacro_size_le swOpMacro_cost_le swOpMacro_size_le
  lSaltSampMacro_cost_le lSaltQueryMacro_cost_le lWireSampMacro_cost_le lWireQueryMacro_cost_le
  lHeaderExpr_size signalEncodeSerOnlyExpr_size saltOfSlotAdExpr_size exprWkTop1_size
  compCostBound_le_UB exprCostBoundUB compCostBoundUB fsCostedRedsBoundedWitness_bounds
  compilePureRed_totalCost_le_UB)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsTblAdv)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.E2E (ratchetFsAdapterBudgetN)
open _root_.CryptoVerification.E2E.RAM (FsPubG SaltPrfG WireG)
open SessionPrim (sessPrimSpec)

/-! ## 1. Generic `OpQueryCost` and `PureMacroBundle` combinators -/

section Generic

section RenameAndLoopFree

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec.{0, 0} ι'}

@[simp] theorem qFree_renameM (tbl : OpQTbl O T') {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    qFree tbl (e.renameM ξ) = qFree tbl e := by
  induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

@[simp] theorem ovE_renameM (tbl : OpQTbl O T') {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) :
    ovE tbl (e.renameM ξ) = ovE tbl e := by
  induction e generalizing Δ <;> simp only [Expr.renameM, ovE, qFree, qFree_renameM, *] <;> rfl

@[simp] theorem ovG_renameM (tbl : OpQTbl O T') {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) (k : ℕ) :
    ovG tbl (e.renameM ξ) k = ovG tbl e k := by
  simp only [ovG, qFree_renameM, ovE_renameM]

@[simp] theorem ovC_renameM {I : Iface S T} (tbl : OpQTbl O T') {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t) :
    ovC tbl (c.renameM ξ) = ovC tbl c := by
  induction c generalizing Δ <;>
    simp only [Comp.renameM, ovC, ovG_renameM, ovE_renameM, qFree_renameM, *]

private theorem guardQ_cost_congr {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀}
    (tbl : OpQTbl O T') {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (e₁ : Expr O Γ₁ t) (e₂ : Expr O Γ₂ t) (c₁ : Comp O I' Γ₁ t) (c₂ : Comp O I' Γ₂ t)
    (hq : qFree tbl e₁ = qFree tbl e₂) (he : e₁.cost = e₂.cost) (hc : c₁.cost = c₂.cost) :
    (guardQ tbl e₁ c₁).cost = (guardQ tbl e₂ c₂).cost := by
  unfold guardQ; rw [hq]; cases qFree tbl e₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.cost, he, hc]

@[simp] theorem liftE_renameM_cost (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S}
    (e : Expr O Γ t) :
    (liftE I E tbl stbl (e.renameM ξ)).cost = (liftE I E tbl stbl e).cost := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [Expr.renameM, liftE, Comp.cost, Expr.cost]
  | op o a iha =>
    simp only [Expr.renameM, liftE]
    by_cases h : (tbl o).isSome = true
    · simp only [h, ↓reduceDIte, Comp.cost, iha]; erw [OpQ.postE_cost, OpQ.postE_cost]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceDIte]
      exact guardQ_cost_congr tbl (.op o (a.renameM ξ)) (.op o a) _ _
        (by simp only [qFree, qFree_renameM]) (by simp only [Expr.cost, Expr.renameM_cost])
        (by simp only [Comp.cost, Expr.cost, iha])
  | _ =>
    simp only [Expr.renameM, liftE]
    refine guardQ_cost_congr tbl _ _ _ _ (by simp only [qFree, qFree_renameM])
      (by simp only [Expr.cost, Expr.renameM_cost]) ?_
    simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.wk2, Comp.renameM_cost, *]

private theorem ite_cost_congr {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀}
    {b₁ b₂ : Bool} {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (t₁ f₁ : Comp O I' Γ₁ t) (t₂ f₂ : Comp O I' Γ₂ t)
    (hb : b₁ = b₂) (ht : t₁.cost = t₂.cost) (hf : f₁.cost = f₂.cost) :
    (if b₁ then t₁ else f₁).cost = (if b₂ then t₂ else f₂).cost := by
  rw [hb]; cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, ht, hf]

@[simp] theorem liftC_renameM_cost (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S}
    (c : Comp O I Γ t) :
    (liftC I E tbl stbl (c.renameM ξ)).cost = (liftC I E tbl stbl c).cost := by
  induction c generalizing Δ with
  | ret _ => simp only [Comp.renameM, liftC, liftE_renameM_cost]
  | bind _ _ ihc ihk => simp only [Comp.renameM, liftC, Comp.cost, ihc, ihk]
  | sample s e =>
    simp only [Comp.renameM, liftC]
    by_cases hs : (stbl s).isSome = true <;>
      (simp only [hs, Bool.false_eq_true, ↓reduceDIte]
       refine ite_cost_congr _ _ _ _ (qFree_renameM tbl ξ e) ?_
         (by simp only [Comp.cost, Expr.cost, liftE_renameM_cost])
       dsimp only [Comp.cost]; erw [Expr.renameM_cost])
  | query _ e =>
    simp only [Comp.renameM, liftC]
    refine ite_cost_congr _ _ _ _ (qFree_renameM tbl ξ e)
      (by dsimp only [Comp.cost]; erw [Expr.renameM_cost])
      (by simp only [Comp.cost, Expr.cost, liftE_renameM_cost])
  | _ =>
    simp only [Comp.renameM, liftC]
    refine ite_cost_congr _ _ _ _ (by simp only [qFree_renameM])
      (by simp only [Comp.cost, Expr.renameM_cost, *]) ?_
    simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.renameM_cost, liftE_renameM_cost, *]

/-- `true` iff `e` contains no bounded list-loop expression (`.findB`/`.anyB`/`.mapB`/`.foldrB`). -/
@[expose] def loopFreeE : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => loopFreeE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .letE a b | _, _, .tget a b => loopFreeE a && loopFreeE b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
    loopFreeE c && loopFreeE a && loopFreeE b
  | _, _, .findB _ _ _ | _, _, .anyB _ _ _ | _, _, .mapB _ _ _ | _, _, .foldrB _ _ _ _ => false

/-- On any loop-free expression over a `postC ≤ 1` table, `ovE` is at most `9 * e.size`. -/
theorem ovE_le_nine_mul_size {tbl : OpQTbl O T'} (hp : ∀ o, postC tbl o ≤ 1)
    {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} (hlf : loopFreeE e = true) :
    ovE tbl e ≤ 9 * e.size := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp only [ovE, Nat.zero_le]
  | mulK k _ iha | divK k _ iha | modK k _ iha =>
    have := iha hlf; have := one_le_bits k; simp only [ovE, Expr.size]; split_ifs <;> omega
  | not _ iha | fst _ iha | snd _ iha | inl _ iha | inr _ iha | some _ iha | len _ iha
  | tconst _ iha =>
    have := iha hlf; simp only [ovE, Expr.size]; split_ifs <;> omega
  | op o _ iha =>
    have := iha hlf; have := hp o; simp only [ovE, Expr.size]; split_ifs <;> omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | letE _ _ iha ihb | tget _ _ iha ihb =>
    simp only [loopFreeE, Bool.and_eq_true] at hlf
    have := iha hlf.1; have := ihb hlf.2; simp only [ovE, Expr.size]; split_ifs <;> omega
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb =>
    simp only [loopFreeE, Bool.and_eq_true] at hlf
    have := ihc hlf.1.1; have := iha hlf.1.2; have := ihb hlf.2
    simp only [ovE, Expr.size]; split_ifs <;> omega
  | findB _ _ _ _ _ | anyB _ _ _ _ _ | mapB _ _ _ _ _ | foldrB _ _ _ _ _ _ _ => cases hlf

end RenameAndLoopFree

section MacroOvBound

/-- Exact `1×` node-for-node upper bound on `ovE tbl (compilePureExpr M e)`. -/
@[expose] def exprOvBound {S : Sig} {O : Ops S} (opOv : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => exprOvBound opOv a + exprOvBound opOv b + 6
  | _, _, .letE a b => exprOvBound opOv a + exprOvBound opOv b + 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOvBound opOv a + 3
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
    exprOvBound opOv c + exprOvBound opOv a + exprOvBound opOv b + 3
  | _, _, .tset m i a => exprOvBound opOv m + exprOvBound opOv i + exprOvBound opOv a + 9
  | _, _, .op o a => exprOvBound opOv a + opOv o + 1
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
    exprOvBound opOv l + K * (exprOvBound opOv p + 1) + 2
  | _, _, .foldrB K l z f =>
    exprOvBound opOv l + exprOvBound opOv z + K * (exprOvBound opOv f + 6) + 9

/-- Exact `1×` node-for-node upper bound on `ovC tbl (compilePureComp M c)`. -/
@[expose] def compOvBound {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opOv : O.Op → ℕ) (sOv : I.smp.Samp → ℕ) (qOv : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => exprOvBound opOv e
  | _, _, .bind c k => compOvBound opOv sOv qOv c + compOvBound opOv sOv qOv k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    exprOvBound opOv b + 3 + compOvBound opOv sOv qOv c + compOvBound opOv sOv qOv d
  | _, _, .sample s e => exprOvBound opOv e + sOv s
  | _, _, .query g e => exprOvBound opOv e + qOv g
  | _, _, .iter n e body => exprOvBound opOv e + 3 + n * compOvBound opOv sOv qOv body
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
    exprOvBound opOv l + 3 + K * compOvBound opOv sOv qOv p
  | _, _, .consumeFirstM K l p mk =>
    exprOvBound opOv l + K * (exprOvBound opOv mk + compOvBound opOv sOv qOv p + 20) + 14
  | _, _, .foldM K l z f =>
    exprOvBound opOv l + exprOvBound opOv z + K * compOvBound opOv sOv qOv f + 6

/-- **Additive expression macro-lift overhead bound** (unconditional on all `Expr`). -/
theorem ovE_compilePureExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (tbl : OpQTbl O₂ T') (M : PureMacroBundle O₁ O₂ I₁ I₂) (opOv : O₁.Op → ℕ)
    (hOp : ∀ o, ovE tbl (M.opMacro o) ≤ opOv o)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) :
    ovE tbl (compilePureExpr M e) ≤ exprOvBound opOv e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp only [compilePureExpr, ovE, exprOvBound, le_rfl]
  | op o _ iha =>
    have := hOp o; simp only [compilePureExpr, ovE, Expr.wkTop1, ovE_renameM, exprOvBound]
    split_ifs <;> omega
  | findB K _ _ ihl ihp | anyB K _ _ ihl ihp | mapB K _ _ ihl ihp =>
    have := Nat.mul_le_mul_left K (Nat.add_le_add_right ihp 1)
    simp only [compilePureExpr, ovE, exprOvBound]; split_ifs <;> omega
  | foldrB K _ _ _ ihl ihz ihf =>
    have := Nat.mul_le_mul_left K (Nat.add_le_add_right ihf 6)
    simp only [compilePureExpr, ovE, exprOvBound]; split_ifs <;> omega
  | _ => simp only [compilePureExpr, ovE, exprOvBound]; split_ifs <;> omega

/-- **Additive computation macro-lift overhead bound** (unconditional on all `Comp`). -/
theorem ovC_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (tbl : OpQTbl O₂ T') (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (opOv : O₁.Op → ℕ) (sOv : I₁.smp.Samp → ℕ) (qOv : I₁.Tag → ℕ)
    (hOp : ∀ o, ovE tbl (M.opMacro o) ≤ opOv o)
    (hSamp : ∀ s, ovC tbl (M.sampMacro s) ≤ sOv s)
    (hQuery : ∀ g, ovC tbl (M.queryMacro g) ≤ qOv g)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    ovC tbl (compilePureComp M c) ≤ compOvBound opOv sOv qOv c := by
  have hE := fun {Γ' t'} (e : Expr O₁ Γ' t') => ovE_compilePureExpr_le tbl M opOv hOp e
  induction c with
  | ret e => exact hE e
  | bind _ _ ihc ihk => simp only [compilePureComp, ovC, compOvBound]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have := hE b; simp only [compilePureComp, ovC, ovG, compOvBound]; split_ifs <;> omega
  | sample s e =>
    have := hE e; have := hSamp s
    simp only [compilePureComp, ovC, compWkTop1, ovC_renameM, compOvBound]; omega
  | query g e =>
    have := hE e; have := hQuery g
    simp only [compilePureComp, ovC, compWkTop1, ovC_renameM, compOvBound]; omega
  | iter n e _ ihb =>
    have := hE e; have := Nat.mul_le_mul_left n ihb
    simp only [compilePureComp, ovC, ovG, compOvBound]; split_ifs <;> omega
  | findM K l _ ihp | anyM K l _ ihp | mapM K l _ ihp =>
    have := hE l; have := Nat.mul_le_mul_left K ihp
    simp only [compilePureComp, ovC, ovG, compOvBound]; split_ifs <;> omega
  | consumeFirstM K l p mk ihp =>
    have := hE l; have := hE mk
    have := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add (hE mk) ihp) 20)
    have := Nat.mul_le_mul_left K (show ovC tbl (compilePureComp M p) ≤
      exprOvBound opOv mk + compOvBound opOv sOv qOv p + 20 by omega)
    simp only [compilePureComp, ovC, compOvBound]; split_ifs <;> omega
  | foldM K l z _ ihf =>
    have := hE l; have := hE z; have := Nat.mul_le_mul_left K ihf
    simp only [compilePureComp, ovC, compOvBound]; split_ifs <;> omega

theorem liftRed_compilePureRed_totalCost_le_add {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' κ : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} {G : OracleSpec.{0, 0} κ}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} (E : TEmbed T T') (tbl : OpQTbl O₂ T')
    {C₁ : GameCodec S₁ G} (C₂ : GameCodec S₂ G)
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {rIn₁ : Ty S₁}
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ .unit .bool .bool)
    (hQ : mapTy M.baseTy C₁.Q = C₂.Q) (hR : mapTy M.baseTy C₁.R = C₂.R)
    {cBase oInit oHandle oFin : ℕ} (q : ℕ)
    (hbase : (compilePureRed C₂ M R hQ hR).totalCost q ≤ cBase)
    (hi : ovC tbl (compilePureComp M R.init) ≤ oInit)
    (hh : ovC tbl (compilePureComp M R.handle) ≤ oHandle)
    (hf : ovC tbl (compilePureComp M R.finish) ≤ oFin) :
    (liftRed I₂ E tbl (noStbl I₂) (compilePureRed C₂ M R hQ hR)).totalCost q ≤
      cBase + oInit + q * oHandle + oFin := by
  have h0 := liftRed_totalCost_le_add (I := I₂) (E := E) (tbl := tbl) (stbl := noStbl I₂)
    (compilePureRed C₂ M R hQ hR) q
  have hh' : ovC tbl (compilePureRed C₂ M R hQ hR).handle ≤ oHandle := by
    rcases C₂ with ⟨_, _, _, _, _⟩; dsimp only at hQ hR; subst hQ; subst hR; exact hh
  have := Nat.mul_le_mul_left q hh'
  have hinit : ovC tbl (compilePureRed C₂ M R hQ hR).init ≤ oInit := hi
  have hfin : ovC tbl (compilePureRed C₂ M R hQ hR).finish ≤ oFin := hf
  exact h0.trans (by omega)

end MacroOvBound

section MacroCostLe5

/-- `true` iff `e` contains no `.op` nodes. -/
@[expose] def noOpE {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noOpE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .letE a b
  | _, _, .tget a b => noOpE a && noOpE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => noOpE a && noOpE b && noOpE c

/-- `true` iff every `.foldrB` in `e` has op-free operands. -/
@[expose] def cleanE {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => cleanE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .letE a b
  | _, _, .tget a b => cleanE a && cleanE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
    cleanE a && cleanE b && cleanE c
  | _, _, .foldrB _ l z f => noOpE l && noOpE z && noOpE f

/-- `true` iff `c` avoids `.consumeFirstM` and all embedded expressions satisfy `cleanE`. -/
@[expose] def cleanC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => cleanE e
  | _, _, .bind c k => cleanC c && cleanC k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    cleanE b && cleanC c && cleanC d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    cleanE e && cleanC b
  | _, _, .consumeFirstM _ _ _ _ => false
  | _, _, .foldM _ l z f => cleanE l && cleanE z && cleanC f

theorem qFree_compilePureExpr_of_noOpE {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (tbl : OpQTbl O₂ T') (M : PureMacroBundle O₁ O₂ I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} {e : Expr O₁ Γ t} (h : noOpE e = true) :
    qFree tbl (compilePureExpr M e) = true := by
  induction e with
  | op _ _ _ => cases h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | letE _ _ iha ihb
  | tget _ _ iha ihb =>
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [compilePureExpr, qFree, iha h.1, ihb h.2, Bool.and_self]
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [compilePureExpr, qFree, ihc h.1.1, iha h.1.2, ihb h.2, Bool.and_self]
  | _ => simp_all [noOpE, compilePureExpr, qFree]

theorem one_le_exprCostBound {S : Sig} {O : Ops S} (opC : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    1 ≤ exprCostBound opC e := by
  induction e with
  | nat n => exact one_le_bits n
  | mulK k _ _ | divK k _ _ | modK k _ _ => have := one_le_bits k; simp only [exprCostBound]; omega
  | _ => simp only [exprCostBound]; omega

private theorem max_add_le_five_mul {a b x y k : ℕ} (ha : a + k ≤ 5 * x) (hb : b + k ≤ 5 * y) :
    max a b + k ≤ 5 * max x y := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; have := max_le (ha.trans (by omega)) hb; omega
  · rw [max_eq_left h]; have := max_le ha (hb.trans (by omega)); omega

private theorem mul_succ_le_five {K a x : ℕ} (h : a ≤ 5 * x) :
    K * (a + 1) ≤ 5 * (K * (x + 1)) := by
  have := Nat.mul_le_mul_left K (show a + 1 ≤ 5 * (x + 1) by omega)
  have : K * (5 * (x + 1)) = 5 * (K * (x + 1)) := by ring
  omega

private theorem mul_succ_le_five2 {K a x : ℕ} (h : a + 2 ≤ 5 * x) :
    K * (a + 1) ≤ 5 * (K * (x + 1)) :=
  mul_succ_le_five (by omega)

/-- **`5×` branch-`max`-preserving expression lift bound.** -/
theorem liftE_compilePureExpr_cost_le5 {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} (E : TEmbed T T') (tbl : OpQTbl O₂ T')
    (stbl : SampQTbl I₂ T') (M : PureMacroBundle O₁ O₂ I₁ I₂) (opC : O₁.Op → ℕ)
    (hOpCost : ∀ o, (M.opMacro o).cost + 1 ≤ opC o)
    (hOpLift : ∀ o, (liftE I₂ E tbl stbl (M.opMacro o)).cost + 3 ≤ 5 * opC o)
    {Γ : List (Ty S₁)} {t : Ty S₁} {e : Expr O₁ Γ t} (hcl : cleanE e = true) :
    (liftE I₂ E tbl stbl (compilePureExpr M e)).cost + 2 ≤ 5 * exprCostBound opC e := by
  have hC := fun {Γ' t'} (e' : Expr O₁ Γ' t') => compilePureExpr_cost_le M opC hOpCost e'
  induction e with
  | var _ | unit | bool _ | none | nil =>
    simp only [compilePureExpr, liftE, Comp.cost, Expr.cost, exprCostBound]; omega
  | nat n =>
    have := one_le_bits n
    simp only [compilePureExpr, liftE, Comp.cost, Expr.cost, exprCostBound]; omega
  | mulK k a iha | divK k a iha | modK k a iha =>
    have := iha hcl; have := one_le_bits k; have := hC a
    simp only [compilePureExpr, liftE, guardQ, exprCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost] <;> omega
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha
  | tconst a iha =>
    have := iha hcl; have := hC a
    simp only [compilePureExpr, liftE, guardQ, exprCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost] <;> omega
  | op o a iha =>
    have := iha hcl; have := hOpLift o; have hc := hC (.op o a)
    have h1 := one_le_exprCostBound opC (.op o a)
    simp only [compilePureExpr, Expr.wkTop1, exprCostBound] at hc h1 ⊢
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.cost, liftE_renameM_cost] <;> omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | letE a b iha ihb | tget a b iha ihb =>
    simp only [cleanE, Bool.and_eq_true] at hcl
    have := iha hcl.1; have := ihb hcl.2; have := hC a; have := hC b
    simp only [compilePureExpr, liftE, guardQ, exprCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.renameM_cost] <;> omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
    simp only [cleanE, Bool.and_eq_true] at hcl
    have := ihc hcl.1.1; have := hC c
    have := max_le_max (hC a) (hC b)
    have := max_add_le_five_mul (iha hcl.1.2) (ihb hcl.2)
    simp only [compilePureExpr, liftE, guardQ, exprCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.renameM_cost] <;> omega
  | tset m i a ihm ihi iha =>
    simp only [cleanE, Bool.and_eq_true] at hcl
    have := ihm hcl.1.1; have := ihi hcl.1.2; have := iha hcl.2
    have := hC m; have := hC i; have := hC a
    simp only [compilePureExpr, liftE, guardQ, exprCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.wk2, Comp.renameM_cost] <;> omega
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    simp only [cleanE, Bool.and_eq_true] at hcl
    have := ihl hcl.1; have hp := ihp hcl.2; have := hC l
    have := Nat.mul_le_mul_left K (Nat.add_le_add_right (hC p) 1)
    have := mul_succ_le_five2 (K := K) hp
    simp only [compilePureExpr, liftE, guardQ, exprCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> omega
  | foldrB K l z f _ _ _ =>
    simp only [cleanE, Bool.and_eq_true] at hcl
    have hql := qFree_compilePureExpr_of_noOpE tbl M hcl.1.1
    have hqz := qFree_compilePureExpr_of_noOpE tbl M hcl.1.2
    have hqf := qFree_compilePureExpr_of_noOpE tbl M hcl.2
    have hc := hC (.foldrB K l z f); have := one_le_exprCostBound opC (.foldrB K l z f)
    simp only [compilePureExpr] at hc ⊢
    simp only [liftE, guardQ, qFree, hql, hqz, hqf, Bool.and_self, ↓reduceIte, Comp.cost]; omega

/-- **`5×` branch-`max`-preserving computation lift bound.** -/
theorem liftC_compilePureComp_cost_le5 {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} (E : TEmbed T T') (tbl : OpQTbl O₂ T')
    (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (opC : O₁.Op → ℕ) (sC : I₁.smp.Samp → ℕ) (qC : I₁.Tag → ℕ)
    (hOpCost : ∀ o, (M.opMacro o).cost + 1 ≤ opC o)
    (hOpLift : ∀ o, (liftE I₂ E tbl (noStbl I₂) (M.opMacro o)).cost + 3 ≤ 5 * opC o)
    (hSampLift : ∀ s, (liftC I₂ E tbl (noStbl I₂) (M.sampMacro s)).cost + 2 ≤ 5 * sC s)
    (hQueryLift : ∀ g, (liftC I₂ E tbl (noStbl I₂) (M.queryMacro g)).cost + 2 ≤ 5 * qC g)
    {Γ : List (Ty S₁)} {t : Ty S₁} {c : Comp O₁ I₁ Γ t} (hcl : cleanC c = true) :
    (liftC I₂ E tbl (noStbl I₂) (compilePureComp M c)).cost ≤ 5 * compCostBound opC sC qC c := by
  have hEL := fun {Γ' t'} {e : Expr O₁ Γ' t'} (h : cleanE e = true) =>
    liftE_compilePureExpr_cost_le5 E tbl (noStbl I₂) M opC hOpCost hOpLift h
  have hEC := fun {Γ' t'} (e : Expr O₁ Γ' t') => compilePureExpr_cost_le M opC hOpCost e
  induction c with
  | ret _ => have := hEL hcl; simp only [compilePureComp, liftC, compCostBound]; omega
  | bind _ _ ihc ihk =>
    simp only [cleanC, Bool.and_eq_true] at hcl
    have := ihc hcl.1; have := ihk hcl.2; simp only [compilePureComp, liftC, Comp.cost, compCostBound]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    simp only [cleanC, Bool.and_eq_true] at hcl
    have := hEL hcl.1.1; have := hEC b
    have := max_add_le_five_mul (k := 0) (ihc hcl.1.2) (ihd hcl.2)
    simp only [compilePureComp, liftC, compCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.renameM_cost] <;> omega
  | sample s _ =>
    have := hEL hcl; have := hSampLift s
    simp only [compilePureComp, liftC, Comp.cost, compWkTop1, liftC_renameM_cost, compCostBound]; omega
  | query g _ =>
    have := hEL hcl; have := hQueryLift g
    simp only [compilePureComp, liftC, Comp.cost, compWkTop1, liftC_renameM_cost, compCostBound]; omega
  | iter n e body ihb =>
    simp only [cleanC, Bool.and_eq_true] at hcl
    have := hEL hcl.1; have := hEC e; have hb := ihb hcl.2
    have := mul_succ_le_five (K := n) hb
    simp only [compilePureComp, liftC, compCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> omega
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
    simp only [cleanC, Bool.and_eq_true] at hcl
    have := hEL hcl.1; have := hEC l; have hp := ihp hcl.2
    have := mul_succ_le_five (K := K) hp
    simp only [compilePureComp, liftC, compCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> omega
  | consumeFirstM _ _ _ _ _ => cases hcl
  | foldM K l z f ihf =>
    simp only [cleanC, Bool.and_eq_true] at hcl
    have := hEL hcl.1.1; have := hEL hcl.1.2; have := hEC l; have := hEC z; have hf := ihf hcl.2
    have := mul_succ_le_five (K := K) hf
    simp only [compilePureComp, liftC, compCostBound]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.wk1, Comp.renameM_cost] <;> omega

/-- **`5×` lifted single-stage `totalCost` bound** for `compilePureRed`. -/
theorem liftRed_compilePureRed_totalCost_le5 {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' κ : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} {G : OracleSpec.{0, 0} κ}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} (E : TEmbed T T') (tbl : OpQTbl O₂ T')
    {C₁ : GameCodec S₁ G} (C₂ : GameCodec S₂ G)
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {rIn₁ : Ty S₁}
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ .unit .bool .bool)
    (hQ : mapTy M.baseTy C₁.Q = C₂.Q) (hR : mapTy M.baseTy C₁.R = C₂.R)
    (opC : O₁.Op → ℕ) (sC : I₁.smp.Samp → ℕ) (qC : I₁.Tag → ℕ)
    (hOpCost : ∀ o, (M.opMacro o).cost + 1 ≤ opC o)
    (hOpLift : ∀ o, (liftE I₂ E tbl (noStbl I₂) (M.opMacro o)).cost + 3 ≤ 5 * opC o)
    (hSampLift : ∀ s, (liftC I₂ E tbl (noStbl I₂) (M.sampMacro s)).cost + 2 ≤ 5 * sC s)
    (hQueryLift : ∀ g, (liftC I₂ E tbl (noStbl I₂) (M.queryMacro g)).cost + 2 ≤ 5 * qC g)
    (hcli : cleanC R.init = true) (hclh : cleanC R.handle = true) (hclf : cleanC R.finish = true)
    {cInit cHandle cFin : ℕ}
    (hi : compCostBound opC sC qC R.init ≤ cInit)
    (hh : compCostBound opC sC qC R.handle ≤ cHandle)
    (hf : compCostBound opC sC qC R.finish ≤ cFin) (q : ℕ) :
    (liftRed I₂ E tbl (noStbl I₂) (compilePureRed C₂ M R hQ hR)).totalCost q ≤
      5 * cInit + q * max I₂.uCost (5 * cHandle + C₂.codecCost) + 5 * cFin := by
  rcases C₂ with ⟨_, _, _, _, cc₂⟩; dsimp only at hQ hR; subst hQ; subst hR
  have h5 := fun {Γ t} {c : Comp O₁ I₁ Γ t} (h : cleanC c = true) =>
    liftC_compilePureComp_cost_le5 E tbl M opC sC qC hOpCost hOpLift hSampLift hQueryLift h
  have li := (h5 hcli).trans (Nat.mul_le_mul_left 5 hi)
  have lh := (h5 hclh).trans (Nat.mul_le_mul_left 5 hh)
  have lf := (h5 hclf).trans (Nat.mul_le_mul_left 5 hf)
  have hmul := Nat.mul_le_mul_left q (max_le_max (le_refl I₂.uCost) (Nat.add_le_add_right lh cc₂))
  simp only [CostedReduction.totalCost, liftRed_init, liftRed_handle, liftRed_finish,
    withOpQ_uCost, compilePureRed, castHandle]
  exact Nat.add_le_add (Nat.add_le_add li hmul) lf

end MacroCostLe5

end Generic

/-! ## 2. Unconditional `hcost` discharges for `fsCostedRedsInst` -/

section FsMacroLiftBounds

private theorem poly_le_ratchetFsAdapterBudgetN (qR qep : ℕ) :
    16780000 + 16780000 * qR + 1024 * qR ^ 2 ≤ ratchetFsAdapterBudgetN qR qep := by
  unfold ratchetFsAdapterBudgetN; nlinarith

variable {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)

theorem postC_fsTbl {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (o : (atomicFsOps ℓ Pt C encT).Op) : postC (fsTbl ℓ Pt pe C encT) o ≤ 1 := by
  rcases o with o | o | o
  · simp [postC, fsTbl, OpQTbl.sum, OpQTbl.none']
  · cases o; exact le_rfl
  · cases o <;> exact le_rfl

private theorem fsTbl_inl_isSome_false {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o : ReductionDsl.AtomicPureOp) :
    (fsTbl ℓ Pt pe C encT (.inl o)).isSome = false := rfl

private theorem fsTbl_ptEnc_isSome {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    (fsTbl ℓ Pt pe C encT (.inr (.inl .ptEncPk))).isSome = true := rfl

private theorem postC_fsTbl_ptEnc {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    postC (fsTbl ℓ Pt pe C encT) (.inr (.inl .ptEncPk)) = 1 := rfl

private theorem ovE_eqSlotAd_le {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ovE (fsTbl ℓ Pt pe C encT)
      (eqSlotAdExpr ℓ Pt C encT (Γ := [.prod slotAdT slotAdT]) (.fst (.var .zero)) (.snd (.var .zero))) ≤ 80 := by
  simp [eqSlotAdExpr, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr,
    opPure, opPtEncPk, ovE, qFree, fsTbl_inl_isSome_false C encT pe,
    fsTbl_ptEnc_isSome C encT pe, postC_fsTbl_ptEnc C encT pe]

private theorem ovE_lHeader_var_le {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ovE (fsTbl ℓ Pt pe C encT) (lHeaderExpr ℓ Pt C encT (Γ := [slotAdT]) (.var .zero)) ≤ 40 := by
  simp [lHeaderExpr, pkLitExpr, opPure, opPtEncPk, ovE, qFree, fsTbl_inl_isSome_false C encT pe,
    fsTbl_ptEnc_isSome C encT pe, postC_fsTbl_ptEnc C encT pe]

private theorem ovC_sampleIdealComp_le {ι ι' : Type} {T : OracleSpec.{0, 0} ι}
    {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T} (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      ovC (fsTbl ℓ Pt pe C encT) (sampU (Γ := Γ) b) = 0) :
    ovC (fsTbl ℓ Pt pe C encT) (sampleIdealComp ℓ Pt C encT sampU) ≤ 2500 := by
  have hret : ovE (fsTbl ℓ Pt pe C encT)
      (let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT := .var (.succ (.succ .zero))
       .pair (.pair (.letE (.pair (lHeaderExpr ℓ Pt C encT a) (.var (.succ .zero)))
         (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))) (.var .zero))
         (saltOfSlotAdExpr ℓ Pt C encT a)) ≤ 2500 := by
    refine (ovE_le_nine_mul_size (postC_fsTbl C encT pe) rfl).trans ?_
    have hhdr := lHeaderExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT]) (.var (.succ (.succ .zero)))
    have hser := signalEncodeSerOnlyExpr_size C ℓ encT
    have hsalt := saltOfSlotAdExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT]) (.var (.succ (.succ .zero)))
    simp only [Expr.size] at hhdr hsalt; simp only [Expr.size, exprWkTop1_size]; omega
  dsimp only [sampleIdealComp, sampleU64Comp]
  simp only [ovC, ovG, qFree, opPure, fsTbl_inl_isSome_false C encT pe, hU, Bool.not_false,
    Bool.and_self, ↓reduceIte, Nat.zero_add]
  exact hret

private theorem pubOpMacro_lift_le (hℓ : ℓ < 10 ^ 6) (o) :
    (liftE (fsaeadPubTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIface ℓ Pt))
      ((pubMacroBundle (Pt := Pt) C ℓ encT).opMacro o)).cost + 3 ≤ 5 * pubOpC o := by
  have hc := pubOpMacro_cost_le (Pt := Pt) C ℓ encT hℓ o
  have hl := liftE_cost_le_add (I := fsaeadPubTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ)) (tbl := fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ))
    (stbl := noStbl (fsaeadPubTargetIface ℓ Pt)) ((pubMacroBundle (Pt := Pt) C ℓ encT).opMacro o)
  have hsz := pubOpMacro_size_le (Pt := Pt) C ℓ encT o
  have h9 := ovE_le_nine_mul_size
    (postC_fsTbl C encT (TEmbed.primL (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ)))
    (e := (pubMacroBundle (Pt := Pt) C ℓ encT).opMacro o) (by cases o; rfl)
  dsimp only [fsTblAdv, pubOpC] at hc hl ⊢; omega

private theorem pubQueryMacro_lift_le (hℓ : ℓ < 10 ^ 6) (g) :
    (liftC (fsaeadPubTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIface ℓ Pt))
      ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g)).cost + 2 ≤ 5 * 94000 := by
  have hdiv : ℓ / 32 ≤ 31250 := by omega
  have hc : ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g).cost + 2 ≤ 94000 := by
    cases g <;> (
      dsimp only [pubMacroBundle, CryptoGames.FSAEAD.Costed.fsaeadIface, mapTy, pubBaseTy]
      simp only [Comp.cost, Expr.cost]
      omega)
  have hl := liftC_cost_le_add (I := fsaeadPubTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ)) (tbl := fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ))
    (stbl := noStbl (fsaeadPubTargetIface ℓ Pt)) ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g)
  have hov : ovC (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ))
      ((pubMacroBundle (Pt := Pt) C ℓ encT).queryMacro g) = 0 := by cases g <;> rfl
  omega

variable [DecidableEq Pt] (idOf : Party → IdentityKey)

private theorem swOpMacro_ovE_le4 {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o) :
    ovE (fsTbl ℓ Pt pe C encT) (swOpMacro (Pt := Pt) C ℓ encT idOf o) + 3 ≤ 4 * swOpCU o := by
  have hsz := swOpMacro_size_le (Pt := Pt) C ℓ encT idOf o
  match o with
  | .inl .enc | .inl .dec | .inr (.inl .enc) | .inr (.inl .dec) =>
    refine (Nat.add_le_add_right (ovE_le_nine_mul_size (postC_fsTbl C encT pe) rfl) 3).trans ?_
    dsimp only [swOpCU]; omega
  | .inl .eqAD | .inr (.inl .eqAD) =>
    exact (Nat.add_le_add_right (ovE_eqSlotAd_le C encT pe) 3).trans (by dsimp [swOpCU]; omega)
  | .inr (.inr .hdrOf) =>
    exact (Nat.add_le_add_right (ovE_lHeader_var_le C encT pe) 3).trans (by dsimp [swOpCU]; omega)
  | .inl .saltOf | .inr (.inl .saltOf) => simp [swOpMacro, saltOfSlotAdExpr, swOpCU, ovE, qFree]
  | .inl .eqM | .inr (.inl .eqM) =>
    simp [swOpMacro, eqPlainExpr, opPure, swOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  | .inl .eqC | .inr (.inl .eqC) =>
    simp [swOpMacro, eqWireSaltCtExpr, opPure, swOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  | .inl .eqSalt | .inr (.inl .eqSalt) =>
    simp [swOpMacro, eqSaltExpr, opPure, swOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  | .inr (.inr .idsOf) =>
    simp [swOpMacro, lIdsExpr, opPure, swOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  | .inr (.inr .eqHdr) =>
    simp [swOpMacro, eqWireSignalHdrExpr, optBytesEqExpr, opPure, swOpCU, ovE, qFree,
      fsTbl_inl_isSome_false C encT pe]
  | .inr (.inr .fitPlainOp) =>
    simp [swOpMacro, fitPlainExpr, opPure, swOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]

private theorem lWireOpMacro_lift_le (hℓ : ℓ < 10 ^ 6) (o) :
    (liftE (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIface ℓ Pt))
      ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).opMacro o)).cost + 3 ≤ 5 * swOpCU o := by
  have := swOpMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ o
  have hl := liftE_cost_le_add (I := wireOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (tbl := fsTblAdv ℓ Pt C encT (WireG ℓ))
    (stbl := noStbl (wireOtccaTargetIface ℓ Pt)) (swOpMacro (Pt := Pt) C ℓ encT idOf o)
  have := swOpMacro_ovE_le4 C encT idOf (TEmbed.primL (sessPrimSpec ℓ Pt) (WireG ℓ)) o
  dsimp only [lWireMacroBundle, fsTblAdv] at hl ⊢; omega

private theorem lWireSampMacro_lift_le (s) :
    (liftC (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIface ℓ Pt))
      ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * lWireSC s := by
  have := lWireSampMacro_cost_le (Pt := Pt) C ℓ encT idOf s
  have hl := liftC_cost_le_add (I := wireOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (tbl := fsTblAdv ℓ Pt C encT (WireG ℓ))
    (stbl := noStbl (wireOtccaTargetIface ℓ Pt)) ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
  rcases s with e | (_ | N | e)
  · exact nomatch e
  · have : ovC (fsTblAdv ℓ Pt C encT (WireG ℓ))
      ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro (.inr .bool)) = 0 := rfl; omega
  · have : ovC (fsTblAdv ℓ Pt C encT (WireG ℓ))
      ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro (.inr (.index N))) = 0 := rfl; omega
  · exact nomatch e

private theorem lWireQueryMacro_lift_le (hℓ : ℓ < 10 ^ 6) (g) :
    (liftC (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIface ℓ Pt))
      ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)).cost + 2 ≤ 5 * lWireQC g := by
  have := lWireQueryMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ g
  have hl := liftC_cost_le_add (I := wireOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ)) (tbl := fsTblAdv ℓ Pt C encT (WireG ℓ))
    (stbl := noStbl (wireOtccaTargetIface ℓ Pt)) ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)
  have : ovC (fsTblAdv ℓ Pt C encT (WireG ℓ)) ((lWireMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g) = 0 := by
    cases g <;> rfl
  omega

private def swOpOv :
    (CryptoGames.OTCCA.Costed.OtccaOp ⊕
      (CryptoGames.OTCCA.Costed.OtccaOp ⊕ CryptoGames.AEAD.Costed.WireOp)) → ℕ
  | .inl .eqSalt | .inr (.inl .eqSalt) | .inl .saltOf | .inr (.inl .saltOf) => 0
  | _ => 6000

private theorem swOpMacro_ovE_le_swOpOv {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o) :
    ovE (fsTbl ℓ Pt pe C encT) (swOpMacro (Pt := Pt) C ℓ encT idOf o) ≤ swOpOv o := by
  have hsz := swOpMacro_size_le (Pt := Pt) C ℓ encT idOf o
  have h9 := ovE_le_nine_mul_size (postC_fsTbl C encT pe) (e := swOpMacro (Pt := Pt) C ℓ encT idOf o) (by
    rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _)) <;> rfl)
  match o with
  | .inl .eqSalt | .inr (.inl .eqSalt) =>
    simp [swOpMacro, eqSaltExpr, opPure, swOpOv, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  | .inl .saltOf | .inr (.inl .saltOf) =>
    simp [swOpMacro, saltOfSlotAdExpr, swOpOv, ovE, qFree]
  | .inl .enc | .inl .dec | .inl .eqAD | .inl .eqM | .inl .eqC
  | .inr (.inl .enc) | .inr (.inl .dec) | .inr (.inl .eqAD) | .inr (.inl .eqM) | .inr (.inl .eqC)
  | .inr (.inr .idsOf) | .inr (.inr .hdrOf) | .inr (.inr .eqHdr) | .inr (.inr .fitPlainOp) =>
    dsimp only [swOpOv]; omega

private def lSaltSOv : ((Empty ⊕ Unit) ⊕ UniformSamplerTag Empty) → ℕ
  | .inl (.inl e) => nomatch e
  | .inl (.inr ()) => 2500
  | .inr _ => 0

private theorem lSaltSampMacro_ovC_le {ιW : Type} (W : OracleSpec.{0, 0} ιW) (s) :
    ovC (fsTblAdv ℓ Pt C encT W) ((lSaltMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤
      lSaltSOv s := by
  rcases s with (e | ⟨⟩) | (_ | _ | e)
  · exact nomatch e
  · exact ovC_sampleIdealComp_le (I := saltPrfTargetIface ℓ Pt) C encT
      (TEmbed.primL (sessPrimSpec ℓ Pt) W)
      (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)
      (fun _ => rfl)
  · rfl
  · rfl
  · exact nomatch e

end FsMacroLiftBounds

section FsHcostDischarges

open CryptoGames.Ratchet.LibsignalInst.Costed (lSaltRedProg lSaltInitC sampleSaltBoolC lSaltEncC
  lSaltDecC sampleSaltIdealC querySaltPrfC isSomeE saltOfE encKE decKE orE eqChalSomeE eqADE eqCE
  eqSaltE lSaltFinishC eqBoolE lWireRedProg lWireEncC lWireDecC wireSlotE queryWireEncC
  queryWireDecC idsOfE hdrOfE eqHdrE fitPlainE lWireFinishC sampleWireBoolC)
open CryptoGames.AEAD.Costed (saltWireOps saltRedIface wireOps wireRedIface)
open CryptoGames.OTCCA.Costed (otccaOps)
open CryptoGames.FSAEAD.Costed (pubRedProg pubHandle withPubE fsOps)

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey)

omit [DecidableEq Pt] in
private theorem liftRed_zeroOv_le {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicFsOps ℓ Pt C encT) I G Cd rIn aIn aOut out) {q B : ℕ}
    (hfb : R.totalCost q ≤ B)
    (hi : ovC (fsTblAdv ℓ Pt C encT W) R.init = 0 := by rfl)
    (hh : ovC (fsTblAdv ℓ Pt C encT W) R.handle = 0 := by rfl)
    (hf : ovC (fsTblAdv ℓ Pt C encT W) R.finish = 0 := by rfl) :
    (liftRed I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt C encT W) (noStbl I) R).totalCost q ≤ B := by
  have hadd := liftRed_totalCost_le_add (I := I) (E := TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (tbl := fsTblAdv ℓ Pt C encT W) (stbl := noStbl I) R q
  simp only [hi, hh, hf, Nat.mul_zero, Nat.add_zero] at hadd
  exact hadd.trans hfb

/-- Unconditional `hcost` discharge for `pubRed` on `fsCostedRedsInst`. -/
theorem pubRed_hcost (qR qep : ℕ) :
    (liftRed (fsaeadPubTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (noStbl (fsaeadPubTargetIface ℓ Pt))
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).pubRed).totalCost qR ≤
      ratchetFsAdapterBudgetN qR qep := by
  classical
  dsimp only [fsCostedRedsInst]; by_cases hℓ : ℓ < 10 ^ 6
  · simp only [hℓ, ↓reduceIte]; dsimp only [fsPubRedAtomic]
    refine (liftRed_compilePureRed_totalCost_le5 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (FsPubG Pt ℓ)) (fsaeadPubCodec ℓ Pt) (pubMacroBundle (Pt := Pt) C ℓ encT)
      _ rfl rfl pubOpC (fun s => nomatch s) (fun _ => 94000) (pubOpMacro_cost_le C ℓ encT hℓ)
      (pubOpMacro_lift_le C encT hℓ) (fun s => nomatch s) (pubQueryMacro_lift_le C encT hℓ)
      rfl rfl rfl (cInit := 10) (cHandle := 1000000) (cFin := 10) ?_ ?_ ?_ qR).trans ?_
    · dsimp only [pubRedProg, compCostBound, exprCostBound]; omega
    · refine (compCostBound_le_UB _ _ _ _).trans ?_
      have : ℓ / 32 ≤ 31250 := by omega
      dsimp only [pubRedProg, pubHandle, withPubE, fsOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
        Expr.v4, Expr.v5, Expr.v6, Expr.v7, compCostBoundUB, exprCostBoundUB, pubOpC]; omega
    · dsimp only [pubRedProg, Expr.v0, Expr.v1, compCostBound, exprCostBound]; omega
    · have : ℓ / 32 ≤ 31250 := by omega
      have : (fsaeadPubCodec ℓ Pt).codecCost ≤ 200000 := by dsimp [fsaeadPubCodec]; omega
      have := Nat.mul_le_mul_left qR (show max (fsaeadPubTargetIface ℓ Pt).uCost
        (5 * 1000000 + (fsaeadPubCodec ℓ Pt).codecCost) ≤ 5200000 by dsimp [fsaeadPubTargetIface]; omega)
      have := poly_le_ratchetFsAdapterBudgetN qR qep; omega
  · simp only [hℓ, ↓reduceIte]
    exact liftRed_zeroOv_le C encT _
      (fsCostedRedsBoundedWitness_bounds (Pt := Pt) C protoSignalCodec ℓ encT idOf qR qep).1.1

/-- Unconditional `hcost` discharge for `lSaltRed` on `fsCostedRedsInst`. -/
theorem lSaltRed_hcost (qR qep : ℕ) :
    (liftRed (saltPrfTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
      (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl (saltPrfTargetIface ℓ Pt))
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lSaltRed).totalCost qR ≤
      ratchetFsAdapterBudgetN qR qep := by
  classical
  dsimp only [fsCostedRedsInst]; by_cases hℓ : ℓ < 10 ^ 6
  · simp only [hℓ, ↓reduceIte]
    have hbase : (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).totalCost qR ≤ 150 + 4000000 * qR := by
      have : ℓ / 32 ≤ 31250 := by omega
      dsimp only [fsLSaltRedAtomic]
      refine (compilePureRed_totalCost_le_UB (slotOtccaCodec ℓ Pt)
        (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl swOpCU lSaltSC lSaltQC
        (swOpMacro_cost_le C ℓ encT idOf hℓ) (lSaltSampMacro_cost_le C ℓ encT idOf hℓ)
        (lSaltQueryMacro_cost_le C ℓ encT idOf) (cInit := 100) (cHandle := 3500000) (cFin := 50)
        ?_ ?_ ?_ qR).trans ?_
      · dsimp only [lSaltRedProg, lSaltInitC, sampleSaltBoolC, saltWireOps, Ops.sum, otccaOps,
          saltRedIface, Iface.withSamp, Expr.v0, compCostBound, exprCostBound, lSaltSC]; omega
      · refine (compCostBound_le_UB _ _ _ _).trans ?_
        dsimp only [lSaltRedProg, lSaltEncC, lSaltDecC, sampleSaltIdealC, querySaltPrfC, isSomeE,
          saltOfE, encKE, decKE, orE, eqChalSomeE, eqADE, eqCE, eqSaltE, saltWireOps, Ops.sum,
          otccaOps, saltRedIface, Iface.withSamp, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
          Expr.v5, compCostBoundUB, exprCostBoundUB, swOpCU, lSaltSC, lSaltQC]; omega
      · refine (compCostBound_le_UB _ _ _ _).trans ?_
        dsimp only [lSaltRedProg, lSaltFinishC, eqBoolE, saltWireOps, Ops.sum, otccaOps,
          Expr.v0, Expr.v1, compCostBoundUB, exprCostBoundUB]; omega
      · have : (slotOtccaCodec ℓ Pt).codecCost ≤ 200000 := by dsimp [slotOtccaCodec]; omega
        have := Nat.mul_le_mul_left qR (show max (saltPrfTargetIface ℓ Pt).uCost
          (3500000 + (slotOtccaCodec ℓ Pt).codecCost) ≤ 4000000 by dsimp [saltPrfTargetIface]; omega)
        omega
    have hOv := fun {Γ t} (c : Comp _ _ Γ t) =>
      ovC_compilePureComp_le (fsTblAdv ℓ Pt C encT SaltPrfG)
        (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) swOpOv lSaltSOv (fun _ => 0)
        (swOpMacro_ovE_le_swOpOv C encT idOf _) (lSaltSampMacro_ovC_le C encT idOf _) (fun _ => le_rfl) c
    dsimp only [fsLSaltRedAtomic] at hbase ⊢
    refine (liftRed_compilePureRed_totalCost_le_add (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
      (fsTblAdv ℓ Pt C encT SaltPrfG) (slotOtccaCodec ℓ Pt)
      (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl qR hbase
      (oInit := 50) (oHandle := 40000) (oFin := 50) ?_ ?_ ?_).trans ?_
    · refine (hOv _).trans ?_
      dsimp only [lSaltRedProg, lSaltInitC, sampleSaltBoolC, saltWireOps, Ops.sum, otccaOps,
        saltRedIface, Iface.withSamp, Expr.v0, Expr.v1, compOvBound, exprOvBound, lSaltSOv]; omega
    · refine (hOv _).trans ?_
      dsimp only [lSaltRedProg, lSaltEncC, lSaltDecC, sampleSaltIdealC, querySaltPrfC, isSomeE,
        saltOfE, encKE, decKE, orE, eqChalSomeE, eqADE, eqCE, eqSaltE, saltWireOps, Ops.sum,
        otccaOps, saltRedIface, Iface.withSamp, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
        Expr.v5, compOvBound, exprOvBound, swOpOv, lSaltSOv]; omega
    · refine (hOv _).trans ?_
      dsimp only [lSaltRedProg, lSaltFinishC, eqBoolE, Expr.v0, Expr.v1, compOvBound, exprOvBound]; omega
    · have := poly_le_ratchetFsAdapterBudgetN qR qep; omega
  · simp only [hℓ, ↓reduceIte]
    exact liftRed_zeroOv_le C encT _
      (fsCostedRedsBoundedWitness_bounds (Pt := Pt) C protoSignalCodec ℓ encT idOf qR qep).2.2.2.2.1.1

/-- Unconditional `hcost` discharge for `lWireRed` on `fsCostedRedsInst`. -/
theorem lWireRed_hcost (qR qep : ℕ) :
    (liftRed (wireOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (noStbl (wireOtccaTargetIface ℓ Pt))
      (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lWireRed).totalCost qR ≤
      ratchetFsAdapterBudgetN qR qep := by
  classical
  dsimp only [fsCostedRedsInst]; by_cases hℓ : ℓ < 10 ^ 6
  · simp only [hℓ, ↓reduceIte]
    have : ℓ / 32 ≤ 31250 := by omega
    have hb0 : bits 0 = 1 := rfl
    dsimp only [fsLWireRedAtomic]
    refine (liftRed_compilePureRed_totalCost_le5 (TEmbed.mid (sessPrimSpec ℓ Pt) (WireG ℓ))
      (fsTblAdv ℓ Pt C encT (WireG ℓ)) (slotOtccaCodec ℓ Pt)
      (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl swOpCU lWireSC lWireQC
      (swOpMacro_cost_le C ℓ encT idOf hℓ) (lWireOpMacro_lift_le C encT idOf hℓ)
      (lWireSampMacro_lift_le C encT idOf) (lWireQueryMacro_lift_le C encT idOf hℓ)
      rfl rfl rfl (cInit := 50) (cHandle := 500000 + 100 * qR) (cFin := 100) ?_ ?_ ?_ qR).trans ?_
    · dsimp only [lWireRedProg, compCostBound, exprCostBound]; omega
    · refine (compCostBound_le_UB _ _ _ _).trans ?_
      dsimp only [lWireRedProg, lWireEncC, lWireDecC, wireSlotE, queryWireEncC, queryWireDecC,
        saltOfE, eqSaltE, idsOfE, hdrOfE, eqHdrE, fitPlainE, orE, saltWireOps, Ops.sum, otccaOps,
        wireOps, wireRedIface, Iface.withSamp, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
        Expr.v5, Expr.v6, Expr.v7, compCostBoundUB, exprCostBoundUB, swOpCU, lWireQC]
      simp only [hb0]; omega
    · refine (compCostBound_le_UB _ _ _ _).trans ?_
      dsimp only [lWireRedProg, lWireFinishC, sampleWireBoolC, orE, saltWireOps, Ops.sum, otccaOps,
        wireRedIface, Iface.withSamp, Expr.v0, Expr.v1, compCostBoundUB, exprCostBoundUB, lWireSC]
      simp only [hb0]; omega
    · have : (slotOtccaCodec ℓ Pt).codecCost ≤ 200000 := by dsimp [slotOtccaCodec]; omega
      have := Nat.mul_le_mul_left qR (show max (wireOtccaTargetIface ℓ Pt).uCost
        (5 * (500000 + 100 * qR) + (slotOtccaCodec ℓ Pt).codecCost) ≤ 2700000 + 500 * qR by
        dsimp [wireOtccaTargetIface]; omega)
      have := poly_le_ratchetFsAdapterBudgetN qR qep; nlinarith
  · simp only [hℓ, ↓reduceIte]
    exact liftRed_zeroOv_le C encT _
      (fsCostedRedsBoundedWitness_bounds (Pt := Pt) C protoSignalCodec ℓ encT idOf qR qep).2.2.2.2.2.2.1.1

end FsHcostDischarges

end Computational.Proofs.WordRAM.Session.FsLiftCost

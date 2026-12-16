/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.TightAdviceCore -- proof-setup: allow-public-import liftCompLen / compOpW appear in exported weight defs and theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceMacro -- proof-setup: allow-public-import macroExprLen / macroCompLen appear in exported weight definitions

/-!
# Unified 1-Number Weight Engine & `liftCompLen` → `macroCompLen` Bridge (`TightAdviceWeight`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Combines `macroCompLen` and `compOpW` into a single `ℓ`-independent, `bits`-free additive weight
(`eWeight`, `cWeight`) and supplies the `qFree`-eliminating bridge from `liftExprLen`/`liftCompLen`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open ReductionDsl (Comp Expr Iface Ops Sig Ty)

namespace Computational.Proofs.WordRAM.Session.TightAdviceWeight

open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW exprOpW)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (liftCompLen liftExprLen
  liftExprLen_of_qFree tightExprLen)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (macroCompLen macroExprLen)

section LiftToMacro
variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}

/-- Per-operator weight upper-bounding both `tightExprLen` and `liftExprLen`. -/
@[expose] def liftOpMacroL (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ) (o : O.Op) : ℕ :=
  if h : (tbl o).isSome = true then qL_op ⟨o, h⟩ + 24 else opL o + 12

/-- Per-sampler weight upper-bounding `liftCompLen` on `.sample`. -/
@[expose] def liftSampMacroL {I : Iface S T} (stbl : SampQTbl I T') (sL : ℕ)
    (qL_smp : {s : I.smp.Samp // (stbl s).isSome = true} → ℕ) (s : I.smp.Samp) : ℕ :=
  (if h : (stbl s).isSome = true then qL_smp ⟨s, h⟩ else sL) + 12

/-- Per-query weight upper-bounding `liftCompLen` on `.query`. -/
@[expose] def liftQueryMacroL {I : Iface S T} (qL_q : I.Tag → ℕ) (g : I.Tag) : ℕ :=
  qL_q g + 12

theorem tightExprLen_le_macroExprLen_of_qFree (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ) {Γ t} (e : Expr O Γ t)
    (hq : qFree tbl e = true) :
    tightExprLen opL e ≤ macroExprLen (liftOpMacroL tbl opL qL_op) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a iha =>
    dsimp only [qFree] at hq
    cases h : tbl o with
    | some _ => simp [h] at hq
    | none =>
      have := iha (by simpa [h] using hq)
      dsimp only [tightExprLen, macroExprLen, liftOpMacroL]
      simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte]; omega
  | _ =>
    dsimp only [qFree, tightExprLen, macroExprLen] at hq ⊢
    first
      | (rename_i iha ihb ihc; obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp hq
         obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
         have := iha ha; have := ihb hb; have := ihc hc; omega)
      | (rename_i iha ihb; obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hq
         have := iha ha; have := ihb hb; omega)
      | (rename_i iha; have := iha hq; omega)

theorem liftExprLen_le_macroExprLen (tbl : OpQTbl O T') (opL : O.Op → ℕ)
    (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ) {Γ t} (e : Expr O Γ t) :
    liftExprLen tbl opL qL_op e ≤ macroExprLen (liftOpMacroL tbl opL qL_op) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | _ =>
    cases hq : qFree tbl _ with
    | true =>
      rw [liftExprLen_of_qFree tbl opL qL_op _ hq]
      exact tightExprLen_le_macroExprLen_of_qFree tbl opL qL_op _ hq
    | false =>
      dsimp only [liftExprLen, macroExprLen, liftOpMacroL]
      simp only [hq, Bool.false_eq_true, ↓reduceIte]; (try split_ifs) <;> omega

theorem liftCompLen_le_macroCompLen (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (opL : O.Op → ℕ) (sL : ℕ) (qL : (withOpQ I E tbl stbl).Tag → ℕ)
    {Γ t} (c : Comp O I Γ t) :
    liftCompLen I E tbl stbl opL sL qL c ≤
      macroCompLen (liftOpMacroL tbl opL (fun g => qL (.inl g)))
        (liftSampMacroL stbl sL (fun s => qL (.inr (.inl s))))
        (liftQueryMacroL (fun g => qL (.inr (.inr g)))) c := by
  induction c with
  | ret e => exact liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) e
  | consumeFirstM _ l _ mk | foldM _ l mk =>
    have := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) l
    have := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) mk
    dsimp only [liftCompLen, macroCompLen]; split_ifs <;> omega
  | sample s e =>
    have := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) e
    dsimp only [liftCompLen, macroCompLen, liftSampMacroL]
    by_cases hs : (stbl s).isSome = true <;>
      (simp only [hs, Bool.false_eq_true, ↓reduceDIte]; split_ifs <;> omega)
  | _ =>
    try have := liftExprLen_le_macroExprLen tbl opL (fun g => qL (.inl g)) ‹Expr _ _ _›
    dsimp only [liftCompLen, macroCompLen, liftQueryMacroL]; (try split_ifs) <;> omega

/-- Combined `(434 * macroExprLen + exprOpW)` weight (zero `bits`, zero `qFree`). -/
@[expose] def eWeight (opM opW : O.Op → ℕ) {Γ t} (e : Expr O Γ t) : ℕ :=
  434 * macroExprLen opM e + exprOpW opW e

/-- Combined `(434 * macroCompLen + compOpW)` weight (zero `bits`, zero `qFree`). -/
@[expose] def cWeight {I : Iface S T} (opM opW : O.Op → ℕ) (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ)
    {Γ t} (c : Comp O I Γ t) : ℕ :=
  434 * macroCompLen opM sW qW c + compOpW opW c

end LiftToMacro

end Computational.Proofs.WordRAM.Session.TightAdviceWeight

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryCodec  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompLoops
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Tag-relativized computation compiler correctness (`CompCompileOn`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompCompileOn

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Interface (wireSpec wireEval AnsPred)
open ExprCompile (Gen GenOK ExtCode ExtOK compileExpr_ok)
open CompCompile (GenOKC ExtCodeC CompXB compileComp compLen compReq genC_bind)
open SpecG (CompOKG_ret)
open CompGen (PrimOKC genC_prim genC_ite genC_caseOpt genC_caseSum genC_sample eq_of_mem_gsupp_ret)
open Fits (exprFitsW_val)
open CompIter (genC_iter)
open CompLoops (genC_findM genC_anyM)
open CompFoldM (genC_foldM)
open ExtAssembleC (SampCode SampCodeOK QueryCode CompMapCfmCode CompMapCfmOK asmExtCodeC)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def QueriesIn (U : I.Tag → Prop) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .sample _ _ => True
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => QueriesIn U c ∧ QueriesIn U k
  | _, _, .query g _ => U g
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => QueriesIn U b

theorem queriesIn_true {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) : QueriesIn (fun _ => True) cm := by
  induction cm <;> simp [QueriesIn, *]

theorem QueriesIn.mono {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (h : QueriesIn U cm) : QueriesIn V cm := by
  induction cm <;> simp only [QueriesIn] at h ⊢ <;> first | trivial | exact hUV _ h | exact ⟨by grind, by grind⟩ | grind

section Rel
variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {B : Nat}

@[expose] def QueryCodeOKOn (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (U : I.Tag → Prop) (qc : QueryCode I) : Prop :=
  ∀ g, U g → PrimOKC (O := O) w M enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

theorem genC_queryAt {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) {ge : Gen}
    {le re : Nat} {Xe : Env Γ → Nat} {gQ : Gen} {lQ rQ : Nat} {XQ : (I.dom g).denote → Nat}
    (hP : PrimOKC (O := O) w M enc A gQ lQ rQ (fun _ => Comp.query g (.var .zero))
      (fun x => B * I.qCost g + XQ x)) (hE : GenOK w M enc B ge le re Xe e) :
    GenOKC w M enc A B (CompGen.codePrim ge le gQ) (le + lQ + 6) (max 3 (max (re + 1) (rQ + 2)))
      (fun ρ => Xe ρ + (XQ (e.eval ρ) + 6)) (Comp.query g e) :=
  genC_prim e (fun _ => Comp.query g (.var .zero)) _ hE hP (fun _ => by simp only [wireEval, Expr.eval]; rfl)
    (fun ρ he ⟨hx, hs⟩ => ⟨hx, fun _ hxs => by obtain rfl := eq_of_mem_gsupp_ret hxs; exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩⟩)
    (fun _ => by simp only [Comp.cost, Nat.mul_add]; bound_solve)

theorem asmCompileComp_ok_on (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (mc : CompMapCfmCode) (U : I.Tag → Prop) (hE : ExtOK w M enc B E)
    (hsc : SampCodeOK (O := O) w M enc A B sc) (hqc : QueryCodeOKOn (O := O) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O) w M enc A B mc) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hU : QueriesIn U cm) :
    GenOKC w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') =>
    compileExpr_ok (M := M) (enc := enc) E hE hB hw e
  induction hX with
  | ret e _ h =>
    obtain ⟨hl, time, hb, ok⟩ := hExpr e
    exact ⟨hl, time, fun ρ => by have := hb ρ; have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; bound_solve,
      fun p offs dst room o hr hblk => CompOKG_ret e (ok p offs dst room o hr hblk)⟩
  | bind c k _ _ _ _ _ h ihc ihk => exact genC_bind c k (ihc hU.1) (ihk hU.2) h (by bound_solve)
  | ite b c d _ _ _ _ _ h ihc ihd => exact (genC_ite b c d (hExpr b) (ihc hU.1) (ihd hU.2) (by bound_solve)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs => exact (genC_caseOpt e n s (hExpr e) (ihn hU.1) (ihs hU.2) (by bound_solve)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr => exact (genC_caseSum e l r (hExpr e) (ihl hU.1) (ihr hU.2) (by bound_solve)).mono_X h
  | sample s e _ h => exact (genC_sample s e hsc (hExpr e)).mono_X h
  | query g e _ h => exact (genC_queryAt g e (hqc g hU) (hExpr e)).mono_X h
  | iter n e body _ Y _ _ hY h ihb => exact (genC_iter n e body Y (hExpr e) (ihb hU) hY (by bound_solve)).mono_X h
  | findM K l p _ _ _ h ihp => exact (genC_findM K l p (hExpr l) (ihp hU) (by bound_solve)).mono_X h
  | anyM K l p _ _ _ h ihp => exact (genC_anyM K l p (hExpr l) (ihp hU) (by bound_solve)).mono_X h
  | mapM K l f _ _ _ h ihf => exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l) (ihf hU)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l) (ihp hU) (hExpr mk)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf => exact (genC_foldM K l z f Y (hExpr l) (hExpr z) (ihf hU) hY (by bound_solve)).mono_X h

end Rel

end Computational.Proofs.WordRAM.Compile.CompCompileOn

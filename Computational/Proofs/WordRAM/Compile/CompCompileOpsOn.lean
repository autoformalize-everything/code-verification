/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExprCompileOn  -- proof-setup: allow-public-import

/-! # Op-relativized computation compiler (`CompCompileOpsOn`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompCompileOpsOn

open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Interface (wireSpec AnsPred)
open SpecG (CompOKG_ret)
open ExprCompile (ExtCode)
open ExprCompileOn (ExtOKOn compileExpr_okOn)
open CompCompile (ExtCodeC ExtOKC GenOKC CompXB compileComp compLen compReq genC_bind)
open CodeSizeDepth (ExprOps CompOps RedOps)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def exprOpsB (p : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => p o && exprOpsB p a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOpsB p a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprOpsB p a && exprOpsB p b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprOpsB p a && (exprOpsB p b && exprOpsB p c)

@[expose] def compOpsB (p : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpsB p e
  | _, _, .bind c k => compOpsB p c && compOpsB p k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprOpsB p b && (compOpsB p c && compOpsB p d)
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      exprOpsB p e && compOpsB p b
  | _, _, .consumeFirstM _ l q mk => exprOpsB p l && (compOpsB p q && exprOpsB p mk)
  | _, _, .foldM _ l z f => exprOpsB p l && (exprOpsB p z && compOpsB p f)

theorem exprOps_of_exprOpsB (p : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (h : exprOpsB p e = true) : ExprOps (fun o => p o = true) e := by
  induction e <;> simp_all [exprOpsB, ExprOps]

theorem compOps_of_compOpsB (p : O.Op → Bool) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    (h : compOpsB p cm = true) : CompOps (fun o => p o = true) cm := by
  induction cm <;> simp_all [compOpsB, CompOps, exprOps_of_exprOpsB]

@[expose] def redOpsB {κ : Type} {G : OracleSpec κ} {Cd : _root_.ReductionDsl.GameCodec S G}
    {rIn aIn aOut out : Ty S} (p : O.Op → Bool)
    (R : _root_.ReductionDsl.CostedReduction O I G Cd rIn aIn aOut out) : Bool :=
  compOpsB p R.init && (compOpsB p R.handle && compOpsB p R.finish)

theorem redOps_of_redOpsB {κ : Type} {G : OracleSpec κ} {Cd : _root_.ReductionDsl.GameCodec S G}
    {rIn aIn aOut out : Ty S} (p : O.Op → Bool)
    (R : _root_.ReductionDsl.CostedReduction O I G Cd rIn aIn aOut out)
    (h : redOpsB p R = true) : RedOps (fun o => p o = true) R := by
  simp only [redOpsB, Bool.and_eq_true] at h
  exact ⟨compOps_of_compOpsB p _ h.1, compOps_of_compOpsB p _ h.2.1, compOps_of_compOpsB p _ h.2.2⟩

theorem ExprOps.mono {P Q : O.Op → Prop} (hPQ : ∀ o, P o → Q o) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (h : ExprOps P e) : ExprOps Q e := by
  induction e <;> simp only [ExprOps] at h ⊢ <;> first | trivial | exact ⟨hPQ _ h.1, by grind⟩ | grind

section Correct
variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {B : Nat} {P : O.Op → Prop}

theorem compileComp_okOn (E : ExtCode O) (EC : ExtCodeC O I) (hE : ExtOKOn P w M enc B E)
    (hEC : ExtOKC w M enc A B E EC) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E EC cm X) (hO : CompOps P cm) :
    GenOKC w M enc A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps P e) =>
    compileExpr_okOn (M := M) (enc := enc) E hE hB hw e he
  revert hO
  induction hX with
  | ret e _ h =>
    intro hO; obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    exact ⟨hl, time, fun ρ => by have := hb ρ; have := h ρ; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega,
      fun p offs dst room o hr hblk => CompOKG_ret e (ok p offs dst room o hr hblk)⟩
  | bind c k _ _ _ _ _ h ihc ihk => intro hO; exact genC_bind c k (ihc hO.1) (ihk hO.2) h (by omega)
  | ite b c d _ _ _ _ _ h ihc ihd =>
    intro hO; exact (hEC.ite_ok b c d _ _ _ _ _ _ _ _ _ _ _ _ (hExpr b hO.1) (ihc hO.2.1) (ihd hO.2.2)).mono_X h
  | caseOpt e n s _ _ _ _ _ h ihn ihs =>
    intro hO; exact (hEC.caseOpt_ok e n s _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1) (ihn hO.2.1) (ihs hO.2.2)).mono_X h
  | caseSum e l r _ _ _ _ _ h ihl ihr =>
    intro hO; exact (hEC.caseSum_ok e l r _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e hO.1) (ihl hO.2.1) (ihr hO.2.2)).mono_X h
  | sample s e _ h => intro hO; exact (hEC.sample_ok s e _ _ _ _ (hExpr e hO)).mono_X h
  | query g e _ h => intro hO; exact (hEC.query_ok g e _ _ _ _ (hExpr e hO)).mono_X h
  | iter n e body _ Y _ _ hY h ihb =>
    intro hO; exact (hEC.iter_ok n e body _ _ _ _ _ _ _ _ Y (hExpr e hO.1) (ihb hO.2) hY).mono_X h
  | findM K l p _ _ _ h ihp => intro hO; exact (hEC.findM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2)).mono_X h
  | anyM K l p _ _ _ h ihp => intro hO; exact (hEC.anyM_ok K l p _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2)).mono_X h
  | mapM K l f _ _ _ h ihf => intro hO; exact (hEC.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2)).mono_X h
  | consumeFirstM K l p mk _ _ _ h ihp =>
    intro hO; exact (hEC.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2.1) (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f _ Y _ _ hY h ihf =>
    intro hO; exact (hEC.foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hO.2.2) hY).mono_X h
end Correct

end Computational.Proofs.WordRAM.Compile.CompCompileOpsOn

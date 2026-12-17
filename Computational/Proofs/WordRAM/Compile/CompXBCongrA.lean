/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import

/-! # Answer-guard congruence for `CompXB` (`CompXBCongrA`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompXBCongrA

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Interface (wireSpec wireEval AnsPred ansGuard gsupp)
open ExprCompile (ExtCode)
open CompCompile (ExtCodeC CompXB)
open CompCompileOn (QueriesIn)
open CompileSim (WireQueriesWithin GuardedQueriesWithin
  compQFit wireEval_queriesWithin run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

open Classical in
/-- Guarded runs agree when `A`, `A'` agree on every query `⟨g, x⟩` satisfying `Q`. -/
theorem ansGuard_run_congr (A A' : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (hAA : ∀ g x, Q g x → ∀ y, A g x y ↔ A' g x y) (wt : I.Tag → Nat) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ rem, WireQueriesWithin I Q wt (simulateQ (ansGuard I A) oa).run rem →
      (simulateQ (ansGuard I A) oa).run = (simulateQ (ansGuard I A') oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind q mx ih =>
    intro rem h
    rcases q with u | ⟨g, x⟩
    · rw [run_simulateQ_ansGuard_inl] at h ⊢; rw [run_simulateQ_ansGuard_inl]
      simp only [WireQueriesWithin, construct_query_bind] at h
      exact bind_congr fun v => ih v rem (h v)
    · rw [run_simulateQ_ansGuard_inr] at h ⊢; rw [run_simulateQ_ansGuard_inr]
      simp only [WireQueriesWithin, construct_query_bind] at h
      obtain ⟨_, hq, hy⟩ := h
      refine bind_congr fun y => ?_
      have hy' := hy y
      by_cases hA : A g x y
      · have hA' := (hAA g x hq y).1 hA
        rw [ite_eq_left hA] at hy'; rw [ite_eq_left hA, ite_eq_left hA']; exact ih y _ hy'
      · rw [ite_eq_right hA, ite_eq_right (fun h' => hA ((hAA g x hq y).2 h'))]

/-- Static `QueriesIn U cm` discharges `compQFit A (fun g _ => U g) cm ρ` at every `ρ`. -/
theorem compQFit_of_queriesIn (A : AnsPred I) {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesIn U cm → ∀ ρ : Env Γ, compQFit A (fun g _ => U g) cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, h, _ => h
  | _, _, .bind c k, h, ρ => ⟨compQFit_of_queriesIn A c h.1 ρ, fun x _ => compQFit_of_queriesIn A k h.2 (.cons x ρ)⟩
  | _, _, .ite _ c d, h, ρ => by
      dsimp only [compQFit]; split_ifs <;> [exact compQFit_of_queriesIn A c h.1 ρ; exact compQFit_of_queriesIn A d h.2 ρ]
  | _, _, .caseOpt e n s, h, ρ => by
      dsimp only [compQFit]; cases e.eval ρ with
      | none => exact compQFit_of_queriesIn A n h.1 ρ
      | some x => exact compQFit_of_queriesIn A s h.2 (.cons x ρ)
  | _, _, .caseSum e l r, h, ρ => by
      dsimp only [compQFit]; cases e.eval ρ with
      | inl x => exact compQFit_of_queriesIn A l h.1 (.cons x ρ)
      | inr y => exact compQFit_of_queriesIn A r h.2 (.cons y ρ)
  | _, _, .iter _ _ body, hb, ρ => fun _ _ a _ => compQFit_of_queriesIn A body hb (.cons a ρ)
  | _, _, .findM _ _ p, hp, ρ | _, _, .anyM _ _ p, hp, ρ
  | _, _, .mapM _ _ p, hp, ρ | _, _, .consumeFirstM _ _ p _, hp, ρ => fun x _ => compQFit_of_queriesIn A p hp (.cons x ρ)
  | _, _, .foldM _ _ _ f, hf, ρ => fun _ _ x _ acc _ => compQFit_of_queriesIn A f hf (.cons x (.cons acc ρ))

/-- Guarded supports of `wireEval cm ρ` agree when `cm` only queries `U` and `A`, `A'` agree on `U`. -/
theorem wireEval_gsupp_congr (A A' : AnsPred I) {U : I.Tag → Prop}
    (hAA : ∀ g, U g → ∀ x y, A g x y ↔ A' g x y) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (hQ : QueriesIn U cm) (ρ : Env Γ) :
    gsupp I A (wireEval cm ρ) = gsupp I A' (wireEval cm ρ) := by
  ext x
  simp only [gsupp, Set.mem_ofPred_eq, ansGuard_run_congr A A' (fun g _ => U g)
    (fun g _ hg y => hAA g hg _ y) (fun _ => 0) _ _
    (wireEval_queriesWithin A (fun g _ => U g) (fun _ => 0) (fun _ => 0) cm ρ (compQFit_of_queriesIn A cm hQ ρ))]

/-- `CompXB` transports across answer guards that agree on the queried tags. -/
theorem compXB_congrA (A A' : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) {U : I.Tag → Prop}
    (hAA : ∀ g, U g → ∀ x y, A g x y ↔ A' g x y) {Γ : List (Ty S)} {t : Ty S}
    {cm : Comp O I Γ t} {X : Env Γ → Nat} (hX : CompXB A' E EC cm X) :
    QueriesIn U cm → CompXB A E EC cm X := by
  induction hX with
  | ret e X h => exact fun _ => .ret e X h
  | sample s e X h => exact fun _ => .sample s e X h
  | query g e X h => exact fun _ => .query g e X h
  | bind c k Xc Xk X _ _ h ihc ihk =>
    exact fun hQ => .bind c k Xc Xk X (ihc hQ.1) (ihk hQ.2) fun ρ => by
      rw [wireEval_gsupp_congr A A' hAA c hQ.1 ρ]; exact h ρ
  | ite b c d Xc Xd X _ _ h ihc ihd => exact fun hQ => .ite b c d Xc Xd X (ihc hQ.1) (ihd hQ.2) h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs => exact fun hQ => .caseOpt e n s Xn Xs X (ihn hQ.1) (ihs hQ.2) h
  | caseSum e l r Xl Xr X _ _ h ihl ihr => exact fun hQ => .caseSum e l r Xl Xr X (ihl hQ.1) (ihr hQ.2) h
  | iter n e body Xb Y X _ hY h ihb =>
    refine fun hQ => .iter n e body Xb Y X (ihb hQ) (fun ρ k hk a ha => hY ρ k hk a ?_) h
    have hc := wireEval_gsupp_congr A A' hAA (Comp.iter k e body) hQ ρ
    simp only [wireEval] at hc; rwa [hc] at ha
  | findM K l p Xp X _ h ihp => exact fun hQ => .findM K l p Xp X (ihp hQ) h
  | anyM K l p Xp X _ h ihp => exact fun hQ => .anyM K l p Xp X (ihp hQ) h
  | mapM K l f Xf X _ h ihf => exact fun hQ => .mapM K l f Xf X (ihf hQ) h
  | consumeFirstM K l p mk Xp X _ h ihp => exact fun hQ => .consumeFirstM K l p mk Xp X (ihp hQ) h
  | foldM K l z f Xf Y X _ hY h ihf =>
    refine fun hQ => .foldM K l z f Xf Y X (ihf hQ) (fun ρ k hk x hx acc hacc => hY ρ k hk x hx acc ?_) h
    have hc := wireEval_gsupp_congr A A' hAA (Comp.foldM k l z f) hQ ρ
    simp only [wireEval] at hc; rwa [hc] at hacc

end Computational.Proofs.WordRAM.Compile.CompXBCongrA

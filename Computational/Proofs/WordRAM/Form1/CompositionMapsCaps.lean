/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.SessionMapsCaps  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: support-restricted stage-2 `SM` query caps (`CompositionMapsCaps`)

Untrusted, proofs only. Provides `ModelEval2SMBoundOn` and `prefixMQ_of_simOn`.
-/

public section

set_option autoImplicit false

open CryptoVerification.E2E (stageOneAsProbComp)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs ModelRAMReds SessG capQ_eq modelCls
  prefixStage1 prefixStage2 prefixWire)
open MainSecurity (BitCodec TwoStageRAMTransducer)
open SessionPrim (SessPrimQuery)

namespace Computational.Proofs.WordRAM.Form1.CompositionMapsCaps

open OracleComp OracleSpec
open SignalPqxdh (primImpl PrimQuery)

private theorem isQueryBoundP_modelSim {ℓ : ℕ} {Pt : Type} {ιW : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (MP : ModelPrimArgs ℓ Pt) (W : OracleSpec ιW) {α : Type}
    (Y : OracleComp (unifSpec + (MPrimG ℓ Pt + W)) α)
    {q : ℕ ⊕ ((PrimQuery ⊕ SessPrimQuery ℓ Pt) ⊕ ιW) → Prop} [DecidablePred q] {n : ℕ}
    (h : IsQueryBoundP Y q n)
    {p : ℕ ⊕ ιW → Prop} [DecidablePred p] (hp : ∀ u, ¬ p (.inl u))
    (hq : ∀ t, p (.inr t) → q (.inr (.inr t))) :
    IsQueryBoundP (simulateQ (MP.sim W) Y) p n := by
  have hprim : ∀ (pq : PrimQuery ⊕ SessPrimQuery ℓ Pt) (m : ℕ),
      IsQueryBoundP (MP.sim W (.inr (.inl pq))) p m := by
    rintro (pq | pq) m
    · exact IsQueryBoundP.liftComp_subSpec (p := fun _ => False)
        (fun t => ⟨False.elim, fun h' => hp t h'⟩) (isQueryBoundP_false (primImpl MP.P pq) m)
    · exact IsQueryBoundP.liftComp_subSpec (p := fun _ => False)
        (fun t => ⟨False.elim, fun h' => hp t h'⟩) (isQueryBoundP_false (MP.sp.impl pq) m)
  have hqB : ∀ (t : (unifSpec + W).Domain) (m : ℕ), (p t → 0 < m) →
      IsQueryBoundP (query (spec := unifSpec + W) t : OracleComp (unifSpec + W) _) p m := by
    intro t m hm
    rw [show (query (spec := unifSpec + W) t : OracleComp (unifSpec + W) _) =
        liftM ((unifSpec + W).query t) >>= pure from (bind_pure _).symm, isQueryBoundP_query_bind_iff]
    exact ⟨by by_cases hpt : p t; exact Or.inr (hm hpt); exact Or.inl hpt, fun _ => by simp⟩
  refine IsQueryBoundP.simulateQ_of_step h ?_ ?_
  · rintro (u | (pq | t)) _
    · exact hqB (.inl u) 1 fun h' => absurd h' (hp u)
    · exact hprim pq 1
    · exact hqB (.inr t) 1 fun _ => Nat.zero_lt_one
  · rintro (u | (pq | t)) hqt
    · exact hqB (.inl u) 0 fun h' => absurd h' (hp u)
    · exact hprim pq 0
    · exact hqB (.inr t) 0 fun h' => absurd (hq t h') hqt

private theorem support_simulateQ_subset' {ι₁ : Type} {spec₁ : OracleSpec ι₁}
    {n : Type → Type _} [Monad n] [LawfulMonad n] [MonadAttach n] [ExactMonadAttach n]
    (impl : QueryImpl spec₁ n) {α : Type} (oa : OracleComp spec₁ α) :
    support (simulateQ impl oa) ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
    intro x hx
    simp only [simulateQ_bind, simulateQ_spec_query, MonadAttach.support_bind, Set.mem_iUnion,
      exists_prop] at hx ⊢
    obtain ⟨u, -, hu⟩ := hx; exact ⟨u, mem_support_query t u, ih u hu⟩

/-- Support-restricted stage-2 `SM`-query bound at suspensions reachable from uncapped `eval1`. -/
@[expose] def ModelEval2SMBoundOn (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [Inhabited Pt] (w qTot : ℕ) (R : TwoStageRAMTransducer)
    (B : OracleComp (unifSpec + BhG S ℓ) Bool) (q : ℕ) : Prop :=
  ∀ o ∈ support (R.eval1 w MainSecurity.RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B) () qTot),
    ∀ flip : Bool,
      IsQueryBoundP (R.eval2 w MainSecurity.RAMMacros.none (prefixWire S ℓ Pt) o.2 flip qTot)
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) q

/-- `prefixMQ` from the support-restricted stage-2 bound. -/
theorem prefixMQ_of_simOn {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ) (R : ModelRAMReds)
    (B : OracleComp (unifSpec + BhG S ℓ) Bool) (qStart : ℕ) (qs : ℕ → ℕ)
    (hR : ∀ k < qStart, ModelEval2SMBoundOn S ℓ Pt w qTot (R.prefixRed k) B (qs k)) :
    ∀ k < qStart,
      ∀ o ∈ support (stageOneAsProbComp (prefixStage1 MP w qTot c (R.prefixRed k) B)),
      ∀ flip,
      CryptoGames.SM.MakesAtMostQueries (prefixStage2 MP w qTot c (R.prefixRed k) o.2 flip) (qs k) := by
  intro k hk o ho flip
  have ho' : o ∈ support ((R.prefixRed k).eval1 w MainSecurity.RAMMacros.none (prefixWire S ℓ Pt)
      (fun _ => B) () qTot) :=
    ((support_simulateQ_subset' _ _).trans ((support_simulateQ_subset' _ _).trans
      (support_simulateQ_run'_subset _ _ _))) ho
  refine isQueryBoundP_modelSim MP _ _
    (q := fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) ?_
    (by intro u h; simp at h) (fun t _ => by simp [modelCls])
  rw [capQ_eq]
  exact Computational.Proofs.WordRAM.Form1.QueryCapTransfer.IsQueryBoundP.capQ _ _ _ (hR k hk o ho' flip)

end Computational.Proofs.WordRAM.Form1.CompositionMapsCaps

-- AUTO-BRIDGE BEGIN
namespace CryptoVerification.E2E.RAM
export Computational.Proofs.WordRAM.Form1.CompositionMapsCaps
  (ModelEval2SMBoundOn prefixMQ_of_simOn)
end CryptoVerification.E2E.RAM
-- AUTO-BRIDGE END

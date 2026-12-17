/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM

/-!
# Game-query fit of the composed `KeyInd` adversary (`KindAdvFit`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec AllGameQueriesFit TargetWireBridge capQ capImpl capDec
  RAMMacros OracleRAMTransducer TransducerWireSpec)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs fitBridgeR kindWireN kindAdv modelCls
  modelDflt BhG)

/-- Every query of `oa`, on every branch, satisfies `p`. -/
def AllQ {ι : Type} {T : OracleSpec ι} (p : ι → Prop) {α : Type} (oa : OracleComp T α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True) (fun q _ r => p q ∧ ∀ u, r u) oa

section Generic
variable {ι : Type} {T : OracleSpec ι}

@[simp] theorem allQ_pure (p : ι → Prop) {α : Type} (a : α) : AllQ p (pure a : OracleComp T α) :=
  trivial

theorem allQ_query_bind_iff (p : ι → Prop) {α : Type} (t : ι) (k : T.Range t → OracleComp T α) :
    AllQ p ((liftM (T.query t) : OracleComp T _) >>= k) ↔ p t ∧ ∀ u, AllQ p (k u) := Iff.rfl

theorem allQ_bind (p : ι → Prop) {α β : Type} (oa : OracleComp T α) (f : α → OracleComp T β)
    (ha : AllQ p oa) (hf : ∀ a, AllQ p (f a)) : AllQ p (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using hf a
  | query_bind t k ih => rw [bind_assoc]; exact ⟨ha.1, fun u => ih u (ha.2 u)⟩

theorem allQ_map (p : ι → Prop) {α β : Type} (oa : OracleComp T α) (f : α → β)
    (ha : AllQ p oa) : AllQ p (f <$> oa) := by
  rw [map_eq_bind_pure_comp]; exact allQ_bind p _ _ ha fun _ => trivial

theorem allQ_query (p : ι → Prop) (t : ι) (ht : p t) :
    AllQ p (liftM (T.query t) : OracleComp T (T.Range t)) := by
  simpa using (allQ_query_bind_iff p t (fun u => (pure u : OracleComp T _))).2 ⟨ht, fun _ => trivial⟩

theorem allQ_true {α : Type} (oa : OracleComp T α) : AllQ (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind _ _ ih => exact ⟨trivial, ih⟩

theorem allQ_simulateQ {ι' : Type} {T' : OracleSpec ι'} (p : ι → Prop) (p' : ι' → Prop)
    (impl : QueryImpl T (OracleComp T')) (himpl : ∀ t, p t → AllQ p' (impl t)) {α : Type}
    (oa : OracleComp T α) (ho : AllQ p oa) : AllQ p' (simulateQ impl oa) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
    simp only [simulateQ_bind, simulateQ_query]
    exact allQ_bind p' _ _ (by simpa using himpl t ho.1) (fun u => ih u (ho.2 u))

theorem run_simulateQ_stateT_query_bind {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (impl : QueryImpl T (StateT σ (OracleComp spec'))) {α : Type} (i : ι)
    (mx : T i → OracleComp T α) (s : σ) :
    (simulateQ impl (liftM (T.query i) >>= mx)).run s =
      (impl i).run s >>= fun p => (simulateQ impl (mx p.1)).run p.2 := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    StateT.run_bind]; rfl

theorem allQ_capQ {k : ℕ} (p : ι → Prop) (ps : Fin k → ι → Bool) (b : Fin k → ℕ)
    (d : (i : ι) → T i) {α : Type} (X : OracleComp T α) (hX : AllQ p X) :
    AllQ p (capQ ps b d X) := by
  unfold capQ; rw [StateT.run'_eq]; refine allQ_map p _ _ ?_
  induction X using OracleComp.inductionOn generalizing b with
  | pure _ => simp
  | query_bind i _ ih =>
    rw [run_simulateQ_stateT_query_bind]
    change AllQ p ((if ∃ j, ps j i = true ∧ b j = 0 then pure (d i, b)
      else (fun u => (u, capDec ps i b)) <$> (liftM (T.query i) : OracleComp T (T i))) >>= _)
    split_ifs
    · rw [pure_bind]; exact ih (d i) b (hX.2 (d i))
    · rw [bind_map_left]; exact ⟨hX.1, fun u => ih u (capDec ps i b) (hX.2 u)⟩

end Generic

theorem allQ_liftM_probComp {ι₂ : Type} {W : OracleSpec ι₂} (p : ℕ ⊕ ι₂ → Prop)
    (hp : ∀ u, p (.inl u)) {α : Type} (mx : ProbComp α) :
    AllQ p (liftM mx : OracleComp (unifSpec + W) α) := by
  change AllQ p (simulateQ (fun t => liftM (unifSpec.query t)) mx)
  exact allQ_simulateQ (T := unifSpec) (T' := unifSpec + W) (fun _ => True) p
    (fun t => liftM (unifSpec.query t)) (fun t _ => allQ_query p (.inl t) (hp t)) mx (allQ_true mx)

def fitP {κ : Type} {G : OracleSpec κ} [BitCodec G.Domain] (n : ℕ) : ℕ ⊕ κ → Prop
  | .inl _ => True
  | .inr t => (BitCodec.encode (self := ‹BitCodec G.Domain›) t).length ≤ n

theorem allGameQueriesFit_of_allQ {κ : Type} {G : OracleSpec κ} [BitCodec G.Domain] (n : ℕ)
    {α : Type} (oa : OracleComp (unifSpec + G) α) (h : AllQ (fitP (G := G) n) oa) :
    AllGameQueriesFit n oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind t _ ih =>
    rcases t with _ | _
    · exact fun v => ih v (h.2 v)
    · exact ⟨h.1, fun v => ih v (h.2 v)⟩

def fitP₂ {ι₂ : Type} (ι₁ : Type) (W₂ : OracleSpec ι₂) [BitCodec W₂.Domain] (n : ℕ) :
    ℕ ⊕ (ι₁ ⊕ ι₂) → Prop
  | .inr (.inr t) => (BitCodec.encode (self := ‹BitCodec W₂.Domain›) t).length ≤ n
  | _ => True

theorem allQ_simulateQ_fitBridgeR {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₂.Domain] (n : ℕ) (dflt : (q : W₂.Domain) → W₂.Range q) {α : Type}
    (oa : OracleComp (unifSpec + (W₁ + W₂)) α) :
    AllQ (fitP₂ ι₁ W₂ n) (simulateQ (fitBridgeR W₁ W₂ n dflt).toQueryImpl oa) := by
  refine allQ_simulateQ (fun _ => True) _ _ (fun t _ => ?_) oa (allQ_true oa)
  rcases t with u | q | q
  · simpa [TargetWireBridge.toQueryImpl, fitBridgeR] using
      allQ_query (T := unifSpec + (W₁ + W₂)) (fitP₂ ι₁ W₂ n) (.inl u) trivial
  · simpa [TargetWireBridge.toQueryImpl, fitBridgeR] using
      allQ_query (T := unifSpec + (W₁ + W₂)) (fitP₂ ι₁ W₂ n) (.inr (.inl q)) trivial
  · by_cases h : (BitCodec.encode q).length ≤ n
    · simpa [TargetWireBridge.toQueryImpl, fitBridgeR, h] using
        allQ_query (T := unifSpec + (W₁ + W₂)) (fitP₂ ι₁ W₂ n) (.inr (.inr q)) h
    · simp [TargetWireBridge.toQueryImpl, fitBridgeR, h]

theorem allGameQueriesFit_kindAdv {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (n : ℕ) (MP : ModelPrimArgs ℓ Pt) (w qTot c : ℕ)
    (R : OracleRAMTransducer) (B : OracleComp (unifSpec + BhG S ℓ) Bool) :
    AllGameQueriesFit n (kindAdv MP w qTot c (kindWireN S ℓ Pt n) R B).run := by
  refine allGameQueriesFit_of_allQ n _ (allQ_simulateQ (fitP₂ _ (SignalPqxdh.keyIndSpec S) n) _ _
    (fun t ht => ?_) _ (allQ_capQ _ _ _ _ _ (allQ_simulateQ_fitBridgeR n _ _)))
  rcases t with u | (p | p) | q
  · simpa [ModelPrimArgs.sim] using allQ_query (T := unifSpec + SignalPqxdh.keyIndSpec S)
      (fitP (G := SignalPqxdh.keyIndSpec S) n) (.inl u) trivial
  · simpa [ModelPrimArgs.sim] using allQ_liftM_probComp (W := SignalPqxdh.keyIndSpec S)
      (fitP (G := SignalPqxdh.keyIndSpec S) n) (fun _ => trivial) (SignalPqxdh.primImpl MP.P p)
  · simpa [ModelPrimArgs.sim] using allQ_liftM_probComp (W := SignalPqxdh.keyIndSpec S)
      (fitP (G := SignalPqxdh.keyIndSpec S) n) (fun _ => trivial) (MP.sp.impl p)
  · simpa [ModelPrimArgs.sim] using allQ_query (T := unifSpec + SignalPqxdh.keyIndSpec S)
      (fitP (G := SignalPqxdh.keyIndSpec S) n) (.inr q) ht

end Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit

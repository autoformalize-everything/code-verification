/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3b -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC2b -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB3 -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC4
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# `Auth` hop `G3 → G3.5`: `RelProbUpToBad` framework, `roCache` helpers, and bad events

Consolidates the `isAuthG3Abort`-absorbing `RelProbUpToBad` coupling framework, off-`roCache`
state agreement helpers, receiver schedule factorization at `.g3`/`.g3_5`, guarded monotone
`DH3` bad events, and `clearAuthWon` freeze-on-win projection lemmas.
-/

public section

set_option autoImplicit false
open Classical SignalPqxdh SignalPqxdh.Security OracleSpec OracleComp MeasureTheory
open scoped ENNReal BigOperators
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## `RelProbUpToBad` and `probExpect` framework -/

theorem evalDist_finalizeAuthKosk_of_isAuthG3Abort {S : Setup} (P : Primitives)
    (secb b' : Bool) (finalSt : AuthHybridState S)
    (hAbort : isAuthG3Abort P finalSt = true) :
    𝒟[finalizeAuthKosk S P secb b' finalSt] = 𝒟[$ᵗ Bool] := by
  rw [finalizeAuthKosk_of_isAuthG3Abort P secb b' finalSt hAbort]

theorem finalizeAuthKosk_of_hasWonAuth {S : Setup} (P : Primitives)
    (secb b' : Bool) (hst : AuthHybridState S)
    (hWon : hst.base.hasWonAuth = true) :
    finalizeAuthKosk S P secb b' hst =
      (if isAuthG3Abort P hst then $ᵗ Bool else pure true) := by
  unfold finalizeAuthKosk; simp [hWon]

theorem evalDist_bind_true_eq_probExpect_gen {α : Type} (mx : ProbComp α)
    (f : α → ProbComp Bool) :
    𝒟[mx >>= f] {true} = probExpect mx (fun a => 𝒟[f a] {true}) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  unfold probExpect
  rw [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
        Measurable.of_discrete.aemeasurable]

theorem probExpect_map_eq {α β : Type} (f : α → β) (mx : ProbComp α) (w : β → ℝ≥0∞) :
    probExpect (f <$> mx) w = probExpect mx (fun x => w (f x)) := by
  rw [map_eq_bind_pure_comp, probExpect_bind]
  exact le_antisymm
    (probExpect_mono_of_support mx _ _ (fun _ _ => by simp [Function.comp, probExpect_pure]))
    (probExpect_mono_of_support mx _ _ (fun _ _ => by simp [Function.comp, probExpect_pure]))

theorem RelProbUpToBad.of_map_left {α : Type} {R : α → α → Prop} {bad : α → Bool}
    (f : α → α) (m : ProbComp α)
    (hR : ∀ x ∈ support m, bad x = false → R (f x) x) :
    RelProbUpToBad R bad (f <$> m) m := by
  refine ⟨fun w5 w6 hw5 hw6 hle => ?_, fun w6 w5 hw6 hle => ?_⟩
  · rw [probExpect_map_eq]
    refine probExpect_mono_of_support m _ _ (fun x hx => ?_)
    cases hb : bad x
    · exact hle (f x) x (hR x hx hb)
    · rw [hw6 x hb]; exact hw5 (f x)
  · rw [probExpect_map_eq]
    refine probExpect_mono_of_support m _ _ (fun x hx => ?_)
    cases hb : bad x
    · exact hle (f x) x (hR x hx hb)
    · rw [hw6 x hb]; exact zero_le

theorem RelProbUpToBad.mono {α : Type} {R1 R2 : α → α → Prop} {bad1 bad2 : α → Bool}
    {m5 m6 : ProbComp α} (h : RelProbUpToBad R1 bad1 m5 m6)
    (hR : ∀ x5 x6, R1 x5 x6 → bad2 x6 = false → R2 x5 x6)
    (hBad : ∀ x6, bad1 x6 = true → bad2 x6 = true) :
    RelProbUpToBad R2 bad2 m5 m6 := by
  refine ⟨fun w5 w6 hw5 hw6 hle => ?_, fun w6 w5 hw6 hle => ?_⟩
  · refine h.1 w5 w6 hw5 (fun y6 hb1 => hw6 y6 (hBad y6 hb1)) (fun y5 y6 h1 => ?_)
    cases hb2 : bad2 y6
    · exact hle y5 y6 (hR y5 y6 h1 hb2)
    · rw [hw6 y6 hb2]; exact hw5 y5
  · refine h.2 w6 w5 (fun y6 hb1 => hw6 y6 (hBad y6 hb1)) (fun y5 y6 h1 => ?_)
    cases hb2 : bad2 y6
    · exact hle y5 y6 (hR y5 y6 h1 hb2)
    · rw [hw6 y6 hb2]; exact zero_le

theorem RelProbUpToBad.of_pure_or_bad {α : Type} {R : α → α → Prop} {bad : α → Bool}
    {x5 x6 : α} (h : R x5 x6 ∨ bad x6 = true) :
    RelProbUpToBad R bad (pure x5) (pure x6) :=
  h.elim RelProbUpToBad.of_pure (fun hBad =>
    RelProbUpToBad.bad6 _ _ (fun y6 hy6 => by rw [mem_support_pure_iff] at hy6; exact hy6 ▸ hBad))

theorem RelProbUpToBad.of_bind_left_pure_right {α β : Type}
    {R : α → α → Prop} {bad : α → Bool} (mx : ProbComp β) (f5 : β → α) (x6 : α)
    (h : (∀ b, R (f5 b) x6) ∨ bad x6 = true) :
    RelProbUpToBad R bad (mx >>= fun b => pure (f5 b)) (pure x6) := by
  rcases h with hR | hBad
  · refine ⟨fun w5 w6 _ _ hle => ?_, fun w6 w5 _ hle => ?_⟩
    · rw [probExpect_bind, probExpect_pure]
      exact probExpect_const_le_of_support mx _ (w6 x6) (fun b _ => by
        rw [probExpect_pure]; exact hle (f5 b) x6 (hR b))
    · rw [probExpect_bind, probExpect_pure]
      exact FgGapDh.le_probExpect_const_of_support mx _ (w6 x6) (fun b _ => by
        rw [probExpect_pure]; exact hle (f5 b) x6 (hR b))
  · exact RelProbUpToBad.bad6 _ _ (fun y6 hy6 => by
      rw [mem_support_pure_iff] at hy6; exact hy6 ▸ hBad)

theorem RelProbUpToBad.bind_same_support {β α : Type} {R : α → α → Prop} {bad : α → Bool}
    (mx : ProbComp β) {f5 f6 : β → ProbComp α}
    (h : ∀ b ∈ support mx, RelProbUpToBad R bad (f5 b) (f6 b)) :
    RelProbUpToBad R bad (mx >>= f5) (mx >>= f6) := by
  refine ⟨fun w5 w6 hw5 hw6 hle => ?_, fun w6 w5 hw6 hle => ?_⟩
  · rw [probExpect_bind, probExpect_bind]
    exact probExpect_mono_of_support mx _ _ (fun b hb => (h b hb).1 w5 w6 hw5 hw6 hle)
  · rw [probExpect_bind, probExpect_bind]
    exact probExpect_mono_of_support mx _ _ (fun b hb => (h b hb).2 w6 w5 hw6 hle)

theorem RelProbUpToBad.of_support_prod {α : Type} {R : α → α → Prop} {bad : α → Bool}
    (m5 m6 : ProbComp α) (h : ∀ x5 ∈ support m5, ∀ x6 ∈ support m6, R x5 x6) :
    RelProbUpToBad R bad m5 m6 := by
  refine ⟨fun w5 w6 _ _ hle => ?_, fun w6 w5 _ hle => ?_⟩
  · exact _root_.SignalPqxdh.Security.le_probExpect_const_of_support m6 w6 (probExpect m5 w5)
      (fun x6 hx6 => _root_.SignalPqxdh.Security.probExpect_const_le_of_support m5 w5 (w6 x6)
        (fun x5 hx5 => hle x5 x6 (h x5 hx5 x6 hx6)))
  · exact _root_.SignalPqxdh.Security.le_probExpect_const_of_support m5 w5 (probExpect m6 w6)
      (fun x5 hx5 => _root_.SignalPqxdh.Security.probExpect_const_le_of_support m6 w6 (w5 x5)
        (fun x6 hx6 => hle x5 x6 (h x5 hx5 x6 hx6)))

theorem RelProbUpToBad.map_bind_pure {α β : Type} {R1 : α → α → Prop} {R2 : β → β → Prop}
    {bad1 : α → Bool} {bad2 : β → Bool} (f5 f6 : α → β) {m5 m6 : ProbComp α}
    (hStep : RelProbUpToBad R1 bad1 m5 m6)
    (hR : ∀ x y, R1 x y → R2 (f5 x) (f6 y))
    (hBad : ∀ y, bad1 y = true → bad2 (f6 y) = true) :
    RelProbUpToBad R2 bad2 (m5 >>= fun x => pure (f5 x)) (m6 >>= fun y => pure (f6 y)) := by
  refine ⟨fun w5 w6 hw5 hw6 hle => ?_, fun w6 w5 hw6 hle => ?_⟩ <;>
    simp only [probExpect_bind, probExpect_pure]
  · exact hStep.1 (w5 ∘ f5) (w6 ∘ f6) (fun _ => hw5 _)
      (fun y hy => hw6 _ (hBad y hy)) (fun x y h => hle _ _ (hR x y h))
  · exact hStep.2 (w6 ∘ f6) (w5 ∘ f5)
      (fun y hy => hw6 _ (hBad y hy)) (fun x y h => hle _ _ (hR x y h))

theorem RelProbUpToBad.restrict_support_right {α : Type} {R : α → α → Prop} {bad : α → Bool}
    {m5 m6 : ProbComp α} (h : RelProbUpToBad R bad m5 m6) :
    RelProbUpToBad (fun x y => R x y ∧ y ∈ support m6) (fun y => bad y ∧ y ∈ support m6) m5 m6 := by
  refine ⟨fun w5 w6 hw5 hw6 hle => ?_, fun w6 w5 hw6 hle => ?_⟩
  · refine le_trans (h.1 w5 (fun y => if y ∈ support m6 then w6 y else 1) hw5
      (fun y hb => by split_ifs with hS; exact hw6 y (decide_eq_true ⟨hb, hS⟩); rfl)
      (fun x y hR => by split_ifs with hS; exact hle x y ⟨hR, hS⟩; exact hw5 x))
      (probExpect_mono_of_support m6 _ _ (fun _ hS => by simp [hS]))
  · exact le_trans (probExpect_mono_of_support m6 _ _ (fun _ hS => by simp [hS]))
      (h.2 (fun y => if y ∈ support m6 then w6 y else 0) w5
        (fun y hb => by split_ifs with hS; exact hw6 y (decide_eq_true ⟨hb, hS⟩); rfl)
        (fun x y hR => by split_ifs with hS; exact hle x y ⟨hR, hS⟩; exact zero_le))

theorem relProbUpToBad_of_imp_support_right {α : Type}
    {R : α → α → Prop} {bad : α → Bool} {m1 m2 : ProbComp α}
    (h : RelProbUpToBad (fun x y => y ∈ support m2 → R x y) bad m1 m2) :
    RelProbUpToBad R bad m1 m2 :=
  RelProbUpToBad.mono (RelProbUpToBad.restrict_support_right h)
    (fun _ _ hR _ => hR.1 hR.2)
    (fun _ hb => (of_decide_eq_true hb).1)

theorem RelProbUpToBad.evalDist_bind_step_le {α : Type}
    {R : α → α → Prop} {bad : α → Bool} {m5 m6 : ProbComp α}
    (hStep : RelProbUpToBad R bad m5 m6) (k5 k6 kb6 : α → ProbComp Bool)
    (hBadMono : ∀ y6, bad y6 = true → 𝒟[kb6 y6] {true} = 1)
    (hCont : ∀ y5 y6, R y5 y6 → bad y6 = false →
      𝒟[k5 y5] {true} ≤ 𝒟[k6 y6] {true} + 𝒟[kb6 y6] {true} ∧
      𝒟[k6 y6] {true} ≤ 𝒟[k5 y5] {true} + 𝒟[kb6 y6] {true}) :
    𝒟[m5 >>= k5] {true} ≤ 𝒟[m6 >>= k6] {true} + 𝒟[m6 >>= kb6] {true} ∧
    𝒟[m6 >>= k6] {true} ≤ 𝒟[m5 >>= k5] {true} + 𝒟[m6 >>= kb6] {true} := by
  rw [evalDist_bind_true_eq_probExpect_gen, evalDist_bind_true_eq_probExpect_gen,
      evalDist_bind_true_eq_probExpect_gen]
  refine ⟨?_, ?_⟩
  · calc probExpect m5 (fun y => 𝒟[k5 y] {true})
        ≤ probExpect m6 (fun y => min 1 (𝒟[k6 y] {true} + 𝒟[kb6 y] {true})) := by
          refine hStep.1 _ _ (fun _ => MeasureTheory.prob_le_one)
            (fun y6 hb => by rw [hBadMono y6 hb]; exact min_eq_left (by simp)) (fun y5 y6 hR => ?_)
          cases hb : bad y6
          · exact le_min MeasureTheory.prob_le_one (hCont y5 y6 hR hb).1
          · rw [hBadMono y6 hb, min_eq_left (by simp)]; exact MeasureTheory.prob_le_one
      _ ≤ probExpect m6 (fun y => 𝒟[k6 y] {true}) + probExpect m6 (fun y => 𝒟[kb6 y] {true}) :=
          probExpect_add_le m6 _ _ _ (fun _ => min_le_right _ _)
  · calc probExpect m6 (fun y => 𝒟[k6 y] {true})
        ≤ probExpect m6 (fun y => if bad y then 0 else (𝒟[k6 y] {true} - 𝒟[kb6 y] {true})) +
          probExpect m6 (fun y => 𝒟[kb6 y] {true}) := by
          refine probExpect_add_le m6 _ _ _ (fun y => ?_)
          cases hb : bad y
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact le_tsub_add
          · simp only [↓reduceIte, zero_add, hBadMono y hb]; exact MeasureTheory.prob_le_one
      _ ≤ probExpect m5 (fun y => 𝒟[k5 y] {true}) + probExpect m6 (fun y => 𝒟[kb6 y] {true}) := by
          gcongr
          refine hStep.2 _ _ (fun y6 hb => by simp [hb]) (fun y5 y6 hR => ?_)
          cases hb : bad y6
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact tsub_le_iff_right.mpr (hCont y5 y6 hR hb).2
          · simp

theorem evalDist_outer_bind_abs_sub_le_three {β : Type} (mx : ProbComp β)
    (f5 f6 fBad : β → ProbComp Bool)
    (hle : ∀ b,
      𝒟[f5 b] {true} ≤ 𝒟[f6 b] {true} + 𝒟[fBad b] {true} ∧
      𝒟[f6 b] {true} ≤ 𝒟[f5 b] {true} + 𝒟[fBad b] {true}) :
    |(𝒟[mx >>= f5] {true}).toReal - (𝒟[mx >>= f6] {true}).toReal| ≤
      (𝒟[mx >>= fBad] {true}).toReal := by
  have h1 : 𝒟[mx >>= f5] {true} ≤ 𝒟[mx >>= f6] {true} + 𝒟[mx >>= fBad] {true} := by
    simp only [evalDist_bind_true_eq_probExpect_gen]
    exact probExpect_add_le mx _ _ _ (fun b => (hle b).1)
  have h2 : 𝒟[mx >>= f6] {true} ≤ 𝒟[mx >>= f5] {true} + 𝒟[mx >>= fBad] {true} := by
    simp only [evalDist_bind_true_eq_probExpect_gen]
    exact probExpect_add_le mx _ _ _ (fun b => (hle b).2)
  have hfin5 : 𝒟[mx >>= f5] {true} ≠ ⊤ := measure_ne_top _ _
  have hfin6 : 𝒟[mx >>= f6] {true} ≠ ⊤ := measure_ne_top _ _
  have hfinBad : 𝒟[mx >>= fBad] {true} ≠ ⊤ := measure_ne_top _ _
  have h1r := (ENNReal.toReal_le_toReal hfin5 (ENNReal.add_ne_top.mpr ⟨hfin6, hfinBad⟩)).mpr h1
  have h2r := (ENNReal.toReal_le_toReal hfin6 (ENNReal.add_ne_top.mpr ⟨hfin5, hfinBad⟩)).mpr h2
  rw [ENNReal.toReal_add hfin6 hfinBad] at h1r
  rw [ENNReal.toReal_add hfin5 hfinBad] at h2r
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem evalDist_bind_pure_le_of_support_imp {α : Type} (m : ProbComp α)
    (f : α → Bool) (b : Bool) (hImp : ∀ x ∈ support m, f x = true → b = true) :
    𝒟[m >>= fun x => pure (f x)] {true} ≤ 𝒟[(pure b : ProbComp Bool)] {true} := by
  rw [evalDist_bind_true_eq_probExpect, ← probExpect_const m (𝒟[(pure b : ProbComp Bool)] {true})]
  refine probExpect_mono_of_support m _ _ (fun x hx => ?_)
  cases hf : f x
  · simp
  · rw [hImp x hx hf]

theorem evalDist_bind_pure_eq_zero_of_support_false {α : Type} (m : ProbComp α)
    (f : α → Bool) (hFalse : ∀ x ∈ support m, f x = false) :
    𝒟[m >>= fun x => pure (f x)] {true} = 0 := by
  refine le_antisymm ?_ zero_le
  simpa using evalDist_bind_pure_le_of_support_imp m f false
    (fun x hx h => by rw [hFalse x hx] at h; exact h)

theorem evalDist_sampleScalar32_bind_le_of_support_imp {α : Type}
    (cont : Bytes → ProbComp α) (f : α → Bool) (g : Bytes → Bool)
    (hImp : ∀ ekASk ∈ support sampleScalar32, ∀ p ∈ support (cont ekASk),
      f p = true → g ekASk = true) :
    𝒟[(sampleScalar32 >>= cont) >>= fun p => pure (f p)] {true} ≤
      𝒟[sampleScalar32 >>= fun ekASk => pure (g ekASk)] {true} := by
  rw [evalDist_bind_true_eq_probExpect (sampleScalar32 >>= cont),
      evalDist_bind_true_eq_probExpect sampleScalar32, probExpect_bind]
  refine probExpect_mono_of_support sampleScalar32 _ _ (fun ekASk hek => ?_)
  rw [← evalDist_bind_true_eq_probExpect (cont ekASk)]
  exact evalDist_bind_pure_le_of_support_imp (cont ekASk) f (g ekASk) (hImp ekASk hek)

theorem evalDist_bind_or_le_add {α : Type} (m : ProbComp α) (f g : α → Bool) :
    𝒟[m >>= fun x => pure (f x || g x)] {true} ≤
      𝒟[m >>= fun x => pure (f x)] {true} + 𝒟[m >>= fun x => pure (g x)] {true} := by
  simp only [evalDist_bind_true_eq_probExpect]
  exact probExpect_add_le m _ _ _ (fun x => by cases f x <;> cases g x <;> simp)

theorem toReal_evalDist_bind_or_le_add {α : Type} (m : ProbComp α) (f g : α → Bool) :
    (𝒟[m >>= fun x => pure (f x || g x)] {true}).toReal ≤
      (𝒟[m >>= fun x => pure (f x)] {true}).toReal +
      (𝒟[m >>= fun x => pure (g x)] {true}).toReal := by
  have hReal := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)).mpr
      (evalDist_bind_or_le_add m f g)
  rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hReal

/-! ## Off-`roCache` state agreement and lookup helpers -/

@[expose] def withAuthBaseRoCache {S : Setup} (c : List (Bytes × DRKey)) (st : AuthState S) :
    AuthState S :=
  { st with roCache := c }

@[expose] def withAuthHybRoCache {S : Setup} (c : List (Bytes × DRKey)) (hst : AuthHybridState S) :
    AuthHybridState S :=
  { hst with base := withAuthBaseRoCache c hst.base }

@[expose] def withAuthAdvRoCache {S : Setup} (c : List (Bytes × DRKey)) (s : AuthAdvCutoffState S) :
    AuthAdvCutoffState S :=
  { s with hyb := withAuthHybRoCache c s.hyb }

@[expose] def withAuthAdvLatchedRoCache {S : Setup} (c : List (Bytes × DRKey))
    (s : AuthAdvLatchedState S) : AuthAdvLatchedState S :=
  { s with adv := withAuthAdvRoCache c s.adv }

@[simp]
theorem withAuthAdvLatchedRoCache_roCache {S : Setup} (c : List (Bytes × DRKey))
    (s : AuthAdvLatchedState S) :
    (withAuthAdvLatchedRoCache c s).adv.hyb.base.roCache = c := rfl

theorem isAuthG3Abort_withAuthAdvRoCache {S : Setup} (P : Primitives)
    (c : List (Bytes × DRKey)) (s : AuthAdvCutoffState S) :
    isAuthG3Abort P (withAuthAdvRoCache c s).hyb = isAuthG3Abort P s.hyb :=
  isAuthG3Abort_withBaseRoCache P c s.hyb

/-- Two `AuthAdvLatchedState S` states agree on all fields except `adv.hyb.base.roCache`. -/
@[expose] def AuthAdvLatchedAgreeOffRo {S : Setup} (s1 s2 : AuthAdvLatchedState S) : Prop :=
  s1 = withAuthAdvLatchedRoCache s1.adv.hyb.base.roCache s2

theorem AuthAdvLatchedAgreeOffRo.refl {S : Setup} (s : AuthAdvLatchedState S) :
    AuthAdvLatchedAgreeOffRo s s := rfl

theorem AuthAdvLatchedAgreeOffRo.of_withAuthAdvLatchedRoCache {S : Setup}
    (c : List (Bytes × DRKey)) (s : AuthAdvLatchedState S) :
    AuthAdvLatchedAgreeOffRo (withAuthAdvLatchedRoCache c s) s := rfl

theorem latchDh1ForPrincipal_withAuthBaseRoCache {S : Setup} (P : Primitives)
    (uVal : ℕ) (c : List (Bytes × DRKey)) (st : AuthState S)
    (advRoLog : List Bytes) (respRecs : List AuthRespRecord) (latched : List (Nat × Nat)) :
    latchDh1ForPrincipal S P uVal (withAuthBaseRoCache c st) advRoLog respRecs latched =
      latchDh1ForPrincipal S P uVal st advRoLog respRecs latched := rfl

theorem isAuthG3Abort_eq_of_latchedAgreeOffRo {S : Setup} (P : Primitives)
    {s35 s3 : AuthAdvLatchedState S} (hAg : AuthAdvLatchedAgreeOffRo s35 s3) :
    isAuthG3Abort P s35.hyb = isAuthG3Abort P s3.hyb := by
  rw [hAg]; exact isAuthG3Abort_withAuthAdvRoCache P _ s3.adv

theorem finalizeAuthKosk_eq_of_latchedAgreeOffRo {S : Setup} (P : Primitives)
    (secb b' : Bool) {s35 s3 : AuthAdvLatchedState S}
    (hAg : AuthAdvLatchedAgreeOffRo s35 s3) :
    finalizeAuthKosk S P secb b' s35.hyb = finalizeAuthKosk S P secb b' s3.hyb := by
  rw [hAg]; rfl

theorem find?_eq_some_of_nodup_map {α β : Type} [BEq β] [LawfulBEq β]
    (f : α → β) {l : List α} (hNodup : (l.map f).Nodup) {x : α} (hx : x ∈ l) :
    l.find? (fun y => f y == f x) = some x := by
  induction l with
  | nil => nomatch hx
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hx with rfl | hTl
    · simp [List.find?]
    · have hNe : (f hd == f x) = false := by
        cases hBeq : (f hd == f x)
        · rfl
        · exact False.elim (hNodup.1 (beq_iff_eq.mp hBeq ▸ List.mem_map_of_mem hTl))
      simp only [List.find?_cons, hNe]; exact ih hNodup.2 hTl

theorem find_principals_eq_some_of_mem {S : Setup}
    {principals : List (Nat × PrincipalEntry)} (hV : ValidPrincipals S principals)
    {u : Nat} {e : PrincipalEntry} (hMem : (u, e) ∈ principals) :
    principals.find? (fun (idx, _) => idx == u) = some (u, e) :=
  find?_eq_some_of_nodup_map Prod.fst hV.2 hMem

theorem find_spkBundles_flatIdx_eq_some_of_mem {S : Setup}
    {spkBundles : List ((Nat × Nat) × SpkBundleEntry)} (hV : ValidSpkBundles S spkBundles)
    {k j : Nat} {bEntry : SpkBundleEntry} (hMem : ((k, j), bEntry) ∈ spkBundles) :
    spkBundles.find? (fun (idx, _) => spkBundleFlatIdxVal S idx == spkBundleFlatIdxVal S (k, j)) =
      some ((k, j), bEntry) := by
  have hNodup : (spkBundles.map (fun e => spkBundleFlatIdxVal S e.1)).Nodup := by
    have hMap : spkBundles.map (fun e => ecSpkSlotIdx S e.1) =
        (spkBundles.map (fun e => spkBundleFlatIdxVal S e.1)).map (fun x => S.N_id + x) := by
      rw [List.map_map]; rfl
    have hN := hV.2; rw [hMap] at hN; exact List.Nodup.of_map _ hN
  exact find?_eq_some_of_nodup_map (fun e => spkBundleFlatIdxVal S e.1) hNodup hMem

theorem spkBundleFlatIdxVal_mem_range {S : Setup}
    {spkBundles : List ((Nat × Nat) × SpkBundleEntry)} (hV : ValidSpkBundles S spkBundles)
    {k j : Nat} {bEntry : SpkBundleEntry} (hMem : ((k, j), bEntry) ∈ spkBundles) :
    spkBundleFlatIdxVal S (k, j) ∈ List.range S.N_spk_tot := by
  have ⟨hkLt, hjLt⟩ := hV.1 ((k, j), bEntry) hMem
  rw [List.mem_range]; unfold spkBundleFlatIdxVal Setup.N_spk_tot; dsimp only
  have h2 := Nat.mul_le_mul_right S.N_recv (show k + 1 ≤ S.N_id from hkLt)
  nlinarith

/-! ## Step increments and query-budget guards -/

@[expose] def authRoStepInc {S : Setup} : AuthQuery S → ℕ
  | .roQuery _ => 1
  | _          => 0

@[expose] def authRecvStepInc {S : Setup} : AuthQuery S → ℕ
  | .recvOPK _ _ _ msg | .recvNoOPK _ _ _ msg =>
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then 1 else 0
  | _ => 0

@[expose] def authSendStepInc {S : Setup} : AuthQuery S → ℕ
  | .sendOPK _ _ _ _ _ | .sendNoOPK _ _ _ _ _ => 1
  | _ => 0

theorem authRoStepInc_le_of_queryGuard {S : Setup} (gq : AuthQuery S)
    {curLen fuelRo maxRo : ℕ} (hGuard : ¬isAuthRoQuery (Sum.inr gq) ∨ 0 < fuelRo)
    (hBudget : curLen + fuelRo ≤ maxRo) :
    curLen + authRoStepInc gq ≤ maxRo ∧
    curLen + authRoStepInc gq +
      (if isAuthRoQuery (Sum.inr gq) then fuelRo - 1 else fuelRo) ≤ maxRo := by
  have hEq : authRoStepInc gq = (if isAuthRoQuery (Sum.inr gq) then 1 else 0) := by
    cases gq <;> rfl
  rw [hEq]; by_cases hP : isAuthRoQuery (Sum.inr gq)
  · rcases hGuard with hF | hPos
    · exact False.elim (hF hP)
    · simp only [hP, ↓reduceIte]; omega
  · simp only [hP, ↓reduceIte]; omega

theorem authRecvStepInc_le_of_queryGuard {S : Setup} (gq : AuthQuery S)
    {curLen fuelRecv maxRecv : ℕ} (hGuard : ¬isAuthRecvQuery (Sum.inr gq) ∨ 0 < fuelRecv)
    (hBudget : curLen + fuelRecv ≤ maxRecv) :
    curLen + authRecvStepInc gq ≤ maxRecv ∧
    curLen + authRecvStepInc gq +
      (if isAuthRecvQuery (Sum.inr gq) then fuelRecv - 1 else fuelRecv) ≤ maxRecv := by
  have hLe : authRecvStepInc gq ≤ (if isAuthRecvQuery (Sum.inr gq) then 1 else 0) := by
    cases gq <;> simp only [authRecvStepInc, isAuthRecvQuery] <;> split_ifs <;> omega
  by_cases hP : isAuthRecvQuery (Sum.inr gq)
  · rcases hGuard with hF | hPos
    · exact False.elim (hF hP)
    · simp only [hP, ↓reduceIte] at hLe ⊢; omega
  · simp only [hP, ↓reduceIte] at hLe ⊢; omega

theorem authSendStepInc_add_fuel_eq_of_queryGuard {S : Setup} (gq : AuthQuery S)
    {fuelSend : ℕ} (hGuard : ¬isAuthSendQuery (Sum.inr gq) ∨ 0 < fuelSend) :
    authSendStepInc gq +
      (if isAuthSendQuery (Sum.inr gq) then fuelSend - 1 else fuelSend) = fuelSend := by
  have hEq : authSendStepInc gq = (if isAuthSendQuery (Sum.inr gq) then 1 else 0) := by
    cases gq <;> rfl
  rw [hEq]; by_cases hP : isAuthSendQuery (Sum.inr gq)
  · rcases hGuard with hF | hPos
    · exact False.elim (hF hP)
    · simp only [hP, ↓reduceIte]; omega
  · simp only [hP, ↓reduceIte]; omega

/-! ## Random-oracle query helpers -/

/-- Post-`.roQuery` state update on `AuthAdvLatchedState S`. -/
@[expose] def updateRoQueryLatched {S : Setup} (secrets : Bytes) (c' : List (Bytes × DRKey))
    (s : AuthAdvLatchedState S) : AuthAdvLatchedState S :=
  { s with adv := { s.adv with
      hyb := withAuthHybRoCache c' s.adv.hyb
      advRoLog := secrets :: s.adv.advRoLog } }

@[simp]
theorem updateRoQueryLatched_withAuthAdvLatchedRoCache {S : Setup}
    (secrets : Bytes) (c' c : List (Bytes × DRKey)) (s : AuthAdvLatchedState S) :
    updateRoQueryLatched secrets c' (withAuthAdvLatchedRoCache c s) =
      updateRoQueryLatched secrets c' s := rfl

@[simp]
theorem withAuthAdvLatchedRoCache_updateRoQueryLatched {S : Setup}
    (secrets : Bytes) (c1 c2 : List (Bytes × DRKey)) (s : AuthAdvLatchedState S) :
    withAuthAdvLatchedRoCache c1 (updateRoQueryLatched secrets c2 s) =
      updateRoQueryLatched secrets c1 s := rfl

@[simp]
theorem isAuthG3Abort_updateRoQueryLatched {S : Setup} (P : Primitives)
    (secrets : Bytes) (c' : List (Bytes × DRKey)) (s : AuthAdvLatchedState S) :
    isAuthG3Abort P (updateRoQueryLatched secrets c' s).hyb = isAuthG3Abort P s.hyb := rfl

theorem evalHkdfOrRo_true_of_find_some (P : Primitives) (roCache : List (Bytes × DRKey))
    (secrets sec : Bytes) (dk : DRKey)
    (hFind : roCache.find? (fun (inp, _) => inp == secrets) = some (sec, dk)) :
    evalHkdfOrRo true P roCache secrets = pure (dk, roCache) := by
  unfold evalHkdfOrRo; simp [hFind]

theorem evalHkdfOrRo_true_of_find_none (P : Primitives) (roCache : List (Bytes × DRKey))
    (secrets : Bytes) (hFind : roCache.find? (fun (inp, _) => inp == secrets) = none) :
    evalHkdfOrRo true P roCache secrets =
      (sampleDRKey96 >>= fun dk => pure (dk, (secrets, dk) :: roCache)) := by
  unfold evalHkdfOrRo; simp [hFind]

theorem evalHkdfOrRo_true_bind_eq {α : Type} (P : Primitives)
    (roCache : List (Bytes × DRKey)) (secrets : Bytes)
    (k : DRKey × List (Bytes × DRKey) → ProbComp α) :
    (evalHkdfOrRo true P roCache secrets >>= k) =
      (match roCache.find? (fun (s, _) => s == secrets) with
      | some (_, dk) => k (dk, roCache)
      | none => (sampleDRKey96 >>= fun dk => k (dk, (secrets, dk) :: roCache))) := by
  unfold evalHkdfOrRo
  cases roCache.find? (fun (s, _) => s == secrets) with
  | some p => rcases p with ⟨_, dk⟩; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
  | none => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]

/-- Predicate selecting the 7 queries that do not read or write `roCache`. -/
@[expose] def isAuthNonRoQuery {S : Setup} : AuthQuery S → Bool
  | .roQuery _ | .sendOPK _ _ _ _ _ | .sendNoOPK _ _ _ _ _
  | .recvOPK _ _ _ _ | .recvNoOPK _ _ _ _ => false
  | _ => true

/-! ## Receiver schedule factorization -/

/-- Stage-dependent `drKey` and `roCache'` step of `evalAuthHybridRecvSchedule`. -/
@[expose] def evalAuthHybridRecvDrKey {S : Setup} (stage : AuthHybridStage) (useRo : Bool)
    (P : Primitives) (roCache : List (Bytes × DRKey)) (matchedSess? : Option (IdealAuthSession S))
    (_isUncorruptedHonestSender : Bool) (secrets : Bytes) :
    ProbComp (DRKey × List (Bytes × DRKey)) :=
  if matchedSess?.isSome && stage.idealDrKey then
    match matchedSess? with
    | some s => pure (s.drKey, roCache)
    | none   => evalHkdfOrRo useRo P roCache secrets
  else
    evalHkdfOrRo useRo P roCache secrets

/-- Stage-independent core of `evalAuthHybridRecvSchedule` at `.g3` and `.g3_5`. -/
@[expose] def evalAuthHybridRecvCore (useRo : Bool) (P : Primitives)
    (rootRoCache : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (msg : PreKeyMsg) (drKey : DRKey) :
    ProbComp (Option (Bytes × Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))) := do
  let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
  let ((rk1, ck1_0), rootRoCache') ←
    evalRootKdfOrRo useRo P rootRoCache drKey.rootKey dhRatchet
  let (mkSeed, ck1_1) := (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)
  match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
  | none => return (none, rootRoCache')
  | some (_pqrStB, spqrSalt?) =>
    let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
    let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
    match P.aeadDec deriveMessageKeys ad msg.aeadCt with
    | none    => return (none, rootRoCache')
    | some pt => return (some (rk1, ck1_1, pt), rootRoCache')

/-- Post-`drKey` continuation of `evalAuthHybridRecvSchedule` at `.g3` and `.g3_5`. -/
@[expose] def evalAuthHybridRecvPost (useRo : Bool) (P : Primitives)
    (rootRoCache : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (msg : PreKeyMsg)
    (drKey : DRKey) (roCache' : List (Bytes × DRKey)) :
    ProbComp AuthRecvScheduleRes := do
  let (core?, rootRoCache') ← evalAuthHybridRecvCore useRo P rootRoCache kEntry bEntry msg drKey
  match core? with
  | none => return (none, roCache', rootRoCache')
  | some (rk1, ck1_1, pt) => return (some (drKey, rk1, ck1_1, pt), roCache', rootRoCache')

theorem evalAuthHybridRecvSchedule_eq_of_stage {S : Setup} (stage : AuthHybridStage)
    (useRo : Bool) (P : Primitives) (hst : AuthHybridState S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (hRk : stage.idealRk = false := by rfl) (hCk : stage.idealCk = false := by rfl)
    (hMk : stage.idealMsgKeys = false := by rfl) (hAead : stage.idealFreshAead = false := by rfl)
    (hUnm : stage.idealUnmatchedRecvAead = false := by rfl) :
    evalAuthHybridRecvSchedule stage useRo P hst kEntry bEntry opkPk? secrets msg = (do
      let st := hst.base
      let isUncorruptedHonestSender : Bool :=
        match findHonestPrincipal P st.principals msg.hdr.ikAPk with
        | some (_, sEntry) => !sEntry.corrupted
        | none             => false
      let matchedSess? : Option (IdealAuthSession S) :=
        hst.idealSessions.find?
          (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr)
      let (drKey, roCache') ←
        evalAuthHybridRecvDrKey stage useRo P st.roCache matchedSess?
          isUncorruptedHonestSender secrets
      evalAuthHybridRecvPost useRo P st.rootRoCache kEntry bEntry msg drKey roCache') := by
  have hPost : ∀ (drKey : DRKey) (roCache' : List (Bytes × DRKey)),
      (evalRootKdfOrRo useRo P hst.base.rootRoCache drKey.rootKey
          (P.x25519 bEntry.spkSk msg.ephAPk) >>= fun ((rk1, ck1_0), rootRoCache') =>
        match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
        | none => pure (none, roCache', rootRoCache')
        | some (_, spqrSalt?) =>
          match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
              (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
          | none => pure (none, roCache', rootRoCache')
          | some pt =>
            pure (some (drKey, rk1, P.chainKdfNext ck1_0, pt), roCache', rootRoCache')) =
        evalAuthHybridRecvPost useRo P hst.base.rootRoCache kEntry bEntry msg drKey roCache' := by
    intro drKey roCache'
    unfold evalAuthHybridRecvPost evalAuthHybridRecvCore
    simp only [bind_assoc]; congr 1; funext ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only
    cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
    | none => simp only [pure_bind]
    | some p =>
      rcases p with ⟨_, spqrSalt?⟩; dsimp only
      cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
          (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt <;>
        simp only [pure_bind]
  unfold evalAuthHybridRecvSchedule evalAuthHybridRecvDrKey
  rw [hRk, hCk, hMk, hAead, hUnm]
  dsimp (config := { zetaHave := true }) only
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, ite_self]
  cases hst.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext ⟨drKey, roCache'⟩; exact hPost drKey roCache'
  | some s =>
    cases stage.idealDrKey <;> simp only [Option.isSome_some, Bool.true_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, pure_bind]
    · congr 1; funext ⟨drKey, roCache'⟩; exact hPost drKey roCache'
    · exact hPost s.drKey hst.base.roCache

theorem relProbUpToBad_evalAuthHybridRecvPost_bind {α : Type}
    (R : α → α → Prop) (bad : α → Bool) (useRo : Bool) (P : Primitives)
    (rootRoCache : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (msg : PreKeyMsg)
    (drKey : DRKey) (roCache35' roCache3' : List (Bytes × DRKey))
    (k35 k3 : AuthRecvScheduleRes → ProbComp α)
    (hNone : ∀ rootRoCache',
      (none, rootRoCache') ∈
        support (evalAuthHybridRecvCore useRo P rootRoCache kEntry bEntry msg drKey) →
      RelProbUpToBad R bad
        (k35 (none, roCache35', rootRoCache')) (k3 (none, roCache3', rootRoCache')))
    (hSome : ∀ rk1 ck1_1 pt rootRoCache',
      (some (rk1, ck1_1, pt), rootRoCache') ∈
        support (evalAuthHybridRecvCore useRo P rootRoCache kEntry bEntry msg drKey) →
      RelProbUpToBad R bad
        (k35 (some (drKey, rk1, ck1_1, pt), roCache35', rootRoCache'))
        (k3 (some (drKey, rk1, ck1_1, pt), roCache3', rootRoCache'))) :
    RelProbUpToBad R bad
      (evalAuthHybridRecvPost useRo P rootRoCache kEntry bEntry msg drKey roCache35' >>= k35)
      (evalAuthHybridRecvPost useRo P rootRoCache kEntry bEntry msg drKey roCache3' >>= k3) := by
  unfold evalAuthHybridRecvPost; rw [bind_assoc, bind_assoc]
  refine RelProbUpToBad.bind_same_support
    (evalAuthHybridRecvCore useRo P rootRoCache kEntry bEntry msg drKey) (fun ⟨core?, rrc⟩ hCore => ?_)
  cases core? with
  | none => simp only [pure_bind]; exact hNone rrc hCore
  | some tup => rcases tup with ⟨rk1, ck1_1, pt⟩; simp only [pure_bind]; exact hSome rk1 ck1_1 pt rrc hCore

/-! ## Guarded monotone `DH3` bad events -/

/-- Guard ensuring `initAuthDh1Cand` never evaluates `P.x25519` on the empty fallback key. -/
@[expose] def initAuthDh1CandGuard (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (advKeyPows : List (Bytes × Bytes)) (s : AuthInitiatorEntry S) : Bool :=
  !(lookupAuthSpkSkTake S P spkBundles advKeyPows s.peerSpkPk).isEmpty &&
  (principals.find? (fun (idx, _) => idx == sessionSenderIdx s.sid)).isSome

/-- Guard ensuring `respAuthCand` never evaluates `P.x25519` on the empty fallback scalar. -/
@[expose] def respAuthCandGuard (S : Setup)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (bKey : Nat × Nat) : Bool :=
  let spkSk : Bytes := match (spkBundles.take S.N_dh).find? (fun (idx, _) => idx == bKey) with
    | some (_, b) => b.spkSk
    | none => []
  !spkSk.isEmpty

/-- Monotone Case C (`DH3`) bad event at `(sIdx, bIdx)`. -/
@[expose] def badAuthFgDh3AtMono {S : Setup} (P : Primitives) (maxLen sIdx bIdx : ℕ)
    (st : AuthState S) (advRoLog : List Bytes) (respRecs : List AuthRespRecord) : Bool :=
  match st.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx),
        st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
  | some s, some (_, bEntry) =>
    let zTarget := P.x25519 s.ekASk bEntry.spkPk
    let spkErased := eraseSpkBundlesFg S bIdx st.spkBundles
    (P.pow8 s.peerSpkPk == P.pow8 bEntry.spkPk) &&
    ((advRoLog.take maxLen).any (fun sec => FgGapDh.extractDh3 sec == zTarget) ||
     (st.sessions.take S.N_dh).any (fun s' =>
       initSessionSlotIdx s'.sid != sIdx && P.x25519 s'.ekASk s'.peerSpkPk == zTarget) ||
     (respRecs.take S.N_sess_tot).any (fun r =>
       respAuthCandGuard S spkErased r.bKey &&
       (respAuthDh3Cand S P spkErased r == zTarget)))
  | _, _ => false

/-- `DH3`-only bad event across all initiator send slots and SPK bundles (for `G3 → G3.5_send`). -/
@[expose] def badAuthFgDh3Any {S : Setup} (P : Primitives) (maxLen : ℕ)
    (hst : AuthFgCutoffState S) : Bool :=
  (List.range S.N_send_tot).any (fun sIdx =>
    (List.range S.N_spk_tot).any (fun bIdx =>
      badAuthFgDh3At P maxLen sIdx bIdx hst.base hst.advRoLog hst.respRecs))

/-- Guarded monotone `DH3`-only bad event across all initiator send slots and SPK bundles. -/
@[expose] def badAuthFgDh3AnyMono {S : Setup} (P : Primitives) (maxLen : ℕ)
    (hst : AuthFgCutoffState S) : Bool :=
  (List.range S.N_send_tot).any (fun sIdx =>
    (List.range S.N_spk_tot).any (fun bIdx =>
      badAuthFgDh3AtMono P maxLen sIdx bIdx hst.base hst.advRoLog hst.respRecs))

@[simp]
theorem badAuthFgDh3AnyMono_updateRoQueryLatched {S : Setup} (P : Primitives)
    (maxLen : ℕ) (secrets : Bytes) (c' : List (Bytes × DRKey)) (s : AuthAdvLatchedState S) :
    badAuthFgDh3AnyMono P maxLen (updateRoQueryLatched secrets c' s).toFg =
      badAuthFgDh3AnyMono P maxLen { s.toFg with advRoLog := secrets :: s.adv.advRoLog } := rfl

theorem badAuthFgDh3AnyMono_of_exists_badAuthFgDh3AtMono {S : Setup} (P : Primitives)
    (maxLen : ℕ) (s : AuthFgCutoffState S)
    (h : ∃ sIdx ∈ List.range S.N_send_tot, ∃ bIdx ∈ List.range S.N_spk_tot,
      badAuthFgDh3AtMono P maxLen sIdx bIdx s.base s.advRoLog s.respRecs = true) :
    badAuthFgDh3AnyMono P maxLen s = true := by
  rcases h with ⟨sIdx, hsIdx, bIdx, hbIdx, hBad⟩
  unfold badAuthFgDh3AnyMono
  exact List.any_eq_true.mpr ⟨sIdx, hsIdx, List.any_eq_true.mpr ⟨bIdx, hbIdx, hBad⟩⟩

theorem badAuthFgDh3AtMono_imp_badAuthFgDh3At {S : Setup} (P : Primitives)
    (maxLen sIdx bIdx : ℕ) (st : AuthState S)
    (advRoLog : List Bytes) (respRecs : List AuthRespRecord)
    (h : badAuthFgDh3AtMono P maxLen sIdx bIdx st advRoLog respRecs = true) :
    badAuthFgDh3At P maxLen sIdx bIdx st advRoLog respRecs = true := by
  unfold badAuthFgDh3AtMono at h; unfold badAuthFgDh3At
  cases hS : st.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
  | none => rw [hS] at h; simp at h
  | some s =>
    cases hB : st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
    | none => rw [hS, hB] at h; simp at h
    | some bp =>
      rcases bp with ⟨_, bEntry⟩
      rw [hS, hB] at h; dsimp only at h ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h ⊢
      rcases h with ⟨hPow, (hRo | hSess) | ⟨r, hrMem, _, hrEq⟩⟩
      · exact ⟨hPow, Or.inl (Or.inl hRo)⟩
      · exact ⟨hPow, Or.inl (Or.inr hSess)⟩
      · exact ⟨hPow, Or.inr ⟨r, hrMem, hrEq⟩⟩

theorem badAuthFgDh3AnyMono_imp_badAuthFgDh3Any {S : Setup} (P : Primitives)
    (maxLen : ℕ) (hst : AuthFgCutoffState S)
    (h : badAuthFgDh3AnyMono P maxLen hst = true) :
    badAuthFgDh3Any P maxLen hst = true := by
  unfold badAuthFgDh3AnyMono at h; unfold badAuthFgDh3Any
  simp only [List.any_eq_true] at h ⊢
  rcases h with ⟨sIdx, hs, bIdx, hb, hDh3⟩
  exact ⟨sIdx, hs, bIdx, hb,
    badAuthFgDh3AtMono_imp_badAuthFgDh3At P maxLen sIdx bIdx hst.base hst.advRoLog hst.respRecs hDh3⟩

/-! ## Freeze-on-win `clearAuthWon` projections -/

/-- Clears the `hasWonAuth` bit in `AuthState S`. -/
@[expose] def clearAuthWon {S : Setup} (st : AuthState S) : AuthState S :=
  { st with hasWonAuth := false }

@[simp]
theorem clearAuthWon_of_hasWonAuth_false {S : Setup} (st : AuthState S)
    (hWon : st.hasWonAuth = false) :
    clearAuthWon st = st := by
  cases st; dsimp only at hWon; subst hWon; rfl

@[expose] def clearHybWon {S : Setup} (hst : AuthHybridState S) : AuthHybridState S :=
  { hst with base := clearAuthWon hst.base }

@[expose] def projAdvToFg {S : Setup} (s : AuthAdvLatchedState S) : AuthFgCutoffState S :=
  { s.toFg with base := clearAuthWon s.hyb.base }

private theorem map_clearAuthWon_pqxdhAuthHybridKoskImpl_g3_of_eq_of_pres
    (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (q : AuthQuery S) (st : AuthState S) (hWon : st.hasWonAuth = false)
    (hEq : (pqxdhAuthHybridKoskImpl .g3 true true S P q).run (mkG3Hybrid st) =
      (pqxdhAuthHybridKoskImpl .g3 true false S P q).run (mkG3Hybrid st))
    (hPres : PreservesAt AuthState.hasWonAuth st
      (pqxdhAuthWithProvImpl S P (checkBundleProvenanceExact P) q)) :
    Prod.map id (fun h : AuthHybridState S => clearAuthWon h.base) <$>
      (pqxdhAuthHybridKoskImpl .g3 true true S P q).run (mkG3Hybrid st) =
    Prod.map id AuthHybridState.base <$>
      (pqxdhAuthHybridKoskImpl .g3 true false S P q).run (mkG3Hybrid st) := by
  have hComp : (Prod.map (α₁ := (authSpec S).Range q) id
      (fun h : AuthHybridState S => clearAuthWon h.base)) =
      fun a => Prod.map id clearAuthWon (Prod.map id AuthHybridState.base a) := by
    funext ⟨_, _⟩; rfl
  rw [hEq, hComp, ← Functor.map_map, ← hEq,
      map_base_pqxdhAuthHybridKoskImpl_g3 S P hP q (mkG3Hybrid st)]
  have hFr : (pqxdhAuthWithProvFrozenImpl S P (checkBundleProvenanceExact P) q).run
        (mkG3Hybrid st).base =
      (pqxdhAuthWithProvImpl S P (checkBundleProvenanceExact P) q).run st := by
    simp [pqxdhAuthWithProvFrozenImpl, freezeImpl, StateT.run_bind, StateT.run_get, hWon]
  rw [hFr]
  have hIdOnSupp : ∀ {α : Type} (mx : ProbComp α) (f : α → α),
      (∀ x ∈ support mx, f x = x) → f <$> mx = mx := by
    intro α mx f hf
    induction mx using OracleComp.inductionOn with
    | pure a => simp [hf a (by simp)]
    | query_bind i k ih =>
      rw [map_eq_bind_pure_comp, bind_assoc]; simp only [← map_eq_bind_pure_comp]
      congr 1; funext u
      exact ih u (fun x hx => hf x (by rw [MonadAttach.mem_support_bind]; exact ⟨u, by simp, hx⟩))
  refine hIdOnSupp _ _ (fun ⟨r, s'⟩ hx => ?_)
  simp [Prod.map, clearAuthWon_of_hasWonAuth_false s' ((hPres (r, s') hx).trans hWon)]

theorem map_clearAuthWon_pqxdhAuthHybridKoskImpl_g3_mkG3Hybrid (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (q : AuthQuery S) (st : AuthState S) (hWon : st.hasWonAuth = false) :
    Prod.map id (fun h : AuthHybridState S => clearAuthWon h.base) <$>
      (pqxdhAuthHybridKoskImpl .g3 true true S P q).run (mkG3Hybrid st) =
    Prod.map id AuthHybridState.base <$>
      (pqxdhAuthHybridKoskImpl .g3 true false S P q).run (mkG3Hybrid st) := by
  have hId : clearHybWon (mkG3Hybrid st) = mkG3Hybrid st := by
    simp [clearHybWon, mkG3Hybrid, clearAuthWon_of_hasWonAuth_false st hWon]
  have hPure : CommutesProj clearHybWon (mkG3Hybrid st)
      (pure AuthResponse.noneResp) (pure AuthResponse.noneResp) := by
    unfold CommutesProj; simp [hId, StateT.run_pure, Prod.map]
  have hFromComm : ∀ (q' : AuthQuery S),
      CommutesProj clearHybWon (mkG3Hybrid st)
        (pqxdhAuthHybridKoskImpl .g3 true false S P q')
        (pqxdhAuthHybridKoskImpl .g3 true true S P q') →
      Prod.map id (fun h : AuthHybridState S => clearAuthWon h.base) <$>
        (pqxdhAuthHybridKoskImpl .g3 true true S P q').run (mkG3Hybrid st) =
      Prod.map id AuthHybridState.base <$>
        (pqxdhAuthHybridKoskImpl .g3 true false S P q').run (mkG3Hybrid st) := by
    intro q' hC; unfold CommutesProj at hC; rw [hId] at hC
    have hMap := congrArg (Prod.map id AuthHybridState.base <$> ·) hC.symm
    rwa [Functor.map_map] at hMap
  cases q with
  | sendOPK u _ bundle m0 m1 | sendNoOPK u _ bundle m0 m1 =>
    refine map_clearAuthWon_pqxdhAuthHybridKoskImpl_g3_of_eq_of_pres S P hP _ st hWon ?_ ?_
    · unfold pqxdhAuthHybridKoskImpl; simp [StateT.run_bind, StateT.run_get, mkG3Hybrid, hWon]
    · intro x hx; unfold pqxdhAuthWithProvImpl at hx; dsimp only at hx; split_ifs at hx
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, rfl⟩; rfl
      · exact runAuthSendWithProv_pres_hasWonAuth S P (checkBundleProvenanceExact P)
          _ u bundle m0 m1 st x hx
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _
  | revealDhSecrets | registerKey _ =>
    refine map_clearAuthWon_pqxdhAuthHybridKoskImpl_g3_of_eq_of_pres S P hP _ st hWon ?_ ?_
    · unfold pqxdhAuthHybridKoskImpl liftAuthBase pqxdhAuthImpl
      simp [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, mkG3Hybrid, hWon]
    · unfold pqxdhAuthWithProvImpl pqxdhAuthImpl; dsimp only; prove_preserves_at
  | recvOPK k j o msg | recvNoOPK k j o msg =>
    refine hFromComm _ ?_
    unfold pqxdhAuthHybridKoskImpl; apply CommutesProj.get_bind; dsimp only
    rw [hId]; dsimp only [mkG3Hybrid]; simp only [hWon, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine CommutesProj.ite _ _ _ hPure (CommutesProj.ite _ _ _ hPure (CommutesProj.ite _ _ _ hPure ?_))
    cases st.principals.find? (fun (idx, _) => idx == k.val) with
    | none => exact hPure
    | some kp =>
      rcases kp with ⟨_, kEntry⟩; dsimp only
      cases st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => exact hPure
      | some bp =>
        rcases bp with ⟨_, bEntry⟩; dsimp only
        first
        | refine CommutesProj.ite _ _ _ hPure ?_
        | (cases st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
           · exact hPure
           dsimp only; refine CommutesProj.ite _ _ _ hPure (CommutesProj.ite _ _ _ hPure ?_))
        cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => exact hPure
        | some ss =>
          dsimp only
          refine CommutesProj.set_bind clearHybWon (mkG3Hybrid st) _ _
            (by simp [clearHybWon, clearAuthWon_of_hasWonAuth_false st hWon]) ?_
          apply CommutesProj.liftM_bind; intro ⟨res?, _, _⟩; dsimp only
          refine CommutesProj.set_bind clearHybWon _ _ _ (by simp [clearHybWon]) ?_
          cases res? with
          | none => unfold CommutesProj; simp [clearHybWon, StateT.run_pure, Prod.map]
          | some tup =>
            rcases tup with ⟨_, _, _, _⟩; dsimp only
            cases findHonestPrincipal P st.principals msg.hdr.ikAPk with
            | none =>
              exact CommutesProj.set_bind _ _ _ _ (by simp [clearHybWon, clearAuthWon])
                (CommutesProj.pure _ _ _)
            | some sp =>
              rcases sp with ⟨_, se⟩; dsimp only
              cases (!se.corrupted) <;>
                exact CommutesProj.set_bind _ _ _ _ (by simp [clearHybWon, clearAuthWon])
                  (CommutesProj.pure _ _ _)

end Proofs.SignalPqxdh.Security

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.CollisionsA -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Fel
import Computational.Proofs.GameHop.StateSim
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure

public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal MeasureTheory BigOperators

namespace SignalPqxdh.Security

open SignalPqxdh

attribute [local supp_simp] StateT.run_bind StateT.run_get StateT.run_set StateT.run_pure
  StateT.run_monadLift monadLift_self MonadAttach.mem_support_bind support_pure
  Set.mem_singleton_iff pure_bind bind_assoc

/-!
# Bad-Event Abort Lemmas, Supermartingale Expectation, and KEM Pair Potential
-/

theorem evalDist_uniformBool_true :
    𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2 := by simp

theorem evalDist_pure_true_eq_ite (b : Bool) :
    𝒟[(pure b : ProbComp Bool)] {true} = if b then 1 else 0 := by
  cases b <;> simp

private theorem evalDist_bind_true_eq_wp {α : Type} (mx : ProbComp α) (k : α → ProbComp Bool) :
    𝒟[mx >>= k] {true} = OracleComp.ProgramLogic.wp mx (fun a => 𝒟[k a] {true}) := by
  rw [Computational.Proofs.GameHop.Advantage.evalDist_bool_true_eq_wp,
    OracleComp.ProgramLogic.wp_bind]
  simp_rw [← Computational.Proofs.GameHop.Advantage.evalDist_bool_true_eq_wp]

theorem abs_sub_toReal_abort_or_le {α : Type}
    (mx : ProbComp α) (p1 p2 : α → Bool) (cont : α → ProbComp Bool) :
    |(𝒟[mx >>= fun a => if p1 a then $ᵗ Bool else cont a] {true}).toReal -
     (𝒟[mx >>= fun a => if p1 a || p2 a then $ᵗ Bool else cont a] {true}).toReal| ≤
      (1 / 2 : ℝ) * (𝒟[mx >>= fun a => pure (p2 a)] {true}).toReal := by
  let E₁ : ProbComp Bool := mx >>= fun a => if p1 a then $ᵗ Bool else cont a
  let E₂ : ProbComp Bool := mx >>= fun a => if p1 a || p2 a then $ᵗ Bool else cont a
  let Ebad : ProbComp Bool := mx >>= fun a => pure (p2 a)
  have h1 : 𝒟[E₁] {true} ≤ 𝒟[E₂] {true} + (1 / 2 : ℝ≥0∞) * 𝒟[Ebad] {true} := by
    simp only [E₁, E₂, Ebad, evalDist_bind_true_eq_wp,
      ← OracleComp.ProgramLogic.wp_mul_const, ← OracleComp.ProgramLogic.wp_add]
    refine OracleComp.ProgramLogic.wp_mono mx fun a => ?_
    cases p1 a <;> cases p2 a
    · simp
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, evalDist_uniformBool_true,
        evalDist_pure_true_eq_ite, mul_one]
      exact (measure_le_one 𝒟[cont a] {true}).trans_eq (ENNReal.add_halves 1).symm
    · simp
    · simp
  have h2 : 𝒟[E₂] {true} ≤ 𝒟[E₁] {true} + (1 / 2 : ℝ≥0∞) * 𝒟[Ebad] {true} := by
    simp only [E₁, E₂, Ebad, evalDist_bind_true_eq_wp,
      ← OracleComp.ProgramLogic.wp_mul_const, ← OracleComp.ProgramLogic.wp_add]
    refine OracleComp.ProgramLogic.wp_mono mx fun a => ?_
    cases p1 a <;> cases p2 a <;> simp [evalDist_uniformBool_true]
  have hf1 := measure_ne_top 𝒟[E₁] {true}
  have hf2 := measure_ne_top 𝒟[E₂] {true}
  have hfm : (1 / 2 : ℝ≥0∞) * 𝒟[Ebad] {true} ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)) (measure_ne_top _ _)
  have hhalf : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  have hr1 := (ENNReal.toReal_le_toReal hf1 (ENNReal.add_ne_top.mpr ⟨hf2, hfm⟩)).mpr h1
  have hr2 := (ENNReal.toReal_le_toReal hf2 (ENNReal.add_ne_top.mpr ⟨hf1, hfm⟩)).mpr h2
  rw [ENNReal.toReal_add hf2 hfm, ENNReal.toReal_mul, hhalf] at hr1
  rw [ENNReal.toReal_add hf1 hfm, ENNReal.toReal_mul, hhalf] at hr2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Adding a uniform-coin abort on `p2` shifts `boolBias` by at most `Pr[p2]`. -/
theorem abs_sub_boolBias_abort_or_le {α : Type}
    (mx : ProbComp α) (p1 p2 : α → Bool) (cont : α → ProbComp Bool) :
    |(𝒟[mx >>= fun a => if p1 a then $ᵗ Bool else cont a].boolBias).toReal -
     (𝒟[mx >>= fun a => if p1 a || p2 a then $ᵗ Bool else cont a].boolBias).toReal| ≤
      (𝒟[mx >>= fun a => pure (p2 a)] {true}).toReal := by
  have hbias := abs_sub_boolBias_toReal_le_two_mul_abs_sub
    (mx >>= fun a => if p1 a then $ᵗ Bool else cont a)
    (mx >>= fun a => if p1 a || p2 a then $ᵗ Bool else cont a)
  have hprob := abs_sub_toReal_abort_or_le mx p1 p2 cont
  linarith

theorem abs_sub_boolBias_abort_le {α : Type}
    (mx : ProbComp α) (p2 : α → Bool) (cont : α → ProbComp Bool) :
    |(𝒟[mx >>= cont].boolBias).toReal -
     (𝒟[mx >>= fun a => if p2 a then $ᵗ Bool else cont a].boolBias).toReal| ≤
      (𝒟[mx >>= fun a => pure (p2 a)] {true}).toReal := by
  simpa using abs_sub_boolBias_abort_or_le mx (fun _ => false) p2 cont

theorem toReal_any_range_le_sum {α : Type} (mx : ProbComp α) (n : Nat) (badAt : Nat → α → Bool) :
    (𝒟[mx >>= fun a => pure ((List.range n).any (fun k => badAt k a))] {true}).toReal ≤
      ∑ k ∈ Finset.range n, (𝒟[mx >>= fun a => pure (badAt k a)] {true}).toReal := by
  have hpr : ∀ (q : α → Bool), 𝒟[mx >>= fun a => pure (q a)] {true} = Pr{let a ← mx}[q a = true] :=
    fun q => by
      rw [evalDist_bind_true_eq_wp, OracleComp.ProgramLogic.prEvent_eq_wp_indicator]
      simp_rw [evalDist_pure_true_eq_ite]
  have hle : 𝒟[mx >>= fun a => pure ((List.range n).any (fun k => badAt k a))] {true} ≤
      ∑ k ∈ Finset.range n, 𝒟[mx >>= fun a => pure (badAt k a)] {true} := by
    simp_rw [hpr]
    have hex : (fun a => (List.range n).any (fun k => badAt k a) = true) =
        (fun a => ∃ k < n, badAt k a = true) := funext fun a => by simp [List.any_eq_true, List.mem_range]
    rw [hex]
    exact Computational.Proofs.GameHop.Fel.prEvent_exists_range_le_sum mx n (fun a k => badAt k a = true)
  have hfin : ∀ k ∈ Finset.range n, 𝒟[mx >>= fun a => pure (badAt k a)] {true} ≠ ⊤ :=
    fun _ _ => measure_ne_top _ {true}
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top _ {true})
    (ENNReal.sum_ne_top.mpr hfin)).mpr hle
  rwa [ENNReal.toReal_sum hfin] at hreal

/-! ## Simulation cores -/

@[expose] def runKeyIndSim (useRo : Bool) (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) : ProbComp (Bool × Bool × KeyIndState S) := do
  let secb ← $ᵗ Bool
  let initSt := KeyIndState.empty S secb
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndState S) ProbComp) +
    pqxdhKeyIndImpl useRo S P
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalSt)

@[expose] def runAuthSim (useRo checkAuth : Bool) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ProbComp (Bool × Bool × AuthState S) := do
  let secb ← $ᵗ Bool
  let initSt := AuthState.empty S secb
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthState S) ProbComp) +
    pqxdhAuthImpl useRo checkAuth S P
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalSt)

/-! ## Supermartingale expectation -/

/-- Expectation of an `ℝ≥0∞` valuation over a `ProbComp α` computation. -/
@[expose] noncomputable def probExpect {α : Type} (mx : ProbComp α) (v : α → ℝ≥0∞) : ℝ≥0∞ :=
  letI : MeasurableSpace α := ⊤
  ∫⁻ x, v x ∂𝒟[mx]

private theorem probExpect_eq_wp {α : Type} (mx : ProbComp α) (v : α → ℝ≥0∞) :
    probExpect mx v = OracleComp.ProgramLogic.wp mx v := by
  let _ : MeasurableSpace α := ⊤
  exact (OracleComp.ProgramLogic.wp_eq_lintegral mx v Measurable.of_discrete).symm

@[simp] theorem probExpect_pure {α : Type} (a : α) (v : α → ℝ≥0∞) :
    probExpect (pure a) v = v a := by
  rw [probExpect_eq_wp, OracleComp.ProgramLogic.wp_pure]

@[simp] theorem probExpect_bind {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (v : β → ℝ≥0∞) :
    probExpect (mx >>= f) v = probExpect mx (fun x => probExpect (f x) v) := by
  simp_rw [probExpect_eq_wp]; exact OracleComp.ProgramLogic.wp_bind mx f v

@[simp] theorem probExpect_const {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) :
    probExpect mx (fun _ => c) = c := by
  rw [probExpect_eq_wp]; simp

theorem probExpect_mono_of_support {α : Type} (mx : ProbComp α) (f g : α → ℝ≥0∞)
    (h : ∀ x ∈ support mx, f x ≤ g x) : probExpect mx f ≤ probExpect mx g := by
  simp_rw [probExpect_eq_wp]; exact OracleComp.ProgramLogic.wp_mono_of_support mx h

theorem probExpect_const_le_of_support {α : Type} (mx : ProbComp α) (f : α → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ x ∈ support mx, f x ≤ c) : probExpect mx f ≤ c := by
  rw [probExpect_eq_wp]; exact OracleComp.ProgramLogic.wp_le_const_of_support mx h

theorem probExpect_swap {α β : Type} (ma : ProbComp α) (mb : ProbComp β) (h : α → β → ℝ≥0∞) :
    probExpect ma (fun a => probExpect mb (fun b => h a b)) =
      probExpect mb (fun b => probExpect ma (fun a => h a b)) := by
  simp_rw [probExpect_eq_wp]
  have h1 : OracleComp.ProgramLogic.wp ma (fun a => OracleComp.ProgramLogic.wp mb (fun b => h a b)) =
      OracleComp.ProgramLogic.wp (ma >>= fun a => mb >>= fun b => pure (h a b)) id := by simp
  have h2 : OracleComp.ProgramLogic.wp mb (fun b => OracleComp.ProgramLogic.wp ma (fun a => h a b)) =
      OracleComp.ProgramLogic.wp (mb >>= fun b => ma >>= fun a => pure (h a b)) id := by simp
  rw [h1, h2, OracleComp.ProgramLogic.wp_eq_lintegral_map,
    OracleComp.ProgramLogic.wp_eq_lintegral_map, id_map, id_map,
    OracleComp.evalDist_bind_bind_swap ma mb (fun a b => pure (h a b))]

theorem evalDist_bind_true_eq_probExpect {α : Type} (mx : ProbComp α) (p : α → Bool) :
    𝒟[mx >>= fun a => pure (p a)] {true} =
      probExpect mx (fun a => 𝒟[(pure (p a) : ProbComp Bool)] {true}) := by
  rw [evalDist_bind_true_eq_wp, probExpect_eq_wp]

theorem evalDist_bind_bool_mono_of_support {α : Type} (mx : ProbComp α) (p q : α → Bool)
    (h : ∀ x ∈ support mx, p x = true → q x = true) :
    𝒟[mx >>= fun x => pure (p x)] {true} ≤ 𝒟[mx >>= fun x => pure (q x)] {true} :=
  Computational.Proofs.GameHop.Advantage.evalDist_bind_mono_prob_of_support mx _ _
    MeasurableSet.of_discrete fun x hx => by
      cases hp : p x
      · simp
      · rw [h x hx hp]

theorem toReal_bind_bool_mono_of_support {α : Type} (mx : ProbComp α) (p q : α → Bool)
    (h : ∀ x ∈ support mx, p x = true → q x = true) :
    (𝒟[mx >>= fun x => pure (p x)] {true}).toReal ≤
      (𝒟[mx >>= fun x => pure (q x)] {true}).toReal :=
  (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
    (evalDist_bind_bool_mono_of_support mx p q h)

@[expose] def PreservesAt {St B R : Type} (proj : St → B) (st : St) (m : StateT St ProbComp R) : Prop :=
  ∀ x ∈ support (m.run st), proj x.2 = proj st

theorem PreservesAt.pure {St B R : Type} (proj : St → B) (st : St) (a : R) :
    PreservesAt proj st (pure a : StateT St ProbComp R) := by
  intro x hx; supp_solve

theorem PreservesAt.get_bind {St B R : Type} (proj : St → B) (st : St)
    {f : St → StateT St ProbComp R} (hf : PreservesAt proj st (f st)) :
    PreservesAt proj st (get >>= f) := hf

theorem PreservesAt.set_bind {St B R : Type} (proj : St → B) (st st' : St)
    {f : PUnit → StateT St ProbComp R}
    (h : proj st' = proj st) (hf : PreservesAt proj st' (f PUnit.unit)) :
    PreservesAt proj st (set st' >>= f) := fun x hx => (hf x hx).trans h

theorem PreservesAt.liftM_bind {St B R1 R2 : Type} (proj : St → B) (st : St)
    (mx : ProbComp R1) {f : R1 → StateT St ProbComp R2}
    (hf : ∀ a, PreservesAt proj st (f a)) :
    PreservesAt proj st ((liftM mx : StateT St ProbComp R1) >>= f) := by
  intro x hx; supp_norm; exact hf _ x ‹_›

theorem PreservesAt.recordKeyIndResp_pure {S : Setup} {B R : Type}
    (proj : KeyIndState S → B) (st : KeyIndState S)
    (P : Primitives) (base : KeyIndRespEntry S) (x : R)
    (h_proj : ∀ r, proj { st with respSessions := r :: st.respSessions } = proj st) :
    PreservesAt proj st (recordKeyIndResp S P base >>= fun _ => Pure.pure x) := by
  intro y hy; unfold recordKeyIndResp at hy; dsimp only at hy
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hy
  split at hy <;> (supp_norm; exact h_proj _)

private theorem PreservesAt.pure_bind {St B R1 R2 : Type} (proj : St → B) (st : St)
    (a : R1) {f : R1 → StateT St ProbComp R2} (hf : PreservesAt proj st (f a)) :
    PreservesAt proj st (Pure.pure a >>= f) :=
  fun x hx => hf x (by simpa [StateT.run_bind, StateT.run_pure] using hx)

private theorem PreservesAt.ite {St B R : Type} (proj : St → B) (st : St)
    (p : Prop) [Decidable p] {t e : StateT St ProbComp R}
    (ht : PreservesAt proj st t) (he : PreservesAt proj st e) :
    PreservesAt proj st (if p then t else e) := by
  by_cases h : p <;> simp [h, ht, he]

private theorem PreservesAt.option_casesOn {St B R α : Type} (proj : St → B) (st : St)
    (o : Option α) {n : StateT St ProbComp R} {s : α → StateT St ProbComp R}
    (hn : PreservesAt proj st n) (hs : ∀ a, PreservesAt proj st (s a)) :
    PreservesAt proj st (match o with | none => n | some a => s a) := by
  cases o with | none => exact hn | some a => exact hs a

private theorem PreservesAt.prod_casesOn {St B R α β : Type} (proj : St → B) (st : St)
    (p : α × β) {f : α → β → StateT St ProbComp R}
    (hf : ∀ a b, PreservesAt proj st (f a b)) :
    PreservesAt proj st (match p with | (a, b) => f a b) := by
  rcases p with ⟨a, b⟩; exact hf a b

local macro "preserves_step_b" : tactic =>
  `(tactic| repeat (first
    | with_reducible apply PreservesAt.pure
    | with_reducible apply PreservesAt.get_bind
    | with_reducible apply PreservesAt.pure_bind
    | (with_reducible apply PreservesAt.liftM_bind; intro _)
    | (with_reducible apply PreservesAt.set_bind; rfl)
    | with_reducible apply PreservesAt.ite
    | (with_reducible apply PreservesAt.option_casesOn; swap; intro _)
    | (with_reducible apply PreservesAt.prod_casesOn; intro _ _)))

theorem PreservesAt.runKeyIndInitiate {S : Setup} {B : Type}
    (proj : KeyIndState S → B) (st : KeyIndState S)
    (useRo : Bool) (P : Primitives) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (h_proj : ∀ s rc, proj { st with sessions := s :: st.sessions, roCache := rc } = proj st) :
    PreservesAt proj st (_root_.SignalPqxdh.runKeyIndInitiate useRo S P sid u bundle) := by
  unfold _root_.SignalPqxdh.runKeyIndInitiate; dsimp only
  repeat (first
    | with_reducible apply PreservesAt.pure
    | with_reducible apply PreservesAt.get_bind
    | with_reducible apply PreservesAt.pure_bind
    | (with_reducible apply PreservesAt.liftM_bind; intro _)
    | (with_reducible apply PreservesAt.set_bind; exact h_proj _ _)
    | split)

/-! ## Flat slot arithmetic and KEM collision supermartingale -/

theorem pair_flat_lt {a b A B : Nat} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  (Nat.add_lt_add_left hb _).trans_le ((show a * B + B = (a + 1) * B by nat_ring) ▸
    Nat.mul_le_mul_right B ha)

theorem pair_flat_inj {a1 b1 a2 b2 B : Nat} (hb1 : b1 < B) (hb2 : b2 < B)
    (heq : a1 * B + b1 = a2 * B + b2) : a1 = a2 ∧ b1 = b2 := by
  have h1 : (a1 * B + b1) / B = a1 := by nat_divmod
  have h2 : (a2 * B + b2) / B = a2 := by nat_divmod
  have ha : a1 = a2 := by rw [← h1, ← h2, heq]
  exact ⟨ha, Nat.add_left_cancel (ha ▸ heq)⟩

@[expose] def spkSlotFlatIdx (S : Setup) (p : Nat × Nat) : Nat :=
  p.1 * S.N_recv + p.2

theorem spkSlotFlatIdx_lt (S : Setup) {u j : Nat} (hu : u < S.N_id) (hj : j < S.N_recv) :
    spkSlotFlatIdx S (u, j) < S.N_spk_tot :=
  pair_flat_lt hu hj

theorem spkSlotFlatIdx_inj (S : Setup) {k1 k2 : Nat × Nat}
    (h1 : k1.2 < S.N_recv) (h2 : k2.2 < S.N_recv)
    (heq : spkSlotFlatIdx S k1 = spkSlotFlatIdx S k2) : k1 = k2 := by
  rcases pair_flat_inj h1 h2 heq with ⟨hu, hj⟩
  exact Prod.ext hu hj

@[expose] def allHonestKemPks (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) : List Bytes :=
  spkBundles.map (fun (_, b) => b.pqspkPk)

@[expose] def ValidSpkBundlesKem (S : Setup) (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) : Prop :=
  (∀ e ∈ spkBundles, e.1.1 < S.N_id ∧ e.1.2 < S.N_recv) ∧
  (spkBundles.map (fun e => spkSlotFlatIdx S e.1)).Nodup

theorem validSpkBundlesKem_nil (S : Setup) : ValidSpkBundlesKem S [] :=
  ⟨fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil⟩

theorem find?_spkSlotFlatIdx_none_of_fresh (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (hV : ValidSpkBundlesKem S spkBundles)
    (hFresh : spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false) :
    spkBundles.find? (fun e => spkSlotFlatIdx S e.1 == spkSlotFlatIdx S (u.val, j.val)) = none := by
  rw [List.find?_eq_none]
  rintro ⟨k, b⟩ hmem hbeq
  have hkeq : k = (u.val, j.val) := spkSlotFlatIdx_inj S (hV.1 (k, b) hmem).2 j.isLt (beq_iff_eq.mp hbeq)
  have hany : spkBundles.any (fun (k', _) => k' == (u.val, j.val)) = true :=
    List.any_eq_true.mpr ⟨(k, b), hmem, by simp [hkeq]⟩
  rw [hFresh] at hany; cases hany

theorem validSpkBundlesKem_cons (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv)
    (bEntry : SpkBundleEntry) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (hV : ValidSpkBundlesKem S spkBundles)
    (hFresh : spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false) :
    ValidSpkBundlesKem S (((u.val, j.val), bEntry) :: spkBundles) := by
  refine ⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨u.isLt, j.isLt⟩) (hV.1 e),
    List.nodup_cons.mpr ⟨fun hmem => ?_, hV.2⟩⟩
  rcases List.mem_map.mp hmem with ⟨e, he, hEq⟩
  exact List.find?_eq_none.mp (find?_spkSlotFlatIdx_none_of_fresh S u j spkBundles hV hFresh)
    e he (beq_iff_eq.mpr hEq)

@[expose] def hasKemBundlePairCollAt (S : Setup)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (b1 b2 : Nat) : Bool :=
  decide (b2 < b1) &&
  match spkBundles.find? (fun e => spkSlotFlatIdx S e.1 == b1),
        spkBundles.find? (fun e => spkSlotFlatIdx S e.1 == b2) with
  | some (_, e1), some (_, e2) => e1.pqspkPk == e2.pqspkPk
  | _, _                       => false

theorem find?_slot_eq_some {α : Type} (slot : α → Nat) :
    ∀ (xs : List α), (xs.map slot).Nodup → ∀ e ∈ xs, xs.find? (fun x => slot x == slot e) = some e
  | [], _, _, hmem => False.elim (List.not_mem_nil hmem)
  | x :: xs, hnodup, e, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hxs
    · simp [List.find?]
    · have hne : (slot x == slot e) = false :=
        beq_eq_false_iff_ne.mpr fun heq => hnodup.1 (heq ▸ List.mem_map.mpr ⟨e, hxs, rfl⟩)
      simp [List.find?, hne, find?_slot_eq_some slot xs hnodup.2 e hxs]

theorem exists_distinct_of_hasDuplicateBytes_map {α : Type} (slot : α → Nat) (val : α → Bytes) :
    ∀ (xs : List α), (xs.map slot).Nodup → hasDuplicateBytes (xs.map val) = true →
      ∃ e1 ∈ xs, ∃ e2 ∈ xs, slot e1 ≠ slot e2 ∧ val e1 = val e2
  | [], _, h => by simp [hasDuplicateBytes] at h
  | x :: xs, hnodup, h => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.map_cons, hasDuplicateBytes, Bool.or_eq_true] at h
    rcases h with hmem | hdup
    · rcases List.mem_map.mp (List.contains_iff_mem.mp hmem) with ⟨e2, he2, hpk⟩
      exact ⟨x, List.mem_cons_self, e2, List.mem_cons_of_mem x he2,
        fun heq => hnodup.1 (heq ▸ List.mem_map.mpr ⟨e2, he2, rfl⟩), hpk.symm⟩
    · obtain ⟨e1, he1, e2, he2, hne, hpk⟩ := exists_distinct_of_hasDuplicateBytes_map slot val xs hnodup.2 hdup
      exact ⟨e1, List.mem_cons_of_mem x he1, e2, List.mem_cons_of_mem x he2, hne, hpk⟩

theorem find?_spkSlotFlatIdx_eq_some (S : Setup)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (h : (spkBundles.map (fun e => spkSlotFlatIdx S e.1)).Nodup) :
    ∀ e ∈ spkBundles, spkBundles.find? (fun x => spkSlotFlatIdx S x.1 == spkSlotFlatIdx S e.1) = some e :=
  find?_slot_eq_some (fun e => spkSlotFlatIdx S e.1) spkBundles h

theorem hasDuplicateBytes_allHonestKemPks_imp_any_double_range (S : Setup)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (hV : ValidSpkBundlesKem S spkBundles)
    (hdup : hasDuplicateBytes (allHonestKemPks spkBundles) = true) :
    ((List.range S.N_spk_tot).any (fun b1 =>
      (List.range S.N_spk_tot).any (fun b2 =>
        hasKemBundlePairCollAt S spkBundles b1 b2))) = true := by
  unfold allHonestKemPks at hdup
  obtain ⟨e1, he1, e2, he2, hne, hpk⟩ :=
    exists_distinct_of_hasDuplicateBytes_map (fun e => spkSlotFlatIdx S e.1) (fun (_, b) => b.pqspkPk)
      spkBundles hV.2 hdup
  have hb1 := spkSlotFlatIdx_lt S (hV.1 e1 he1).1 (hV.1 e1 he1).2
  have hb2 := spkSlotFlatIdx_lt S (hV.1 e2 he2).1 (hV.1 e2 he2).2
  have hf1 := find?_spkSlotFlatIdx_eq_some S spkBundles hV.2 e1 he1
  have hf2 := find?_spkSlotFlatIdx_eq_some S spkBundles hV.2 e2 he2
  simp only [List.any_eq_true, List.mem_range]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨_, hb2, _, hb1, by simp [hasKemBundlePairCollAt, hlt, hf1, hf2, hpk]⟩
  · exact ⟨_, hb1, _, hb2, by simp [hasKemBundlePairCollAt, hgt, hf1, hf2, hpk]⟩

@[expose] noncomputable def kemPairPotential (S : Setup)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (b1 b2 : Nat) : ℝ≥0∞ :=
  if b2 < b1 then
    match spkBundles.find? (fun e => spkSlotFlatIdx S e.1 == b1),
          spkBundles.find? (fun e => spkSlotFlatIdx S e.1 == b2) with
    | some (_, e1), some (_, e2) =>
        𝒟[(pure (e1.pqspkPk == e2.pqspkPk) : ProbComp Bool)] {true}
    | _, _ => ENNReal.ofReal Pfixed_pk_kem
  else
    0

theorem evalDist_hasKemBundlePairCollAt_le_potential (S : Setup)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (b1 b2 : Nat) :
    𝒟[(pure (hasKemBundlePairCollAt S spkBundles b1 b2) : ProbComp Bool)] {true} ≤
      kemPairPotential S spkBundles b1 b2 := by
  unfold hasKemBundlePairCollAt kemPairPotential
  by_cases hlt : b2 < b1
  · simp only [hlt, decide_true, Bool.true_and, ↓reduceIte]
    cases spkBundles.find? (fun e => spkSlotFlatIdx S e.1 == b1) <;> simp
    cases spkBundles.find? (fun e => spkSlotFlatIdx S e.1 == b2) <;> simp
  · simp [hlt]

theorem kemPairPotential_nil_le (S : Setup) (b1 b2 : Nat) :
    kemPairPotential S [] b1 b2 ≤ ENNReal.ofReal Pfixed_pk_kem := by
  unfold kemPairPotential; split_ifs <;> simp

theorem probExpect_sampleKemKeyGen_coll_le (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (targetPk : Bytes) :
    probExpect (sampleKemKeyGen P)
      (fun pair => 𝒟[(pure (pair.1 == targetPk) : ProbComp Bool)] {true}) ≤
      ENNReal.ofReal Pfixed_pk_kem := by
  rw [← evalDist_bind_true_eq_probExpect, ← ENNReal.ofReal_toReal (measure_ne_top _ {true})]
  exact ENNReal.ofReal_le_ofReal (hP.kem_coll_bound_real targetPk)

theorem probExpect_kemPairPotential_cons_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (u : Fin S.N_id) (j : Fin S.N_recv)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (hV : ValidSpkBundlesKem S spkBundles)
    (hFresh : spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false)
    (mkEntry : Bytes × Bytes → Bytes → SpkBundleEntry)
    (hpk : ∀ pair rPq, (mkEntry pair rPq).pqspkPk = pair.1)
    (b1 b2 : Nat) :
    probExpect (sampleKemKeyGen P)
      (fun pair => probExpect sampleRandom64
        (fun rPq => kemPairPotential S (((u.val, j.val), mkEntry pair rPq) :: spkBundles) b1 b2)) ≤
      kemPairPotential S spkBundles b1 b2 := by
  have hnone := find?_spkSlotFlatIdx_none_of_fresh S u j spkBundles hV hFresh
  unfold kemPairPotential
  by_cases hlt : b2 < b1
  · simp only [hlt, ↓reduceIte, List.find?_cons]
    by_cases hb1 : (spkSlotFlatIdx S (u.val, j.val) == b1) = true
    · have heq1 : spkSlotFlatIdx S (u.val, j.val) = b1 := by cond_solve
      have hb2 : (spkSlotFlatIdx S (u.val, j.val) == b2) = false := by cond_solve
      simp only [hb1, hb2, heq1 ▸ hnone]
      cases spkBundles.find? (fun e => spkSlotFlatIdx S e.1 == b2) with
      | none => simp [probExpect_const]
      | some p2 => simp only [hpk, probExpect_const]; exact probExpect_sampleKemKeyGen_coll_le P hP p2.2.pqspkPk
    · simp only [Bool.not_eq_true] at hb1
      by_cases hb2 : (spkSlotFlatIdx S (u.val, j.val) == b2) = true
      · have heq2 : spkSlotFlatIdx S (u.val, j.val) = b2 := by cond_solve
        simp only [hb1, hb2, heq2 ▸ hnone]
        cases spkBundles.find? (fun e => spkSlotFlatIdx S e.1 == b1) with
        | none => simp [probExpect_const]
        | some p1 =>
          have h_comm : ∀ (pair : Bytes × Bytes) (rPq : Bytes),
              ((p1.2.pqspkPk == (mkEntry pair rPq).pqspkPk) : Bool) = (pair.1 == p1.2.pqspkPk) :=
            fun pair rPq => by rw [hpk pair rPq, Bool.beq_comm]
          simp only [h_comm, probExpect_const]; exact probExpect_sampleKemKeyGen_coll_le P hP p1.2.pqspkPk
      · simp only [Bool.not_eq_true] at hb2; simp [hb1, hb2, probExpect_const]
  · simp [hlt, probExpect_const]

theorem simulateQ_valid_and_potential_le {ι : Type} {QSpec : OracleSpec ι} {St α : Type}
    (ValidSt : St → Prop) (pot : St → ℝ≥0∞)
    (impl : QueryImpl QSpec (StateT St ProbComp))
    (hValid : ∀ (q : ι) (st : St), ValidSt st → ∀ x ∈ support ((impl q).run st), ValidSt x.2)
    (hStep : ∀ (q : ι) (st : St), ValidSt st → probExpect ((impl q).run st) (fun x => pot x.2) ≤ pot st)
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) (hV : ValidSt st) :
    let fullImpl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl
    (∀ x ∈ support ((simulateQ fullImpl oa).run st), ValidSt x.2) ∧
    probExpect ((simulateQ fullImpl oa).run st) (fun x => pot x.2) ≤ pot st := by
  intro fullImpl
  have hStepAll : ∀ (t : ℕ ⊕ ι) (s : St), ValidSt s →
      (∀ z ∈ support ((fullImpl t).run s), ValidSt z.2) ∧
        OracleComp.ProgramLogic.wp ((fullImpl t).run s) (fun z => pot z.2) ≤ pot s := by
    rintro (uq | gq) s hs
    · have hrun : (fullImpl (Sum.inl uq)).run s =
          ((fun u => (u, s)) <$> (liftM (unifSpec.query uq) : ProbComp (unifSpec.Range uq))) := by
        simp [fullImpl, QueryImpl.liftTarget, StateT.run_monadLift, monadLift_self, map_eq_bind_pure_comp]
      rw [hrun]
      exact ⟨fun z hz => by simp at hz; rcases hz with ⟨_, rfl⟩; exact hs,
        by rw [OracleComp.ProgramLogic.wp_map]; simp [Function.comp_def]⟩
    · have hrun : (fullImpl (Sum.inr gq)).run s = (impl gq).run s := by simp [fullImpl]
      rw [hrun, ← probExpect_eq_wp]; exact ⟨hValid gq s hs, hStep gq s hs⟩
  refine ⟨Computational.Proofs.GameHop.StateSim.AllSupport.simulateQ_run fullImpl ValidSt
      (fun t s hs => (hStepAll t s hs).1) oa st hV, ?_⟩
  rw [probExpect_eq_wp]
  simpa using Computational.Proofs.GameHop.Fel.wp_simulateQ_pot_le fullImpl (fun _ => False)
    (fun _ s => ValidSt s) pot 0 (fun _ _ _ hF => False.elim hF)
    (fun t _ s _ hs => hStepAll t s hs) oa 0
    (Computational.Proofs.GameHop.StateSim.isQueryBoundP_false oa 0) st hV

theorem find?_spkSlotFlatIdx_map_revealed (S : Setup) (key : Nat × Nat) (b0 : Nat)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) :
    (spkBundles.map (fun (idx, b) =>
      if idx == key then (idx, { b with revealed := true }) else (idx, b))).find?
        (fun e => spkSlotFlatIdx S e.1 == b0) =
    (spkBundles.find? (fun e => spkSlotFlatIdx S e.1 == b0)).map
      (fun (idx, b) => if idx == key then (idx, { b with revealed := true }) else (idx, b)) := by
  induction spkBundles with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨idx, b⟩
    simp only [List.map_cons, List.find?_cons,
      show spkSlotFlatIdx S (if idx == key then (idx, { b with revealed := true }) else (idx, b)).1 =
        spkSlotFlatIdx S idx by cond_solve!]
    cases spkSlotFlatIdx S idx == b0
    · exact ih
    · rfl

theorem validSpkBundlesKem_map_revealed (S : Setup) (key : Nat × Nat)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (hV : ValidSpkBundlesKem S spkBundles) :
    ValidSpkBundlesKem S (spkBundles.map (fun (idx, b) =>
      if idx == key then (idx, { b with revealed := true }) else (idx, b))) ∧
    ∀ b1 b2,
      kemPairPotential S (spkBundles.map (fun (idx, b) =>
        if idx == key then (idx, { b with revealed := true }) else (idx, b))) b1 b2 =
      kemPairPotential S spkBundles b1 b2 := by
  let f : (Nat × Nat) × SpkBundleEntry → (Nat × Nat) × SpkBundleEntry :=
    fun (idx, b) => if idx == key then (idx, { b with revealed := true }) else (idx, b)
  change ValidSpkBundlesKem S (spkBundles.map f) ∧
    ∀ b1 b2, kemPairPotential S (spkBundles.map f) b1 b2 = kemPairPotential S spkBundles b1 b2
  have h_fst : (spkBundles.map f).map Prod.fst = spkBundles.map Prod.fst := by
    rw [List.map_map]; exact List.map_congr_left fun ⟨_, _⟩ _ => by dsimp [f]; cond_solve!
  have h_slot : (spkBundles.map f).map (fun e => spkSlotFlatIdx S e.1) =
      spkBundles.map (fun e => spkSlotFlatIdx S e.1) := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map (spkSlotFlatIdx S)) h_fst
  refine ⟨⟨fun x hx => ?_, h_slot ▸ hV.2⟩, fun b1 b2 => ?_⟩
  · rcases List.mem_map.mp (h_fst ▸ List.mem_map_of_mem hx) with ⟨e, he, heq⟩
    exact heq ▸ hV.1 e he
  · unfold kemPairPotential
    rw [find?_spkSlotFlatIdx_map_revealed, find?_spkSlotFlatIdx_map_revealed]
    split_ifs
    · cases spkBundles.find? (fun e => spkSlotFlatIdx S e.1 == b1) with
      | none => rfl
      | some p1 =>
        cases spkBundles.find? (fun e => spkSlotFlatIdx S e.1 == b2) with
        | none => rfl
        | some p2 => dsimp [Option.map, f]; cond_solve!
    · rfl

theorem pqxdhAuthImpl_valid_and_potential_le (useRo checkAuth : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b1 b2 : Nat)
    (q : AuthQuery S) (st : AuthState S) (hV : ValidSpkBundlesKem S st.spkBundles) :
    (∀ x ∈ support ((pqxdhAuthImpl useRo checkAuth S P q).run st),
        ValidSpkBundlesKem S x.2.spkBundles) ∧
    probExpect ((pqxdhAuthImpl useRo checkAuth S P q).run st)
      (fun x => kemPairPotential S x.2.spkBundles b1 b2) ≤
      kemPairPotential S st.spkBundles b1 b2 := by
  suffices h_eq_or_gen :
      PreservesAt AuthState.spkBundles st (pqxdhAuthImpl useRo checkAuth S P q) ∨
      (∃ u j, q = .genSPK u j) by
    rcases h_eq_or_gen with heq | ⟨u, j, rfl⟩
    · exact ⟨fun x hx => (heq x hx) ▸ hV,
        probExpect_const_le_of_support _ _ _ (fun x hx => by rw [heq x hx])⟩
    · unfold pqxdhAuthImpl; dsimp only
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases hFresh : st.spkBundles.any (fun (k, _) => k == (u.val, j.val))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases st.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp [StateT.run_pure, probExpect_pure, hV]
        | some uPair =>
          rcases uPair with ⟨_, uEntry⟩; dsimp only
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind]
          refine ⟨fun x hx => ?_, ?_⟩
          · supp_norm; exact validSpkBundlesKem_cons S u j _ st.spkBundles hV hFresh
          · simp only [probExpect_bind, probExpect_pure]
            apply probExpect_const_le_of_support; intro spkSk _
            apply probExpect_const_le_of_support; intro rSpk _
            exact probExpect_kemPairPotential_cons_le S P hP u j st.spkBundles hV hFresh
              (fun pair rPq => {
                spkSk := spkSk, spkPk := P.x25519Base spkSk,
                spkSig := P.sigSign uEntry.secIKAsign (encodeEC (P.x25519Base spkSk)) rSpk,
                pqspkSk := pair.2, pqspkPk := pair.1,
                pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pair.1) rPq })
              (fun _ _ => rfl) b1 b2
      · simp [StateT.run_pure, probExpect_pure, hV]
  have hSend : ∀ sid u bundle m0 m1,
      PreservesAt AuthState.spkBundles st (runAuthSend useRo S P sid u bundle m0 m1) := fun sid u bundle m0 m1 => by
    unfold runAuthSend; dsimp only; preserves_step_b
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => exact PreservesAt.pure _ _ _
    | some p =>
      rcases p with ⟨_, uEntry⟩; dsimp only; preserves_step_b
      cases P.kemEncaps bundle.pqspkB _ with
      | none => exact PreservesAt.pure _ _ _
      | some kp =>
        rcases kp with ⟨ss, kemCt⟩; dsimp only; preserves_step_b
        cases P.spqrInitSend _ _ with
        | none => exact PreservesAt.pure _ _ _
        | some sp =>
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only; preserves_step_b
  cases q with
  | genSPK u j => exact Or.inr ⟨u, j, rfl⟩
  | initPrin u => left; unfold pqxdhAuthImpl; dsimp only; preserves_step_b
  | corruptIK u =>
    left; unfold pqxdhAuthImpl; dsimp only; preserves_step_b
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => exact PreservesAt.pure _ _ _
    | some p => rcases p with ⟨_, entry⟩; dsimp only; preserves_step_b
  | genOPK u j o => left; unfold pqxdhAuthImpl; dsimp only; preserves_step_b
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    left; unfold pqxdhAuthImpl; dsimp only; preserves_step_b
    exact hSend _ _ _ _ _
  | recvOPK k j o msg =>
    left; unfold pqxdhAuthImpl; dsimp only; preserves_step_b
    cases st.principals.find? (fun (idx, _) => idx == k.val) with
    | none => exact PreservesAt.pure _ _ _
    | some kp =>
      rcases kp with ⟨_, kEntry⟩; dsimp only
      cases st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => exact PreservesAt.pure _ _ _
      | some bp =>
        rcases bp with ⟨_, bEntry⟩; dsimp only
        cases st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => exact PreservesAt.pure _ _ _
        | some op =>
          rcases op with ⟨_, oEntry⟩; dsimp only; preserves_step_b
          cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
          | none => exact PreservesAt.pure _ _ _
          | some ss =>
            dsimp only; preserves_step_b
            cases P.spqrInitRecv _ msg.pqRatchetMsg with
            | none => exact PreservesAt.pure _ _ _
            | some sp =>
              rcases sp with ⟨_, spqrSalt?⟩; dsimp only
              cases P.aeadDec _ _ msg.aeadCt with
              | none => exact PreservesAt.pure _ _ _
              | some pt =>
                dsimp only
                cases findHonestPrincipal P st.principals msg.hdr.ikAPk with
                | none => dsimp only; preserves_step_b
                | some sp2 => rcases sp2 with ⟨_, senderEntry⟩; dsimp only; preserves_step_b
  | recvNoOPK k j l msg =>
    left; unfold pqxdhAuthImpl; dsimp only; preserves_step_b
    cases st.principals.find? (fun (idx, _) => idx == k.val) with
    | none => exact PreservesAt.pure _ _ _
    | some kp =>
      rcases kp with ⟨_, kEntry⟩; dsimp only
      cases st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => exact PreservesAt.pure _ _ _
      | some bp =>
        rcases bp with ⟨_, bEntry⟩; dsimp only; preserves_step_b
        cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => exact PreservesAt.pure _ _ _
        | some ss =>
          dsimp only; preserves_step_b
          cases P.spqrInitRecv _ msg.pqRatchetMsg with
          | none => exact PreservesAt.pure _ _ _
          | some sp =>
            rcases sp with ⟨_, spqrSalt?⟩; dsimp only
            cases P.aeadDec _ _ msg.aeadCt with
            | none => exact PreservesAt.pure _ _ _
            | some pt =>
              dsimp only
              cases findHonestPrincipal P st.principals msg.hdr.ikAPk with
              | none => dsimp only; preserves_step_b
              | some sp2 => rcases sp2 with ⟨_, senderEntry⟩; dsimp only; preserves_step_b
  | registerKey sk =>
    left; unfold pqxdhAuthImpl; dsimp only; preserves_step_b
    cases registerAdvKey P st.advKeys sk with
    | none => exact PreservesAt.pure _ _ _
    | some p => rcases p with ⟨pk, advKeys'⟩; dsimp only; preserves_step_b
  | roQuery secrets | roRootQuery _ _ | revealDhSecrets =>
    left; unfold pqxdhAuthImpl; dsimp only; preserves_step_b

end SignalPqxdh.Security

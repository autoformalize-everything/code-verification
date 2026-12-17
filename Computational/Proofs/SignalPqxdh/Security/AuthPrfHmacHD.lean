/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacD -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.CollisionsB -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.SigHopA
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# PQXDH authentication: last hybrid of the `PrfHmac` argument

Proves `gProb_last_le`, bounding the all-random hybrid (`defer = (· ≤ N - 1)`, `unifTag`) by
`q_dec / 2^64` via a potential over deferred 64-bit tag guesses, and `aeadMuIntCtxt_zero` when no
forgery queries are made.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp MeasureTheory ENNReal BigOperators

namespace SignalPqxdh.Security

open SignalPqxdh
open RoKem

/-! ## Truncated uniform tag guessing bound -/

@[expose] noncomputable def hdEps : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ 64)⁻¹

theorem hd_mod_eq_of_bytes (x y : ℕ) (h : ∀ i < 8, (x >>> (8 * i)) % 256 = (y >>> (8 * i)) % 256) :
    x % 2 ^ 64 = y % 2 ^ 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hj : j < 64
  · have h1 := congrArg (fun z => Nat.testBit z (j % 8)) (h (j / 8) (by omega))
    simp only [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      at h1
    have e : 8 * (j / 8) + j % 8 = j := by omega
    have h8 : j % 8 < 8 := Nat.mod_lt _ (by omega)
    simp only [e, h8, decide_true, Bool.true_and] at h1
    simp [hj, h1]
  · simp [hj]

theorem hd_lo8_eq (w1 w2 : BitVec 256)
    (h : (word256ToBytes w1).take 8 = (word256ToBytes w2).take 8) :
    w1.toNat % 2 ^ 64 = w2.toNat % 2 ^ 64 := by
  apply hd_mod_eq_of_bytes
  intro i hi
  have h1 := congrArg (fun L => L[i]?) h
  have hi32 : i < 32 := by omega
  simp only [List.getElem?_take, hi, ite_true, word256ToBytes, List.getElem?_ofFn, hi32,
    dite_true, Option.some.injEq] at h1
  have h2 := congrArg UInt8.toNat h1
  simpa [UInt8.toNat_ofNat] using h2

theorem hd_card_take8_le (tg : Bytes) :
    (Finset.univ.filter (fun w : BitVec 256 => (word256ToBytes w).take 8 = tg)).card ≤ 2 ^ 192 := by
  classical
  calc _ ≤ (Finset.univ : Finset (Fin (2 ^ 192))).card := by
        refine Finset.card_le_card_of_injOn
          (fun w : BitVec 256 => (⟨w.toNat / 2 ^ 64,
            Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact w.isLt)⟩ : Fin (2 ^ 192)))
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro a ha b hb hab
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
        have hm := hd_lo8_eq a b (ha.trans hb.symm)
        have hd : a.toNat / 2 ^ 64 = b.toNat / 2 ^ 64 := congrArg Fin.val hab
        apply BitVec.eq_of_toNat_eq
        rw [← Nat.div_add_mod a.toNat (2 ^ 64), ← Nat.div_add_mod b.toNat (2 ^ 64), hd, hm]
    _ = 2 ^ 192 := by simp

theorem hd_tag_bound (tg : Bytes) :
    probExpect sampleBytes32 (fun t => if t.take 8 = tg then 1 else 0) ≤ hdEps := by
  have hrw : probExpect sampleBytes32 (fun t => if t.take 8 = tg then 1 else 0) =
      𝒟[sampleBytes32 >>= fun t => pure (decide (t.take 8 = tg))] {true} := by
    rw [evalDist_bind_true_eq_probExpect]
    congr 1; funext t
    by_cases h : t.take 8 = tg <;> simp [h]
  rw [hrw]
  unfold sampleBytes32
  have hmap : ((word256ToBytes <$> ($ᵗ BitVec 256)) >>= fun t => pure (decide (t.take 8 = tg))) =
      (fun x : BitVec 256 => decide ((word256ToBytes x).take 8 = tg)) <$> ($ᵗ BitVec 256) := by
    simp [map_eq_bind_pure_comp]
  rw [hmap, evalDist_map ($ᵗ BitVec 256) Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton true),
    SampleableType.evalDist_bitVec]
  have hpre : ((fun x : BitVec 256 => decide ((word256ToBytes x).take 8 = tg)) ⁻¹' {true}) =
      {x : BitVec 256 | (word256ToBytes x).take 8 = tg} := by
    ext x; simp
  rw [hpre, ProbabilityTheory.uniformOn_univ_apply_setOf, Fintype.card_bitVec]
  apply ENNReal.div_le_of_le_mul
  have hc := hd_card_take8_le tg
  calc ((Finset.univ.filter (fun w : BitVec 256 => (word256ToBytes w).take 8 = tg)).card : ℝ≥0∞)
      ≤ ((2 ^ 192 : ℕ) : ℝ≥0∞) := by exact_mod_cast hc
    _ = hdEps * ((2 ^ 256 : ℕ) : ℝ≥0∞) := by
      unfold hdEps
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ℝ≥0∞) ^ 256 = 2 ^ 64 * 2 ^ 192 by rw [← pow_add],
        ENNReal.inv_mul_cancel_left (by simp) (by simp)]

/-! ## Expectation helpers and deferred checks -/

@[expose] def hdInd (b : Bool) : ℝ≥0∞ := if b then 1 else 0

theorem hdInd_or_le (a b : Bool) : hdInd (a || b) ≤ hdInd a + hdInd b := by
  cases a <;> cases b <;> simp [hdInd]

theorem hd_probExpect_mono {α : Type} (mx : ProbComp α) (f g : α → ℝ≥0∞)
    (h : ∀ x, f x ≤ g x) : probExpect mx f ≤ probExpect mx g :=
  probExpect_mono_of_support mx f g (fun x _ => h x)

theorem hd_probExpect_add {α : Type} (mx : ProbComp α) (f g : α → ℝ≥0∞) :
    probExpect mx (fun x => f x + g x) = probExpect mx f + probExpect mx g := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  unfold probExpect
  exact lintegral_add_left Measurable.of_discrete _

theorem hd_probExpect_const_add {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) :
    probExpect mx (fun x => c + g x) = c + probExpect mx g := by
  rw [hd_probExpect_add mx (fun _ => c) g, probExpect_const]

@[expose] def hdCnt (pending : List (ℕ × Bytes × Bytes)) (r : ℕ) (x : Bytes) : ℕ :=
  pending.countP (fun e => e.1 == r && e.2.1 == x)

theorem hd_pendingHit_bound (r : ℕ) (x : Bytes) : ∀ pending : List (ℕ × Bytes × Bytes),
    probExpect sampleBytes32 (fun t => hdInd (prfHmacPendingHit pending r x t)) ≤
      (hdCnt pending r x : ℝ≥0∞) * hdEps
  | [] => by simp [prfHmacPendingHit, hdInd, hdCnt]
  | e :: pending => by
    have ih := hd_pendingHit_bound r x pending
    have hhead : probExpect sampleBytes32
        (fun t => if (e.1 == r && e.2.1 == x) = true then
          (if t.take 8 = e.2.2 then 1 else 0) else 0) ≤
        (if (e.1 == r && e.2.1 == x) = true then 1 else 0) * hdEps := by
      by_cases hc : (e.1 == r && e.2.1 == x) = true
      · simp only [hc, ite_true, one_mul]; exact hd_tag_bound e.2.2
      · simp only [hc, Bool.false_eq_true, ite_false, zero_mul]
        exact le_of_eq (probExpect_const _ 0)
    calc _ ≤ probExpect sampleBytes32 (fun t =>
          (if (e.1 == r && e.2.1 == x) = true then (if t.take 8 = e.2.2 then 1 else 0) else 0) +
            hdInd (prfHmacPendingHit pending r x t)) := by
          apply hd_probExpect_mono; intro t
          simp only [prfHmacPendingHit, List.any_cons]
          generalize List.any pending (fun e => e.1 == r && e.2.1 == x && e.2.2 == t.take 8) = c
          have hb : (e.2.2 == t.take 8) = decide (t.take 8 = e.2.2) := by
            by_cases h : t.take 8 = e.2.2
            · rw [h]; simp
            · have h' : ¬ e.2.2 = t.take 8 := fun h'' => h h''.symm
              simp [h, h']
          rw [hb]
          generalize (e.1 == r && e.2.1 == x) = a
          by_cases h2 : t.take 8 = e.2.2 <;> cases a <;> cases c <;> simp [hdInd, h2]
      _ = _ := hd_probExpect_add _ _ _
      _ ≤ (if (e.1 == r && e.2.1 == x) = true then 1 else 0) * hdEps +
            (hdCnt pending r x : ℝ≥0∞) * hdEps := add_le_add hhead ih
      _ = _ := by
          simp only [hdCnt, List.countP_cons]
          push_cast
          split_ifs <;> simp [add_mul, add_comm]

theorem hd_sum_ind_le_one (e : ℕ × Bytes × Bytes) : ∀ pts : List (ℕ × Bytes), pts.Nodup →
    (pts.map (fun p => if (e.1 == p.1 && e.2.1 == p.2) = true then 1 else 0)).sum ≤ 1
  | [], _ => by simp
  | p :: pts, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := hd_sum_ind_le_one e pts hnd.2
    simp only [List.map_cons, List.sum_cons]
    by_cases hp : (e.1 == p.1 && e.2.1 == p.2) = true
    · have hz : (pts.map (fun p => if (e.1 == p.1 && e.2.1 == p.2) = true then 1 else 0)).sum
          = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hy
        have hne : ¬ (e.1 == p'.1 && e.2.1 == p'.2) = true := by
          intro h'
          apply hnd.1
          simp only [Bool.and_eq_true, beq_iff_eq] at hp h'
          have : p = p' := Prod.ext (hp.1.symm.trans h'.1) (hp.2.symm.trans h'.2)
          exact this ▸ hp'
        simp only [hne, Bool.false_eq_true, ite_false]
      rw [ite_eq_left hp, hz]
    · rw [ite_eq_right hp]; omega

theorem hd_cnt_sum_le (pts : List (ℕ × Bytes)) (hnd : pts.Nodup) :
    ∀ pending : List (ℕ × Bytes × Bytes),
      (pts.map (fun p => hdCnt pending p.1 p.2)).sum ≤ pending.length
  | [] => by simp [hdCnt]
  | e :: pending => by
    have ih := hd_cnt_sum_le pts hnd pending
    have h1 := hd_sum_ind_le_one e pts hnd
    simp only [hdCnt, List.countP_cons, List.sum_map_add, List.length_cons] at ih h1 ⊢
    omega

@[expose] def hdFin (pending : List (ℕ × Bytes × Bytes)) : List (ℕ × Bytes) → ProbComp Bool
  | [] => pure false
  | (r, x) :: pts => do
    let t ← sampleBytes32
    let rest ← hdFin pending pts
    pure (prfHmacPendingHit pending r x t || rest)

theorem hd_fin_bound (pending : List (ℕ × Bytes × Bytes)) : ∀ pts : List (ℕ × Bytes),
    probExpect (hdFin pending pts) hdInd ≤
      ((pts.map (fun p => hdCnt pending p.1 p.2)).sum : ℝ≥0∞) * hdEps
  | [] => by simp [hdFin, hdInd]
  | (r, x) :: pts => by
    simp only [hdFin, probExpect_bind, probExpect_pure]
    calc _ ≤ probExpect sampleBytes32 (fun t =>
          hdInd (prfHmacPendingHit pending r x t) + probExpect (hdFin pending pts) hdInd) := by
          apply hd_probExpect_mono; intro t
          calc _ ≤ probExpect (hdFin pending pts)
                (fun rest => hdInd (prfHmacPendingHit pending r x t) + hdInd rest) :=
                hd_probExpect_mono _ _ _ (fun rest => hdInd_or_le _ _)
            _ = _ := hd_probExpect_const_add _ _ _
      _ = _ := hd_probExpect_add _ _ _
      _ ≤ (hdCnt pending r x : ℝ≥0∞) * hdEps +
            ((pts.map (fun p => hdCnt pending p.1 p.2)).sum : ℝ≥0∞) * hdEps := by
          rw [probExpect_const]
          exact add_le_add (hd_pendingHit_bound r x pending) (hd_fin_bound pending pts)
      _ = _ := by simp only [List.map_cons, List.sum_cons]; push_cast; ring

/-! ## Potential argument -/

/-- Invariant: the key count plus the remaining budgets is at most `N`, and all ranks are `< N`. -/
@[expose] def hdInv (N E D : ℕ) (st : PrfHmacMuState) : Prop :=
  st.keys.length + E + D ≤ N ∧ ∀ e ∈ st.keys, e.2.1 < N

/-! ## Zero forgery budget -/

theorem hd_win_false
    (impl : QueryImpl (PrimBaseSpec + aeadMuIntSpec) (StateT AeadMuIntState ProbComp))
    (hstep : ∀ q, ¬ isMuForgeQuery q → ∀ s : AeadMuIntState, s.2.2 = false →
      ∀ z ∈ support ((impl q).run s), z.2.2.2 = false)
    {α : Type} (mx : OracleComp (PrimBaseSpec + aeadMuIntSpec) α)
    (hD : IsQueryBoundP mx isMuForgeQuery 0) (s : AeadMuIntState) (hs : s.2.2 = false) :
    ∀ z ∈ support ((simulateQ impl mx).run s), z.2.2.2 = false := by
  induction mx using OracleComp.inductionOn generalizing s with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hs
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hD
    have hq : ¬ isMuForgeQuery q := by
      rcases hD.1 with h | h
      · exact h
      · exact absurd h (Nat.lt_irrefl 0)
    have hD2 : ∀ u, IsQueryBoundP (mx u) isMuForgeQuery 0 := by
      intro u; have := hD.2 u; simpa [hq] using this
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    exact ih p.1 (hD2 p.1) p.2 (hstep q hq s hs p hp) z hz

theorem hd_key_w (i : ℕ) (s : AeadMuIntState) (z : MessageKeys × AeadMuIntState)
    (hz : z ∈ support ((aeadMuIntKey i).run s)) : z.2.2.2 = s.2.2 := by
  obtain ⟨keys, chal, w⟩ := s
  unfold aeadMuIntKey at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  cases h : keys.lookup i with
  | some mk =>
    simp only [h, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl
  | none =>
    simp [h, StateT.run_bind, StateT.run_set] at hz
    obtain ⟨a, _, rfl⟩ := hz
    rfl

theorem aeadMuIntCtxt_zero (P : Primitives) (B : AeadMuIntCtxtAdv) (hB : B.Bounded)
    (h0 : B.q_enc + B.q_dec = 0) : AeadMuIntCtxt P B ≤ 0 := by
  have hD : IsQueryBoundP B.run isMuForgeQuery 0 := by
    have := hB.2.1; rwa [show B.q_dec = 0 by omega] at this
  unfold AeadMuIntCtxt aeadMuIntCtxtExp
  simp only
  rw [show ∀ (mx : ProbComp (Unit × AeadMuIntState)),
      (mx >>= fun a => match a with | (_, (_, _, w)) => pure w) = mx >>= fun a => pure a.2.2.2
      from fun mx => by congr 1, evalDist_bind_true_eq_probExpect]
  rw [probExpect_eq_zero_of_support]
  · simp
  intro z hz
  rw [hd_win_false _ ?_ B.run hD _ rfl z hz]
  · simp
  intro q hq s hs z hz
  rcases q with pq | mq
  · simp [QueryImpl.liftTarget] at hz
    obtain ⟨a, _, rfl⟩ := hz
    exact hs
  · rcases mq with ⟨i, ad, pt⟩ | ⟨i, ad, ct⟩
    · obtain ⟨keys, chal, w⟩ := s
      simp only at hs; subst hs
      cases hg : goodFirstMsgAD ad
      · simp [hg, StateT.run_pure] at hz
        subst hz; rfl
      simp only [QueryImpl.add_apply_inr, hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hc : chal.lookup i with
      | some _ =>
        simp only [hc, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; rfl
      | none =>
        simp only [hc, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
        obtain ⟨p, hp, hz⟩ := hz
        have hpw := hd_key_w i _ p hp
        obtain ⟨mk, keys', chal', w'⟩ := p
        simp only at hpw; subst hpw
        simp [StateT.run_get, StateT.run_set] at hz
        subst hz; rfl
    · exact absurd trivial hq

end SignalPqxdh.Security

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops0  -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.Hndl.Pqxdh.Hop4Base
import Computational.Proofs.Hndl.Pqxdh.SamplingBase
import VCVio.EvalDist.Monad.Basic

/-!
# Active Creation-Order HNDL Security: Hop 2 (KEM IND-CCA2) & Hop 3 (HKDF-PRF) (`ActiveHops23`)

Untrusted, proof-side only (`std3` axioms only). Establishes the two cryptographic reduction hops
over the active creation-order hybrids defined in `ActiveHops0`:

1. **Per-index hybrid telescope & coupling helper (§1):**
   `boolDist_uniformAvg_telescope_sum` (per-index slack `∑ k, ε k ≤ E`) and
   `boolDist_le_pr_of_eq_on_good`.
2. **Slot ordering, splitting, & `badAtFirstSlot` δ-correctness bound (§2):**
   Proves `genNormalSlotsLean_order`, `evalDist_genNormalSlots_eq_chalSplit`,
   `evalDist_genNormalSlots_eq_patchRandSs`, and `sum_pr_badAtFirstSlot_le`
   (`∑ s < M_send, Pr[badAtFirstSlot ... s] ≤ M_send * δ` with **zero** `ctColl` assumption).
3. **Hop 2 (`active_hop2_kemCca_bound`, §3):**
   Under `CryptoWellFormedPrimitivesδ P`, `KemDeltaCorrect P δ`, `0 < activeMSpk S b`, and
   `0 < activeMSend S b`, bounds
   `𝒟[H_0].boolDist 𝒟[H_M] ≤ M * KemIndCca P (dslKemCcaAdv ...) + M * δ`.
4. **Hop 3 (`active_hop3_hkdfPrf_bound`, §4):**
   Proves exact `H_M = F_0`, exact `activePrfChalRun ... true =ᵈ F_k`, exact
   `activePrfChalRun ... false =ᵈ F_{k+1}`, and
   `𝒟[F_0].boolDist 𝒟[F_M] ≤ M * HkdfPrf P (dslHkdfPrfAdv ...)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops23

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open MeasureTheory (Measure measure_ne_top)
open OracleComp.ProgramLogic (wp wp_pure wp_bind wp_add wp_mono wp_mono_of_support)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey HandshakeHdr
  KemDeltaCorrect KeyIndAdversary KeyIndQuery KeyIndResponse PreKeyBundleInput Primitives
  QueryBudget SessionId Setup buildSecrets isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery
  isKeyIndSendQuery kemHonestExchangeFails keyIndSpec kyberCtLen kyberPkLen sampleBytes32
  sampleCoins32 sampleDRKey96 sampleKemKeyGen sampleRandom64)
open _root_.SignalPqxdh.Hndl (HkdfPrf HkdfPrfQuery KemIndCca)
open Computational.Proofs.GameHop.Advantage (evalDist_bool_true_eq_wp)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support)
open Computational.Proofs.Hndl.Pqxdh.Hop4Base (evalDistEq_bind_const evalDistEq_bind_bind_swap)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (boolBias_bind_uniformBool_beq_eq_boolDist
  boolDist_uniformAvg_telescope evalDist_bind_true_eq_wp evalDist_pure_true_eq_ite
  evalDist_sampleFin_bind_true length_of_mem_support_sampleBytes32 sampleFin)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (activeMOn activeMSend activeMSpk)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval (ActiveCoreState ActiveKemSlot ActivePrfEntry
  ActiveSpk DhTuple activeAcceptCore activeAllTestedClean activeDispatch activeFindPrfCache
  activeFirstSlot activeFirstSlotBelow activeInitiateCore activeKemChalImpl activeKemChalRun
  activeKemChalStep activePrfChalImpl activePrfChalRun activePrfChalStep dhTupleToPrfQuery
  dhTupleToPrfQuery_buildIkm dhTupleToPrfQuery_inj dslHkdfPrfAdv dslKemCcaAdv
  evalDist_hkdfPrfExp_dslHkdfPrfAdv evalDist_kemIndCcaExp_dslKemCcaAdv genChalSlotsLean
  genNormalSlotsLean genNormalSlotsLean_support)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops0 (activeKemHybridExp activeKemHybridImpl
  activeKemHybridStep activePrfHybridExp activePrfHybridImpl activePrfHybridStep)

/-! ## §1. Per-Index Hybrid Telescope & Good-Event Coupling -/

@[expose] def dummySlot : ActiveKemSlot := ⟨0, [], [], []⟩

private theorem evalDistEq_of_eq {α : Type} {x y : ProbComp α} (h : x = y) : x =ᵈ y := by
  subst h; rfl

private theorem stateT_run_ite {σ α : Type} {m : Type → Type} (c : Prop) [Decidable c]
    (a b : StateT σ m α) (s : σ) :
    (if c then a else b).run s = if c then a.run s else b.run s := by
  split_ifs <;> rfl

private theorem kemKeyGen_pk_len {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk sk : Bytes} (h : (pk, sk) ∈ support (sampleKemKeyGen P)) : pk.length = kyberPkLen := by
  simp only [sampleKemKeyGen, mem_support_bind_iff, mem_support_pure_iff] at h
  rcases h with ⟨seed, _, hEq⟩
  have h1 := congrArg Prod.fst hEq; dsimp only at h1; rw [h1]; exact (hP.kemKeyGen_valid seed).1

private theorem slot_sIdx_lt_of_ord {slots : List ActiveKemSlot} {M_send : Nat}
    (hOrd : slots.map (·.sIdx) = (List.range M_send).reverse) {sl : ActiveKemSlot}
    (hMem : sl ∈ slots) : sl.sIdx < M_send := by
  have hM : sl.sIdx ∈ slots.map (·.sIdx) := List.mem_map_of_mem hMem
  rwa [hOrd, List.mem_reverse, List.mem_range] at hM

private theorem lin_idx_inj {M_send b₁ s₁ b₂ s₂ : Nat}
    (hs₁ : s₁ < M_send) (hs₂ : s₂ < M_send) (hEq : b₁ * M_send + s₁ = b₂ * M_send + s₂) :
    b₁ = b₂ ∧ s₁ = s₂ := by
  have hPos : 0 < M_send := by omega
  have hDiv := congrArg (· / M_send) hEq
  rw [Nat.mul_comm b₁ M_send, Nat.mul_comm b₂ M_send, Nat.mul_add_div hPos, Nat.mul_add_div hPos,
    Nat.div_eq_of_lt hs₁, Nat.div_eq_of_lt hs₂, Nat.add_zero, Nat.add_zero] at hDiv
  exact ⟨hDiv, by subst hDiv; omega⟩

private theorem ite_bind_evalDistEq {α₁ α₂ β : Type} (b : Bool)
    (t₁ e₁ : ProbComp α₁) (t₂ e₂ : ProbComp α₂)
    (k₁ : α₁ → ProbComp β) (k₂ : α₂ → ProbComp β)
    (ht : b = true → (t₁ >>= k₁) =ᵈ (t₂ >>= k₂))
    (hf : b = false → (e₁ >>= k₁) =ᵈ (e₂ >>= k₂)) :
    ((if b = true then t₁ else e₁) >>= k₁) =ᵈ ((if b = true then t₂ else e₂) >>= k₂) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hf rfl
  · simp only [↓reduceIte]; exact ht rfl

private theorem ite_support_cases {α : Type} {b : Bool} {t e : ProbComp α} {p : α}
    (h : p ∈ support (if b = true then t else e))
    {P : Prop} (ht : b = true → p ∈ support t → P) (hf : b = false → p ∈ support e → P) : P := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hf rfl h
  · simp only [↓reduceIte] at h; exact ht rfl h

private theorem liftTarget_add_inl_run {ι : Type} {spec : OracleSpec ι} {σ : Type}
    (implR : QueryImpl spec (StateT σ ProbComp)) (u : Nat) (s : σ) :
    (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + implR) (.inl u)).run s =
      (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => pure (v, s) := by
  simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply]
  rfl

private theorem stateT_run_bind_pure {σ α γ : Type}
    (m : StateT σ ProbComp α) (f : α → γ) (s : σ)
    (k : γ → σ → ProbComp Bool) :
    ((m >>= fun x => pure (f x)).run s >>= fun p => k p.1 p.2) =
      (m.run s >>= fun p => k (f p.1) p.2) := by
  simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]

private theorem drop_unit_stateT {S : Setup}
    (implR1 : QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S) ProbComp))
    (implR2 : QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S × Unit) ProbComp))
    (hStep : ∀ q st, (implR2 q).run (st, ()) =
      (implR1 q).run st >>= fun (r, st') => pure (r, (st', ())))
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (st : ActiveCoreState S)
    (f : Bool × ActiveCoreState S → ProbComp Bool) :
    ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S) ProbComp) + implR1) oa).run st >>= f) =
    ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S × Unit) ProbComp) + implR2) oa).run (st, ()) >>=
      fun p => f (p.1, p.2.1)) := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp [simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, bind_assoc]
      cases q with
      | inl u =>
          rw [liftTarget_add_inl_run, liftTarget_add_inl_run]
          simp only [bind_assoc, pure_bind]
          exact bind_congr fun v => ih v st
      | inr kq =>
          simp only [QueryImpl.add_apply_inr, hStep kq st, bind_assoc, pure_bind]
          exact bind_congr fun (r, st') => ih r st'

private theorem sum_range_sub_telescope (f : ℕ → ℝ) (n : ℕ) :
    f 0 - f n = ∑ i ∈ Finset.range n, (f i - f (i + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      ring

/-- Generalized single-reduction uniform-index hybrid telescope with per-index slack `ε : Fin M → ℝ≥0∞`
summing to at most `E`. -/
theorem boolDist_uniformAvg_telescope_sum (M : ℕ) (H : ℕ → ProbComp Bool)
    (R_true R_false : Fin M → ProbComp Bool) (ε : Fin M → ℝ≥0∞) (E : ℝ≥0∞)
    (hTrue : ∀ k : Fin M, 𝒟[H k.val].boolDist 𝒟[R_true k] ≤ ε k)
    (hFalse : ∀ k : Fin M, 𝒟[R_false k] = 𝒟[H (k.val + 1)])
    (hSum : (∑ k : Fin M, ε k) ≤ E) :
    ∀ [NeZero M],
      𝒟[H 0].boolDist 𝒟[H M] ≤
        (M : ℝ≥0∞) * 𝒟[sampleFin M >>= R_true].boolDist 𝒟[sampleFin M >>= R_false] + E := by
  intro hNe
  by_cases hETop : E = ⊤
  · subst hETop; simp
  have hMpos : 0 < M := NeZero.pos M
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hεNeTop : ∀ k : Fin M, ε k ≠ ⊤ := fun k hk =>
    hETop (top_le_iff.mp (hk ▸ le_trans (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k)) hSum))
  have h_tele : (𝒟[H 0] {true}).toReal - (𝒟[H M] {true}).toReal =
      ∑ k : Fin M, ((𝒟[H k.val] {true}).toReal - (𝒟[H (k.val + 1)] {true}).toReal) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (𝒟[H i] {true}).toReal - (𝒟[H (i + 1)] {true}).toReal)]
    exact sum_range_sub_telescope (fun i => (𝒟[H i] {true}).toReal) M
  have h_avg_t : (𝒟[sampleFin M >>= R_true] {true}).toReal =
      (∑ k : Fin M, (𝒟[R_true k] {true}).toReal) / (M : ℝ) := by
    rw [evalDist_sampleFin_bind_true, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun k _ => measure_ne_top _ _]
  have h_avg_f : (𝒟[sampleFin M >>= R_false] {true}).toReal =
      (∑ k : Fin M, (𝒟[H (k.val + 1)] {true}).toReal) / (M : ℝ) := by
    rw [evalDist_sampleFin_bind_true, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_sum fun k _ => measure_ne_top _ _]
    exact congrArg (· / _) (Finset.sum_congr rfl fun k _ => by rw [hFalse k])
  have hsplit : (𝒟[H 0] {true}).toReal - (𝒟[H M] {true}).toReal =
      (∑ k : Fin M, ((𝒟[H k.val] {true}).toReal - (𝒟[R_true k] {true}).toReal)) +
      (M : ℝ) * ((𝒟[sampleFin M >>= R_true] {true}).toReal - (𝒟[sampleFin M >>= R_false] {true}).toReal) := by
    rw [h_tele, h_avg_t, h_avg_f, ← sub_div, mul_div_cancel₀ _ (ne_of_gt hMreal),
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsum_abs : |∑ k : Fin M, ((𝒟[H k.val] {true}).toReal - (𝒟[R_true k] {true}).toReal)| ≤ E.toReal :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun k : Fin M => (ε k).toReal) fun k _ => by
          have htr := ENNReal.toReal_mono (hεNeTop k) (hTrue k)
          rw [Measure.toReal_boolDist] at htr; exact htr).trans
        (by rw [← ENNReal.toReal_sum fun k _ => hεNeTop k]; exact ENNReal.toReal_mono hETop hSum))
  have hmul_neTop : (M : ℝ≥0∞) * 𝒟[sampleFin M >>= R_true].boolDist 𝒟[sampleFin M >>= R_false] ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) (Measure.boolDist_ne_top _ _)
  rw [← ENNReal.toReal_le_toReal (Measure.boolDist_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨hmul_neTop, hETop⟩),
    Measure.toReal_boolDist, ENNReal.toReal_add hmul_neTop hETop,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, Measure.toReal_boolDist, hsplit]
  have htri := abs_add_le (∑ k : Fin M, ((𝒟[H k.val] {true}).toReal - (𝒟[R_true k] {true}).toReal))
    ((M : ℝ) * ((𝒟[sampleFin M >>= R_true] {true}).toReal - (𝒟[sampleFin M >>= R_false] {true}).toReal))
  rw [abs_mul, abs_of_pos hMreal] at htri; linarith

/-- If `f a` and `g a` have identical distributions whenever `bad a = false` on `support mx`,
then `𝒟[mx >>= f].boolDist 𝒟[mx >>= g] ≤ Pr[bad]`. -/
theorem boolDist_le_pr_of_eq_on_good {α : Type} (mx : ProbComp α) (bad : α → Bool)
    (f g : α → ProbComp Bool)
    (hGood : ∀ a ∈ support mx, bad a = false → 𝒟[f a] = 𝒟[g a]) :
    𝒟[mx >>= f].boolDist 𝒟[mx >>= g] ≤ 𝒟[mx >>= fun a => pure (bad a)] {true} := by
  have hOne : ∀ (p q : α → ProbComp Bool),
      (∀ a ∈ support mx, bad a = false → 𝒟[p a] = 𝒟[q a]) →
      𝒟[mx >>= p] {true} ≤ 𝒟[mx >>= q] {true} + 𝒟[mx >>= fun a => pure (bad a)] {true} := by
    intro p q hEq
    simp only [evalDist_bind_true_eq_wp, ← wp_add]
    refine wp_mono_of_support mx fun a ha => ?_
    cases hb : bad a with
    | false =>
        simp only [evalDist_pure_true_eq_ite, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact le_of_eq (congrArg (fun μ => μ {true}) (hEq a ha hb))
    | true =>
        simp only [evalDist_pure_true_eq_ite, ↓reduceIte]
        exact (MeasureTheory.measure_le_one 𝒟[p a] {true}).trans le_add_self
  exact ENNReal.absDiff_le_iff.mpr ⟨hOne f g hGood, hOne g f fun a ha hb => (hGood a ha hb).symm⟩

private theorem wp_finset_sum {α ι : Type} (mx : ProbComp α) (s : Finset ι)
    (f : ι → α → ℝ≥0∞) :
    wp mx (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, wp mx (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [wp_add, ih]

/-! ## §2. Slot Ordering, Splitting, & `badAtFirstSlot` δ-Correctness Bound -/

theorem genNormalSlotsLean_order {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {M_send : Nat} {pk : Bytes} (hPk : pk.length = kyberPkLen) {slots : List ActiveKemSlot}
    (hs : slots ∈ support (genNormalSlotsLean P M_send pk)) :
    slots.map (·.sIdx) = (List.range M_send).reverse := by
  have hGo : ∀ (k idx : Nat) (acc out : List ActiveKemSlot),
      acc.map (·.sIdx) = (List.range idx).reverse →
      out ∈ support (genNormalSlotsLean.go P pk k idx acc) →
      out.map (·.sIdx) = (List.range (idx + k)).reverse := by
    intro k
    induction k with
    | zero =>
        intro idx acc out hAcc hout
        simp only [genNormalSlotsLean.go, mem_support_pure_iff] at hout
        subst hout; simpa using hAcc
    | succ k ih =>
        intro idx acc out hAcc hout
        simp only [genNormalSlotsLean.go, mem_support_bind_iff] at hout
        rcases hout with ⟨coins, hC, randSs, _, hout⟩
        have hSome := hP.kemEncaps_isSome pk coins hPk (length_of_mem_support_sampleBytes32 hC)
        cases hEnc : P.kemEncaps pk coins with
        | none => simp [hEnc] at hSome
        | some pair =>
            rcases pair with ⟨ss0, ct⟩
            rw [hEnc] at hout
            have hAcc' : (⟨idx, ct, ss0, randSs⟩ :: acc).map (·.sIdx) = (List.range (idx + 1)).reverse := by
              rw [List.map_cons, hAcc, List.range_succ, List.reverse_append]; rfl
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (idx + 1) _ out hAcc' hout
  simpa using hGo M_send 0 [] slots rfl hs

private theorem slot_mem_uniq_sIdx {slots : List ActiveKemSlot}
    (hNd : (slots.map (·.sIdx)).Nodup) {sl₁ sl₂ : ActiveKemSlot}
    (h1 : sl₁ ∈ slots) (h2 : sl₂ ∈ slots) (hIdx : sl₁.sIdx = sl₂.sIdx) : sl₁ = sl₂ := by
  induction slots with
  | nil => exact absurd h1 List.not_mem_nil
  | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at hNd
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact absurd (hIdx ▸ List.mem_map_of_mem h2') hNd.1
      · exact absurd (hIdx.symm ▸ List.mem_map_of_mem h1') hNd.1
      · exact ih hNd.2 h1' h2'

private theorem find?_sIdx_eq_some_of_mem {slots : List ActiveKemSlot}
    (hNd : (slots.map (·.sIdx)).Nodup) {sl : ActiveKemSlot} (hMem : sl ∈ slots) :
    slots.find? (fun x => x.sIdx == sl.sIdx) = some sl := by
  cases hF : slots.find? (fun x => x.sIdx == sl.sIdx) with
  | none =>
      have := (List.find?_eq_none.mp hF) sl hMem
      simp at this
  | some hit =>
      have hEq : hit.sIdx = sl.sIdx := beq_iff_eq.mp (List.find?_some (p := fun (x : ActiveKemSlot) => x.sIdx == sl.sIdx) hF)
      rw [slot_mem_uniq_sIdx hNd (List.mem_of_find?_eq_some hF) hMem hEq]

private theorem slots_ordered_reverse {slots : List ActiveKemSlot} {M_send : Nat}
    (hOrd : slots.map (·.sIdx) = (List.range M_send).reverse) :
    slots.reverse.map (·.sIdx) = List.range M_send := by
  rw [List.map_reverse, hOrd, List.reverse_reverse]

private theorem pairwise_lt_of_map_eq_range {slots : List ActiveKemSlot} {n : Nat}
    (hMap : slots.map (·.sIdx) = List.range n) :
    slots.Pairwise fun a b => a.sIdx < b.sIdx := by
  have hPR : (List.range n).Pairwise (· < ·) := List.pairwise_lt_range
  rw [← hMap] at hPR
  exact List.pairwise_map.mp hPR

private theorem firstSlot_mem_le {slots : List ActiveKemSlot} {M_send : Nat}
    (hOrd : slots.map (·.sIdx) = (List.range M_send).reverse)
    {ct : Bytes} {hit : ActiveKemSlot}
    (hHit : activeFirstSlot slots ct = some hit) :
    hit ∈ slots ∧ hit.ct = ct ∧ ∀ sl ∈ slots, sl.ct = ct → hit.sIdx ≤ sl.sIdx := by
  unfold activeFirstSlot at hHit
  have hMemR := List.mem_of_find?_eq_some hHit
  have hMem : hit ∈ slots := List.mem_reverse.mp hMemR
  have hCt : hit.ct = ct := (beq_iff_eq.mp (List.find?_some (p := fun (sl : ActiveKemSlot) => ct == sl.ct) hHit)).symm
  refine ⟨hMem, hCt, fun sl hsl hSlCt => ?_⟩
  have hPair := pairwise_lt_of_map_eq_range (slots_ordered_reverse hOrd)
  have hSlR : sl ∈ slots.reverse := List.mem_reverse.mpr hsl
  obtain ⟨_, l₁, l₂, hEq, hPre⟩ := List.find?_eq_some_iff_append.mp hHit
  rw [hEq] at hSlR hPair
  rcases List.mem_append.mp hSlR with hIn1 | hIn2
  · have hF := hPre sl hIn1; simp [hSlCt] at hF
  · rcases List.mem_cons.mp hIn2 with rfl | hTail
    · exact le_rfl
    · have hPw := (List.pairwise_append.mp hPair).2.1
      exact Nat.le_of_lt ((List.pairwise_cons.mp hPw).1 sl hTail)

private theorem firstSlot_eq_some_of_minimal {slots : List ActiveKemSlot} {M_send : Nat}
    (hOrd : slots.map (·.sIdx) = (List.range M_send).reverse)
    {slStar : ActiveKemSlot} (hMem : slStar ∈ slots)
    (hNoEarlier : ∀ sl ∈ slots, sl.sIdx < slStar.sIdx → sl.ct ≠ slStar.ct) :
    activeFirstSlot slots slStar.ct = some slStar := by
  have hNd : (slots.map (·.sIdx)).Nodup := by rw [hOrd]; exact List.nodup_reverse.mpr List.nodup_range
  cases hF : activeFirstSlot slots slStar.ct with
  | none =>
      unfold activeFirstSlot at hF
      have := (List.find?_eq_none.mp hF) slStar (List.mem_reverse.mpr hMem)
      simp at this
  | some hit =>
      obtain ⟨hHitMem, hHitCt, hMin⟩ := firstSlot_mem_le hOrd hF
      have hLe : hit.sIdx ≤ slStar.sIdx := hMin slStar hMem rfl
      by_cases hLt : hit.sIdx < slStar.sIdx
      · exact absurd hHitCt (hNoEarlier hit hHitMem hLt)
      · have hEq : hit.sIdx = slStar.sIdx := by omega
        rw [slot_mem_uniq_sIdx hNd hHitMem hMem hEq]

private theorem firstSlotBelow_eq_firstSlot_of_le {M_send bIdx kCutoff : Nat}
    {slots : List ActiveKemSlot} (hAll : ∀ sl ∈ slots, bIdx * M_send + sl.sIdx < kCutoff)
    (ct : Bytes) :
    activeFirstSlotBelow M_send slots bIdx kCutoff ct = activeFirstSlot slots ct := by
  unfold activeFirstSlotBelow activeFirstSlot
  have hGo : ∀ l : List ActiveKemSlot, (∀ sl ∈ l, bIdx * M_send + sl.sIdx < kCutoff) →
      l.find? (fun sl => decide (bIdx * M_send + sl.sIdx < kCutoff) && (ct == sl.ct)) =
      l.find? (fun sl => ct == sl.ct) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
        have hx := hl x List.mem_cons_self
        simp only [List.find?_cons, decide_eq_true hx, Bool.true_and]
        cases ct == x.ct <;> simp [ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
  exact hGo slots.reverse fun sl hsl => hAll sl (List.mem_reverse.mp hsl)

private theorem firstSlotBelow_step_same_or_hit {M_send bStar sStar : Nat}
    {slots : List ActiveKemSlot} (hOrd : slots.map (·.sIdx) = (List.range M_send).reverse)
    {slStar : ActiveKemSlot} (hMem : slStar ∈ slots) (hIdx : slStar.sIdx = sStar) (ct : Bytes) :
    activeFirstSlotBelow M_send slots bStar (bStar * M_send + sStar + 1) ct =
      match activeFirstSlotBelow M_send slots bStar (bStar * M_send + sStar) ct with
      | some hit => some hit
      | none => if ct == slStar.ct then some slStar else none := by
  have hNd : (slots.map (·.sIdx)).Nodup := by rw [hOrd]; exact List.nodup_reverse.mpr List.nodup_range
  have hPair := pairwise_lt_of_map_eq_range (slots_ordered_reverse hOrd)
  have hGo : ∀ l : List ActiveKemSlot,
      l.Pairwise (fun a b => a.sIdx < b.sIdx) →
      (∀ y ∈ l, y.sIdx = sStar → y = slStar) →
      slStar ∈ l →
      l.find? (fun sl => decide (bStar * M_send + sl.sIdx < bStar * M_send + sStar + 1) && (ct == sl.ct)) =
        match l.find? (fun sl => decide (bStar * M_send + sl.sIdx < bStar * M_send + sStar) && (ct == sl.ct)) with
        | some hit => some hit
        | none => if ct == slStar.ct then some slStar else none := by
    intro l
    induction l with
    | nil => intro _ _ hm; exact absurd hm List.not_mem_nil
    | cons x xs ih =>
        intro hPw hUniq hm
        rw [List.pairwise_cons] at hPw
        by_cases hLt : x.sIdx < sStar
        · have h1 : bStar * M_send + x.sIdx < bStar * M_send + sStar := by omega
          have h2 : bStar * M_send + x.sIdx < bStar * M_send + sStar + 1 := by omega
          have hNe : slStar ≠ x := fun h => by subst h; omega
          have hm' : slStar ∈ xs := (List.mem_cons.mp hm).resolve_left hNe
          simp only [List.find?_cons, decide_eq_true h1, decide_eq_true h2, Bool.true_and]
          cases ct == x.ct
          · exact ih hPw.2 (fun y hy => hUniq y (List.mem_cons_of_mem _ hy)) hm'
          · rfl
        · by_cases hEq : x.sIdx = sStar
          · have hX : x = slStar := hUniq x List.mem_cons_self hEq
            subst hX
            have h1 : ¬ (bStar * M_send + x.sIdx < bStar * M_send + sStar) := by omega
            have h2 : bStar * M_send + x.sIdx < bStar * M_send + sStar + 1 := by omega
            have hAllGt : ∀ y ∈ xs, sStar < y.sIdx := fun y hy => by have := hPw.1 y hy; omega
            have hNone1 : xs.find? (fun sl => decide (bStar * M_send + sl.sIdx < bStar * M_send + sStar) && (ct == sl.ct)) = none := by
              rw [List.find?_eq_none]; intro y hy; have := hAllGt y hy; simp [show ¬(bStar * M_send + y.sIdx < bStar * M_send + sStar) by omega]
            have hNone2 : xs.find? (fun sl => decide (bStar * M_send + sl.sIdx < bStar * M_send + sStar + 1) && (ct == sl.ct)) = none := by
              rw [List.find?_eq_none]; intro y hy; have := hAllGt y hy; simp [show ¬(bStar * M_send + y.sIdx < bStar * M_send + sStar + 1) by omega]
            simp only [List.find?_cons, decide_eq_false h1, decide_eq_true h2, Bool.false_and,
              Bool.true_and, hNone1, hNone2]
            cases ct == x.ct <;> rfl
          · have hGt : sStar < x.sIdx := by omega
            rcases List.mem_cons.mp hm with rfl | hm'
            · omega
            · have := hPw.1 slStar hm'; omega
  exact hGo slots.reverse hPair
    (fun y hy hY => slot_mem_uniq_sIdx hNd (List.mem_reverse.mp hy) hMem (hY.trans hIdx.symm))
    (List.mem_reverse.mpr hMem)

private theorem firstSlotBelow_map_eq_of_preserve {M_send bIdx kCutoff : Nat}
    {slots : List ActiveKemSlot} (f : ActiveKemSlot → ActiveKemSlot)
    (hSIdx : ∀ sl ∈ slots, (f sl).sIdx = sl.sIdx)
    (hCt : ∀ sl ∈ slots, (f sl).ct = sl.ct) (ct : Bytes) :
    activeFirstSlotBelow M_send (slots.map f) bIdx kCutoff ct =
      (activeFirstSlotBelow M_send slots bIdx kCutoff ct).map f := by
  unfold activeFirstSlotBelow
  rw [← List.map_reverse]
  have hGo : ∀ l : List ActiveKemSlot,
      (∀ sl ∈ l, (f sl).sIdx = sl.sIdx) → (∀ sl ∈ l, (f sl).ct = sl.ct) →
      (l.map f).find? (fun sl => decide (bIdx * M_send + sl.sIdx < kCutoff) && (ct == sl.ct)) =
        (l.find? (fun sl => decide (bIdx * M_send + sl.sIdx < kCutoff) && (ct == sl.ct))).map f := by
    intro l h1 h2
    induction l with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, List.find?_cons, h1 x List.mem_cons_self, h2 x List.mem_cons_self]
        cases decide (bIdx * M_send + x.sIdx < kCutoff) && (ct == x.ct)
        · exact ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
            (fun y hy => h2 y (List.mem_cons_of_mem _ hy))
        · rfl
  exact hGo slots.reverse (fun sl hsl => hSIdx sl (List.mem_reverse.mp hsl))
    (fun sl hsl => hCt sl (List.mem_reverse.mp hsl))

/-- Replaces slot `sStar`'s `(ss0, randSs)` with `(ssStar, ssStar)` where
`ssStar = if bBit then sl.ss0 else sl.randSs`. -/
@[expose] def patchChalSlots (bBit : Bool) (sStar : Nat) (slots : List ActiveKemSlot) :
    List ActiveKemSlot :=
  slots.map fun sl =>
    if sl.sIdx == sStar then
      let ss := if bBit then sl.ss0 else sl.randSs
      ⟨sl.sIdx, sl.ct, ss, ss⟩
    else sl

/-- Replaces slot `sStar`'s `randSs` with `ssChal`. -/
@[expose] def patchRandSs (sStar : Nat) (ssChal : Bytes) (slots : List ActiveKemSlot) :
    List ActiveKemSlot :=
  slots.map fun sl => if sl.sIdx == sStar then { sl with randSs := ssChal } else sl

private def sampleChalTriple (P : Primitives) (pkStar : Bytes) : ProbComp (Bytes × Bytes × Bytes) := do
  let rStar ← sampleCoins32
  let ss1 ← sampleBytes32
  match P.kemEncaps pkStar rStar with
  | none => pure ([], [], ss1)
  | some (ss0, ctStar) => pure (ctStar, ss0, ss1)

private theorem genChalSlotsLean_go_eq_normal_of_lt {P : Primitives}
    {pkStar ctStar ssStar : Bytes} {sStar : Nat} :
    ∀ (k idx : Nat) (acc : List ActiveKemSlot),
      sStar < idx →
      genChalSlotsLean.go P pkStar ctStar ssStar sStar k idx acc =
        genNormalSlotsLean.go P pkStar k idx acc := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
      intro idx acc hLt
      have hNe : idx ≠ sStar := by omega
      simp only [genChalSlotsLean.go, genNormalSlotsLean.go, hNe, ↓reduceIte]
      refine bind_congr fun coins => bind_congr fun randSs => ?_
      cases P.kemEncaps pkStar coins with
      | none => exact ih (idx + 1) acc (by omega)
      | some p => exact ih (idx + 1) (⟨idx, p.2, p.1, randSs⟩ :: acc) (by omega)

private theorem patch_map_id_of_lt {sStar : Nat} (g : ActiveKemSlot → ActiveKemSlot)
    {acc : List ActiveKemSlot} (hAll : ∀ sl ∈ acc, sl.sIdx < sStar) :
    acc.map (fun sl => if sl.sIdx == sStar then g sl else sl) = acc := by
  induction acc with
  | nil => rfl
  | cons x xs ih =>
      have hNe : (x.sIdx == sStar) = false := beq_false_of_ne (by have := hAll x List.mem_cons_self; omega)
      simp only [List.map_cons, hNe, Bool.false_eq_true, ↓reduceIte]
      exact congrArg _ (ih fun sl hsl => hAll sl (List.mem_cons_of_mem _ hsl))

private theorem genNormalSlotsLean_go_map_comm {P : Primitives} {pk : Bytes} {sStar : Nat}
    (g : ActiveKemSlot → ActiveKemSlot) :
    ∀ (k idx : Nat) (acc : List ActiveKemSlot), sStar < idx →
      (genNormalSlotsLean.go P pk k idx acc >>= fun out =>
        pure (out.map fun sl => if sl.sIdx == sStar then g sl else sl)) =
      genNormalSlotsLean.go P pk k idx (acc.map fun sl => if sl.sIdx == sStar then g sl else sl) := by
  intro k
  induction k with
  | zero => intro _ _ _; simp [genNormalSlotsLean.go]
  | succ k ih =>
      intro idx acc hLt
      simp only [genNormalSlotsLean.go, bind_assoc]
      refine bind_congr fun coins => bind_congr fun randSs => ?_
      cases P.kemEncaps pk coins with
      | none => exact ih (idx + 1) acc (by omega)
      | some p =>
          rcases p with ⟨ss0, ct⟩; dsimp only
          have hNe : (idx == sStar) = false := beq_false_of_ne (by omega)
          have hCons : (⟨idx, ct, ss0, randSs⟩ :: acc).map (fun sl => if sl.sIdx == sStar then g sl else sl) =
              ⟨idx, ct, ss0, randSs⟩ :: acc.map (fun sl => if sl.sIdx == sStar then g sl else sl) := by
            simp only [List.map_cons, hNe, Bool.false_eq_true, ↓reduceIte]
          rw [← hCons]; exact ih (idx + 1) _ (by omega)

private theorem genNormalSlotsLean_go_map_patch {P : Primitives}
    {pkStar : Bytes} (bBit : Bool) (sStar : Nat) :
    ∀ (k idx : Nat) (acc : List ActiveKemSlot) (slStar : ActiveKemSlot),
      sStar < idx → slStar ∈ acc → slStar.sIdx = sStar →
      (∀ sl ∈ acc, sl.sIdx < idx) → (∀ sl ∈ acc, sl.sIdx = sStar → sl = slStar) →
      (genNormalSlotsLean.go P pkStar k idx acc >>= fun slotsN =>
        let sl := (slotsN.find? fun x => x.sIdx == sStar).getD dummySlot
        let ss := if bBit then sl.ss0 else sl.randSs
        pure (sl.ct, ss, patchChalSlots bBit sStar slotsN)) =
      (genNormalSlotsLean.go P pkStar k idx (patchChalSlots bBit sStar acc) >>= fun slotsC =>
        let ss := if bBit then slStar.ss0 else slStar.randSs
        pure (slStar.ct, ss, slotsC)) := by
  intro k
  induction k with
  | zero =>
      intro idx acc slStar _ hMem hIdx _ hUniq
      simp only [genNormalSlotsLean.go, pure_bind]
      have hFind : acc.find? (fun x => x.sIdx == sStar) = some slStar := by
        cases hF : acc.find? (fun x => x.sIdx == sStar) with
        | none => have := (List.find?_eq_none.mp hF) slStar hMem; simp [hIdx] at this
        | some hit =>
            rw [hUniq hit (List.mem_of_find?_eq_some hF)
              (beq_iff_eq.mp (List.find?_some (p := fun (x : ActiveKemSlot) => x.sIdx == sStar) hF))]
      rw [hFind]; rfl
  | succ k ih =>
      intro idx acc slStar hLt hMem hIdx hAll hUniq
      simp only [genNormalSlotsLean.go, bind_assoc]
      refine bind_congr fun coins => bind_congr fun randSs => ?_
      cases P.kemEncaps pkStar coins with
      | none =>
          exact ih (idx + 1) acc slStar (by omega) hMem hIdx
            (fun sl hsl => Nat.lt_succ_of_lt (hAll sl hsl)) hUniq
      | some p =>
          rcases p with ⟨ss0, ct⟩
          have hNe : (idx == sStar) = false := beq_false_of_ne (by omega)
          have hPatchCons : patchChalSlots bBit sStar (⟨idx, ct, ss0, randSs⟩ :: acc) =
              ⟨idx, ct, ss0, randSs⟩ :: patchChalSlots bBit sStar acc := by
            simp only [patchChalSlots, List.map_cons, hNe, Bool.false_eq_true, ↓reduceIte]
          dsimp only; rw [← hPatchCons]
          exact ih (idx + 1) _ slStar (by omega) (List.mem_cons_of_mem _ hMem) hIdx
            (fun sl hsl => (List.mem_cons.mp hsl).elim (fun h => h ▸ Nat.lt_succ_self _)
              fun h => Nat.lt_succ_of_lt (hAll sl h))
            (fun sl hsl hS => (List.mem_cons.mp hsl).elim
              (fun h => by subst h; dsimp only at hS; omega) fun h => hUniq sl h hS)

/-- Exact coupling between `(rStar, ss1, genChalSlotsLean)` and `(genNormalSlotsLean, patchChalSlots)`. -/
theorem evalDist_genNormalSlots_eq_chalSplit {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {M_send sStar : Nat} {pkStar : Bytes}
    (hPk : pkStar.length = kyberPkLen) (hsStar : sStar < M_send) (bBit : Bool) :
    (do
      let rStar ← sampleCoins32
      match P.kemEncaps pkStar rStar with
      | none => pure ([], [], [])
      | some (ss0, ctStar) => do
          let ss1 ← sampleBytes32
          let ssStar := if bBit then ss0 else ss1
          let slotsC ← genChalSlotsLean P M_send pkStar ctStar ssStar sStar
          pure (ctStar, ssStar, slotsC)) =ᵈ
    (do
      let slotsN ← genNormalSlotsLean P M_send pkStar
      let slStar := (slotsN.find? fun (sl : ActiveKemSlot) => sl.sIdx == sStar).getD dummySlot
      let ssStar := if bBit then slStar.ss0 else slStar.randSs
      pure (slStar.ct, ssStar, patchChalSlots bBit sStar slotsN)) := by
  have hGo : ∀ (k idx : Nat) (acc : List ActiveKemSlot),
      idx ≤ sStar → sStar < idx + k → (∀ sl ∈ acc, sl.sIdx < idx) →
      (sampleChalTriple P pkStar >>= fun (ctStar, ss0, ss1) =>
        let ssStar := if bBit then ss0 else ss1
        genChalSlotsLean.go P pkStar ctStar ssStar sStar k idx acc >>= fun slotsC =>
          pure (ctStar, ssStar, slotsC)) =ᵈ
      (genNormalSlotsLean.go P pkStar k idx acc >>= fun slotsN =>
        let slStar := (slotsN.find? fun (sl : ActiveKemSlot) => sl.sIdx == sStar).getD dummySlot
        let ssStar := if bBit then slStar.ss0 else slStar.randSs
        pure (slStar.ct, ssStar, patchChalSlots bBit sStar slotsN)) := by
    intro k
    induction k with
    | zero => intro idx _ h1 h2 _; omega
    | succ k ih =>
        intro idx acc hLe hLt hAll
        by_cases hEq : idx = sStar
        · subst hEq
          unfold sampleChalTriple genNormalSlotsLean.go
          simp only [genChalSlotsLean.go, ↓reduceIte, bind_assoc]
          refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun coins hC => ?_
          have hSome := hP.kemEncaps_isSome pkStar coins hPk (length_of_mem_support_sampleBytes32 hC)
          cases hEnc : P.kemEncaps pkStar coins with
          | none => simp [hEnc] at hSome
          | some pair =>
              rcases pair with ⟨ss0, ctStar⟩
              refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun ss1 _ => ?_
              simp only [pure_bind]
              rw [genChalSlotsLean_go_eq_normal_of_lt k (idx + 1) _ (Nat.lt_succ_self _)]
              have hPatchHead : patchChalSlots bBit idx (⟨idx, ctStar, ss0, ss1⟩ :: acc) =
                  ⟨idx, ctStar, if bBit then ss0 else ss1, if bBit then ss0 else ss1⟩ :: acc := by
                simp only [patchChalSlots, List.map_cons, beq_self_eq_true, ↓reduceIte]
                exact congrArg _ (patch_map_id_of_lt _ hAll)
              have hEqM := genNormalSlotsLean_go_map_patch (P := P) (pkStar := pkStar) bBit idx k (idx + 1)
                (⟨idx, ctStar, ss0, ss1⟩ :: acc) ⟨idx, ctStar, ss0, ss1⟩
                (Nat.lt_succ_self _) List.mem_cons_self rfl
                (fun sl hsl => (List.mem_cons.mp hsl).elim (fun h => h ▸ Nat.lt_succ_self _)
                  fun h => Nat.lt_succ_of_lt (hAll sl h))
                (fun sl hsl hS => (List.mem_cons.mp hsl).elim id
                  fun h => by have := hAll sl h; omega)
              rw [hPatchHead] at hEqM; exact evalDistEq_of_eq hEqM.symm
        · simp only [genChalSlotsLean.go, genNormalSlotsLean.go, hEq, ↓reduceIte, bind_assoc]
          refine (evalDistEq_bind_bind_swap (sampleChalTriple P pkStar) sampleBytes32 _).trans ?_
          refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun coins hC => ?_
          refine (evalDistEq_bind_bind_swap (sampleChalTriple P pkStar) sampleBytes32 _).trans ?_
          refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun randSs _ => ?_
          have hSome := hP.kemEncaps_isSome pkStar coins hPk (length_of_mem_support_sampleBytes32 hC)
          cases hEnc : P.kemEncaps pkStar coins with
          | none => simp [hEnc] at hSome
          | some pair =>
              rcases pair with ⟨ss0, ct⟩
              exact ih (idx + 1) (⟨idx, ct, ss0, randSs⟩ :: acc) (by omega) (by omega)
                (fun sl hsl => (List.mem_cons.mp hsl).elim (fun h => h ▸ Nat.lt_succ_self _)
                  fun h => Nat.lt_succ_of_lt (hAll sl h))
  refine EvalDistEq.trans ?_ (hGo M_send 0 [] (Nat.zero_le _) (by omega) (fun _ h => nomatch h))
  unfold sampleChalTriple; simp only [bind_assoc]
  refine evalDistEq_bind_right_of_mem_support sampleCoins32 fun rStar hR => ?_
  have hSome := hP.kemEncaps_isSome pkStar rStar hPk (length_of_mem_support_sampleBytes32 hR)
  cases hEnc : P.kemEncaps pkStar rStar with
  | none => simp [hEnc] at hSome
  | some pair => rcases pair with ⟨ss0, ctStar⟩; simp only [pure_bind]; rfl

/-- Pulling `ssChal ← sampleBytes32` out of `genNormalSlotsLean` at slot `sStar`. -/
theorem evalDist_genNormalSlots_eq_patchRandSs {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {M_send sStar : Nat} {pk : Bytes}
    (hPk : pk.length = kyberPkLen) (hsStar : sStar < M_send) :
    genNormalSlotsLean P M_send pk =ᵈ
      (do
        let ssChal ← sampleBytes32
        let slots ← genNormalSlotsLean P M_send pk
        pure (patchRandSs sStar ssChal slots)) := by
  have hGo : ∀ (k idx : Nat) (acc : List ActiveKemSlot),
      idx ≤ sStar → sStar < idx + k → (∀ sl ∈ acc, sl.sIdx < idx) →
      genNormalSlotsLean.go P pk k idx acc =ᵈ
        (do
          let ssChal ← sampleBytes32
          let slots ← genNormalSlotsLean.go P pk k idx acc
          pure (patchRandSs sStar ssChal slots)) := by
    intro k
    induction k with
    | zero => intro idx _ h1 h2 _; omega
    | succ k ih =>
        intro idx acc hLe hLt hAll
        by_cases hEq : idx = sStar
        · subst hEq
          simp only [genNormalSlotsLean.go, bind_assoc]
          refine (evalDistEq_bind_bind_swap sampleBytes32 sampleBytes32 _).trans ?_
          refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun ssChal _ =>
            evalDistEq_bind_right_of_mem_support sampleBytes32 fun coins hC => ?_
          have hSome := hP.kemEncaps_isSome pk coins hPk (length_of_mem_support_sampleBytes32 hC)
          cases hEnc : P.kemEncaps pk coins with
          | none => simp [hEnc] at hSome
          | some pair =>
              rcases pair with ⟨ss0, ct⟩
              have hBody : ∀ randSs : Bytes,
                  (genNormalSlotsLean.go P pk k (idx + 1) (⟨idx, ct, ss0, randSs⟩ :: acc) >>=
                    fun slots => pure (patchRandSs idx ssChal slots)) =
                  genNormalSlotsLean.go P pk k (idx + 1) (⟨idx, ct, ss0, ssChal⟩ :: acc) := fun randSs => by
                rw [show (fun slots => pure (patchRandSs idx ssChal slots)) =
                    (fun slots => pure (slots.map fun sl => if sl.sIdx == idx then { sl with randSs := ssChal } else sl)) from rfl,
                  genNormalSlotsLean_go_map_comm _ k (idx + 1) _ (Nat.lt_succ_self _)]
                simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, patch_map_id_of_lt _ hAll]
              simp only [hBody]; exact (evalDistEq_bind_const sampleBytes32 _).symm
        · simp only [genNormalSlotsLean.go, bind_assoc]
          refine EvalDistEq.trans ?_ (evalDistEq_bind_bind_swap sampleBytes32 sampleBytes32 _).symm
          refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun coins hC => ?_
          refine EvalDistEq.trans ?_ (evalDistEq_bind_bind_swap sampleBytes32 sampleBytes32 _).symm
          refine evalDistEq_bind_right_of_mem_support sampleBytes32 fun randSs _ => ?_
          have hSome := hP.kemEncaps_isSome pk coins hPk (length_of_mem_support_sampleBytes32 hC)
          cases hEnc : P.kemEncaps pk coins with
          | none => simp [hEnc] at hSome
          | some pair =>
              rcases pair with ⟨ss0, ct⟩; dsimp only
              exact ih (idx + 1) (⟨idx, ct, ss0, randSs⟩ :: acc) (by omega) (by omega)
                (fun sl hsl => (List.mem_cons.mp hsl).elim (fun h => h ▸ Nat.lt_succ_self _)
                  fun h => Nat.lt_succ_of_lt (hAll sl h))
  exact hGo M_send 0 [] (Nat.zero_le _) (by omega) (fun _ h => nomatch h)

/-- Per-slot decapsulation-failure bad event for Hop 2 (`bBit = true`):
`sStar` is the **earliest** slot with ciphertext `ctStar = sl_{sStar}.ct`, AND some slot in `slots`
with that same ciphertext `ctStar` fails decapsulation under `skStar`.
Because every slot has a unique earliest slot for its ciphertext, summing over `sStar < M_send`
counts each failing slot at most once (yielding `≤ M_send * δ` with **zero** `ctColl` term!). -/
@[expose] def badAtFirstSlot (P : Primitives) (skStar : Bytes) (slots : List ActiveKemSlot)
    (sStar : Nat) : Bool :=
  match slots.find? fun sl => sl.sIdx == sStar with
  | none => false
  | some slStar =>
      !(slots.any fun sl => decide (sl.sIdx < sStar) && (sl.ct == slStar.ct)) &&
      slots.any fun sl => (sl.ct == slStar.ct) && decide (P.kemDecaps skStar sl.ct ≠ some sl.ss0)

private def slotFailsAt (P : Primitives) (skStar : Bytes) (slots : List ActiveKemSlot) (j : Nat) :
    Bool :=
  match slots.find? fun sl => sl.sIdx == j with
  | none => false
  | some sl => decide (P.kemDecaps skStar sl.ct ≠ some sl.ss0)

private theorem sum_badAtFirstSlot_pointwise_le {P : Primitives} {skStar : Bytes}
    {M_send : Nat} {slots : List ActiveKemSlot}
    (hOrd : slots.map (·.sIdx) = (List.range M_send).reverse) :
    (∑ s ∈ Finset.range M_send, if badAtFirstSlot P skStar slots s then (1 : ℝ≥0∞) else 0) ≤
      ∑ j ∈ Finset.range M_send, if slotFailsAt P skStar slots j then (1 : ℝ≥0∞) else 0 := by
  classical
  have hNd : (slots.map (·.sIdx)).Nodup := by rw [hOrd]; exact List.nodup_reverse.mpr List.nodup_range
  let S_bad := (Finset.range M_send).filter fun s => badAtFirstSlot P skStar slots s = true
  let S_fail := (Finset.range M_send).filter fun j => slotFailsAt P skStar slots j = true
  rw [Finset.sum_boole, Finset.sum_boole]; norm_cast
  have hEx : ∀ s ∈ S_bad, ∃ j ∈ S_fail,
      ∃ slJ ∈ slots, slJ.sIdx = j ∧ activeFirstSlot slots slJ.ct = some
        ((slots.find? fun x => x.sIdx == s).getD dummySlot) ∧
      ((slots.find? fun x => x.sIdx == s).getD dummySlot).sIdx = s := by
    intro s hs; simp only [S_bad, Finset.mem_filter, Finset.mem_range] at hs
    have hBad := hs.2; unfold badAtFirstSlot at hBad
    cases hFS : slots.find? fun sl => sl.sIdx == s with
    | none => simp [hFS] at hBad
    | some slStar =>
        simp only [hFS, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.any_eq_true,
          decide_eq_true_eq, beq_iff_eq] at hBad
        obtain ⟨hNoEarly, ⟨slJ, hJMem, hJCt, hJFail⟩⟩ := hBad
        have hStarMem := List.mem_of_find?_eq_some hFS
        have hStarIdx : slStar.sIdx = s :=
          beq_iff_eq.mp (List.find?_some (p := fun (sl : ActiveKemSlot) => sl.sIdx == s) hFS)
        have hFirst : activeFirstSlot slots slStar.ct = some slStar :=
          firstSlot_eq_some_of_minimal hOrd hStarMem fun sl hsl hLt hEq => by
            have := hNoEarly sl hsl; rw [hStarIdx] at hLt; simp [hLt, hEq] at this
        refine ⟨slJ.sIdx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (slot_sIdx_lt_of_ord hOrd hJMem),
          by simp only [slotFailsAt, find?_sIdx_eq_some_of_mem hNd hJMem]; exact decide_eq_true hJFail⟩,
          slJ, hJMem, rfl, by simp only [hJCt, hFirst, Option.getD_some], by simp [hStarIdx]⟩
  let f : Nat → Nat := fun s => if h : s ∈ S_bad then Classical.choose (hEx s h) else 0
  refine Finset.card_le_card_of_injOn f (fun s hs => by
      rw [Finset.mem_coe] at hs ⊢; dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hs)]
      exact (Classical.choose_spec (hEx s hs)).1)
    fun s₁ hs₁ s₂ hs₂ hEq => by
      rw [Finset.mem_coe] at hs₁ hs₂; dsimp only [f] at hEq
      rw [dite_eq_left_of_eq_true (eq_true hs₁), dite_eq_left_of_eq_true (eq_true hs₂)] at hEq
      obtain ⟨_, sl₁, hM₁, hIdx₁, hFirst₁, hS₁⟩ := Classical.choose_spec (hEx s₁ hs₁)
      obtain ⟨_, sl₂, hM₂, hIdx₂, hFirst₂, hS₂⟩ := Classical.choose_spec (hEx s₂ hs₂)
      rw [slot_mem_uniq_sIdx hNd hM₁ hM₂ (hIdx₁.trans (hEq.trans hIdx₂.symm))] at hFirst₁
      rw [← hS₁, ← hS₂, Option.some.inj (hFirst₁.symm.trans hFirst₂)]

/-- Summing `Pr[badAtFirstSlot ... s]` over `s < M_send` is bounded by `M_send * δ`. -/
theorem sum_pr_badAtFirstSlot_le {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ) (M_send : Nat) :
    (∑ s ∈ Finset.range M_send,
      𝒟[do
          let (pkStar, skStar) ← sampleKemKeyGen P
          let slots ← genNormalSlotsLean P M_send pkStar
          pure (badAtFirstSlot P skStar slots s)] {true}) ≤
      (M_send : ℝ≥0∞) * δ := by
  let samplePair : ProbComp (Bytes × Bytes × List ActiveKemSlot) := do
    let (pkStar, skStar) ← sampleKemKeyGen P; let slots ← genNormalSlotsLean P M_send pkStar
    pure (pkStar, skStar, slots)
  have hLhs : ∀ s : Nat, 𝒟[do
      let (pkStar, skStar) ← sampleKemKeyGen P
      let slots ← genNormalSlotsLean P M_send pkStar
      pure (badAtFirstSlot P skStar slots s)] {true} =
      wp samplePair (fun p => if badAtFirstSlot P p.2.1 p.2.2 s then 1 else 0) := fun s => by
    simp only [samplePair, evalDist_bind_true_eq_wp, wp_bind, wp_pure, evalDist_pure_true_eq_ite]
  simp_rw [hLhs]; rw [← wp_finset_sum]
  have hMono :
      wp samplePair (fun p => ∑ s ∈ Finset.range M_send, if badAtFirstSlot P p.2.1 p.2.2 s then 1 else 0) ≤
      wp samplePair (fun p => ∑ j ∈ Finset.range M_send, if slotFailsAt P p.2.1 p.2.2 j then 1 else 0) := by
    refine wp_mono_of_support samplePair fun ⟨pkStar, skStar, slots⟩ hp => ?_
    simp only [samplePair, mem_support_bind_iff, mem_support_pure_iff] at hp
    rcases hp with ⟨⟨pk', sk'⟩, hKp, slots', hSlots, hEq⟩; cases hEq
    exact sum_badAtFirstSlot_pointwise_le (genNormalSlotsLean_order hP (kemKeyGen_pk_len hP hKp) hSlots)
  refine hMono.trans ?_; rw [wp_finset_sum]
  refine (Finset.sum_le_sum fun j hj => ?_).trans (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  rw [Finset.mem_range] at hj
  have hEq1 : wp samplePair (fun p => if slotFailsAt P p.2.1 p.2.2 j then 1 else 0) =
      𝒟[do let seed ← sampleRandom64; let slots ← genNormalSlotsLean P M_send (P.kemKeyGen seed).1
           pure (slotFailsAt P (P.kemKeyGen seed).2 slots j)] {true} := by
    simp only [samplePair, sampleKemKeyGen, evalDist_bind_true_eq_wp, wp_bind, wp_pure, evalDist_pure_true_eq_ite]
  rw [hEq1]
  have hEq2 :
      (do let seed ← sampleRandom64; let slots ← genNormalSlotsLean P M_send (P.kemKeyGen seed).1
          pure (slotFailsAt P (P.kemKeyGen seed).2 slots j)) =ᵈ
      (do let seed ← sampleRandom64; let r ← sampleCoins32; pure (kemHonestExchangeFails P seed r)) := by
    refine EvalDistEq.bind_right sampleRandom64 fun seed => ?_
    have hPkLen := (hP.kemKeyGen_valid seed).1
    have hSplit := (evalDist_genNormalSlots_eq_chalSplit hP hPkLen hj true).symm.bind_left
      (fun (ct, ss0, _) => pure (decide (P.kemDecaps (P.kemKeyGen seed).2 ct ≠ some ss0)))
    refine EvalDistEq.trans ?_ (hSplit.trans ?_)
    · simp only [bind_assoc, pure_bind]
      refine evalDistEq_bind_right_of_mem_support _ fun slots hSlots => ?_
      obtain ⟨_, _, hAll, hNd⟩ := genNormalSlotsLean_support hP hPkLen hSlots
      obtain ⟨sl, hMem, hIdx⟩ := hAll j hj
      have hF : slots.find? (fun x => x.sIdx == j) = some sl := by rw [← hIdx]; exact find?_sIdx_eq_some_of_mem hNd hMem
      simp [slotFailsAt, hF]
    · simp only [bind_assoc]
      refine evalDistEq_bind_right_of_mem_support sampleCoins32 fun r hR => ?_
      have hSome := hP.kemEncaps_isSome (P.kemKeyGen seed).1 r hPkLen (length_of_mem_support_sampleBytes32 hR)
      cases hEnc : P.kemEncaps (P.kemKeyGen seed).1 r with
      | none => simp [hEnc] at hSome
      | some pair =>
          rcases pair with ⟨ss0, ct⟩
          simp only [kemHonestExchangeFails, hEnc, bind_assoc, pure_bind, ↓reduceIte]
          refine (evalDistEq_bind_const sampleBytes32 _).trans ?_
          exact evalDistEq_bind_const (genChalSlotsLean P M_send (P.kemKeyGen seed).1 ct ss0 j)
            (pure (decide (P.kemDecaps (P.kemKeyGen seed).2 ct ≠ some ss0)))
  rw [hEq2.evalDist_eq]; exact hδ

/-! ## §3. Shared `activeDispatch` Relational Congruence, `bStar` Pull-Out, & Hop 2 (`KemIndCca`) -/

/-- State relation preserving all fields of `ActiveCoreState S` except `spkBundles` (related
entrywise by `RelSpk`) and `(prfCache, σ)` (related by `RelCache`). -/
private structure CoreRel {S : Setup} {σ₁ σ₂ : Type}
    (RelSpk : ActiveSpk → ActiveSpk → Prop)
    (RelCache : List ActivePrfEntry → σ₁ → List ActivePrfEntry → σ₂ → Prop)
    (st₁ : ActiveCoreState S) (s₁ : σ₁) (st₂ : ActiveCoreState S) (s₂ : σ₂) : Prop where
  principals : st₁.principals = st₂.principals
  opkEntries : st₁.opkEntries = st₂.opkEntries
  advKeysP8 : st₁.advKeysP8 = st₂.advKeysP8
  sessions : st₁.sessions = st₂.sessions
  respSessions : st₁.respSessions = st₂.respSessions
  usedRecvOPK : st₁.usedRecvOPK = st₂.usedRecvOPK
  usedRecvNoOPK : st₁.usedRecvNoOPK = st₂.usedRecvNoOPK
  seenTriples : st₁.seenTriples = st₂.seenTriples
  secb : st₁.secb = st₂.secb
  spkCnt : st₁.spkCnt = st₂.spkCnt
  sendCnt : st₁.sendCnt = st₂.sendCnt
  recvCnt : st₁.recvCnt = st₂.recvCnt
  cache : RelCache st₁.prfCache s₁ st₂.prfCache s₂
  spkBundles : List.Forall₂ (fun p₁ p₂ => p₁.1 = p₂.1 ∧ RelSpk p₁.2 p₂.2) st₁.spkBundles st₂.spkBundles

local macro "core_rel " h:ident : tactic =>
  `(tactic| (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    try first | rfl | exact ($h).principals | exact ($h).opkEntries | exact ($h).advKeysP8
              | exact ($h).sessions | exact ($h).respSessions | exact ($h).usedRecvOPK
              | exact ($h).usedRecvNoOPK | exact ($h).seenTriples | exact ($h).secb
              | exact ($h).spkCnt | exact ($h).sendCnt | exact ($h).recvCnt
              | exact ($h).cache | exact ($h).spkBundles))

private abbrev SpkMetaAgree (RelSpk : ActiveSpk → ActiveSpk → Prop) : Prop :=
  ∀ a b, RelSpk a b →
    a.bIdx = b.bIdx ∧ a.spkSk = b.spkSk ∧ a.spkPk = b.spkPk ∧ a.spkPkP8 = b.spkPkP8 ∧
    a.pqPk = b.pqPk ∧ a.revealed = b.revealed

private theorem spkRel_meta_agree {RelSpk : ActiveSpk → ActiveSpk → Prop}
    (hMeta : SpkMetaAgree RelSpk) {l₁ l₂ : List ((Nat × Nat) × ActiveSpk)}
    (hF : List.Forall₂ (fun p₁ p₂ => p₁.1 = p₂.1 ∧ RelSpk p₁.2 p₂.2) l₁ l₂) :
    (∀ f : (Nat × Nat) → ActiveSpk → Bool, (∀ k a b, RelSpk a b → f k a = f k b) →
      l₁.any (fun p => f p.1 p.2) = l₂.any (fun p => f p.1 p.2)) ∧
    (∀ f : (Nat × Nat) → ActiveSpk → Bool, (∀ k a b, RelSpk a b → f k a = f k b) →
      Option.Rel (fun p₁ p₂ => p₁.1 = p₂.1 ∧ RelSpk p₁.2 p₂.2)
        (l₁.find? fun p => f p.1 p.2) (l₂.find? fun p => f p.1 p.2)) ∧
    (l₁.map fun p => p.2.spkSk) = (l₂.map fun p => p.2.spkSk) := by
  induction hF with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => Option.Rel.none, rfl⟩
  | cons hHd _ ih =>
      rcases hHd with ⟨hK, hR⟩; obtain ⟨hA, hFind, hMap⟩ := ih
      refine ⟨fun f hf => by simp only [List.any_cons, hK, hf _ _ _ hR, hA f hf], fun f hf => ?_,
        by simp only [List.map_cons, (hMeta _ _ hR).2.1, hMap]⟩
      simp only [List.find?_cons, hK, hf _ _ _ hR]
      cases f _ _
      · exact hFind f hf
      · exact Option.Rel.some ⟨hK, hR⟩

private theorem coreRel_allTestedClean {S : Setup} {σ₁ σ₂ : Type}
    {RelSpk : ActiveSpk → ActiveSpk → Prop}
    {RelCache : List ActivePrfEntry → σ₁ → List ActivePrfEntry → σ₂ → Prop}
    (hMeta : SpkMetaAgree RelSpk)
    {st₁ st₂ : ActiveCoreState S} {s₁ : σ₁} {s₂ : σ₂}
    (hRel : CoreRel RelSpk RelCache st₁ s₁ st₂ s₂) (hybridCheck : Bool) :
    activeAllTestedClean hybridCheck st₁ = activeAllTestedClean hybridCheck st₂ := by
  obtain ⟨hAny, _, _⟩ := spkRel_meta_agree hMeta hRel.spkBundles
  have hRev : ∀ pk, ActiveEval.activeIsSpkRevealed st₁.spkBundles pk =
      ActiveEval.activeIsSpkRevealed st₂.spkBundles pk := fun pk =>
    hAny (fun _ b => b.revealed && pk == b.spkPkP8) fun _ a b hab => by
      rw [(hMeta a b hab).2.2.2.1, (hMeta a b hab).2.2.2.2.2]
  simp only [activeAllTestedClean, ActiveEval.activeAllTestedCleanMode,
    hRel.principals, hRel.sessions, hRel.respSessions, hRev]

private abbrev GenPlug (S : Setup) (σ : Type) :=
  ActiveCoreState S → StateT σ ProbComp (Bytes × Bytes × List ActiveKemSlot)
private abbrev InitPlug (S : Setup) (σ : Type) :=
  ActiveCoreState S → PreKeyBundleInput → Bytes → Bytes → Bytes → Option Bytes →
    StateT σ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry))
private abbrev DecPlug (S : Setup) (σ : Type) :=
  ActiveCoreState S → ActiveSpk → HandshakeHdr → Bytes → Bytes → Bytes →
    Option Bytes → StateT σ ProbComp (Option DRKey × List ActivePrfEntry)

private abbrev GenStepRel {S : Setup} {σ₁ σ₂ α : Type}
    (RelSpk : ActiveSpk → ActiveSpk → Prop)
    (RelCache : List ActivePrfEntry → σ₁ → List ActivePrfEntry → σ₂ → Prop)
    (gen₁ : GenPlug S σ₁) (gen₂ : GenPlug S σ₂)
    (st₁ st₂ : ActiveCoreState S) (s₁ : σ₁) (s₂ : σ₂) : Prop :=
  ∀ (k₁ : (Bytes × Bytes × List ActiveKemSlot) → σ₁ → ProbComp α)
    (k₂ : (Bytes × Bytes × List ActiveKemSlot) → σ₂ → ProbComp α),
  (∀ pqPk pqSk₁ pqSk₂ sl₁ sl₂ s₁' s₂',
    (∀ spkSk spkPk spkP8,
      RelSpk ⟨st₁.spkCnt, spkSk, spkPk, spkP8, pqSk₁, pqPk, false, sl₁⟩
             ⟨st₂.spkCnt, spkSk, spkPk, spkP8, pqSk₂, pqPk, false, sl₂⟩) →
    RelCache st₁.prfCache s₁' st₂.prfCache s₂' →
    k₁ (pqPk, pqSk₁, sl₁) s₁' =ᵈ k₂ (pqPk, pqSk₂, sl₂) s₂') →
  ((gen₁ st₁).run s₁ >>= fun p => k₁ p.1 p.2) =ᵈ ((gen₂ st₂).run s₂ >>= fun p => k₂ p.1 p.2)

private abbrev InitStepRel {S : Setup} {σ₁ σ₂ α : Type}
    (RelCache : List ActivePrfEntry → σ₁ → List ActivePrfEntry → σ₂ → Prop)
    (init₁ : InitPlug S σ₁) (init₂ : InitPlug S σ₂)
    (st₁ st₂ : ActiveCoreState S) (s₁ : σ₁) (s₂ : σ₂) : Prop :=
  ∀ bu dh1 dh2 dh3 dh4?
    (k₁ : Option (Bytes × DRKey × List ActivePrfEntry) → σ₁ → ProbComp α)
    (k₂ : Option (Bytes × DRKey × List ActivePrfEntry) → σ₂ → ProbComp α),
  dh1.length = 32 → dh2.length = 32 → dh3.length = 32 →
  (∀ d, dh4? = some d → d.length = 32) →
  (∀ res₁ res₂ s₁' s₂',
    ((res₁ = none ∧ res₂ = none ∧ RelCache st₁.prfCache s₁' st₂.prfCache s₂') ∨
     (∃ ct dk c₁' c₂', res₁ = some (ct, dk, c₁') ∧ res₂ = some (ct, dk, c₂') ∧ RelCache c₁' s₁' c₂' s₂')) →
    k₁ res₁ s₁' =ᵈ k₂ res₂ s₂') →
  ((init₁ st₁ bu dh1 dh2 dh3 dh4?).run s₁ >>= fun p => k₁ p.1 p.2) =ᵈ
  ((init₂ st₂ bu dh1 dh2 dh3 dh4?).run s₂ >>= fun p => k₂ p.1 p.2)

private abbrev DecStepRel {S : Setup} {σ₁ σ₂ α : Type}
    (RelSpk : ActiveSpk → ActiveSpk → Prop)
    (RelCache : List ActivePrfEntry → σ₁ → List ActivePrfEntry → σ₂ → Prop)
    (dec₁ : DecPlug S σ₁) (dec₂ : DecPlug S σ₂)
    (st₁ st₂ : ActiveCoreState S) (s₁ : σ₁) (s₂ : σ₂) : Prop :=
  ∀ b₁ b₂ hdr dh1 dh2 dh3 dh4?
    (k₁ : (Option DRKey × List ActivePrfEntry) → σ₁ → ProbComp α)
    (k₂ : (Option DRKey × List ActivePrfEntry) → σ₂ → ProbComp α),
  RelSpk b₁ b₂ → hdr.kemCt.length = kyberCtLen →
  dh1.length = 32 → dh2.length = 32 → dh3.length = 32 →
  (∀ d, dh4? = some d → d.length = 32) →
  (∀ dk? c₁' c₂' s₁' s₂', RelCache c₁' s₁' c₂' s₂' → k₁ (dk?, c₁') s₁' =ᵈ k₂ (dk?, c₂') s₂') →
  ((dec₁ st₁ b₁ hdr dh1 dh2 dh3 dh4?).run s₁ >>= fun p => k₁ p.1 p.2) =ᵈ
  ((dec₂ st₂ b₂ hdr dh1 dh2 dh3 dh4?).run s₂ >>= fun p => k₂ p.1 p.2)

private def activeDispatchImpl {S : Setup} {σ : Type} (P : Primitives) (roMode allowRevealDh : Bool)
    (gen : GenPlug S σ) (init : InitPlug S σ) (dec : DecPlug S σ) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (ActiveCoreState S × σ) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S × σ) ProbComp) +
    (fun q => StateT.mk fun (st, s) => do
      let ((r, st'), s') ← (activeDispatch P roMode allowRevealDh gen init dec q st).run s
      pure (r, (st', s')) : QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S × σ) ProbComp))

private def activeDispatchAtGen {S : Setup} {σ : Type} (P : Primitives) (roMode allowRevealDh : Bool)
    (bStar : Nat) (genOther gAt : ProbComp (Bytes × Bytes × List ActiveKemSlot))
    (init : InitPlug S σ) (dec : DecPlug S σ) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (ActiveCoreState S × σ) ProbComp) :=
  activeDispatchImpl P roMode allowRevealDh
    (fun stx => StateT.lift (if stx.spkCnt == bStar then gAt else genOther)) init dec

private theorem activeInit_coreRel_eq {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {σ₁ σ₂ α : Type}
    {RelSpk : ActiveSpk → ActiveSpk → Prop}
    {RelCache : List ActivePrfEntry → σ₁ → List ActivePrfEntry → σ₂ → Prop}
    (hMeta : SpkMetaAgree RelSpk) {init₁ : InitPlug S σ₁} {init₂ : InitPlug S σ₂}
    (cont₁ : KeyIndResponse → ActiveCoreState S → σ₁ → ProbComp α)
    (cont₂ : KeyIndResponse → ActiveCoreState S → σ₂ → ProbComp α)
    (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput)
    (st₁ st₂ : ActiveCoreState S) (s₁ : σ₁) (s₂ : σ₂)
    (hRel : CoreRel RelSpk RelCache st₁ s₁ st₂ s₂)
    (hInitStep : InitStepRel (α := α) RelCache init₁ init₂ st₁ st₂ s₁ s₂)
    (hCont : ∀ resp st₁' s₁' st₂' s₂',
      CoreRel RelSpk RelCache st₁' s₁' st₂' s₂' →
      cont₁ resp st₁' s₁' =ᵈ cont₂ resp st₂' s₂') :
    ((activeInitiateCore P isOpk sid u bu init₁ st₁).run s₁ >>= fun p => cont₁ p.1.1 p.1.2 p.2) =ᵈ
    ((activeInitiateCore P isOpk sid u bu init₂ st₂).run s₂ >>= fun p => cont₂ p.1.1 p.1.2 p.2) := by
  obtain ⟨hAny, _, _⟩ := spkRel_meta_agree hMeta hRel.spkBundles
  have hKosk : ActiveEval.activeKoskBundleOk st₂.principals st₁.spkBundles st₁.opkEntries st₁.advKeysP8
      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) =
      ActiveEval.activeKoskBundleOk st₂.principals st₂.spkBundles st₂.opkEntries st₂.advKeysP8
      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) := by
    simp only [ActiveEval.activeKoskBundleOk, hRel.opkEntries, hRel.advKeysP8,
      hAny (fun _ b => P.pow8 bu.spkB == b.spkPkP8) fun _ a b hab => by rw [(hMeta a b hab).2.2.2.1]]
  have hProv : ActiveEval.activeCheckBundleProv st₂.principals st₁.spkBundles st₁.opkEntries
      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB =
      ActiveEval.activeCheckBundleProv st₂.principals st₂.spkBundles st₂.opkEntries
      (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB := by
    simp only [ActiveEval.activeCheckBundleProv, hRel.opkEntries]
    cases ActiveEval.activeFindHonestPrin st₂.principals (P.pow8 bu.ikB) with
    | none => rfl
    | some hit =>
        rcases hit with ⟨kP, _⟩; dsimp only
        rw [hAny (fun p b => p.1 == kP && P.pow8 bu.spkB == b.spkPkP8) fun _ a b hab => by rw [(hMeta a b hab).2.2.2.1],
          hAny (fun p b => p.1 == kP && bu.pqspkB == b.pqPk) fun _ a b hab => by rw [(hMeta a b hab).2.2.2.2.1]]
  unfold activeInitiateCore; simp only [hRel.sessions, hRel.principals, stateT_run_ite]
  refine ite_bind_evalDistEq _ _ _ _ _ _ _ (fun _ => by simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel) fun _ => ?_
  cases st₂.principals.find? fun p => p.1 == u.val with
  | none => simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel
  | some uPair =>
      rcases uPair with ⟨uIdx, uEntry⟩; dsimp only; simp only [hKosk, stateT_run_ite]
      refine ite_bind_evalDistEq _ _ _ _ _ _ _ (fun _ => by simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel) fun _ => ?_
      refine ite_bind_evalDistEq _ _ _ _ _ _ _ (fun _ => by simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel) fun _ => ?_
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine EvalDistEq.bind_right sampleBytes32 fun ekASk => ?_
      have hD4Len : ∀ d, (bu.opkB?.map fun (x : UInt32 × Bytes) => P.x25519 ekASk x.2) = some d → d.length = 32 := by
        intro d hd; cases hO : bu.opkB? with
        | none => simp [hO] at hd
        | some p => simp only [hO, Option.map_some, Option.some.injEq] at hd; rw [← hd]; exact hP.x25519_len _ _
      have hInitStep' : ∀ (k₁ : Option (Bytes × DRKey × List ActivePrfEntry) × σ₁ → ProbComp α)
          (k₂ : Option (Bytes × DRKey × List ActivePrfEntry) × σ₂ → ProbComp α),
          (∀ res₁ res₂ s₁' s₂',
            ((res₁ = none ∧ res₂ = none ∧ RelCache st₁.prfCache s₁' st₂.prfCache s₂') ∨
             (∃ ct dk c₁' c₂', res₁ = some (ct, dk, c₁') ∧ res₂ = some (ct, dk, c₂') ∧ RelCache c₁' s₁' c₂' s₂')) →
            k₁ (res₁, s₁') =ᵈ k₂ (res₂, s₂')) →
          ((init₁ st₁ bu (P.x25519 uEntry.secIKA0 bu.spkB) (P.x25519 ekASk bu.ikB)
              (P.x25519 ekASk bu.spkB) (bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk)).run s₁ >>= k₁) =ᵈ
          ((init₂ st₂ bu (P.x25519 uEntry.secIKA0 bu.spkB) (P.x25519 ekASk bu.ikB)
              (P.x25519 ekASk bu.spkB) (bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk)).run s₂ >>= k₂) :=
        fun k₁ k₂ hk => hInitStep bu _ _ _ _ (fun r s => k₁ (r, s)) (fun r s => k₂ (r, s))
          (hP.x25519_len _ _) (hP.x25519_len _ _) (hP.x25519_len _ _) hD4Len hk
      refine hInitStep' _ _ fun res₁ res₂ s₁' s₂' hRes => ?_
      rcases hRes with ⟨rfl, rfl, hC'⟩ | ⟨ct, dk, c₁', c₂', rfl, rfl, hC'⟩
      · simp only [StateT.run_pure, pure_bind]
        exact hCont .noneResp st₁ s₁' st₂ s₂' (by core_rel hRel; exact hC')
      · simp only [hRel.respSessions, hProv, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        refine EvalDistEq.bind_right _ fun drKeyRand => ?_
        cases ActiveEval.activeFindHonestPrin st₂.principals (P.pow8 bu.ikB) <;>
          (simp only [StateT.run_pure, pure_bind]; exact hCont _ _ s₁' _ s₂' (by core_rel hRel; exact congrArg (· + 1) hRel.sendCnt; exact hC'))

private theorem activeAccept_coreRel_eq {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {σ₁ σ₂ α : Type}
    {RelSpk : ActiveSpk → ActiveSpk → Prop}
    {RelCache : List ActivePrfEntry → σ₁ → List ActivePrfEntry → σ₂ → Prop}
    (hMeta : SpkMetaAgree RelSpk) {dec₁ : DecPlug S σ₁} {dec₂ : DecPlug S σ₂}
    (cont₁ : KeyIndResponse → ActiveCoreState S → σ₁ → ProbComp α)
    (cont₂ : KeyIndResponse → ActiveCoreState S → σ₂ → ProbComp α)
    (isOpk : Bool) (sid : SessionId S) (k : Fin S.N_id) (j : Fin S.N_recv) (ol : Nat) (hdr : HandshakeHdr)
    (st₁ st₂ : ActiveCoreState S) (s₁ : σ₁) (s₂ : σ₂)
    (hRel : CoreRel RelSpk RelCache st₁ s₁ st₂ s₂)
    (hDecStep : DecStepRel (α := α) RelSpk RelCache dec₁ dec₂ st₁ st₂ s₁ s₂)
    (hCont : ∀ resp st₁' s₁' st₂' s₂',
      CoreRel RelSpk RelCache st₁' s₁' st₂' s₂' →
      cont₁ resp st₁' s₁' =ᵈ cont₂ resp st₂' s₂') :
    ((activeAcceptCore P isOpk sid k j ol hdr dec₁ st₁).run s₁ >>= fun p => cont₁ p.1.1 p.1.2 p.2) =ᵈ
    ((activeAcceptCore P isOpk sid k j ol hdr dec₂ st₂).run s₂ >>= fun p => cont₂ p.1.1 p.1.2 p.2) := by
  obtain ⟨_, hFind, _⟩ := spkRel_meta_agree hMeta hRel.spkBundles
  unfold activeAcceptCore; simp only [hRel.usedRecvOPK, hRel.usedRecvNoOPK, stateT_run_ite]
  refine ite_bind_evalDistEq _ _ _ _ _ _ _ (fun _ => by simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel) fun h1 => ?_
  have hCtLen : hdr.kemCt.length = kyberCtLen := by
    simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1.2
  simp only [hRel.principals, hRel.advKeysP8]
  refine ite_bind_evalDistEq _ _ _ _ _ _ _ (fun _ => by simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel) fun _ => ?_
  cases st₂.principals.find? fun p => p.1 == k.val with
  | none => simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel
  | some kPair =>
      rcases kPair with ⟨kIdx, kEntry⟩; dsimp only
      have hBF := hFind (fun p _ => p == (k.val, j.val)) fun _ _ _ _ => rfl
      generalize st₁.spkBundles.find? (fun p => p.1 == (k.val, j.val)) = o1 at hBF ⊢
      generalize st₂.spkBundles.find? (fun p => p.1 == (k.val, j.val)) = o2 at hBF ⊢
      cases hBF with
      | none => simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel
      | some hBRel =>
          rename_i p1 p2; rcases p1 with ⟨k1, b1⟩; rcases p2 with ⟨k2, b2⟩
          dsimp only at hBRel ⊢; rcases hBRel with ⟨_, hSpkRel⟩
          obtain ⟨_, hSpkSk, _, hSpkP8, hPqPk, _⟩ := hMeta b1 b2 hSpkRel
          simp only [hRel.opkEntries]
          split
          · rename_i oEntry _; simp only [hRel.seenTriples, stateT_run_ite]
            refine ite_bind_evalDistEq _ _ _ _ _ _ _ (fun _ => by simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel) fun _ => ?_
            refine ite_bind_evalDistEq _ _ _ _ _ _ _ (fun _ => by simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel) fun _ => ?_
            simp only [hSpkSk]
            refine ite_bind_evalDistEq _ _ _ _ _ _ _ (fun _ => by simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel) fun _ => ?_
            simp only [StateT.run_bind, bind_assoc]
            have hD4Len : ∀ d, (if isOpk = true then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none) = some d → d.length = 32 := by
              intro d hd; cases isOpk
              · simp at hd
              · simp only [↓reduceIte, Option.some.injEq] at hd; rw [← hd]; exact hP.x25519_len _ _
            have hDecStep' : ∀ (k₁ : (Option DRKey × List ActivePrfEntry) × σ₁ → ProbComp α)
                (k₂ : (Option DRKey × List ActivePrfEntry) × σ₂ → ProbComp α),
                (∀ dk? c₁' c₂' s₁' s₂', RelCache c₁' s₁' c₂' s₂' → k₁ ((dk?, c₁'), s₁') =ᵈ k₂ ((dk?, c₂'), s₂')) →
                ((dec₁ st₁ b1 hdr (P.x25519 b2.spkSk hdr.ikAPk) (P.x25519 kEntry.secIKA0 hdr.ekAPk)
                    (P.x25519 b2.spkSk hdr.ekAPk) (if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none)).run s₁ >>= k₁) =ᵈ
                ((dec₂ st₂ b2 hdr (P.x25519 b2.spkSk hdr.ikAPk) (P.x25519 kEntry.secIKA0 hdr.ekAPk)
                    (P.x25519 b2.spkSk hdr.ekAPk) (if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none)).run s₂ >>= k₂) :=
              fun k₁ k₂ hk => hDecStep b1 b2 hdr _ _ _ _ (fun r s => k₁ (r, s)) (fun r s => k₂ (r, s))
                hSpkRel hCtLen (hP.x25519_len _ _) (hP.x25519_len _ _) (hP.x25519_len _ _) hD4Len hk
            refine hDecStep' _ _ fun dk? c₁' c₂' s₁' s₂' hC' => ?_
            cases dk? with
            | none =>
                simp only [StateT.run_pure, pure_bind]
                exact hCont .noneResp _ s₁' _ s₂' (by core_rel hRel; exact hC')
            | some dk =>
                simp only [hSpkP8, hPqPk, hRel.sessions, hRel.respSessions, hRel.recvCnt,
                  StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind]
                refine EvalDistEq.bind_right _ fun drKeyRand => ?_
                exact hCont _ _ s₁' _ s₂' (by core_rel hRel; exact hC')
          · simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel

/-- Single-step CPS congruence for `activeDispatch` under `CoreRel`. -/
private theorem activeDispatch_coreRel_eq {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P)
    {roMode allowRevealDh : Bool} {σ₁ σ₂ α : Type}
    {RelSpk : ActiveSpk → ActiveSpk → Prop}
    {RelCache : List ActivePrfEntry → σ₁ → List ActivePrfEntry → σ₂ → Prop}
    (hMeta : SpkMetaAgree RelSpk)
    (hRev : ∀ a b, RelSpk a b → RelSpk { a with revealed := true } { b with revealed := true })
    {gen₁ : GenPlug S σ₁} {gen₂ : GenPlug S σ₂}
    {init₁ : InitPlug S σ₁} {init₂ : InitPlug S σ₂}
    {dec₁ : DecPlug S σ₁} {dec₂ : DecPlug S σ₂}
    (cont₁ : KeyIndResponse → ActiveCoreState S → σ₁ → ProbComp α)
    (cont₂ : KeyIndResponse → ActiveCoreState S → σ₂ → ProbComp α)
    (q : KeyIndQuery S) (st₁ st₂ : ActiveCoreState S) (s₁ : σ₁) (s₂ : σ₂)
    (hRel : CoreRel RelSpk RelCache st₁ s₁ st₂ s₂)
    (hGenStep : ∀ (u : Fin S.N_id) (j : Fin S.N_recv), q = .genSPK u j →
      (st₁.spkBundles.any fun p => p.1 == (u.val, j.val)) = false →
      (st₁.principals.find? fun p => p.1 == u.val).isSome = true →
      GenStepRel (α := α) RelSpk RelCache gen₁ gen₂ st₁ st₂ s₁ s₂)
    (hInitStep : InitStepRel (α := α) RelCache init₁ init₂ st₁ st₂ s₁ s₂)
    (hDecStep : DecStepRel (α := α) RelSpk RelCache dec₁ dec₂ st₁ st₂ s₁ s₂)
    (hCont : ∀ resp st₁' s₁' st₂' s₂',
      CoreRel RelSpk RelCache st₁' s₁' st₂' s₂' →
      cont₁ resp st₁' s₁' =ᵈ cont₂ resp st₂' s₂') :
    ((activeDispatch P roMode allowRevealDh gen₁ init₁ dec₁ q st₁).run s₁ >>=
      fun p => cont₁ p.1.1 p.1.2 p.2) =ᵈ
    ((activeDispatch P roMode allowRevealDh gen₂ init₂ dec₂ q st₂).run s₂ >>=
      fun p => cont₂ p.1.1 p.1.2 p.2) := by
  obtain ⟨hAny, hFind, hSkMap⟩ := spkRel_meta_agree hMeta hRel.spkBundles
  cases q with
  | initPrin u =>
      simp only [activeDispatch, hRel.principals, stateT_run_ite]
      split_ifs
      · simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel
      · simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind]
        exact EvalDistEq.bind_right sampleBytes32 fun _ => hCont _ _ s₁ _ s₂ (by core_rel hRel)
  | corruptIK u =>
      simp only [activeDispatch, hRel.principals]
      cases st₂.principals.find? fun p => p.1 == u.val <;>
        (simp only [StateT.run_pure, pure_bind]; exact hCont _ _ s₁ _ s₂ (by core_rel hRel))
  | genSPK u j =>
      simp only [activeDispatch, hRel.principals, stateT_run_ite]
      have hDupEq : (st₁.spkBundles.any fun p => p.1 == (u.val, j.val)) =
          (st₂.spkBundles.any fun p => p.1 == (u.val, j.val)) :=
        hAny (fun p _ => p == (u.val, j.val)) fun _ _ _ _ => rfl
      cases hDup : st₁.spkBundles.any fun p => p.1 == (u.val, j.val) with
      | true =>
          rw [hDupEq] at hDup; simp only [hDup, ↓reduceIte, StateT.run_pure, pure_bind]
          exact hCont .noneResp _ _ _ _ hRel
      | false =>
          have hDup2 : (st₂.spkBundles.any fun p => p.1 == (u.val, j.val)) = false := by rw [← hDupEq, hDup]
          simp only [hDup2, Bool.false_eq_true, ↓reduceIte]
          cases hFU : st₂.principals.find? fun p => p.1 == u.val with
          | none => simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel
          | some uPair =>
              rcases uPair with ⟨uIdx, uEntry⟩
              simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
              refine EvalDistEq.bind_right sampleBytes32 fun spkSk =>
                EvalDistEq.bind_right sampleRandom64 fun rSpk => ?_
              have hGenStep' : ∀ (k₁ : (Bytes × Bytes × List ActiveKemSlot) × σ₁ → ProbComp α)
                  (k₂ : (Bytes × Bytes × List ActiveKemSlot) × σ₂ → ProbComp α),
                  (∀ pqPk pqSk₁ pqSk₂ sl₁ sl₂ s₁' s₂',
                    (∀ spkSk spkPk spkP8,
                      RelSpk ⟨st₁.spkCnt, spkSk, spkPk, spkP8, pqSk₁, pqPk, false, sl₁⟩
                             ⟨st₂.spkCnt, spkSk, spkPk, spkP8, pqSk₂, pqPk, false, sl₂⟩) →
                    RelCache st₁.prfCache s₁' st₂.prfCache s₂' →
                    k₁ ((pqPk, pqSk₁, sl₁), s₁') =ᵈ k₂ ((pqPk, pqSk₂, sl₂), s₂')) →
                  ((gen₁ st₁).run s₁ >>= k₁) =ᵈ ((gen₂ st₂).run s₂ >>= k₂) :=
                fun k₁ k₂ hk => hGenStep u j rfl hDup (by simp [hRel.principals, hFU])
                  (fun r s => k₁ (r, s)) (fun r s => k₂ (r, s)) hk
              refine hGenStep' _ _ fun pqPk pqSk₁ pqSk₂ sl₁ sl₂ s₁' s₂' hNewSpk hNewCache =>
                EvalDistEq.bind_right sampleRandom64 fun rPq =>
                  hCont _ _ s₁' _ s₂' (by
                    core_rel hRel
                    · rw [hRel.spkCnt]
                    · exact hNewCache
                    · exact List.Forall₂.cons ⟨rfl, hNewSpk spkSk (P.x25519Base spkSk) (P.pow8 (P.x25519Base spkSk))⟩ hRel.spkBundles)
  | genOPK u j o =>
      simp only [activeDispatch, hRel.opkEntries, stateT_run_ite]
      split_ifs
      · simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel
      · simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind]
        exact EvalDistEq.bind_right sampleBytes32 fun _ => hCont _ _ s₁ _ s₂ (by core_rel hRel)
  | initiateOPK u i bu => exact activeInit_coreRel_eq hP hMeta cont₁ cont₂ true (.sendOPK u i) u bu st₁ st₂ s₁ s₂ hRel hInitStep hCont
  | initiateNoOPK u i bu => exact activeInit_coreRel_eq hP hMeta cont₁ cont₂ false (.sendNoOPK u i) u bu st₁ st₂ s₁ s₂ hRel hInitStep hCont
  | acceptOPK k j o hdr => exact activeAccept_coreRel_eq hP hMeta cont₁ cont₂ true (.recvOPK k j o) k j o.val hdr st₁ st₂ s₁ s₂ hRel hDecStep hCont
  | acceptNoOPK k j l hdr => exact activeAccept_coreRel_eq hP hMeta cont₁ cont₂ false (.recvNoOPK k j l) k j l.val hdr st₁ st₂ s₁ s₂ hRel hDecStep hCont
  | testSession sid | revealSessionKey sid =>
      simp only [activeDispatch, hRel.sessions, hRel.respSessions, hRel.secb]
      cases st₂.sessions.find? fun s => s.sid == sid with
      | some _ =>
          dsimp only; simp only [stateT_run_ite]
          split_ifs <;> (simp only [StateT.run_pure, pure_bind]; exact hCont _ _ s₁ _ s₂ (by core_rel hRel))
      | none =>
          dsimp only
          cases st₂.respSessions.find? fun r => r.sid == sid with
          | none => simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel
          | some _ =>
              dsimp only; simp only [stateT_run_ite]
              split_ifs <;> (simp only [StateT.run_pure, pure_bind]; exact hCont _ _ s₁ _ s₂ (by core_rel hRel))
  | roQuery _ =>
      simp only [activeDispatch, stateT_run_ite]
      cases roMode <;> (simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]; exact hCont _ _ s₁ _ s₂ hRel)
  | revealDhSecrets =>
      simp only [activeDispatch, hRel.principals, hSkMap, hRel.opkEntries, hRel.sessions, stateT_run_ite]
      cases allowRevealDh <;> (simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]; exact hCont _ _ s₁ _ s₂ hRel)
  | registerKey sk =>
      simp only [activeDispatch, stateT_run_ite]
      split_ifs <;> (simp only [StateT.run_pure, pure_bind]; exact hCont _ _ s₁ _ s₂ (by core_rel hRel; try rw [hRel.advKeysP8]))
  | revealSpkSk u j =>
      simp only [activeDispatch]
      have hBF := hFind (fun p _ => p == (u.val, j.val)) fun _ _ _ _ => rfl
      generalize st₁.spkBundles.find? (fun p => p.1 == (u.val, j.val)) = o1 at hBF ⊢
      generalize st₂.spkBundles.find? (fun p => p.1 == (u.val, j.val)) = o2 at hBF ⊢
      cases hBF with
      | none => simp only [StateT.run_pure, pure_bind]; exact hCont .noneResp _ _ _ _ hRel
      | some hBRel =>
          rename_i p1 p2; rcases hBRel with ⟨_, hSpkRel⟩; rcases p1 with ⟨_, b1⟩; rcases p2 with ⟨_, b2⟩
          simp only [StateT.run_pure, pure_bind]; rw [(hMeta b1 b2 hSpkRel).2.1]
          have hMapRel : List.Forall₂ (fun p₁ p₂ => p₁.1 = p₂.1 ∧ RelSpk p₁.2 p₂.2)
              (st₁.spkBundles.map fun (idx, b) => if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))
              (st₂.spkBundles.map fun (idx, b) => if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) := by
            rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
            exact hRel.spkBundles.imp fun _ _ ⟨hK, hR⟩ => by
              dsimp only; rw [hK]; split_ifs
              · exact ⟨rfl, hRev _ _ hR⟩
              · exact ⟨rfl, hR⟩
          exact hCont _ _ s₁ _ s₂ (by core_rel hRel; exact hMapRel)

/-- Full `simulateQ` congruence (`EvalDistEq`) for any two `activeDispatch`-based `QueryImpl`s
related by `CoreRel`. -/
private theorem simulateQ_coreRel_eq {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P)
    {roMode allowRevealDh : Bool} {σ₁ σ₂ α β : Type}
    {RelSpk : ActiveSpk → ActiveSpk → Prop}
    {RelCache : List ActivePrfEntry → σ₁ → List ActivePrfEntry → σ₂ → Prop}
    (hMeta : SpkMetaAgree RelSpk)
    (hRev : ∀ a b, RelSpk a b → RelSpk { a with revealed := true } { b with revealed := true })
    {gen₁ : GenPlug S σ₁} {gen₂ : GenPlug S σ₂}
    {init₁ : InitPlug S σ₁} {init₂ : InitPlug S σ₂}
    {dec₁ : DecPlug S σ₁} {dec₂ : DecPlug S σ₂}
    (hGenStep : ∀ st₁ s₁ st₂ s₂, CoreRel RelSpk RelCache st₁ s₁ st₂ s₂ →
      GenStepRel (α := β) RelSpk RelCache gen₁ gen₂ st₁ st₂ s₁ s₂)
    (hInitStep : ∀ st₁ s₁ st₂ s₂, CoreRel RelSpk RelCache st₁ s₁ st₂ s₂ →
      InitStepRel (α := β) RelCache init₁ init₂ st₁ st₂ s₁ s₂)
    (hDecStep : ∀ st₁ s₁ st₂ s₂, CoreRel RelSpk RelCache st₁ s₁ st₂ s₂ →
      DecStepRel (α := β) RelSpk RelCache dec₁ dec₂ st₁ st₂ s₁ s₂)
    (oa : OracleComp (unifSpec + keyIndSpec S) α)
    (st₁ st₂ : ActiveCoreState S) (s₁ : σ₁) (s₂ : σ₂)
    (hRel : CoreRel RelSpk RelCache st₁ s₁ st₂ s₂)
    (fin₁ : α → ActiveCoreState S → σ₁ → ProbComp β)
    (fin₂ : α → ActiveCoreState S → σ₂ → ProbComp β)
    (hFin : ∀ a st₁' s₁' st₂' s₂', CoreRel RelSpk RelCache st₁' s₁' st₂' s₂' →
      fin₁ a st₁' s₁' =ᵈ fin₂ a st₂' s₂') :
    ((simulateQ (activeDispatchImpl P roMode allowRevealDh gen₁ init₁ dec₁) oa).run (st₁, s₁) >>=
      fun p => fin₁ p.1 p.2.1 p.2.2) =ᵈ
    ((simulateQ (activeDispatchImpl P roMode allowRevealDh gen₂ init₂ dec₂) oa).run (st₂, s₂) >>=
      fun p => fin₂ p.1 p.2.1 p.2.2) := by
  induction oa using OracleComp.inductionOn generalizing st₁ st₂ s₁ s₂ with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact hFin a st₁ s₁ st₂ s₂ hRel
  | query_bind q k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, bind_assoc]
      cases q with
      | inl u =>
          dsimp only [activeDispatchImpl]
          rw [liftTarget_add_inl_run, liftTarget_add_inl_run]
          simp only [bind_assoc, pure_bind]
          exact EvalDistEq.bind_right _ fun v => ih v st₁ st₂ s₁ s₂ hRel
      | inr kq =>
          dsimp only [activeDispatchImpl, QueryImpl.add_apply_inr, StateT.run_mk]
          simp only [bind_assoc, pure_bind]
          exact activeDispatch_coreRel_eq hP hMeta hRev _ _ kq st₁ st₂ s₁ s₂ hRel
            (fun _ _ _ _ _ => hGenStep st₁ s₁ st₂ s₂ hRel)
            (hInitStep st₁ s₁ st₂ s₂ hRel)
            (hDecStep st₁ s₁ st₂ s₂ hRel)
            (fun resp st₁' s₁' st₂' s₂' hR' => ih resp st₁' st₂' s₁' s₂' hR')

/-- Unified single-step support preservation for `secb`, `spkCnt`, and `spkBundles` across any
`activeDispatch` step. -/
private theorem activeDispatch_support_fields {S : Setup} {P : Primitives} {σ : Type}
    {roMode allowRevealDh : Bool} {gen : GenPlug S σ} {init : InitPlug S σ} {dec : DecPlug S σ}
    {q : KeyIndQuery S} {st : ActiveCoreState S} {s : σ}
    {p : (KeyIndResponse × ActiveCoreState S) × σ}
    (hp : p ∈ support ((activeDispatch P roMode allowRevealDh gen init dec q st).run s)) :
    p.1.2.secb = st.secb ∧
    st.spkCnt ≤ p.1.2.spkCnt ∧ p.1.2.spkCnt ≤ st.spkCnt + 1 ∧
    ((p.1.2.spkCnt = st.spkCnt ∧
        (p.1.2.spkBundles = st.spkBundles ∨
          ∃ u j, q = .revealSpkSk u j ∧
            p.1.2.spkBundles = st.spkBundles.map fun (idx, b) =>
              if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))) ∨
      (∃ u j bEntry, q = .genSPK u j ∧
        (st.spkBundles.any fun x => x.1 == (u.val, j.val)) = false ∧
        (st.principals.find? fun x => x.1 == u.val).isSome = true ∧
        p.1.2.spkCnt = st.spkCnt + 1 ∧
        p.1.2.spkBundles = ((u.val, j.val), bEntry) :: st.spkBundles)) := by
  have hUnch : ∀ {st' : ActiveCoreState S},
      st'.secb = st.secb → st'.spkCnt = st.spkCnt → st'.spkBundles = st.spkBundles →
      st'.secb = st.secb ∧ st.spkCnt ≤ st'.spkCnt ∧ st'.spkCnt ≤ st.spkCnt + 1 ∧
        ((st'.spkCnt = st.spkCnt ∧ (st'.spkBundles = st.spkBundles ∨
            ∃ u j, q = .revealSpkSk u j ∧ st'.spkBundles = st.spkBundles.map fun (idx, b) =>
              if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))) ∨
          (∃ u j bEntry, q = .genSPK u j ∧ (st.spkBundles.any fun x => x.1 == (u.val, j.val)) = false ∧
            (st.principals.find? fun x => x.1 == u.val).isSome = true ∧
            st'.spkCnt = st.spkCnt + 1 ∧ st'.spkBundles = ((u.val, j.val), bEntry) :: st.spkBundles)) :=
    fun h1 h2 h3 => ⟨h1, h2 ▸ le_rfl, h2 ▸ Nat.le_succ _, Or.inl ⟨h2, Or.inl h3⟩⟩
  have hInit : ∀ isOpk sid u bu,
      p ∈ support ((activeInitiateCore P isOpk sid u bu init st).run s) →
      p.1.2.secb = st.secb ∧ p.1.2.spkCnt = st.spkCnt ∧ p.1.2.spkBundles = st.spkBundles := by
    intro isOpk sid u bu h
    unfold activeInitiateCore at h; simp only [stateT_run_ite] at h
    refine ite_support_cases h (fun _ h => by simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h]; exact ⟨rfl, rfl, rfl⟩) fun _ h => ?_
    cases hFU : st.principals.find? fun x => x.1 == u.val with
    | none => simp only [hFU, StateT.run_pure, mem_support_pure_iff] at h; rw [h]; exact ⟨rfl, rfl, rfl⟩
    | some _ =>
        simp only [hFU, stateT_run_ite] at h
        refine ite_support_cases h (fun _ h => by simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h]; exact ⟨rfl, rfl, rfl⟩) fun _ h => ?_
        refine ite_support_cases h (fun _ h => by simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h]; exact ⟨rfl, rfl, rfl⟩) fun _ h => ?_
        simp only [StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at h
        rcases h with ⟨_, _, ⟨res, s1⟩, _, h⟩
        cases res with
        | none => simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h]; exact ⟨rfl, rfl, rfl⟩
        | some _ =>
            simp only [StateT.run_bind, StateT.run_lift, mem_support_bind_iff] at h
            rcases h with ⟨_, _, h⟩
            cases hFP : ActiveEval.activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
              (simp only [hFP, StateT.run_pure, mem_support_pure_iff] at h; rw [h]; exact ⟨rfl, rfl, rfl⟩)
  have hAcc : ∀ isOpk sid k j ol hdr,
      p ∈ support ((activeAcceptCore P isOpk sid k j ol hdr dec st).run s) →
      p.1.2.secb = st.secb ∧ p.1.2.spkCnt = st.spkCnt ∧ p.1.2.spkBundles = st.spkBundles := by
    intro isOpk sid k j ol hdr h
    cases isOpk <;> (
      simp only [activeAcceptCore, Bool.false_eq_true, ↓reduceIte, stateT_run_ite] at h
      repeat (
        split at h
        all_goals try (simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h]; exact ⟨rfl, rfl, rfl⟩))
      all_goals try (
        simp only [StateT.run_bind, mem_support_bind_iff] at h
        rcases h with ⟨⟨⟨dk?, _⟩, _⟩, _, h⟩
        cases dk? with
        | none => simp only [StateT.run_pure, mem_support_pure_iff] at h; rw [h]; exact ⟨rfl, rfl, rfl⟩
        | some _ =>
            simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at h
            rcases h with ⟨_, _, h⟩; rw [h]; exact ⟨rfl, rfl, rfl⟩))
  cases q with
  | initPrin u | genOPK u j o =>
      simp only [activeDispatch, stateT_run_ite] at hp
      refine ite_support_cases hp (fun _ hp => by simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hUnch rfl rfl rfl) fun _ hp => ?_
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨_, _, hp⟩; rw [hp]; exact hUnch rfl rfl rfl
  | corruptIK u =>
      simp only [activeDispatch] at hp
      cases hFU : st.principals.find? fun x => x.1 == u.val <;>
        (simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hUnch rfl rfl rfl)
  | genSPK u j =>
      simp only [activeDispatch, stateT_run_ite] at hp
      cases hDup : st.spkBundles.any fun x => x.1 == (u.val, j.val) with
      | true => simp only [hDup, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hUnch rfl rfl rfl
      | false =>
          simp only [hDup, Bool.false_eq_true, ↓reduceIte] at hp
          cases hFU : st.principals.find? fun x => x.1 == u.val with
          | none => simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hUnch rfl rfl rfl
          | some uPair =>
              simp only [hFU, StateT.run_bind, StateT.run_lift, StateT.run_pure,
                mem_support_bind_iff, mem_support_pure_iff] at hp
              rcases hp with ⟨_, _, _, _, ⟨⟨_, _, _⟩, _⟩, _, _, _, hp⟩
              rw [hp]; exact ⟨rfl, Nat.le_succ _, le_rfl, Or.inr ⟨u, j, _, rfl, hDup, by simp [hFU], rfl, rfl⟩⟩
  | initiateOPK u i bu => obtain ⟨h1, h2, h3⟩ := hInit true (.sendOPK u i) u bu hp; exact hUnch h1 h2 h3
  | initiateNoOPK u i bu => obtain ⟨h1, h2, h3⟩ := hInit false (.sendNoOPK u i) u bu hp; exact hUnch h1 h2 h3
  | acceptOPK k j o hdr => obtain ⟨h1, h2, h3⟩ := hAcc true (.recvOPK k j o) k j o.val hdr hp; exact hUnch h1 h2 h3
  | acceptNoOPK k j l hdr => obtain ⟨h1, h2, h3⟩ := hAcc false (.recvNoOPK k j l) k j l.val hdr hp; exact hUnch h1 h2 h3
  | testSession sid | revealSessionKey sid =>
      simp only [activeDispatch] at hp
      all_goals (split at hp; swap; split at hp)
      all_goals try (simp only [stateT_run_ite] at hp; split at hp)
      all_goals (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hUnch rfl rfl rfl)
  | roQuery _ =>
      simp only [activeDispatch, stateT_run_ite] at hp
      cases roMode <;> (simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hUnch rfl rfl rfl)
  | revealDhSecrets =>
      simp only [activeDispatch, stateT_run_ite] at hp
      cases allowRevealDh <;> (simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hUnch rfl rfl rfl)
  | registerKey _ =>
      simp only [activeDispatch, stateT_run_ite] at hp
      split at hp <;> (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hUnch rfl rfl rfl)
  | revealSpkSk u j =>
      simp only [activeDispatch] at hp
      cases hFB : st.spkBundles.find? fun x => x.1 == (u.val, j.val) with
      | none => simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact hUnch rfl rfl rfl
      | some _ =>
          simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
          exact ⟨rfl, le_rfl, Nat.le_succ _, Or.inl ⟨rfl, Or.inr ⟨u, j, rfl, rfl⟩⟩⟩

/-- Monotonicity of `st.spkCnt` across any `activeDispatch` step: `st.spkCnt ≤ st'.spkCnt ≤ st.spkCnt + 1`,
and equality holds whenever `q` is not an active `.genSPK`. -/
private theorem activeDispatch_spkCnt_bounds {S : Setup} {P : Primitives} {σ : Type}
    {roMode allowRevealDh : Bool} {gen : GenPlug S σ} {init : InitPlug S σ} {dec : DecPlug S σ}
    {q : KeyIndQuery S} {st : ActiveCoreState S} {s : σ}
    {p : (KeyIndResponse × ActiveCoreState S) × σ}
    (hp : p ∈ support ((activeDispatch P roMode allowRevealDh gen init dec q st).run s)) :
    st.spkCnt ≤ p.1.2.spkCnt ∧ p.1.2.spkCnt ≤ st.spkCnt + 1 ∧
      ((∀ u j, q = .genSPK u j →
          (st.spkBundles.any fun x => x.1 == (u.val, j.val)) = true ∨
          (st.principals.find? fun x => x.1 == u.val) = none) →
        p.1.2.spkCnt = st.spkCnt) := by
  obtain ⟨_, hLo, hHi, hCases⟩ := activeDispatch_support_fields hp
  refine ⟨hLo, hHi, fun hNo => ?_⟩
  rcases hCases with ⟨hEq, _⟩ | ⟨u, j, _, hQ, hDup, hSome, _, _⟩
  · exact hEq
  · rcases hNo u j hQ with hT | hN
    · rw [hDup] at hT; cases hT
    · rw [hN] at hSome; cases hSome

/-- Once `st.spkCnt > bStar`, changing the `st.spkCnt == bStar` branch of `genKem` has zero effect
on `simulateQ`. -/
private theorem simulateQ_genAt_eq_of_gt {S : Setup} {P : Primitives} {σ α : Type}
    (roMode allowRevealDh : Bool) (bStar : Nat)
    (genOther g1 g2 : ProbComp (Bytes × Bytes × List ActiveKemSlot))
    (initPlug : InitPlug S σ) (decPlug : DecPlug S σ)
    (oa : OracleComp (unifSpec + keyIndSpec S) α)
    (st : ActiveCoreState S) (s : σ) (hGt : bStar < st.spkCnt) :
    (simulateQ (activeDispatchAtGen P roMode allowRevealDh bStar genOther g1 initPlug decPlug) oa).run (st, s) =ᵈ
      (simulateQ (activeDispatchAtGen P roMode allowRevealDh bStar genOther g2 initPlug decPlug) oa).run (st, s) := by
  induction oa using OracleComp.inductionOn generalizing st s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure]; exact EvalDistEq.refl _
  | query_bind q k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      cases q with
      | inl u =>
          dsimp only [activeDispatchAtGen, activeDispatchImpl]
          simp_rw [liftTarget_add_inl_run]
          simp only [bind_assoc, pure_bind]
          exact EvalDistEq.bind_right _ fun v => ih v st s hGt
      | inr kq =>
          have hNe : (st.spkCnt == bStar) = false := beq_false_of_ne (by omega)
          have hStepEq :
              (activeDispatch P roMode allowRevealDh
                (fun stx => StateT.lift (if stx.spkCnt == bStar then g1 else genOther))
                initPlug decPlug kq st).run s =
              (activeDispatch P roMode allowRevealDh
                (fun stx => StateT.lift (if stx.spkCnt == bStar then g2 else genOther))
                initPlug decPlug kq st).run s := by
            cases kq <;> simp [activeDispatch, hNe]
          dsimp only [activeDispatchAtGen, activeDispatchImpl, QueryImpl.add_apply_inr, StateT.run_mk]
          simp only [bind_assoc, pure_bind]
          rw [hStepEq]
          refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
          have hB := (activeDispatch_spkCnt_bounds hp).1
          exact ih p.1.1 p.1.2 p.2 (by omega)

/-- Polymorphic pre-sampling at `st.spkCnt = bStar`: sampling `d ← preDist` up front and using
`genAt d` at the unique active `.genSPK` with `st.spkCnt = bStar` has the exact same `evalDist` as
sampling `genInline =ᵈ (preDist >>= genAt)` inline at `st.spkCnt = bStar`. -/
private theorem evalDist_pull_at_bStar {S : Setup} {D σ α β : Type}
    (P : Primitives) (roMode allowRevealDh : Bool) (bStar : Nat)
    (preDist : ProbComp D) (genOther genInline : ProbComp (Bytes × Bytes × List ActiveKemSlot))
    (genAt : D → ProbComp (Bytes × Bytes × List ActiveKemSlot))
    (hGenEq : (preDist >>= genAt) =ᵈ genInline)
    (initPlug : InitPlug S σ) (decPlug : DecPlug S σ)
    (oa : OracleComp (unifSpec + keyIndSpec S) α)
    (st₀ : ActiveCoreState S) (s₀ : σ)
    (hLe : st₀.spkCnt ≤ bStar)
    (fin : α × ActiveCoreState S × σ → ProbComp β) :
    (do let d ← preDist
        let res ← (simulateQ (activeDispatchAtGen P roMode allowRevealDh bStar genOther (genAt d) initPlug decPlug) oa).run (st₀, s₀)
        fin res) =ᵈ
    (do let res ← (simulateQ (activeDispatchAtGen P roMode allowRevealDh bStar genOther genInline initPlug decPlug) oa).run (st₀, s₀)
        fin res) := by
  let mkImpl := fun gAt => activeDispatchAtGen P roMode allowRevealDh bStar genOther gAt initPlug decPlug
  change (preDist >>= fun d => (simulateQ (mkImpl (genAt d)) oa).run (st₀, s₀) >>= fin) =ᵈ
    ((simulateQ (mkImpl genInline) oa).run (st₀, s₀) >>= fin)
  induction oa using OracleComp.inductionOn generalizing st₀ s₀ with
  | pure a =>
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact evalDistEq_bind_const preDist (fin (a, st₀, s₀))
  | query_bind q k ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, bind_assoc]
      cases q with
      | inl u =>
          dsimp only [mkImpl, activeDispatchAtGen, activeDispatchImpl]
          simp_rw [liftTarget_add_inl_run]
          simp only [bind_assoc, pure_bind]
          have hSwap := evalDistEq_bind_bind_swap preDist
            (liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _)
            (fun d v => (simulateQ (mkImpl (genAt d)) (k v)).run (st₀, s₀) >>= fin)
          refine hSwap.trans (EvalDistEq.bind_right _ fun v => ih v st₀ s₀ hLe)
      | inr kq =>
          dsimp only [mkImpl, activeDispatchAtGen, activeDispatchImpl, QueryImpl.add_apply_inr, StateT.run_mk]
          simp only [bind_assoc, pure_bind]
          have hNoHit :
              ((st₀.spkCnt < bStar) ∨
                ∀ u j, kq = .genSPK u j →
                  (st₀.spkBundles.any fun x => x.1 == (u.val, j.val)) = true ∨
                  (st₀.principals.find? fun x => x.1 == u.val) = none) →
              (preDist >>= fun d =>
                (activeDispatch P roMode allowRevealDh
                  (fun stx => StateT.lift (if stx.spkCnt == bStar then genAt d else genOther))
                  initPlug decPlug kq st₀).run s₀ >>= fun p =>
                  (simulateQ (mkImpl (genAt d)) (k p.1.1)).run (p.1.2, p.2) >>= fin) =ᵈ
              ((activeDispatch P roMode allowRevealDh
                  (fun stx => StateT.lift (if stx.spkCnt == bStar then genInline else genOther))
                  initPlug decPlug kq st₀).run s₀ >>= fun p =>
                  (simulateQ (mkImpl genInline) (k p.1.1)).run (p.1.2, p.2) >>= fin) := by
            intro hNH
            have hStepSame : ∀ d,
                (activeDispatch P roMode allowRevealDh
                  (fun stx => StateT.lift (if stx.spkCnt == bStar then genAt d else genOther))
                  initPlug decPlug kq st₀).run s₀ =
                (activeDispatch P roMode allowRevealDh
                  (fun stx => StateT.lift (if stx.spkCnt == bStar then genInline else genOther))
                  initPlug decPlug kq st₀).run s₀ := by
              intro d
              rcases hNH with hLt | hNotG
              · have hNe : (st₀.spkCnt == bStar) = false := beq_false_of_ne (by omega)
                cases kq <;> simp [activeDispatch, hNe]
              · cases kq with
                | genSPK u j =>
                    rcases hNotG u j rfl with hT | hN
                    · simp only [activeDispatch, hT, ↓reduceIte]
                    · cases hD : st₀.spkBundles.any fun x => x.1 == (u.val, j.val) <;>
                        simp only [activeDispatch, hD, Bool.false_eq_true, ↓reduceIte, hN]
                | _ => rfl
            simp_rw [hStepSame]
            refine (evalDistEq_bind_bind_swap preDist _ _).trans ?_
            refine evalDistEq_bind_right_of_mem_support _ fun p hp => ?_
            obtain ⟨_, hUp, hEqOnNoG⟩ := activeDispatch_spkCnt_bounds hp
            have hLe' : p.1.2.spkCnt ≤ bStar := by
              rcases hNH with hLt | hNotG
              · omega
              · rw [hEqOnNoG hNotG]; exact hLe
            exact ih p.1.1 p.1.2 p.2 hLe'
          by_cases hLt : st₀.spkCnt < bStar
          · exact hNoHit (Or.inl hLt)
          · have hEqB : st₀.spkCnt = bStar := by omega
            cases kq with
            | genSPK u j =>
                cases hDup : st₀.spkBundles.any fun x => x.1 == (u.val, j.val) with
                | true =>
                    exact hNoHit (Or.inr fun u' j' h => by cases h; exact Or.inl hDup)
                | false =>
                    cases hFU : st₀.principals.find? fun x => x.1 == u.val with
                    | none =>
                        exact hNoHit (Or.inr fun u' j' h => by cases h; exact Or.inr hFU)
                    | some uPair =>
                        rcases uPair with ⟨uIdx, uEntry⟩
                        let mkOut (spkSk rSpk rPq pqPk pqSk : Bytes) (slots : List ActiveKemSlot) :
                            KeyIndResponse × ActiveCoreState S :=
                          (KeyIndResponse.bundleResp ⟨uEntry.ikAPk, UInt32.ofNat j.val, P.x25519Base spkSk,
                              P.sigSign uEntry.secIKA0 (SignalPqxdh.encodeEC (P.x25519Base spkSk)) rSpk, none,
                              UInt32.ofNat j.val, pqPk, P.sigSign uEntry.secIKA0 (SignalPqxdh.encodeKEM pqPk) rPq⟩,
                            { st₀ with
                              spkBundles := ((u.val, j.val), ⟨bStar, spkSk, P.x25519Base spkSk,
                                P.pow8 (P.x25519Base spkSk), pqSk, pqPk, false, slots⟩) :: st₀.spkBundles,
                              spkCnt := bStar + 1 })
                        have hStepG : ∀ g : ProbComp (Bytes × Bytes × List ActiveKemSlot),
                            (activeDispatch P roMode allowRevealDh
                              (fun stx => StateT.lift (if stx.spkCnt == bStar then g else genOther))
                              initPlug decPlug (.genSPK u j) st₀).run s₀ =
                            (sampleBytes32 >>= fun spkSk => sampleRandom64 >>= fun rSpk =>
                             g >>= fun (pqPk, pqSk, slots) => sampleRandom64 >>= fun rPq =>
                               pure (mkOut spkSk rSpk rPq pqPk pqSk slots, s₀)) := fun g => by
                          simp only [activeDispatch, hDup, Bool.false_eq_true, ↓reduceIte, hFU,
                            hEqB, beq_self_eq_true, StateT.run_bind, StateT.run_lift, StateT.run_pure,
                            bind_assoc, pure_bind, mkOut]
                        simp_rw [hStepG]; simp only [bind_assoc, pure_bind]
                        have hMid :
                            (preDist >>= fun d => sampleBytes32 >>= fun spkSk => sampleRandom64 >>= fun rSpk =>
                              genAt d >>= fun (pqPk, pqSk, slots) => sampleRandom64 >>= fun rPq =>
                                let out := mkOut spkSk rSpk rPq pqPk pqSk slots
                                (simulateQ (mkImpl (genAt d)) (k out.1)).run (out.2, s₀) >>= fin) =ᵈ
                            (preDist >>= fun d => sampleBytes32 >>= fun spkSk => sampleRandom64 >>= fun rSpk =>
                              genAt d >>= fun (pqPk, pqSk, slots) => sampleRandom64 >>= fun rPq =>
                                let out := mkOut spkSk rSpk rPq pqPk pqSk slots
                                (simulateQ (mkImpl genInline) (k out.1)).run (out.2, s₀) >>= fin) :=
                          EvalDistEq.bind_right preDist fun d =>
                            EvalDistEq.bind_right sampleBytes32 fun spkSk =>
                            EvalDistEq.bind_right sampleRandom64 fun rSpk =>
                            EvalDistEq.bind_right (genAt d) fun ⟨pqPk, pqSk, slots⟩ =>
                            EvalDistEq.bind_right sampleRandom64 fun rPq =>
                              (simulateQ_genAt_eq_of_gt roMode allowRevealDh bStar genOther (genAt d) genInline
                                initPlug decPlug (k _) _ s₀ (Nat.lt_succ_self bStar)).bind_left fin
                        refine hMid.trans ?_
                        refine (evalDistEq_bind_bind_swap preDist sampleBytes32 _).trans ?_
                        refine EvalDistEq.bind_right sampleBytes32 fun spkSk => ?_
                        refine (evalDistEq_bind_bind_swap preDist sampleRandom64 _).trans ?_
                        refine EvalDistEq.bind_right sampleRandom64 fun rSpk => ?_
                        simpa only [mkImpl, activeDispatchAtGen, activeDispatchImpl, bind_assoc] using
                          hGenEq.bind_left fun ⟨pqPk, pqSk, slots⟩ =>
                            sampleRandom64 >>= fun rPq =>
                              let out := mkOut spkSk rSpk rPq pqPk pqSk slots
                              (simulateQ (mkImpl genInline) (k out.1)).run (out.2, s₀) >>= fin
            | _ => exact hNoHit (Or.inr fun _ _ h => by cases h)

/-! ### Shared Plugs, Dispatch Wrapper, & Pull-Out Lemmas -/

private def activeGenNorm (P : Primitives) (M_send : Nat) : ProbComp (Bytes × Bytes × List ActiveKemSlot) := do
  let (pqPk, pqSk) ← sampleKemKeyGen P
  let slots ← genNormalSlotsLean P M_send pqPk
  pure (pqPk, pqSk, slots)

private def activeKemInitPlug {S : Setup} (P : Primitives) (M_send kCut : Nat) : InitPlug S Unit :=
  fun st' bu dh1 dh2 dh3 dh4? => do
    match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
    | none =>
        let coins ← StateT.lift sampleBytes32
        match P.kemEncaps bu.pqspkB coins with
        | none => return none
        | some (ss, ct) => return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
    | some (_, bE) =>
        match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
        | none => return none
        | some slot =>
            let ss := match activeFirstSlotBelow M_send bE.revSlots bE.bIdx kCut slot.ct with
              | none => slot.ss0 | some hit => hit.randSs
            return some (slot.ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)

private def activeKemDecPlug {S : Setup} (P : Primitives) (M_send kCut : Nat) : DecPlug S Unit :=
  fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
    match activeFirstSlotBelow M_send bEntry.revSlots bEntry.bIdx kCut hdr.kemCt with
    | some hit => return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? hit.randSs)), st'.prfCache)
    | none =>
        match P.kemDecaps bEntry.pqSk hdr.kemCt with
        | none => return (none, st'.prfCache)
        | some ss => return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)

private def activeKemChalDecPlug {S : Setup} (P : Primitives) (M_send bStar k1 : Nat)
    (skStar ctStar : Bytes) : DecPlug S Unit :=
  fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
    match activeFirstSlotBelow M_send bEntry.revSlots bEntry.bIdx k1 hdr.kemCt with
    | some hit => return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? hit.randSs)), st'.prfCache)
    | none =>
        let ss? :=
          if bEntry.bIdx == bStar then
            if hdr.kemCt == ctStar || hdr.kemCt.length != kyberCtLen then none else P.kemDecaps skStar hdr.kemCt
          else P.kemDecaps bEntry.pqSk hdr.kemCt
        match ss? with
        | none => return (none, st'.prfCache)
        | some ss => return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)

private def activePrfEvalSlot {S : Setup} (P : Primitives) (M_send kCut : Nat) :
    ActiveCoreState S → Nat → Nat → Bytes → Bytes → Bytes → Bytes → Option Bytes →
    StateT Unit ProbComp (DRKey × List ActivePrfEntry) :=
  fun st' bIdx sMin randSs dh1 dh2 dh3 dh4? => do
    if bIdx * M_send + sMin < kCut then
      match activeFindPrfCache st'.prfCache bIdx sMin (dh1, dh2, dh3, dh4?) with
      | some dk => pure (dk, st'.prfCache)
      | none =>
          let dk ← StateT.lift sampleDRKey96
          pure (dk, ((bIdx, sMin), ((dh1, dh2, dh3, dh4?), dk)) :: st'.prfCache)
    else
      pure (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? randSs), st'.prfCache)

private def activePrfInitPlug {S : Setup} (P : Primitives) (M_send kCut : Nat) : InitPlug S Unit :=
  fun st' bu dh1 dh2 dh3 dh4? => do
    match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
    | none =>
        let coins ← StateT.lift sampleBytes32
        match P.kemEncaps bu.pqspkB coins with
        | none => return none
        | some (ss, ct) => return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
    | some (_, bE) =>
        match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
        | none => return none
        | some slot =>
            match activeFirstSlot bE.revSlots slot.ct with
            | none => return none
            | some slotMin =>
                let (dk, cache') ← activePrfEvalSlot P M_send kCut st' bE.bIdx slotMin.sIdx slotMin.randSs dh1 dh2 dh3 dh4?
                return some (slot.ct, dk, cache')

private def activePrfDecPlug {S : Setup} (P : Primitives) (M_send kCut : Nat) : DecPlug S Unit :=
  fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
    match activeFirstSlot bEntry.revSlots hdr.kemCt with
    | none =>
        match P.kemDecaps bEntry.pqSk hdr.kemCt with
        | none => return (none, st'.prfCache)
        | some ss => return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
    | some slotMin =>
        let (dk, cache') ← activePrfEvalSlot P M_send kCut st' bEntry.bIdx slotMin.sIdx slotMin.randSs dh1 dh2 dh3 dh4?
        return (some dk, cache')

private abbrev activeDispatchAt {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (bStar : Nat) (gAt : ProbComp (Bytes × Bytes × List ActiveKemSlot))
    (init : InitPlug S Unit) (dec : DecPlug S Unit) :=
  activeDispatchAtGen P roMode allowRevealDh bStar (activeGenNorm P M_send) gAt init dec

private def activeFin {S : Setup} {σ : Type} (hybridCheck secb : Bool)
    (res : Bool × ActiveCoreState S × σ) : ProbComp Bool :=
  if activeAllTestedClean hybridCheck res.2.1 then pure (res.1 == secb) else $ᵗ Bool

private theorem drop_unit_activeDispatch {S : Setup} (P : Primitives) (roMode allowRevealDh : Bool)
    (implR1 : QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S) ProbComp))
    (gen : GenPlug S Unit) (init : InitPlug S Unit) (dec : DecPlug S Unit)
    (hStep : ∀ q st, (implR1 q).run st = (activeDispatch P roMode allowRevealDh gen init dec q st).run () >>= fun p => pure p.1)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool)
    (st : ActiveCoreState S) (f : Bool × ActiveCoreState S → ProbComp Bool) :
    ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S) ProbComp) + implR1) oa).run st >>= f) =
    ((simulateQ (activeDispatchImpl P roMode allowRevealDh gen init dec) oa).run (st, ()) >>=
      fun p => f (p.1, p.2.1)) := by
  refine drop_unit_stateT implR1 _ (fun q st => ?_) oa st f
  rw [hStep q st]; simp only [StateT.run_mk, bind_assoc, pure_bind]

private theorem activeGenNorm_support {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {M_send : Nat} {pk sk : Bytes} {slots : List ActiveKemSlot}
    (h : (pk, sk, slots) ∈ support (activeGenNorm P M_send)) :
    pk.length = kyberPkLen ∧ slots.map (·.sIdx) = (List.range M_send).reverse ∧
    (slots.map (·.sIdx)).Nodup ∧
    ∀ s < M_send, ∃ sl ∈ slots, sl.sIdx = s ∧ slots.find? (fun x => x.sIdx == s) = some sl := by
  simp only [activeGenNorm, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at h
  rcases h with ⟨⟨pk0, sk0⟩, hPkSk, sl0, hSl, rfl, rfl, rfl⟩
  have hPkLen := kemKeyGen_pk_len hP hPkSk
  have hOrd := genNormalSlotsLean_order hP hPkLen hSl
  have hNd : (slots.map (·.sIdx)).Nodup := by rw [hOrd]; exact List.nodup_reverse.mpr List.nodup_range
  obtain ⟨_, _, hAll, _⟩ := genNormalSlotsLean_support hP hPkLen hSl
  refine ⟨hPkLen, hOrd, hNd, fun s hs => ?_⟩
  obtain ⟨sl, hM, hIdx⟩ := hAll s hs
  exact ⟨sl, hM, hIdx, by rw [← hIdx]; exact find?_sIdx_eq_some_of_mem hNd hM⟩

private theorem initPlug_match_spk {S : Setup} {P : Primitives} {σ₁ σ₂ β : Type}
    {RelSpk : ActiveSpk → ActiveSpk → Prop}
    {RelCache : List ActivePrfEntry → σ₁ → List ActivePrfEntry → σ₂ → Prop}
    (hMeta : SpkMetaAgree RelSpk) {st₁ st₂ : ActiveCoreState S} {s₁ : σ₁} {s₂ : σ₂}
    (hR : CoreRel RelSpk RelCache st₁ s₁ st₂ s₂) {bu : PreKeyBundleInput}
    {dh1 dh2 dh3 : Bytes} {dh4? : Option Bytes}
    {k₁ : Option (Bytes × DRKey × List ActivePrfEntry) → σ₁ → ProbComp β}
    {k₂ : Option (Bytes × DRKey × List ActivePrfEntry) → σ₂ → ProbComp β}
    {f₁ : ActiveSpk → StateT σ₁ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry))}
    {f₂ : ActiveSpk → StateT σ₂ ProbComp (Option (Bytes × DRKey × List ActivePrfEntry))}
    (hk : ∀ res₁ res₂ s₁' s₂',
      ((res₁ = none ∧ res₂ = none ∧ RelCache st₁.prfCache s₁' st₂.prfCache s₂') ∨
       (∃ ct dk c₁' c₂', res₁ = some (ct, dk, c₁') ∧ res₂ = some (ct, dk, c₂') ∧ RelCache c₁' s₁' c₂' s₂')) →
      k₁ res₁ s₁' =ᵈ k₂ res₂ s₂')
    (hSome : ∀ b₁ b₂, RelSpk b₁ b₂ →
      ((f₁ b₁).run s₁ >>= fun p => k₁ p.1 p.2) =ᵈ ((f₂ b₂).run s₂ >>= fun p => k₂ p.1 p.2)) :
    ((match st₁.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
      | none => do
          let coins ← StateT.lift sampleBytes32
          match P.kemEncaps bu.pqspkB coins with
          | none => return none
          | some (ss, ct) => return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st₁.prfCache)
      | some (_, b₁) => f₁ b₁ : StateT σ₁ ProbComp _).run s₁ >>= fun p => k₁ p.1 p.2) =ᵈ
    ((match st₂.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
      | none => do
          let coins ← StateT.lift sampleBytes32
          match P.kemEncaps bu.pqspkB coins with
          | none => return none
          | some (ss, ct) => return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st₂.prfCache)
      | some (_, b₂) => f₂ b₂ : StateT σ₂ ProbComp _).run s₂ >>= fun p => k₂ p.1 p.2) := by
  obtain ⟨_, hFind, _⟩ := spkRel_meta_agree hMeta hR.spkBundles
  have hF := hFind (fun _ b => bu.pqspkB == b.pqPk) fun _ a b hab => by rw [(hMeta a b hab).2.2.2.2.1]
  generalize st₁.spkBundles.find? (fun p => bu.pqspkB == p.2.pqPk) = o1 at hF ⊢
  generalize st₂.spkBundles.find? (fun p => bu.pqspkB == p.2.pqPk) = o2 at hF ⊢
  cases hF with
  | some hBR => exact hSome _ _ hBR.2
  | none =>
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine EvalDistEq.bind_right sampleBytes32 fun coins => ?_
      cases P.kemEncaps bu.pqspkB coins with
      | none => simp only [StateT.run_pure, pure_bind]; exact hk none none s₁ s₂ (Or.inl ⟨rfl, rfl, hR.cache⟩)
      | some pair => simp only [StateT.run_pure, pure_bind]; exact hk _ _ s₁ s₂ (Or.inr ⟨pair.2, _, st₁.prfCache, st₂.prfCache, rfl, rfl, hR.cache⟩)

private theorem simulateQ_coreRel_fin {S : Setup} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {roMode allowRevealDh hybridCheck secb : Bool} {σ₁ σ₂ : Type}
    {RelSpk : ActiveSpk → ActiveSpk → Prop}
    {RelCache : List ActivePrfEntry → σ₁ → List ActivePrfEntry → σ₂ → Prop}
    (hMeta : SpkMetaAgree RelSpk)
    (hRev : ∀ a b, RelSpk a b → RelSpk { a with revealed := true } { b with revealed := true })
    {gen₁ : GenPlug S σ₁} {gen₂ : GenPlug S σ₂}
    {init₁ : InitPlug S σ₁} {init₂ : InitPlug S σ₂}
    {dec₁ : DecPlug S σ₁} {dec₂ : DecPlug S σ₂}
    (s₁ : σ₁) (s₂ : σ₂) (hCa0 : RelCache [] s₁ [] s₂)
    (hGenStep : ∀ st₁ s₁ st₂ s₂, CoreRel RelSpk RelCache st₁ s₁ st₂ s₂ →
      GenStepRel (α := Bool) RelSpk RelCache gen₁ gen₂ st₁ st₂ s₁ s₂)
    (hInitStep : ∀ st₁ s₁ st₂ s₂, CoreRel RelSpk RelCache st₁ s₁ st₂ s₂ →
      InitStepRel (α := Bool) RelCache init₁ init₂ st₁ st₂ s₁ s₂)
    (hDecStep : ∀ st₁ s₁ st₂ s₂, CoreRel RelSpk RelCache st₁ s₁ st₂ s₂ →
      DecStepRel (α := Bool) RelSpk RelCache dec₁ dec₂ st₁ st₂ s₁ s₂)
    (oa : OracleComp (unifSpec + keyIndSpec S) Bool) :
    ((simulateQ (activeDispatchImpl P roMode allowRevealDh gen₁ init₁ dec₁) oa).run
      (ActiveCoreState.empty S secb, s₁) >>= activeFin hybridCheck secb) =ᵈ
    ((simulateQ (activeDispatchImpl P roMode allowRevealDh gen₂ init₂ dec₂) oa).run
      (ActiveCoreState.empty S secb, s₂) >>= activeFin hybridCheck secb) :=
  simulateQ_coreRel_eq (RelSpk := RelSpk) (RelCache := RelCache) hP hMeta hRev hGenStep hInitStep hDecStep
    oa (ActiveCoreState.empty S secb) (ActiveCoreState.empty S secb) s₁ s₂
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hCa0, List.Forall₂.nil⟩
    (fun a st _ => if activeAllTestedClean hybridCheck st then pure (a == secb) else $ᵗ Bool)
    (fun a st _ => if activeAllTestedClean hybridCheck st then pure (a == secb) else $ᵗ Bool)
    (fun _ _ _ _ _ hR => by rw [coreRel_allTestedClean hMeta hR hybridCheck])

private theorem genNorm_lift_eq {S : Setup} (P : Primitives) (M_send bStar : Nat) :
    (fun _ : ActiveCoreState S => (do
      let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
      let slots ← StateT.lift (genNormalSlotsLean P M_send pqPk)
      return (pqPk, pqSk, slots) : StateT Unit ProbComp _)) =
    (fun stx : ActiveCoreState S =>
      StateT.lift (if stx.spkCnt == bStar then activeGenNorm P M_send else activeGenNorm P M_send)) := by
  funext stx; ext u; cases u; simp [activeGenNorm, StateT.run_bind, StateT.run_lift]

private theorem evalDist_kemHybrid_pull_bStar {S : Setup} {P : Primitives} {b : QueryBudget}
    (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S) (bStar kCut : Nat) :
    activeKemHybridExp S P b roMode allowRevealDh hybridCheck A kCut =ᵈ
      (activeGenNorm P (activeMSend S b) >>= fun p => $ᵗ Bool >>= fun secb =>
        (simulateQ (activeDispatchAt P (activeMSend S b) roMode allowRevealDh bStar (pure p)
          (activeKemInitPlug P (activeMSend S b) kCut) (activeKemDecPlug P (activeMSend S b) kCut)) A.run).run
            (ActiveCoreState.empty S secb, ()) >>= activeFin hybridCheck secb) := by
  set M_send := activeMSend S b
  unfold activeKemHybridExp
  refine (EvalDistEq.bind_right ($ᵗ Bool) fun secb => ?_).trans
    (evalDistEq_bind_bind_swap ($ᵗ Bool) (activeGenNorm P M_send) _)
  unfold activeKemHybridImpl
  rw [drop_unit_activeDispatch P roMode allowRevealDh _
      (fun stx => StateT.lift (if stx.spkCnt == bStar then activeGenNorm P M_send else activeGenNorm P M_send))
      (activeKemInitPlug P M_send kCut) (activeKemDecPlug P M_send kCut) (fun q st => by
        simp only [StateT.run_mk, activeKemHybridStep]
        exact congrArg (fun g => (activeDispatch P roMode allowRevealDh g
          (activeKemInitPlug P M_send kCut) (activeKemDecPlug P M_send kCut) q st).run () >>= fun p => pure p.1)
          (genNorm_lift_eq (S := S) P M_send bStar))
      A.run (ActiveCoreState.empty S secb)]
  exact (evalDist_pull_at_bStar P roMode allowRevealDh bStar (activeGenNorm P M_send)
    (activeGenNorm P M_send) (activeGenNorm P M_send) pure (by simp [bind_pure])
    (activeKemInitPlug P M_send kCut) (activeKemDecPlug P M_send kCut)
    A.run (ActiveCoreState.empty S secb) () (Nat.zero_le bStar) (activeFin hybridCheck secb)).symm

private theorem evalDist_kemChalRun_pull_bStar {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool)
    (A : KeyIndAdversary S) {bStar sStar : Nat} (hsStar : sStar < activeMSend S b) (bBit : Bool) :
    activeKemChalRun S P b roMode allowRevealDh hybridCheck A bStar sStar bBit =ᵈ
      (activeGenNorm P (activeMSend S b) >>= fun (pkStar, skStar, slotsN) =>
        let slStar := (slotsN.find? fun (sl : ActiveKemSlot) => sl.sIdx == sStar).getD dummySlot
        $ᵗ Bool >>= fun secb =>
          (simulateQ (activeDispatchAt P (activeMSend S b) roMode allowRevealDh bStar
            (pure (pkStar, [], patchChalSlots bBit sStar slotsN))
            (activeKemInitPlug P (activeMSend S b) (bStar * activeMSend S b + sStar + 1))
            (activeKemChalDecPlug P (activeMSend S b) bStar (bStar * activeMSend S b + sStar + 1) skStar slStar.ct))
            A.run).run (ActiveCoreState.empty S secb, ()) >>= activeFin hybridCheck secb) := by
  set M_send := activeMSend S b
  set k1 := bStar * M_send + sStar + 1
  unfold activeKemChalRun; simp only [activeGenNorm, bind_assoc, pure_bind]
  refine evalDistEq_bind_right_of_mem_support (sampleKemKeyGen P) fun (pkStar, skStar) hPkSk => ?_
  have hPkLen := kemKeyGen_pk_len hP hPkSk
  have hSplit := (evalDist_genNormalSlots_eq_chalSplit hP hPkLen hsStar bBit).bind_left
    (fun (ctStar, _, slotsC) => $ᵗ Bool >>= fun secb =>
      (simulateQ (activeDispatchAt P M_send roMode allowRevealDh bStar (pure (pkStar, [], slotsC))
        (activeKemInitPlug P M_send k1) (activeKemChalDecPlug P M_send bStar k1 skStar ctStar)) A.run).run
          (ActiveCoreState.empty S secb, ()) >>= activeFin hybridCheck secb)
  refine EvalDistEq.trans ?_ (hSplit.trans (by simp only [bind_assoc, pure_bind]; exact EvalDistEq.refl _))
  simp only [bind_assoc]
  refine evalDistEq_bind_right_of_mem_support sampleCoins32 fun rStar hR => ?_
  have hSome := hP.kemEncaps_isSome pkStar rStar hPkLen (length_of_mem_support_sampleBytes32 hR)
  cases hEnc : P.kemEncaps pkStar rStar with
  | none => simp [hEnc] at hSome
  | some pair =>
      rcases pair with ⟨ss0, ctStar⟩; dsimp only; simp only [bind_assoc]
      refine EvalDistEq.bind_right sampleBytes32 fun ss1 => ?_
      set ssStar := if bBit then ss0 else ss1
      simp only [pure_bind]
      refine (EvalDistEq.bind_right ($ᵗ Bool) fun secb => ?_).trans
        (evalDistEq_bind_bind_swap ($ᵗ Bool) (genChalSlotsLean P M_send pkStar ctStar ssStar sStar) _)
      have hGenEq :
          (fun st' : ActiveCoreState S => (do
            if st'.spkCnt == bStar then
              let slots ← StateT.lift (genChalSlotsLean P M_send pkStar ctStar ssStar sStar)
              return (pkStar, [], slots)
            else
              let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
              let slots ← StateT.lift (genNormalSlotsLean P M_send pqPk)
              return (pqPk, pqSk, slots) : StateT Unit ProbComp _)) =
          (fun stx : ActiveCoreState S => StateT.lift (if stx.spkCnt == bStar then
            genChalSlotsLean P M_send pkStar ctStar ssStar sStar >>= fun slotsC => pure (pkStar, [], slotsC)
          else activeGenNorm P M_send)) := by
        funext stx; cases stx.spkCnt == bStar <;>
          (ext u; cases u; simp [activeGenNorm, StateT.run_bind, StateT.run_lift])
      unfold activeKemChalImpl
      rw [drop_unit_activeDispatch P roMode allowRevealDh _
          (fun stx => StateT.lift (if stx.spkCnt == bStar then
            genChalSlotsLean P M_send pkStar ctStar ssStar sStar >>= fun slotsC => pure (pkStar, [], slotsC)
          else activeGenNorm P M_send))
          (activeKemInitPlug P M_send k1)
          (activeKemChalDecPlug P M_send bStar k1 skStar ctStar) (fun q st => by
            simp only [StateT.run_mk, activeKemChalStep, map_eq_bind_pure_comp, Function.comp_def]
            exact congrArg (fun g => (activeDispatch P roMode allowRevealDh g
              (activeKemInitPlug P M_send k1) (activeKemChalDecPlug P M_send bStar k1 skStar ctStar) q st).run () >>=
              fun p => pure p.1) hGenEq)
          A.run (ActiveCoreState.empty S secb)]
      exact (evalDist_pull_at_bStar P roMode allowRevealDh bStar
        (genChalSlotsLean P M_send pkStar ctStar ssStar sStar) (activeGenNorm P M_send)
        (genChalSlotsLean P M_send pkStar ctStar ssStar sStar >>= fun slotsC => pure (pkStar, [], slotsC))
        (fun slotsC => pure (pkStar, [], slotsC)) (EvalDistEq.refl _)
        (activeKemInitPlug P M_send k1) (activeKemChalDecPlug P M_send bStar k1 skStar ctStar)
        A.run (ActiveCoreState.empty S secb) () (Nat.zero_le bStar) (activeFin hybridCheck secb)).symm

/-! ### Hop 2: KEM IND-CCA2 (`activeKemHybridExp ... 0` to `activeKemHybridExp ... M`) -/

private theorem patchChalSlots_sIdx_ct (bBit : Bool) (sStar : Nat) (slots : List ActiveKemSlot) :
    (∀ sl ∈ slots, (if sl.sIdx == sStar then
        let ss := if bBit then sl.ss0 else sl.randSs
        ActiveKemSlot.mk sl.sIdx sl.ct ss ss else sl).sIdx = sl.sIdx) ∧
    (∀ sl ∈ slots, (if sl.sIdx == sStar then
        let ss := if bBit then sl.ss0 else sl.randSs
        ActiveKemSlot.mk sl.sIdx sl.ct ss ss else sl).ct = sl.ct) := by
  constructor <;> (intro sl _; split_ifs <;> rfl)

private theorem patchChalSlots_find? (bBit : Bool) (sStar sIdx : Nat) (slots : List ActiveKemSlot) :
    (patchChalSlots bBit sStar slots).find? (fun sl => sl.sIdx == sIdx) =
      (slots.find? fun sl => sl.sIdx == sIdx).map
        (fun sl => if sl.sIdx == sStar then
          let ss := if bBit then sl.ss0 else sl.randSs
          ⟨sl.sIdx, sl.ct, ss, ss⟩ else sl) := by
  unfold patchChalSlots; rw [List.find?_map]; congr 2; funext sl; dsimp only [Function.comp_def]; split_ifs <;> rfl

/-- Exact equality `activeKemChalRun ... bStar sStar false =ᵈ activeKemHybridExp ... (k + 1)`. -/
private theorem evalDist_activeKemChalRun_false_eq_hybrid {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S)
    {bStar sStar : Nat} (hsStar : sStar < activeMSend S b) :
    activeKemChalRun S P b roMode allowRevealDh hybridCheck A bStar sStar false =ᵈ
      activeKemHybridExp S P b roMode allowRevealDh hybridCheck A (bStar * activeMSend S b + sStar + 1) := by
  refine (evalDist_kemChalRun_pull_bStar hP roMode allowRevealDh hybridCheck A hsStar false).trans ?_
  refine EvalDistEq.trans ?_ (evalDist_kemHybrid_pull_bStar roMode allowRevealDh hybridCheck A bStar (bStar * activeMSend S b + sStar + 1)).symm
  set M_send := activeMSend S b; set k1 := bStar * M_send + sStar + 1
  refine evalDistEq_bind_right_of_mem_support (activeGenNorm P M_send) fun ⟨pkStar, skStar, slotsN⟩ hSupp => ?_
  obtain ⟨_, _, hNdN, hAllN⟩ := activeGenNorm_support hP hSupp
  obtain ⟨slStar, hStarMem, hStarIdx, hFindStar⟩ := hAllN sStar hsStar
  refine EvalDistEq.bind_right ($ᵗ Bool) fun secb => ?_
  let RelSpk : ActiveSpk → ActiveSpk → Prop := fun bC bH =>
    (bC.bIdx ≠ bStar ∧ bC = bH) ∨
    (bC.bIdx = bStar ∧ bH = { bC with pqSk := skStar, revSlots := slotsN } ∧
      bC.revSlots = patchChalSlots false sStar slotsN)
  have hMeta : SpkMetaAgree RelSpk := by
    rintro a b (⟨_, rfl⟩ | ⟨_, rfl, _⟩) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hRev : ∀ a b, RelSpk a b → RelSpk { a with revealed := true } { b with revealed := true } := by
    rintro a b (⟨hNe, rfl⟩ | ⟨hB, rfl, hSl⟩)
    · exact Or.inl ⟨hNe, rfl⟩
    · exact Or.inr ⟨hB, by cases a; rfl, hSl⟩
  have hPatchFSB : ∀ ct, activeFirstSlotBelow M_send (patchChalSlots false sStar slotsN) bStar k1 ct =
      (activeFirstSlotBelow M_send slotsN bStar k1 ct).map
        (fun sl => if sl.sIdx == sStar then ⟨sl.sIdx, sl.ct, sl.randSs, sl.randSs⟩ else sl) := fun ct =>
    firstSlotBelow_map_eq_of_preserve _ (patchChalSlots_sIdx_ct false sStar slotsN).1 (patchChalSlots_sIdx_ct false sStar slotsN).2 ct
  have hRandPres : ∀ sl : ActiveKemSlot,
      (if sl.sIdx == sStar then ActiveKemSlot.mk sl.sIdx sl.ct sl.randSs sl.randSs else sl).randSs = sl.randSs :=
    fun _ => by split_ifs <;> rfl
  simp only [hFindStar, Option.getD_some, activeDispatchAt]
  refine simulateQ_coreRel_fin (RelSpk := RelSpk) (RelCache := fun c1 _ c2 _ => c1 = c2) hP hMeta hRev () () rfl ?_ ?_ ?_ A.run
  · intro st₁ _ st₂ _ hR k₁ k₂ hk
    dsimp only; rw [hR.spkCnt]; by_cases hB : st₂.spkCnt = bStar
    · simp only [hB, beq_self_eq_true, ↓reduceIte, StateT.run_lift, pure_bind]
      exact hk pkStar [] skStar (patchChalSlots false sStar slotsN) slotsN () ()
        (fun _ _ _ => Or.inr ⟨hR.spkCnt ▸ hB, by simp [hR.spkCnt], rfl⟩) hR.cache
    · simp only [beq_false_of_ne hB, Bool.false_eq_true, ↓reduceIte, StateT.run_lift, bind_assoc, pure_bind]
      exact EvalDistEq.bind_right (activeGenNorm P M_send) fun ⟨pqPk, pqSk, slots⟩ =>
        hk pqPk pqSk pqSk slots slots () () (fun _ _ _ => by rw [hR.spkCnt]; exact Or.inl ⟨hB, rfl⟩) hR.cache
  · intro st₁ _ st₂ _ hR bu dh1 dh2 dh3 dh4? k₁ k₂ _ _ _ _ hk
    simp only [activeKemInitPlug, hR.sendCnt]
    refine initPlug_match_spk hMeta hR hk fun bC bH hSpkRel => ?_
    have hCa : st₁.prfCache = st₂.prfCache := hR.cache; simp only [hCa]
    rcases hSpkRel with ⟨_, rfl⟩ | ⟨hBC, rfl, hSlC⟩
    · cases bC.revSlots.find? fun sl => sl.sIdx == st₂.sendCnt with
      | none => simp only [StateT.run_pure, pure_bind]; exact hk none none () () (Or.inl ⟨rfl, rfl, hCa⟩)
      | some slot => simp only [StateT.run_pure, pure_bind]; exact hk _ _ () () (Or.inr ⟨slot.ct, _, st₂.prfCache, st₂.prfCache, rfl, rfl, rfl⟩)
    · simp only [hBC, hSlC, patchChalSlots_find?, Bool.false_eq_true, ↓reduceIte]
      cases hFS : slotsN.find? fun sl => sl.sIdx == st₂.sendCnt with
      | none => simp only [Option.map_none, StateT.run_pure, pure_bind]; exact hk none none () () (Or.inl ⟨rfl, rfl, hCa⟩)
      | some slot =>
          have hCtEq : (if slot.sIdx == sStar then ActiveKemSlot.mk slot.sIdx slot.ct slot.randSs slot.randSs else slot).ct = slot.ct := by split_ifs <;> rfl
          simp only [Option.map_some, hCtEq, hPatchFSB]
          cases hHit : activeFirstSlotBelow M_send slotsN bStar k1 slot.ct with
          | some _ =>
              simp only [Option.map_some, hRandPres, StateT.run_pure, pure_bind]
              exact hk _ _ () () (Or.inr ⟨slot.ct, _, st₂.prfCache, st₂.prfCache, rfl, rfl, rfl⟩)
          | none =>
              have hNeS : slot.sIdx ≠ sStar := fun hEqS => by
                have hSame := slot_mem_uniq_sIdx hNdN (List.mem_of_find?_eq_some hFS) hStarMem (hEqS.trans hStarIdx.symm)
                subst hSame; have hN := List.find?_eq_none.mp hHit slot (List.mem_reverse.mpr hStarMem)
                simp [k1, hStarIdx] at hN
              simp only [Option.map_none, beq_false_of_ne hNeS, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
              exact hk _ _ () () (Or.inr ⟨slot.ct, _, st₂.prfCache, st₂.prfCache, rfl, rfl, rfl⟩)
  · intro st₁ _ st₂ _ hR bC bH hdr dh1 dh2 dh3 dh4? k₁ k₂ hSpkRel hCtLen _ _ _ _ hk
    have hCa : st₁.prfCache = st₂.prfCache := hR.cache
    simp only [activeKemChalDecPlug, activeKemDecPlug, hCa]
    rcases hSpkRel with ⟨hNe, rfl⟩ | ⟨hBC, rfl, hSlC⟩
    · simp only [beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte]
      cases activeFirstSlotBelow M_send bC.revSlots bC.bIdx k1 hdr.kemCt with
      | some _ => simp only [StateT.run_pure, pure_bind]; exact hk _ st₂.prfCache st₂.prfCache () () rfl
      | none => cases P.kemDecaps bC.pqSk hdr.kemCt <;> (simp only [StateT.run_pure, pure_bind]; exact hk _ st₂.prfCache st₂.prfCache () () rfl)
    · simp only [hBC, hSlC, beq_self_eq_true, ↓reduceIte, hPatchFSB]
      cases hHit : activeFirstSlotBelow M_send slotsN bStar k1 hdr.kemCt with
      | some _ => simp only [Option.map_some, hRandPres, StateT.run_pure, pure_bind]; exact hk _ st₂.prfCache st₂.prfCache () () rfl
      | none =>
          have hNeCt : hdr.kemCt ≠ slStar.ct := fun hEqCt => by
            have hN := List.find?_eq_none.mp hHit slStar (List.mem_reverse.mpr hStarMem)
            simp [k1, hStarIdx, hEqCt] at hN
          have hGuard : ((hdr.kemCt == slStar.ct) || (hdr.kemCt.length != kyberCtLen)) = false := by
            simp [beq_false_of_ne hNeCt, hCtLen]
          simp only [Option.map_none, hGuard, Bool.false_eq_true, ↓reduceIte]
          cases P.kemDecaps skStar hdr.kemCt <;> (simp only [StateT.run_pure, pure_bind]; exact hk _ st₂.prfCache st₂.prfCache () () rfl)

private theorem firstSlotBelow_other_bIdx_eq {M_send bStar sStar bIdx : Nat}
    {slList : List ActiveKemSlot} (hsStar : sStar < M_send) (hNe : bIdx ≠ bStar)
    (hO : slList.map (·.sIdx) = (List.range M_send).reverse) (ct : Bytes) :
    activeFirstSlotBelow M_send slList bIdx (bStar * M_send + sStar) ct =
      activeFirstSlotBelow M_send slList bIdx (bStar * M_send + sStar + 1) ct := by
  unfold activeFirstSlotBelow
  have hGo : ∀ l : List ActiveKemSlot, (∀ sl ∈ l, sl.sIdx < M_send) →
      l.find? (fun sl => decide (bIdx * M_send + sl.sIdx < bStar * M_send + sStar) && (ct == sl.ct)) =
      l.find? (fun sl => decide (bIdx * M_send + sl.sIdx < bStar * M_send + sStar + 1) && (ct == sl.ct)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
        have hx := hl x List.mem_cons_self
        have hIff : (bIdx * M_send + x.sIdx < bStar * M_send + sStar) ↔
            (bIdx * M_send + x.sIdx < bStar * M_send + sStar + 1) := by
          have hNeLin : bIdx * M_send + x.sIdx ≠ bStar * M_send + sStar :=
            fun hEq => hNe (lin_idx_inj hx hsStar hEq).1
          omega
        simp only [List.find?_cons, decide_eq_decide.mpr hIff]
        cases decide (bIdx * M_send + x.sIdx < bStar * M_send + sStar + 1) && (ct == x.ct)
        · exact ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        · rfl
  exact hGo slList.reverse fun sl hsl => slot_sIdx_lt_of_ord hO (List.mem_reverse.mp hsl)

/-- Tight coupling for `bBit = true`: `H_k` and `activeKemChalRun ... bStar sStar true` agree
identically outside `badAtFirstSlot P skStar slotsN sStar`. -/
private theorem boolDist_activeKemHybrid_chalRun_true_le {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S)
    {bStar sStar : Nat} (hsStar : sStar < activeMSend S b) :
    𝒟[activeKemHybridExp S P b roMode allowRevealDh hybridCheck A (bStar * activeMSend S b + sStar)].boolDist
      𝒟[activeKemChalRun S P b roMode allowRevealDh hybridCheck A bStar sStar true] ≤
    𝒟[do
        let (pkStar, skStar) ← sampleKemKeyGen P
        let slots ← genNormalSlotsLean P (activeMSend S b) pkStar
        pure (badAtFirstSlot P skStar slots sStar)] {true} := by
  rw [(evalDist_kemHybrid_pull_bStar roMode allowRevealDh hybridCheck A bStar (bStar * activeMSend S b + sStar)).evalDist_eq,
    (evalDist_kemChalRun_pull_bStar hP roMode allowRevealDh hybridCheck A hsStar true).evalDist_eq]
  set M_send := activeMSend S b
  let k0 := bStar * M_send + sStar; let k1 := bStar * M_send + sStar + 1
  have hBadEq : 𝒟[do
      let (pkStar, skStar) ← sampleKemKeyGen P
      let slots ← genNormalSlotsLean P M_send pkStar
      pure (badAtFirstSlot P skStar slots sStar)] {true} =
      𝒟[activeGenNorm P M_send >>= fun p => pure (badAtFirstSlot P p.2.1 p.2.2 sStar)] {true} := by
    simp [activeGenNorm]
  rw [hBadEq]
  refine boolDist_le_pr_of_eq_on_good (activeGenNorm P M_send) (fun p => badAtFirstSlot P p.2.1 p.2.2 sStar) _ _ ?_
  rintro ⟨pk', sk', slots'⟩ hSupp hGood
  obtain ⟨_, hOrdN, _, hAllN⟩ := activeGenNorm_support hP hSupp
  obtain ⟨slStar, hStarMem, hStarIdx, hFindStar⟩ := hAllN sStar hsStar
  have hGoodImp : (∀ sl ∈ slots', sl.sIdx < sStar → sl.ct ≠ slStar.ct) →
      ∀ sl ∈ slots', sl.ct = slStar.ct → P.kemDecaps sk' sl.ct = some sl.ss0 := fun hNoEarly sl hSlMem hSlCt => by
    unfold badAtFirstSlot at hGood; rw [hFindStar] at hGood
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', List.any_eq_true, List.any_eq_false,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hGood
    rcases hGood with ⟨slE, hEMem, hELt, hECt⟩ | hNoFail
    · exact absurd hECt (hNoEarly slE hEMem hELt)
    · have hNF := hNoFail sl hSlMem; simp only [hSlCt, true_and, ne_eq, not_not] at hNF; rw [hSlCt]; exact hNF
  simp only [hFindStar, Option.getD_some, activeDispatchAt]
  refine (EvalDistEq.bind_right ($ᵗ Bool) fun secb => ?_).evalDist_eq
  let RelSpk : ActiveSpk → ActiveSpk → Prop := fun bH bC =>
    (bH.bIdx ≠ bStar ∧ bH = bC ∧ bH.revSlots.map (·.sIdx) = (List.range M_send).reverse) ∨
    (bH.bIdx = bStar ∧ bC = { bH with pqSk := [], revSlots := patchChalSlots true sStar slots' } ∧
      bH.pqSk = sk' ∧ bH.revSlots = slots')
  have hMeta : SpkMetaAgree RelSpk := by
    rintro a b (⟨_, rfl, _⟩ | ⟨_, rfl, _⟩) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hRev : ∀ a b, RelSpk a b → RelSpk { a with revealed := true } { b with revealed := true } := by
    rintro a b (⟨hNe, rfl, hO⟩ | ⟨hB, rfl, hSk, hSl⟩)
    · exact Or.inl ⟨hNe, rfl, hO⟩
    · exact Or.inr ⟨hB, by cases a; rfl, hSk, hSl⟩
  have hPatchFSB : ∀ ct, activeFirstSlotBelow M_send (patchChalSlots true sStar slots') bStar (bStar * M_send + sStar + 1) ct =
      (activeFirstSlotBelow M_send slots' bStar (bStar * M_send + sStar + 1) ct).map
        (fun sl => if sl.sIdx == sStar then ⟨sl.sIdx, sl.ct, sl.ss0, sl.ss0⟩ else sl) := fun ct =>
    firstSlotBelow_map_eq_of_preserve _ (patchChalSlots_sIdx_ct true sStar slots').1 (patchChalSlots_sIdx_ct true sStar slots').2 ct
  have hHitLt : ∀ {ct : Bytes} {hit : ActiveKemSlot},
      activeFirstSlotBelow M_send slots' bStar k0 ct = some hit → hit.sIdx < sStar := fun {ct} {_} hHit0 => by
    have hP' := List.find?_some (p := fun (sl : ActiveKemSlot) => decide (bStar * M_send + sl.sIdx < k0) && (ct == sl.ct)) hHit0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hP'; omega
  have hNoEarly : ∀ {ct : Bytes}, activeFirstSlotBelow M_send slots' bStar k0 ct = none → ct = slStar.ct →
      ∀ sl ∈ slots', sl.sIdx < sStar → sl.ct ≠ slStar.ct := fun hHit0 hCtStar sl hM hLt hEq => by
    have hN := List.find?_eq_none.mp hHit0 sl (List.mem_reverse.mpr hM)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and] at hN; exact hN (by omega) (hCtStar.trans hEq.symm)
  refine simulateQ_coreRel_fin (RelSpk := RelSpk) (RelCache := fun c1 _ c2 _ => c1 = c2) hP hMeta hRev () () rfl ?_ ?_ ?_ A.run
  · intro st₁ ⟨⟩ st₂ ⟨⟩ hR k₁ k₂ hk
    dsimp only; rw [hR.spkCnt]; by_cases hB : st₂.spkCnt = bStar
    · simp only [hB, beq_self_eq_true, ↓reduceIte, StateT.run_lift, pure_bind]
      exact hk pk' sk' [] slots' (patchChalSlots true sStar slots') () ()
        (fun _ _ _ => Or.inr ⟨hR.spkCnt ▸ hB, by simp [hR.spkCnt], rfl, rfl⟩) hR.cache
    · simp only [beq_false_of_ne hB, Bool.false_eq_true, ↓reduceIte, StateT.run_lift, bind_assoc, pure_bind]
      refine evalDistEq_bind_right_of_mem_support (activeGenNorm P M_send) fun ⟨pqPk, pqSk, slots⟩ hp => ?_
      exact hk pqPk pqSk pqSk slots slots () ()
        (fun _ _ _ => by rw [hR.spkCnt]; exact Or.inl ⟨hB, rfl, (activeGenNorm_support hP hp).2.1⟩) hR.cache
  · intro st₁ ⟨⟩ st₂ ⟨⟩ hR bu dh1 dh2 dh3 dh4? k₁ k₂ _ _ _ _ hk
    simp only [activeKemInitPlug, hR.sendCnt]
    refine initPlug_match_spk hMeta hR hk fun bH bC hSpkRel => ?_
    have hCa : st₁.prfCache = st₂.prfCache := hR.cache; simp only [hCa]
    rcases hSpkRel with ⟨hNe, rfl, hO⟩ | ⟨hBH, rfl, _, hSlH⟩
    · cases bH.revSlots.find? fun sl => sl.sIdx == st₂.sendCnt with
      | none => simp only [StateT.run_pure, pure_bind]; exact hk none none () () (Or.inl ⟨rfl, rfl, hCa⟩)
      | some slot =>
          dsimp only; rw [firstSlotBelow_other_bIdx_eq hsStar hNe hO slot.ct]
          simp only [StateT.run_pure, pure_bind]
          exact hk _ _ () () (Or.inr ⟨slot.ct, _, st₂.prfCache, st₂.prfCache, rfl, rfl, rfl⟩)
    · simp only [hBH, hSlH, patchChalSlots_find?, ↓reduceIte]
      cases hFS : slots'.find? fun sl => sl.sIdx == st₂.sendCnt with
      | none => simp only [Option.map_none, StateT.run_pure, pure_bind]; exact hk none none () () (Or.inl ⟨rfl, rfl, hCa⟩)
      | some slot =>
          have hSlotMem := List.mem_of_find?_eq_some hFS
          have hCtEq : (if slot.sIdx == sStar then ActiveKemSlot.mk slot.sIdx slot.ct slot.ss0 slot.ss0 else slot).ct = slot.ct := by split_ifs <;> rfl
          have hSs0Eq : (if slot.sIdx == sStar then ActiveKemSlot.mk slot.sIdx slot.ct slot.ss0 slot.ss0 else slot).ss0 = slot.ss0 := by split_ifs <;> rfl
          simp only [Option.map_some, hCtEq, hPatchFSB, firstSlotBelow_step_same_or_hit hOrdN hStarMem hStarIdx slot.ct]
          cases hHit0 : activeFirstSlotBelow M_send slots' bStar k0 slot.ct with
          | some hit =>
              simp only [Option.map_some, beq_false_of_ne (Nat.ne_of_lt (hHitLt hHit0)), Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
              exact hk _ _ () () (Or.inr ⟨slot.ct, _, st₂.prfCache, st₂.prfCache, rfl, rfl, rfl⟩)
          | none =>
              cases hEqCt : slot.ct == slStar.ct with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none, hSs0Eq, StateT.run_pure, pure_bind]
                  exact hk _ _ () () (Or.inr ⟨slot.ct, _, st₂.prfCache, st₂.prfCache, rfl, rfl, rfl⟩)
              | true =>
                  have hCtStar : slot.ct = slStar.ct := beq_iff_eq.mp hEqCt
                  have hDec1 := hGoodImp (hNoEarly hHit0 hCtStar) slot hSlotMem hCtStar
                  have hDec2 := hGoodImp (hNoEarly hHit0 hCtStar) slStar hStarMem rfl
                  rw [hCtStar] at hDec1
                  simp only [↓reduceIte, Option.map_some, hStarIdx, beq_self_eq_true,
                    Option.some.inj (hDec1.symm.trans hDec2), StateT.run_pure, pure_bind]
                  exact hk _ _ () () (Or.inr ⟨slot.ct, _, st₂.prfCache, st₂.prfCache, rfl, rfl, rfl⟩)
  · intro st₁ ⟨⟩ st₂ ⟨⟩ hR bH bC hdr dh1 dh2 dh3 dh4? k₁ k₂ hSpkRel hCtLen _ _ _ _ hk
    have hCa : st₁.prfCache = st₂.prfCache := hR.cache
    simp only [activeKemDecPlug, activeKemChalDecPlug, hCa]
    rcases hSpkRel with ⟨hNe, rfl, hO⟩ | ⟨hBH, rfl, hSkH, hSlH⟩
    · simp only [beq_false_of_ne hNe, Bool.false_eq_true, ↓reduceIte, firstSlotBelow_other_bIdx_eq hsStar hNe hO hdr.kemCt]
      cases activeFirstSlotBelow M_send bH.revSlots bH.bIdx k1 hdr.kemCt with
      | some _ => simp only [StateT.run_pure, pure_bind]; exact hk _ st₂.prfCache st₂.prfCache () () rfl
      | none => cases P.kemDecaps bH.pqSk hdr.kemCt <;> (simp only [StateT.run_pure, pure_bind]; exact hk _ st₂.prfCache st₂.prfCache () () rfl)
    · simp only [hBH, hSkH, hSlH, beq_self_eq_true, ↓reduceIte, hPatchFSB,
        firstSlotBelow_step_same_or_hit hOrdN hStarMem hStarIdx hdr.kemCt]
      cases hHit0 : activeFirstSlotBelow M_send slots' bStar k0 hdr.kemCt with
      | some hit =>
          simp only [Option.map_some, beq_false_of_ne (Nat.ne_of_lt (hHitLt hHit0)), Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
          exact hk _ st₂.prfCache st₂.prfCache () () rfl
      | none =>
          cases hEqCt : hdr.kemCt == slStar.ct with
          | false =>
              have hLenB : (hdr.kemCt.length != kyberCtLen) = false := by simp [hCtLen]
              simp only [hLenB, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Option.map_none]
              cases P.kemDecaps sk' hdr.kemCt <;> (simp only [StateT.run_pure, pure_bind]; exact hk _ st₂.prfCache st₂.prfCache () () rfl)
          | true =>
              have hCtStar : hdr.kemCt = slStar.ct := beq_iff_eq.mp hEqCt
              simp only [↓reduceIte, Option.map_some, hStarIdx, beq_self_eq_true, hCtStar,
                hGoodImp (hNoEarly hHit0 hCtStar) slStar hStarMem rfl, StateT.run_pure, pure_bind]
              exact hk _ st₂.prfCache st₂.prfCache () () rfl

private theorem sum_fin_mul_mod (M_spk M_send : Nat) (f : Nat → ℝ≥0∞) :
    (∑ k : Fin (M_spk * M_send), f (k.val % M_send)) =
      (M_spk : ℝ≥0∞) * (∑ s ∈ Finset.range M_send, f s) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k % M_send))]
  induction M_spk with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have hMod : (∑ i ∈ Finset.range M_send, f ((m * M_send + i) % M_send)) = ∑ s ∈ Finset.range M_send, f s :=
        Finset.sum_congr rfl fun i hi => by
          rw [Finset.mem_range] at hi; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
      rw [hMod, Nat.cast_succ, add_mul, one_mul]

private theorem boolDist_sampleFin_eq_game_bias {M : Nat} [NeZero M] (run : Fin M → Bool → ProbComp Bool)
    (gameExp : ProbComp Bool)
    (hGame : gameExp =ᵈ (do let bBit ← $ᵗ Bool; let k ← sampleFin M; let z ← run k bBit; pure (z == bBit))) :
    𝒟[sampleFin M >>= fun k => run k true].boolDist 𝒟[sampleFin M >>= fun k => run k false] =
      𝒟[gameExp].boolBias := by
  have hAvg : (do let bBit ← $ᵗ Bool; let k ← sampleFin M; let z ← run k bBit; pure (z == bBit)) =
      (do let bBit ← $ᵗ Bool
          let z ← if bBit then sampleFin M >>= fun k => run k true else sampleFin M >>= fun k => run k false
          pure (z == bBit)) :=
    bind_congr fun bBit => by cases bBit <;> simp
  rw [hGame.evalDist_eq, hAvg]
  exact (boolBias_bind_uniformBool_beq_eq_boolDist _ _).symm

/-- **Hop 2 (`KemIndCca`):** For any bounded adversary `A` with `0 < activeMSpk S b` and
`0 < activeMSend S b`,
`𝒟[H_0].boolDist 𝒟[H_M] ≤ (M_spk * M_send) * KemIndCca P (dslKemCcaAdv ...) + (M_spk * M_send) * δ`. -/
theorem active_hop2_kemCca_bound {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) {δ : ℝ≥0∞} (hδ : KemDeltaCorrect P δ)
    (roMode allowRevealDh hybridCheck : Bool) (A : BoundedAdv (KeyIndAdversary S) b)
    (hSpkPos : 0 < activeMSpk S b) (hSendPos : 0 < activeMSend S b) :
    let M := activeMSpk S b * activeMSend S b
    𝒟[activeKemHybridExp S P b roMode allowRevealDh hybridCheck A.1 0].boolDist
      𝒟[activeKemHybridExp S P b roMode allowRevealDh hybridCheck A.1 M] ≤
      (M : ℝ≥0∞) * KemIndCca P (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1) +
        (M : ℝ≥0∞) * δ := by
  set M_spk := activeMSpk S b; set M_send := activeMSend S b; set M := M_spk * M_send
  have : NeZero M := ⟨Nat.ne_of_gt (Nat.mul_pos hSpkPos hSendPos)⟩
  let H := activeKemHybridExp S P b roMode allowRevealDh hybridCheck A.1
  let run (k : Fin M) (bBit : Bool) := activeKemChalRun S P b roMode allowRevealDh hybridCheck A.1 (k.val / M_send) (k.val % M_send) bBit
  let fEps (s : ℕ) : ℝ≥0∞ := 𝒟[do let (pk, sk) ← sampleKemKeyGen P; let sl ← genNormalSlotsLean P M_send pk; pure (badAtFirstSlot P sk sl s)] {true}
  have hDivMod : ∀ k : Fin M, k.val / M_send * M_send + k.val % M_send = k.val := fun k => by
    rw [Nat.mul_comm]; exact Nat.div_add_mod k.val M_send
  have hSum : (∑ k : Fin M, fEps (k.val % M_send)) ≤ (M : ℝ≥0∞) * δ := by
    calc (∑ k : Fin M, fEps (k.val % M_send))
        = (M_spk : ℝ≥0∞) * ∑ s ∈ Finset.range M_send, fEps s := sum_fin_mul_mod M_spk M_send fEps
      _ ≤ (M_spk : ℝ≥0∞) * ((M_send : ℝ≥0∞) * δ) := mul_le_mul' le_rfl (sum_pr_badAtFirstSlot_le hP hδ M_send)
      _ = (M : ℝ≥0∞) * δ := by simp [M, Nat.cast_mul, mul_assoc]
  have hTele := boolDist_uniformAvg_telescope_sum M H (fun k => run k true) (fun k => run k false)
    (fun k => fEps (k.val % M_send)) ((M : ℝ≥0∞) * δ)
    (fun k => by
      have hB := boolDist_activeKemHybrid_chalRun_true_le hP roMode allowRevealDh hybridCheck A.1 (bStar := k.val / M_send) (Nat.mod_lt k.val hSendPos)
      rwa [hDivMod k] at hB)
    (fun k => by
      have hEq := (evalDist_activeKemChalRun_false_eq_hybrid hP roMode allowRevealDh hybridCheck A.1 (bStar := k.val / M_send) (Nat.mod_lt k.val hSendPos)).evalDist_eq
      rwa [hDivMod k] at hEq) hSum
  have hCcaEq : 𝒟[sampleFin M >>= fun k => run k true].boolDist 𝒟[sampleFin M >>= fun k => run k false] =
      KemIndCca P (dslKemCcaAdv S b roMode allowRevealDh hybridCheck A.1) :=
    boolDist_sampleFin_eq_game_bias run _ (evalDist_kemIndCcaExp_dslKemCcaAdv (P := P) hSpkPos hSendPos roMode allowRevealDh hybridCheck A)
  rwa [hCcaEq] at hTele

/-! ## §4. Hop 3: Transition `H_M = F_0` & HKDF-PRF (`F_0` to `F_M`) -/

private structure SpkCapInv {S : Setup} (st : ActiveCoreState S) : Prop where
  spkEq : st.spkCnt = st.spkBundles.length
  spksLt : ∀ p ∈ st.spkBundles, p.1.1 < S.N_id ∧ p.1.2 < S.N_recv
  spksNd : (st.spkBundles.map Prod.fst).Nodup

private theorem spkCapInv_empty (S : Setup) (secb : Bool) :
    SpkCapInv (ActiveCoreState.empty S secb) :=
  ⟨rfl, fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩

private theorem spkCapInv_lt_tot {S : Setup} {st : ActiveCoreState S} (hInv : SpkCapInv st)
    {u : Fin S.N_id} {j : Fin S.N_recv}
    (hNotMem : (st.spkBundles.any fun p => p.1 == (u.val, j.val)) = false) :
    st.spkCnt < S.N_spk_tot := by
  have hNm : (u.val, j.val) ∉ st.spkBundles.map Prod.fst := by
    intro hM
    rcases List.mem_map.mp hM with ⟨p, hp, hEq⟩
    have hA : (st.spkBundles.any fun x => x.1 == (u.val, j.val)) = true :=
      List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hEq⟩
    rw [hNotMem] at hA; cases hA
  have hNd : ((u.val, j.val) :: st.spkBundles.map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hNm, hInv.spksNd⟩
  have hSub : ((u.val, j.val) :: st.spkBundles.map Prod.fst).toFinset ⊆
      Finset.range S.N_id ×ˢ Finset.range S.N_recv := by
    intro x hx
    rw [List.mem_toFinset, List.mem_cons] at hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    rcases hx with rfl | hM
    · exact ⟨u.isLt, j.isLt⟩
    · rcases List.mem_map.mp hM with ⟨p, hp, rfl⟩
      exact hInv.spksLt p hp
  have hCard := Finset.card_le_card hSub
  rw [List.toFinset_card_of_nodup hNd, List.length_cons, List.length_map,
    Finset.card_product, Finset.card_range, Finset.card_range] at hCard
  have hTot : S.N_spk_tot = S.N_id * S.N_recv := rfl
  have := hInv.spkEq
  omega

private theorem activeDispatch_spkCapInv_step {S : Setup} {P : Primitives} {σ : Type}
    {roMode allowRevealDh : Bool} {gen : GenPlug S σ} {init : InitPlug S σ} {dec : DecPlug S σ}
    {q : KeyIndQuery S} {st : ActiveCoreState S} {s : σ}
    (hInv : SpkCapInv st)
    {p : (KeyIndResponse × ActiveCoreState S) × σ}
    (hp : p ∈ support ((activeDispatch P roMode allowRevealDh gen init dec q st).run s)) :
    SpkCapInv p.1.2 := by
  obtain ⟨_, _, _, hCases⟩ := activeDispatch_support_fields hp
  rcases hCases with ⟨hCnt, hEq | ⟨u, j, _, hMap⟩⟩ | ⟨u, j, bEntry, _, hDup, _, hCnt, hCons⟩
  · exact ⟨hCnt.trans (hInv.spkEq.trans (congrArg List.length hEq.symm)),
      fun x hx => hInv.spksLt x (hEq ▸ hx), hEq ▸ hInv.spksNd⟩
  · have hMapFst : (st.spkBundles.map fun (idx, b) =>
        if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)).map Prod.fst =
        st.spkBundles.map Prod.fst := by
      rw [List.map_map]; congr 1; funext ⟨idx, b⟩; dsimp only [Function.comp_def]; split_ifs <;> rfl
    refine ⟨by rw [hCnt, hMap, List.length_map, hInv.spkEq], fun x hx => ?_,
      by rw [hMap, hMapFst]; exact hInv.spksNd⟩
    rw [hMap] at hx
    rcases List.mem_map.mp hx with ⟨⟨idx, b⟩, hM, hEq⟩
    rw [← hEq]; dsimp only; split_ifs <;> exact hInv.spksLt (idx, b) hM
  · refine ⟨by rw [hCnt, hCons, List.length_cons, hInv.spkEq], fun x hx => ?_, ?_⟩
    · rw [hCons] at hx
      rcases List.mem_cons.mp hx with rfl | hM
      · exact ⟨u.isLt, j.isLt⟩
      · exact hInv.spksLt x hM
    · rw [hCons, List.map_cons, List.nodup_cons]
      refine ⟨fun hIn => ?_, hInv.spksNd⟩
      rcases List.mem_map.mp hIn with ⟨x, hx, hEq⟩
      have hA : (st.spkBundles.any fun y => y.1 == (u.val, j.val)) = true :=
        List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩
      rw [hDup] at hA; cases hA

private theorem coreRel_eq_state {S : Setup} {σ₁ σ₂ : Type}
    {RelSpk : ActiveSpk → ActiveSpk → Prop} {RelCache : List ActivePrfEntry → σ₁ → List ActivePrfEntry → σ₂ → Prop}
    {st₁ st₂ : ActiveCoreState S} {s₁ : σ₁} {s₂ : σ₂}
    (hR : CoreRel RelSpk RelCache st₁ s₁ st₂ s₂)
    (hSpkEq : ∀ a b, RelSpk a b → a = b) (hCacheEq : RelCache st₁.prfCache s₁ st₂.prfCache s₂ → st₁.prfCache = st₂.prfCache) :
    st₁ = st₂ := by
  have hSpk : st₁.spkBundles = st₂.spkBundles := by
    have hF := hR.spkBundles
    generalize st₁.spkBundles = l1, st₂.spkBundles = l2 at hF ⊢
    induction hF with
    | nil => rfl
    | cons hHd _ ih =>
        rcases hHd with ⟨hK, hE⟩; have hB := hSpkEq _ _ hE
        cases ‹(Nat × Nat) × ActiveSpk›; cases ‹(Nat × Nat) × ActiveSpk›
        dsimp only at hK hB; subst hK hB; rw [ih]
  have hC := hCacheEq hR.cache
  cases st₁; cases st₂
  have := hR.principals; have := hR.opkEntries; have := hR.advKeysP8; have := hR.sessions
  have := hR.respSessions; have := hR.usedRecvOPK; have := hR.usedRecvNoOPK; have := hR.seenTriples
  have := hR.secb; have := hR.spkCnt; have := hR.sendCnt; have := hR.recvCnt
  simp_all only

/-- Exact equality `activeKemHybridExp ... M =ᵈ activePrfHybridExp ... 0` for any bounded adversary. -/
theorem evalDist_activeKemHybridM_eq_activePrfHybrid0 {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    let M := activeMSpk S b * activeMSend S b
    activeKemHybridExp S P b roMode allowRevealDh hybridCheck A.1 M =ᵈ
      activePrfHybridExp S P b roMode allowRevealDh hybridCheck A.1 0 := by
  classical
  set M_spk := activeMSpk S b; set M_send := activeMSend S b; set M := M_spk * M_send
  let RelSpk : ActiveSpk → ActiveSpk → Prop := fun b1 b2 =>
    b1 = b2 ∧ b1.bIdx < M_spk ∧ b1.revSlots.map (·.sIdx) = (List.range M_send).reverse
  let RelCache : List ActivePrfEntry → Unit → List ActivePrfEntry → Unit → Prop := fun c1 _ c2 _ => c1 = c2
  have hMeta : SpkMetaAgree RelSpk := by rintro a _ ⟨rfl, _, _⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hRev : ∀ a b, RelSpk a b → RelSpk { a with revealed := true } { b with revealed := true } := by
    rintro a _ ⟨rfl, h1, h2⟩; exact ⟨rfl, h1, h2⟩
  have hAllLt : ∀ (bE : ActiveSpk), bE.bIdx < M_spk → bE.revSlots.map (·.sIdx) = (List.range M_send).reverse →
      ∀ sl ∈ bE.revSlots, bE.bIdx * M_send + sl.sIdx < M := fun bE hbLt hbOrd sl hsl => by
    have hM := slot_sIdx_lt_of_ord hbOrd hsl
    have h1 : (bE.bIdx + 1) * M_send ≤ M_spk * M_send := Nat.mul_le_mul_right M_send hbLt
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  let runF (impl : QueryImpl (unifSpec + keyIndSpec S) (StateT (ActiveCoreState S) ProbComp))
      (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (st : ActiveCoreState S) : ProbComp Bool :=
    (simulateQ impl oa).run st >>= fun (b', finalSt) =>
      if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool
  have hMain : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (qOnRem qTotRem : Nat),
      oa.IsQueryBoundP isKeyIndOnlineQuery qOnRem → oa.IsQueryBoundP (fun q => isGameQuery q = true) qTotRem →
      ∀ (st : ActiveCoreState S), SpkCapInv st → st.spkCnt + min qOnRem qTotRem ≤ activeMOn S b →
        (∀ p ∈ st.spkBundles, p.2.bIdx < M_spk ∧ p.2.revSlots.map (·.sIdx) = (List.range M_send).reverse) →
        runF (activeKemHybridImpl P M_send roMode allowRevealDh M) oa st =ᵈ
          runF (activePrfHybridImpl P M_send roMode allowRevealDh 0) oa st := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro _ _ _ _ _ _ _ _; simp only [runF, simulateQ_pure, StateT.run_pure, pure_bind]; rfl
    | query_bind q k ih =>
        intro qOnRem qTotRem hBOn hBTot st hCap hOnRem hSpks
        rw [isQueryBoundP_query_bind_iff] at hBOn hBTot
        simp only [runF, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, StateT.run_bind, bind_assoc]
        cases q with
        | inl u =>
            simp only [activeKemHybridImpl, activePrfHybridImpl]
            rw [liftTarget_add_inl_run, liftTarget_add_inl_run]; simp only [bind_assoc, pure_bind]
            exact EvalDistEq.bind_right _ fun v => ih v qOnRem qTotRem
              (by have h := hBOn.2 v; simp only [isKeyIndOnlineQuery, ↓reduceIte] at h; exact h)
              (by have h := hBTot.2 v; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at h; exact h)
              st hCap hOnRem hSpks
        | inr kq =>
            have hRelSelf : CoreRel RelSpk RelCache st () st () :=
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               List.forall₂_iff_get.mpr ⟨rfl, fun i hi _ => ⟨rfl, rfl, hSpks _ (List.get_mem _ _)⟩⟩⟩
            let qOn' := if isKeyIndOnlineQuery (.inr kq) then qOnRem - 1 else qOnRem
            let qTot' := qTotRem - 1
            have hTotPos : 0 < qTotRem := hBTot.1.resolve_left (by simp [isGameQuery])
            simp only [activeKemHybridImpl, activePrfHybridImpl, QueryImpl.add_apply_inr, StateT.run_mk,
              activeKemHybridStep, activePrfHybridStep, bind_assoc, pure_bind]
            have hLeftStrip : ∀ impl gen init dec,
                ((activeDispatch P roMode allowRevealDh gen init dec kq st).run () >>= fun p => runF impl (k p.1.1) p.1.2) =ᵈ
                ((activeDispatch P roMode allowRevealDh gen init dec kq st).run () >>= fun p =>
                  if SpkCapInv p.1.2 ∧ p.1.2.spkCnt + min qOn' qTot' ≤ activeMOn S b then
                    runF impl (k p.1.1) p.1.2 else pure false) := fun impl gen init dec =>
              evalDistEq_bind_right_of_mem_support _ fun p hp => by
                have hCap' := activeDispatch_spkCapInv_step hCap hp
                obtain ⟨_, hUp, hNoG⟩ := activeDispatch_spkCnt_bounds hp
                have hOn' : p.1.2.spkCnt + min qOn' qTot' ≤ activeMOn S b := by
                  dsimp only [qOn', qTot']; by_cases hO : isKeyIndOnlineQuery (.inr kq)
                  · have hOnPos : 0 < qOnRem := hBOn.1.resolve_left (not_not.mpr hO)
                    simp only [hO, ↓reduceIte]; omega
                  · simp only [hO, ↓reduceIte, hNoG fun u j hEq => by subst hEq; simp [isKeyIndOnlineQuery] at hO]; omega
                simp only [hCap', hOn', and_self, ↓reduceIte]; rfl
            refine (hLeftStrip _ _ _ _).trans (EvalDistEq.trans ?_ (hLeftStrip _ _ _ _).symm)
            refine activeDispatch_coreRel_eq (RelSpk := RelSpk) (RelCache := RelCache) hP hMeta hRev
              (fun r st' _ => if SpkCapInv st' ∧ st'.spkCnt + min qOn' qTot' ≤ activeMOn S b then
                runF (activeKemHybridImpl P M_send roMode allowRevealDh M) (k r) st' else pure false)
              (fun r st' _ => if SpkCapInv st' ∧ st'.spkCnt + min qOn' qTot' ≤ activeMOn S b then
                runF (activePrfHybridImpl P M_send roMode allowRevealDh 0) (k r) st' else pure false)
              kq st st () () hRelSelf ?_ ?_ ?_ ?_
            · intro u j hQ hDup _ k₁ k₂ hk
              have hOnPos : 0 < qOnRem := by subst hQ; exact hBOn.1.resolve_left (by simp [isKeyIndOnlineQuery])
              have hLtMSpk : st.spkCnt < M_spk := Nat.lt_min.mpr ⟨by omega, spkCapInv_lt_tot hCap hDup⟩
              simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
              refine evalDistEq_bind_right_of_mem_support (sampleKemKeyGen P) fun ⟨pqPk, pqSk⟩ hPkSk =>
                evalDistEq_bind_right_of_mem_support (genNormalSlotsLean P M_send pqPk) fun slots hSl =>
                  hk pqPk pqSk pqSk slots slots () ()
                    (fun _ _ _ => ⟨rfl, hLtMSpk, genNormalSlotsLean_order hP (kemKeyGen_pk_len hP hPkSk) hSl⟩) rfl
            · intro bu dh1 dh2 dh3 dh4? k₁ k₂ _ _ _ _ hk
              refine initPlug_match_spk hMeta hRelSelf hk fun bE _ hSpkRel => ?_
              rcases hSpkRel with ⟨rfl, hbLt, hbOrd⟩
              cases hFS : bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
              | none => dsimp only; simp only [StateT.run_pure, pure_bind]; exact hk none none () () (Or.inl ⟨rfl, rfl, rfl⟩)
              | some slot =>
                  dsimp only; rw [firstSlotBelow_eq_firstSlot_of_le (hAllLt bE hbLt hbOrd) slot.ct]
                  cases hFirst : activeFirstSlot bE.revSlots slot.ct with
                  | none =>
                      have hN := List.find?_eq_none.mp hFirst slot (List.mem_reverse.mpr (List.mem_of_find?_eq_some hFS))
                      simp at hN
                  | some _ =>
                      simp only [Nat.not_lt_zero, ↓reduceIte, StateT.run_pure, pure_bind]
                      exact hk _ _ () () (Or.inr ⟨slot.ct, _, st.prfCache, st.prfCache, rfl, rfl, rfl⟩)
            · intro b1 _ hdr _ _ _ _ _ _ hSpkRel _ _ _ _ _ hk
              rcases hSpkRel with ⟨rfl, hbLt, hbOrd⟩
              simp only [firstSlotBelow_eq_firstSlot_of_le (hAllLt b1 hbLt hbOrd) hdr.kemCt]
              cases activeFirstSlot b1.revSlots hdr.kemCt with
              | none =>
                  dsimp only
                  cases P.kemDecaps b1.pqSk hdr.kemCt <;> (simp only [StateT.run_pure, pure_bind]; exact hk _ st.prfCache st.prfCache () () rfl)
              | some _ => simp only [Nat.not_lt_zero, ↓reduceIte, StateT.run_pure, pure_bind]; exact hk _ st.prfCache st.prfCache () () rfl
            · intro resp st₁' _ st₂' _ hR'
              have hEqSt := coreRel_eq_state hR' (fun _ _ h => h.1) id; subst hEqSt
              split_ifs with hOk
              · have hSpks' : ∀ p ∈ st₁'.spkBundles, p.2.bIdx < M_spk ∧
                    p.2.revSlots.map (·.sIdx) = (List.range M_send).reverse := fun p hp => by
                  have hAll := List.forall₂_iff_get.mp hR'.spkBundles
                  rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩; exact (hAll.2 i hi hi).2.2
                exact ih resp qOn' qTot' (hBOn.2 resp) (hBTot.2 resp) st₁' hOk.1 hOk.2 hSpks'
              · rfl
  unfold activeKemHybridExp activePrfHybridExp
  refine EvalDistEq.bind_right ($ᵗ Bool) fun secb => ?_
  have hSecPres : ∀ (implR : QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S) ProbComp)),
      (∀ q st r st', (r, st') ∈ support ((implR q).run st) → st'.secb = st.secb) →
      ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (st : ActiveCoreState S),
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S) ProbComp) + implR) oa).run st >>=
        fun (b', finalSt) => if activeAllTestedClean hybridCheck finalSt then pure (b' == st.secb) else $ᵗ Bool) =ᵈ
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S) ProbComp) + implR) oa).run st >>=
        fun (b', finalSt) => if activeAllTestedClean hybridCheck finalSt then pure (b' == finalSt.secb) else $ᵗ Bool) := by
    intro implR hStep oa st
    refine evalDistEq_bind_right_of_mem_support _ fun ⟨b', finalSt⟩ hp => ?_
    have hEq : finalSt.secb = st.secb := by
      revert hp
      induction oa using OracleComp.inductionOn generalizing st b' finalSt with
      | pure _ => intro hp; simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp; cases hp; rfl
      | query_bind q k ih =>
          intro hp; simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, StateT.run_bind, mem_support_bind_iff] at hp
          rcases hp with ⟨⟨r, st₁⟩, h1, h2⟩
          have hS1 : st₁.secb = st.secb := by
            cases q with
            | inl u =>
                rw [liftTarget_add_inl_run] at h1; simp only [mem_support_bind_iff, mem_support_pure_iff] at h1
                rcases h1 with ⟨_, _, hEq⟩; cases hEq; rfl
            | inr kq => exact hStep kq st r st₁ (by simpa only [QueryImpl.add_apply_inr] using h1)
          exact (ih r st₁ b' finalSt h2).trans hS1
    dsimp only; rw [hEq]
  have hStepPres : ∀ (gen : GenPlug S Unit) (init : InitPlug S Unit) (dec : DecPlug S Unit)
      (q : KeyIndQuery S) (st : ActiveCoreState S) (r : KeyIndResponse) (st' : ActiveCoreState S),
      (r, st') ∈ support ((activeDispatch P roMode allowRevealDh gen init dec q st).run () >>= fun p => pure p.1) →
      st'.secb = st.secb := fun _ _ _ _ _ _ _ hp => by
    simp only [mem_support_bind_iff, mem_support_pure_iff] at hp
    rcases hp with ⟨⟨⟨_, _⟩, _⟩, hx, hEq⟩; injection hEq with _ hSt; subst hSt
    exact (activeDispatch_support_fields hx).1
  exact (hSecPres _ (fun q st r st' hp => hStepPres _ _ _ q st r st' hp) A.1.run (ActiveCoreState.empty S secb)).trans
    ((hMain A.1.run b.q_on b.q_total A.2.2.2.2.2 A.2.2.2.2.1 (ActiveCoreState.empty S secb)
      (spkCapInv_empty S secb) (by simp [ActiveCoreState.empty, activeMOn]) (fun _ h => absurd h List.not_mem_nil)).trans
      (hSecPres _ (fun q st r st' hp => hStepPres _ _ _ q st r st' hp) A.1.run (ActiveCoreState.empty S secb)).symm)

private theorem activeFirstSlot_patchRandSs (sStar : Nat) (ssChal : Bytes)
    (slots : List ActiveKemSlot) (ct : Bytes) :
    activeFirstSlot (patchRandSs sStar ssChal slots) ct =
      (activeFirstSlot slots ct).map fun sl => if sl.sIdx == sStar then { sl with randSs := ssChal } else sl := by
  unfold activeFirstSlot patchRandSs; rw [← List.map_reverse, List.find?_map]
  congr 2; funext sl; dsimp only [Function.comp_def]; split_ifs <;> rfl

private theorem prfChal_evalSlot_true {S : Setup} {P : Primitives} {M_send bStar sStar : Nat}
    (hsStar : sStar < M_send) (ssChal : Bytes) (st₁ st₂ : ActiveCoreState S)
    (cCache : List (HkdfPrfQuery × DRKey)) (bIdx sMin : Nat) (randSsC randSsH dh1 dh2 dh3 : Bytes)
    (dh4? : Option Bytes)
    (k₁ : (DRKey × List ActivePrfEntry) → List (HkdfPrfQuery × DRKey) → ProbComp Bool)
    (k₂ : (DRKey × List ActivePrfEntry) → Unit → ProbComp Bool)
    (hCa : st₁.prfCache = st₂.prfCache) (hsMin : sMin < M_send)
    (hOnStar : bIdx = bStar ∧ sMin = sStar → randSsH = ssChal)
    (hOffStar : ¬(bIdx = bStar ∧ sMin = sStar) → randSsC = randSsH)
    (h1 : dh1.length = 32) (h2 : dh2.length = 32) (h3 : dh3.length = 32)
    (h4 : ∀ d, dh4? = some d → d.length = 32)
    (hk : ∀ dk c' cCache', k₁ (dk, c') cCache' =ᵈ k₂ (dk, c') ()) :
    let kStar := bStar * M_send + sStar
    ((if bIdx * M_send + sMin < kStar then
        match activeFindPrfCache st₁.prfCache bIdx sMin (dh1, dh2, dh3, dh4?) with
        | some dk => return (dk, st₁.prfCache)
        | none => do
            let dk ← StateT.lift sampleDRKey96
            return (dk, ((bIdx, sMin), ((dh1, dh2, dh3, dh4?), dk)) :: st₁.prfCache)
      else if (bIdx * M_send + sMin == kStar) = true then
        return (P.hkdfDerive96 ((dhTupleToPrfQuery (dh1, dh2, dh3, dh4?)).buildIkm ssChal), st₁.prfCache)
      else
        return (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? randSsC), st₁.prfCache) :
        StateT (List (HkdfPrfQuery × DRKey)) ProbComp _).run cCache >>= fun p => k₁ p.1 p.2) =ᵈ
    ((activePrfEvalSlot P M_send kStar st₂ bIdx sMin randSsH dh1 dh2 dh3 dh4?).run () >>= fun p => k₂ p.1 p.2) := by
  intro kStar; rw [hCa]
  by_cases hLt : bIdx * M_send + sMin < kStar
  · simp only [activePrfEvalSlot, hLt, ↓reduceIte]
    cases activeFindPrfCache st₂.prfCache bIdx sMin (dh1, dh2, dh3, dh4?) with
    | some dk => simp only [StateT.run_pure, pure_bind]; exact hk dk st₂.prfCache cCache
    | none =>
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
        exact EvalDistEq.bind_right sampleDRKey96 fun dk => hk dk _ cCache
  · simp only [activePrfEvalSlot, hLt, ↓reduceIte]
    by_cases hEq : bIdx * M_send + sMin = kStar
    · have hBS := lin_idx_inj hsMin hsStar hEq
      simp only [hEq, beq_self_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
      rw [dhTupleToPrfQuery_buildIkm h1 h2 h3 h4 ssChal, hOnStar hBS]; exact hk _ st₂.prfCache cCache
    · have hNotBS : ¬(bIdx = bStar ∧ sMin = sStar) := fun ⟨hb, hs⟩ => hEq (by subst hb hs; rfl)
      simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, hOffStar hNotBS]
      exact hk _ st₂.prfCache cCache

private theorem evalDist_prfHybrid_pull_bStar {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S)
    {bStar sStar : Nat} (hsStar : sStar < activeMSend S b) :
    let M_send := activeMSend S b
    let kStar := bStar * M_send + sStar
    activePrfHybridExp S P b roMode allowRevealDh hybridCheck A kStar =ᵈ
      (sampleBytes32 >>= fun ssChal => $ᵗ Bool >>= fun secb =>
        (simulateQ (activeDispatchAt P M_send roMode allowRevealDh bStar
          (do let (pqPk, pqSk) ← sampleKemKeyGen P; let slots ← genNormalSlotsLean P M_send pqPk
              pure (pqPk, pqSk, patchRandSs sStar ssChal slots))
          (activePrfInitPlug P M_send kStar) (activePrfDecPlug P M_send kStar)) A.run).run
            (ActiveCoreState.empty S secb, ()) >>= activeFin hybridCheck secb) := by
  set M_send := activeMSend S b; set kStar := bStar * M_send + sStar
  let genPatched (ssChal : Bytes) : ProbComp (Bytes × Bytes × List ActiveKemSlot) := do
    let (pqPk, pqSk) ← sampleKemKeyGen P; let slots ← genNormalSlotsLean P M_send pqPk
    pure (pqPk, pqSk, patchRandSs sStar ssChal slots)
  have hGenPull : (sampleBytes32 >>= genPatched) =ᵈ activeGenNorm P M_send := by
    simp only [genPatched, activeGenNorm]
    refine (evalDistEq_bind_bind_swap sampleBytes32 (sampleKemKeyGen P) _).trans ?_
    refine evalDistEq_bind_right_of_mem_support (sampleKemKeyGen P) fun (pqPk, pqSk) hPkSk => ?_
    simpa only [bind_assoc, pure_bind] using ((evalDist_genNormalSlots_eq_patchRandSs hP (kemKeyGen_pk_len hP hPkSk) hsStar).symm).bind_left
      fun slots => pure (pqPk, pqSk, slots)
  unfold activePrfHybridExp
  refine (EvalDistEq.bind_right ($ᵗ Bool) fun secb => ?_).trans (evalDistEq_bind_bind_swap ($ᵗ Bool) sampleBytes32 _)
  unfold activePrfHybridImpl
  rw [drop_unit_activeDispatch P roMode allowRevealDh _
      (fun stx => StateT.lift (if stx.spkCnt == bStar then activeGenNorm P M_send else activeGenNorm P M_send))
      (activePrfInitPlug P M_send kStar) (activePrfDecPlug P M_send kStar) (fun q st => by
        simp only [StateT.run_mk, activePrfHybridStep]
        exact congrArg (fun g => (activeDispatch P roMode allowRevealDh g
          (activePrfInitPlug P M_send kStar) (activePrfDecPlug P M_send kStar) q st).run () >>= fun p => pure p.1)
          (genNorm_lift_eq (S := S) P M_send bStar))
      A.run (ActiveCoreState.empty S secb)]
  exact (evalDist_pull_at_bStar P roMode allowRevealDh bStar sampleBytes32 (activeGenNorm P M_send)
    (activeGenNorm P M_send) genPatched hGenPull (activePrfInitPlug P M_send kStar) (activePrfDecPlug P M_send kStar)
    A.run (ActiveCoreState.empty S secb) () (Nat.zero_le bStar) (activeFin hybridCheck secb)).symm

/-- Exact equality `activePrfChalRun ... bStar sStar true =ᵈ activePrfHybridExp ... kStar`. -/
private theorem evalDist_activePrfChalRun_true_eq_hybrid {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S)
    {bStar sStar : Nat} (hsStar : sStar < activeMSend S b) :
    activePrfChalRun S P b roMode allowRevealDh hybridCheck A bStar sStar true =ᵈ
      activePrfHybridExp S P b roMode allowRevealDh hybridCheck A (bStar * activeMSend S b + sStar) := by
  refine EvalDistEq.trans ?_ (evalDist_prfHybrid_pull_bStar hP roMode allowRevealDh hybridCheck A hsStar).symm
  set M_send := activeMSend S b; set kStar := bStar * M_send + sStar
  unfold activePrfChalRun
  refine EvalDistEq.bind_right sampleBytes32 fun ssChal => EvalDistEq.bind_right ($ᵗ Bool) fun secb => ?_
  let RelSpk : ActiveSpk → ActiveSpk → Prop := fun bC bH =>
    (bC.bIdx ≠ bStar ∧ bC = bH ∧ bC.revSlots.map (·.sIdx) = (List.range M_send).reverse) ∨
    (bC.bIdx = bStar ∧ bH = { bC with revSlots := patchRandSs sStar ssChal bC.revSlots } ∧
      bC.revSlots.map (·.sIdx) = (List.range M_send).reverse)
  have hMeta : SpkMetaAgree RelSpk := by rintro a b (⟨_, rfl, _⟩ | ⟨_, rfl, _⟩) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hRev : ∀ a b, RelSpk a b → RelSpk { a with revealed := true } { b with revealed := true } := by
    rintro a b (⟨hNe, rfl, hO⟩ | ⟨hEq, rfl, hO⟩)
    · exact Or.inl ⟨hNe, rfl, hO⟩
    · exact Or.inr ⟨hEq, by cases a; rfl, hO⟩
  have hRunSlot : ∀ {st₁ st₂ : ActiveCoreState S} {cCache} {bC bH : ActiveSpk} {ct dh1 dh2 dh3 dh4?}
      {k₁ : (DRKey × List ActivePrfEntry) → List (HkdfPrfQuery × DRKey) → ProbComp Bool}
      {k₂ : (DRKey × List ActivePrfEntry) → Unit → ProbComp Bool} {slotMin : ActiveKemSlot},
      RelSpk bC bH → st₁.prfCache = st₂.prfCache → activeFirstSlot bC.revSlots ct = some slotMin →
      dh1.length = 32 → dh2.length = 32 → dh3.length = 32 → (∀ d, dh4? = some d → d.length = 32) →
      (∀ dk c' cc', k₁ (dk, c') cc' =ᵈ k₂ (dk, c') ()) →
      ((if bC.bIdx * M_send + slotMin.sIdx < kStar then
          match activeFindPrfCache st₁.prfCache bC.bIdx slotMin.sIdx (dh1, dh2, dh3, dh4?) with
          | some dk => return (dk, st₁.prfCache)
          | none => do let dk ← StateT.lift sampleDRKey96
                       return (dk, ((bC.bIdx, slotMin.sIdx), ((dh1, dh2, dh3, dh4?), dk)) :: st₁.prfCache)
        else if (bC.bIdx * M_send + slotMin.sIdx == kStar) = true then
          return (P.hkdfDerive96 ((dhTupleToPrfQuery (dh1, dh2, dh3, dh4?)).buildIkm ssChal), st₁.prfCache)
        else return (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? slotMin.randSs), st₁.prfCache) :
          StateT (List (HkdfPrfQuery × DRKey)) ProbComp _).run cCache >>= fun p => k₁ p.1 p.2) =ᵈ
      ((match activeFirstSlot bH.revSlots ct with
        | none => pure (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? []), st₂.prfCache)
        | some sM => activePrfEvalSlot P M_send kStar st₂ bH.bIdx sM.sIdx sM.randSs dh1 dh2 dh3 dh4?).run () >>=
        fun p => k₂ p.1 p.2) := by
    intro st₁ st₂ cCache bC bH ct dh1 dh2 dh3 dh4? k₁ k₂ slotMin hSpk hCa hF h1 h2 h3 h4 hk
    rcases hSpk with ⟨hNe, rfl, hOrd⟩ | ⟨hEqB, rfl, hOrd⟩
    · have hsMin := slot_sIdx_lt_of_ord hOrd (List.mem_reverse.mp (List.mem_of_find?_eq_some hF))
      rw [hF]; exact prfChal_evalSlot_true hsStar ssChal st₁ st₂ cCache bC.bIdx slotMin.sIdx slotMin.randSs
        slotMin.randSs dh1 dh2 dh3 dh4? k₁ k₂ hCa hsMin (fun h => absurd h.1 hNe) (fun _ => rfl) h1 h2 h3 h4 hk
    · have hsMin := slot_sIdx_lt_of_ord hOrd (List.mem_reverse.mp (List.mem_of_find?_eq_some hF))
      rw [activeFirstSlot_patchRandSs, hF]; dsimp only
      by_cases hS : slotMin.sIdx = sStar
      · simp only [Option.map_some, hS, beq_self_eq_true, ↓reduceIte]
        exact prfChal_evalSlot_true hsStar ssChal st₁ st₂ cCache bC.bIdx sStar slotMin.randSs ssChal
          dh1 dh2 dh3 dh4? k₁ k₂ hCa (hS ▸ hsMin) (fun _ => rfl) (fun hNot => absurd ⟨hEqB, rfl⟩ hNot) h1 h2 h3 h4 hk
      · simp only [Option.map_some, beq_false_of_ne hS, Bool.false_eq_true, ↓reduceIte]
        exact prfChal_evalSlot_true hsStar ssChal st₁ st₂ cCache bC.bIdx slotMin.sIdx slotMin.randSs slotMin.randSs
          dh1 dh2 dh3 dh4? k₁ k₂ hCa hsMin (fun h => absurd h.2 hS) (fun _ => rfl) h1 h2 h3 h4 hk
  have hFirstH : ∀ {bC bH : ActiveSpk} {ct : Bytes}, RelSpk bC bH →
      activeFirstSlot bH.revSlots ct =
        (activeFirstSlot bC.revSlots ct).map fun sl =>
          if bC.bIdx == bStar && sl.sIdx == sStar then { sl with randSs := ssChal } else sl := by
    rintro bC bH ct (⟨hNe, rfl, _⟩ | ⟨hEqB, rfl, _⟩)
    · simp [beq_false_of_ne hNe]
    · simp [activeFirstSlot_patchRandSs, hEqB]
  simp only [activePrfChalImpl, activePrfChalStep, ↓reduceIte, activeDispatchAt, activeDispatchAtGen]
  refine simulateQ_coreRel_fin (RelSpk := RelSpk) (RelCache := fun c1 _ c2 _ => c1 = c2) hP hMeta hRev [] () rfl ?_ ?_ ?_ A.run
  · intro st₁ cCache st₂ _ hR k₁ k₂ hk
    dsimp only; by_cases hB : st₂.spkCnt = bStar
    · simp only [hB, beq_self_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
      refine evalDistEq_bind_right_of_mem_support (sampleKemKeyGen P) fun ⟨pqPk, pqSk⟩ hPkSk =>
        evalDistEq_bind_right_of_mem_support (genNormalSlotsLean P M_send pqPk) fun slots hSl =>
          hk pqPk pqSk pqSk slots (patchRandSs sStar ssChal slots) cCache ()
            (fun _ _ _ => by rw [hR.spkCnt]; exact Or.inr ⟨hB, rfl, genNormalSlotsLean_order hP (kemKeyGen_pk_len hP hPkSk) hSl⟩) hR.cache
    · simp only [beq_false_of_ne hB, Bool.false_eq_true, ↓reduceIte, activeGenNorm,
        StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
      refine evalDistEq_bind_right_of_mem_support (sampleKemKeyGen P) fun ⟨pqPk, pqSk⟩ hPkSk =>
        evalDistEq_bind_right_of_mem_support (genNormalSlotsLean P M_send pqPk) fun slots hSl =>
          hk pqPk pqSk pqSk slots slots cCache ()
            (fun _ _ _ => by rw [hR.spkCnt]; exact Or.inl ⟨hB, rfl, genNormalSlotsLean_order hP (kemKeyGen_pk_len hP hPkSk) hSl⟩) hR.cache
  · intro st₁ cCache st₂ ⟨⟩ hR bu dh1 dh2 dh3 dh4? k₁ k₂ h1 h2 h3 h4 hk
    simp only [activePrfInitPlug, hR.sendCnt]
    refine initPlug_match_spk hMeta hR hk fun bC bH hSpkRel => ?_
    have hFindH : bH.revSlots.find? (fun sl => sl.sIdx == st₂.sendCnt) =
        (bC.revSlots.find? fun sl => sl.sIdx == st₂.sendCnt).map
          (fun sl => if bC.bIdx == bStar && sl.sIdx == sStar then { sl with randSs := ssChal } else sl) := by
      rcases hSpkRel with ⟨hNe, rfl, _⟩ | ⟨hEqB, rfl, _⟩
      · simp [beq_false_of_ne hNe]
      · unfold patchRandSs; rw [List.find?_map]; congr 1
        · funext sl; simp [hEqB]
        · congr 1; funext sl; dsimp; split_ifs <;> rfl
    rw [hFindH]
    cases bC.revSlots.find? fun sl => sl.sIdx == st₂.sendCnt with
    | none => simp only [Option.map_none, StateT.run_pure, pure_bind]; exact hk none none cCache () (Or.inl ⟨rfl, rfl, hR.cache⟩)
    | some slot =>
        have hCtEq : (if (bC.bIdx == bStar && slot.sIdx == sStar) = true then { slot with randSs := ssChal } else slot).ct = slot.ct := by split_ifs <;> rfl
        simp only [Option.map_some, hCtEq, hFirstH hSpkRel]
        cases hFirst : activeFirstSlot bC.revSlots slot.ct with
        | none => simp only [Option.map_none, StateT.run_pure, pure_bind]; exact hk none none cCache () (Or.inl ⟨rfl, rfl, hR.cache⟩)
        | some slotMin =>
            have hRS := hRunSlot (cCache := cCache) hSpkRel hR.cache hFirst h1 h2 h3 h4
              (k₁ := fun p cc => k₁ (some (slot.ct, p.1, p.2)) cc)
              (k₂ := fun p u => k₂ (some (slot.ct, p.1, p.2)) u)
              (fun dk c' cc' => hk _ _ cc' () (Or.inr ⟨slot.ct, dk, c', c', rfl, rfl, rfl⟩))
            rw [hFirstH hSpkRel, hFirst] at hRS; simp only [Option.map_some] at hRS ⊢
            rw [stateT_run_bind_pure, stateT_run_bind_pure]; exact hRS
  · intro st₁ cCache st₂ ⟨⟩ hR bC bH hdr dh1 dh2 dh3 dh4? k₁ k₂ hSpkRel _ h1 h2 h3 h4 hk
    simp only [activePrfDecPlug, hFirstH hSpkRel]
    cases hFirst : activeFirstSlot bC.revSlots hdr.kemCt with
    | none =>
        have hSkEq : bH.pqSk = bC.pqSk := by rcases hSpkRel with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
        rw [hSkEq]; simp only [Option.map_none]
        cases P.kemDecaps bC.pqSk hdr.kemCt <;> (simp only [StateT.run_pure, pure_bind]; exact hk _ st₁.prfCache st₂.prfCache cCache () hR.cache)
    | some slotMin =>
        have hRS := hRunSlot (cCache := cCache) hSpkRel hR.cache hFirst h1 h2 h3 h4
          (k₁ := fun p cc => k₁ (some p.1, p.2) cc) (k₂ := fun p u => k₂ (some p.1, p.2) u)
          (fun dk c' cc' => hk (some dk) c' c' cc' () rfl)
        rw [hFirstH hSpkRel, hFirst] at hRS; simp only [Option.map_some] at hRS ⊢
        rw [stateT_run_bind_pure, stateT_run_bind_pure]; exact hRS

private def dhTupleLen32 (dh : DhTuple) : Prop :=
  dh.1.length = 32 ∧ dh.2.1.length = 32 ∧ dh.2.2.1.length = 32 ∧
    ∀ d, dh.2.2.2 = some d → d.length = 32

/-- Cache-split invariant relating `activePrfChalRun ... false` (`cC`, challenger `cCache`) and
`activePrfHybridExp ... (kStar + 1)` (`cH`). -/
private def PrfCacheSplit (M_send bStar sStar : Nat)
    (cC : List ActivePrfEntry) (cCache : List (HkdfPrfQuery × DRKey))
    (cH : List ActivePrfEntry) : Prop :=
  (∀ bIdx sMin dh, bIdx * M_send + sMin < bStar * M_send + sStar →
    activeFindPrfCache cC bIdx sMin dh = activeFindPrfCache cH bIdx sMin dh) ∧
  (∀ dh, dhTupleLen32 dh →
    (cCache.find? fun p => p.1 == dhTupleToPrfQuery dh).map Prod.snd =
      activeFindPrfCache cH bStar sStar dh)

private theorem prfChal_evalSlot_false {S : Setup} {P : Primitives} {M_send bStar sStar : Nat}
    (hsStar : sStar < M_send) (st₁ st₂ : ActiveCoreState S) (cCache : List (HkdfPrfQuery × DRKey))
    (bIdx sMin : Nat) (randSs dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes)
    (k₁ : (DRKey × List ActivePrfEntry) → List (HkdfPrfQuery × DRKey) → ProbComp Bool)
    (k₂ : (DRKey × List ActivePrfEntry) → Unit → ProbComp Bool)
    (hSplit : PrfCacheSplit M_send bStar sStar st₁.prfCache cCache st₂.prfCache)
    (hsMin : sMin < M_send) (hDhLen : dhTupleLen32 (dh1, dh2, dh3, dh4?))
    (hk : ∀ dk c₁' c₂' cCache', PrfCacheSplit M_send bStar sStar c₁' cCache' c₂' → k₁ (dk, c₁') cCache' =ᵈ k₂ (dk, c₂') ()) :
    let kStar := bStar * M_send + sStar
    let k1 := bStar * M_send + sStar + 1
    ((if bIdx * M_send + sMin < kStar then
        match activeFindPrfCache st₁.prfCache bIdx sMin (dh1, dh2, dh3, dh4?) with
        | some dk => return (dk, st₁.prfCache)
        | none => do
            let dk ← StateT.lift sampleDRKey96
            return (dk, ((bIdx, sMin), ((dh1, dh2, dh3, dh4?), dk)) :: st₁.prfCache)
      else if (bIdx * M_send + sMin == kStar) = true then do
        let cache ← get
        match cache.find? fun (q', _) => q' == dhTupleToPrfQuery (dh1, dh2, dh3, dh4?) with
        | some (_, dk) => return (dk, st₁.prfCache)
        | none => do
            let dk ← StateT.lift sampleDRKey96
            set ((dhTupleToPrfQuery (dh1, dh2, dh3, dh4?), dk) :: cache)
            return (dk, st₁.prfCache)
      else
        return (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? randSs), st₁.prfCache) :
        StateT (List (HkdfPrfQuery × DRKey)) ProbComp _).run cCache >>= fun p => k₁ p.1 p.2) =ᵈ
    ((activePrfEvalSlot P M_send k1 st₂ bIdx sMin randSs dh1 dh2 dh3 dh4?).run () >>= fun p => k₂ p.1 p.2) := by
  intro kStar k1
  let dhT : DhTuple := (dh1, dh2, dh3, dh4?)
  by_cases hLt : bIdx * M_send + sMin < kStar
  · have hLt1 : bIdx * M_send + sMin < k1 := by omega
    simp only [activePrfEvalSlot, hLt, hLt1, ↓reduceIte]; rw [hSplit.1 bIdx sMin dhT hLt]
    cases activeFindPrfCache st₂.prfCache bIdx sMin dhT with
    | some dk => simp only [StateT.run_pure, pure_bind]; exact hk dk _ _ cCache hSplit
    | none =>
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
        refine EvalDistEq.bind_right sampleDRKey96 fun dk => hk dk _ _ cCache ⟨fun b' s' dh' hLt' => ?_, fun dh' hL' => ?_⟩
        · simp only [activeFindPrfCache, List.find?_cons]
          cases (((bIdx, sMin) == (b', s')) && (dhT == dh'))
          · exact hSplit.1 b' s' dh' hLt'
          · rfl
        · have hNePair : ((bIdx, sMin) == (bStar, sStar)) = false := beq_false_of_ne fun hEq => by
            have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq; dsimp only at h1 h2; subst h1 h2; omega
          simp only [activeFindPrfCache, List.find?_cons, hNePair, Bool.false_and]; exact hSplit.2 dh' hL'
  · by_cases hEq : bIdx * M_send + sMin = kStar
    · have hLt1 : bIdx * M_send + sMin < k1 := by omega
      obtain ⟨hBEq, hSEq⟩ := lin_idx_inj hsMin hsStar hEq
      simp only [activePrfEvalSlot, hLt, hLt1, beq_iff_eq.mpr hEq, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
      rw [hBEq, hSEq]; have hMatch := hSplit.2 dhT hDhLen
      cases hFC : cCache.find? fun p => p.1 == dhTupleToPrfQuery dhT with
      | some hit =>
          rw [hFC, Option.map_some] at hMatch; rw [← hMatch]
          simp only [StateT.run_pure, pure_bind]; exact hk hit.2 st₁.prfCache st₂.prfCache cCache hSplit
      | none =>
          rw [hFC, Option.map_none] at hMatch; rw [← hMatch]
          simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
          refine EvalDistEq.bind_right sampleDRKey96 fun dk => hk dk st₁.prfCache
            (((bStar, sStar), (dhT, dk)) :: st₂.prfCache) ((dhTupleToPrfQuery dhT, dk) :: cCache) ⟨fun b' s' dh' hLt' => ?_, fun dh' hL' => ?_⟩
          · have hNePair : ((bStar, sStar) == (b', s')) = false := beq_false_of_ne fun hP' => by
              have h1 := congrArg Prod.fst hP'; have h2 := congrArg Prod.snd hP'; dsimp only at h1 h2; subst h1 h2; omega
            simp only [activeFindPrfCache, List.find?_cons, hNePair, Bool.false_and]; exact hSplit.1 b' s' dh' hLt'
          · have hKeyEq : (dhTupleToPrfQuery dhT == dhTupleToPrfQuery dh') = (dhT == dh') := by
              cases hE : dhT == dh' with
              | true => rw [beq_iff_eq.mp hE, beq_self_eq_true]
              | false =>
                  refine beq_false_of_ne fun hQEq => ?_
                  have hEqD := dhTupleToPrfQuery_inj hDhLen.1 hDhLen.2.1 hDhLen.2.2.1 hDhLen.2.2.2 hL'.1 hL'.2.1 hL'.2.2.1 hL'.2.2.2 hQEq
                  dsimp only [dhT] at hE; rw [hEqD, beq_self_eq_true] at hE; cases hE
            simp only [activeFindPrfCache, List.find?_cons, beq_self_eq_true, Bool.true_and, hKeyEq]
            cases dhT == dh'
            · exact hSplit.2 dh' hL'
            · rfl
    · have hNotLt1 : ¬(bIdx * M_send + sMin < k1) := by omega
      simp only [activePrfEvalSlot, hLt, hNotLt1, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
      exact hk _ st₁.prfCache st₂.prfCache cCache hSplit

/-- Exact equality `activePrfChalRun ... bStar sStar false =ᵈ activePrfHybridExp ... (kStar + 1)`. -/
private theorem evalDist_activePrfChalRun_false_eq_hybrid {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool) (A : KeyIndAdversary S)
    {bStar sStar : Nat} (hsStar : sStar < activeMSend S b) :
    activePrfChalRun S P b roMode allowRevealDh hybridCheck A bStar sStar false =ᵈ
      activePrfHybridExp S P b roMode allowRevealDh hybridCheck A (bStar * activeMSend S b + sStar + 1) := by
  set M_send := activeMSend S b; set kStar := bStar * M_send + sStar; set k1 := bStar * M_send + sStar + 1
  unfold activePrfChalRun activePrfHybridExp
  refine (EvalDistEq.bind_right sampleBytes32 fun ssChal => EvalDistEq.bind_right ($ᵗ Bool) fun secb => ?_).trans
    (evalDistEq_bind_const sampleBytes32 _)
  let RelSpk : ActiveSpk → ActiveSpk → Prop := fun b1 b2 => b1 = b2 ∧ b1.revSlots.map (·.sIdx) = (List.range M_send).reverse
  let RelCache : List ActivePrfEntry → List (HkdfPrfQuery × DRKey) → List ActivePrfEntry → Unit → Prop :=
    fun cC cCache cH _ => PrfCacheSplit M_send bStar sStar cC cCache cH
  have hMeta : SpkMetaAgree RelSpk := by rintro a _ ⟨rfl, _⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hRev : ∀ a b, RelSpk a b → RelSpk { a with revealed := true } { b with revealed := true } := by
    rintro a _ ⟨rfl, hO⟩; exact ⟨rfl, hO⟩
  unfold activePrfHybridImpl
  rw [drop_unit_activeDispatch P roMode allowRevealDh _ _ (activePrfInitPlug P M_send k1)
      (activePrfDecPlug P M_send k1) (fun q st => by simp only [StateT.run_mk, activePrfHybridStep]; rfl)
      A.run (ActiveCoreState.empty S secb)]
  simp only [activePrfChalImpl, activePrfChalStep, Bool.false_eq_true, ↓reduceIte]
  refine simulateQ_coreRel_fin (RelSpk := RelSpk) (RelCache := RelCache) hP hMeta hRev [] ()
    ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩ ?_ ?_ ?_ A.run
  · intro st₁ cCache st₂ _ hR k₁ k₂ hk
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
    refine evalDistEq_bind_right_of_mem_support (sampleKemKeyGen P) fun ⟨pqPk, pqSk⟩ hPkSk =>
      evalDistEq_bind_right_of_mem_support (genNormalSlotsLean P M_send pqPk) fun slots hSl =>
        hk pqPk pqSk pqSk slots slots cCache ()
          (fun _ _ _ => by rw [hR.spkCnt]; exact ⟨rfl, genNormalSlotsLean_order hP (kemKeyGen_pk_len hP hPkSk) hSl⟩) hR.cache
  · intro st₁ cCache st₂ _ hR bu dh1 dh2 dh3 dh4? k₁ k₂ h1 h2 h3 h4 hk
    simp only [activePrfInitPlug, hR.sendCnt]
    refine initPlug_match_spk hMeta hR hk fun bE bH hSpkRel => ?_
    rcases hSpkRel with ⟨rfl, hOrd⟩
    cases bE.revSlots.find? fun sl => sl.sIdx == st₂.sendCnt with
    | none => simp only [StateT.run_pure, pure_bind]; exact hk none none cCache () (Or.inl ⟨rfl, rfl, hR.cache⟩)
    | some slot =>
        dsimp only
        cases hFirst : activeFirstSlot bE.revSlots slot.ct with
        | none => simp only [StateT.run_pure, pure_bind]; exact hk none none cCache () (Or.inl ⟨rfl, rfl, hR.cache⟩)
        | some slotMin =>
            have hsMin := slot_sIdx_lt_of_ord hOrd (List.mem_reverse.mp (List.mem_of_find?_eq_some hFirst))
            simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
            exact prfChal_evalSlot_false hsStar st₁ st₂ cCache bE.bIdx slotMin.sIdx slotMin.randSs dh1 dh2 dh3 dh4?
              (fun p cc => k₁ (some (slot.ct, p.1, p.2)) cc) (fun p u => k₂ (some (slot.ct, p.1, p.2)) u)
              hR.cache hsMin ⟨h1, h2, h3, h4⟩ (fun dk c₁' c₂' cc' hSp' => hk _ _ cc' () (Or.inr ⟨slot.ct, dk, c₁', c₂', rfl, rfl, hSp'⟩))
  · intro st₁ cCache st₂ _ hR b1 _ hdr dh1 dh2 dh3 dh4? k₁ k₂ hSpkRel _ h1 h2 h3 h4 hk
    rcases hSpkRel with ⟨rfl, hOrd⟩; simp only [activePrfDecPlug]
    cases hFirst : activeFirstSlot b1.revSlots hdr.kemCt with
    | none => cases P.kemDecaps b1.pqSk hdr.kemCt <;> (simp only [StateT.run_pure, pure_bind]; exact hk _ st₁.prfCache st₂.prfCache cCache () hR.cache)
    | some slotMin =>
        have hsMin := slot_sIdx_lt_of_ord hOrd (List.mem_reverse.mp (List.mem_of_find?_eq_some hFirst))
        simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
        exact prfChal_evalSlot_false hsStar st₁ st₂ cCache b1.bIdx slotMin.sIdx slotMin.randSs dh1 dh2 dh3 dh4?
          (fun p cc => k₁ (some p.1, p.2) cc) (fun p u => k₂ (some p.1, p.2) u)
          hR.cache hsMin ⟨h1, h2, h3, h4⟩ (fun dk c₁' c₂' cc' hSp' => hk (some dk) c₁' c₂' cc' () hSp')

/-- **Hop 3 (`HkdfPrf`):** For any bounded adversary `A` with `0 < activeMSpk S b` and
`0 < activeMSend S b`,
`𝒟[F_0].boolDist 𝒟[F_M] ≤ (M_spk * M_send) * HkdfPrf P (dslHkdfPrfAdv ...)`. -/
theorem active_hop3_hkdfPrf_bound {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hSpkPos : 0 < activeMSpk S b) (hSendPos : 0 < activeMSend S b) :
    let M := activeMSpk S b * activeMSend S b
    𝒟[activePrfHybridExp S P b roMode allowRevealDh hybridCheck A.1 0].boolDist
      𝒟[activePrfHybridExp S P b roMode allowRevealDh hybridCheck A.1 M] ≤
      (M : ℝ≥0∞) * HkdfPrf P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1) := by
  set M_spk := activeMSpk S b; set M_send := activeMSend S b; set M := M_spk * M_send
  have : NeZero M := ⟨Nat.ne_of_gt (Nat.mul_pos hSpkPos hSendPos)⟩
  let F := activePrfHybridExp S P b roMode allowRevealDh hybridCheck A.1
  let run (k : Fin M) (bBit : Bool) := activePrfChalRun S P b roMode allowRevealDh hybridCheck A.1 (k.val / M_send) (k.val % M_send) bBit
  have hDivMod : ∀ k : Fin M, k.val / M_send * M_send + k.val % M_send = k.val := fun k => by
    rw [Nat.mul_comm]; exact Nat.div_add_mod k.val M_send
  have hTele := boolDist_uniformAvg_telescope M F (fun k => run k true) (fun k => run k false) 0
    (fun k => by
      have hEq := (evalDist_activePrfChalRun_true_eq_hybrid hP roMode allowRevealDh hybridCheck A.1 (bStar := k.val / M_send) (Nat.mod_lt k.val hSendPos)).evalDist_eq
      rw [hDivMod k] at hEq; rw [hEq, Measure.boolDist_self])
    (fun k => by
      have hEq := (evalDist_activePrfChalRun_false_eq_hybrid hP roMode allowRevealDh hybridCheck A.1 (bStar := k.val / M_send) (Nat.mod_lt k.val hSendPos)).evalDist_eq
      rwa [hDivMod k] at hEq)
  simp only [add_zero] at hTele
  have hPrfEq : 𝒟[sampleFin M >>= fun k => run k true].boolDist 𝒟[sampleFin M >>= fun k => run k false] =
      HkdfPrf P (dslHkdfPrfAdv S b roMode allowRevealDh hybridCheck A.1) :=
    boolDist_sampleFin_eq_game_bias run _ (evalDist_hkdfPrfExp_dslHkdfPrfAdv (P := P) hSpkPos hSendPos roMode allowRevealDh hybridCheck A)
  rwa [hPrfEq] at hTele

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops23

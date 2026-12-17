/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDhB -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

public section

/-!
# Fiedler–Günther `KeyInd` Bad Events and Pre-Sampling
-/

open SignalPqxdh OracleSpec OracleComp MeasureTheory SignalPqxdh.Security
open scoped ENNReal

namespace Proofs.SignalPqxdh.Security.FgGapDh

open _root_.SignalPqxdh.Security.FgGapDh

theorem simulateQ_relProbUpToBad {ι : Type} {QSpec : OracleSpec.{0, 0} ι} {St α : Type}
    (impl5 impl6 : QueryImpl QSpec (StateT St ProbComp)) (Agree : St → St → Prop) (bad : St → Bool)
    (hBadMono : ∀ (q : ι) (s6 : St), bad s6 = true → ∀ y ∈ support ((impl6 q).run s6), bad y.2 = true)
    (hStep : ∀ (q : ι) (s5 s6 : St), Agree s5 s6 →
      RelProbUpToBad (fun y5 y6 => y5.1 = y6.1 ∧ Agree y5.2 y6.2) (fun y6 => bad y6.2)
        ((impl5 q).run s5) ((impl6 q).run s6))
    (oa : OracleComp (unifSpec + QSpec) α) (s5 s6 : St) (hAgree : Agree s5 s6) :
    let full5 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl5
    let full6 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl6
    RelProbUpToBad (fun x5 x6 => x5.1 = x6.1 ∧ Agree x5.2 x6.2) (fun x6 => bad x6.2)
      ((simulateQ full5 oa).run s5) ((simulateQ full6 oa).run s6) := by
  intro full5 full6
  induction oa using OracleComp.inductionOn generalizing s5 s6 with
  | pure a => exact RelProbUpToBad.of_pure ⟨rfl, hAgree⟩
  | query_bind q oa ih =>
    dsimp only [full5, full6]
    cases q with
    | inl uq =>
      rw [simulateQ_run_query_inl, simulateQ_run_query_inl]
      exact RelProbUpToBad.bind_same _ (fun u => ih u s5 s6 hAgree)
    | inr gq =>
      rw [simulateQ_run_query_inr, simulateQ_run_query_inr]
      exact RelProbUpToBad.bind_rel (hStep gq s5 s6 hAgree)
        (fun y6 hb x6 hx6 => simulateQ_bad_mono impl6 bad hBadMono (oa y6.1) y6.2 hb x6 hx6)
        (fun y5 y6 ⟨hr, hAg⟩ => hr ▸ ih y6.1 y5.2 y6.2 hAg)

theorem probExpect_add_le {α : Type} (mx : ProbComp α) (f g h : α → ℝ≥0∞)
    (hle : ∀ x, f x ≤ g x + h x) : probExpect mx f ≤ probExpect mx g + probExpect mx h := by
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  exact (MeasureTheory.lintegral_mono hle).trans_eq (MeasureTheory.lintegral_add_left Measurable.of_discrete _)

theorem RelProbUpToBad.evalDist_bind_le {α : Type} {R : α → α → Prop} {bad : α → Bool}
    {m5 m6 : ProbComp α} (hRel : RelProbUpToBad R bad m5 m6)
    (hNotBad : ∀ x5 x6, R x5 x6 → bad x6 = false) (fin5 fin6 : α → ProbComp Bool)
    (hfin : ∀ x5 x6, R x5 x6 → 𝒟[fin5 x5] {true} = 𝒟[fin6 x6] {true}) :
    𝒟[m5 >>= fin5] {true} ≤ 𝒟[m6 >>= fin6] {true} + 𝒟[m6 >>= fun x => pure (bad x)] {true} ∧
    𝒟[m6 >>= fin6] {true} ≤ 𝒟[m5 >>= fin5] {true} + 𝒟[m6 >>= fun x => pure (bad x)] {true} := by
  have hBind : ∀ (m : ProbComp α) (fin : α → ProbComp Bool),
      𝒟[m >>= fin] {true} = probExpect m (fun x => 𝒟[fin x] {true}) := fun m fin => by
    let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
    rw [probExpect, evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  rw [hBind m5 fin5, hBind m6 fin6, evalDist_bind_true_eq_probExpect m6 bad]
  refine ⟨(hRel.1 _ (fun x => if bad x then 1 else 𝒟[fin6 x] {true}) (fun _ => MeasureTheory.prob_le_one)
      (fun _ hx => by simp [hx]) (fun x5 x6 hR => by simp [hNotBad x5 x6 hR, hfin x5 x6 hR])).trans
      (probExpect_add_le m6 _ _ _ fun x => by cases bad x <;> simp),
    (probExpect_add_le m6 _ (fun x => if bad x then 0 else 𝒟[fin6 x] {true}) _
      fun x => by cases bad x <;> simp).trans (add_le_add
      (hRel.2 _ _ (fun _ hx => by simp [hx]) (fun x5 x6 hR => by simp [hNotBad x5 x6 hR, hfin x5 x6 hR])) le_rfl)⟩

theorem evalDist_simulateQ_eq_uniformBool_of_bad_preserved {ι α St : Type} {QSpec : OracleSpec.{0, 0} ι}
    (bad : St → Bool) (impl : QueryImpl QSpec (StateT St ProbComp))
    (hPres : ∀ q st, bad st = true → ∀ x ∈ support ((impl q).run st), bad x.2 = true)
    (fin : α × St → ProbComp Bool) (hFin : ∀ a st, bad st = true → 𝒟[fin (a, st)] = 𝒟[$ᵗ Bool])
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) (hbad : bad st = true) :
    let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl
    𝒟[(simulateQ full oa).run st >>= fin] = 𝒟[$ᵗ Bool] := by
  intro full
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hFin a st hbad
  | query_bind q mx ih =>
    dsimp only [full]
    rcases q with uq | gq
    · rw [simulateQ_run_query_inl, bind_assoc]
      exact (OracleComp.evalDist_bind_congr_of_support _ _ (fun _ => $ᵗ Bool) fun u _ => ih u st hbad).trans
        (OracleComp.evalDist_bind_const _ _)
    · rw [simulateQ_run_query_inr, bind_assoc]
      exact (OracleComp.evalDist_bind_congr_of_support _ _ (fun _ => $ᵗ Bool)
        fun x hx => ih x.1 x.2 (hPres gq st hbad x hx)).trans (OracleComp.evalDist_bind_const _ _)

theorem evalDist_simulateQ_eq_of_step_or_bad {ι α St : Type} {QSpec : OracleSpec.{0, 0} ι}
    (bad : St → Bool) (impl1 impl2 : QueryImpl QSpec (StateT St ProbComp))
    (hPres1 : ∀ q st, bad st = true → ∀ x ∈ support ((impl1 q).run st), bad x.2 = true)
    (hPres2 : ∀ q st, bad st = true → ∀ x ∈ support ((impl2 q).run st), bad x.2 = true)
    (hStep : ∀ q st, bad st = false → ∀ (k1 k2 : QSpec.Range q × St → ProbComp Bool),
      (∀ x, bad x.2 = false → 𝒟[k1 x] = 𝒟[k2 x]) →
      (∀ x, bad x.2 = true → 𝒟[k1 x] = 𝒟[$ᵗ Bool] ∧ 𝒟[k2 x] = 𝒟[$ᵗ Bool]) →
      𝒟[(impl1 q).run st >>= k1] = 𝒟[(impl2 q).run st >>= k2])
    (fin : α × St → ProbComp Bool) (hFin : ∀ a st, bad st = true → 𝒟[fin (a, st)] = 𝒟[$ᵗ Bool])
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) :
    let full1 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl1
    let full2 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl2
    𝒟[(simulateQ full1 oa).run st >>= fin] = 𝒟[(simulateQ full2 oa).run st >>= fin] := by
  intro full1 full2
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp [simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
    by_cases hbad : bad st = true
    · rw [evalDist_simulateQ_eq_uniformBool_of_bad_preserved bad impl1 hPres1 fin hFin _ st hbad,
        evalDist_simulateQ_eq_uniformBool_of_bad_preserved bad impl2 hPres2 fin hFin _ st hbad]
    · dsimp only [full1, full2]
      rcases q with uq | gq
      · rw [simulateQ_run_query_inl, simulateQ_run_query_inl, bind_assoc, bind_assoc]
        exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun u _ => ih u st
      · rw [simulateQ_run_query_inr, simulateQ_run_query_inr, bind_assoc, bind_assoc]
        exact hStep gq st (Bool.eq_false_iff.mpr hbad) _ _ (fun x _ => ih x.1 x.2)
          (fun x hx => ⟨evalDist_simulateQ_eq_uniformBool_of_bad_preserved bad impl1 hPres1 fin hFin _ _ hx,
            evalDist_simulateQ_eq_uniformBool_of_bad_preserved bad impl2 hPres2 fin hFin _ _ hx⟩)

/-- Extended `KeyInd` state recording adversary `.roQuery` inputs in `advRoLog`. -/
structure KeyIndFgCutoffState (S : Setup) where
  base     : KeyIndState S
  advRoLog : List Bytes := []

@[expose] def KeyIndFgCutoffState.empty (S : Setup) (secb : Bool) : KeyIndFgCutoffState S :=
  { base := KeyIndState.empty S secb, advRoLog := [] }

@[expose] def pqxdhKeyIndFgImpl (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp)
  | .roQuery secrets => StateT.mk (fun hst => do
    let (resp, base') ← (pqxdhKeyIndImpl true S P (.roQuery secrets)).run hst.base
    return (resp, { base := base', advRoLog := secrets :: hst.advRoLog }))
  | q => StateT.mk (fun hst => do
    let (resp, base') ← (pqxdhKeyIndImpl true S P q).run hst.base
    return (resp, { hst with base := base' }))

@[expose] def runKeyIndFgSim (S : Setup) (P : Primitives) (A : KeyIndAdversary S) :
    ProbComp (Bool × Bool × KeyIndFgCutoffState S) := do
  let secb ← $ᵗ Bool
  let initSt := KeyIndFgCutoffState.empty S secb
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (KeyIndFgCutoffState S) ProbComp) + pqxdhKeyIndFgImpl S P
  let (b', finalHst) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalHst)

@[expose] def eraseSpkBundleEntryFg (S : Setup) (bIdx : ℕ) (k : Nat × Nat) (b : SpkBundleEntry) :
    SpkBundleEntry :=
  if spkBundleFlatIdxVal S k == bIdx then { b with spkSk := [] } else b

@[expose] def eraseSpkBundlesFg (S : Setup) (bIdx : ℕ)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) : List ((Nat × Nat) × SpkBundleEntry) :=
  spkBundles.map (fun (k, b) => (k, eraseSpkBundleEntryFg S bIdx k b))

@[expose] def badKeyIndFgDh1At {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (st : KeyIndState S) (advRoLog : List Bytes) : Bool :=
  match st.principals.find? (fun (u, _) => u == uIdx),
        st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
  | some (_, uEntry), some (_, bEntry) =>
    let zTarget := P.x25519 uEntry.secIKA0 bEntry.spkPk
    let spkErased := eraseSpkBundlesFg S bIdx st.spkBundles
    let advKeyPows := st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))
    !uEntry.corrupted && !bEntry.revealed &&
    ((advRoLog.take maxLen).any (fun sec => extractDh1 sec == zTarget) ||
     (st.sessions.take S.N_dh).any (fun s => initDh1Cand S P spkErased advKeyPows s == zTarget) ||
     (st.respSessions.take S.N_sess_tot).any (fun r => respDh1Cand S P spkErased r == zTarget))
  | _, _ => false

@[expose] def badKeyIndFgDh3At {S : Setup} (P : Primitives) (maxLen sIdx bIdx : ℕ)
    (st : KeyIndState S) (advRoLog : List Bytes) : Bool :=
  match st.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx),
        st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
  | some s, some (_, bEntry) =>
    s.fresh && s.spkHonest && !bEntry.revealed && (P.pow8 s.peerSpkPk == P.pow8 bEntry.spkPk) &&
    (advRoLog.take maxLen).any (fun sec => extractDh3 sec == P.x25519 s.ekASk bEntry.spkPk)
  | _, _ => false

@[expose] def badKeyIndFgAny {S : Setup} (P : Primitives) (maxLen : ℕ)
    (st : KeyIndState S) (advRoLog : List Bytes) : Bool :=
  ((List.range S.N_id).any (fun uIdx =>
    (List.range S.N_spk_tot).any (fun bIdx => badKeyIndFgDh1At P maxLen uIdx bIdx st advRoLog))) ||
  ((List.range S.N_send_tot).any (fun sIdx =>
    (List.range S.N_spk_tot).any (fun bIdx => badKeyIndFgDh3At P maxLen sIdx bIdx st advRoLog)))

theorem prob_or_le_add_fg {α : Type} (mx : ProbComp α) (P1 P2 : α → Bool) :
    (𝒟[mx >>= fun x => pure (P1 x || P2 x)] {true}).toReal ≤
      (𝒟[mx >>= fun x => pure (P1 x)] {true}).toReal + (𝒟[mx >>= fun x => pure (P2 x)] {true}).toReal := by
  have h1 : 𝒟[mx >>= fun x => pure (P1 x)] {true} ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  have h2 : 𝒟[mx >>= fun x => pure (P2 x)] {true} ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  rw [← ENNReal.toReal_add h1 h2]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) ?_
  simp only [evalDist_bind_true_eq_probExpect]
  exact probExpect_add_le mx _ _ _ fun x => by cases P1 x <;> cases P2 x <;> simp

theorem prob_badKeyIndFgAny_le_sum {S : Setup} (P : Primitives) (maxLen : ℕ)
    {α : Type} (mx : ProbComp α) (projSt : α → KeyIndState S) (projLog : α → List Bytes) :
    (𝒟[mx >>= fun x => pure (badKeyIndFgAny P maxLen (projSt x) (projLog x))] {true}).toReal ≤
      (∑ uIdx ∈ Finset.range S.N_id, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        (𝒟[mx >>= fun x => pure (badKeyIndFgDh1At P maxLen uIdx bIdx (projSt x) (projLog x))] {true}).toReal) +
      (∑ sIdx ∈ Finset.range S.N_send_tot, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        (𝒟[mx >>= fun x => pure (badKeyIndFgDh3At P maxLen sIdx bIdx (projSt x) (projLog x))] {true}).toReal) := by
  unfold badKeyIndFgAny
  linarith [prob_or_le_add_fg mx
      (fun x => (List.range S.N_id).any fun uIdx => (List.range S.N_spk_tot).any fun bIdx =>
        badKeyIndFgDh1At P maxLen uIdx bIdx (projSt x) (projLog x))
      (fun x => (List.range S.N_send_tot).any fun sIdx => (List.range S.N_spk_tot).any fun bIdx =>
        badKeyIndFgDh3At P maxLen sIdx bIdx (projSt x) (projLog x)),
    toReal_any_double_range_le_sum2 mx S.N_id S.N_spk_tot (fun uIdx bIdx x => badKeyIndFgDh1At P maxLen uIdx bIdx (projSt x) (projLog x)),
    toReal_any_double_range_le_sum2 mx S.N_send_tot S.N_spk_tot (fun sIdx bIdx x => badKeyIndFgDh3At P maxLen sIdx bIdx (projSt x) (projLog x))]

/-! ## Algebraic `x25519` and `ddhEqPure` lemmas -/

theorem x25519_eq_iff_pow8_eq (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (a pk1 pk2 : Bytes) (ha : a.length = 32) (hpk1 : pk1.length = 32) (hpk2 : pk2.length = 32) :
    P.x25519 a pk1 = P.x25519 a pk2 ↔ P.pow8 pk1 = P.pow8 pk2 :=
  ⟨hP.x25519_inj_pow8 a pk1 pk2 ha hpk1 hpk2, hP.x25519_pow8_congr a pk1 pk2 hpk1 hpk2⟩

theorem ddhEqPure_pair_pair_same_right_iff (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (v pk1 pk2 pk3 pk4 : Bytes) (hv : v.length = 32) (hpk1 : pk1.length = 32) (hpk3 : pk3.length = 32)
    (h2 : P.pow8 pk2 = P.pow8 (P.x25519Base v)) (h4 : P.pow8 pk4 = P.pow8 (P.x25519Base v)) :
    ddhEqPure P.isValidDhTriple (mkPairPosPure P pk1 pk2) (mkPairPosPure P pk3 pk4) =
      (P.x25519 v pk1 == P.x25519 v pk3) := by
  unfold ddhEqPure mkPairPosPure; rw [h2, h4]; apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, x25519_eq_iff_pow8_eq P hP v pk1 pk3 hv hpk1 hpk3]
  exact ⟨fun h => h.elim (·.1) (fun ⟨a, b⟩ => a.trans b), fun h => Or.inl ⟨h, trivial⟩⟩

theorem ddhEqPure_pair_pair_same_left_iff (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (u pk1 pk2 pk3 pk4 : Bytes) (hu : u.length = 32) (hpk2 : pk2.length = 32) (hpk4 : pk4.length = 32)
    (h1 : P.pow8 pk1 = P.pow8 (P.x25519Base u)) (h3 : P.pow8 pk3 = P.pow8 (P.x25519Base u)) :
    ddhEqPure P.isValidDhTriple (mkPairPosPure P pk1 pk2) (mkPairPosPure P pk3 pk4) =
      (P.x25519 u pk2 == P.x25519 u pk4) := by
  unfold ddhEqPure mkPairPosPure; rw [h1, h3]; apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, x25519_eq_iff_pow8_eq P hP u pk2 pk4 hu hpk2 hpk4]
  exact ⟨fun h => h.elim (·.2) (fun ⟨a, b⟩ => b.trans a), fun h => Or.inl ⟨trivial, h⟩⟩

/-! ## Single-slot pre-sampling -/

theorem evalDist_simulateQ_preSample_slot_eq_of_hasFired {ι α κ St : Type} {QSpec : OracleSpec.{0, 0} ι}
    (hasFired : St → Prop) (implLazy : QueryImpl QSpec (StateT St ProbComp))
    (implPre : κ → QueryImpl QSpec (StateT St ProbComp))
    (hAfter : ∀ (q : ι) (st : St), hasFired st →
      (∀ k, (implPre k q).run st = (implLazy q).run st) ∧
      (∀ x ∈ support ((implLazy q).run st), hasFired x.2))
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) (hFired : hasFired st) (k : κ)
    (obs : α × St → ProbComp Bool) :
    let fullPre := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + implPre k
    let fullLazy := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + implLazy
    𝒟[(simulateQ fullPre oa).run st >>= obs] = 𝒟[(simulateQ fullLazy oa).run st >>= obs] := by
  intro fullPre fullLazy
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => rfl
  | query_bind q oa ih =>
    dsimp only [fullPre, fullLazy]
    cases q with
    | inl uq =>
      rw [simulateQ_run_query_inl, simulateQ_run_query_inl, bind_assoc, bind_assoc]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun u _ => ih u st hFired
    | inr gq =>
      rw [simulateQ_run_query_inr, simulateQ_run_query_inr, bind_assoc, bind_assoc, (hAfter gq st hFired).1 k]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx => ih x.1 x.2 ((hAfter gq st hFired).2 x hx)

theorem evalDist_simulateQ_preSample_slot_eq_c0 {ι α κ α0 St : Type} {QSpec : OracleSpec.{0, 0} ι}
    (samp : ProbComp κ) (c0 : ProbComp α0) (hasFired : St → Prop)
    (implLazy : QueryImpl QSpec (StateT St ProbComp)) (implPre : κ → QueryImpl QSpec (StateT St ProbComp))
    (hAfter : ∀ (q : ι) (st : St), hasFired st →
      (∀ k, (implPre k q).run st = (implLazy q).run st) ∧
      (∀ x ∈ support ((implLazy q).run st), hasFired x.2))
    (hBefore : ∀ (q : ι) (st : St), ¬ hasFired st →
      (∀ k, (implPre k q).run st = (implLazy q).run st) ∨
      ∃ (fPre : κ → α0 → ProbComp (QSpec.Range q × St)),
        (∀ k, (implPre k q).run st = (c0 >>= fPre k)) ∧
        (∀ obs : QSpec.Range q × St → ProbComp Bool,
          𝒟[(implLazy q).run st >>= obs] = 𝒟[c0 >>= fun a0 => samp >>= fun k => fPre k a0 >>= obs]) ∧
        (∀ a0, (∃ x0, ∀ k, fPre k a0 = pure x0) ∨ (∀ k, ∀ x ∈ support (fPre k a0), hasFired x.2)))
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) (obs : α × St → ProbComp Bool) :
    let fullPre (k : κ) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + implPre k
    let fullLazy := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + implLazy
    𝒟[samp >>= fun k => (simulateQ (fullPre k) oa).run st >>= obs] =
    𝒟[(simulateQ fullLazy oa).run st >>= obs] := by
  intro fullPre fullLazy
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, OracleComp.evalDist_bind_const]
  | query_bind q oa ih =>
    by_cases hFired : hasFired st
    · exact (OracleComp.evalDist_bind_congr_of_support _ _ (fun _ => (simulateQ fullLazy _).run st >>= obs)
        fun k _ => evalDist_simulateQ_preSample_slot_eq_of_hasFired hasFired implLazy implPre hAfter _ st hFired k obs).trans
        (OracleComp.evalDist_bind_const _ _)
    · dsimp only [fullPre, fullLazy]
      cases q with
      | inl uq =>
        simp_rw [simulateQ_run_query_inl, bind_assoc]; rw [OracleComp.evalDist_bind_bind_swap]
        exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun u _ => ih u st
      | inr gq =>
        simp_rw [simulateQ_run_query_inr, bind_assoc]
        rcases hBefore gq st hFired with hLeft | ⟨fPre, hPreEq, hLazyDist, hCases⟩
        · exact (OracleComp.evalDist_bind_congr_of_support _ _ _ fun k _ => by rw [hLeft k]).trans
            ((OracleComp.evalDist_bind_bind_swap samp ((implLazy gq).run st) _).trans
              (OracleComp.evalDist_bind_congr_of_support _ _ _ fun x _ => ih x.1 x.2))
        · refine (OracleComp.evalDist_bind_congr_of_support _ _ _ fun k _ => by rw [hPreEq k, bind_assoc]).trans
            ((OracleComp.evalDist_bind_bind_swap samp c0 _).trans ?_)
          refine (OracleComp.evalDist_bind_congr_of_support c0 _ _ fun a0 _ => ?_).trans
            (hLazyDist (fun x => (simulateQ fullLazy (oa x.1)).run x.2 >>= obs)).symm
          rcases hCases a0 with ⟨x0, hx0⟩ | hFireA0
          · exact (OracleComp.evalDist_bind_congr_of_support _ _ _ fun k _ => by rw [hx0 k, pure_bind]).trans
              ((ih x0.1 x0.2).trans ((OracleComp.evalDist_bind_const _ _).symm.trans
                (OracleComp.evalDist_bind_congr_of_support _ _ _ fun k _ => by rw [hx0 k, pure_bind])))
          · exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun k _ =>
              OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx =>
                evalDist_simulateQ_preSample_slot_eq_of_hasFired hasFired implLazy implPre hAfter
                  (oa x.1) x.2 (hFireA0 k x hx) k obs

theorem evalDist_simulateQ_preSample_slot_eq {ι α κ St : Type} {QSpec : OracleSpec.{0, 0} ι}
    (samp : ProbComp κ) (hasFired : St → Prop) (implLazy : QueryImpl QSpec (StateT St ProbComp))
    (implPre : κ → QueryImpl QSpec (StateT St ProbComp))
    (hAfter : ∀ (q : ι) (st : St), hasFired st →
      (∀ k, (implPre k q).run st = (implLazy q).run st) ∧
      (∀ x ∈ support ((implLazy q).run st), hasFired x.2))
    (hBefore : ∀ (q : ι) (st : St), ¬ hasFired st →
      (∀ k, (implPre k q).run st = (implLazy q).run st) ∨
      ((∀ obs : QSpec.Range q × St → ProbComp Bool,
        𝒟[samp >>= fun k => (implPre k q).run st >>= obs] = 𝒟[(implLazy q).run st >>= obs]) ∧
       (∀ k, ∀ x ∈ support ((implPre k q).run st), hasFired x.2)))
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) (obs : α × St → ProbComp Bool) :
    let fullPre (k : κ) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + implPre k
    let fullLazy := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + implLazy
    𝒟[samp >>= fun k => (simulateQ (fullPre k) oa).run st >>= obs] =
    𝒟[(simulateQ fullLazy oa).run st >>= obs] :=
  evalDist_simulateQ_preSample_slot_eq_c0 samp (pure ()) hasFired implLazy implPre hAfter
    (fun q s hF => (hBefore q s hF).imp id fun ⟨hD, hS⟩ =>
      ⟨fun k _ => (implPre k q).run s, fun _ => (pure_bind _ _).symm,
        fun o => by simpa [pure_bind] using (hD o).symm, fun _ => Or.inr hS⟩) oa st obs

/-! ## Pre-sampled `pqxdhKeyIndFgPreImpl` -/

theorem initSessionSlotIdx_sendOPK_lt {S : Setup} (u : Fin S.N_id) (i : Fin S.N_send_opk) :
    initSessionSlotIdx (.sendOPK u i) < S.N_send_opk_tot := by
  unfold initSessionSlotIdx Setup.N_send_opk_tot; nlinarith [u.isLt, i.isLt]

theorem initSessionSlotIdx_sendNoOPK_lt {S : Setup} (u : Fin S.N_id) (i : Fin S.N_send_no_opk) :
    initSessionSlotIdx (.sendNoOPK u i) < S.N_send_tot := by
  unfold initSessionSlotIdx Setup.N_send_tot Setup.N_send_no_opk_tot; nlinarith [u.isLt, i.isLt]

private theorem fin_flat_inj {M N : ℕ} {a1 a2 : Fin M} {b1 b2 : Fin N}
    (h : a1.val * N + b1.val = a2.val * N + b2.val) : a1 = a2 ∧ b1 = b2 := by
  have hb1 := b1.isLt; have hb2 := b2.isLt
  have ha1 : (a1.val * N + b1.val) / N = a1.val := by nat_divmod
  have ha2 : (a2.val * N + b2.val) / N = a2.val := by nat_divmod
  have ha : a1.val = a2.val := by rw [← ha1, ← ha2, h]
  exact ⟨Fin.ext ha, Fin.ext (by rw [ha] at h; omega)⟩

theorem initSessionSlotIdx_inj_of_lt {S : Setup} {sid1 sid2 : SessionId S}
    (h : initSessionSlotIdx sid1 = initSessionSlotIdx sid2)
    (hlt : initSessionSlotIdx sid2 < S.N_send_tot) : sid1 = sid2 := by
  cases sid1 with
  | sendOPK u1 i1 =>
    cases sid2 with
    | sendOPK u2 i2 =>
      rcases fin_flat_inj h with ⟨rfl, rfl⟩; rfl
    | sendNoOPK u2 i2 => have := initSessionSlotIdx_sendOPK_lt u1 i1; simp only [initSessionSlotIdx] at h this; omega
    | _ => simp only [initSessionSlotIdx] at hlt; omega
  | sendNoOPK u1 i1 =>
    cases sid2 with
    | sendOPK u2 i2 => have := initSessionSlotIdx_sendOPK_lt u2 i2; simp only [initSessionSlotIdx] at h this; omega
    | sendNoOPK u2 i2 =>
      simp only [initSessionSlotIdx] at h
      rcases fin_flat_inj (a1 := u1) (a2 := u2) (b1 := i1) (b2 := i2) (by omega) with ⟨rfl, rfl⟩; rfl
    | _ => simp only [initSessionSlotIdx] at hlt; omega
  | _ => simp only [initSessionSlotIdx] at h hlt; omega

theorem spkBundleFlatIdx_inj (S : Setup) (u1 u2 : Fin S.N_id) (j1 j2 : Fin S.N_recv)
    (heq : spkBundleFlatIdx S u1 j1 = spkBundleFlatIdx S u2 j2) : u1 = u2 ∧ j1 = j2 :=
  fin_flat_inj heq

@[expose] def hasFiredSpk (S : Setup) (bIdx : ℕ) (hst : KeyIndFgCutoffState S) : Prop :=
  ∃ (u₀ : Fin S.N_id) (j₀ : Fin S.N_recv),
    spkBundleFlatIdx S u₀ j₀ = bIdx ∧
    hst.base.spkBundles.any (fun (k, _) => k == (u₀.val, j₀.val)) = true

theorem spkBundles_any_of_hasFiredSpk (S : Setup) (bIdx : ℕ) (hst : KeyIndFgCutoffState S)
    (hFired : hasFiredSpk S bIdx hst) (u : Fin S.N_id) (j : Fin S.N_recv)
    (hb : (spkBundleFlatIdx S u j == bIdx) = true) :
    hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = true := by
  rcases hFired with ⟨u₀, j₀, hidx₀, hany₀⟩
  rcases spkBundleFlatIdx_inj S u u₀ j j₀ ((beq_iff_eq.mp hb).trans hidx₀.symm) with ⟨rfl, rfl⟩
  exact hany₀

@[expose] def hasFiredPrin (S : Setup) (uIdx : ℕ) (hst : KeyIndFgCutoffState S) : Prop :=
  hst.base.principals.any (fun (idx, _) => idx == uIdx) = true

@[expose] def hasFiredSess (S : Setup) (sIdx : ℕ) (hst : KeyIndFgCutoffState S) : Prop :=
  hst.base.sessions.any (fun e => initSessionSlotIdx e.sid == sIdx) = true

theorem sessions_any_of_hasFiredSess {S : Setup} (sIdx : ℕ) (hst : KeyIndFgCutoffState S)
    (hFired : hasFiredSess S sIdx hst) (sid : SessionId S)
    (hs : (initSessionSlotIdx sid == sIdx) = true) (hlt : initSessionSlotIdx sid < S.N_send_tot) :
    hst.base.sessions.any (fun e => e.sid == sid) = true := by
  rcases List.any_eq_true.mp hFired with ⟨e, he, hidx⟩
  exact List.any_eq_true.mpr ⟨e, he, beq_iff_eq.mpr
    (initSessionSlotIdx_inj_of_lt ((beq_iff_eq.mp hidx).trans (beq_iff_eq.mp hs).symm) hlt)⟩

@[simp] theorem StateT_run_mk {σ : Type} {m : Type → Type} {α : Type} (f : σ → m (α × σ)) (s : σ) :
    (StateT.mk f).run s = f s := rfl

@[expose] def liftFgBase {S : Setup} (m : StateT (KeyIndState S) ProbComp KeyIndResponse) :
    StateT (KeyIndFgCutoffState S) ProbComp KeyIndResponse :=
  StateT.mk (fun hst => do let (resp, base') ← m.run hst.base; return (resp, { hst with base := base' }))

@[expose] def fgPreInitPrin (useDh1 : Bool) (targetIdx : ℕ) (optUsk : Option Bytes)
    (S : Setup) (P : Primitives) (u : Fin S.N_id) :
    StateT (KeyIndState S) ProbComp KeyIndResponse := do
  let st ← get
  if st.principals.any (fun (idx, _) => idx == u.val) then return .noneResp
  let secIKA0 ← liftM (match optUsk with
    | some uSk => if useDh1 && (u.val == targetIdx) then pure uSk else sampleScalar32
    | none => sampleScalar32)
  let ikAPk := P.x25519Base secIKA0
  let secIKAsign ← liftM sampleScalar32
  let ikSignPk := P.sigPkGen secIKAsign
  let entry : PrincipalEntry := {
    secIKA0 := secIKA0, ikAPk := ikAPk, secIKAsign := secIKAsign, ikSignPk := ikSignPk, corrupted := false }
  set { st with principals := (u.val, entry) :: st.principals }
  return .initPrinResp ikAPk ikSignPk

@[expose] def fgPreGenSPK (targetSpkIdx : ℕ) (optVsk : Option Bytes)
    (S : Setup) (P : Primitives) (u : Fin S.N_id) (j : Fin S.N_recv) :
    StateT (KeyIndState S) ProbComp KeyIndResponse := do
  let st ← get
  if st.spkBundles.any (fun (k, _) => k == (u.val, j.val)) then return .noneResp
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val) | return .noneResp
  let spkSk ← liftM (match optVsk with
    | some vSk => if spkBundleFlatIdx S u j == targetSpkIdx then pure vSk else sampleScalar32
    | none => sampleScalar32)
  let spkPk := P.x25519Base spkSk
  let rSpk ← liftM sampleRandom64
  let spkSig := P.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk
  let (pqspkPk, pqspkSk) ← liftM (sampleKemKeyGen P)
  let rPq ← liftM sampleRandom64
  let pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq
  let bEntry : SpkBundleEntry := {
    spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
    pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
  set { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles }
  let bundleOut : PreKeyBundleInput := {
    ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
    opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
  return .bundleResp bundleOut

@[expose] def chooseInitPartnerDrKeyRand {S : Setup} (P : Primitives)
    (respSessions : List (KeyIndRespEntry S)) (s : KeyIndInitiatorEntry S) : ProbComp DRKey :=
  match keyIndPartnerRandKey? P respSessions s with
  | some k => pure k
  | none   => sampleDRKey96

theorem liftM_chooseInitPartnerDrKeyRand_bind {S : Setup} (P : Primitives)
    (respSessions : List (KeyIndRespEntry S)) (s : KeyIndInitiatorEntry S)
    {α : Type} (k : DRKey → StateT (KeyIndState S) ProbComp α) :
    (liftM (chooseInitPartnerDrKeyRand P respSessions s) >>= k) =
      (match keyIndPartnerRandKey? P respSessions s with
       | some rk => pure rk >>= k
       | none    => liftM sampleDRKey96 >>= k) := by
  unfold chooseInitPartnerDrKeyRand; cases keyIndPartnerRandKey? P respSessions s <;> rfl

@[expose] def fgPreInitiate (useDh1 : Bool) (targetIdx : ℕ) (optUsk : Option Bytes)
    (S : Setup) (P : Primitives) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) :
    StateT (KeyIndState S) ProbComp KeyIndResponse := do
  let st ← get
  if st.sessions.any (fun e => e.sid == sid) then return .noneResp
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val) | return .noneResp
  if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then return .noneResp
  let ekASk ← liftM (match optUsk with
    | some uSk => if !useDh1 && (initSessionSlotIdx sid == targetIdx) then pure uSk else sampleScalar32
    | none => sampleScalar32)
  let kemCoins ← liftM sampleCoins32
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return .noneResp
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins | return .noneResp
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKeyReal, roCache') ← liftM (evalHkdfOrRo true P st.roCache secrets)
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
  let (spkHon, opkHon, pqspkHon) := checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : KeyIndInitiatorEntry S := {
    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
    peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
    spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon, ekASk := ekASk,
    fresh := honestPeer.isSome, drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
  let drKeyRand ← liftM (chooseInitPartnerDrKeyRand P st.respSessions sessEntry)
  set { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions, roCache := roCache' }
  match findHonestPrincipal P st.principals bundle.ikB with
  | some _ => return .hdrResp hdr
  | none   => return .initUnfreshResp drKeyReal hdr

@[expose] def pqxdhKeyIndFgPreImpl (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (optUsk optVsk : Option Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp)
  | .initPrin u => liftFgBase (fgPreInitPrin useDh1 targetIdx optUsk S P u)
  | .genSPK u j => liftFgBase (fgPreGenSPK targetSpkIdx optVsk S P u j)
  | .initiateOPK u i bundle =>
    liftFgBase (do let _ ← get; if bundle.opkB?.isNone then return .noneResp
                   fgPreInitiate useDh1 targetIdx optUsk S P (.sendOPK u i) u bundle)
  | .initiateNoOPK u i bundle =>
    liftFgBase (do let _ ← get; if bundle.opkB?.isSome then return .noneResp
                   fgPreInitiate useDh1 targetIdx optUsk S P (.sendNoOPK u i) u bundle)
  | q => pqxdhKeyIndFgImpl S P q

theorem pqxdhKeyIndFgPreImpl_none_none_eq {S : Setup} (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (P : Primitives) :
    pqxdhKeyIndFgPreImpl useDh1 targetIdx targetSpkIdx none none S P = pqxdhKeyIndFgImpl S P := by
  funext q
  cases q <;> first | rfl | (unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl liftFgBase fgPreInitiate runKeyIndInitiate; simp only [liftM_chooseInitPartnerDrKeyRand_bind]; rfl)

theorem mem_support_liftFgBase {S : Setup} (m : StateT (KeyIndState S) ProbComp KeyIndResponse)
    (hst : KeyIndFgCutoffState S) (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((liftFgBase m).run hst)) :
    (x.1, x.2.base) ∈ support (m.run hst.base) ∧ x.2.advRoLog = hst.advRoLog := by
  unfold liftFgBase at hx
  simp only [StateT_run_mk, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
  rcases hx with ⟨⟨r, b'⟩, hb, hEq⟩; cases hEq; exact ⟨hb, rfl⟩

theorem mem_support_recordKeyIndResp {S : Setup} (P : Primitives) (r : KeyIndRespEntry S)
    (st : KeyIndState S) (x : Unit × KeyIndState S)
    (hx : x ∈ support ((recordKeyIndResp S P r).run st)) :
    x.2.principals = st.principals ∧ x.2.spkBundles = st.spkBundles ∧
      x.2.opkEntries = st.opkEntries ∧ x.2.sessions = st.sessions := by
  unfold recordKeyIndResp at hx; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
  cases hF : st.sessions.find? (fun s => keyIndPartner P s r) with
  | none =>
    rw [hF] at hx
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact ⟨rfl, rfl, rfl, rfl⟩
  | some _ =>
    rw [hF] at hx
    simp only [StateT.run_set, support_pure, Set.mem_singleton_iff] at hx
    rw [(Prod.mk.inj hx).2]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem mem_support_fgPreInitiate_elim {S : Setup} (useDh1 : Bool) (sIdx : ℕ)
    (optUsk : Option Bytes) (P : Primitives) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (st : KeyIndState S) (x : KeyIndResponse × KeyIndState S)
    (hx : x ∈ support ((fgPreInitiate useDh1 sIdx optUsk S P sid u bundle).run st)) {Φ : Prop}
    (hUnch : x.2 = st → Φ)
    (hCons : ∀ (s : KeyIndInitiatorEntry S) (roCache' : List (Bytes × DRKey)),
      st.sessions.any (fun e => e.sid == s.sid) = false →
      x.2 = { st with roCache := roCache', sessions := s :: st.sessions } → Φ) : Φ := by
  have hPure : ∀ {r0 : KeyIndResponse}, x ∈ support ((pure r0 : StateT _ ProbComp _).run st) → Φ :=
    fun h => hUnch (by simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h; exact (Prod.mk.inj h).2)
  unfold fgPreInitiate at hx; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
  cases hAny : st.sessions.any (fun e => e.sid == sid) <;> rw [hAny] at hx
  swap; · exact hPure (by simpa only [↓reduceIte] using hx)
  simp only [Bool.false_eq_true, ↓reduceIte] at hx
  cases hP : st.principals.find? (fun (idx, _) => idx == u.val) <;> rw [hP] at hx; · exact hPure hx
  dsimp only at hx
  cases hK : koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle <;> rw [hK] at hx
  · exact hPure (by simpa only [Bool.not_false, ↓reduceIte] using hx)
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
    monadLift_self, bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨ekASk, _, kemCoins, _, hb⟩
  split_ifs at hb; · exact hPure hb
  cases hEnc : P.kemEncaps bundle.pqspkB kemCoins <;> rw [hEnc] at hb; · exact hPure hb
  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
    bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hb
  rcases hb with ⟨⟨_, roCache'⟩, _, _, _, hb⟩
  cases hF : findHonestPrincipal P st.principals bundle.ikB <;>
    (rw [hF] at hb; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hb
     exact hCons _ roCache' hAny (Prod.mk.inj hb).2)

theorem mem_support_pqxdhKeyIndFgPreImpl_elim {S : Setup} (useDh1 : Bool)
    (targetIdx targetSpkIdx : ℕ) (optUsk optVsk : Option Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl useDh1 targetIdx targetSpkIdx optUsk optVsk S P q).run hst))
    {Φ : Prop}
    (hUnch : x.2.base.principals = hst.base.principals → x.2.base.spkBundles = hst.base.spkBundles →
      x.2.base.opkEntries = hst.base.opkEntries → x.2.base.sessions = hst.base.sessions → Φ)
    (hInitPrin : ∀ (u : Fin S.N_id) (e : PrincipalEntry), q = .initPrin u →
      hst.base.principals.any (fun (idx, _) => idx == u.val) = false →
      x.2.base = { hst.base with principals := (u.val, e) :: hst.base.principals } → Φ)
    (hCorruptIK : ∀ (u : Fin S.N_id) (u1 : Nat) (entry1 : PrincipalEntry), q = .corruptIK u →
      hst.base.principals.find? (fun (idx, _) => idx == u.val) = some (u1, entry1) →
      x.2.base = { hst.base with principals := hst.base.principals.map (fun (idx, e) =>
        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) } → Φ)
    (hGenSPK : ∀ (u : Fin S.N_id) (j : Fin S.N_recv) (bEntry : SpkBundleEntry), q = .genSPK u j →
      hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false → bEntry.revealed = false →
      (∀ vSk, optVsk = some vSk → (spkBundleFlatIdx S u j == targetSpkIdx) = true →
        bEntry.spkSk = vSk ∧ bEntry.spkPk = P.x25519Base vSk) →
      x.2.base = { hst.base with spkBundles := ((u.val, j.val), bEntry) :: hst.base.spkBundles } → Φ)
    (hGenOPK : ∀ (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (oEntry : OpkEntry),
      q = .genOPK u j o → hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false →
      oEntry.consumed = false →
      x.2.base = { hst.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: hst.base.opkEntries } → Φ)
    (hInitiate : ∀ (s : KeyIndInitiatorEntry S) (roCache' : List (Bytes × DRKey)),
      hst.base.sessions.any (fun e => e.sid == s.sid) = false →
      x.2.base = { hst.base with roCache := roCache', sessions := s :: hst.base.sessions } → Φ)
    (hAcceptOPK : ∀ (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk),
      x.2.base.principals = hst.base.principals → x.2.base.spkBundles = hst.base.spkBundles →
      x.2.base.sessions = hst.base.sessions →
      x.2.base.opkEntries = hst.base.opkEntries.map (fun (idx, e) =>
        if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)) → Φ)
    (hSessMap : ∀ (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S),
      (∀ s, (f s).sid = s.sid) → (∀ s, (f s).peerIkPk = s.peerIkPk) →
      (∀ s, (f s).peerSpkPk = s.peerSpkPk) → (∀ s, (f s).peerOpkPk? = s.peerOpkPk?) →
      x.2.base.principals = hst.base.principals → x.2.base.spkBundles = hst.base.spkBundles →
      x.2.base.opkEntries = hst.base.opkEntries → x.2.base.sessions = hst.base.sessions.map f → Φ)
    (hRevealSpk : ∀ (u : Fin S.N_id) (j : Fin S.N_recv),
      x.2.base = { hst.base with spkBundles := hst.base.spkBundles.map (fun (idx, b) =>
        if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) } → Φ) : Φ := by
  have hUnchB : ∀ {b' : KeyIndState S}, x.2.base = b' →
      b'.principals = hst.base.principals → b'.spkBundles = hst.base.spkBundles →
      b'.opkEntries = hst.base.opkEntries → b'.sessions = hst.base.sessions → Φ :=
    fun hB h1 h2 h3 h4 => hUnch (hB ▸ h1) (hB ▸ h2) (hB ▸ h3) (hB ▸ h4)
  have unchanged : x.2.base = hst.base → Φ := fun hB => hUnchB hB rfl rfl rfl rfl
  have hPure : ∀ {r0 : KeyIndResponse}, (x.1, x.2.base) ∈ support ((pure r0 : StateT _ ProbComp _).run hst.base) → Φ :=
    fun h => unchanged (by simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at h; exact (Prod.mk.inj h).2)
  have hSetPure : ∀ {b' : KeyIndState S} {r0 : KeyIndResponse},
      (x.1, x.2.base) ∈ support ((set b' >>= fun _ => pure r0 : StateT _ ProbComp _).run hst.base) → x.2.base = b' :=
    fun h => by simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at h; exact (Prod.mk.inj h).2
  have hMapSess : ∀ (sid : SessionId S) (g : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S),
      (∀ s, (g s).sid = s.sid) → (∀ s, (g s).peerIkPk = s.peerIkPk) →
      (∀ s, (g s).peerSpkPk = s.peerSpkPk) → (∀ s, (g s).peerOpkPk? = s.peerOpkPk?) →
      x.2.base = { hst.base with sessions := hst.base.sessions.map (fun s => if s.sid == sid then g s else s) } → Φ :=
    fun sid g h1 h2 h3 h4 hB =>
      hSessMap (fun s => if s.sid == sid then g s else s)
        (fun s => by cases s.sid == sid <;> simp [h1]) (fun s => by cases s.sid == sid <;> simp [h2])
        (fun s => by cases s.sid == sid <;> simp [h3]) (fun s => by cases s.sid == sid <;> simp [h4])
        (by rw [hB]) (by rw [hB]) (by rw [hB]) (by rw [hB])
  have hAccTail : ∀ {r0 : KeyIndRespEntry S} {stMid : KeyIndState S} {ikAPk : Bytes} {drKey : DRKey} {y},
      y ∈ support ((recordKeyIndResp S P r0).run stMid) →
      (x.1, x.2.base) ∈ support ((match findHonestPrincipal P hst.base.principals ikAPk with
        | some _ => pure KeyIndResponse.acceptFreshResp | none => pure (KeyIndResponse.drKeyResp drKey) :
        StateT (KeyIndState S) ProbComp KeyIndResponse).run y.2) →
      x.2.base.principals = stMid.principals ∧ x.2.base.spkBundles = stMid.spkBundles ∧
      x.2.base.opkEntries = stMid.opkEntries ∧ x.2.base.sessions = stMid.sessions := by
    intro r0 stMid ikAPk drKey y hy hb
    rcases mem_support_recordKeyIndResp P r0 stMid y hy with ⟨h1, h2, h3, h4⟩
    cases hF : findHonestPrincipal P hst.base.principals ikAPk <;>
      (rw [hF] at hb; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hb
       have hEq := (Prod.mk.inj hb).2; exact ⟨hEq ▸ h1, hEq ▸ h2, hEq ▸ h3, hEq ▸ h4⟩)
  have hBaseOf : ∀ {m : StateT (KeyIndState S) ProbComp KeyIndResponse},
      x ∈ support ((liftFgBase m).run hst) → (x.1, x.2.base) ∈ support (m.run hst.base) :=
    fun h => (mem_support_liftFgBase _ hst x h).1
  have hImplOf : ∀ {m : KeyIndState S → StateT (KeyIndState S) ProbComp KeyIndResponse},
      (x.1, x.2.base) ∈ support ((do let s ← get; m s).run hst.base) → (x.1, x.2.base) ∈ support ((m hst.base).run hst.base) :=
    fun h => by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using h
  have hAccRun : ∀ {mkR : DRKey × List (Bytes × DRKey) → KeyIndRespEntry S}
      {mkSt : DRKey × List (Bytes × DRKey) → KeyIndState S}
      {ikAPk : Bytes} {m : ProbComp (DRKey × List (Bytes × DRKey))}
      (h : (x.1, x.2.base) ∈ support (((do
        let p ← liftM m
        set (mkSt p)
        recordKeyIndResp S P (mkR p)
        match findHonestPrincipal P hst.base.principals ikAPk with
        | some _ => return KeyIndResponse.acceptFreshResp | none => return KeyIndResponse.drKeyResp p.1) :
        StateT (KeyIndState S) ProbComp KeyIndResponse).run hst.base)),
      ∃ p, x.2.base.principals = (mkSt p).principals ∧ x.2.base.spkBundles = (mkSt p).spkBundles ∧
        x.2.base.opkEntries = (mkSt p).opkEntries ∧ x.2.base.sessions = (mkSt p).sessions := fun h => by
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      bind_assoc, pure_bind, MonadAttach.mem_support_bind] at h
    rcases h with ⟨p, _, _, hy, hb⟩; exact ⟨p, hAccTail hy hb⟩
  cases q with
  | initPrin u =>
    have hb := hImplOf (by unfold pqxdhKeyIndFgPreImpl fgPreInitPrin at hx; exact hBaseOf hx)
    cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val) <;> rw [hAny] at hb
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff] at hb
      rcases hb with ⟨_, _, _, _, hEq⟩; exact hInitPrin u _ rfl hAny (Prod.mk.inj hEq).2
    · exact hPure (by simpa only [↓reduceIte] using hb)
  | genSPK u j =>
    have hb := hImplOf (by unfold pqxdhKeyIndFgPreImpl fgPreGenSPK at hx; exact hBaseOf hx)
    cases hAny : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) <;> rw [hAny] at hb
    swap; · exact hPure (by simpa only [↓reduceIte] using hb)
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    cases hP : hst.base.principals.find? (fun (idx, _) => idx == u.val) <;> rw [hP] at hb; · exact hPure hb
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
      bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hb
    rcases hb with ⟨spkSk, hSk, _, _, _, _, _, _, hEq⟩
    refine hGenSPK u j _ rfl hAny rfl (fun vSk hOpt hSlot => ?_) (Prod.mk.inj hEq).2
    subst hOpt; simp only [hSlot, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hSk; subst hSk; exact ⟨rfl, rfl⟩
  | initiateOPK u i bundle =>
    have hb := hImplOf (hBaseOf hx); split_ifs at hb; · exact hPure hb
    exact mem_support_fgPreInitiate_elim useDh1 targetIdx optUsk P (.sendOPK u i) u bundle hst.base (x.1, x.2.base) hb unchanged hInitiate
  | initiateNoOPK u i bundle =>
    have hb := hImplOf (hBaseOf hx); split_ifs at hb; · exact hPure hb
    exact mem_support_fgPreInitiate_elim useDh1 targetIdx optUsk P (.sendNoOPK u i) u bundle hst.base (x.1, x.2.base) hb unchanged hInitiate
  | corruptIK u =>
    have hb := hImplOf (by unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl at hx; exact hBaseOf hx)
    dsimp only at hb
    cases hFU : hst.base.principals.find? (fun (idx, _) => idx == u.val) <;> rw [hFU] at hb
    · exact hPure hb
    · exact hCorruptIK u _ _ rfl hFU (hSetPure hb)
  | genOPK u j o =>
    have hb := hImplOf (by unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl at hx; exact hBaseOf hx)
    dsimp only at hb
    cases hAny : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) <;> rw [hAny] at hb
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff] at hb
      rcases hb with ⟨_, _, hEq⟩; exact hGenOPK u j o _ rfl hAny rfl (Prod.mk.inj hEq).2
    · exact hPure (by simpa only [↓reduceIte] using hb)
  | acceptOPK k j o hdr =>
    have hb := hImplOf (by unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl at hx; exact hBaseOf hx)
    dsimp only at hb; split_ifs at hb <;> try exact hPure hb
    cases hK : hst.base.principals.find? (fun (idx, _) => idx == k.val) <;> rw [hK] at hb; · exact hPure hb
    cases hB : hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) <;> rw [hB] at hb; · exact hPure hb
    cases hO : hst.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) <;> rw [hO] at hb; · exact hPure hb
    dsimp only at hb; split_ifs at hb; · exact hPure hb
    cases hA : Model.acceptKeys P _ <;> rw [hA] at hb; · exact hPure hb
    cases hD : P.kemDecaps _ hdr.kemCt <;> rw [hD] at hb; · exact hPure hb
    rcases hAccRun hb with ⟨_, h1, h2, h3, h4⟩; exact hAcceptOPK k j o h1 h2 h4 h3
  | acceptNoOPK k j l hdr =>
    have hb := hImplOf (by unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl at hx; exact hBaseOf hx)
    dsimp only at hb; split_ifs at hb <;> try exact hPure hb
    cases hK : hst.base.principals.find? (fun (idx, _) => idx == k.val) <;> rw [hK] at hb; · exact hPure hb
    cases hB : hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) <;> rw [hB] at hb; · exact hPure hb
    dsimp only at hb
    cases hA : Model.acceptKeys P _ <;> rw [hA] at hb; · exact hPure hb
    cases hD : P.kemDecaps _ hdr.kemCt <;> rw [hD] at hb; · exact hPure hb
    rcases hAccRun hb with ⟨_, h1, h2, h3, h4⟩; exact hUnch h1 h2 h3 h4
  | testSession sid =>
    have hb := hImplOf (by unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl at hx; exact hBaseOf hx)
    dsimp only at hb; split at hb; · exact hPure hb
    cases hS : hst.base.sessions.find? (fun e => e.sid == sid) <;> rw [hS] at hb
    · cases hR : hst.base.respSessions.find? (fun r => r.sid == sid) <;> rw [hR] at hb; · exact hPure hb
      exact hUnchB (hSetPure hb) rfl rfl rfl rfl
    · exact hMapSess sid (fun s => { s with tested := true }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hSetPure hb)
  | revealSessionKey sid =>
    have hb := hImplOf (by unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl at hx; exact hBaseOf hx)
    dsimp only at hb
    cases hS : hst.base.sessions.find? (fun e => e.sid == sid) <;> rw [hS] at hb
    · cases hR : hst.base.respSessions.find? (fun r => r.sid == sid) <;> rw [hR] at hb; · exact hPure hb
      dsimp only at hb; split_ifs at hb; · exact hPure hb
      exact hUnchB (hSetPure hb) rfl rfl rfl rfl
    · dsimp only at hb; split_ifs at hb; · exact hPure hb
      exact hMapSess sid (fun s => { s with revealed := true }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hSetPure hb)
  | roQuery secrets =>
    unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl at hx
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, _⟩, _, hEq⟩; exact hUnchB (congrArg KeyIndFgCutoffState.base (Prod.mk.inj hEq).2) rfl rfl rfl rfl
  | revealDhSecrets =>
    have hb := hImplOf (by unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl at hx; exact hBaseOf hx)
    exact hPure (by simpa only [↓reduceIte] using hb)
  | registerKey sk =>
    have hb := hImplOf (by unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl registerAdvKey at hx; exact hBaseOf hx)
    dsimp only at hb; split_ifs at hb; · exact hPure hb
    exact hUnchB (hSetPure hb) rfl rfl rfl rfl
  | revealSpkSk u j =>
    have hb := hImplOf (by unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl at hx; exact hBaseOf hx)
    dsimp only at hb
    cases hF : hst.base.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) <;> rw [hF] at hb
    · exact hPure hb
    · exact hRevealSpk u j (hSetPure hb)

theorem pqxdhKeyIndFgPreImpl_preserves_hasFired {S : Setup} (useDh1 : Bool)
    (targetIdx targetSpkIdx : ℕ) (optUsk optVsk : Option Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S) (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((pqxdhKeyIndFgPreImpl useDh1 targetIdx targetSpkIdx optUsk optVsk S P q).run hst)) :
    (∀ bIdx, hasFiredSpk S bIdx hst → hasFiredSpk S bIdx x.2) ∧
    (∀ uIdx, hasFiredPrin S uIdx hst → hasFiredPrin S uIdx x.2) ∧
    (∀ sIdx, hasFiredSess S sIdx hst → hasFiredSess S sIdx x.2) := by
  have hMapAny : ∀ {α : Type} (l : List α) (f : α → α) (p : α → Bool),
      (∀ a, p (f a) = p a) → l.any p = true → (l.map f).any p = true := fun l f p hf h => by
    rw [List.any_map]; simpa only [Function.comp_def, hf] using h
  have hS0 : x.2.base.spkBundles = hst.base.spkBundles → ∀ bIdx, hasFiredSpk S bIdx hst → hasFiredSpk S bIdx x.2 :=
    fun h _ ⟨u, j, h1, h2⟩ => ⟨u, j, h1, h ▸ h2⟩
  have hP0 : x.2.base.principals = hst.base.principals → ∀ uIdx, hasFiredPrin S uIdx hst → hasFiredPrin S uIdx x.2 :=
    fun h _ hp => by unfold hasFiredPrin at hp ⊢; rwa [h]
  have hSe0 : x.2.base.sessions = hst.base.sessions → ∀ sIdx, hasFiredSess S sIdx hst → hasFiredSess S sIdx x.2 :=
    fun h _ hs => by unfold hasFiredSess at hs ⊢; rwa [h]
  refine mem_support_pqxdhKeyIndFgPreImpl_elim useDh1 targetIdx targetSpkIdx optUsk optVsk P q hst x hx
    (fun hP hS _ hSe => ⟨hS0 hS, hP0 hP, hSe0 hSe⟩)
    (fun _ _ _ _ hB => ⟨hS0 (by rw [hB]), fun _ h => by unfold hasFiredPrin at h ⊢; rw [hB]; simp [h], hSe0 (by rw [hB])⟩)
    (fun _ _ _ _ _ hB => ⟨hS0 (by rw [hB]),
      fun _ h => by unfold hasFiredPrin at h ⊢; rw [hB]; exact hMapAny _ _ _ (fun ⟨_, _⟩ => by cond_solve!) h,
      hSe0 (by rw [hB])⟩)
    (fun _ _ _ _ _ _ _ hB => ⟨fun _ ⟨u, j, h1, h2⟩ => ⟨u, j, h1, by rw [hB]; simp [h2]⟩, hP0 (by rw [hB]), hSe0 (by rw [hB])⟩)
    (fun _ _ _ _ _ _ _ hB => ⟨hS0 (by rw [hB]), hP0 (by rw [hB]), hSe0 (by rw [hB])⟩)
    (fun _ _ _ hB => ⟨hS0 (by rw [hB]), hP0 (by rw [hB]), fun _ h => by unfold hasFiredSess at h ⊢; rw [hB]; simp [h]⟩)
    (fun _ _ _ hP hS hSe _ => ⟨hS0 hS, hP0 hP, hSe0 hSe⟩)
    (fun f hfSid _ _ _ hP hS _ hSe => ⟨hS0 hS, hP0 hP,
      fun _ h => by unfold hasFiredSess at h ⊢; rw [hSe]; exact hMapAny _ _ _ (fun s => by simp [hfSid s]) h⟩)
    (fun _ _ hB => ⟨fun _ ⟨u, j, h1, h2⟩ => ⟨u, j, h1, by rw [hB]; exact hMapAny _ _ _ (fun ⟨_, _⟩ => by cond_solve!) h2⟩,
      hP0 (by rw [hB]), hSe0 (by rw [hB])⟩)

theorem evalDist_preSample_guarded_slot {S : Setup} {α : Type}
    (fired : KeyIndFgCutoffState S → Prop)
    (impl : Option Bytes → QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (hPres : ∀ q s x, x ∈ support ((impl none q).run s) → fired s → fired x.2)
    (hStep : ∀ q s,
      (∀ sk, (impl (some sk) q).run s = (impl none q).run s) ∨
      (¬ fired s ∧
        (∀ obs' : (keyIndSpec S).Range q × KeyIndFgCutoffState S → ProbComp Bool,
          𝒟[(impl none q).run s >>= obs'] =
          𝒟[sampleScalar32 >>= fun sk => (impl (some sk) q).run s >>= obs']) ∧
        (∀ sk x, x ∈ support ((impl (some sk) q).run s) → fired x.2)))
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let uL := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp)
    𝒟[sampleScalar32 >>= fun sk => (simulateQ (uL + impl (some sk)) oa).run hst >>= obs] =
    𝒟[(simulateQ (uL + impl none) oa).run hst >>= obs] :=
  evalDist_simulateQ_preSample_slot_eq sampleScalar32 fired (impl none) (fun sk => impl (some sk))
    (fun q s hF => ⟨fun sk => (hStep q s).elim (fun h => h sk) (fun h => (h.1 hF).elim),
      fun x hx => hPres q s x hx hF⟩)
    (fun q s _ => (hStep q s).elim Or.inl fun h => Or.inr ⟨fun obs' => (h.2.1 obs').symm, h.2.2⟩) oa hst obs

theorem evalDist_preSample_V_gen {S : Setup} {α : Type}
    (targetSpkIdx : ℕ) (P : Primitives)
    (impl : Option Bytes → QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (hGen : ∀ opt u j, impl opt (.genSPK u j) = liftFgBase (fgPreGenSPK targetSpkIdx opt S P u j))
    (hOther : ∀ q, (∀ u j, q ≠ .genSPK u j) → ∀ vSk, impl (some vSk) q = impl none q)
    (hPres : ∀ q s x, x ∈ support ((impl none q).run s) →
      hasFiredSpk S targetSpkIdx s → hasFiredSpk S targetSpkIdx x.2)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let uL := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp)
    𝒟[sampleScalar32 >>= fun vSk => (simulateQ (uL + impl (some vSk)) oa).run hst >>= obs] =
    𝒟[(simulateQ (uL + impl none) oa).run hst >>= obs] := by
  refine evalDist_preSample_guarded_slot (hasFiredSpk S targetSpkIdx) impl hPres (fun q s => ?_) oa hst obs
  cases q with
  | genSPK u j =>
    simp only [hGen]; unfold liftFgBase fgPreGenSPK
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases hAny : s.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    swap; · exact Or.inl fun _ => rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases s.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => exact Or.inl fun _ => rfl
    | some p =>
      rcases p with ⟨_, _⟩; dsimp only
      cases hSlot : (spkBundleFlatIdx S u j == targetSpkIdx)
      · exact Or.inl fun _ => by simp
      · refine Or.inr ⟨fun hF => (by rw [spkBundles_any_of_hasFiredSpk S targetSpkIdx s hF u j hSlot] at hAny; cases hAny),
          fun _ => by simp only [↓reduceIte, StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind, bind_assoc],
          fun _ _ hx => ?_⟩
        simp only [↓reduceIte, StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self,
          StateT.run_set, pure_bind, bind_assoc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨_, _, _, _, _, _, hEq⟩
        exact ⟨u, j, beq_iff_eq.mp hSlot, by rw [(Prod.mk.inj hEq).2]; simp⟩
  | _ => exact Or.inl fun sk => by rw [hOther _ (fun _ _ h => by cases h)]

theorem evalDist_preSample_V_pqxdhKeyIndFgPreImpl {S : Setup} {α : Type}
    (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (optUsk : Option Bytes) (P : Primitives)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let fullPre (vSk : Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl useDh1 targetIdx targetSpkIdx optUsk (some vSk) S P
    let fullLazy := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl useDh1 targetIdx targetSpkIdx optUsk none S P
    𝒟[sampleScalar32 >>= fun vSk => (simulateQ (fullPre vSk) oa).run hst >>= obs] =
    𝒟[(simulateQ fullLazy oa).run hst >>= obs] :=
  evalDist_preSample_V_gen targetSpkIdx P
    (fun opt => pqxdhKeyIndFgPreImpl useDh1 targetIdx targetSpkIdx optUsk opt S P)
    (fun _ _ _ => rfl) (fun q hq _ => by cases q with | genSPK u j => exact absurd rfl (hq u j) | _ => rfl)
    (fun q s x hx hF => (pqxdhKeyIndFgPreImpl_preserves_hasFired useDh1 targetIdx targetSpkIdx optUsk none P q s x hx).1 targetSpkIdx hF)
    oa hst obs

theorem evalDist_preSample_U_dh1_pqxdhKeyIndFgPreImpl {S : Setup} {α : Type}
    (targetIdx targetSpkIdx : ℕ) (optVsk : Option Bytes) (P : Primitives)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let fullPre (uSk : Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl true targetIdx targetSpkIdx (some uSk) optVsk S P
    let fullLazy := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp) +
      pqxdhKeyIndFgPreImpl true targetIdx targetSpkIdx none optVsk S P
    𝒟[sampleScalar32 >>= fun uSk => (simulateQ (fullPre uSk) oa).run hst >>= obs] =
    𝒟[(simulateQ fullLazy oa).run hst >>= obs] := by
  refine evalDist_preSample_guarded_slot (hasFiredPrin S targetIdx)
    (fun opt => pqxdhKeyIndFgPreImpl true targetIdx targetSpkIdx opt optVsk S P)
    (fun q s x hx hF => (pqxdhKeyIndFgPreImpl_preserves_hasFired true targetIdx targetSpkIdx none optVsk P q s x hx).2.1 targetIdx hF)
    (fun q s => ?_) oa hst obs
  cases q with
  | initPrin u =>
    unfold pqxdhKeyIndFgPreImpl fgPreInitPrin liftFgBase
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, Bool.true_and]
    cases hAny : s.base.principals.any (fun (idx, _) => idx == u.val)
    swap; · exact Or.inl fun _ => rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hSlot : (u.val == targetIdx)
    · exact Or.inl fun _ => by simp
    · refine Or.inr ⟨fun hF => (by unfold hasFiredPrin at hF; rw [← beq_iff_eq.mp hSlot] at hF; rw [hF] at hAny; cases hAny),
        fun _ => by simp only [↓reduceIte, StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind, bind_assoc],
        fun _ _ hx => ?_⟩
      simp only [↓reduceIte, StateT.run_bind, StateT.run_pure, StateT.run_monadLift, monadLift_self,
        StateT.run_set, pure_bind, bind_assoc, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, hEq⟩; unfold hasFiredPrin; rw [(Prod.mk.inj hEq).2]; simp [hSlot]
  | _ => exact Or.inl fun _ => rfl

@[expose] def fgPreInitiateAfterCoins {S : Setup} (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (hst : KeyIndFgCutoffState S) (ekASk kemCoins : Bytes) :
    ProbComp (KeyIndResponse × KeyIndFgCutoffState S) := do
  let st := hst.base
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return (.noneResp, hst)
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins | return (.noneResp, hst)
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKeyReal, roCache') ← evalHkdfOrRo true P st.roCache secrets
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
  let (spkHon, opkHon, pqspkHon) := checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : KeyIndInitiatorEntry S := {
    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
    peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
    spkHonest := spkHon, opkHonest := opkHon, pqspkHonest := pqspkHon, ekASk := ekASk,
    fresh := honestPeer.isSome, drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
  let drKeyRand ← chooseInitPartnerDrKeyRand P st.respSessions sessEntry
  let base' : KeyIndState S :=
    { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions, roCache := roCache' }
  let resp : KeyIndResponse :=
    match findHonestPrincipal P st.principals bundle.ikB with
    | some _ => .hdrResp hdr
    | none   => .initUnfreshResp drKeyReal hdr
  return (resp, { hst with base := base' })

theorem fgPreInitiate_run_eq_afterCoins {S : Setup} (targetIdx : ℕ) (optUsk : Option Bytes)
    (P : Primitives) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (hst : KeyIndFgCutoffState S) (hSid : hst.base.sessions.any (fun e => e.sid == sid) = false)
    (uEntry : PrincipalEntry)
    (hPrin : hst.base.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, uEntry) ∨
             ∃ idx0, hst.base.principals.find? (fun (idx, _) => idx == u.val) = some (idx0, uEntry))
    (hKosk : koskBundleOk P hst.base.principals hst.base.spkBundles hst.base.opkEntries hst.base.advKeys bundle = true) :
    (liftFgBase (fgPreInitiate false targetIdx optUsk S P sid u bundle)).run hst =
      ((match optUsk with
        | some uSk => if initSessionSlotIdx sid == targetIdx then pure uSk else sampleScalar32
        | none => sampleScalar32) >>= fun ekASk =>
        sampleCoins32 >>= fun kemCoins =>
        fgPreInitiateAfterCoins P sid uEntry bundle hst ekASk kemCoins) := by
  unfold liftFgBase fgPreInitiate fgPreInitiateAfterCoins
  simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, hSid,
    Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
  rcases hPrin with hP | ⟨idx0, hP⟩ <;>
  · rw [hP]; dsimp only
    simp only [hKosk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
    refine congrArg _ (funext fun ekASk => congrArg _ (funext fun kemCoins => ?_))
    split_ifs; · simp [StateT.run_pure]
    cases P.kemEncaps bundle.pqspkB kemCoins with
    | none => simp [StateT.run_pure]
    | some sc =>
      rcases sc with ⟨ss, kemCt⟩; dsimp only
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, bind_assoc, pure_bind]
      refine congrArg _ (funext fun ⟨drKeyReal, roCache'⟩ => congrArg _ (funext fun drKeyRand => ?_))
      cases findHonestPrincipal P hst.base.principals bundle.ikB <;> simp [StateT.run_pure]

theorem fgPreInitiate_before_c0 {S : Setup} (targetIdx : ℕ) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (hst : KeyIndFgCutoffState S) :
    (∀ uSk, (liftFgBase (fgPreInitiate false targetIdx (some uSk) S P sid u bundle)).run hst =
      (liftFgBase (fgPreInitiate false targetIdx none S P sid u bundle)).run hst) ∨
    ∃ (fPre : Bytes → Bytes → ProbComp (KeyIndResponse × KeyIndFgCutoffState S)),
      (∀ uSk, (liftFgBase (fgPreInitiate false targetIdx (some uSk) S P sid u bundle)).run hst = (sampleCoins32 >>= fPre uSk)) ∧
      (∀ obs : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool,
        𝒟[(liftFgBase (fgPreInitiate false targetIdx none S P sid u bundle)).run hst >>= obs] =
        𝒟[sampleCoins32 >>= fun kemCoins => sampleScalar32 >>= fun uSk => fPre uSk kemCoins >>= obs]) ∧
      (∀ kemCoins, (∃ x0, ∀ uSk, fPre uSk kemCoins = pure x0) ∨
        (∀ uSk, ∀ x ∈ support (fPre uSk kemCoins), hasFiredSess S targetIdx x.2)) := by
  cases hSlot : (initSessionSlotIdx sid == targetIdx)
  · exact Or.inl fun _ => by unfold fgPreInitiate; simp [hSlot]
  cases hSid : hst.base.sessions.any (fun e => e.sid == sid)
  swap; · exact Or.inl fun _ => by unfold liftFgBase fgPreInitiate; simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, hSid, ↓reduceIte]
  cases hP : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact Or.inl fun _ => by unfold liftFgBase fgPreInitiate; simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, hSid, hP, Bool.false_eq_true, ↓reduceIte]
  | some p =>
    rcases p with ⟨idx0, uEntry⟩
    cases hKosk : koskBundleOk P hst.base.principals hst.base.spkBundles hst.base.opkEntries hst.base.advKeys bundle
    · exact Or.inl fun _ => by unfold liftFgBase fgPreInitiate; simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, hSid, hP, hKosk, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    refine Or.inr ⟨fgPreInitiateAfterCoins P sid uEntry bundle hst,
      fun uSk => by rw [fgPreInitiate_run_eq_afterCoins targetIdx (some uSk) P sid u bundle hst hSid uEntry (Or.inr ⟨idx0, hP⟩) hKosk]; simp [hSlot],
      fun obs => by rw [fgPreInitiate_run_eq_afterCoins targetIdx none P sid u bundle hst hSid uEntry (Or.inr ⟨idx0, hP⟩) hKosk]; simp only [bind_assoc]; exact OracleComp.evalDist_bind_bind_swap sampleScalar32 sampleCoins32 _,
      fun kemCoins => ?_⟩
    unfold fgPreInitiateAfterCoins; dsimp only
    split_ifs with hSig
    · exact Or.inl ⟨(.noneResp, hst), fun _ => by simp⟩
    · cases P.kemEncaps bundle.pqspkB kemCoins with
      | none => exact Or.inl ⟨(.noneResp, hst), fun _ => rfl⟩
      | some sc =>
        rcases sc with ⟨_, _⟩; dsimp only
        refine Or.inr fun uSk x hx => ?_
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟨_, _⟩, _, _, _, hEq⟩; unfold hasFiredSess; rw [(Prod.mk.inj hEq).2]; simp [hSlot]

theorem evalDist_preSample_U_dh3_gen {S : Setup} {α : Type}
    (targetIdx : ℕ) (P : Primitives)
    (impl : Option Bytes → QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (hOpk : ∀ opt u i bd, impl opt (.initiateOPK u i bd) =
      liftFgBase (do let _ ← get; if bd.opkB?.isNone then return .noneResp else fgPreInitiate false targetIdx opt S P (.sendOPK u i) u bd))
    (hNoOpk : ∀ opt u i bd, impl opt (.initiateNoOPK u i bd) =
      liftFgBase (do let _ ← get; if bd.opkB?.isSome then return .noneResp else fgPreInitiate false targetIdx opt S P (.sendNoOPK u i) u bd))
    (hOther : ∀ q, (∀ u i bd, q ≠ .initiateOPK u i bd) → (∀ u i bd, q ≠ .initiateNoOPK u i bd) →
      ∀ uSk, impl (some uSk) q = impl none q)
    (hPres : ∀ q s x, x ∈ support ((impl none q).run s) →
      hasFiredSess S targetIdx s → hasFiredSess S targetIdx x.2)
    (oa : OracleComp (unifSpec + keyIndSpec S) α) (hst : KeyIndFgCutoffState S)
    (obs : α × KeyIndFgCutoffState S → ProbComp Bool) :
    let uL := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (KeyIndFgCutoffState S) ProbComp)
    𝒟[sampleScalar32 >>= fun uSk => (simulateQ (uL + impl (some uSk)) oa).run hst >>= obs] =
    𝒟[(simulateQ (uL + impl none) oa).run hst >>= obs] := by
  let g (c : Bool) (sid : SessionId S) (u : Fin S.N_id) (bd : PreKeyBundleInput) (optU : Option Bytes) :=
    liftFgBase (do let _ ← get; if c then return .noneResp else fgPreInitiate false targetIdx optU S P sid u bd)
  have hAfter : ∀ c sid (_ : initSessionSlotIdx sid < S.N_send_tot) u bd s uSk, hasFiredSess S targetIdx s →
      (g c sid u bd (some uSk)).run s = (g c sid u bd none).run s := fun c sid hLt u bd s uSk hFired => by
    dsimp only [g]; unfold fgPreInitiate liftFgBase; simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, Bool.not_false, Bool.true_and]
      by_cases hSlot : (initSessionSlotIdx sid == targetIdx) = true
      · simp [sessions_any_of_hasFiredSess targetIdx s hFired sid hSlot hLt]
      · simp only [hSlot, Bool.false_eq_true, ↓reduceIte]
    · rfl
  have hBefore : ∀ c sid u bd s,
      (∀ uSk, (g c sid u bd (some uSk)).run s = (g c sid u bd none).run s) ∨
      ∃ fPre : Bytes → Bytes → ProbComp (KeyIndResponse × KeyIndFgCutoffState S),
        (∀ uSk, (g c sid u bd (some uSk)).run s = (sampleCoins32 >>= fPre uSk)) ∧
        (∀ obs' : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool,
          𝒟[(g c sid u bd none).run s >>= obs'] =
          𝒟[sampleCoins32 >>= fun c0 => sampleScalar32 >>= fun uSk => fPre uSk c0 >>= obs']) ∧
        (∀ c0, (∃ x0, ∀ uSk, fPre uSk c0 = pure x0) ∨
          (∀ uSk, ∀ x ∈ support (fPre uSk c0), hasFiredSess S targetIdx x.2)) := fun c sid u bd s => by
    cases c
    · simpa [g, liftFgBase] using fgPreInitiate_before_c0 targetIdx P sid u bd s
    · exact Or.inl fun _ => rfl
  refine evalDist_simulateQ_preSample_slot_eq_c0 sampleScalar32 sampleCoins32 (hasFiredSess S targetIdx)
    (impl none) (fun uSk => impl (some uSk))
    (fun q s hF => ⟨fun uSk => ?_, fun x hx => hPres q s x hx hF⟩) (fun q s _ => ?_) oa hst obs
  · cases q with
    | initiateOPK u i bd =>
      rw [hOpk, hOpk]; exact hAfter _ (.sendOPK u i)
        (Nat.lt_of_lt_of_le (initSessionSlotIdx_sendOPK_lt u i) (Nat.le_add_right _ _)) u bd s uSk hF
    | initiateNoOPK u i bd =>
      rw [hNoOpk, hNoOpk]; exact hAfter _ (.sendNoOPK u i) (initSessionSlotIdx_sendNoOPK_lt u i) u bd s uSk hF
    | _ => rw [hOther _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)]
  · cases q with
    | initiateOPK u i bd => simp only [hOpk]; exact hBefore _ (.sendOPK u i) u bd s
    | initiateNoOPK u i bd => simp only [hNoOpk]; exact hBefore _ (.sendNoOPK u i) u bd s
    | _ => exact Or.inl fun uSk => by rw [hOther _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)]

end Proofs.SignalPqxdh.Security.FgGapDh

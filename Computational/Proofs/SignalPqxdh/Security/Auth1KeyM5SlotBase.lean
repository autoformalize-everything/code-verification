/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SendTag -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5MkSend
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5: Counter-free `G4_unifSend` and Halt-on-Kill Recv-Slot Decomposition

Provides the shared wrapper state machines and exact coupling theorems underlying the recv-side
`PrfChainKey` and `PrfMsgKeys` reductions (`Auth1KeyM5SlotPrf.lean`):

- `AuthM5WrapState` / `evalAuthM5RecvSkel` / `authM5WrapStep`: parameterized Branch-B wrapper
  instantiated by `runAuthM5UnifSend`, `runAuthM5AllSlots`, `runAuthM5SlotTrack`, and
  `runAuthM5GlobalMk`, with shared projection, query-bound invariant, frozen-predicate, and
  halt-on-kill bisimulation theorems.
- `BKey S` / `MkKey S`: canonical Branch-B1 `(sid, dhRatchet)` and Branch-B2 `(rootKey, dhRatchet)`
  keys, plus `(BKey S, effectiveHkdfSalt)` message-key identifiers.
- `runAuthM5SlotTrack` & `runAuthM5SlotHalt`: per-slot Branch-B forgery games with union bound
  `prob_unifSend_le_sum_slotTrack`, exact halt-on-kill + cache-sanitization equivalence
  `evalDist_slotTrack_eq_slotHalt_real`, and generic one-shot deferred sampling
  `evalDist_slotEager_eq_slotHalt`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh hiding primQ embedUnif embedPrim

namespace Proofs.SignalPqxdh.Security

/-! ## Section 1: Generic `evalDist` projection, `probExpect` sum, and frozen-bisimulation helpers -/

/-- Finite-sum linearity of `probExpect`. -/
theorem probExpect_finset_sum {α ι : Type} (s : Finset ι) (mx : ProbComp α) (f : ι → α → ℝ≥0∞) :
    probExpect mx (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, probExpect mx (f i) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  unfold probExpect
  exact MeasureTheory.lintegral_finsetSum s (fun _ _ => Measurable.of_discrete)

theorem simulateQ_run_query_inl_m5 {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (uq : ℕ)
    (mx : (unifSpec + spec).Range (.inl uq) → OracleComp (unifSpec + spec) α) (st : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      (liftM (OracleSpec.query (Sum.inl uq)) >>= mx)).run st =
      (($ᵗ Fin (uq + 1)) >>= fun u =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
          (mx u)).run st) := by
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
    OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map,
    QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply,
    bind_assoc, pure_bind]; rfl

theorem simulateQ_run_query_inr_m5 {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (gq : ι)
    (mx : (unifSpec + spec).Range (.inr gq) → OracleComp (unifSpec + spec) α) (st : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
      (liftM (OracleSpec.query (Sum.inr gq)) >>= mx)).run st =
      ((impl gq).run st >>= fun x =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
          (mx x.1)).run x.2) := by
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
    OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map]; rfl

/-- `evalDist`-level state-projection equivalence in CPS form (allows dropping lossless unused samples). -/
theorem evalDist_proj_inv_obs_m5 {ι α St1 St2 : Type}
    {QSpec : OracleSpec.{0, 0} ι}
    (proj : St1 → St2) (Inv : St1 → Prop)
    (impl1 : QueryImpl QSpec (StateT St1 ProbComp))
    (impl2 : QueryImpl QSpec (StateT St2 ProbComp))
    (hStep : ∀ (gq : ι) (st : St1), Inv st →
      (∀ (f : QSpec.Range gq × St2 → ProbComp Bool),
        𝒟[(impl2 gq).run (proj st) >>= f] =
          𝒟[(impl1 gq).run st >>= fun x => f (x.1, proj x.2)]) ∧
      (∀ x ∈ support ((impl1 gq).run st), Inv x.2))
    (oa : OracleComp (unifSpec + QSpec) α) (st : St1) (hInv : Inv st)
    (obs1 : α × St1 → ProbComp Bool) (obs2 : α × St2 → ProbComp Bool)
    (hObs : ∀ x : α × St1, Inv x.2 → 𝒟[obs2 (x.1, proj x.2)] = 𝒟[obs1 x]) :
    let full1 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St1 ProbComp) + impl1
    let full2 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St2 ProbComp) + impl2
    𝒟[(simulateQ full2 oa).run (proj st) >>= obs2] =
      𝒟[(simulateQ full1 oa).run st >>= obs1] := by
  intro full1 full2
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hObs (a, st) hInv
  | query_bind q mx ih =>
    rcases q with uq | gq
    · rw [simulateQ_run_query_inl_m5, simulateQ_run_query_inl_m5, bind_assoc, bind_assoc]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ (fun u _ => ih u st hInv)
    · obtain ⟨hStepEq, hStepSupp⟩ := hStep gq st hInv
      rw [simulateQ_run_query_inr_m5, simulateQ_run_query_inr_m5, bind_assoc, bind_assoc]
      refine (hStepEq (fun x => (simulateQ full2 (mx x.1)).run x.2 >>= obs2)).trans ?_
      exact OracleComp.evalDist_bind_congr_of_support ((impl1 gq).run st) _ _ (fun x hx =>
        ih x.1 x.2 (hStepSupp x hx))

/-- Once an invariant predicate `frozen` holds and every subsequent query preserves `frozen` and
    leaves `obs` unchanged, the final `obs` distribution is `𝒟[pure (obs st)]`. -/
theorem evalDist_simulateQ_frozen_const_m5 {ι α St : Type}
    {QSpec : OracleSpec.{0, 0} ι}
    (frozen : St → Prop) (obs : St → Bool)
    (impl : QueryImpl QSpec (StateT St ProbComp))
    (hStep : ∀ (gq : ι) (st : St), frozen st →
      ∀ x ∈ support ((impl gq).run st), frozen x.2 ∧ obs x.2 = obs st)
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) (hF : frozen st) :
    let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl
    𝒟[(simulateQ full oa).run st >>= fun x => pure (obs x.2)] = 𝒟[(pure (obs st) : ProbComp Bool)] := by
  intro full
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind q mx ih =>
    rcases q with uq | gq
    · rw [simulateQ_run_query_inl_m5, bind_assoc]
      exact (OracleComp.evalDist_bind_congr_of_support _ _ _ (fun u _ => ih u st hF)).trans
        (OracleComp.evalDist_bind_const _ (pure (obs st)))
    · rw [simulateQ_run_query_inr_m5, bind_assoc]
      refine (OracleComp.evalDist_bind_congr_of_support ((impl gq).run st) _ (fun _ => pure (obs st))
        (fun x hx => by
          obtain ⟨hFx, hObs⟩ := hStep gq st hF x hx
          rw [ih x.1 x.2 hFx, hObs])).trans ?_
      exact OracleComp.evalDist_bind_const ((impl gq).run st) (pure (obs st))

/-- Two oracle implementations that agree (up to an unfrozen relation `R`) before reaching a
    frozen kill state, and freeze `obs` thereafter (even if the kill step returns different
    responses `r1 ≠ r2`), produce identical distributions on `obs`. -/
theorem evalDist_frozen_bisim_m5 {ι α St1 St2 : Type}
    {QSpec : OracleSpec.{0, 0} ι}
    (R : St1 → St2 → Prop) (frozen1 : St1 → Prop) (frozen2 : St2 → Prop)
    (obs1 : St1 → Bool) (obs2 : St2 → Bool)
    (impl1 : QueryImpl QSpec (StateT St1 ProbComp))
    (impl2 : QueryImpl QSpec (StateT St2 ProbComp))
    (hFrozen1 : ∀ gq s1, frozen1 s1 → ∀ x ∈ support ((impl1 gq).run s1), frozen1 x.2 ∧ obs1 x.2 = obs1 s1)
    (hFrozen2 : ∀ gq s2, frozen2 s2 → ∀ x ∈ support ((impl2 gq).run s2), frozen2 x.2 ∧ obs2 x.2 = obs2 s2)
    (hObsR : ∀ s1 s2, R s1 s2 → obs1 s1 = obs2 s2)
    (hStep : ∀ gq s1 s2, R s1 s2 →
      (∀ (f1 : QSpec.Range gq × St1 → ProbComp Bool) (f2 : QSpec.Range gq × St2 → ProbComp Bool),
        (∀ r a b, R a b → 𝒟[f1 (r, a)] = 𝒟[f2 (r, b)]) →
        (∀ r1 r2 a b, frozen1 a → frozen2 b → obs1 a = obs2 b → 𝒟[f1 (r1, a)] = 𝒟[f2 (r2, b)]) →
        𝒟[(impl1 gq).run s1 >>= f1] = 𝒟[(impl2 gq).run s2 >>= f2]))
    (oa : OracleComp (unifSpec + QSpec) α) (s1 : St1) (s2 : St2) (hR : R s1 s2) :
    let full1 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St1 ProbComp) + impl1
    let full2 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St2 ProbComp) + impl2
    𝒟[(simulateQ full1 oa).run s1 >>= fun x => pure (obs1 x.2)] =
      𝒟[(simulateQ full2 oa).run s2 >>= fun x => pure (obs2 x.2)] := by
  intro full1 full2
  induction oa using OracleComp.inductionOn generalizing s1 s2 with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind, hObsR s1 s2 hR]
  | query_bind q mx ih =>
    rcases q with uq | gq
    · rw [simulateQ_run_query_inl_m5, simulateQ_run_query_inl_m5, bind_assoc, bind_assoc]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ (fun u _ => ih u s1 s2 hR)
    · rw [simulateQ_run_query_inr_m5, simulateQ_run_query_inr_m5, bind_assoc, bind_assoc]
      refine hStep gq s1 s2 hR _ _ (fun r a b hRab => ih r a b hRab)
        (fun r1 r2 a b hfa hfb hObsEq => ?_)
      rw [evalDist_simulateQ_frozen_const_m5 frozen1 obs1 impl1 hFrozen1 _ a hfa,
          evalDist_simulateQ_frozen_const_m5 frozen2 obs2 impl2 hFrozen2 _ b hfb, hObsEq]

/-- Generic `IsQueryBoundP` support-invariant induction over `simulateQ` (`unifSpec + QSpec`). -/
theorem simulateQ_isQueryBoundP_inv_m5 {ι α St : Type} {QSpec : OracleSpec.{0, 0} ι}
    (pred : (unifSpec + QSpec).Domain → Prop) [DecidablePred pred]
    (hPredInl : ∀ uq, ¬ pred (.inl uq))
    (Inv : Nat → St → Prop) (hMono : ∀ {k s}, Inv k s → Inv 0 s)
    (impl : QueryImpl QSpec (StateT St ProbComp))
    (hStep : ∀ (gq : ι) (k : Nat) (st : St), Inv k st → (pred (.inr gq) → 0 < k) →
      ∀ y ∈ support ((impl gq).run st), Inv (if pred (.inr gq) then k - 1 else k) y.2)
    (oa : OracleComp (unifSpec + QSpec) α) (k : Nat) (hk : OracleComp.IsQueryBoundP oa pred k)
    (st : St) (hInv : Inv k st) :
    let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl
    ∀ x ∈ support ((simulateQ full oa).run st), Inv 0 x.2 := by
  intro full
  induction oa using OracleComp.inductionOn generalizing k st with
  | pure a =>
    intro x hx; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact hMono hInv
  | query_bind q mx ih =>
    intro x hx; rw [OracleComp.isQueryBoundP_query_bind_iff] at hk; rcases hk with ⟨hFirst, hCont⟩
    rcases q with uq | gq
    · rw [simulateQ_run_query_inl_m5 (impl := impl), MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨u, _, hx⟩; have hC := hCont u; simp only [hPredInl uq, ↓reduceIte] at hC
      exact ih u k hC st hInv x hx
    · rw [simulateQ_run_query_inr_m5 (impl := impl), MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨y, hy, hx⟩
      have hPos : pred (.inr gq) → 0 < k := fun hp => hFirst.elim (fun h => False.elim (h hp)) id
      exact ih y.1 (if pred (.inr gq) then k - 1 else k) (hCont y.1) y.2 (hStep gq k st hInv hPos y hy) x hx

/-! ## Section 2: Uniform-tag sends (`finishUnifSend*`) and Branch-B keys -/

/-- Canonical Branch-B key: `.inl (sid, dhRatchet)` (Branch B1) or `.inr (rootKey, dhRatchet)` (Branch B2). -/
abbrev BKey (S : Setup) := Sum (SessionId S × Bytes) (Bytes × Bytes)

/-- Canonical Branch-B message-key identifier `(bk, effectiveHkdfSalt)`. -/
abbrev MkKey (S : Setup) := BKey S × List.Vector UInt8 32

/-- True iff `tk?` is a Branch-B2 target key whose root key equals `rk`. -/
@[expose] def isTargetB2RootKey {S : Setup} (tk? : Option (BKey S)) (rk : Bytes) : Bool :=
  match tk? with
  | some (.inr (rk', _)) => rk' == rk
  | _ => false

/-- Lazy random table for a single slot's message keys indexed by 32-byte effective HKDF salt. -/
@[expose] def evalTargetMkCache
    (cache : List (List.Vector UInt8 32 × MessageKeys))
    (effSalt : List.Vector UInt8 32) :
    ProbComp (MessageKeys × List (List.Vector UInt8 32 × MessageKeys)) :=
  match cache.find? (fun (s, _) => s == effSalt) with
  | some (_, mk) => pure (mk, cache)
  | none => do
    let mk ← sampleMessageKeys80
    pure (mk, (effSalt, mk) :: cache)

/-- Polymorphic birth-index recorder: returns existing index or prepends `(k, born.length)`. -/
@[expose] def recordKey {α : Type} [BEq α] (born : List (α × Nat)) (k : α) :
    Nat × List (α × Nat) :=
  match born.find? (fun p => p.1 == k) with
  | some (_, idx) => (idx, born)
  | none => (born.length, (k, born.length) :: born)

/-- Records `bk` in `bornKeys` (assigning birth index `bornKeys.length` if new) and returns its index. -/
abbrev recordBKey {S : Setup} (bornKeys : List (BKey S × Nat)) (bk : BKey S) :
    Nat × List (BKey S × Nat) :=
  recordKey bornKeys bk

/-- Real chain-key AEAD forgery predicate for a Branch-B receive step. -/
@[expose] def aeadForgeReal {S : Setup} (P : Primitives) (drKey : DRKey) (ck1_0 : Bytes)
    (p : PreparedAuthM5Recv S) : Bool :=
  match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
  | none => false
  | some (_, spqrSalt?) =>
    (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt).isSome

/-- Polymorphic 9-conjunct specification for birth-index recording (`recordBKey`, `recordMkKey`). -/
theorem recordKey_spec {α : Type} [BEq α] [LawfulBEq α] (born : List (α × Nat)) (k : α)
    (hLt : ∀ p ∈ born, p.2 < born.length)
    (hBij : ∀ k1 i1 k2 i2, (k1, i1) ∈ born → (k2, i2) ∈ born → (k1 = k2 ↔ i1 = i2)) :
    let res : Nat × List (α × Nat) := recordKey born k
    res.1 < res.2.length ∧
    (res.2.length = born.length ∨ res.2.length = born.length + 1) ∧
    (∀ p ∈ res.2, p.2 < res.2.length) ∧
    (∀ k1 i1 k2 i2, (k1, i1) ∈ res.2 → (k2, i2) ∈ res.2 → (k1 = k2 ↔ i1 = i2)) ∧
    (res.2.map Prod.fst = if (born.map Prod.fst).contains k then born.map Prod.fst else k :: born.map Prod.fst) ∧
    (∀ c,
      (res.2.find? (fun p => p.2 == c)).map Prod.fst =
        if (born.map Prod.fst).contains k then (born.find? (fun p => p.2 == c)).map Prod.fst
        else if born.length == c then some k
        else (born.find? (fun p => p.2 == c)).map Prod.fst) ∧
    (∀ c, (res.1 == c) = ((res.2.find? (fun p => p.2 == c)).map Prod.fst == some k)) ∧
    (k, res.1) ∈ res.2 ∧
    (∀ p ∈ born, p ∈ res.2) := by
  dsimp only [recordKey]
  cases hF : born.find? (fun p => p.1 == k) with
  | some pair =>
    rcases pair with ⟨k0, idx0⟩
    have hMem := List.mem_of_find?_eq_some hF
    have hEq : k0 = k := beq_iff_eq.mp (by simpa using List.find?_some hF)
    subst hEq
    have hCont : (born.map Prod.fst).contains k0 = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(k0, idx0), hMem, rfl⟩)
    refine ⟨hLt _ hMem, Or.inl rfl, hLt, hBij, by simp only [hCont, ↓reduceIte],
      fun c => by simp only [hCont, ↓reduceIte], fun c => ?_, hMem, fun _ h => h⟩
    by_cases hC : idx0 = c
    · subst hC
      have hSome : (born.find? (fun p => p.2 == idx0)).isSome = true :=
        List.find?_isSome.mpr ⟨(k0, idx0), hMem, by simp⟩
      obtain ⟨⟨k', i'⟩, hG⟩ := Option.isSome_iff_exists.mp hSome
      have hEqK : k' = k0 := (hBij k' i' k0 idx0 (List.mem_of_find?_eq_some hG) hMem).mpr
        (beq_iff_eq.mp (by simpa using List.find?_some hG))
      subst hEqK; simp [hG]
    · rw [beq_false_of_ne hC]
      cases hG : born.find? (fun p => p.2 == c) with
      | none => simp
      | some q =>
        have hqEq : q.2 = c := beq_iff_eq.mp (by simpa using List.find?_some hG)
        have hqNe : q.1 ≠ k0 := fun h => hC ((hBij q.1 q.2 k0 idx0 (List.mem_of_find?_eq_some hG) hMem).mp h |>.symm.trans hqEq)
        simp [hqNe]
  | none =>
    have hNotMem : ∀ p ∈ born, p.1 ≠ k := fun p hp h => by have := List.find?_eq_none.mp hF p hp; simp [h] at this
    have hNotCont : (born.map Prod.fst).contains k = false := by
      rw [Bool.eq_false_iff]; intro hc
      rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨p, hp, rfl⟩; exact hNotMem p hp rfl
    refine ⟨by simp, Or.inr rfl, ?_, ?_, by simp only [hNotCont, Bool.false_eq_true, ↓reduceIte, List.map_cons],
      fun c => by simp only [hNotCont, Bool.false_eq_true, ↓reduceIte, List.find?_cons]; cases (born.length == c) <;> simp,
      fun c => ?_, List.mem_cons_self .., fun _ h => List.mem_cons_of_mem _ h⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · simp
      · have := hLt p hp'; simp; omega
    · intro k1 i1 k2 i2 h1 h2
      rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
      · cases h1'; cases h2'; simp
      · cases h1'; simp [(hNotMem _ h2').symm, Nat.ne_of_gt (hLt _ h2')]
      · cases h2'; simp [hNotMem _ h1', Nat.ne_of_lt (hLt _ h1')]
      · exact hBij k1 i1 k2 i2 h1' h2'
    · simp only [List.find?_cons]
      by_cases hC : born.length = c
      · subst hC; simp
      · simp only [beq_false_of_ne hC]
        cases hG : born.find? (fun p => p.2 == c) with
        | none => simp
        | some q => simp [hNotMem q (List.mem_of_find?_eq_some hG)]

/-- Completes a prepared M5 send with uniform 8-byte AEAD tags on every ideal send. -/
@[expose] def finishUnifSendPure {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes) :
    ProbComp (AuthResponse × AuthM5State S × List Bytes) :=
  let nonB2' := if p.isIdealSend then nonB2 else p.drKey.rootKey :: nonB2
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { mst.hyb with base := { mst.hyb.base with
        roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
  (if p.isIdealSend then do
      let ms ← sampleBytes32
      let cn ← sampleBytes32
      pure (ms, cn)
    else
      pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0)) >>= fun (mkSeed, ck1_1) =>
  match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none => pure (.noneResp, mstPersisted, nonB2')
  | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
    let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
    if p.isIdealSend then
      sampleMessageKeys80 >>= fun mk =>
      let ct0 := P.aeadEnc mk ad p.msgPlain
      sampleBytes32 >>= fun t =>
      let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
        p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 mkSeed ck1_1
        spqrSalt? pqRatchetMsg mk ad (etmBody ct0 ++ t.take 8) p.msgPlain
        p.roCache' p.rootRoCache' mst
      pure (r.1, r.2, nonB2')
    else
      let mk := P.deriveMsgKeys mkSeed spqrSalt?
      let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
        p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 mkSeed ck1_1
        spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad p.msgPlain) p.msgPlain
        p.roCache' p.rootRoCache' mst
      pure (r.1, r.2, nonB2')

/-- `PrimBaseSpec` version of `finishUnifSendPure` (at most 5 primitive queries). -/
@[expose] def finishUnifSendPrim {S : Setup} (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes) :
    OracleComp PrimBaseSpec (AuthResponse × AuthM5State S × List Bytes) :=
  let nonB2' := if p.isIdealSend then nonB2 else p.drKey.rootKey :: nonB2
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { mst.hyb with base := { mst.hyb.base with
        roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
  (if p.isIdealSend then do
      let ms ← embedUnif sampleBytes32
      let cn ← embedUnif sampleBytes32
      pure (ms, cn)
    else do
      let ms ← primQ (.chainKdfSeed p.ck1_0)
      let cn ← primQ (.chainKdfNext p.ck1_0)
      pure (ms, cn)) >>= fun (mkSeed, ck1_1) =>
  primQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun (sp? : Option (Bytes × Option Bytes × Bytes)) =>
  match sp? with
  | none => pure (.noneResp, mstPersisted, nonB2')
  | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
    let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
    if p.isIdealSend then
      embedUnif sampleMessageKeys80 >>= fun mk =>
      primQ (.aeadEnc mk ad p.msgPlain) >>= fun (ct0 : Bytes) =>
      embedUnif sampleBytes32 >>= fun t =>
      let aeadCt := etmBody ct0 ++ t.take 8
      let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
        p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
        p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
        p.roCache' p.rootRoCache' mst
      pure (r.1, r.2, nonB2')
    else
      primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun (mk : MessageKeys) =>
      primQ (.aeadEnc mk ad p.msgPlain) >>= fun (aeadCt : Bytes) =>
      let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
        p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
        p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
        p.roCache' p.rootRoCache' mst
      pure (r.1, r.2, nonB2')

theorem primBounded_finishUnifSendPrim {S : Setup} (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes) :
    PrimBounded (finishUnifSendPrim p mst nonB2) 5 := by
  unfold finishUnifSendPrim; dsimp only
  cases p.isIdealSend
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine primBounded_bind_le 3 (primBounded_bind_le 1 (primBounded_primQ _)
      (fun _ => primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)) (by omega) : PrimBounded _ 2)
      (fun _ => primBounded_bind_le 2 (primBounded_primQ _) (fun sp? => ?_) (by omega)) (by omega)
    cases sp? with
    | none => exact primBounded_pure'
    | some _ =>
      exact primBounded_bind_le 1 (primBounded_primQ _)
        (fun _ => primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)) (by omega)
  · simp only [↓reduceIte]
    refine primBounded_bind_le 5 (primBounded_bind_le 0 (primBounded_embedUnif _ 0)
      (fun _ => primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)) (by omega) : PrimBounded _ 0)
      (fun _ => primBounded_bind_le 4 (primBounded_primQ _) (fun sp? => ?_) (by omega)) (by omega)
    cases sp? with
    | none => exact primBounded_pure'
    | some _ =>
      exact primBounded_bind_le 4 (primBounded_embedUnif _ 0) (fun _ =>
        primBounded_bind_le 3 (primBounded_primQ _) (fun _ =>
          primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)) (by omega)) (by omega)

theorem simulateQ_finishUnifSendPrim {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes) :
    simulateQ (primBaseImpl P) (finishUnifSendPrim p mst nonB2) =
      finishUnifSendPure P p mst nonB2 := by
  unfold finishUnifSendPrim finishUnifSendPure; dsimp only
  cases p.isIdealSend
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [simulateQ_bind, simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind, simulateQ_pure, pure_bind,
      simulateQ_bind, simulateQ_primQ_spqrInitSend_m5, pure_bind]
    cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none => simp only [pure_bind, simulateQ_pure]
    | some _ =>
      dsimp only; rw [pure_bind, simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
        simulateQ_bind, simulateQ_primQ_aeadEnc_m5, pure_bind, simulateQ_pure]
  · simp only [↓reduceIte]
    rw [simulateQ_bind, simulateQ_bind, simulateQ_embedUnif, bind_assoc, bind_assoc]
    refine bind_congr fun _ => ?_; rw [simulateQ_bind, simulateQ_embedUnif, bind_assoc, bind_assoc]
    refine bind_congr fun _ => ?_
    rw [simulateQ_pure, pure_bind, pure_bind, simulateQ_bind, simulateQ_primQ_spqrInitSend_m5, pure_bind]
    cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none => simp only [simulateQ_pure]
    | some _ =>
      dsimp only; rw [simulateQ_bind, simulateQ_embedUnif]; refine bind_congr fun _ => ?_
      rw [simulateQ_bind, simulateQ_primQ_aeadEnc_m5, pure_bind, simulateQ_bind, simulateQ_embedUnif]
      exact bind_congr fun _ => simulateQ_pure _ _

theorem finishUnifSendPure_cache {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes) :
    finishUnifSendPure P p (cacheAuthAdvKeysM5 P mst) nonB2 =
      Prod.map id (Prod.map (cacheAuthAdvKeysM5 P) id) <$> finishUnifSendPure P p mst nonB2 := by
  unfold finishUnifSendPure; dsimp only
  have hFin : ∀ isId mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt,
      finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer isId
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
        p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 mkSeed ck1_1
        spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain p.roCache' p.rootRoCache' (cacheAuthAdvKeysM5 P mst) =
      Prod.map id (cacheAuthAdvKeysM5 P) (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer isId
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
        p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 mkSeed ck1_1
        spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain p.roCache' p.rootRoCache' mst) := by
    intro _ _ _ _ _ _ _ _; unfold finishAuthM5SendNoP cacheAuthAdvKeysM5; dsimp only
    cases p.peerPrincipal?.isSome <;> rfl
  cases p.isIdealSend
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none => simp [cacheAuthAdvKeysM5]
    | some _ => dsimp only; rw [hFin]; simp
  · simp only [↓reduceIte, map_bind, bind_assoc]
    refine bind_congr fun _ => bind_congr fun _ => ?_; simp only [pure_bind]
    cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none => simp [cacheAuthAdvKeysM5]
    | some _ => dsimp only; simp only [map_bind]; exact bind_congr fun _ => bind_congr fun _ => by rw [hFin]; simp

theorem finishUnifSendPure_valid {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes)
    (hV : ValidAuthM5 S P mst) (hIs : IsSendSessionId S p.sid)
    (hFresh : mst.hyb.base.usedSendSessions.contains p.sid = false) :
    ∀ x ∈ support (finishUnifSendPure P p mst nonB2), ValidAuthM5 S P x.2.1 := by
  intro x hx; unfold finishUnifSendPure at hx; dsimp only at hx
  have hVP : ValidAuthM5 S P { mst with hyb := { mst.hyb with base :=
      { mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } } :=
    ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
  cases hId : p.isIdealSend
  · rw [hId] at hx; simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hx
    cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hVP
    | some _ =>
      rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
      rw [finishAuthM5SendNoP_eq P]
      exact hV.finishSend p.sid hIs hFresh p.uEntry p.peerPrincipal? p.isFreshPeer false
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
        p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 _ _ _ _ _ _ _ p.msgPlain p.roCache' p.rootRoCache'
  · rw [hId] at hx; simp only [↓reduceIte, bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨_, _, _, _, hx⟩
    cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hVP
    | some _ =>
      rw [hSp] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, _, _, rfl⟩
      rw [finishAuthM5SendNoP_eq P]
      exact hV.finishSend p.sid hIs hFresh p.uEntry p.peerPrincipal? p.isFreshPeer true
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
        p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 _ _ _ _ _ _ _ p.msgPlain p.roCache' p.rootRoCache'

theorem finishUnifSendPure_nonB2_eq {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes) :
    ∀ r ∈ support (finishUnifSendPure P p mst nonB2),
      r.2.2 = if p.isIdealSend then nonB2 else p.drKey.rootKey :: nonB2 := by
  intro r hr; unfold finishUnifSendPure at hr; dsimp only at hr
  simp only [MonadAttach.mem_support_bind] at hr; rcases hr with ⟨_, _, hr⟩
  cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
  | some _ =>
    rw [hSp] at hr; dsimp only at hr; cases hId : p.isIdealSend
    · rw [hId] at hr; simp only [Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
    · rw [hId] at hr; simp only [↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨_, _, _, _, rfl⟩; rfl

theorem finishUnifSendPure_nonB2_mono {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) (nonB2 : List Bytes) (rk : Bytes) (hC : nonB2.contains rk = true) :
    ∀ r ∈ support (finishUnifSendPure P p mst nonB2), r.2.2.contains rk = true := fun r hr => by
  rw [finishUnifSendPure_nonB2_eq P p mst nonB2 r hr]
  cases p.isIdealSend <;> simp only [Bool.false_eq_true, ↓reduceIte, List.contains_cons, hC, Bool.or_true]

/-! ## Section 3: Parameterized Branch-B Wrapper (`AuthM5WrapState` / `authM5WrapStep`) -/

/-- Shared wrapper state for counter-free Branch-B games (`UnifSend`, `AllSlots`, `SlotTrack`, `GlobalMk`). -/
structure AuthM5WrapState (S : Setup) (Extra : Type) where
  mst           : AuthM5State S
  nonB2RootKeys : List Bytes := []
  extra         : Extra

@[expose] def AuthM5WrapState.empty {S : Setup} {Extra : Type}
    (e0 : Extra) (secb : Bool) : AuthM5WrapState S Extra :=
  { mst := AuthM5State.empty S secb, extra := e0 }

/-- Shared receive-schedule skeleton parameterized by the Branch-B1/B2 callback `onBKey`. -/
@[expose] def evalAuthM5RecvSkel {S : Setup} {Extra : Type} (P : Primitives)
    (onBKey : Extra → PreparedAuthM5Recv S → BKey S → DRKey → Bytes → ProbComp Extra)
    (wSt : AuthM5WrapState S Extra) (p : PreparedAuthM5Recv S) :
    ProbComp (AuthM5RecvScheduleRes S × List Bytes × Extra) :=
  let mst := wSt.mst; let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    if p.sameEph then
      match P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), wSt.nonB2RootKeys, wSt.extra)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (s.drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), wSt.nonB2RootKeys, wSt.extra)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), wSt.nonB2RootKeys, wSt.extra)
    else
      evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet >>= fun ((_, ck1_0), irc') =>
      onBKey wSt.extra p (.inl (s.sid, p.dhRatchet)) s.drKey ck1_0 >>= fun extra' =>
      pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache), wSt.nonB2RootKeys, extra')
  | none =>
    evalHkdfOrRo true P st.roCache p.secrets >>= fun (drKey, roCache') =>
    evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      if wSt.nonB2RootKeys.contains drKey.rootKey then
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), wSt.nonB2RootKeys, wSt.extra)
      else
        onBKey wSt.extra p (.inr (drKey.rootKey, p.dhRatchet)) drKey ck1_0 >>= fun extra' =>
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), wSt.nonB2RootKeys, extra')
    else
      let nonB2' := drKey.rootKey :: wSt.nonB2RootKeys
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), nonB2', wSt.extra)
      | some (_, spqrSalt?) =>
        match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), nonB2', wSt.extra)
        | some pt =>
          pure ((some (drKey, rk1, P.chainKdfNext ck1_0, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), nonB2', wSt.extra)

/-- Shared single-query step for any Branch-B wrapper state machine. -/
@[expose] def authM5WrapStep {S : Setup} {Extra : Type} (P : Primitives)
    (onBKey : Extra → PreparedAuthM5Recv S → BKey S → DRKey → Bytes → ProbComp Extra)
    (q : AuthQuery S) (wSt : AuthM5WrapState S Extra) :
    ProbComp (AuthResponse × AuthM5WrapState S Extra) :=
  let sendBody (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) :=
    prepareAuthM5SendPure false false P sid u bundle m0 m1 wSt.mst >>= fun p? =>
    match p? with
    | none => pure (.noneResp, wSt)
    | some p =>
      finishUnifSendPure P p wSt.mst wSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
      pure (resp, { wSt with mst := mst', nonB2RootKeys := nonB2' })
  let recvBody (p? : Option (PreparedAuthM5Recv S)) :=
    match p? with
    | none => pure (.noneResp, wSt)
    | some p =>
      evalAuthM5RecvSkel P onBKey wSt p >>= fun (schedRes, nonB2', extra') =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, { mst := mst', nonB2RootKeys := nonB2', extra := extra' })
  match q with
  | .sendOPK u i bundle m0 m1 => if bundle.opkB?.isNone then pure (.noneResp, wSt) else sendBody (.sendOPK u i) u bundle m0 m1
  | .sendNoOPK u i bundle m0 m1 => if bundle.opkB?.isSome then pure (.noneResp, wSt) else sendBody (.sendNoOPK u i) u bundle m0 m1
  | .recvOPK k j o msg => recvBody (prepareAuthM5RecvOPKPure false P k j o msg wSt.mst)
  | .recvNoOPK k j l msg => recvBody (prepareAuthM5RecvNoOPKPure false P k j l msg wSt.mst)
  | .roRootQuery rk dh =>
    authM5Step .g4_fn false S P (.roRootQuery rk dh) wSt.mst >>= fun (resp, mst') =>
    pure (resp, { wSt with mst := mst', nonB2RootKeys := rk :: wSt.nonB2RootKeys })
  | q_other =>
    authM5Step .g4_fn false S P q_other wSt.mst >>= fun (resp, mst') =>
    pure (resp, { wSt with mst := mst' })

/-- Runs `A` under `authM5WrapStep P onBKey` from `AuthM5WrapState.empty e0 secb`. -/
@[expose] def runAuthM5Wrap {S : Setup} {Extra : Type} (P : Primitives)
    (onBKey : Extra → PreparedAuthM5Recv S → BKey S → DRKey → Bytes → ProbComp Extra)
    (e0 : Extra) (A : AuthAdversary S) : ProbComp (AuthM5WrapState S Extra) := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5WrapState S Extra) ProbComp) +
    (fun q => StateT.mk (authM5WrapStep P onBKey q))
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5WrapState.empty e0 secb)
  return finalSt

/-- Support characterization for `evalAuthM5RecvSkel` (shared by projection, query-bound, and frozen proofs). -/
theorem evalAuthM5RecvSkel_support {S : Setup} {Extra : Type} (P : Primitives)
    (onBKey : Extra → PreparedAuthM5Recv S → BKey S → DRKey → Bytes → ProbComp Extra)
    (wSt : AuthM5WrapState S Extra) (p : PreparedAuthM5Recv S)
    (r : AuthM5RecvScheduleRes S × List Bytes × Extra)
    (hr : r ∈ support (evalAuthM5RecvSkel P onBKey wSt p)) :
    (r.2.2 = wSt.extra ∧ (r.2.1 = wSt.nonB2RootKeys ∨ ∃ rk, r.2.1 = rk :: wSt.nonB2RootKeys)) ∨
    (∃ bk dk ck, (∀ rk0 dh0, bk = .inr (rk0, dh0) → wSt.nonB2RootKeys.contains rk0 = false) ∧
      r.2.1 = wSt.nonB2RootKeys ∧ r.2.2 ∈ support (onBKey wSt.extra p bk dk ck)) := by
  unfold evalAuthM5RecvSkel at hr; dsimp only at hr
  cases hM : p.matchedSess? with
  | some s =>
    rw [hM] at hr; dsimp only at hr; cases hSE : p.sameEph <;> rw [hSE] at hr
    · simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨⟨⟨_, ck⟩, _⟩, _, e', he', rfl⟩
      exact Or.inr ⟨.inl (s.sid, p.dhRatchet), s.drKey, ck, (fun _ _ h => by cases h), rfl, he'⟩
    · simp only [↓reduceIte] at hr
      cases hSp : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Or.inl ⟨rfl, Or.inl rfl⟩
      | some _ => rw [hSp] at hr; dsimp only at hr; split at hr <;> (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Or.inl ⟨rfl, Or.inl rfl⟩)
  | none =>
    rw [hM] at hr; dsimp only at hr
    rcases MonadAttach.mem_support_bind.mp hr with ⟨dkp, _, hr⟩
    rcases MonadAttach.mem_support_bind.mp hr with ⟨rkp, _, hr⟩
    cases hU : p.isUncorruptedHonestSender <;> rw [hU] at hr
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr
      cases hSp : P.spqrInitRecv dkp.1.pqrKey p.msg.pqRatchetMsg with
      | none => rw [hSp] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Or.inl ⟨rfl, Or.inr ⟨_, rfl⟩⟩
      | some _ => rw [hSp] at hr; dsimp only at hr; cases hD : P.aeadDec _ _ _ <;> (rw [hD] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Or.inl ⟨rfl, Or.inr ⟨_, rfl⟩⟩)
    · simp only [↓reduceIte] at hr; cases hC : wSt.nonB2RootKeys.contains dkp.1.rootKey <;> rw [hC] at hr
      · simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
        rcases hr with ⟨e', he', rfl⟩
        exact Or.inr ⟨.inr (dkp.1.rootKey, p.dhRatchet), dkp.1, rkp.1.2,
          fun _ _ h => by injection h with h'; exact (Prod.mk.inj h').1 ▸ hC, rfl, he'⟩
      · simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact Or.inl ⟨rfl, Or.inl rfl⟩

private theorem authM5WrapStep_support {S : Setup} {Extra : Type} (P : Primitives)
    (onBKey : Extra → PreparedAuthM5Recv S → BKey S → DRKey → Bytes → ProbComp Extra)
    (gq : AuthQuery S) (wSt : AuthM5WrapState S Extra)
    (x : AuthResponse × AuthM5WrapState S Extra)
    (hx : x ∈ support (authM5WrapStep P onBKey gq wSt)) :
    (x.2.extra = wSt.extra ∧ ∀ rk, wSt.nonB2RootKeys.contains rk = true → x.2.nonB2RootKeys.contains rk = true) ∨
    (isAuthRecvQuery (.inr gq) ∧ ∃ p bk dk ck,
      (∀ rk0 dh0, bk = .inr (rk0, dh0) → wSt.nonB2RootKeys.contains rk0 = false) ∧
      x.2.nonB2RootKeys = wSt.nonB2RootKeys ∧ x.2.extra ∈ support (onBKey wSt.extra p bk dk ck)) := by
  have hCons : ∀ rk rk0, wSt.nonB2RootKeys.contains rk0 = true → (rk :: wSt.nonB2RootKeys).contains rk0 = true :=
    fun _ _ h => by simp only [List.contains_cons, h, Bool.or_true]
  have hRecv : ∀ (p? : Option (PreparedAuthM5Recv S)), isAuthRecvQuery (.inr gq) →
      x ∈ support (match p? with
        | none => pure (AuthResponse.noneResp, wSt)
        | some p => evalAuthM5RecvSkel P onBKey wSt p >>= fun r =>
          pure ((p.tag.finishPure false P r.1).1,
            ({ mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1, extra := r.2.2 } : AuthM5WrapState S Extra))) →
      (x.2.extra = wSt.extra ∧ ∀ rk, wSt.nonB2RootKeys.contains rk = true → x.2.nonB2RootKeys.contains rk = true) ∨
      (isAuthRecvQuery (.inr gq) ∧ ∃ p bk dk ck,
        (∀ rk0 dh0, bk = .inr (rk0, dh0) → wSt.nonB2RootKeys.contains rk0 = false) ∧
        x.2.nonB2RootKeys = wSt.nonB2RootKeys ∧ x.2.extra ∈ support (onBKey wSt.extra p bk dk ck)) := by
    intro p? hRq hq; cases p? with
    | none => simp only [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact Or.inl ⟨rfl, fun _ h => h⟩
    | some p =>
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hq; rcases hq with ⟨r, hr, rfl⟩
      rcases evalAuthM5RecvSkel_support P onBKey wSt p r hr with ⟨hEq, hNb⟩ | ⟨bk, dk, ck, hSafe, hNb, he'⟩
      · exact Or.inl ⟨hEq, fun rk0 hc => by rcases hNb with hN | ⟨rk, hN⟩ <;> rw [hN]; exact hc; exact hCons rk rk0 hc⟩
      · exact Or.inr ⟨hRq, p, bk, dk, ck, hSafe, hNb, he'⟩
  cases gq with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    unfold authM5WrapStep at hx; dsimp only at hx
    split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact Or.inl ⟨rfl, fun _ h => h⟩
    rcases MonadAttach.mem_support_bind.mp hx with ⟨p?, _, hx⟩
    cases p? with
    | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact Or.inl ⟨rfl, fun _ h => h⟩
    | some p =>
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨r, hr, rfl⟩
      exact Or.inl ⟨rfl, fun rk hC => finishUnifSendPure_nonB2_mono P p wSt.mst wSt.nonB2RootKeys rk hC r hr⟩
  | recvOPK k j o msg => exact hRecv (prepareAuthM5RecvOPKPure false P k j o msg wSt.mst) trivial hx
  | recvNoOPK k j l msg => exact hRecv (prepareAuthM5RecvNoOPKPure false P k j l msg wSt.mst) trivial hx
  | roRootQuery rk _ =>
    unfold authM5WrapStep at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; exact Or.inl ⟨rfl, hCons rk⟩
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
    unfold authM5WrapStep at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; exact Or.inl ⟨rfl, fun _ h => h⟩

/-- `evalDist`-level projection between two `runAuthM5Wrap` games when `projE` commutes with `onBKey`. -/
theorem runAuthM5Wrap_proj_evalDist {S : Setup} {E1 E2 : Type} (P : Primitives)
    (on1 : E1 → PreparedAuthM5Recv S → BKey S → DRKey → Bytes → ProbComp E1)
    (on2 : E2 → PreparedAuthM5Recv S → BKey S → DRKey → Bytes → ProbComp E2)
    (e10 : E1) (e20 : E2) (projE : E1 → E2) (Inv : E1 → Prop)
    (hInit : projE e10 = e20 ∧ Inv e10)
    (hOn : ∀ e1 p bk dk ck, Inv e1 →
      (∀ (f : E2 → ProbComp Bool),
        𝒟[on2 (projE e1) p bk dk ck >>= f] = 𝒟[on1 e1 p bk dk ck >>= fun e1' => f (projE e1')]) ∧
      ∀ e1' ∈ support (on1 e1 p bk dk ck), Inv e1')
    (obs1 : E1 → Bool) (obs2 : E2 → Bool)
    (hObs : ∀ e1, Inv e1 → obs2 (projE e1) = obs1 e1) (A : AuthAdversary S) :
    𝒟[runAuthM5Wrap P on1 e10 A >>= fun st => pure (obs1 st.extra)] =
      𝒟[runAuthM5Wrap P on2 e20 A >>= fun st => pure (obs2 st.extra)] := by
  unfold runAuthM5Wrap; simp only [bind_assoc, pure_bind]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  let proj : AuthM5WrapState S E1 → AuthM5WrapState S E2 := fun st =>
    { mst := st.mst, nonB2RootKeys := st.nonB2RootKeys, extra := projE st.extra }
  have h := evalDist_proj_inv_obs_m5 (proj := proj) (Inv := fun s => Inv s.extra)
    (impl1 := fun q => StateT.mk (authM5WrapStep P on1 q))
    (impl2 := fun q => StateT.mk (authM5WrapStep P on2 q))
    (fun gq wSt hI => ⟨fun f => by
      simp only [StateT.run_mk]; unfold authM5WrapStep
      cases gq with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        dsimp only [proj]; split; · simp
        simp only [bind_assoc]; refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun p? _ => ?_
        cases p? with | none => simp | some _ => simp only [bind_assoc]; exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => by simp
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
        dsimp only; rw [show (proj wSt).mst = wSt.mst from rfl]
        have hOpt : ∀ p? : Option (PreparedAuthM5Recv S),
            𝒟[(match p? with
              | none => pure (AuthResponse.noneResp, proj wSt)
              | some p => evalAuthM5RecvSkel P on2 (proj wSt) p >>= fun r =>
                pure ((p.tag.finishPure false P r.1).1,
                  ({ mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1, extra := r.2.2 } : AuthM5WrapState S E2))) >>= f] =
            𝒟[(match p? with
              | none => pure (AuthResponse.noneResp, wSt)
              | some p => evalAuthM5RecvSkel P on1 wSt p >>= fun r =>
                pure ((p.tag.finishPure false P r.1).1,
                  ({ mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1, extra := r.2.2 } : AuthM5WrapState S E1))) >>= fun x => f (x.1, proj x.2)] := fun p? => by
          cases p? with
          | none => simp
          | some p =>
            unfold evalAuthM5RecvSkel; dsimp only [proj]
            cases p.matchedSess? with
            | some s =>
              dsimp only; cases p.sameEph
              · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
                exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun x _ => (hOn wSt.extra p (.inl (s.sid, p.dhRatchet)) s.drKey x.1.2 hI).1 _
              · simp only [↓reduceIte]; cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with | none => simp | some _ => dsimp only; split_ifs <;> simp
            | none =>
              dsimp only; simp only [bind_assoc]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun dkp _ => OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp _ => ?_
              cases p.isUncorruptedHonestSender
              · simp only [Bool.false_eq_true, ↓reduceIte]; cases P.spqrInitRecv dkp.1.pqrKey p.msg.pqRatchetMsg with | none => simp | some _ => dsimp only; cases P.aeadDec _ _ _ <;> simp
              · simp only [↓reduceIte]; cases wSt.nonB2RootKeys.contains dkp.1.rootKey
                · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
                  exact (hOn wSt.extra p (.inr (dkp.1.rootKey, p.dhRatchet)) dkp.1 rkp.1.2 hI).1 _
                · simp
        exact hOpt _
      | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
        dsimp only [proj]; simp only [bind_assoc]; exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => by simp,
      fun x hx => by
        rcases authM5WrapStep_support P on1 gq wSt x hx with ⟨hEq, _⟩ | ⟨_, p, bk, dk, ck, _, _, he'⟩
        · rw [hEq]; exact hI
        · exact (hOn _ p bk dk ck hI).2 _ he'⟩)
    A.run (AuthM5WrapState.empty e10 secb) hInit.2
    (fun x => pure (obs1 x.2.extra)) (fun x => pure (obs2 x.2.extra)) (fun x hI => by simp [proj, hObs _ hI])
  simpa only [show proj (AuthM5WrapState.empty e10 secb) = AuthM5WrapState.empty e20 secb by simp [proj, AuthM5WrapState.empty, hInit.1]] using h.symm

/-- Generic `N_recv_tot`-bounded support invariant over `runAuthM5Wrap`. -/
theorem runAuthM5Wrap_recvBound_inv {S : Setup} {Extra : Type} (P : Primitives) (b : QueryBudget)
    (onBKey : Extra → PreparedAuthM5Recv S → BKey S → DRKey → Bytes → ProbComp Extra)
    (e0 : Extra) (Inv : Nat → Extra → Prop)
    (hDec : ∀ {k e}, 0 < k → Inv k e → Inv (k - 1) e)
    (hMono : ∀ {k e}, Inv k e → Inv 0 e)
    (hInit : Inv S.N_recv_tot e0)
    (hOn : ∀ k e p bk dk ck, 0 < k → Inv k e → ∀ e' ∈ support (onBKey e p bk dk ck), Inv (k - 1) e')
    (A : BoundedAdv (AuthAdversary S) b) :
    ∀ st ∈ support (runAuthM5Wrap P onBKey e0 A.1), Inv 0 st.extra := by
  intro st hst; unfold runAuthM5Wrap at hst
  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hst
  rcases hst with ⟨secb, _, res, hRes, rfl⟩
  exact simulateQ_isQueryBoundP_inv_m5 isAuthRecvQuery (fun _ h => h) (fun k w => Inv k w.extra)
    (fun h => hMono h) (fun q => StateT.mk (authM5WrapStep P onBKey q))
    (fun gq k wSt hI hPos y hy => by
      rcases authM5WrapStep_support P onBKey gq wSt y hy with ⟨hEq, _⟩ | ⟨hRq, p, bk, dk, ck, _, _, he'⟩
      · rw [hEq]
        split_ifs with hR
        · exact hDec (hPos hR) hI
        · exact hI
      · simp only [hRq, ↓reduceIte]; exact hOn k _ p bk dk ck (hPos hRq) hI _ he')
    A.1.run S.N_recv_tot A.2.2.2.1 (AuthM5WrapState.empty e0 secb) hInit res hRes

/-- Generic frozen-predicate preservation for `authM5WrapStep`. -/
theorem authM5WrapStep_frozen {S : Setup} {Extra : Type} (P : Primitives)
    (onBKey : Extra → PreparedAuthM5Recv S → BKey S → DRKey → Bytes → ProbComp Extra)
    (frozen : List Bytes → Extra → Prop) (obs : Extra → Bool)
    (hNonB2Mono : ∀ nb1 nb2 e, (∀ rk, nb1.contains rk = true → nb2.contains rk = true) →
      frozen nb1 e → frozen nb2 e)
    (hOn : ∀ nb e p bk dk ck, frozen nb e →
      (∀ rk0 dh0, bk = .inr (rk0, dh0) → nb.contains rk0 = false) →
      ∀ e' ∈ support (onBKey e p bk dk ck), frozen nb e' ∧ obs e' = obs e)
    (gq : AuthQuery S) (wSt : AuthM5WrapState S Extra) (hF : frozen wSt.nonB2RootKeys wSt.extra) :
    ∀ x ∈ support (authM5WrapStep P onBKey gq wSt),
      frozen x.2.nonB2RootKeys x.2.extra ∧ obs x.2.extra = obs wSt.extra := fun x hx => by
  rcases authM5WrapStep_support P onBKey gq wSt x hx with ⟨hEq, hNb⟩ | ⟨_, p, bk, dk, ck, hSafe, hNb, he'⟩
  · rw [hEq]; exact ⟨hNonB2Mono _ _ _ hNb hF, rfl⟩
  · rw [hNb]; exact hOn _ _ p bk dk ck hF hSafe _ he'

/-! ## Section 4: `runAuthM5UnifSend`, `runAuthM5AllSlots`, `runAuthM5SlotTrack`, and union bound -/

/-- Branch-B callback for counter-free `G4_unifSend` (`Extra = Bool`). -/
@[expose] def onBKeyUnif {S : Setup} (P : Primitives) (forged : Bool)
    (p : PreparedAuthM5Recv S) (_bk : BKey S) (drKey : DRKey) (ck1_0 : Bytes) : ProbComp Bool :=
  pure (forged || aeadForgeReal P drKey ck1_0 p)

@[expose] def runAuthM5UnifSend (S : Setup) (P : Primitives) (A : AuthAdversary S) : ProbComp Bool :=
  runAuthM5Wrap P (onBKeyUnif P) false A >>= fun st => pure st.extra

private def projMonBToUnif {S : Setup} (bSt : AuthM5MonBState S) : AuthM5WrapState S Bool :=
  { mst := bSt.mst, nonB2RootKeys := bSt.nonB2RootKeys, extra := bSt.forgedBNoHit }

private theorem authM5MonBSendStep_eq_unif_of_lt_with_cnt {S : Setup} (P : Primitives)
    (unifCutoff : Nat) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (m0 m1 : Bytes) (bSt : AuthM5MonBState S) (hLt : bSt.sendCount < unifCutoff) :
    (fun (r : AuthResponse × AuthM5MonBState S) => (r.1, projMonBToUnif r.2, r.2.sendCount)) <$>
      authM5MonBSendStep unifCutoff S P sid u bundle m0 m1 bSt =
    (prepareAuthM5SendPure false false P sid u bundle m0 m1 bSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, projMonBToUnif bSt, bSt.sendCount + 1)
      | some p =>
        finishUnifSendPure P p bSt.mst bSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { projMonBToUnif bSt with mst := mst', nonB2RootKeys := nonB2' }, bSt.sendCount + 1)) := by
  unfold authM5MonBSendStep prepareAuthM5SendPure; dsimp only
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases m0.length != m1.length
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases bSt.mst.hyb.base.usedSendSessions.contains sid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [pure_bind, map_pure, projMonBToUnif]
      | some up =>
        rcases up with ⟨_, uEntry⟩; dsimp only
        set st := bSt.mst.hyb.base
        cases findHonestPrincipal P st.principals bundle.ikB
        on_goal 1 => dsimp only
        on_goal 2 =>
          rename_i pair; rcases pair with ⟨_, pE⟩; dsimp only
          rcases Bool.eq_false_or_eq_true pE.corrupted with hC | hC <;> simp only [hC]
        all_goals (
          cases m0 != m1 <;> (
            simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure, projMonBToUnif]
            all_goals (
              cases koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
              · simp only [Bool.not_false, ↓reduceIte, pure_bind, map_pure]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind, bind_assoc]
                refine bind_congr fun ekASk => bind_congr fun kemCoins => bind_congr fun ephASk => bind_congr fun spqrCoins => ?_
                cases (P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
                    P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
                · simp only [Bool.not_false, ↓reduceIte, pure_bind, map_pure]
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases P.kemEncaps bundle.pqspkB kemCoins with
                  | none => simp only [pure_bind, map_pure]
                  | some km =>
                    rcases km with ⟨ss, kemCt⟩; dsimp only
                    simp only [Option.isSome_none, Option.isSome_some, Bool.true_and, Bool.false_and,
                      Bool.true_or, Bool.false_or]
                    unfold sampleSendDrKeyPure sampleSendRkPure finishUnifSendPure
                    cases (checkBundleSpkHonIdeal P st.principals st.spkBundles bundle &&
                      (checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle).2.2) <;> (
                      simp only [decide_eq_true hLt, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                        finishAuthM5SendNoP_eq P, map_bind, bind_assoc, pure_bind]
                      first
                      | (refine bind_congr fun dk => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
                         cases P.spqrInitSend dk.pqrKey spqrCoins with
                         | none => simp only [pure_bind, map_pure]; try rfl
                         | some _ => dsimp only; simp only [map_bind, bind_assoc]; exact bind_congr fun _ => bind_congr fun _ => by simp only [pure_bind, map_pure]; try rfl)
                      | (refine bind_congr fun dkp => bind_congr fun rkp => ?_
                         cases P.spqrInitSend dkp.1.pqrKey spqrCoins <;> (simp only [pure_bind, map_pure]; try rfl))))))
    · simp only [↓reduceIte, pure_bind, map_pure, projMonBToUnif]
  · simp only [↓reduceIte, pure_bind, map_pure, projMonBToUnif]

private theorem authM5MonBStep_recv_eq_unif_with_cnt {S : Setup} (P : Primitives)
    (unifCutoff : Nat) (gq : AuthQuery S) (bSt : AuthM5MonBState S)
    (hRecv : isAuthRecvQuery (.inr gq)) :
    (fun (r : AuthResponse × AuthM5MonBState S) => (r.1, projMonBToUnif r.2, r.2.sendCount)) <$>
      authM5MonBStep unifCutoff S P gq bSt =
      (fun (r : AuthResponse × AuthM5WrapState S Bool) => (r.1, r.2, bSt.sendCount)) <$>
        authM5WrapStep P (onBKeyUnif P) gq (projMonBToUnif bSt) := by
  have hTail : ∀ (k : Fin S.N_id) (j : Fin S.N_recv) (kE : PrincipalEntry) (bE : SpkBundleEntry)
      (opkPk? : Option Bytes) (dh4? : Option Bytes) (msg : PreKeyMsg) (ss : Bytes)
      (mkTag : AuthHybridState S → AuthM5RecvTag S),
      let rRec : _root_.SignalPqxdh.Security.RecvKemRecord :=
        { k := k.val, j := j.val, pqspkPk := bE.pqspkPk, pqspkSk := bE.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
      let hstDec : AuthHybridState S := { bSt.mst.hyb with recvKemRecs := rRec :: bSt.mst.hyb.recvKemRecs }
      let sec := buildSecrets (P.x25519 bE.spkSk msg.hdr.ikAPk) (P.x25519 kE.secIKA0 msg.hdr.ekAPk)
        (P.x25519 bE.spkSk msg.hdr.ekAPk) dh4? ss
      let p : PreparedAuthM5Recv S :=
        { kEntry := kE, bEntry := bE, opkPk? := opkPk?, secrets := sec,
          dhRatchet := P.x25519 bE.spkSk msg.ephAPk,
          ad := firstMsgAD msg.hdr.ikAPk kE.ikAPk msg.ephAPk msg.pqRatchetMsg, msg := msg,
          isUncorruptedHonestSender := match findHonestPrincipal P bSt.mst.hyb.base.principals msg.hdr.ikAPk with
            | some (_, sE) => !sE.corrupted | none => false,
          matchedSess? := bSt.mst.hyb.idealSessions.find?
            (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opkPk? bE.pqspkPk msg.hdr),
          sameEph := match bSt.mst.hyb.idealSessions.find?
            (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opkPk? bE.pqspkPk msg.hdr) with
            | some s => P.pow8 msg.ephAPk == P.pow8 s.ephAPk | none => false,
          hstDec := hstDec, tag := mkTag hstDec }
      (fun (r : AuthResponse × AuthM5MonBState S) => (r.1, projMonBToUnif r.2, r.2.sendCount)) <$>
        (evalAuthM5MonBRecvSchedule P { bSt with mst := { bSt.mst with hyb := hstDec } } kE bE opkPk? sec msg >>= fun (sr, nb', fb') =>
          let r := (mkTag hstDec).finishPure false P sr
          pure (r.1, { bSt with mst := r.2, recvCount := bSt.recvCount + 1, nonB2RootKeys := nb', forgedBNoHit := bSt.forgedBNoHit || fb' })) =
      (fun (r : AuthResponse × AuthM5WrapState S Bool) => (r.1, r.2, bSt.sendCount)) <$>
        (evalAuthM5RecvSkel P (onBKeyUnif P) (projMonBToUnif bSt) p >>= fun (sr, nb', e') =>
          let r := (mkTag hstDec).finishPure false P sr
          pure (r.1, { mst := r.2, nonB2RootKeys := nb', extra := e' })) := by
    intro k j kE bE opkPk? dh4? msg ss mkTag rRec hstDec sec p
    have hEq : (fun (r, nb, fB) => (r, nb, bSt.forgedBNoHit || fB)) <$>
        evalAuthM5MonBRecvSchedule P { bSt with mst := { bSt.mst with hyb := hstDec } } kE bE opkPk? sec msg =
        evalAuthM5RecvSkel P (onBKeyUnif P) (projMonBToUnif bSt) p := by
      dsimp only [p, evalAuthM5MonBRecvSchedule, evalAuthM5RecvSkel, onBKeyUnif, aeadForgeReal, projMonBToUnif]
      cases bSt.mst.hyb.idealSessions.find? (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opkPk? bE.pqspkPk msg.hdr) with
      | some s =>
        dsimp only; by_cases hSE : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) = true
        · simp only [hSE, ↓reduceIte]
          cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with | none => simp | some _ => dsimp only; split_ifs <;> simp
        · simp only [Bool.eq_false_iff.mpr hSE, Bool.false_eq_true, ↓reduceIte, map_bind, pure_bind]
          exact bind_congr fun _ => by simp only [map_pure]; rfl
      | none =>
        dsimp only; simp only [map_bind]; refine bind_congr fun _ => bind_congr fun _ => ?_
        cases findHonestPrincipal P bSt.mst.hyb.base.principals msg.hdr.ikAPk with
        | none =>
          dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
          cases P.spqrInitRecv _ msg.pqRatchetMsg with | none => simp | some _ => dsimp only; cases P.aeadDec _ _ _ <;> simp
        | some sp =>
          rcases sp with ⟨_, sE⟩; dsimp only; by_cases hC : sE.corrupted
          · simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases P.spqrInitRecv _ msg.pqRatchetMsg with | none => simp | some _ => dsimp only; cases P.aeadDec _ _ _ <;> simp
          · simp only [Bool.eq_false_iff.mpr hC, Bool.not_false, ↓reduceIte]
            cases bSt.nonB2RootKeys.contains _ <;> (simp only [Bool.false_eq_true, ↓reduceIte, map_pure, Bool.or_false, pure_bind]; try rfl)
    rw [map_bind, map_bind]
    exact (bind_congr fun _ => by simp [projMonBToUnif, AuthM5RecvTag.finishPure]).trans
      ((bind_map_left ..).symm.trans (congrArg (· >>= _) hEq))
  cases gq with
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    unfold authM5MonBStep authM5WrapStep; dsimp only [projMonBToUnif]
    try unfold prepareAuthM5RecvOPKPure
    try unfold prepareAuthM5RecvNoOPKPure
    dsimp only; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    repeat (split; · simp)
    cases bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp
    | some kp =>
      cases bSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp
      | some bp =>
        rcases kp with ⟨_, kE⟩; rcases bp with ⟨_, bE⟩; dsimp only
        first
        | (cases bSt.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
           | none => simp
           | some op =>
             rcases op with ⟨_, oE⟩; dsimp only
             repeat (split; · simp)
             cases P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
             | none => simp
             | some ss => exact hTail k j kE bE (some oE.opkPk) (some (P.x25519 oE.opkSk msg.hdr.ekAPk)) msg ss (.opk k j o kE bE oE _ msg))
        | (split; · simp
           cases P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
           | none => simp
           | some ss => exact hTail k j kE bE none none msg ss (.noOpk k j l kE bE _ msg))
  | _ => simp [isAuthRecvQuery] at hRecv

/-- For any bounded adversary `A`, `runAuthM5MonB S.N_send_tot` coincides identically with
    counter-free `runAuthM5UnifSend`. -/
theorem evalDist_monB_end_eq_unifSend (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[runAuthM5MonB S.N_send_tot S P A.1] = 𝒟[runAuthM5UnifSend S P A.1] := by
  unfold runAuthM5MonB runAuthM5UnifSend runAuthM5Wrap
  apply congrArg evalDist; simp only [bind_assoc, pure_bind]
  refine bind_congr fun secb => ?_
  have hProj := simulateQ_proj_bound_obs_m5 isAuthSendQuery (fun _ h => by omega)
    (proj := projMonBToUnif) (Inv := fun rem bSt => bSt.sendCount + rem ≤ S.N_send_tot)
    (impl1 := pqxdhAuthM5MonBImpl S.N_send_tot S P)
    (impl2 := fun q => StateT.mk (authM5WrapStep P (onBKeyUnif P) q))
    (fun gq rem bSt hInv hPos => by
      have hStepWithCnt :
          (fun r : AuthResponse × AuthM5MonBState S => (r.1, projMonBToUnif r.2, r.2.sendCount)) <$>
            authM5MonBStep S.N_send_tot S P gq bSt =
          (fun r : AuthResponse × AuthM5WrapState S Bool =>
              (r.1, r.2, if isAuthSendQuery (.inr gq) then bSt.sendCount + 1 else bSt.sendCount)) <$>
            authM5WrapStep P (onBKeyUnif P) gq (projMonBToUnif bSt) := by
        cases gq with
        | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
          have hLt : bSt.sendCount < S.N_send_tot := by have := hPos trivial; omega
          simp only [isAuthSendQuery, ↓reduceIte]; unfold authM5MonBStep authM5WrapStep; dsimp only
          split; · simp [projMonBToUnif]
          rw [authM5MonBSendStep_eq_unif_of_lt_with_cnt P S.N_send_tot _ u bundle m0 m1 bSt hLt, map_bind]
          exact bind_congr fun p? => by cases p? <;> simp [map_pure, projMonBToUnif]
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
          simpa only [isAuthSendQuery, ↓reduceIte] using
            authM5MonBStep_recv_eq_unif_with_cnt P S.N_send_tot _ bSt (by simp [isAuthRecvQuery])
        | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
        | roQuery _ | revealDhSecrets =>
          simp only [isAuthSendQuery, ↓reduceIte]; unfold authM5MonBStep authM5WrapStep; dsimp only [projMonBToUnif]
          simp only [map_bind]; exact bind_congr fun _ => by simp
      refine ⟨?_, fun x hx => ?_⟩
      · simp only [pqxdhAuthM5MonBImpl, StateT.run_mk]
        have h := congrArg ((fun y : AuthResponse × AuthM5WrapState S Bool × Nat => (y.1, y.2.1)) <$> ·) hStepWithCnt
        rw [Functor.map_map, Functor.map_map] at h
        change Prod.map id projMonBToUnif <$> _ = id <$> _ at h
        rw [id_map] at h; exact h.symm
      · simp only [pqxdhAuthM5MonBImpl, StateT.run_mk] at hx
        have hm : (x.1, projMonBToUnif x.2, x.2.sendCount) ∈ support
            ((fun r : AuthResponse × AuthM5WrapState S Bool =>
                (r.1, r.2, if isAuthSendQuery (.inr gq) then bSt.sendCount + 1 else bSt.sendCount)) <$>
              authM5WrapStep P (onBKeyUnif P) gq (projMonBToUnif bSt)) := by
          rw [← hStepWithCnt, support_map]; exact Set.mem_image_of_mem _ hx
        rw [support_map] at hm; rcases hm with ⟨_, _, hEq⟩
        have hCnt : x.2.sendCount = if isAuthSendQuery (.inr gq) then bSt.sendCount + 1 else bSt.sendCount :=
          (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
        by_cases hs : isAuthSendQuery (.inr gq)
        · have := hPos hs; simp only [hs, ↓reduceIte] at hCnt ⊢; omega
        · simp only [hs, ↓reduceIte] at hCnt ⊢; omega)
    A.1.run S.N_send_tot A.2.2.1 (AuthM5MonBState.empty S secb) (by simp [AuthM5MonBState.empty])
    (fun x => pure x.2.forgedBNoHit) (fun x => pure x.2.extra) (fun _ _ _ => rfl)
  exact hProj.symm

/-- Extra state for tracking all born Branch-B keys and their forging birth indices. -/
structure AllSlotsExtra (S : Setup) where
  bornKeys     : List (BKey S × Nat) := []
  forgedSlots  : List Nat := []
  forgedBNoHit : Bool := false

@[expose] def onBKeyAllSlots {S : Setup} (P : Primitives) (e : AllSlotsExtra S)
    (p : PreparedAuthM5Recv S) (bk : BKey S) (drKey : DRKey) (ck1_0 : Bytes) :
    ProbComp (AllSlotsExtra S) :=
  let (slotIdx, born') := recordBKey e.bornKeys bk
  let fB := aeadForgeReal P drKey ck1_0 p
  pure { bornKeys := born',
         forgedSlots := if fB then slotIdx :: e.forgedSlots else e.forgedSlots,
         forgedBNoHit := e.forgedBNoHit || fB }

/-- Extra state for unhalted per-slot tracking on top of `G4_unifSend`. -/
structure SlotTrackExtra (S : Setup) where
  bornKeys   : List (BKey S) := []
  targetKey? : Option (BKey S) := none
  forgedSlot : Bool := false

@[expose] def onBKeySlotTrack {S : Setup} (P : Primitives) (cSlot : Nat) (e : SlotTrackExtra S)
    (p : PreparedAuthM5Recv S) (bk : BKey S) (drKey : DRKey) (ck1_0 : Bytes) :
    ProbComp (SlotTrackExtra S) :=
  let (born', tk?') :=
    if e.bornKeys.contains bk then (e.bornKeys, e.targetKey?)
    else (bk :: e.bornKeys, if e.bornKeys.length == cSlot then some bk else e.targetKey?)
  let fS := if tk?' == some bk then aeadForgeReal P drKey ck1_0 p else false
  pure { bornKeys := born', targetKey? := tk?', forgedSlot := e.forgedSlot || fS }

@[expose] def runAuthM5SlotTrack (S : Setup) (P : Primitives) (A : AuthAdversary S)
    (cSlot : Nat) : ProbComp Bool :=
  runAuthM5Wrap P (onBKeySlotTrack P cSlot) {} A >>= fun st => pure st.extra.forgedSlot

private theorem allSlots_proj_unif {S : Setup} (P : Primitives) (A : AuthAdversary S) :
    𝒟[runAuthM5Wrap P (onBKeyAllSlots P) {} A >>= fun st => pure st.extra.forgedBNoHit] =
      𝒟[runAuthM5UnifSend S P A] :=
  runAuthM5Wrap_proj_evalDist P (onBKeyAllSlots P) (onBKeyUnif P) {} false
    (fun e => e.forgedBNoHit) (fun _ => True) ⟨rfl, trivial⟩
    (fun _ _ _ _ _ _ => ⟨fun _ => by simp [onBKeyAllSlots, onBKeyUnif], fun _ _ => trivial⟩)
    (fun e => e.forgedBNoHit) id (fun _ _ => rfl) A

private theorem allSlots_proj_slotTrack {S : Setup} (P : Primitives) (A : AuthAdversary S)
    (cSlot : Nat) :
    𝒟[runAuthM5Wrap P (onBKeyAllSlots P) {} A >>= fun st => pure (st.extra.forgedSlots.contains cSlot)] =
      𝒟[runAuthM5SlotTrack S P A cSlot] := by
  let projE : AllSlotsExtra S → SlotTrackExtra S := fun e =>
    { bornKeys := e.bornKeys.map Prod.fst,
      targetKey? := (e.bornKeys.find? (fun p => p.2 == cSlot)).map Prod.fst,
      forgedSlot := e.forgedSlots.contains cSlot }
  let Inv : AllSlotsExtra S → Prop := fun e =>
    (∀ p ∈ e.bornKeys, p.2 < e.bornKeys.length) ∧
    (∀ bk1 i1 bk2 i2, (bk1, i1) ∈ e.bornKeys → (bk2, i2) ∈ e.bornKeys → (bk1 = bk2 ↔ i1 = i2))
  refine runAuthM5Wrap_proj_evalDist P (onBKeyAllSlots P) (onBKeySlotTrack P cSlot) {} {} projE Inv
    ⟨rfl, by simp, by simp⟩ (fun e p bk dk ck ⟨hLt, hBij⟩ => ?_)
    (fun e => e.forgedSlots.contains cSlot) (fun e => e.forgedSlot) (fun _ _ => rfl) A
  obtain ⟨_, _, hLt', hBij', hMap, hTk, hIdx, _, _⟩ := recordKey_spec e.bornKeys bk hLt hBij
  refine ⟨fun f => ?_, fun e' he' => by
    simp only [onBKeyAllSlots, support_pure, Set.mem_singleton_iff] at he'; subst he'; exact ⟨hLt', hBij'⟩⟩
  simp only [onBKeyAllSlots, onBKeySlotTrack, projE, pure_bind, List.length_map]
  congr 2; simp only [SlotTrackExtra.mk.injEq]
  have h12 : (if (e.bornKeys.map Prod.fst).contains bk then
      (e.bornKeys.map Prod.fst, (e.bornKeys.find? (fun q => q.2 == cSlot)).map Prod.fst)
    else (bk :: e.bornKeys.map Prod.fst, if e.bornKeys.length == cSlot then some bk
      else (e.bornKeys.find? (fun q => q.2 == cSlot)).map Prod.fst)) =
      ((recordBKey e.bornKeys bk).2.map Prod.fst, ((recordBKey e.bornKeys bk).2.find? (fun q => q.2 == cSlot)).map Prod.fst) := by
    rw [hMap, hTk cSlot]; cases (e.bornKeys.map Prod.fst).contains bk <;> rfl
  refine ⟨congrArg Prod.fst h12, congrArg Prod.snd h12, ?_⟩
  rw [congrArg Prod.snd h12, ← hIdx cSlot]
  by_cases hEq : (recordBKey e.bornKeys bk).1 = cSlot
  · cases aeadForgeReal P dk ck p <;> simp [hEq]
  · cases aeadForgeReal P dk ck p <;> simp [beq_false_of_ne hEq, Ne.symm hEq]

private theorem support_runAuthM5AllSlots_forged {S : Setup} (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∀ st ∈ support (runAuthM5Wrap P (onBKeyAllSlots P) {} A.1),
      st.extra.forgedBNoHit = true → ∃ idx < S.N_recv_tot, st.extra.forgedSlots.contains idx = true := by
  let Inv : Nat → AllSlotsExtra S → Prop := fun rem e =>
    e.bornKeys.length + rem ≤ S.N_recv_tot ∧
    (∀ p ∈ e.bornKeys, p.2 < e.bornKeys.length) ∧
    (∀ bk1 i1 bk2 i2, (bk1, i1) ∈ e.bornKeys → (bk2, i2) ∈ e.bornKeys → (bk1 = bk2 ↔ i1 = i2)) ∧
    (e.forgedBNoHit = true → ∃ idx ∈ e.forgedSlots, idx < S.N_recv_tot)
  intro st hst hForged
  have hI0 := runAuthM5Wrap_recvBound_inv P b (onBKeyAllSlots P) {} Inv
    (fun _ ⟨h1, h2, h3, h4⟩ => ⟨by omega, h2, h3, h4⟩)
    (fun ⟨h1, h2, h3, h4⟩ => ⟨by omega, h2, h3, h4⟩)
    ⟨by simp, by simp, by simp, by simp⟩
    (fun k e p bk dk ck hk ⟨hLen, hLt, hBij, hFImp⟩ e' he' => by
      simp only [onBKeyAllSlots, support_pure, Set.mem_singleton_iff] at he'; subst he'
      obtain ⟨hIdxLt, hLenEq, hLt', hBij', _, _, _, _, _⟩ := recordKey_spec e.bornKeys bk hLt hBij
      have hLen' : (recordBKey e.bornKeys bk).2.length + (k - 1) ≤ S.N_recv_tot := by
        dsimp only [recordBKey] at hLenEq ⊢; rcases hLenEq with h | h <;> omega
      refine ⟨hLen', hLt', hBij', fun hOr => ?_⟩
      dsimp only at hOr ⊢; rcases Bool.or_eq_true_iff.mp hOr with hOld | hNew
      · rcases hFImp hOld with ⟨idx, hMem, hL⟩; exact ⟨idx, by cases aeadForgeReal P dk ck p <;> simp [hMem], hL⟩
      · simp only [hNew, ↓reduceIte]; exact ⟨_, List.mem_cons_self .., Nat.lt_of_lt_of_le hIdxLt (by omega)⟩)
    A st hst
  rcases hI0.2.2.2 hForged with ⟨idx, hMem, hLt⟩
  exact ⟨idx, hLt, List.contains_iff_mem.mpr hMem⟩

/-- Union bound over recv slots: `Pr[UnifSend] ≤ ∑ cSlot < N_recv_tot, Pr[SlotTrack cSlot]`. -/
theorem prob_unifSend_le_sum_slotTrack (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (𝒟[runAuthM5UnifSend S P A.1] {true}).toReal ≤
      ∑ cSlot ∈ Finset.range S.N_recv_tot, (𝒟[runAuthM5SlotTrack S P A.1 cSlot] {true}).toReal := by
  have hENN : 𝒟[runAuthM5UnifSend S P A.1] {true} ≤
      ∑ cSlot ∈ Finset.range S.N_recv_tot, 𝒟[runAuthM5SlotTrack S P A.1 cSlot] {true} := by
    rw [← allSlots_proj_unif P A.1, evalDist_bind_true_eq_probExpect]
    simp_rw [← allSlots_proj_slotTrack P A.1, evalDist_bind_true_eq_probExpect]
    rw [← probExpect_finset_sum]
    refine probExpect_mono_of_support (runAuthM5Wrap P (onBKeyAllSlots P) {} A.1) _ _ fun st hst => ?_
    cases hF : st.extra.forgedBNoHit
    · simp
    · rcases support_runAuthM5AllSlots_forged P b A st hst hF with ⟨idx, hLt, hCont⟩
      have hMem : idx ∈ Finset.range S.N_recv_tot := Finset.mem_range.mpr hLt
      have hL : 𝒟[(pure true : ProbComp Bool)] {true} =
          𝒟[(pure (st.extra.forgedSlots.contains idx) : ProbComp Bool)] {true} := by rw [hCont]
      rw [hL]
      exact Finset.single_le_sum (f := fun c => 𝒟[(pure (st.extra.forgedSlots.contains c) : ProbComp Bool)] {true})
        (fun _ _ => bot_le) hMem
  have hSumTop : (∑ cSlot ∈ Finset.range S.N_recv_tot,
      𝒟[runAuthM5SlotTrack S P A.1 cSlot] {true}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top _ _)
  exact (ENNReal.toReal_mono hSumTop hENN).trans_eq
    (ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top _ _))

/-! ## Section 5: Halt-on-kill slot game (`runAuthM5SlotHalt`) and cache-erasure helpers -/

/-- Target-slot key schedule for `runAuthM5SlotHalt`. -/
inductive SlotTargetMode where
  | sampleMkSeed (D : ProbComp Bytes)
  | eagerMkSeed (ms : Bytes)
  | idealMk

/-- State for the halt-on-kill single-slot Branch-B game (`runAuthM5SlotHalt`). -/
structure AuthM5SlotState (S : Setup) where
  mst           : AuthM5State S
  nonB2RootKeys : List Bytes := []
  bornKeys      : List (BKey S) := []
  targetKey?    : Option (BKey S) := none
  targetMkSeed? : Option Bytes := none
  targetMkCache : List (List.Vector UInt8 32 × MessageKeys) := []
  halted        : Bool := false
  forgedSlot    : Bool := false

@[expose] def AuthM5SlotState.empty (S : Setup) (secb : Bool) : AuthM5SlotState S :=
  { mst := AuthM5State.empty S secb }

/-- Evaluates target-slot AEAD forgery under `mode` given `spqrInitRecv` result. -/
@[expose] def evalSlotTargetForged {S : Setup} (P : Primitives) (mode : SlotTargetMode)
    (drKey : DRKey) (p : PreparedAuthM5Recv S)
    (mkSeed? : Option Bytes) (mkCache : List (List.Vector UInt8 32 × MessageKeys)) :
    ProbComp (Bool × List (List.Vector UInt8 32 × MessageKeys)) :=
  match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
  | none => pure (false, mkCache)
  | some (_, spqrSalt?) =>
    match mode with
    | .idealMk =>
      evalTargetMkCache mkCache (effectiveHkdfSaltBytes spqrSalt?) >>= fun (mk, mkCache') =>
      pure ((P.aeadDec mk p.ad p.msg.aeadCt).isSome, mkCache')
    | .sampleMkSeed _ | .eagerMkSeed _ =>
      let mk := P.deriveMsgKeys (mkSeed?.getD []) spqrSalt?
      pure ((P.aeadDec mk p.ad p.msg.aeadCt).isSome, mkCache)

/-- Samples (or injects) the target slot's `mkSeed?` at the moment slot `cSlot` is born. -/
@[expose] def sampleSlotBirthMkSeed (mode : SlotTargetMode) : ProbComp (Option Bytes) :=
  match mode with
  | .sampleMkSeed D => D >>= fun ms => pure (some ms)
  | .eagerMkSeed ms => pure (some ms)
  | .idealMk => pure none

/-- Shared Branch-B1/B2 cache lookup and slot-birth step for `evalAuthM5SlotHaltRecvSchedule`. -/
@[expose] def evalSlotHaltBKeyStep {S : Setup} (P : Primitives) (mode : SlotTargetMode)
    (cSlot : Nat) (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S)
    (bk : BKey S) (drKey : DRKey) (roCache' : List (Bytes × DRKey)) :
    ProbComp (Option (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) ×
      Option (BKey S) × Option Bytes × List (List.Vector UInt8 32 × MessageKeys) × Bool)) :=
  let mst := sSt.mst; let st := p.hstDec.base
  let evalNonTarget : ProbComp (List ((Bytes × Bytes) × Bytes × Bytes) × List ((SessionId S × Bytes) × Bytes × Bytes)) :=
    match bk with
    | .inl (sid, dh) => evalIdealRootCache mst.idealRootCache sid dh >>= fun (_, irc') => pure (st.rootRoCache, irc')
    | .inr (rk, dh) => evalRootKdfOrRo true P st.rootRoCache rk dh >>= fun (_, rrc') => pure (rrc', mst.idealRootCache)
  let consTarget (r : Bytes) : List ((Bytes × Bytes) × Bytes × Bytes) × List ((SessionId S × Bytes) × Bytes × Bytes) :=
    match bk with
    | .inl k1 => (st.rootRoCache, (k1, (r, [])) :: mst.idealRootCache)
    | .inr k2 => ((k2, (r, [])) :: st.rootRoCache, mst.idealRootCache)
  if sSt.bornKeys.contains bk then
    if sSt.targetKey? == some bk then
      evalSlotTargetForged P mode drKey p sSt.targetMkSeed? sSt.targetMkCache >>= fun (fS, mkCache') =>
      pure (some ((none, roCache', st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
        sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, mkCache', fS))
    else
      evalNonTarget >>= fun (rrc', irc') =>
      pure (some ((none, roCache', rrc', irc', mst.mkSaltCache),
        sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
  else
    let bornKeys' := bk :: sSt.bornKeys
    if sSt.bornKeys.length == cSlot then
      sampleBytes32 >>= fun r =>
      sampleSlotBirthMkSeed mode >>= fun mkSeed?' =>
      let (rrc', irc') := consTarget r
      evalSlotTargetForged P mode drKey p mkSeed?' sSt.targetMkCache >>= fun (fS, mkCache') =>
      pure (some ((none, roCache', rrc', irc', mst.mkSaltCache),
        sSt.nonB2RootKeys, bornKeys', some bk, mkSeed?', mkCache', fS))
    else
      evalNonTarget >>= fun (rrc', irc') =>
      pure (some ((none, roCache', rrc', irc', mst.mkSaltCache),
        sSt.nonB2RootKeys, bornKeys', sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))

/-- Receive schedule for `AuthM5SlotState` (assumes `sSt.halted = false`). -/
@[expose] def evalAuthM5SlotHaltRecvSchedule {S : Setup} (P : Primitives)
    (mode : SlotTargetMode) (cSlot : Nat)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    ProbComp (Option (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) ×
      Option (BKey S) × Option Bytes × List (List.Vector UInt8 32 × MessageKeys) × Bool)) :=
  let mst := sSt.mst; let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure (some ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        else
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
    else
      evalSlotHaltBKeyStep P mode cSlot sSt p (.inl (s.sid, p.dhRatchet)) drKey st.roCache
  | none =>
    evalHkdfOrRo true P st.roCache p.secrets >>= fun (drKey, roCache') =>
    if p.isUncorruptedHonestSender then
      if sSt.nonB2RootKeys.contains drKey.rootKey then
        evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun (_, rootRoCache') =>
        pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      else
        evalSlotHaltBKeyStep P mode cSlot sSt p (.inr (drKey.rootKey, p.dhRatchet)) drKey roCache'
    else
      if isTargetB2RootKey sSt.targetKey? drKey.rootKey then
        pure none
      else
        evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun ((rk1, ck1_0), rootRoCache') =>
        let nonB2' := drKey.rootKey :: sSt.nonB2RootKeys
        let mkSeed := P.chainKdfSeed ck1_0
        let ck1_1 := P.chainKdfNext ck1_0
        match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none =>
          pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        | some (_pqrStB, spqrSalt?) =>
          let mk := P.deriveMsgKeys mkSeed spqrSalt?
          match P.aeadDec mk p.ad p.msg.aeadCt with
          | none =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
          | some pt =>
            pure (some ((some (drKey, rk1, ck1_1, pt),
              roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))

@[expose] def authM5SlotHaltStep (mode : SlotTargetMode) (S : Setup) (P : Primitives)
    (cSlot : Nat) (q : AuthQuery S) (sSt : AuthM5SlotState S) :
    ProbComp (AuthResponse × AuthM5SlotState S) :=
  if sSt.halted then pure (.noneResp, sSt)
  else
    let sendBody (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) :=
      prepareAuthM5SendPure false false P sid u bundle m0 m1 sSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
          pure (.noneResp, { sSt with halted := true })
        else
          finishUnifSendPure P p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
          pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })
    let recvBody (p? : Option (PreparedAuthM5Recv S)) :=
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p >>= fun res? =>
        match res? with
        | none => pure (.noneResp, { sSt with halted := true })
        | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
          let (resp, mst') := p.tag.finishPure false P schedRes
          pure (resp, {
            mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
            targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
            halted := false, forgedSlot := sSt.forgedSlot || fS })
    match q with
    | .sendOPK u i bundle m0 m1 => if bundle.opkB?.isNone then pure (.noneResp, sSt) else sendBody (.sendOPK u i) u bundle m0 m1
    | .sendNoOPK u i bundle m0 m1 => if bundle.opkB?.isSome then pure (.noneResp, sSt) else sendBody (.sendNoOPK u i) u bundle m0 m1
    | .recvOPK k j o msg => recvBody (prepareAuthM5RecvOPKPure false P k j o msg sSt.mst)
    | .recvNoOPK k j l msg => recvBody (prepareAuthM5RecvNoOPKPure false P k j l msg sSt.mst)
    | .roRootQuery rk dh =>
      if isTargetB2RootKey sSt.targetKey? rk then
        pure (.noneResp, { sSt with halted := true })
      else
        authM5Step .g4_fn false S P (.roRootQuery rk dh) sSt.mst >>= fun (resp, mst') =>
        pure (resp, { sSt with mst := mst', nonB2RootKeys := rk :: sSt.nonB2RootKeys })
    | q_other =>
      authM5Step .g4_fn false S P q_other sSt.mst >>= fun (resp, mst') =>
      pure (resp, { sSt with mst := mst' })

@[expose] def runAuthM5SlotHalt (mode : SlotTargetMode) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) (cSlot : Nat) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5SlotState S) ProbComp) +
    (fun q => StateT.mk (authM5SlotHaltStep mode S P cSlot q))
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5SlotState.empty S secb)
  return finalSt.forgedSlot

/-- Distribution of `P.chainKdfSeed ck` for uniform 32-byte `ck`. -/
@[expose] def realCkSeedDist (P : Primitives) : ProbComp Bytes :=
  sampleBytes32 >>= fun ck => pure (P.chainKdfSeed ck)

/-- Unified Branch-B cache lookup on `AuthM5State`. -/
@[expose] def bKeyCacheFind {S : Setup} (mst : AuthM5State S) : BKey S → Option (Bytes × Bytes)
  | .inl k1 => (mst.idealRootCache.find? (fun (k, _) => k == k1)).map Prod.snd
  | .inr k2 => (mst.hyb.base.rootRoCache.find? (fun (k, _) => k == k2)).map Prod.snd

/-- Sanitizes the target key's `ck1_0` field to `[]` in `idealRootCache` (B1) or `rootRoCache` (B2). -/
@[expose] def eraseTargetCkCache {α : Type} [BEq α] (k0 : α)
    (cache : List (α × (Bytes × Bytes))) : List (α × (Bytes × Bytes)) :=
  cache.map (fun (k, (r, c)) => if k == k0 then (k, (r, [])) else (k, (r, c)))

@[expose] def eraseTargetCkM5 {S : Setup} (tk? : Option (BKey S)) (mst : AuthM5State S) :
    AuthM5State S :=
  match tk? with
  | none => mst
  | some (.inl k1) => { mst with idealRootCache := eraseTargetCkCache k1 mst.idealRootCache }
  | some (.inr k2) =>
    { mst with hyb := { mst.hyb with base := { mst.hyb.base with
        rootRoCache := eraseTargetCkCache k2 mst.hyb.base.rootRoCache } } }

@[expose] def eraseTargetCkHyb {S : Setup} (tk? : Option (BKey S)) (h : AuthHybridState S) :
    AuthHybridState S :=
  match tk? with
  | some (.inr k2) =>
    { h with base := { h.base with rootRoCache := eraseTargetCkCache k2 h.base.rootRoCache } }
  | _ => h

@[expose] def eraseTargetCkRes {S : Setup} (tk? : Option (BKey S)) (res : AuthM5RecvScheduleRes S) :
    AuthM5RecvScheduleRes S :=
  (res.1, res.2.1,
    (match tk? with | some (.inr k2) => eraseTargetCkCache k2 res.2.2.1 | _ => res.2.2.1),
    (match tk? with | some (.inl k1) => eraseTargetCkCache k1 res.2.2.2.1 | _ => res.2.2.2.1),
    res.2.2.2.2)

private theorem find?_eraseTargetCkCache_ne {α : Type} [BEq α] [LawfulBEq α]
    (k0 k : α) (hne : k ≠ k0) (cache : List (α × (Bytes × Bytes))) :
    (eraseTargetCkCache k0 cache).find? (fun (x, _) => x == k) =
      cache.find? (fun (x, _) => x == k) := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', r, c⟩; simp only [eraseTargetCkCache, List.map_cons]
    by_cases h1 : k' = k0
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte, List.find?_cons, beq_false_of_ne hne.symm]; exact ih
    · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      cases k' == k <;> [exact ih; rfl]

private theorem eraseTargetCkCache_eq_of_find?_none {α : Type} [BEq α] [LawfulBEq α]
    (k0 : α) (cache : List (α × (Bytes × Bytes)))
    (hNone : cache.find? (fun (x, _) => x == k0) = none) :
    eraseTargetCkCache k0 cache = cache := by
  induction cache with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', r, c⟩; simp only [List.find?_cons] at hNone
    cases hEq : (k' == k0) <;> rw [hEq] at hNone
    · simp only [eraseTargetCkCache, List.map_cons, hEq, Bool.false_eq_true, ↓reduceIte]; exact congrArg _ (ih hNone)
    · cases hNone

private theorem eraseTargetCkCache_cons_eq {α : Type} [BEq α] [LawfulBEq α]
    (k0 : α) (r ck : Bytes) (cache : List (α × (Bytes × Bytes))) :
    eraseTargetCkCache k0 ((k0, (r, ck)) :: cache) = (k0, (r, [])) :: eraseTargetCkCache k0 cache := by
  simp [eraseTargetCkCache]

private theorem eraseTargetCkCache_cons_ne {α : Type} [BEq α] [LawfulBEq α]
    (k0 k : α) (hne : k ≠ k0) (v : Bytes × Bytes) (cache : List (α × (Bytes × Bytes))) :
    eraseTargetCkCache k0 ((k, v) :: cache) = (k, v) :: eraseTargetCkCache k0 cache := by
  simp [eraseTargetCkCache, beq_false_of_ne hne]

private theorem evalIdealRootCache_erase_ne {S : Setup} (tk? : Option (BKey S))
    (sid : SessionId S) (dh : Bytes) (hNe : tk? ≠ some (.inl (sid, dh)))
    (mst : AuthM5State S) :
    evalIdealRootCache (eraseTargetCkM5 tk? mst).idealRootCache sid dh =
      Prod.map id (fun irc' => (eraseTargetCkM5 tk? { mst with idealRootCache := irc' }).idealRootCache) <$>
        evalIdealRootCache mst.idealRootCache sid dh := by
  have hId : ∀ (x : ProbComp ((Bytes × Bytes) × List ((SessionId S × Bytes) × Bytes × Bytes))),
      x = Prod.map id (fun y => y) <$> x := fun _ => by symm; exact id_map _
  cases tk? with
  | none => exact hId _
  | some bk =>
    cases bk with
    | inr _ => exact hId _
    | inl k1 =>
      have hKNe : (sid, dh) ≠ k1 := fun h => hNe (by rw [h])
      simp only [eraseTargetCkM5, evalIdealRootCache, find?_eraseTargetCkCache_ne k1 (sid, dh) hKNe]
      cases mst.idealRootCache.find? (fun (k, _) => k == (sid, dh)) with
      | some _ => simp
      | none => simp only [map_bind]; exact bind_congr fun _ => bind_congr fun _ => by simp [eraseTargetCkCache_cons_ne k1 (sid, dh) hKNe]

private theorem evalRootKdfOrRo_erase_ne {S : Setup} (P : Primitives) (tk? : Option (BKey S))
    (rk dh : Bytes) (hNe : tk? ≠ some (.inr (rk, dh)))
    (mst : AuthM5State S) :
    evalRootKdfOrRo true P (eraseTargetCkM5 tk? mst).hyb.base.rootRoCache rk dh =
      Prod.map id (fun rrc' => (eraseTargetCkM5 tk?
        { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := rrc' } } }).hyb.base.rootRoCache) <$>
        evalRootKdfOrRo true P mst.hyb.base.rootRoCache rk dh := by
  have hId : ∀ (x : ProbComp ((Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes))),
      x = Prod.map id (fun y => y) <$> x := fun _ => by symm; exact id_map _
  cases tk? with
  | none => exact hId _
  | some bk =>
    cases bk with
    | inl _ => exact hId _
    | inr k2 =>
      have hKNe : (rk, dh) ≠ k2 := fun h => hNe (by rw [h])
      simp only [eraseTargetCkM5, evalRootKdfOrRo, find?_eraseTargetCkCache_ne k2 (rk, dh) hKNe,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases mst.hyb.base.rootRoCache.find? (fun (k, _) => k == (rk, dh)) with
      | some _ => simp
      | none => simp only [map_bind]; exact bind_congr fun _ => bind_congr fun _ => by simp [eraseTargetCkCache_cons_ne k2 (rk, dh) hKNe]

private theorem evalRootKdfOrRo_true_find?_ne (P : Primitives)
    (rrc : List ((Bytes × Bytes) × Bytes × Bytes)) (rk0 dh0 rk dh : Bytes)
    (hNe : (rk0, dh0) ≠ (rk, dh))
    (rkp : (Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes))
    (hrkp : rkp ∈ support (evalRootKdfOrRo true P rrc rk0 dh0)) :
    rkp.2.find? (fun (k, _) => k == (rk, dh)) = rrc.find? (fun (k, _) => k == (rk, dh)) := by
  unfold evalRootKdfOrRo at hrkp; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrkp
  cases hF0 : rrc.find? (fun (k, _) => k == (rk0, dh0)) with
  | some _ => rw [hF0] at hrkp; simp only [support_pure, Set.mem_singleton_iff] at hrkp; rw [hrkp]
  | none =>
    rw [hF0] at hrkp; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hrkp
    rcases hrkp with ⟨_, _, _, _, rfl⟩; simp only [List.find?_cons, beq_false_of_ne hNe]

private theorem eraseTargetCkM5_base_fields {S : Setup} (tk? : Option (BKey S)) (mst : AuthM5State S) :
    (eraseTargetCkM5 tk? mst).hyb.base.principals = mst.hyb.base.principals ∧
    (eraseTargetCkM5 tk? mst).hyb.base.spkBundles = mst.hyb.base.spkBundles ∧
    (eraseTargetCkM5 tk? mst).hyb.base.opkEntries = mst.hyb.base.opkEntries ∧
    (eraseTargetCkM5 tk? mst).hyb.base.advKeys = mst.hyb.base.advKeys ∧
    (eraseTargetCkM5 tk? mst).hyb.base.usedSendSessions = mst.hyb.base.usedSendSessions ∧
    (eraseTargetCkM5 tk? mst).hyb.base.usedRecvOPK = mst.hyb.base.usedRecvOPK ∧
    (eraseTargetCkM5 tk? mst).hyb.base.usedRecvNoOPK = mst.hyb.base.usedRecvNoOPK ∧
    (eraseTargetCkM5 tk? mst).hyb.base.seenKyberBaseKeys = mst.hyb.base.seenKyberBaseKeys ∧
    (eraseTargetCkM5 tk? mst).hyb.base.roCache = mst.hyb.base.roCache ∧
    (eraseTargetCkM5 tk? mst).hyb.idealSessions = mst.hyb.idealSessions ∧
    (eraseTargetCkM5 tk? mst).mkSaltCache = mst.mkSaltCache := by
  cases tk? with | none => simp [eraseTargetCkM5] | some bk => cases bk <;> simp [eraseTargetCkM5]

private theorem prepareAuthM5RecvOPKPure_erase {S : Setup} (P : Primitives)
    (tk? : Option (BKey S)) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (msg : PreKeyMsg) (mst : AuthM5State S) :
    prepareAuthM5RecvOPKPure false P k j o msg (eraseTargetCkM5 tk? mst) =
      (prepareAuthM5RecvOPKPure false P k j o msg mst).map (fun p =>
        { p with hstDec := eraseTargetCkHyb tk? p.hstDec,
                 tag := p.tag.mapHst (eraseTargetCkHyb tk?) }) := by
  cases tk? with
  | none =>
    simp only [eraseTargetCkHyb, eraseTargetCkM5]
    cases prepareAuthM5RecvOPKPure false P k j o msg mst with
    | none => rfl | some p => cases p; rename_i tag; cases tag <;> rfl
  | some bk =>
    cases bk <;> (simp only [eraseTargetCkHyb, eraseTargetCkM5]; unfold prepareAuthM5RecvOPKPure; dsimp only; repeat (first | rfl | split))

private theorem prepareAuthM5RecvNoOPKPure_erase {S : Setup} (P : Primitives)
    (tk? : Option (BKey S)) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (msg : PreKeyMsg) (mst : AuthM5State S) :
    prepareAuthM5RecvNoOPKPure false P k j l msg (eraseTargetCkM5 tk? mst) =
      (prepareAuthM5RecvNoOPKPure false P k j l msg mst).map (fun p =>
        { p with hstDec := eraseTargetCkHyb tk? p.hstDec,
                 tag := p.tag.mapHst (eraseTargetCkHyb tk?) }) := by
  cases tk? with
  | none =>
    simp only [eraseTargetCkHyb, eraseTargetCkM5]
    cases prepareAuthM5RecvNoOPKPure false P k j l msg mst with
    | none => rfl | some p => cases p; rename_i tag; cases tag <;> rfl
  | some bk =>
    cases bk <;> (simp only [eraseTargetCkHyb, eraseTargetCkM5]; unfold prepareAuthM5RecvNoOPKPure; dsimp only; repeat (first | rfl | split))

private theorem authM5RecvTag_finishPure_erase {S : Setup} (P : Primitives)
    (tk? : Option (BKey S)) (tag : AuthM5RecvTag S) (res : AuthM5RecvScheduleRes S) :
    (tag.mapHst (eraseTargetCkHyb tk?)).finishPure false P (eraseTargetCkRes tk? res) =
      Prod.map id (eraseTargetCkM5 tk?) (tag.finishPure false P res) := by
  rcases res with ⟨opt, rc, rrc, irc, mkc⟩
  cases tag with
  | opk _ _ _ _ _ _ _ msg hstDec | noOpk _ _ _ _ _ _ msg hstDec =>
    cases tk? with
    | none => cases opt <;> rfl
    | some bk =>
      cases bk <;> cases opt with
      | none => rfl
      | some x =>
        rcases x with ⟨_, _, _, _⟩
        simp only [eraseTargetCkHyb, eraseTargetCkRes, AuthM5RecvTag.mapHst, AuthM5RecvTag.finishPure,
          finishAuthM5RecvOPK, finishAuthM5RecvNoOPK, eraseTargetCkM5, Prod.map]
        cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
        | none => rfl
        | some sp =>
          rcases sp with ⟨_, sE⟩; dsimp only
          cases hC : sE.corrupted <;> (
            simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
            try split
            rfl)

private theorem pqxdhAuthImpl1KeyG_other_rrc_eq {S : Setup} (P : Primitives)
    (q : AuthQuery S) (st : AuthState S) (rrc : List ((Bytes × Bytes) × Bytes × Bytes))
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) ∧
      ∀ rk dh, q ≠ .roRootQuery rk dh) :
    (pqxdhAuthImpl1KeyG true false S P q).run { st with rootRoCache := rrc } =
      Prod.map id (fun s => { s with rootRoCache := rrc }) <$>
        (pqxdhAuthImpl1KeyG true false S P q).run st := by
  unfold pqxdhAuthImpl1KeyG; cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2.1 trivial)
  | roRootQuery rk dh => exact False.elim (hOther.2.2 rk dh rfl)
  | initPrin _ | genOPK _ _ _ =>
    dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split; · simp [StateT.run_pure]
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, map_bind, bind_assoc]
    exact bind_congr fun _ => by simp
  | corruptIK u =>
    dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.principals.find? (fun (idx, _) => idx == u.val) <;> simp [StateT.run_pure, StateT.run_set]
  | genSPK u _ =>
    dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]; split; · simp [StateT.run_pure]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp [StateT.run_pure]
    | some _ =>
      dsimp only; simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, map_bind, bind_assoc]
      exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => by simp
  | registerKey pk =>
    dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases registerAdvKey P st.advKeys pk <;> simp [StateT.run_pure, StateT.run_set]
  | roQuery _ =>
    dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, map_bind, bind_assoc]
    exact bind_congr fun _ => by simp
  | revealDhSecrets => dsimp only; simp [StateT.run_pure]

private theorem pqxdhAuthImpl1KeyG_other_map_rrc {S : Setup} (P : Primitives)
    (f : List ((Bytes × Bytes) × (Bytes × Bytes)) → List ((Bytes × Bytes) × (Bytes × Bytes)))
    (q : AuthQuery S) (st : AuthState S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) ∧
      ∀ rk dh, q ≠ .roRootQuery rk dh) :
    (pqxdhAuthImpl1KeyG true false S P q).run { st with rootRoCache := f st.rootRoCache } =
      Prod.map id (fun s => { s with rootRoCache := f s.rootRoCache }) <$>
        (pqxdhAuthImpl1KeyG true false S P q).run st := by
  have hSelf := pqxdhAuthImpl1KeyG_other_rrc_eq P q st st.rootRoCache hOther
  rw [pqxdhAuthImpl1KeyG_other_rrc_eq P q st (f st.rootRoCache) hOther]
  conv_rhs => rw [hSelf]
  rw [Functor.map_map]; rfl

private theorem pqxdhAuthImpl1KeyG_other_preserves_rrc {S : Setup} (P : Primitives)
    (q : AuthQuery S) (st : AuthState S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) ∧
      ∀ rk dh, q ≠ .roRootQuery rk dh) :
    ∀ x ∈ support ((pqxdhAuthImpl1KeyG true false S P q).run st),
      x.2.rootRoCache = st.rootRoCache := by
  intro x hx
  rw [pqxdhAuthImpl1KeyG_other_rrc_eq P q st st.rootRoCache hOther, support_map] at hx
  rcases hx with ⟨_, _, rfl⟩; rfl

theorem slotBase_isTargetB2RootKey_eq_true_iff {S : Setup} (tk? : Option (BKey S)) (rk : Bytes) :
    isTargetB2RootKey tk? rk = true ↔ ∃ dh, tk? = some (.inr (rk, dh)) := by
  cases tk? with
  | none => simp [isTargetB2RootKey]
  | some bk =>
    cases bk with
    | inl _ => simp [isTargetB2RootKey]
    | inr p =>
      rcases p with ⟨rk', dh⟩
      simp only [isTargetB2RootKey, beq_iff_eq]
      exact ⟨fun h => ⟨dh, by rw [h]⟩, fun ⟨_, h⟩ => by injection h with h1; injection h1 with h2; exact (Prod.mk.inj h2).1⟩

private theorem slotBase_finishAuthM5SendNoP_props {S : Setup} (tk? : Option (BKey S))
    (sid : SessionId S) (uEntry : PrincipalEntry) (peerP? : Option (ℕ × PrincipalEntry))
    (isFresh isIdeal : Bool) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ekASk ekAPk ss kemCt ephASk ephAPk : Bytes)
    (spkHon opkHon pqspkHon : Bool) (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes) (mk : MessageKeys)
    (ad aeadCt msgPlain : Bytes) (rc : List (Bytes × DRKey))
    (rrc : List ((Bytes × Bytes) × (Bytes × Bytes))) (mst : AuthM5State S) :
    let res := finishAuthM5SendNoP sid uEntry peerP? isFresh isIdeal bundle m0 m1
      ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain rc rrc mst
    finishAuthM5SendNoP sid uEntry peerP? isFresh isIdeal bundle m0 m1
      ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain rc
      (eraseTargetCkM5 tk? { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := rrc } } }).hyb.base.rootRoCache
      (eraseTargetCkM5 tk? mst) = Prod.map id (eraseTargetCkM5 tk?) res ∧
    res.2.idealRootCache = mst.idealRootCache ∧ res.2.hyb.base.rootRoCache = rrc := by
  unfold finishAuthM5SendNoP
  cases peerP? <;> refine ⟨?_, rfl, rfl⟩ <;> (cases tk? with | none => simp [eraseTargetCkM5] | some bk => cases bk <;> rfl)

private theorem slotBase_authM5RecvTag_finishPure_caches {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (res : AuthM5RecvScheduleRes S) :
    (tag.finishPure false P res).2.idealRootCache = res.2.2.2.1 ∧
    (tag.finishPure false P res).2.hyb.base.rootRoCache = res.2.2.1 := by
  rcases res with ⟨opt, rc, rrc, irc, mkc⟩
  cases tag with
  | opk _ _ _ _ _ _ _ msg hstDec | noOpk _ _ _ _ _ _ msg hstDec =>
    cases opt with
    | none => exact ⟨rfl, rfl⟩
    | some x =>
      rcases x with ⟨_, _, _, _⟩
      simp only [AuthM5RecvTag.finishPure, finishAuthM5RecvOPK, finishAuthM5RecvNoOPK]
      cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
      | none => simp
      | some sp => rcases sp with ⟨_, sE⟩; cases hC : sE.corrupted <;> simp [hC]

private theorem authM5Step_g4_other_eq {S : Setup} (P : Primitives)
    (q : AuthQuery S) (mst : AuthM5State S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) ∧
      ∀ rk dh, q ≠ .roRootQuery rk dh) :
    authM5Step .g4_fn false S P q mst =
      ((pqxdhAuthImpl1KeyG true false S P q).run mst.hyb.base >>= fun (resp, st') =>
        pure (resp, { mst with hyb := { mst.hyb with base := st' } })) := by
  unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2.1 trivial)
  | roRootQuery rk dh => exact False.elim (hOther.2.2 rk dh rfl)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets => rfl

private theorem authM5Step_g4_roRoot_eq {S : Setup} (P : Primitives)
    (rk dh : Bytes) (mst : AuthM5State S) :
    authM5Step .g4_fn false S P (.roRootQuery rk dh) mst =
      (evalRootKdfOrRo true P mst.hyb.base.rootRoCache rk dh >>= fun (out, rrc') =>
        pure (.rootKdfResp out.1 out.2, { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := rrc' } } })) := by
  unfold authM5Step pqxdhAuthImpl1KeyG
  simp only [Bool.false_and, Bool.false_eq_true, Bool.not_true, ↓reduceIte, StateT.run_bind,
    StateT.run_get, pure_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc]

private theorem authM5Step_other_preserves_caches {S : Setup} (P : Primitives)
    (q : AuthQuery S) (mst : AuthM5State S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) ∧
      ∀ rk dh, q ≠ .roRootQuery rk dh) :
    ∀ x ∈ support (authM5Step .g4_fn false S P q mst),
      x.2.idealRootCache = mst.idealRootCache ∧
      x.2.hyb.base.rootRoCache = mst.hyb.base.rootRoCache := by
  intro x hx
  rw [authM5Step_g4_other_eq P q mst hOther, MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨y, hy, hx⟩; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
  exact ⟨rfl, pqxdhAuthImpl1KeyG_other_preserves_rrc P q mst.hyb.base hOther y hy⟩

private theorem authM5Step_other_erase {S : Setup} (P : Primitives)
    (tk? : Option (BKey S)) (q : AuthQuery S) (mst : AuthM5State S)
    (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) ∧
      ∀ rk dh, q ≠ .roRootQuery rk dh) :
    authM5Step .g4_fn false S P q (eraseTargetCkM5 tk? mst) =
      Prod.map id (eraseTargetCkM5 tk?) <$> authM5Step .g4_fn false S P q mst := by
  rw [authM5Step_g4_other_eq P q _ hOther, authM5Step_g4_other_eq P q mst hOther]
  cases tk? with
  | none => simp [eraseTargetCkM5]
  | some bk =>
    cases bk with
    | inl k1 =>
      simp only [eraseTargetCkM5, map_bind]
      exact bind_congr fun ⟨_, _⟩ => rfl
    | inr k2 =>
      simp only [eraseTargetCkM5]
      rw [pqxdhAuthImpl1KeyG_other_map_rrc P (eraseTargetCkCache k2) q mst.hyb.base hOther, bind_map_left, map_bind]
      exact bind_congr fun ⟨_, _⟩ => rfl

/-! ## Section 6: Unified Frozen Bisimulation (`evalDist_wrap_eq_slotHalt`) & `SlotTrack` equivalence -/

/-- Shared send-step bisimulation between `authM5WrapStep` and `authM5SlotHaltStep`. -/
private theorem slotHalt_send_bisim {S : Setup} {Extra : Type} (P : Primitives)
    (R : AuthM5WrapState S Extra → AuthM5SlotState S → Prop)
    (wSt : AuthM5WrapState S Extra) (hSt : AuthM5SlotState S)
    (hR : R wSt hSt) (hMstEq : hSt.mst = eraseTargetCkM5 hSt.targetKey? wSt.mst)
    (hNbEq : hSt.nonB2RootKeys = wSt.nonB2RootKeys)
    (f1 : AuthResponse × AuthM5WrapState S Extra → ProbComp Bool)
    (f2 : AuthResponse × AuthM5SlotState S → ProbComp Bool)
    (hContR : ∀ resp a b, R a b → 𝒟[f1 (resp, a)] = 𝒟[f2 (resp, b)])
    (hKill : ∀ resp mst' nonB2' rk0 dh0,
      hSt.targetKey? = some (.inr (rk0, dh0)) → nonB2'.contains rk0 = true →
      𝒟[f1 (resp, { wSt with mst := mst', nonB2RootKeys := nonB2' })] = 𝒟[f2 (.noneResp, { hSt with halted := true })])
    (hStepNonIdeal : ∀ rk0 dh0 rkp,
      isTargetB2RootKey hSt.targetKey? rk0 = false →
      rkp ∈ support (evalRootKdfOrRo true P wSt.mst.hyb.base.rootRoCache rk0 dh0) →
      ∀ mst' : AuthM5State S,
        mst'.idealRootCache = wSt.mst.idealRootCache → mst'.hyb.base.rootRoCache = rkp.2 →
        R { wSt with mst := mst', nonB2RootKeys := rk0 :: wSt.nonB2RootKeys }
          { hSt with mst := eraseTargetCkM5 hSt.targetKey? mst',
                     nonB2RootKeys := rk0 :: wSt.nonB2RootKeys, halted := false })
    (hStepIdeal : ∀ mst' : AuthM5State S,
      mst'.idealRootCache = wSt.mst.idealRootCache → mst'.hyb.base.rootRoCache = wSt.mst.hyb.base.rootRoCache →
      R { wSt with mst := mst' }
        { hSt with mst := eraseTargetCkM5 hSt.targetKey? mst',
                   nonB2RootKeys := wSt.nonB2RootKeys, halted := false })
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) :
    𝒟[(prepareAuthM5SendPure false false P sid u bundle m0 m1 wSt.mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, wSt)
        | some p =>
          finishUnifSendPure P p wSt.mst wSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
          pure (resp, { wSt with mst := mst', nonB2RootKeys := nonB2' })) >>= f1] =
    𝒟[(prepareAuthM5SendPure false false P sid u bundle m0 m1 hSt.mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, hSt)
        | some p =>
          if !p.isIdealSend && isTargetB2RootKey hSt.targetKey? p.drKey.rootKey then
            pure (.noneResp, { hSt with halted := true })
          else
            finishUnifSendPure P p hSt.mst hSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
            pure (resp, { hSt with mst := mst', nonB2RootKeys := nonB2', halted := false })) >>= f2] := by
  set st := wSt.mst.hyb.base
  have hBF := eraseTargetCkM5_base_fields hSt.targetKey? wSt.mst
  have hSecbEr : (eraseTargetCkM5 hSt.targetKey? wSt.mst).hyb.base.secb = st.secb := by
    cases hSt.targetKey? with | none => rfl | some bk => cases bk <;> rfl
  have hErBase : ∀ rc rrc,
      { eraseTargetCkM5 hSt.targetKey? wSt.mst with
        hyb := { (eraseTargetCkM5 hSt.targetKey? wSt.mst).hyb with
          base := { (eraseTargetCkM5 hSt.targetKey? wSt.mst).hyb.base with
            roCache := rc,
            rootRoCache := (eraseTargetCkM5 hSt.targetKey? { wSt.mst with
              hyb := { wSt.mst.hyb with base := { st with rootRoCache := rrc } } }).hyb.base.rootRoCache } } } =
      eraseTargetCkM5 hSt.targetKey? { wSt.mst with
        hyb := { wSt.mst.hyb with base := { st with roCache := rc, rootRoCache := rrc } } } := fun _ _ => by
    cases hSt.targetKey? with | none => rfl | some bk => cases bk <;> rfl
  have hFail : 𝒟[pure (AuthResponse.noneResp, wSt) >>= f1] = 𝒟[pure (AuthResponse.noneResp, hSt) >>= f2] := by
    simp only [pure_bind]; exact hContR .noneResp wSt hSt hR
  rw [hMstEq, hNbEq]; unfold prepareAuthM5SendPure
  simp only [hBF.1, hBF.2.1, hBF.2.2.1, hBF.2.2.2.1, hBF.2.2.2.2.1, hBF.2.2.2.2.2.2.2.2.1, hSecbEr, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases m0.length != m1.length
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases st.usedSendSessions.contains sid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => exact hFail
      | some up =>
        rcases up with ⟨_, uEntry⟩; dsimp only
        cases findHonestPrincipal P st.principals bundle.ikB
        on_goal 1 => dsimp only
        on_goal 2 => rename_i pair; rcases pair with ⟨_, pE⟩; dsimp only; rcases Bool.eq_false_or_eq_true pE.corrupted with hC | hC <;> simp only [hC]
        all_goals (
          cases m0 != m1 <;> (
            simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            first | exact hFail | (
              cases koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
              · simp only [Bool.not_false, ↓reduceIte]; exact hFail
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                refine OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun ekASk _ =>
                  OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun kemCoins _ =>
                  OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ fun ephASk _ =>
                  OracleComp.evalDist_bind_congr_of_support sampleCoins32 _ _ fun spqrCoins _ => ?_
                cases (P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
                    P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
                · simp only [Bool.not_false, ↓reduceIte]; exact hFail
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases P.kemEncaps bundle.pqspkB kemCoins with
                  | none => exact hFail
                  | some km =>
                    rcases km with ⟨ss, kemCt⟩; dsimp only
                    simp only [Option.isSome_none, Option.isSome_some, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or]
                    unfold sampleSendDrKeyPure sampleSendRkPure
                    cases (checkBundleSpkHonIdeal P st.principals st.spkBundles bundle &&
                      (checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle).2.2) <;> (
                      simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
                      first
                      | (refine OracleComp.evalDist_bind_congr_of_support sampleDRKey96 _ _ fun drKey _ =>
                           OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ =>
                           OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ => ?_
                         simp only [finishUnifSendPure, ↓reduceIte, bind_assoc, pure_bind]
                         refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ =>
                           OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ => ?_
                         cases P.spqrInitSend drKey.pqrKey spqrCoins with
                         | none => have hEr := hErBase st.roCache st.rootRoCache; dsimp only at hEr; rw [hEr]; exact hContR .noneResp _ _ (hStepIdeal _ rfl rfl)
                         | some sp =>
                           rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only; simp only [bind_assoc]
                           refine OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80 _ _ fun _ _ =>
                             OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ => ?_
                           simp only [pure_bind]
                           have hIdRrc : (eraseTargetCkM5 hSt.targetKey? wSt.mst).hyb.base.rootRoCache =
                               (eraseTargetCkM5 hSt.targetKey? { wSt.mst with hyb := { wSt.mst.hyb with base := { st with rootRoCache := st.rootRoCache } } }).hyb.base.rootRoCache := rfl
                           rw [hIdRrc, (slotBase_finishAuthM5SendNoP_props ..).1]; dsimp only [Prod.map, id]
                           exact hContR _ _ _ (hStepIdeal _ (slotBase_finishAuthM5SendNoP_props hSt.targetKey? ..).2.1 (slotBase_finishAuthM5SendNoP_props hSt.targetKey? ..).2.2))
                      | (refine OracleComp.evalDist_bind_congr_of_support (evalHkdfOrRo true P st.roCache _) _ _ fun ⟨drKey, roCache'⟩ _ => ?_
                         by_cases hIsRk : isTargetB2RootKey hSt.targetKey? drKey.rootKey = true
                         · simp only [hIsRk, ↓reduceIte, pure_bind]
                           rcases (slotBase_isTargetB2RootKey_eq_true_iff _ _).mp hIsRk with ⟨dh0, hTk0⟩
                           refine (OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp _ =>
                             (OracleComp.evalDist_bind_congr_of_support _ _ _ fun r hr => by
                               simpa only [hMstEq, hNbEq] using hKill r.1 r.2.1 r.2.2 drKey.rootKey dh0 hTk0
                                 (by rw [finishUnifSendPure_nonB2_eq P _ wSt.mst wSt.nonB2RootKeys r hr]; simp)).trans
                               (OracleComp.evalDist_bind_const ..)).trans
                             ((OracleComp.evalDist_bind_const ..).trans (OracleComp.evalDist_bind_const ..).symm)
                         · have hNotRk : isTargetB2RootKey hSt.targetKey? drKey.rootKey = false := Bool.eq_false_iff.mpr hIsRk
                           have hNeTk : hSt.targetKey? ≠ some (.inr (drKey.rootKey, P.x25519 ephASk bundle.spkB)) :=
                             fun hEq => by rw [hEq] at hNotRk; simp [isTargetB2RootKey] at hNotRk
                           simp only [hNotRk, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
                           rw [evalRootKdfOrRo_erase_ne P hSt.targetKey? drKey.rootKey (P.x25519 ephASk bundle.spkB) hNeTk wSt.mst, bind_map_left]
                           refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp hrkp => ?_
                           have hStep := hStepNonIdeal drKey.rootKey (P.x25519 ephASk bundle.spkB) rkp hNotRk hrkp
                           rcases rkp with ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only [Prod.map, id] at hStep ⊢
                           simp only [finishUnifSendPure, Bool.false_eq_true, ↓reduceIte, pure_bind]
                           cases P.spqrInitSend drKey.pqrKey spqrCoins with
                           | none => simp only [pure_bind]; rw [hErBase roCache' rootRoCache']; exact hContR .noneResp _ _ (hStep _ rfl rfl)
                           | some sp => rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only; simp only [pure_bind]; rw [(slotBase_finishAuthM5SendNoP_props ..).1]; dsimp only [Prod.map, id]; exact hContR _ _ _ (hStep _ (slotBase_finishAuthM5SendNoP_props hSt.targetKey? ..).2.1 (slotBase_finishAuthM5SendNoP_props hSt.targetKey? ..).2.2))))))
    · simp only [↓reduceIte]; exact hFail
  · simp only [↓reduceIte]; exact hFail

private def consBKeyCache {S : Setup} (mst : AuthM5State S) (bk : BKey S) (v : Bytes × Bytes) :
    List ((Bytes × Bytes) × Bytes × Bytes) × List ((SessionId S × Bytes) × Bytes × Bytes) :=
  match bk with
  | .inl k1 => (mst.hyb.base.rootRoCache, (k1, v) :: mst.idealRootCache)
  | .inr k2 => ((k2, v) :: mst.hyb.base.rootRoCache, mst.idealRootCache)

private def evalBKeyCache {S : Setup} (P : Primitives) (mst : AuthM5State S) (bk : BKey S) :
    ProbComp ((Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes) × List ((SessionId S × Bytes) × Bytes × Bytes)) :=
  match bk with
  | .inl (sid, dh) => evalIdealRootCache mst.idealRootCache sid dh >>= fun (v, irc') => pure (v, mst.hyb.base.rootRoCache, irc')
  | .inr (rk, dh) => evalRootKdfOrRo true P mst.hyb.base.rootRoCache rk dh >>= fun (v, rrc') => pure (v, rrc', mst.idealRootCache)

/-- Shared coupling invariant between an unfrozen `AuthM5WrapState` and unfrozen `AuthM5SlotState`. -/
structure WrapSlotRel {S : Setup} {Extra : Type}
    (bornListOf : Extra → List (BKey S)) (forgedOf : Extra → Bool)
    (frozenW : List Bytes → Extra → Prop)
    (ExtraInv : AuthM5State S → Extra → Option (BKey S) → Option Bytes →
      List (List.Vector UInt8 32 × MessageKeys) → Prop)
    (wSt : AuthM5WrapState S Extra) (hSt : AuthM5SlotState S) : Prop where
  mst_eq     : hSt.mst = eraseTargetCkM5 hSt.targetKey? wSt.mst
  nonB2_eq   : hSt.nonB2RootKeys = wSt.nonB2RootKeys
  born_eq    : hSt.bornKeys = bornListOf wSt.extra
  forged_eq  : hSt.forgedSlot = forgedOf wSt.extra
  not_halted : hSt.halted = false
  not_frozen : ¬ frozenW wSt.nonB2RootKeys wSt.extra
  b1_inv     : ∀ sid dh, (wSt.mst.idealRootCache.find? (fun (k, _) => k == (sid, dh))).isSome =
    (bornListOf wSt.extra).contains (.inl (sid, dh))
  b2_inv     : ∀ rk dh, wSt.nonB2RootKeys.contains rk = false →
    (wSt.mst.hyb.base.rootRoCache.find? (fun (k, _) => k == (rk, dh))).isSome =
      (bornListOf wSt.extra).contains (.inr (rk, dh))
  extra_inv  : ExtraInv wSt.mst wSt.extra hSt.targetKey? hSt.targetMkSeed? hSt.targetMkCache

/-- **Unified frozen bisimulation** between ANY `runAuthM5Wrap` game (`SlotTrack` or `GlobalMk`)
    and `runAuthM5SlotHalt mode`: handles all 13 `AuthQuery` cases, cache erasure, B2 kills, and
    both B1/B2 cache invariants once, leaving only the 3 `onBKey` subcases to the caller. -/
theorem evalDist_wrap_eq_slotHalt {S : Setup} {Extra : Type}
    (P : Primitives) (mode : SlotTargetMode) (cSlot : Nat)
    (onBKey : Extra → PreparedAuthM5Recv S → BKey S → DRKey → Bytes → ProbComp Extra)
    (e0 : Extra) (bornListOf : Extra → List (BKey S)) (forgedOf : Extra → Bool)
    (frozenW : List Bytes → Extra → Prop)
    (hFrozenW : ∀ gq wSt, frozenW wSt.nonB2RootKeys wSt.extra →
      ∀ x ∈ support (authM5WrapStep P onBKey gq wSt),
        frozenW x.2.nonB2RootKeys x.2.extra ∧ forgedOf x.2.extra = forgedOf wSt.extra)
    (ExtraInv : AuthM5State S → Extra → Option (BKey S) → Option Bytes →
      List (List.Vector UInt8 32 × MessageKeys) → Prop)
    (hInit : ∀ secb, bornListOf e0 = [] ∧ forgedOf e0 = false ∧ ¬ frozenW [] e0 ∧
      ExtraInv (AuthM5State.empty S secb) e0 none none [])
    (hTkBounds : ∀ mst e tk? ms? mkc, ExtraInv mst e tk? ms? mkc →
      ∀ bk, tk? = some bk → (bornListOf e).contains bk = true ∧ cSlot < (bornListOf e).length)
    (hKillFreeze : ∀ wSt hSt rk dh,
      WrapSlotRel bornListOf forgedOf frozenW ExtraInv wSt hSt →
      hSt.targetKey? = some (.inr (rk, dh)) →
      ∀ nonB2', nonB2'.contains rk = true → frozenW nonB2' wSt.extra)
    (hNonKillNF : ∀ wSt hSt rk,
      WrapSlotRel bornListOf forgedOf frozenW ExtraInv wSt hSt →
      isTargetB2RootKey hSt.targetKey? rk = false → ¬ frozenW (rk :: wSt.nonB2RootKeys) wSt.extra)
    (hInvCachePres : ∀ mst1 mst2 e tk? ms? mkc,
      (∀ bk, tk? = some bk → bKeyCacheFind mst2 bk = bKeyCacheFind mst1 bk) →
      ExtraInv mst1 e tk? ms? mkc → ExtraInv mst2 e tk? ms? mkc)
    (hTargetBirth : ∀ wSt hSt p bk drKey (r : Bytes) (mstOfCk : Bytes → AuthM5State S),
      WrapSlotRel bornListOf forgedOf frozenW ExtraInv wSt hSt →
      (bornListOf wSt.extra).contains bk = false → (bornListOf wSt.extra).length = cSlot →
      hSt.targetKey? = none →
      (∀ rk0 dh0, bk = .inr (rk0, dh0) → wSt.nonB2RootKeys.contains rk0 = false) →
      (∀ ck, bKeyCacheFind (mstOfCk ck) bk = some (r, ck)) →
      ∀ (f1 : Bytes × Extra → ProbComp Bool)
        (f2 : Option Bytes × List (List.Vector UInt8 32 × MessageKeys) × Bool → ProbComp Bool),
        (∀ ck e' ms?' mkc' fS,
          bornListOf e' = bk :: bornListOf wSt.extra →
          forgedOf e' = (forgedOf wSt.extra || fS) →
          ¬ frozenW wSt.nonB2RootKeys e' →
          ExtraInv (mstOfCk ck) e' (some bk) ms?' mkc' →
          𝒟[f1 (ck, e')] = 𝒟[f2 (ms?', mkc', fS)]) →
        𝒟[sampleBytes32 >>= fun ck => onBKey wSt.extra p bk drKey ck >>= fun e' => f1 (ck, e')] =
        𝒟[sampleSlotBirthMkSeed mode >>= fun ms?' =>
          evalSlotTargetForged P mode drKey p ms?' hSt.targetMkCache >>= fun r =>
          f2 (ms?', r.2, r.1)])
    (hNonTarget : ∀ wSt hSt p bk drKey ck (mst' : AuthM5State S),
      WrapSlotRel bornListOf forgedOf frozenW ExtraInv wSt hSt →
      hSt.targetKey? ≠ some bk →
      ((bornListOf wSt.extra).contains bk = false → (bornListOf wSt.extra).length ≠ cSlot) →
      (∀ bk0, hSt.targetKey? = some bk0 → bKeyCacheFind mst' bk0 = bKeyCacheFind wSt.mst bk0) →
      ∀ (f1 : Extra → ProbComp Bool) (f2 : ProbComp Bool),
        (∀ e',
          bornListOf e' = (if (bornListOf wSt.extra).contains bk then bornListOf wSt.extra else bk :: bornListOf wSt.extra) →
          forgedOf e' = forgedOf wSt.extra →
          ¬ frozenW wSt.nonB2RootKeys e' →
          ExtraInv mst' e' hSt.targetKey? hSt.targetMkSeed? hSt.targetMkCache →
          𝒟[f1 e'] = 𝒟[f2]) →
        𝒟[onBKey wSt.extra p bk drKey ck >>= f1] = 𝒟[f2])
    (hTargetHit : ∀ wSt hSt p bk drKey r0 ck0 (mst' : AuthM5State S),
      WrapSlotRel bornListOf forgedOf frozenW ExtraInv wSt hSt →
      (bornListOf wSt.extra).contains bk = true → hSt.targetKey? = some bk →
      bKeyCacheFind wSt.mst bk = some (r0, ck0) →
      (∀ bk0, bKeyCacheFind mst' bk0 = bKeyCacheFind wSt.mst bk0) →
      ∀ (f1 : Extra → ProbComp Bool)
        (f2 : List (List.Vector UInt8 32 × MessageKeys) × Bool → ProbComp Bool),
        (∀ e' mkc' fS,
          bornListOf e' = bornListOf wSt.extra →
          forgedOf e' = (forgedOf wSt.extra || fS) →
          ¬ frozenW wSt.nonB2RootKeys e' →
          ExtraInv mst' e' (some bk) hSt.targetMkSeed? mkc' →
          𝒟[f1 e'] = 𝒟[f2 (mkc', fS)]) →
        𝒟[onBKey wSt.extra p bk drKey ck0 >>= f1] =
        𝒟[evalSlotTargetForged P mode drKey p hSt.targetMkSeed? hSt.targetMkCache >>= fun r => f2 (r.2, r.1)])
    (A : AuthAdversary S) :
    𝒟[runAuthM5Wrap P onBKey e0 A >>= fun st => pure (forgedOf st.extra)] =
      𝒟[runAuthM5SlotHalt mode S P A cSlot] := by
  unfold runAuthM5Wrap runAuthM5SlotHalt; simp only [bind_assoc, pure_bind]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  obtain ⟨hB0, hF0, hNF0, hEI0⟩ := hInit secb
  refine evalDist_frozen_bisim_m5
    (R := WrapSlotRel bornListOf forgedOf frozenW ExtraInv)
    (frozen1 := fun w => frozenW w.nonB2RootKeys w.extra)
    (frozen2 := fun h => h.halted = true)
    (obs1 := fun w => forgedOf w.extra) (obs2 := fun h => h.forgedSlot)
    (impl1 := fun q => StateT.mk (authM5WrapStep P onBKey q))
    (impl2 := fun q => StateT.mk (authM5SlotHaltStep mode S P cSlot q))
    hFrozenW
    (fun gq sSt hF x hx => by
      simp only [StateT.run_mk, authM5SlotHaltStep, hF, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact ⟨hF, rfl⟩)
    (fun _ _ hR => hR.forged_eq.symm)
    ?_ A.run (AuthM5WrapState.empty e0 secb) (AuthM5SlotState.empty S secb)
    { mst_eq := rfl, nonB2_eq := rfl, born_eq := hB0.symm, forged_eq := hF0.symm,
      not_halted := rfl, not_frozen := hNF0,
      b1_inv := by simp [AuthM5WrapState.empty, AuthM5State.empty, hB0],
      b2_inv := by simp [AuthM5WrapState.empty, AuthM5State.empty, AuthHybridState.empty, AuthState.empty, hB0],
      extra_inv := hEI0 }
  intro gq wSt hSt hR f1 f2 hContR hContF
  simp only [StateT.run_mk]
  let rc0 := wSt.mst.hyb.base.roCache; let rrc0 := wSt.mst.hyb.base.rootRoCache
  let irc0 := wSt.mst.idealRootCache; let mkc0 := wSt.mst.mkSaltCache
  let bornL := bornListOf wSt.extra; let er := eraseTargetCkM5 hSt.targetKey?
  have hNonKillRrc : ∀ (rk0 dh0 : Bytes) (hNotRk : isTargetB2RootKey hSt.targetKey? rk0 = false)
      (rkp : (Bytes × Bytes) × List ((Bytes × Bytes) × Bytes × Bytes))
      (_hrkp : rkp ∈ support (evalRootKdfOrRo true P rrc0 rk0 dh0)),
      ¬ frozenW (rk0 :: wSt.nonB2RootKeys) wSt.extra ∧
      (∀ r0 d0, (rk0 :: wSt.nonB2RootKeys).contains r0 = false →
        (rkp.2.find? (fun (k, _) => k == (r0, d0))).isSome = bornL.contains (.inr (r0, d0))) ∧
      (∀ bk, hSt.targetKey? = some bk →
        ∀ mst' : AuthM5State S, mst'.idealRootCache = irc0 → mst'.hyb.base.rootRoCache = rkp.2 →
          bKeyCacheFind mst' bk = bKeyCacheFind wSt.mst bk) := by
    intro rk0 dh0 hNotRk rkp hrkp
    refine ⟨hNonKillNF wSt hSt rk0 hR hNotRk, fun r0 d0 hC => ?_, fun bk hTk mst' hIrc hRrc => ?_⟩
    · simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hC
      rw [evalRootKdfOrRo_true_find?_ne P rrc0 rk0 dh0 r0 d0 (fun h => hC.1 (congrArg Prod.fst h).symm) rkp hrkp]
      exact hR.b2_inv r0 d0 hC.2
    · cases bk with
      | inl k1 => simp only [bKeyCacheFind, hIrc]; rfl
      | inr k2 =>
        rcases k2 with ⟨r0, d0⟩
        have hNeRk : rk0 ≠ r0 := fun h => by subst h; rw [hTk] at hNotRk; simp [isTargetB2RootKey] at hNotRk
        simp only [bKeyCacheFind, hRrc]
        rw [evalRootKdfOrRo_true_find?_ne P rrc0 rk0 dh0 r0 d0 (fun h => hNeRk (congrArg Prod.fst h)) rkp hrkp]
  have hSameCache : ∀ (m : AuthM5State S), m.idealRootCache = irc0 → m.hyb.base.rootRoCache = rrc0 →
      WrapSlotRel bornListOf forgedOf frozenW ExtraInv { wSt with mst := m }
        { hSt with mst := er m, nonB2RootKeys := wSt.nonB2RootKeys, halted := false } := fun _ hIrc hRrc =>
    { hR with
      mst_eq := rfl, nonB2_eq := rfl, not_halted := rfl,
      b1_inv := fun s0 d0 => by rw [hIrc]; exact hR.b1_inv s0 d0,
      b2_inv := fun r0 d0 hc => by rw [hRrc]; exact hR.b2_inv r0 d0 hc,
      extra_inv := hInvCachePres _ _ _ _ _ _ (fun bk _ => by cases bk <;> (simp only [bKeyCacheFind, hIrc, hRrc]; rfl)) hR.extra_inv }
  have hRecvHelper : ∀ (p : PreparedAuthM5Recv S), p.hstDec.base = wSt.mst.hyb.base →
      (let pE : PreparedAuthM5Recv S :=
        { p with hstDec := eraseTargetCkHyb hSt.targetKey? p.hstDec,
                 tag := p.tag.mapHst (eraseTargetCkHyb hSt.targetKey?) }
       𝒟[(evalAuthM5RecvSkel P onBKey wSt p >>= fun r =>
            pure ((p.tag.finishPure false P r.1).1,
              ({ mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1, extra := r.2.2 } : AuthM5WrapState S Extra))) >>= f1] =
       𝒟[(evalAuthM5SlotHaltRecvSchedule P mode cSlot hSt pE >>= fun res? =>
            match res? with
            | none => pure (.noneResp, { hSt with halted := true })
            | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
              pure ((pE.tag.finishPure false P schedRes).1, ({
                mst := (pE.tag.finishPure false P schedRes).2, nonB2RootKeys := nonB2', bornKeys := born',
                targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
                halted := false, forgedSlot := hSt.forgedSlot || fS } : AuthM5SlotState S))) >>= f2]) := by
    intro p hBaseEq pE
    set hKillSt : AuthM5SlotState S := { hSt with halted := true }
    let mkW (m : AuthM5State S) (nb : List Bytes) (e : Extra) : AuthM5WrapState S Extra :=
      { mst := m, nonB2RootKeys := nb, extra := e }
    let mkS (m : AuthM5State S) (nb : List Bytes) (bL : List (BKey S)) (tk : Option (BKey S))
        (ms : Option Bytes) (mkc : List (List.Vector UInt8 32 × MessageKeys)) (fS : Bool) : AuthM5SlotState S :=
      { mst := m, nonB2RootKeys := nb, bornKeys := bL, targetKey? := tk, targetMkSeed? := ms,
        targetMkCache := mkc, halted := false, forgedSlot := fS }
    have hBaseE : (eraseTargetCkHyb hSt.targetKey? p.hstDec).base.roCache = rc0 ∧
        (eraseTargetCkHyb hSt.targetKey? p.hstDec).base.rootRoCache = (er wSt.mst).hyb.base.rootRoCache := by
      unfold eraseTargetCkHyb; dsimp only [er, eraseTargetCkM5]
      cases hSt.targetKey? with | none => exact ⟨by rw [hBaseEq], by rw [hBaseEq]⟩ | some bk => cases bk <;> exact ⟨by rw [hBaseEq], by rw [hBaseEq]⟩
    have hMkcE : (er wSt.mst).mkSaltCache = mkc0 := (eraseTargetCkM5_base_fields hSt.targetKey? wSt.mst).2.2.2.2.2.2.2.2.2.2
    have hResErase : ∀ opt rc' rrc' irc',
        (opt, rc', (er { wSt.mst with hyb := { wSt.mst.hyb with base := { wSt.mst.hyb.base with rootRoCache := rrc' } } }).hyb.base.rootRoCache,
          (er { wSt.mst with idealRootCache := irc' }).idealRootCache, mkc0) =
        eraseTargetCkRes hSt.targetKey? (opt, rc', rrc', irc', mkc0) := fun _ _ _ _ => by
      dsimp only [er]; cases hSt.targetKey? with | none => rfl | some bk0 => cases bk0 <;> rfl
    have hRelFin : ∀ (res : AuthM5RecvScheduleRes S) nb' e' tk' ms' mkc' fS,
        let fin := p.tag.finishPure false P res; let bL' := bornListOf e'
        (∀ s0 d0, (res.2.2.2.1.find? (fun (k, _) => k == (s0, d0))).isSome = bL'.contains (.inl (s0, d0))) →
        (∀ r0 d0, nb'.contains r0 = false → (res.2.2.1.find? (fun (k, _) => k == (r0, d0))).isSome = bL'.contains (.inr (r0, d0))) →
        forgedOf e' = (forgedOf wSt.extra || fS) → ¬ frozenW nb' e' → ExtraInv fin.2 e' tk' ms' mkc' →
        WrapSlotRel bornListOf forgedOf frozenW ExtraInv (mkW fin.2 nb' e')
          (mkS (eraseTargetCkM5 tk' fin.2) nb' bL' tk' ms' mkc' (forgedOf wSt.extra || fS)) := by
      intro res nb' e' tk' ms' mkc' fS fin bL' hB1 hB2 hFE hNF hEI
      have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag res
      exact ⟨rfl, rfl, rfl, hFE.symm, rfl, hNF, fun s0 d0 => by rw [hFC.1]; exact hB1 s0 d0,
        fun r0 d0 hc => by rw [hFC.2]; exact hB2 r0 d0 hc, hEI⟩
    have hFinishPlain : ∀ opt rc' rrc' irc' nb' (hNF : ¬ frozenW nb' wSt.extra)
        (hB1 : ∀ s0 d0, (irc'.find? (fun (k, _) => k == (s0, d0))).isSome = bornL.contains (.inl (s0, d0)))
        (hB2 : ∀ r0 d0, nb'.contains r0 = false → (rrc'.find? (fun (k, _) => k == (r0, d0))).isSome = bornL.contains (.inr (r0, d0)))
        (hCF : ∀ bk, hSt.targetKey? = some bk →
          bKeyCacheFind (p.tag.finishPure false P (opt, rc', rrc', irc', mkc0)).2 bk = bKeyCacheFind wSt.mst bk),
        let res : AuthM5RecvScheduleRes S := (opt, rc', rrc', irc', mkc0)
        let resE : AuthM5RecvScheduleRes S := (opt, rc',
          (er { wSt.mst with hyb := { wSt.mst.hyb with base := { wSt.mst.hyb.base with rootRoCache := rrc' } } }).hyb.base.rootRoCache,
          (er { wSt.mst with idealRootCache := irc' }).idealRootCache, mkc0)
        𝒟[f1 ((p.tag.finishPure false P res).1, mkW (p.tag.finishPure false P res).2 nb' wSt.extra)] =
        𝒟[f2 ((pE.tag.finishPure false P resE).1,
            mkS (pE.tag.finishPure false P resE).2 nb' bornL hSt.targetKey? hSt.targetMkSeed? hSt.targetMkCache (forgedOf wSt.extra))] := by
      intro opt rc' rrc' irc' nb' hNF hB1 hB2 hCF
      dsimp only [pE]; rw [hResErase, authM5RecvTag_finishPure_erase]; dsimp only [Prod.map, id]
      simpa only [Bool.or_false] using hContR _ _ _
        (hRelFin (opt, rc', rrc', irc', mkc0) nb' wSt.extra hSt.targetKey? hSt.targetMkSeed? hSt.targetMkCache false
          hB1 hB2 (by simp) hNF (hInvCachePres _ _ _ _ _ _ hCF hR.extra_inv))
    have hSlotEval : ∀ drKey hD tg ms?' mkc,
        evalSlotTargetForged P mode drKey { p with hstDec := hD, tag := tg } ms?' mkc =
        evalSlotTargetForged P mode drKey p ms?' mkc := fun _ _ _ _ _ => rfl
    have hBKeyBranch : ∀ (bk : BKey S) (drKey : DRKey) (roCache' : List (Bytes × DRKey)),
        (∀ rk0 dh0, bk = .inr (rk0, dh0) → wSt.nonB2RootKeys.contains rk0 = false) →
        𝒟[(evalBKeyCache P wSt.mst bk >>= fun ((_, ck1_0), rrc', irc') =>
            onBKey wSt.extra p bk drKey ck1_0 >>= fun extra' =>
            let (resp, mst') := p.tag.finishPure false P (none, roCache', rrc', irc', mkc0)
            pure (resp, mkW mst' wSt.nonB2RootKeys extra')) >>= f1] =
        𝒟[(evalSlotHaltBKeyStep P mode cSlot hSt pE bk drKey roCache' >>= fun res? =>
            match res? with
            | none => pure (.noneResp, hKillSt)
            | some (sr, nb', born', tk', ms', mkc', fS) =>
              pure ((pE.tag.finishPure false P sr).1, mkS (pE.tag.finishPure false P sr).2 nb' born' tk' ms' mkc' (hSt.forgedSlot || fS))) >>= f2] := by
      intro bk drKey roCache' hSafe
      have hFindIsSome : (bKeyCacheFind wSt.mst bk).isSome = bornL.contains bk := by
        cases bk with
        | inl k1 => simpa [bKeyCacheFind] using hR.b1_inv k1.1 k1.2
        | inr k2 => simpa [bKeyCacheFind] using hR.b2_inv k2.1 k2.2 (hSafe k2.1 k2.2 rfl)
      have hEvalEraseNe : hSt.targetKey? ≠ some bk →
          (match bk with
           | .inl (sid, dh) => evalIdealRootCache (er wSt.mst).idealRootCache sid dh >>= fun (_, irc') => pure ((er wSt.mst).hyb.base.rootRoCache, irc')
           | .inr (rk, dh) => evalRootKdfOrRo true P (er wSt.mst).hyb.base.rootRoCache rk dh >>= fun (_, rrc') => pure (rrc', (er wSt.mst).idealRootCache)) =
          (fun (_, rrc', irc') =>
            ((er { wSt.mst with hyb := { wSt.mst.hyb with base := { wSt.mst.hyb.base with rootRoCache := rrc' } } }).hyb.base.rootRoCache,
             (er { wSt.mst with idealRootCache := irc' }).idealRootCache)) <$>
            evalBKeyCache P wSt.mst bk := fun hNe => by
        cases bk with
        | inl k1 => dsimp only [er]; rw [evalIdealRootCache_erase_ne hSt.targetKey? k1.1 k1.2 hNe wSt.mst]; simp only [evalBKeyCache, bind_map_left, map_bind, map_pure, Prod.map, id_eq]
        | inr k2 => dsimp only [er]; rw [evalRootKdfOrRo_erase_ne P hSt.targetKey? k2.1 k2.2 hNe wSt.mst]; simp only [evalBKeyCache, bind_map_left, map_bind, map_pure, Prod.map, id_eq]
      unfold evalSlotHaltBKeyStep; dsimp only [pE]
      rw [hR.mst_eq, hR.nonB2_eq, hR.born_eq, hR.forged_eq, hBaseE.2, hMkcE]
      cases hBorn : (bornListOf wSt.extra).contains bk
      · have hNone : bKeyCacheFind wSt.mst bk = none :=
          Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (hBorn ▸ hFindIsSome))
        have hEvalNone : evalBKeyCache P wSt.mst bk =
            sampleBytes32 >>= fun r => sampleBytes32 >>= fun ck => pure ((r, ck), consBKeyCache wSt.mst bk (r, ck)) := by
          cases bk with
          | inl k1 => simp only [evalBKeyCache, evalIdealRootCache, consBKeyCache, Option.map_eq_none_iff.mp hNone, bind_assoc, pure_bind]
          | inr k2 => simp only [evalBKeyCache, evalRootKdfOrRo, consBKeyCache, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff.mp hNone, bind_assoc, pure_bind]
        have hB12Cons : ∀ v,
            (∀ s0 d0, ((consBKeyCache wSt.mst bk v).2.find? (fun (k, _) => k == (s0, d0))).isSome = (bk :: bornListOf wSt.extra).contains (.inl (s0, d0))) ∧
            (∀ r0 d0, wSt.nonB2RootKeys.contains r0 = false →
              ((consBKeyCache wSt.mst bk v).1.find? (fun (k, _) => k == (r0, d0))).isSome = (bk :: bornListOf wSt.extra).contains (.inr (r0, d0))) := fun v => by
          cases bk with
          | inl k1 =>
            refine ⟨fun s0 d0 => by
                by_cases hEq : k1 = (s0, d0)
                · subst hEq; simp [consBKeyCache]
                · simp only [consBKeyCache, List.find?_cons, List.contains_cons, beq_false_of_ne hEq,
                    beq_false_of_ne (fun h => hEq (Sum.inl.inj h).symm), Bool.false_or, hR.b1_inv s0 d0],
              fun r0 d0 hc => by simp [consBKeyCache, hR.b2_inv r0 d0 hc]⟩
          | inr k2 =>
            refine ⟨fun s0 d0 => by simp [consBKeyCache, hR.b1_inv s0 d0],
              fun r0 d0 hc => by
                by_cases hEq : k2 = (r0, d0)
                · subst hEq; simp [consBKeyCache]
                · simp only [consBKeyCache, List.find?_cons, List.contains_cons, beq_false_of_ne hEq,
                    beq_false_of_ne (fun h => hEq (Sum.inr.inj h).symm), Bool.false_or, hR.b2_inv r0 d0 hc]⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hLenEq : (bornListOf wSt.extra).length = cSlot
        · have hTkNone : hSt.targetKey? = none := by
            cases hTk : hSt.targetKey? with | none => rfl | some bk0 => have := (hTkBounds _ _ _ _ _ hR.extra_inv bk0 hTk).2; omega
          have hMapNone : p.tag.mapHst (eraseTargetCkHyb none) = p.tag := by cases p.tag <;> rfl
          simp only [beq_iff_eq.mpr hLenEq, ↓reduceIte, hTkNone, er, eraseTargetCkM5, hMapNone, hEvalNone, bind_assoc, pure_bind]
          refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun r _ => ?_
          let resOf (ck : Bytes) : AuthM5RecvScheduleRes S := (none, roCache', (consBKeyCache wSt.mst bk (r, ck)).1, (consBKeyCache wSt.mst bk (r, ck)).2, mkc0)
          have hConsEq : (match bk with | .inl k1 => (rrc0, (k1, (r, [])) :: irc0) | .inr k2 => ((k2, (r, [])) :: rrc0, irc0)) = consBKeyCache wSt.mst bk (r, []) := by cases bk <;> rfl
          have hResp : ∀ ck, (p.tag.finishPure false P (resOf ck)).1 = (p.tag.finishPure false P (resOf [])).1 := fun _ => by cases p.tag <;> rfl
          have hEr : ∀ ck, (p.tag.finishPure false P (resOf [])).2 = eraseTargetCkM5 (some bk) (p.tag.finishPure false P (resOf ck)).2 := fun _ => by
            cases bk <;> (have hF := Option.map_eq_none_iff.mp hNone; cases p.tag <;> (simp only [resOf, consBKeyCache, AuthM5RecvTag.finishPure, finishAuthM5RecvOPK, finishAuthM5RecvNoOPK, eraseTargetCkM5]; rw [eraseTargetCkCache_cons_eq, eraseTargetCkCache_eq_of_find?_none _ _ hF]))
          rw [hConsEq]; simp_rw [hSlotEval]; let fin := fun ck => p.tag.finishPure false P (resOf ck)
          refine hTargetBirth wSt hSt p bk drKey r (fun ck => (fin ck).2) hR hBorn hLenEq hTkNone hSafe
            (fun ck => by have h := slotBase_authM5RecvTag_finishPure_caches P p.tag (resOf ck); cases bk <;> (dsimp only [fin, bKeyCacheFind, resOf, consBKeyCache] at h ⊢; (first | rw [h.1] | rw [h.2]); simp))
            (fun x => f1 ((fin x.1).1, mkW (fin x.1).2 wSt.nonB2RootKeys x.2))
            (fun x => f2 ((fin []).1, mkS (fin []).2 wSt.nonB2RootKeys (bk :: bornL) (some bk) x.1 x.2.1 (forgedOf wSt.extra || x.2.2)))
            fun ck e' ms?' mkc' fS hBE hFE hNF hEI => by
              dsimp only [fin]; rw [hResp ck, hEr ck, ← hBE]
              exact hContR _ _ _ (hRelFin (resOf ck) wSt.nonB2RootKeys e' (some bk) ms?' mkc' fS (fun s0 d0 => by rw [hBE]; exact (hB12Cons (r, ck)).1 s0 d0) (fun r0 d0 hc => by rw [hBE]; exact (hB12Cons (r, ck)).2 r0 d0 hc) hFE hNF hEI)
        · have hTkNe : hSt.targetKey? ≠ some bk := fun h => by have hC := (hTkBounds _ _ _ _ _ hR.extra_inv bk h).1; rw [hBorn] at hC; cases hC
          simp only [beq_false_of_ne hLenEq, Bool.false_eq_true, ↓reduceIte]
          rw [hEvalEraseNe hTkNe, hEvalNone]; simp only [map_bind, map_pure, bind_assoc, pure_bind]
          refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun r _ => OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ck _ => ?_
          let res : AuthM5RecvScheduleRes S := (none, roCache', (consBKeyCache wSt.mst bk (r, ck)).1, (consBKeyCache wSt.mst bk (r, ck)).2, mkc0)
          let fin := p.tag.finishPure false P res
          rw [hResErase, authM5RecvTag_finishPure_erase]; dsimp only [Prod.map, id]
          refine hNonTarget wSt hSt p bk drKey ck fin.2 hR hTkNe (fun _ => hLenEq)
            (fun bk0 hTk0 => by
              have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag res
              have hNeB : bk ≠ bk0 := fun h => hTkNe (h ▸ hTk0)
              cases bk <;> cases bk0 <;> (dsimp only [fin, bKeyCacheFind, res, consBKeyCache] at hFC ⊢; simp only [hFC.1, hFC.2])
              · simp only [List.find?_cons, beq_false_of_ne (fun h => hNeB (congrArg Sum.inl h))]
              · simp only [List.find?_cons, beq_false_of_ne (fun h => hNeB (congrArg Sum.inr h))])
            (fun e' => f1 (fin.1, mkW fin.2 wSt.nonB2RootKeys e'))
            (f2 (fin.1, mkS (er fin.2) wSt.nonB2RootKeys (bk :: bornL) hSt.targetKey? hSt.targetMkSeed? hSt.targetMkCache (forgedOf wSt.extra || false)))
            fun e' hBE hFE hNF hEI => by
              have hBE' : bornListOf e' = bk :: bornL := by simpa only [bornL, hBorn, Bool.false_eq_true, ↓reduceIte] using hBE
              rw [← hBE']
              exact hContR _ _ _ (hRelFin res wSt.nonB2RootKeys e' hSt.targetKey? hSt.targetMkSeed? hSt.targetMkCache false
                (fun s0 d0 => by rw [hBE']; exact (hB12Cons (r, ck)).1 s0 d0) (fun r0 d0 hc => by rw [hBE']; exact (hB12Cons (r, ck)).2 r0 d0 hc) (by simp [hFE]) hNF hEI)
      · obtain ⟨⟨r0, ck0⟩, hFind0⟩ := Option.isSome_iff_exists.mp (hBorn ▸ hFindIsSome)
        have hEvalSome : evalBKeyCache P wSt.mst bk = pure ((r0, ck0), rrc0, irc0) := by
          cases bk with
          | inl k1 => rcases Option.map_eq_some_iff.mp hFind0 with ⟨⟨_, _⟩, hF, hV⟩; cases hV; simp only [evalBKeyCache, evalIdealRootCache, hF, pure_bind]; rfl
          | inr k2 => rcases Option.map_eq_some_iff.mp hFind0 with ⟨⟨_, _⟩, hF, hV⟩; cases hV; simp only [evalBKeyCache, evalRootKdfOrRo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hF, pure_bind]; rfl
        let res0 : AuthM5RecvScheduleRes S := (none, roCache', rrc0, irc0, mkc0)
        have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag res0; dsimp only [res0] at hFC
        have hFindSame : ∀ bk0, bKeyCacheFind (p.tag.finishPure false P res0).2 bk0 = bKeyCacheFind wSt.mst bk0 :=
          fun bk0 => by cases bk0 <;> (dsimp only [bKeyCacheFind, res0]; first | rw [hFC.1] | rw [hFC.2])
        simp only [↓reduceIte]
        by_cases hIsTk : hSt.targetKey? = some bk
        · have hFin := authM5RecvTag_finishPure_erase P (some bk) p.tag res0
          simp only [hIsTk, beq_self_eq_true, ↓reduceIte, er, hEvalSome, bind_assoc, pure_bind]; simp_rw [hSlotEval]
          let fin0 := p.tag.finishPure false P res0
          let finE0 := (p.tag.mapHst (eraseTargetCkHyb (some bk))).finishPure false P
            (none, roCache', (eraseTargetCkM5 (some bk) wSt.mst).hyb.base.rootRoCache, (eraseTargetCkM5 (some bk) wSt.mst).idealRootCache, mkc0)
          refine hTargetHit wSt hSt p bk drKey r0 ck0 fin0.2 hR hBorn hIsTk hFind0 hFindSame
            (fun e' => f1 (fin0.1, mkW fin0.2 wSt.nonB2RootKeys e'))
            (fun x => f2 (finE0.1, mkS finE0.2 wSt.nonB2RootKeys bornL (some bk) hSt.targetMkSeed? x.1 (forgedOf wSt.extra || x.2)))
            fun e' mkc' fS hBE hFE hNF hEI => by
              dsimp only [fin0, finE0, bornL]
              rw [show (none, roCache', (eraseTargetCkM5 (some bk) wSt.mst).hyb.base.rootRoCache, (eraseTargetCkM5 (some bk) wSt.mst).idealRootCache, mkc0) = eraseTargetCkRes (some bk) res0 by cases bk <;> rfl, hFin, ← hBE]
              exact hContR _ _ _ (hRelFin res0 wSt.nonB2RootKeys e' (some bk) hSt.targetMkSeed? mkc' fS (fun s0 d0 => by rw [hBE]; exact hR.b1_inv s0 d0) (fun r0 d0 hc => by rw [hBE]; exact hR.b2_inv r0 d0 hc) hFE hNF hEI)
        · simp only [beq_false_of_ne hIsTk, Bool.false_eq_true, ↓reduceIte]
          rw [hEvalEraseNe hIsTk, hEvalSome]; simp only [map_pure, bind_assoc, pure_bind]
          let fin0 := p.tag.finishPure false P res0
          rw [hResErase, authM5RecvTag_finishPure_erase]; dsimp only [Prod.map, id]
          refine hNonTarget wSt hSt p bk drKey ck0 fin0.2 hR hIsTk (fun h => by rw [hBorn] at h; cases h)
            (fun bk0 _ => hFindSame bk0)
            (fun e' => f1 (fin0.1, mkW fin0.2 wSt.nonB2RootKeys e'))
            (f2 (fin0.1, mkS (er fin0.2) wSt.nonB2RootKeys bornL hSt.targetKey? hSt.targetMkSeed? hSt.targetMkCache (forgedOf wSt.extra || false)))
            fun e' hBE hFE hNF hEI => by
              have hBE' : bornListOf e' = bornL := by simpa only [bornL, hBorn, ↓reduceIte] using hBE
              rw [← hBE']
              exact hContR _ _ _ (hRelFin res0 wSt.nonB2RootKeys e' hSt.targetKey? hSt.targetMkSeed? hSt.targetMkCache false
                (fun s0 d0 => by rw [hBE']; exact hR.b1_inv s0 d0) (fun r0 d0 hc => by rw [hBE']; exact hR.b2_inv r0 d0 hc) (by simp [hFE]) hNF hEI)
    unfold evalAuthM5RecvSkel evalAuthM5SlotHaltRecvSchedule; dsimp only
    rw [hR.mst_eq, hR.nonB2_eq, hR.born_eq, hR.forged_eq, hBaseE.1, hBaseE.2, hBaseEq, hMkcE]
    cases p.matchedSess? with
    | some s =>
      dsimp only; cases p.sameEph
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simpa only [evalBKeyCache, bind_assoc, pure_bind, hR.mst_eq, hR.nonB2_eq, hR.born_eq, hR.forged_eq] using
          hBKeyBranch (.inl (s.sid, p.dhRatchet)) s.drKey rc0 (fun _ _ h => by cases h)
      · simp only [↓reduceIte]
        have hSame := fun opt => by
          have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag (opt, rc0, rrc0, irc0, mkc0)
          exact hFinishPlain opt rc0 rrc0 irc0 wSt.nonB2RootKeys hR.not_frozen hR.b1_inv hR.b2_inv
            (fun bk0 _ => by cases bk0 <;> (simp only [bKeyCacheFind, hFC.1, hFC.2]; rfl))
        cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
        | none => simp only [pure_bind, Bool.or_false]; exact hSame none
        | some _ => dsimp only; split_ifs <;> (simp only [pure_bind, Bool.or_false]; exact hSame _)
    | none =>
      dsimp only; simp only [bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨drKey, roCache'⟩ _ => ?_
      cases p.isUncorruptedHonestSender
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hKill : isTargetB2RootKey hSt.targetKey? drKey.rootKey
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hNeTk : hSt.targetKey? ≠ some (.inr (drKey.rootKey, p.dhRatchet)) := fun h => by rw [h] at hKill; simp [isTargetB2RootKey] at hKill
          rw [evalRootKdfOrRo_erase_ne P hSt.targetKey? drKey.rootKey p.dhRatchet hNeTk wSt.mst, bind_map_left, bind_assoc]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp hrkp => ?_
          obtain ⟨hNotFrz', hRrcInv, hCF⟩ := hNonKillRrc drKey.rootKey p.dhRatchet hKill rkp hrkp
          rcases rkp with ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only [Prod.map, id] at hRrcInv hCF ⊢
          have hCorr := fun opt => by
            have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag (opt, roCache', rootRoCache', irc0, mkc0)
            exact hFinishPlain opt roCache' rootRoCache' irc0 (drKey.rootKey :: wSt.nonB2RootKeys) hNotFrz' hR.b1_inv hRrcInv
              (fun bk0 hTk0 => hCF bk0 hTk0 _ hFC.1 hFC.2)
          cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp only [pure_bind, Bool.or_false]; exact hCorr none
          | some _ => dsimp only; cases P.aeadDec _ _ _ <;> (simp only [pure_bind, Bool.or_false]; exact hCorr _)
        · simp only [↓reduceIte, pure_bind]
          rcases (slotBase_isTargetB2RootKey_eq_true_iff _ _).mp hKill with ⟨dh0, hTk0⟩
          refine (OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp _ => ?_).trans (OracleComp.evalDist_bind_const ..)
          have hCall : ∀ opt, 𝒟[f1 ((p.tag.finishPure false P (opt, roCache', rkp.2, irc0, mkc0)).1,
                { mst := (p.tag.finishPure false P (opt, roCache', rkp.2, irc0, mkc0)).2, nonB2RootKeys := drKey.rootKey :: wSt.nonB2RootKeys, extra := wSt.extra })] =
              𝒟[f2 (.noneResp, hKillSt)] :=
            fun opt => hContF _ .noneResp _ hKillSt (hKillFreeze wSt hSt drKey.rootKey dh0 hR hTk0 _ (by simp)) rfl hR.forged_eq.symm
          cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp only [pure_bind]; exact hCall none
          | some _ => dsimp only; cases P.aeadDec _ _ _ <;> (simp only [pure_bind]; exact hCall _)
      · simp only [↓reduceIte]
        cases hInNonB2 : wSt.nonB2RootKeys.contains drKey.rootKey
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simpa only [evalBKeyCache, bind_assoc, pure_bind, hR.mst_eq, hR.nonB2_eq, hR.born_eq, hR.forged_eq] using
            hBKeyBranch (.inr (drKey.rootKey, p.dhRatchet)) drKey roCache' (fun _ _ h => by injection h with h'; exact (Prod.mk.inj h').1 ▸ hInNonB2)
        · simp only [↓reduceIte]
          have hNeTk : hSt.targetKey? ≠ some (.inr (drKey.rootKey, p.dhRatchet)) := fun hTk =>
            hR.not_frozen (hKillFreeze wSt hSt drKey.rootKey p.dhRatchet hR hTk wSt.nonB2RootKeys hInNonB2)
          rw [evalRootKdfOrRo_erase_ne P hSt.targetKey? drKey.rootKey p.dhRatchet hNeTk wSt.mst, bind_map_left, bind_assoc]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp hrkp => ?_
          rcases rkp with ⟨⟨rk1, ck1_0⟩, rrc'⟩; dsimp only [Prod.map, id]; simp only [pure_bind, Bool.or_false]
          have hFC := slotBase_authM5RecvTag_finishPure_caches P p.tag (none, roCache', rrc', irc0, mkc0)
          exact hFinishPlain none roCache' rrc' irc0 wSt.nonB2RootKeys hR.not_frozen hR.b1_inv
            (fun r0 d0 hc => by
              have hNeRk : drKey.rootKey ≠ r0 := fun h => by rw [h, hc] at hInNonB2; cases hInNonB2
              rw [evalRootKdfOrRo_true_find?_ne P rrc0 drKey.rootKey p.dhRatchet r0 d0 (fun h => hNeRk (congrArg Prod.fst h)) ((rk1, ck1_0), rrc') hrkp]; exact hR.b2_inv r0 d0 hc)
            (fun bk0 hTk0 => by
              cases bk0 with
              | inl _ => simp only [bKeyCacheFind, hFC.1]; rfl
              | inr k2 =>
                rcases k2 with ⟨r0, d0⟩
                have hNeRk : drKey.rootKey ≠ r0 := fun h => by subst h; exact hR.not_frozen (hKillFreeze wSt hSt drKey.rootKey d0 hR hTk0 wSt.nonB2RootKeys hInNonB2)
                simp only [bKeyCacheFind, hFC.2]
                rw [evalRootKdfOrRo_true_find?_ne P rrc0 drKey.rootKey p.dhRatchet r0 d0 (fun h => hNeRk (congrArg Prod.fst h)) ((rk1, ck1_0), rrc') hrkp])
  unfold authM5WrapStep authM5SlotHaltStep
  simp only [hR.not_halted, Bool.false_eq_true, ↓reduceIte]
  cases gq with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split
    · simp only [pure_bind]; exact hContR .noneResp wSt hSt hR
    · exact slotHalt_send_bisim P (WrapSlotRel bornListOf forgedOf frozenW ExtraInv) wSt hSt hR
        hR.mst_eq hR.nonB2_eq f1 f2 hContR
        (fun resp m nb rk0 dh0 hTk0 hMem => hContF resp .noneResp _ { hSt with halted := true }
          (hKillFreeze wSt hSt rk0 dh0 hR hTk0 nb hMem) rfl hR.forged_eq.symm)
        (fun rk0 dh0 rkp hNotRk hrkp m hIrc hRrc => by
          obtain ⟨hNF, hB2, hCF⟩ := hNonKillRrc rk0 dh0 hNotRk rkp hrkp
          exact
            { hR with
              mst_eq := rfl, nonB2_eq := rfl, not_halted := rfl, not_frozen := hNF,
              b1_inv := fun s0 d0 => by rw [hIrc]; exact hR.b1_inv s0 d0,
              b2_inv := fun r0 d0 hc => by rw [hRrc]; exact hB2 r0 d0 hc,
              extra_inv := hInvCachePres _ _ _ _ _ _ (fun bk hTk => hCF bk hTk m hIrc hRrc) hR.extra_inv })
        hSameCache _ u bundle m0 m1
  | recvOPK k j o msg =>
    dsimp only
    rw [show prepareAuthM5RecvOPKPure false P k j o msg hSt.mst =
      (prepareAuthM5RecvOPKPure false P k j o msg wSt.mst).map
        (fun p => { p with hstDec := eraseTargetCkHyb hSt.targetKey? p.hstDec, tag := p.tag.mapHst (eraseTargetCkHyb hSt.targetKey?) }) from
      hR.mst_eq ▸ prepareAuthM5RecvOPKPure_erase P hSt.targetKey? k j o msg wSt.mst]
    cases hp : prepareAuthM5RecvOPKPure false P k j o msg wSt.mst with
    | none => simp only [Option.map_none, pure_bind]; exact hContR .noneResp wSt hSt hR
    | some p =>
      simp only [Option.map_some]
      have hSp := prepareAuthM5RecvOPKPure_spec false P k j o msg wSt.mst hp
      exact hRecvHelper p ((congrArg AuthHybridState.base hSp.hst).trans hSp.base)
  | recvNoOPK k j l msg =>
    dsimp only
    rw [show prepareAuthM5RecvNoOPKPure false P k j l msg hSt.mst =
      (prepareAuthM5RecvNoOPKPure false P k j l msg wSt.mst).map
        (fun p => { p with hstDec := eraseTargetCkHyb hSt.targetKey? p.hstDec, tag := p.tag.mapHst (eraseTargetCkHyb hSt.targetKey?) }) from
      hR.mst_eq ▸ prepareAuthM5RecvNoOPKPure_erase P hSt.targetKey? k j l msg wSt.mst]
    cases hp : prepareAuthM5RecvNoOPKPure false P k j l msg wSt.mst with
    | none => simp only [Option.map_none, pure_bind]; exact hContR .noneResp wSt hSt hR
    | some p =>
      simp only [Option.map_some]
      have hSp := prepareAuthM5RecvNoOPKPure_spec false P k j l msg wSt.mst hp
      exact hRecvHelper p ((congrArg AuthHybridState.base hSp.hst).trans hSp.base)
  | roRootQuery rk dh =>
    dsimp only
    cases hKill : isTargetB2RootKey hSt.targetKey? rk
    · simp only [Bool.false_eq_true, ↓reduceIte, authM5Step_g4_roRoot_eq, bind_assoc, pure_bind]
      have hNeTk : hSt.targetKey? ≠ some (.inr (rk, dh)) := fun hEq => by rw [hEq] at hKill; simp [isTargetB2RootKey] at hKill
      rw [hR.mst_eq, evalRootKdfOrRo_erase_ne P hSt.targetKey? rk dh hNeTk wSt.mst, bind_map_left]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun rkp hrkp => ?_
      obtain ⟨hNotFrz', hRrcInv, hCF⟩ := hNonKillRrc rk dh hKill rkp hrkp
      rcases rkp with ⟨⟨_, _⟩, _⟩; dsimp only [Prod.map, id] at hRrcInv hCF ⊢
      exact hContR _ _ _ { hR with
        mst_eq := by cases hSt.targetKey? with | none => rfl | some bk0 => cases bk0 <;> rfl
        nonB2_eq := by rw [hR.nonB2_eq], not_halted := rfl, not_frozen := hNotFrz', b2_inv := hRrcInv,
        extra_inv := hInvCachePres _ _ _ _ _ _ (fun bk hTk => hCF bk hTk _ rfl rfl) hR.extra_inv }
    · simp only [↓reduceIte, pure_bind, bind_assoc]
      rcases (slotBase_isTargetB2RootKey_eq_true_iff _ _).mp hKill with ⟨dh0, hTk0⟩
      refine (OracleComp.evalDist_bind_congr_of_support _ _ _ fun x _ =>
        hContF x.1 .noneResp { wSt with mst := x.2, nonB2RootKeys := rk :: wSt.nonB2RootKeys }
          { hSt with halted := true } (hKillFreeze wSt hSt rk dh0 hR hTk0 _ (by simp)) rfl hR.forged_eq.symm).trans
        (OracleComp.evalDist_bind_const ..)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    have hOthStep : ∀ (q0 : AuthQuery S),
        (¬ isAuthSendQuery (.inr q0) ∧ ¬ isAuthRecvQuery (.inr q0) ∧ ∀ rk dh, q0 ≠ .roRootQuery rk dh) →
        𝒟[(authM5Step .g4_fn false S P q0 wSt.mst >>= fun (resp, mst') => pure (resp, { wSt with mst := mst' })) >>= f1] =
        𝒟[(authM5Step .g4_fn false S P q0 hSt.mst >>= fun (resp, mst') => pure (resp, { hSt with mst := mst', halted := false })) >>= f2] := by
      intro q0 hOth
      rw [hR.mst_eq, authM5Step_other_erase P hSt.targetKey? q0 wSt.mst hOth, bind_map_left, bind_assoc, bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx => ?_
      simp only [pure_bind]; dsimp only [Prod.map]
      obtain ⟨hIrc, hRrc⟩ := authM5Step_other_preserves_caches P q0 wSt.mst hOth x hx
      simpa only [hR.nonB2_eq, id_eq, er] using hContR x.1 _ _ (hSameCache x.2 hIrc hRrc)
    exact hOthStep _ ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery], fun _ _ h => by cases h⟩

/-- Exact equivalence between unhalted `runAuthM5SlotTrack` and halt-on-kill `runAuthM5SlotHalt`
    under `realCkSeedDist P`. -/
theorem evalDist_slotTrack_eq_slotHalt_real (S : Setup) (P : Primitives)
    (A : AuthAdversary S) (cSlot : Nat) :
    𝒟[runAuthM5SlotTrack S P A cSlot] =
      𝒟[runAuthM5SlotHalt (.sampleMkSeed (realCkSeedDist P)) S P A cSlot] := by
  let isBadTk : List Bytes → Option (BKey S) → Prop := fun nb tk? =>
    match tk? with | some (.inr (rk, _)) => nb.contains rk = true | _ => False
  let frozenT : List Bytes → SlotTrackExtra S → Prop := fun nb e =>
    cSlot < e.bornKeys.length ∧ isBadTk nb e.targetKey?
  let ExtraInvT : AuthM5State S → SlotTrackExtra S → Option (BKey S) → Option Bytes →
      List (List.Vector UInt8 32 × MessageKeys) → Prop := fun mst e tk? ms? _ =>
    tk? = e.targetKey? ∧ (tk? = none → e.bornKeys.length ≤ cSlot) ∧
    (∀ bk, tk? = some bk → e.bornKeys.contains bk = true ∧ cSlot < e.bornKeys.length) ∧
    (∀ bk, tk? = some bk → ∃ r ck, bKeyCacheFind mst bk = some (r, ck) ∧ ms? = some (P.chainKdfSeed ck))
  have hBadElim : ∀ {nb tk?}, isBadTk nb tk? → ∃ rk dh, tk? = some (.inr (rk, dh)) ∧ nb.contains rk = true := by
    intro nb tk? h; cases tk? with | none => cases h | some bk => cases bk with | inl _ => cases h | inr p => exact ⟨p.1, p.2, rfl, h⟩
  have hEvalAead : ∀ (dk : DRKey) (ck : Bytes) (p : PreparedAuthM5Recv S) (mkc : List (List.Vector UInt8 32 × MessageKeys)),
      (match P.spqrInitRecv dk.pqrKey p.msg.pqRatchetMsg with
        | none => pure (false, mkc)
        | some (_, spqrSalt?) => pure ((P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck) spqrSalt?) p.ad p.msg.aeadCt).isSome, mkc)) =
        (pure (aeadForgeReal P dk ck p, mkc) : ProbComp _) := fun dk ck p _ => by
    unfold aeadForgeReal; cases P.spqrInitRecv dk.pqrKey p.msg.pqRatchetMsg <;> rfl
  refine evalDist_wrap_eq_slotHalt P (.sampleMkSeed (realCkSeedDist P)) cSlot
    (onBKeySlotTrack P cSlot) {} (fun e => e.bornKeys) (fun e => e.forgedSlot) frozenT
    (fun gq wSt hF => authM5WrapStep_frozen P (onBKeySlotTrack P cSlot) frozenT (fun e => e.forgedSlot)
      (fun _ _ e hM ⟨hL, hT⟩ => ⟨hL, by obtain ⟨rk, dh, hEq, hC⟩ := hBadElim hT; rw [hEq]; exact hM rk hC⟩)
      (fun nb e p bk dk ck ⟨hL, hT⟩ hSafe e' he' => by
        simp only [onBKeySlotTrack, support_pure, Set.mem_singleton_iff] at he'; subst he'
        obtain ⟨rk, dh, hTk, hC⟩ := hBadElim hT
        have hLenNe : (e.bornKeys.length == cSlot) = false := beq_false_of_ne (Nat.ne_of_gt hL)
        have hNeBk : bk ≠ .inr (rk, dh) := fun h => by have := hSafe rk dh h; rw [hC] at this; cases this
        cases e.bornKeys.contains bk <;>
          exact ⟨⟨by simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega,
              by simp only [isBadTk, hLenNe, hTk, hC, Bool.false_eq_true, ↓reduceIte]⟩,
            by simp [hLenNe, hTk, beq_false_of_ne hNeBk.symm]⟩)
      gq wSt hF)
    ExtraInvT
    (fun _ => ⟨rfl, rfl, (fun ⟨hL, _⟩ => by simp at hL),
      ⟨rfl, (fun _ => Nat.zero_le _), (fun _ h => by cases h), (fun _ h => by cases h)⟩⟩)
    (fun _ _ _ _ _ ⟨_, _, hSL, _⟩ => hSL)
    (fun wSt hSt rk dh hR hTk nb' hC => ⟨(hR.extra_inv.2.2.1 _ hTk).2, by dsimp only [isBadTk]; rw [← hR.extra_inv.1, hTk]; exact hC⟩)
    (fun wSt hSt rk hR hNotRk ⟨hL, hM⟩ => by
      obtain ⟨rk0, dh0, hTk, hC⟩ := hBadElim hM; rw [← hR.extra_inv.1] at hTk
      rw [hTk] at hNotRk; simp only [isTargetB2RootKey, beq_eq_false_iff_ne] at hNotRk
      simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hC
      exact hC.elim hNotRk fun hOld => hR.not_frozen ⟨hL, by dsimp only [isBadTk]; rw [← hR.extra_inv.1, hTk]; exact hOld⟩)
    (fun _ _ _ _ _ _ hCF ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun bk hTk => by rw [hCF bk hTk]; exact h4 bk hTk⟩)
    (fun wSt hSt p bk dk r mstOfCk hR hBorn hLen hTkNone hSafe hFindNew f1 f2 hCont => by
      simp only [sampleSlotBirthMkSeed, realCkSeedDist, evalSlotTargetForged, onBKeySlotTrack, hBorn,
        beq_iff_eq.mpr hLen, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Option.getD_some, bind_assoc, pure_bind]
      refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ck _ => ?_
      rw [hEvalAead, pure_bind]
      exact hCont ck _ (some (P.chainKdfSeed ck)) hSt.targetMkCache (aeadForgeReal P dk ck p) rfl rfl
        (fun ⟨_, hM⟩ => by obtain ⟨rk, dh, hEq, hC⟩ := hBadElim hM; have := hSafe rk dh (Option.some.inj hEq); rw [hC] at this; cases this)
        ⟨rfl, (fun h => by cases h), (fun _ h => by injection h with h'; subst h'; exact ⟨by simp, by simp [hLen]⟩),
          (fun _ h => by injection h with h'; subst h'; exact ⟨r, ck, hFindNew ck, rfl⟩)⟩)
    (fun wSt hSt p bk dk ck mst' hR hTkNe hLenNe hCF f1 f2 hCont => by
      obtain ⟨hTkEq, hNL, hSL, hSeed⟩ := hR.extra_inv
      have hBeqF : (wSt.extra.targetKey? == some bk) = false := by rw [← hTkEq]; exact beq_false_of_ne hTkNe
      simp only [onBKeySlotTrack, pure_bind]
      cases hB : wSt.extra.bornKeys.contains bk
      · have hLNe := hLenNe hB
        simp only [Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hLNe, hBeqF, Bool.or_false]
        exact hCont _ (by rw [hB]; rfl) rfl
          (fun ⟨_, hM⟩ => by obtain ⟨rk, dh, hTk, hC⟩ := hBadElim hM; exact hR.not_frozen ⟨(hSL _ (hTkEq.trans hTk)).2, by dsimp only [isBadTk]; rw [hTk]; exact hC⟩)
          ⟨hTkEq, (fun hN => by have := hNL hN; simp; omega),
            (fun bk0 hS => by obtain ⟨hc, hlt⟩ := hSL bk0 hS; exact ⟨by simp only [List.contains_cons, hc, Bool.or_true], by simp only [List.length_cons]; omega⟩),
            (fun bk0 hS => by rw [hCF bk0 hS]; exact hSeed bk0 hS)⟩
      · simp only [↓reduceIte, hBeqF, Bool.false_eq_true, Bool.or_false]
        exact hCont _ (by rw [hB]; rfl) rfl hR.not_frozen ⟨hTkEq, hNL, hSL, fun bk0 hS => by rw [hCF bk0 hS]; exact hSeed bk0 hS⟩)
    (fun wSt hSt p bk dk r0 ck0 mst' hR hBorn hIsTk hFind0 hCF f1 f2 hCont => by
      obtain ⟨hTkEq, hNL, hSL, hSeed⟩ := hR.extra_inv
      obtain ⟨r1, ck1, hF1, hMs1⟩ := hSeed bk hIsTk
      rw [hFind0] at hF1; injection hF1 with hP; have hCkEq : ck1 = ck0 := (Prod.mk.inj hP).2.symm; subst hCkEq
      have hBeqT : (wSt.extra.targetKey? == some bk) = true := by rw [← hTkEq, hIsTk]; exact beq_self_eq_true _
      simp only [onBKeySlotTrack, hBorn, ↓reduceIte, hBeqT, evalSlotTargetForged, hMs1, Option.getD_some, pure_bind]
      rw [hEvalAead, pure_bind]
      exact hCont _ hSt.targetMkCache (aeadForgeReal P dk ck1 p) rfl rfl hR.not_frozen
        ⟨(by rw [← hTkEq, hIsTk]), (fun h => by cases h),
          (fun bk0 h => hSL bk0 (by rw [hIsTk]; exact h)),
          (fun bk0 h => by rw [hCF bk0]; exact hSeed bk0 (by rw [hIsTk]; exact h))⟩)
    A

/-! ## Section 7: Branching one-shot deferred sampling (`evalDist_slotEager_eq_slotHalt`) -/

/-- Pulling a target-slot `mkSeed` sample `D` to the front of `runAuthM5SlotHalt` preserves
    `evalDist` identically (shared by `ckRecv` real/ideal and `mkRecv` real). -/
theorem evalDist_slotEager_eq_slotHalt (D : ProbComp Bytes) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) (cSlot : Nat) :
    𝒟[D >>= fun ms => runAuthM5SlotHalt (.eagerMkSeed ms) S P A cSlot] =
      𝒟[runAuthM5SlotHalt (.sampleMkSeed D) S P A cSlot] := by
  unfold runAuthM5SlotHalt
  rw [OracleComp.evalDist_bind_bind_swap D ($ᵗ Bool)]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  let used : AuthM5SlotState S → Bool := fun sSt => sSt.targetKey?.isSome
  let Inv : AuthM5SlotState S → Prop := fun sSt =>
    (sSt.targetKey? = none → sSt.bornKeys.length ≤ cSlot) ∧
    (sSt.targetKey?.isSome = true → cSlot < sSt.bornKeys.length)
  have hNonRecv : ∀ (mode1 mode2 : SlotTargetMode) (gq : AuthQuery S) (sSt : AuthM5SlotState S),
      ¬ isAuthRecvQuery (.inr gq) →
      authM5SlotHaltStep mode1 S P cSlot gq sSt = authM5SlotHaltStep mode2 S P cSlot gq sSt ∧
      ∀ x ∈ support (authM5SlotHaltStep mode2 S P cSlot gq sSt),
        x.2.bornKeys = sSt.bornKeys ∧ x.2.targetKey? = sSt.targetKey? := by
    intro mode1 mode2 gq sSt hNR; unfold authM5SlotHaltStep
    by_cases hH : sSt.halted
    · exact ⟨by simp [hH], fun x hx => by simp only [hH, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨rfl, rfl⟩⟩
    · simp only [Bool.eq_false_iff.mpr hH, Bool.false_eq_true, ↓reduceIte]
      cases gq with
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hNR trivial)
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        refine ⟨rfl, fun x hx => ?_⟩
        dsimp only at hx; split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨rfl, rfl⟩
        rcases MonadAttach.mem_support_bind.mp hx with ⟨p?, _, hx⟩
        cases p? with
        | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨rfl, rfl⟩
        | some _ =>
          dsimp only at hx; split at hx
          · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨rfl, rfl⟩
          · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
      | roRootQuery _ _ =>
        refine ⟨rfl, fun x hx => ?_⟩
        dsimp only at hx; split at hx
        · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨rfl, rfl⟩
        · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
        exact ⟨rfl, fun x hx => by simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩⟩
  have hInvRecv : ∀ (mode : SlotTargetMode) (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S),
      Inv sSt → ∀ r ∈ support (evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p),
        match r with
        | none => True
        | some (_, _, born', tk', _, _, _) =>
          (tk' = none → born'.length ≤ cSlot) ∧ (tk'.isSome = true → cSlot < born'.length) ∧
          (sSt.targetKey?.isSome = true → tk'.isSome = true) := by
    intro mode sSt p ⟨hNone, hSome⟩
    let post (r : Option (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) × Option (BKey S) × Option Bytes ×
        List (List.Vector UInt8 32 × MessageKeys) × Bool)) : Prop :=
      match r with
      | none => True
      | some (_, _, born', tk', _, _, _) =>
        (tk' = none → born'.length ≤ cSlot) ∧ (tk'.isSome = true → cSlot < born'.length) ∧
        (sSt.targetKey?.isSome = true → tk'.isSome = true)
    have hBKey : ∀ bk dk rc, ∀ r' ∈ support (evalSlotHaltBKeyStep P mode cSlot sSt p bk dk rc), post r' := by
      intro bk dk rc r' h; unfold evalSlotHaltBKeyStep at h; dsimp only at h
      cases hB : sSt.bornKeys.contains bk <;> rw [hB] at h
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; by_cases hL : sSt.bornKeys.length = cSlot
        · simp only [beq_iff_eq.mpr hL, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at h
          rcases h with ⟨_, _, _, _, _, _, rfl⟩; exact ⟨fun h => (by cases h), fun _ => by simp; omega, fun _ => rfl⟩
        · simp only [beq_false_of_ne hL, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at h
          rcases h with ⟨_, _, rfl⟩; exact ⟨fun h => by have := hNone h; simp; omega, fun h => by have := hSome h; simp; omega, id⟩
      · simp only [↓reduceIte] at h
        split at h <;> (simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at h; rcases h with ⟨_, _, rfl⟩; exact ⟨hNone, hSome, id⟩)
    intro r hr; unfold evalAuthM5SlotHaltRecvSchedule at hr; dsimp only at hr
    cases hM : p.matchedSess? with
    | some s =>
      rw [hM] at hr; dsimp only at hr; cases hSE : p.sameEph <;> rw [hSE] at hr
      · simp only [Bool.false_eq_true, ↓reduceIte] at hr; exact hBKey _ _ _ r hr
      · simp only [↓reduceIte] at hr
        split at hr <;> try (split at hr)
        all_goals (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hNone, hSome, id⟩)
    | none =>
      rw [hM] at hr; dsimp only at hr; rcases MonadAttach.mem_support_bind.mp hr with ⟨dkp, _, hr⟩
      cases hU : p.isUncorruptedHonestSender <;> rw [hU] at hr
      · simp only [Bool.false_eq_true, ↓reduceIte] at hr
        split at hr; · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; trivial
        rcases MonadAttach.mem_support_bind.mp hr with ⟨_, _, hr⟩
        split at hr <;> try (split at hr)
        all_goals (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hNone, hSome, id⟩)
      · simp only [↓reduceIte] at hr; cases hC : sSt.nonB2RootKeys.contains dkp.1.rootKey <;> rw [hC] at hr
        · simp only [Bool.false_eq_true, ↓reduceIte] at hr; exact hBKey _ _ _ r hr
        · simp only [↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨_, _, rfl⟩; exact ⟨hNone, hSome, id⟩
  let wrapRecv (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S)
      (res? : Option (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) ×
        Option (BKey S) × Option Bytes × List (List.Vector UInt8 32 × MessageKeys) × Bool)) :
      ProbComp (AuthResponse × AuthM5SlotState S) :=
    match res? with
    | none => pure (.noneResp, { sSt with halted := true })
    | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
      let r := p.tag.finishPure false P schedRes
      pure (r.1, {
        mst := r.2, nonB2RootKeys := nonB2', bornKeys := born', targetKey? := tk',
        targetMkSeed? := ms', targetMkCache := mkc', halted := false, forgedSlot := sSt.forgedSlot || fS })
  have hMain := evalDist_defer_once_branch_m5 (QSpec := authSpec S) D used Inv
    (eager := fun ms q => StateT.mk (authM5SlotHaltStep (.eagerMkSeed ms) S P cSlot q))
    (lazy := fun q => StateT.mk (authM5SlotHaltStep (.sampleMkSeed D) S P cSlot q))
    (fun ms gq sSt hI hU => by
      simp only [StateT.run_mk]
      have hLenNe : (sSt.bornKeys.length == cSlot) = false := beq_false_of_ne (Nat.ne_of_gt (hI.2 hU))
      have hBKeyEq : ∀ p bk dk rc, evalSlotHaltBKeyStep P (.eagerMkSeed ms) cSlot sSt p bk dk rc =
          evalSlotHaltBKeyStep P (.sampleMkSeed D) cSlot sSt p bk dk rc := fun p bk dk rc => by
        unfold evalSlotHaltBKeyStep; dsimp only; simp only [hLenNe]
        cases sSt.bornKeys.contains bk <;> simp [evalSlotTargetForged]
      have hRecvDone : ∀ (p? : Option (PreparedAuthM5Recv S)),
          let runR (mode : SlotTargetMode) := match p? with
            | none => pure (AuthResponse.noneResp, sSt) | some p => evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p >>= wrapRecv sSt p
          runR (.eagerMkSeed ms) = runR (.sampleMkSeed D) ∧
          ∀ x ∈ support (runR (.sampleMkSeed D)), Inv x.2 ∧ used x.2 = true := by
        intro p?; cases p? with
        | none => exact ⟨rfl, fun x hx => by simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩⟩
        | some p =>
          have hEq : evalAuthM5SlotHaltRecvSchedule P (.eagerMkSeed ms) cSlot sSt p =
              evalAuthM5SlotHaltRecvSchedule P (.sampleMkSeed D) cSlot sSt p := by
            unfold evalAuthM5SlotHaltRecvSchedule; dsimp only
            cases p.matchedSess? with
            | some s => dsimp only; cases p.sameEph <;> [exact hBKeyEq p _ _ _; rfl]
            | none =>
              dsimp only; refine bind_congr fun dkp => ?_
              cases p.isUncorruptedHonestSender <;> [rfl; simp only [↓reduceIte]]
              cases sSt.nonB2RootKeys.contains dkp.1.rootKey <;> [exact hBKeyEq p _ _ _; rfl]
          refine ⟨by dsimp only; rw [hEq], fun x hx => ?_⟩
          dsimp only at hx; rcases MonadAttach.mem_support_bind.mp hx with ⟨r?, hr?, hx⟩
          have hIR := hInvRecv (.sampleMkSeed D) sSt p hI r? hr?
          cases r? with
          | none => simp only [wrapRecv, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩
          | some _ => simp only [wrapRecv, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨⟨hIR.1, hIR.2.1⟩, hIR.2.2 hU⟩
      by_cases hNR : isAuthRecvQuery (.inr gq)
      · unfold authM5SlotHaltStep
        by_cases hH : sSt.halted
        · exact ⟨by simp [hH], fun x hx => by simp only [hH, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hI, hU⟩⟩
        · simp only [Bool.eq_false_iff.mpr hH, Bool.false_eq_true, ↓reduceIte]
          cases gq with
          | recvOPK k j o msg => exact hRecvDone (prepareAuthM5RecvOPKPure false P k j o msg sSt.mst)
          | recvNoOPK k j l msg => exact hRecvDone (prepareAuthM5RecvNoOPKPure false P k j l msg sSt.mst)
          | _ => simp [isAuthRecvQuery] at hNR
      · obtain ⟨hEq, hSupp⟩ := hNonRecv (.eagerMkSeed ms) (.sampleMkSeed D) gq sSt hNR
        exact ⟨hEq, fun x hx => by obtain ⟨hb, htk⟩ := hSupp x hx; exact ⟨⟨by rw [hb, htk]; exact hI.1, by rw [hb, htk]; exact hI.2⟩, by dsimp only [used]; rw [htk]; exact hU⟩⟩)
    (fun gq sSt hI hU f g hF hT => by
      simp only [StateT.run_mk]
      have hTkNone : sSt.targetKey? = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hU)
      by_cases hNR : isAuthRecvQuery (.inr gq)
      · by_cases hH : sSt.halted
        · simp only [authM5SlotHaltStep, hH, ↓reduceIte, pure_bind]; exact hF _ hI hU
        · have hRecvUnused : ∀ (p : PreparedAuthM5Recv S),
              𝒟[D >>= fun ms => (evalAuthM5SlotHaltRecvSchedule P (.eagerMkSeed ms) cSlot sSt p >>= wrapRecv sSt p) >>= f ms] =
              𝒟[(evalAuthM5SlotHaltRecvSchedule P (.sampleMkSeed D) cSlot sSt p >>= wrapRecv sSt p) >>= g] := by
            intro p
            have hStepF : ∀ opt rc' rrc' irc' nb',
                let r := p.tag.finishPure false P (opt, rc', rrc', irc', sSt.mst.mkSaltCache)
                let st' : AuthM5SlotState S := { sSt with mst := r.2, nonB2RootKeys := nb', targetKey? := none, halted := false, forgedSlot := sSt.forgedSlot || false }
                𝒟[D >>= fun ms => f ms (r.1, st')] = 𝒟[g (r.1, st')] :=
              fun _ _ _ _ _ => hF _ ⟨fun _ => hI.1 hTkNone, fun h => by cases h⟩ rfl
            have hBKeyUnused : ∀ bk dk rc,
                𝒟[D >>= fun ms => (evalSlotHaltBKeyStep P (.eagerMkSeed ms) cSlot sSt p bk dk rc >>= wrapRecv sSt p) >>= f ms] =
                𝒟[(evalSlotHaltBKeyStep P (.sampleMkSeed D) cSlot sSt p bk dk rc >>= wrapRecv sSt p) >>= g] := fun bk dk rc => by
              unfold evalSlotHaltBKeyStep; dsimp only [wrapRecv]; simp only [hTkNone]
              cases sSt.bornKeys.contains bk
              · simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hL : sSt.bornKeys.length = cSlot
                · simp only [beq_iff_eq.mpr hL, ↓reduceIte, sampleSlotBirthMkSeed, bind_assoc, pure_bind]
                  rw [OracleComp.evalDist_bind_bind_swap D sampleBytes32]
                  refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun r _ =>
                    OracleComp.evalDist_bind_congr_of_support D _ _ fun ms _ => ?_
                  simp only [evalSlotTargetForged, Option.getD_some]
                  cases P.spqrInitRecv dk.pqrKey p.msg.pqRatchetMsg <;>
                    (simp only [pure_bind]; exact hT ms _ ⟨fun h => (by cases h), fun _ => by simp; omega⟩ rfl)
                · simp only [beq_false_of_ne hL, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
                  rw [OracleComp.evalDist_bind_bind_swap D]
                  exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => hF _ ⟨fun _ => by have := hI.1 hTkNone; simp; omega, fun h => by cases h⟩ rfl
              · simp only [↓reduceIte, show ((none : Option (BKey S)) == some bk) = false from rfl, Bool.false_eq_true, bind_assoc, pure_bind]
                rw [OracleComp.evalDist_bind_bind_swap D]
                exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => hStepF _ _ _ _ _
            unfold evalAuthM5SlotHaltRecvSchedule; dsimp only
            cases p.matchedSess? with
            | some s =>
              dsimp only; cases p.sameEph
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hBKeyUnused _ _ _
              · simp only [↓reduceIte, hTkNone, wrapRecv, bind_assoc]
                split <;> try split
                all_goals (simp only [pure_bind]; exact hStepF _ _ _ _ _)
            | none =>
              dsimp only; simp only [bind_assoc]; rw [OracleComp.evalDist_bind_bind_swap D]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨drKey, roCache'⟩ _ => ?_
              cases p.isUncorruptedHonestSender
              · simp only [Bool.false_eq_true, ↓reduceIte, hTkNone, isTargetB2RootKey, wrapRecv, bind_assoc]
                rw [OracleComp.evalDist_bind_bind_swap D]
                refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => ?_
                split <;> try split
                all_goals (simp only [pure_bind]; exact hStepF _ _ _ _ _)
              · simp only [↓reduceIte, hTkNone]
                cases sSt.nonB2RootKeys.contains drKey.rootKey
                · simp only [Bool.false_eq_true, ↓reduceIte]; simpa only [bind_assoc] using hBKeyUnused _ _ _
                · simp only [↓reduceIte, wrapRecv, bind_assoc, pure_bind]; rw [OracleComp.evalDist_bind_bind_swap D]
                  exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => hStepF _ _ _ _ _
          unfold authM5SlotHaltStep; simp only [Bool.eq_false_iff.mpr hH, Bool.false_eq_true, ↓reduceIte]
          cases gq with
          | recvOPK k j o msg => dsimp only; cases prepareAuthM5RecvOPKPure false P k j o msg sSt.mst with | none => simp only [pure_bind]; exact hF _ hI hU | some p => exact hRecvUnused p
          | recvNoOPK k j l msg => dsimp only; cases prepareAuthM5RecvNoOPKPure false P k j l msg sSt.mst with | none => simp only [pure_bind]; exact hF _ hI hU | some p => exact hRecvUnused p
          | _ => simp [isAuthRecvQuery] at hNR
      · have hEqAll : ∀ c, authM5SlotHaltStep (.eagerMkSeed c) S P cSlot gq sSt = authM5SlotHaltStep (.sampleMkSeed D) S P cSlot gq sSt :=
          fun c => (hNonRecv (.eagerMkSeed c) (.sampleMkSeed D) gq sSt hNR).1
        simp only [hEqAll]; rw [OracleComp.evalDist_bind_bind_swap D]
        exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx => by
          obtain ⟨hb, htk⟩ := (hNonRecv (.sampleMkSeed D) (.sampleMkSeed D) gq sSt hNR).2 x hx
          exact hF x ⟨by rw [hb, htk]; exact hI.1, by rw [hb, htk]; exact hI.2⟩ (by dsimp only [used]; rw [htk]; exact hU))
    A.run (fun x => pure x.2.forgedSlot)
  exact hMain.2 (AuthM5SlotState.empty S secb)
    ⟨fun _ => Nat.zero_le _, fun h => by simp [AuthM5SlotState.empty] at h⟩ rfl

end Proofs.SignalPqxdh.Security

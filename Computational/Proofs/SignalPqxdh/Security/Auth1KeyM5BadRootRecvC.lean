/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5BadRootRecvB -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5RootRo
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE

/-! # M5 Type-(b2) Bad-Root-Collision Bound (Part C: Single-Slot Coupling & Union Bound)

Couples `runAuthM5B2TraceStopCore true (some srcSlot) (pure rkStar)` against the
`rkStar`-independent execution `runAuthM5B2TraceCore true (some srcSlot) (pure rkZero)` via a
dead1/win2 state synchronisation invariant `AgreeOffSrcRk`, integrates over `rkStar ← sampleBytes32`,
and sums over `srcSlot ∈ Finset.range S.N_recv_tot` to export `prob_b2RootHitStopStrong_le`.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security

namespace Proofs.SignalPqxdh.Security

/-! ## Section 1: Probability helpers, `PhaseRel`, and `AgreeOffSrcRk` -/

private theorem evalDist_bind_true_eq_probExpect_c {α : Type}
    (mx : ProbComp α) (f : α → ProbComp Bool) :
    𝒟[mx >>= f] {true} = probExpect mx (fun a => 𝒟[f a] {true}) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  unfold probExpect
  rw [evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
        Measurable.of_discrete.aemeasurable]

private theorem evalDist_bind_true_le_of_support {α : Type}
    (mx : ProbComp α) (f g : α → ProbComp Bool)
    (h : ∀ a ∈ support mx, 𝒟[f a] {true} ≤ 𝒟[g a] {true}) :
    𝒟[mx >>= f] {true} ≤ 𝒟[mx >>= g] {true} := by
  rw [evalDist_bind_true_eq_probExpect_c, evalDist_bind_true_eq_probExpect_c]
  exact probExpect_mono_of_support mx _ _ h

private theorem evalDist_bind_true_eq_zero_of_support {α : Type}
    (mx : ProbComp α) (f : α → ProbComp Bool)
    (h : ∀ a ∈ support mx, 𝒟[f a] {true} = 0) :
    𝒟[mx >>= f] {true} = 0 := by
  refine le_antisymm ?_ zero_le
  rw [evalDist_bind_true_eq_probExpect_c]
  exact probExpect_const_le_of_support mx _ 0 (fun a ha => by rw [h a ha])

private theorem evalDist_bind_true_eq_one_of_support {α : Type}
    (mx : ProbComp α) (f : α → ProbComp Bool)
    (h : ∀ a ∈ support mx, 𝒟[f a] {true} = 1) :
    𝒟[mx >>= f] {true} = 1 := by
  refine le_antisymm MeasureTheory.prob_le_one ?_
  rw [evalDist_bind_true_eq_probExpect_c]
  calc (1 : ℝ≥0∞) = probExpect mx (fun _ => 1) := (probExpect_const mx 1).symm
    _ ≤ probExpect mx (fun a => 𝒟[f a] {true}) :=
        probExpect_mono_of_support mx _ _ (fun a ha => by rw [h a ha])

private theorem evalDist_bind_finset_union_le {α : Type} (mx : ProbComp α)
    (p : α → Bool) (q : ℕ → α → Bool) (N : ℕ)
    (hImp : ∀ x ∈ support mx, p x = true → ∃ i ∈ Finset.range N, q i x = true) :
    𝒟[mx >>= fun x => pure (p x)] {true} ≤
      ∑ i ∈ Finset.range N, 𝒟[mx >>= fun x => pure (q i x)] {true} := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_true_eq_probExpect_c]
  simp_rw [evalDist_bind_true_eq_probExpect_c]
  unfold probExpect
  rw [← MeasureTheory.lintegral_finsetSum _ (fun _ _ => Measurable.of_discrete)]
  exact probExpect_mono_of_support mx
    (fun x => 𝒟[(pure (p x) : ProbComp Bool)] {true})
    (fun x => ∑ i ∈ Finset.range N, 𝒟[(pure (q i x) : ProbComp Bool)] {true})
    (fun x hx => by
      cases hp : p x
      · simp
      · rcases hImp x hx hp with ⟨i, hiMem, hqi⟩
        have h1 : (1 : ℝ≥0∞) ≤ ∑ j ∈ Finset.range N,
            𝒟[(pure (q j x) : ProbComp Bool)] {true} := by
          calc (1 : ℝ≥0∞) = 𝒟[(pure (q i x) : ProbComp Bool)] {true} := by simp [hqi]
            _ ≤ _ := Finset.single_le_sum (f := fun j => 𝒟[(pure (q j x) : ProbComp Bool)] {true})
                (fun _ _ => zero_le) hiMem
        simpa using h1)

private theorem contains_eq_any_beq (L : List Bytes) (x : Bytes) :
    L.contains x = L.any (fun y => y == x) := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.contains_cons, List.any_cons, ih]
    cases h : (x == hd)
    · have hNe : hd ≠ x := fun hEq => by
        rw [beq_iff_eq.mpr hEq.symm] at h; cases h
      simp [beq_eq_false_iff_ne.mpr hNe]
    · simp [beq_iff_eq.mp h]

private abbrev PhaseRel (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (ro1 ro2 : List (Bytes × DRKey)) (srcs1 : List AuthM5B2SrcRec) : Prop :=
  (ro1 = ro2 ∧ ∀ r ∈ srcs1, r.srcSlot ≠ srcSlot) ∨
  (∃ (sr : AuthM5B2SrcRec) (dkBase : DRKey),
    sr.srcSlot = srcSlot ∧ sr.rkStar = rkStar ∧ dkBase.rootKey = rkStar ∧
    sr ∈ srcs1 ∧ (∀ r ∈ srcs1, r.srcSlot = srcSlot → r = sr) ∧
    (∀ s, s ≠ sr.secrets →
      ro1.find? (fun (inp, _) => inp == s) = ro2.find? (fun (inp, _) => inp == s)) ∧
    ro1.find? (fun (inp, _) => inp == sr.secrets) = some (sr.secrets, dkBase) ∧
    ro2.find? (fun (inp, _) => inp == sr.secrets) =
      some (sr.secrets, { dkBase with rootKey := rkZero }))

private structure AgreeOffSrcRk {S : Setup} (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (bs1 bs2 : AuthM5B2TraceState S) : Prop where
  latF  : bs1.b2SrcHitLatched.contains srcSlot = false
  rc    : bs1.recvCount = bs2.recvCount
  nb    : bs1.nonB2RootKeys = bs2.nonB2RootKeys
  advRo : bs1.tr.advRoLog = bs2.tr.advRoLog
  snd   : bs1.tr.sendRecs = bs2.tr.sendRecs
  rsp   : bs1.tr.respRecs = bs2.tr.respRecs
  latD  : bs1.tr.latchedDh1 = bs2.tr.latchedDh1
  irc   : bs1.tr.mst.idealRootCache = bs2.tr.mst.idealRootCache
  mkc   : bs1.tr.mst.mkSaltCache = bs2.tr.mst.mkSaltCache
  init  : bs1.tr.mst.hyb.initKemRecs = bs2.tr.mst.hyb.initKemRecs
  recv  : bs1.tr.mst.hyb.recvKemRecs = bs2.tr.mst.hyb.recvKemRecs
  idl   : bs1.tr.mst.hyb.idealSessions = bs2.tr.mst.hyb.idealSessions
  base  : bs2.tr.mst.hyb.base =
            { bs1.tr.mst.hyb.base with roCache := bs2.tr.mst.hyb.base.roCache }
  phase : PhaseRel srcSlot rkStar rkZero
            bs1.tr.mst.hyb.base.roCache bs2.tr.mst.hyb.base.roCache bs1.b2SrcRecs

private theorem agreeOffSrcRk_empty (S : Setup) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (secb : Bool) :
    AgreeOffSrcRk srcSlot rkStar rkZero (AuthM5B2TraceState.empty S secb)
      (AuthM5B2TraceState.empty S secb) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   Or.inl ⟨rfl, fun _ h => by cases h⟩⟩

private theorem roCache_find_cons_agree {ro1 ro2 : List (Bytes × DRKey)} {srSec secrets : Bytes}
    {dkBase dk : DRKey} {rkZero : Bytes}
    (hNe : secrets ≠ srSec)
    (hOff : ∀ s, s ≠ srSec →
      ro1.find? (fun (inp, _) => inp == s) = ro2.find? (fun (inp, _) => inp == s))
    (h1 : ro1.find? (fun (inp, _) => inp == srSec) = some (srSec, dkBase))
    (h2 : ro2.find? (fun (inp, _) => inp == srSec) =
      some (srSec, { dkBase with rootKey := rkZero })) :
    (∀ s, s ≠ srSec →
      ((secrets, dk) :: ro1).find? (fun (inp, _) => inp == s) =
      ((secrets, dk) :: ro2).find? (fun (inp, _) => inp == s)) ∧
    ((secrets, dk) :: ro1).find? (fun (inp, _) => inp == srSec) = some (srSec, dkBase) ∧
    ((secrets, dk) :: ro2).find? (fun (inp, _) => inp == srSec) =
      some (srSec, { dkBase with rootKey := rkZero }) := by
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · rw [List.find?_cons, List.find?_cons]; dsimp only
    cases (secrets == s)
    · exact hOff s hs
    · rfl
  · rw [List.find?_cons]; dsimp only; rw [beq_eq_false_iff_ne.mpr hNe]; exact h1
  · rw [List.find?_cons]; dsimp only; rw [beq_eq_false_iff_ne.mpr hNe]; exact h2

/-- Unified RO-cache coupling for all 3 non-B2 `evalHkdfOrRo` lookup sites
    (`.roQuery`, non-ideal send, and non-B2 receive). -/
private theorem evalHkdfOrRo_phaseRel_coupling (P : Primitives)
    {srcSlot : ℕ} {rkStar rkZero secrets : Bytes}
    {ro1 ro2 : List (Bytes × DRKey)} {srcs1 : List AuthM5B2SrcRec}
    (hPhase : PhaseRel srcSlot rkStar rkZero ro1 ro2 srcs1)
    (k1 k2 : DRKey × List (Bytes × DRKey) → ProbComp Bool)
    (hSync : ∀ dk ro1' ro2',
      (dk, ro1') ∈ support (evalHkdfOrRo true P ro1 secrets) →
      (dk, ro2') ∈ support (evalHkdfOrRo true P ro2 secrets) →
      PhaseRel srcSlot rkStar rkZero ro1' ro2' srcs1 →
      𝒟[k1 (dk, ro1')] {true} ≤ 𝒟[k2 (dk, ro2')] {true})
    (hHitSr : ∀ sr, sr.srcSlot = srcSlot → sr ∈ srcs1 → secrets = sr.secrets →
      ∀ dk ro1', (dk, ro1') ∈ support (evalHkdfOrRo true P ro1 secrets) →
        𝒟[k1 (dk, ro1')] {true} = 0) :
    𝒟[evalHkdfOrRo true P ro1 secrets >>= k1] {true} ≤
    𝒟[evalHkdfOrRo true P ro2 secrets >>= k2] {true} := by
  rcases hPhase with ⟨hRoEq, hNoSrc⟩ |
      ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩
  · rw [← hRoEq]
    exact evalDist_bind_true_le_of_support (evalHkdfOrRo true P ro1 secrets) _ _ (fun ⟨dk, rc'⟩ hp =>
      hSync dk rc' rc' hp (by rw [← hRoEq]; exact hp) (Or.inl ⟨rfl, hNoSrc⟩))
  · by_cases hHit : secrets = sr.secrets
    · rw [evalDist_bind_true_eq_zero_of_support _ _ (fun ⟨dk, rc'⟩ hp =>
        hHitSr sr hSrSlot hSrMem hHit dk rc' hp)]
      exact zero_le
    · unfold evalHkdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hFEq := hOff secrets hHit; rw [← hFEq]
      cases hOld : ro1.find? (fun (inp, _) => inp == secrets) with
      | some p0 =>
        simp only [pure_bind]
        exact hSync p0.2 ro1 ro2
          (by unfold evalHkdfOrRo; simp [hOld])
          (by unfold evalHkdfOrRo; simp [← hFEq, hOld])
          (Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩)
      | none =>
        simp only [bind_assoc, pure_bind]
        refine evalDist_bind_true_le_of_support sampleDRKey96 _ _ (fun dk hDk => ?_)
        rcases roCache_find_cons_agree (dk := dk) hHit hOff hF1 hF2 with ⟨hOff', hF1', hF2'⟩
        exact hSync dk ((secrets, dk) :: ro1) ((secrets, dk) :: ro2)
          (by unfold evalHkdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hOld]
              rw [MonadAttach.mem_support_bind]; exact ⟨dk, hDk, by simp⟩)
          (by unfold evalHkdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hFEq, hOld]
              rw [MonadAttach.mem_support_bind]; exact ⟨dk, hDk, by simp⟩)
          (Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff', hF1', hF2'⟩)

private theorem ite_step_le {α : Type} {c : Bool} {t1 e1 t2 e2 : ProbComp α}
    {c1 c2 : α → ProbComp Bool} {P1 P2 : α → Prop}
    (hS1 : ∀ x ∈ support (if c = true then t1 else e1), P1 x)
    (hS2 : ∀ y ∈ support (if c = true then t2 else e2), P2 y)
    (hT : c = true → (∀ x ∈ support t1, P1 x) → (∀ y ∈ support t2, P2 y) →
      𝒟[t1 >>= c1] {true} ≤ 𝒟[t2 >>= c2] {true})
    (hF : c = false → (∀ x ∈ support e1, P1 x) → (∀ y ∈ support e2, P2 y) →
      𝒟[e1 >>= c1] {true} ≤ 𝒟[e2 >>= c2] {true}) :
    𝒟[(if c = true then t1 else e1) >>= c1] {true} ≤
    𝒟[(if c = true then t2 else e2) >>= c2] {true} := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte] at hS1 hS2 ⊢; exact hF rfl hS1 hS2
  · simp only [↓reduceIte] at hS1 hS2 ⊢; exact hT rfl hS1 hS2

private theorem bind_step_le {α β : Type} (mx : ProbComp α) (f1 f2 : α → ProbComp β)
    (c1 c2 : β → ProbComp Bool) (P1 P2 : β → Prop)
    (hS1 : ∀ x ∈ support (mx >>= f1), P1 x) (hS2 : ∀ y ∈ support (mx >>= f2), P2 y)
    (h : ∀ a ∈ support mx,
      (∀ x ∈ support (f1 a), P1 x) → (∀ y ∈ support (f2 a), P2 y) →
      𝒟[f1 a >>= c1] {true} ≤ 𝒟[f2 a >>= c2] {true}) :
    𝒟[(mx >>= f1) >>= c1] {true} ≤ 𝒟[(mx >>= f2) >>= c2] {true} := by
  rw [bind_assoc, bind_assoc]
  exact evalDist_bind_true_le_of_support mx _ _ (fun a ha =>
    h a ha (fun x hx => hS1 x (by rw [MonadAttach.mem_support_bind]; exact ⟨a, ha, hx⟩))
           (fun y hy => hS2 y (by rw [MonadAttach.mem_support_bind]; exact ⟨a, ha, hy⟩)))

private theorem bind_zero_step {α β : Type} (mx : ProbComp α) (f1 : α → ProbComp β)
    (c1 : β → ProbComp Bool) (P1 : β → Prop)
    (hS1 : ∀ x ∈ support (mx >>= f1), P1 x)
    (h : ∀ a ∈ support mx, (∀ x ∈ support (f1 a), P1 x) → 𝒟[f1 a >>= c1] {true} = 0) :
    𝒟[(mx >>= f1) >>= c1] {true} = 0 := by
  rw [bind_assoc]
  exact evalDist_bind_true_eq_zero_of_support mx _ (fun a ha =>
    h a ha (fun x hx => hS1 x (by rw [MonadAttach.mem_support_bind]; exact ⟨a, ha, hx⟩)))

private theorem bind_step_le' {α β : Type} (mx : ProbComp α) (f1 f2 : α → ProbComp β)
    (g1 g2 : α → ProbComp Bool) (P1 P2 : β → Prop)
    (hS1 : ∀ x ∈ support (mx >>= f1), P1 x) (hS2 : ∀ y ∈ support (mx >>= f2), P2 y)
    (h : ∀ a ∈ support mx,
      (∀ x ∈ support (f1 a), P1 x) → (∀ y ∈ support (f2 a), P2 y) →
      𝒟[g1 a] {true} ≤ 𝒟[g2 a] {true}) :
    𝒟[mx >>= g1] {true} ≤ 𝒟[mx >>= g2] {true} :=
  evalDist_bind_true_le_of_support mx _ _ (fun a ha =>
    h a ha (fun x hx => hS1 x (by rw [MonadAttach.mem_support_bind]; exact ⟨a, ha, hx⟩))
           (fun y hy => hS2 y (by rw [MonadAttach.mem_support_bind]; exact ⟨a, ha, hy⟩)))

private theorem bind_zero_step' {α β : Type} (mx : ProbComp α) (f1 : α → ProbComp β)
    (g1 : α → ProbComp Bool) (P1 : β → Prop)
    (hS1 : ∀ x ∈ support (mx >>= f1), P1 x)
    (h : ∀ a ∈ support mx, (∀ x ∈ support (f1 a), P1 x) → 𝒟[g1 a] {true} = 0) :
    𝒟[mx >>= g1] {true} = 0 :=
  evalDist_bind_true_eq_zero_of_support mx _ (fun a ha =>
    h a ha (fun x hx => hS1 x (by rw [MonadAttach.mem_support_bind]; exact ⟨a, ha, hx⟩)))

private theorem evalHkdfOrRo_step_coupling' {β : Type} (P : Primitives)
    {srcSlot : ℕ} {rkStar rkZero secrets : Bytes}
    {ro1 ro2 : List (Bytes × DRKey)} {srcs1 : List AuthM5B2SrcRec}
    (hPh : PhaseRel srcSlot rkStar rkZero ro1 ro2 srcs1)
    (f1 f2 : DRKey × List (Bytes × DRKey) → ProbComp β)
    (g1 g2 : DRKey × List (Bytes × DRKey) → ProbComp Bool) (P1 P2 : β → Prop)
    (hS1 : ∀ x ∈ support (evalHkdfOrRo true P ro1 secrets >>= f1), P1 x)
    (hS2 : ∀ y ∈ support (evalHkdfOrRo true P ro2 secrets >>= f2), P2 y)
    (hAg : ∀ dk ro1' ro2',
      (∀ x ∈ support (f1 (dk, ro1')), P1 x) → (∀ y ∈ support (f2 (dk, ro2')), P2 y) →
      PhaseRel srcSlot rkStar rkZero ro1' ro2' srcs1 →
      𝒟[g1 (dk, ro1')] {true} ≤ 𝒟[g2 (dk, ro2')] {true})
    (hHit : ∀ sr, sr.srcSlot = srcSlot → sr ∈ srcs1 → secrets = sr.secrets →
      ∀ dk ro1', (∀ x ∈ support (f1 (dk, ro1')), P1 x) →
      𝒟[g1 (dk, ro1')] {true} = 0) :
    𝒟[evalHkdfOrRo true P ro1 secrets >>= g1] {true} ≤
    𝒟[evalHkdfOrRo true P ro2 secrets >>= g2] {true} :=
  evalHkdfOrRo_phaseRel_coupling P hPh _ _
    (fun dk ro1' ro2' h1 h2 hP' => hAg dk ro1' ro2'
      (fun x hx => hS1 x (by rw [MonadAttach.mem_support_bind]; exact ⟨(dk, ro1'), h1, hx⟩))
      (fun y hy => hS2 y (by rw [MonadAttach.mem_support_bind]; exact ⟨(dk, ro2'), h2, hy⟩)) hP')
    (fun sr hSl hM hEq dk ro1' h1 => hHit sr hSl hM hEq dk ro1'
      (fun x hx => hS1 x (by rw [MonadAttach.mem_support_bind]; exact ⟨(dk, ro1'), h1, hx⟩)))

private theorem evalHkdfOrRo_step_coupling {β : Type} (P : Primitives)
    {srcSlot : ℕ} {rkStar rkZero secrets : Bytes}
    {ro1 ro2 : List (Bytes × DRKey)} {srcs1 : List AuthM5B2SrcRec}
    (hPh : PhaseRel srcSlot rkStar rkZero ro1 ro2 srcs1)
    (f1 f2 : DRKey × List (Bytes × DRKey) → ProbComp β)
    (c1 c2 : β → ProbComp Bool) (P1 P2 : β → Prop)
    (hS1 : ∀ x ∈ support (evalHkdfOrRo true P ro1 secrets >>= f1), P1 x)
    (hS2 : ∀ y ∈ support (evalHkdfOrRo true P ro2 secrets >>= f2), P2 y)
    (hAg : ∀ dk ro1' ro2',
      (∀ x ∈ support (f1 (dk, ro1')), P1 x) → (∀ y ∈ support (f2 (dk, ro2')), P2 y) →
      PhaseRel srcSlot rkStar rkZero ro1' ro2' srcs1 →
      𝒟[f1 (dk, ro1') >>= c1] {true} ≤ 𝒟[f2 (dk, ro2') >>= c2] {true})
    (hHit : ∀ sr, sr.srcSlot = srcSlot → sr ∈ srcs1 → secrets = sr.secrets →
      ∀ dk ro1', (∀ x ∈ support (f1 (dk, ro1')), P1 x) →
      𝒟[f1 (dk, ro1') >>= c1] {true} = 0) :
    𝒟[(evalHkdfOrRo true P ro1 secrets >>= f1) >>= c1] {true} ≤
    𝒟[(evalHkdfOrRo true P ro2 secrets >>= f2) >>= c2] {true} := by
  rw [bind_assoc, bind_assoc]
  exact evalHkdfOrRo_phaseRel_coupling P hPh _ _
    (fun dk ro1' ro2' h1 h2 hP' => hAg dk ro1' ro2'
      (fun x hx => hS1 x (by rw [MonadAttach.mem_support_bind]; exact ⟨(dk, ro1'), h1, hx⟩))
      (fun y hy => hS2 y (by rw [MonadAttach.mem_support_bind]; exact ⟨(dk, ro2'), h2, hy⟩)) hP')
    (fun sr hSl hM hEq dk ro1' h1 => hHit sr hSl hM hEq dk ro1'
      (fun x hx => hS1 x (by rw [MonadAttach.mem_support_bind]; exact ⟨(dk, ro1'), h1, hx⟩)))

/-! ## Section 2: Monotone `dead1`, `win2`, and `obs1` predicates -/

private def isSrcPrinCorruptedAndUnlatched {S : Setup} (srcSlot : ℕ)
    (bs : AuthM5B2TraceState S) : Bool :=
  !bs.b2SrcHitLatched.contains srcSlot &&
  bs.b2SrcRecs.any (fun r =>
    r.srcSlot == srcSlot &&
    match bs.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) with
    | some (_, uE) => uE.corrupted
    | none         => false)

private def dead1M5B2 {S : Setup} (b : QueryBudget) (P : Primitives) (srcSlot : ℕ)
    (bs : AuthM5B2TraceState S) : Bool :=
  isAuthG3Abort P bs.tr.mst.hyb ||
  badAuthM5Dh1StrongLatched P b.q_total bs.tr ||
  isSrcPrinCorruptedAndUnlatched srcSlot bs

private def win2M5B2 {S : Setup} (rkStar : Bytes) (bs : AuthM5B2TraceState S) : Bool :=
  bs.nonB2RootKeys.contains rkStar

private def obs1M5B2 {S : Setup} (b : QueryBudget) (P : Primitives) (srcSlot : ℕ)
    (bs : AuthM5B2TraceState S) : Bool :=
  !isAuthG3Abort P bs.tr.mst.hyb &&
  !badAuthM5Dh1StrongLatched P b.q_total bs.tr &&
  badRootHitB2FromSrc srcSlot bs

private theorem obs1M5B2_eq_false_of_dead1 {S : Setup} (b : QueryBudget) (P : Primitives)
    (srcSlot : ℕ) (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S)
    (hInv : AuthM5B2RunInv S b P remT remRR remS remR bs)
    (hDead : dead1M5B2 b P srcSlot bs = true) :
    obs1M5B2 b P srcSlot bs = false := by
  unfold dead1M5B2 at hDead; unfold obs1M5B2
  rcases Bool.or_eq_true_iff.mp hDead with h12 | h3
  · rcases Bool.or_eq_true_iff.mp h12 with hAb | hDh
    · simp [hAb]
    · simp [hDh]
  · unfold isSrcPrinCorruptedAndUnlatched at h3
    rcases Bool.and_eq_true_iff.mp h3 with ⟨hNotLat, hAny⟩
    rcases List.any_eq_true.mp hAny with ⟨r0, hr0Mem, hr0Cond⟩
    rcases Bool.and_eq_true_iff.mp hr0Cond with ⟨hr0Slot, hr0Corr⟩
    have hHitF : badRootHitB2FromSrc srcSlot bs = false := by
      unfold badRootHitB2FromSrc
      have hLatF : bs.b2SrcHitLatched.contains srcSlot = false := by
        cases hC : bs.b2SrcHitLatched.contains srcSlot <;> simp_all
      rw [hLatF, Bool.false_or]; apply List.any_eq_false.mpr; intro r hrMem
      by_cases hSl : (r.srcSlot == srcSlot) = true
      · have hEqR : r = r0 := eq_of_nodup_map_key AuthM5B2SrcRec.srcSlot hInv.b2SrcNodup
          hrMem hr0Mem ((beq_iff_eq.mp hSl).trans (beq_iff_eq.mp hr0Slot).symm)
        subst hEqR
        cases hF : bs.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) with
        | none => rw [hF] at hr0Corr; cases hr0Corr
        | some pu => rw [hF] at hr0Corr; dsimp only at hr0Corr ⊢; simp [hr0Corr]
      · simp [Bool.eq_false_iff.mpr hSl]
    simp [hHitF]

private theorem obs1M5B2_eq_false_of_agree_not_win2 {S : Setup} (b : QueryBudget) (P : Primitives)
    (srcSlot : ℕ) (rkStar rkZero : Bytes) {bs1 bs2 : AuthM5B2TraceState S}
    (hWinF : win2M5B2 rkStar bs2 = false)
    (hAg : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2) :
    obs1M5B2 b P srcSlot bs1 = false := by
  have hHitF : badRootHitB2FromSrc srcSlot bs1 = false := by
    unfold badRootHitB2FromSrc; rw [hAg.latF, Bool.false_or]
    apply List.any_eq_false.mpr; intro r hrMem
    rcases hAg.phase with ⟨_, hNoSrc⟩ | ⟨sr, _, _, hSrRk, _, _, hUniq, _, _, _⟩
    · simp [beq_eq_false_iff_ne.mpr (hNoSrc r hrMem)]
    · by_cases hSl : (r.srcSlot == srcSlot) = true
      · have hEqR := hUniq r hrMem (beq_iff_eq.mp hSl); subst hEqR
        have hNotIn : rkStar ∉ bs1.nonB2RootKeys := by
          intro hM; have hC := List.contains_iff_mem.mpr hM; rw [hAg.nb] at hC
          unfold win2M5B2 at hWinF; rw [hC] at hWinF; cases hWinF
        cases bs1.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) <;>
          simp [hSrRk, hNotIn]
      · simp [Bool.eq_false_iff.mpr hSl]
  unfold obs1M5B2; simp [hHitF]

private theorem srcPrin_uncorrupted_of_not_dead1 {S : Setup} (b : QueryBudget) (P : Primitives)
    (srcSlot : ℕ) {bs1 : AuthM5B2TraceState S} {sr : AuthM5B2SrcRec}
    (hDeadF : dead1M5B2 b P srcSlot bs1 = false)
    (hLatF : bs1.b2SrcHitLatched.contains srcSlot = false)
    (hSrSlot : sr.srcSlot = srcSlot) (hSrMem : sr ∈ bs1.b2SrcRecs) :
    ∀ uE, bs1.tr.mst.hyb.base.principals.find? (fun (u, _) => u == sr.uIdx) = some (sr.uIdx, uE) →
      (!uE.corrupted) = true := by
  intro uE hFind
  have hUnlatF : isSrcPrinCorruptedAndUnlatched srcSlot bs1 = false := by
    unfold dead1M5B2 at hDeadF; exact (Bool.or_eq_false_iff.mp hDeadF).2
  unfold isSrcPrinCorruptedAndUnlatched at hUnlatF
  rw [hLatF, Bool.not_false, Bool.true_and] at hUnlatF
  have hF := List.any_eq_false.mp hUnlatF sr hSrMem
  rw [beq_iff_eq.mpr hSrSlot, Bool.true_and, hFind] at hF; dsimp only at hF
  cases hC : uE.corrupted <;> simp_all

private theorem badAuthM5Dh1StrongLatched_of_fields_eq {S : Setup} (P : Primitives) (maxLen : ℕ)
    {tr1 tr2 : AuthM5G4TraceState S}
    (hPrin : tr1.mst.hyb.base.principals = tr2.mst.hyb.base.principals)
    (hSpk : tr1.mst.hyb.base.spkBundles = tr2.mst.hyb.base.spkBundles)
    (hAdv : tr1.mst.hyb.base.advKeys = tr2.mst.hyb.base.advKeys)
    (hRo : tr1.advRoLog = tr2.advRoLog) (hSend : tr1.sendRecs = tr2.sendRecs)
    (hResp : tr1.respRecs = tr2.respRecs) (hLat : tr1.latchedDh1 = tr2.latchedDh1) :
    badAuthM5Dh1StrongLatched P maxLen tr1 = badAuthM5Dh1StrongLatched P maxLen tr2 := by
  unfold badAuthM5Dh1StrongLatched badAuthM5Dh1StrongLatchedAt badAuthM5Dh1StrongAt
  rw [hPrin, hSpk, hAdv, hRo, hSend, hResp, hLat]

private theorem isSrcPrinCorruptedAndUnlatched_mono_step {S : Setup} (b : QueryBudget)
    (P : Primitives) (lazyB2 : Bool) (targetSrc : Option ℕ) (sampRk : ProbComp Bytes)
    (srcSlot : ℕ) (q : AuthQuery S) (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S)
    (hInv : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs)
    {x : AuthResponse × AuthM5B2TraceState S}
    (hx : x ∈ support (authM5B2StepCore lazyB2 targetSrc sampRk S P q bs))
    (hSrcSub : bs.b2SrcRecs.Sublist x.2.b2SrcRecs)
    (hDead : isSrcPrinCorruptedAndUnlatched srcSlot bs = true) :
    isSrcPrinCorruptedAndUnlatched srcSlot x.2 = true := by
  unfold isSrcPrinCorruptedAndUnlatched at hDead ⊢
  rcases Bool.and_eq_true_iff.mp hDead with ⟨hNotLat, hAny⟩
  rcases List.any_eq_true.mp hAny with ⟨r0, hr0Mem, hr0Cond⟩
  rcases Bool.and_eq_true_iff.mp hr0Cond with ⟨hr0Slot, hr0Corr⟩
  cases hF0 : bs.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r0.uIdx) with
  | none => rw [hF0] at hr0Corr; cases hr0Corr
  | some pu0 =>
    rw [hF0] at hr0Corr; dsimp only at hr0Corr; rcases pu0 with ⟨u0Idx, u0E⟩
    have hu0Key : u0Idx = r0.uIdx :=
      beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == r0.uIdx) hF0)
    subst hu0Key; have hu0Mem := List.mem_of_find?_eq_some hF0
    have hOfSame : ∀ (bs' : AuthM5B2TraceState S),
        bs.b2SrcRecs.Sublist bs'.b2SrcRecs →
        bs'.tr.mst.hyb.base.principals = bs.tr.mst.hyb.base.principals →
        bs'.b2SrcHitLatched = bs.b2SrcHitLatched →
        (!bs'.b2SrcHitLatched.contains srcSlot &&
          bs'.b2SrcRecs.any (fun r => r.srcSlot == srcSlot &&
            match bs'.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) with
            | some (_, uE) => uE.corrupted | none => false)) = true := fun bs' hSub hP hL => by
      rw [hL, hP, hNotLat, Bool.true_and]
      refine List.any_eq_true.mpr ⟨r0, hSub.subset hr0Mem, ?_⟩
      rw [hr0Slot, hF0]; exact hr0Corr
    have hRecvArm : isAuthRecvQuery (.inr q) →
        (!x.2.b2SrcHitLatched.contains srcSlot &&
          x.2.b2SrcRecs.any (fun r => r.srcSlot == srcSlot &&
            match x.2.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) with
            | some (_, uE) => uE.corrupted | none => false)) = true := fun hRQ => by
      have hx' : x ∈ support (authM5B2StepCore lazyB2 targetSrc sampRk S P q
          (withB2RootCache bs.tr.mst.hyb.base.rootRoCache bs)) := hx
      rcases authM5B2StepCore_recv_cases P q hRQ bs with
        ⟨bsB, hP, hL, _, _, _, hEq⟩ | ⟨bs0, _, _, _, _, _, _, _, kF, _, _, _, hEq, hKF, _, _, _⟩
      · have hEq' := hEq bs.tr.mst.hyb.base.rootRoCache lazyB2 targetSrc sampRk
        dsimp only at hEq'; rw [hEq', mem_support_pure_iff] at hx'
        rw [hx'] at hSrcSub ⊢; exact hOfSame _ hSrcSub hP hL
      · have hEq' := hEq bs.tr.mst.hyb.base.rootRoCache lazyB2 targetSrc sampRk
        dsimp only at hEq'; rw [hEq', MonadAttach.mem_support_bind] at hx'
        rcases hx' with ⟨r, _, hPure⟩; rw [mem_support_pure_iff] at hPure
        exact hOfSame x.2 hSrcSub (by rw [hPure]; exact (hKF r).2.1) (by rw [hPure]; exact (hKF r).2.2.1)
    cases q with
    | initPrin u =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, bind_assoc] at hx
      by_cases h1 : (bs.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
        rw [hx]; exact hOfSame bs (List.Sublist.refl _) rfl rfl
      · have h1F := Bool.eq_false_iff.mpr h1
        simp only [h1F, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
          MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
        rcases hx with ⟨sec, _, rfl⟩; dsimp only
        have hNe : (u.val == r0.uIdx) = false := by
          cases hC : (u.val == r0.uIdx)
          · rfl
          · exfalso
            have hA : bs.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) = true :=
              List.any_eq_true.mpr ⟨(r0.uIdx, u0E), hu0Mem, beq_iff_eq.mpr (beq_iff_eq.mp hC).symm⟩
            rw [h1F] at hA; cases hA
        rw [hNotLat, Bool.true_and]; refine List.any_eq_true.mpr ⟨r0, hr0Mem, ?_⟩
        rw [hr0Slot, List.find?_cons]; dsimp only; rw [hNe, hF0]; exact hr0Corr
    | corruptIK u =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, bind_assoc] at hx
      cases hFU : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        rw [hFU, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
        rw [hx]; exact hOfSame _ (List.Sublist.refl _) rfl rfl
      | some pu =>
        rcases pu with ⟨uIdx, uEntry⟩
        have huK : uIdx = u.val :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
        subst huK; rw [hFU] at hx; dsimp only at hx
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          mem_support_pure_iff] at hx
        rw [hx]; dsimp only
        have hNotInNewLat :
            (if (!uEntry.corrupted) = true then
              List.map (fun r => r.srcSlot)
                (List.filter (fun r => r.uIdx == u.val && bs.nonB2RootKeys.contains r.rkStar)
                  bs.b2SrcRecs) ++ bs.b2SrcHitLatched
             else bs.b2SrcHitLatched).contains srcSlot = false := by
          have hLatF : bs.b2SrcHitLatched.contains srcSlot = false := by
            cases hC : bs.b2SrcHitLatched.contains srcSlot <;> simp_all
          by_cases hNCu : (!uEntry.corrupted) = true
          · simp only [hNCu, ↓reduceIte]; apply Bool.eq_false_iff.mpr; intro hIn
            rcases List.mem_append.mp (List.contains_iff_mem.mp hIn) with hL | hR
            · rcases List.mem_map.mp hL with ⟨r1, hr1Filt, hr1Slot⟩
              rcases List.mem_filter.mp hr1Filt with ⟨hr1Mem, hr1Pred⟩
              have hr1U : r1.uIdx = u.val := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hr1Pred).1
              have hEqR : r1 = r0 := eq_of_nodup_map_key AuthM5B2SrcRec.srcSlot hInv.b2SrcNodup
                hr1Mem hr0Mem (hr1Slot.trans (beq_iff_eq.mp hr0Slot).symm)
              subst hEqR; rw [hr1U] at hF0; rw [hF0] at hFU
              injection hFU with hP; injection hP with _ hE; subst hE
              rw [hr0Corr] at hNCu; cases hNCu
            · rw [List.contains_iff_mem.mpr hR] at hLatF; cases hLatF
          · simp only [hNCu]; exact hLatF
        rw [hNotInNewLat, Bool.not_false, Bool.true_and]
        refine List.any_eq_true.mpr ⟨r0, hr0Mem, ?_⟩
        rw [hr0Slot, Bool.true_and, find?_map_corruptIK, hF0]
        dsimp only [Option.map_some]; split_ifs <;> first | rfl | exact hr0Corr
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      unfold authM5B2StepCore at hx; dsimp only at hx
      split_ifs at hx
      · rw [mem_support_pure_iff] at hx; rw [hx]; exact hOfSame bs (List.Sublist.refl _) rfl rfl
      · have hF := authM5B2SendStep_pres_fields P _ u bundle m0 m1 bs hx
        exact hOfSame x.2 hSrcSub hF.1 hF.2.2.1
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact hRecvArm trivial
    | revealDhSecrets =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
      simp [StateT.run_pure] at hx
      rw [hx]; exact hOfSame bs (List.Sublist.refl _) rfl rfl
    | registerKey sk =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        pure_bind, bind_assoc] at hx
      cases hReg : registerAdvKey P bs.tr.mst.hyb.base.advKeys sk with
      | none =>
        rw [hReg, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
        rw [hx]; exact hOfSame bs (List.Sublist.refl _) rfl rfl
      | some _ =>
        rw [hReg] at hx; dsimp only at hx
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
        rw [hx]; exact hOfSame _ (List.Sublist.refl _) rfl rfl
    | genSPK u _ | genOPK u _ _ | roQuery _ | roRootQuery _ _ =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, StateT.run_bind,
        StateT.run_get, pure_bind, bind_assoc] at hx
      first
      | (split_ifs at hx
         · simp only [StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
           rw [hx]; exact hOfSame bs (List.Sublist.refl _) rfl rfl
         · first
           | (cases hFU : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
              | none => simp only [hFU, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
                        rw [hx]; exact hOfSame bs (List.Sublist.refl _) rfl rfl
              | some _ =>
                simp only [hFU, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                  StateT.run_pure, pure_bind, bind_assoc, MonadAttach.mem_support_bind,
                  mem_support_pure_iff] at hx
                rcases hx with ⟨_, _, _, _, _, _, _, _, rfl⟩
                exact hOfSame _ (List.Sublist.refl _) rfl rfl)
           | (simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                StateT.run_pure, pure_bind, bind_assoc, MonadAttach.mem_support_bind,
                mem_support_pure_iff] at hx
              rcases hx with ⟨_, _, rfl⟩; exact hOfSame _ (List.Sublist.refl _) rfl rfl))
      | (simp only [StateT.run_monadLift, monadLift_self, StateT.run_set,
           StateT.run_pure, pure_bind, bind_assoc, MonadAttach.mem_support_bind,
           mem_support_pure_iff] at hx
         rcases hx with ⟨_, _, rfl⟩; exact hOfSame _ (List.Sublist.refl _) rfl rfl)

private theorem evalDist_sim2_eq_one_of_win2 {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
    (remT remRR remS remR : ℕ) (bs2 : AuthM5B2TraceState S)
    (hT : OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT)
    (hRR : OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR)
    (hS : OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS)
    (hR : OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR)
    (hInv2 : AuthM5B2RunInv S b P remT remRR remS remR bs2)
    (hWin : win2M5B2 rkStar bs2 = true) :
    𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5B2TraceState S) ProbComp) +
        pqxdhAuthM5B2ImplCore true (some srcSlot) (pure rkZero) S P) oa).run bs2 >>=
      fun p => pure (win2M5B2 rkStar p.2)] {true} = 1 := by
  refine evalDist_bind_true_eq_one_of_support _ _ (fun y hy => ?_)
  have hSub := (simulateQ_authM5B2ImplCore_preserves_inv b P hP true (some srcSlot) (pure rkZero)
    oa remT remRR remS remR bs2 hT hRR hS hR hInv2 y hy).2.1
  have hW : win2M5B2 rkStar y.2 = true :=
    List.contains_iff_mem.mpr (hSub.subset (List.contains_iff_mem.mp hWin))
  simp [hW]

/-! ## Section 3: Step-level couplings under `AgreeOffSrcRk` -/

private theorem finishAuthM5Send_agree_step {S : Setup} (P : Primitives)
    (srcSlot : ℕ) (rkStar rkZero : Bytes) {bs1 bs2 : AuthM5B2TraceState S}
    (hAg : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2)
    (sid : SessionId S) (uEntry : PrincipalEntry) (isFreshPeer isIdealSend : Bool)
    (bundle : PreKeyBundleInput) (m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk : Bytes)
    (spkHon opkHon pqspkHon : Bool) (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes) (mk : MessageKeys)
    (ad aeadCt msgPlain : Bytes)
    (roCache1' roCache2' : List (Bytes × DRKey))
    (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (sendRecs' : List (Nat × Bytes)) (nonB2' : List Bytes)
    (hPhase' : PhaseRel srcSlot rkStar rkZero roCache1' roCache2' bs1.b2SrcRecs) :
    let fin1 := finishAuthM5Send P sid uEntry
      (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB)
      isFreshPeer isIdealSend bundle m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk
      spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg
      mk ad aeadCt msgPlain roCache1' rootRoCache' bs1.tr.mst
    let fin2 := finishAuthM5Send P sid uEntry
      (findHonestPrincipal P bs2.tr.mst.hyb.base.principals bundle.ikB)
      isFreshPeer isIdealSend bundle m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk
      spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg
      mk ad aeadCt msgPlain roCache2' rootRoCache' bs2.tr.mst
    fin1.1 = fin2.1 ∧
    AgreeOffSrcRk srcSlot rkStar rkZero
      { bs1 with tr := { bs1.tr with mst := fin1.2, sendRecs := sendRecs' }, nonB2RootKeys := nonB2' }
      { bs2 with tr := { bs2.tr with mst := fin2.2, sendRecs := sendRecs' }, nonB2RootKeys := nonB2' } := by
  dsimp only; unfold finishAuthM5Send; dsimp only
  rw [hAg.base, hAg.irc, hAg.mkc, hAg.init, hAg.recv, hAg.idl]
  cases findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB <;> cases bundle.opkB? <;>
    exact ⟨rfl, ⟨hAg.latF, hAg.rc, rfl, hAg.advRo, rfl, hAg.rsp, hAg.latD,
      rfl, rfl, rfl, rfl, rfl, rfl, hPhase'⟩⟩

private structure CoupleStepHyp {S : Setup} (b : QueryBudget) (P : Primitives)
    (srcSlot : ℕ) (rkStar rkZero : Bytes) (q : AuthQuery S)
    (remT remRR remS remR : ℕ) (bs1 bs2 : AuthM5B2TraceState S)
    (cont1 cont2 : AuthResponse × AuthM5B2TraceState S → ProbComp Bool) : Prop where
  inv1      : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs1
  roRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR
  sendPos   : isAuthSendQuery (.inr q) → 0 < remS
  recvPos   : isAuthRecvQuery (.inr q) → 0 < remR
  dead1F    : dead1M5B2 b P srcSlot bs1 = false
  ag        : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2
  dispatch  : ∀ r bs1' bs2',
    (r, bs1') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1) →
    (r, bs2') ∈ support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2) →
    AgreeOffSrcRk srcSlot rkStar rkZero bs1' bs2' →
    𝒟[cont1 (r, bs1')] {true} ≤ 𝒟[cont2 (r, bs2')] {true}
  contDead  : ∀ r bs1',
    AuthM5B2RunInv S b P remT
      (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
      (remS - if isAuthSendQuery (.inr q) then 1 else 0)
      (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs1' →
    dead1M5B2 b P srcSlot bs1' = true →
    𝒟[cont1 (r, bs1')] {true} = 0

/-- Step-level continuation coupling for the 8 non-send/non-recv queries. -/
private theorem authM5B2StepCore_coupling_basic_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (q : AuthQuery S) (remT remRR remS remR : ℕ) (bs1 bs2 : AuthM5B2TraceState S)
    (cont1 cont2 : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (h : CoupleStepHyp b P srcSlot rkStar rkZero q remT remRR remS remR bs1 bs2 cont1 cont2)
    (hWin2F : win2M5B2 rkStar bs2 = false)
    (hBasic : match q with
      | .sendOPK .. | .sendNoOPK .. | .recvOPK .. | .recvNoOPK .. => False | _ => True) :
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1 >>= cont1] {true} ≤
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2 >>= cont2] {true} := by
  have hPure : ∀ {r bs1' bs2'},
      authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1 = pure (r, bs1') →
      authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2 = pure (r, bs2') →
      AgreeOffSrcRk srcSlot rkStar rkZero bs1' bs2' →
      𝒟[authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1 >>= cont1] {true} ≤
      𝒟[authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2 >>= cont2] {true} :=
    fun h1 h2 hAg' => by
      rw [h1, h2, pure_bind, pure_bind]
      exact h.dispatch _ _ _ (by rw [h1, mem_support_pure_iff]) (by rw [h2, mem_support_pure_iff]) hAg'
  have hBindEq : ∀ {α : Type} (mx : ProbComp α)
      {f1 f2 : α → AuthResponse × AuthM5B2TraceState S},
      authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1 = (mx >>= fun a => pure (f1 a)) →
      authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2 = (mx >>= fun a => pure (f2 a)) →
      (∀ a ∈ support mx, (f1 a).1 = (f2 a).1 ∧ AgreeOffSrcRk srcSlot rkStar rkZero (f1 a).2 (f2 a).2) →
      𝒟[authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1 >>= cont1] {true} ≤
      𝒟[authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2 >>= cont2] {true} := by
    intro α mx f1 f2 h1 h2 hF
    rw [h1, h2]; simp only [bind_assoc, pure_bind]
    refine evalDist_bind_true_le_of_support mx _ _ (fun a ha => ?_)
    obtain ⟨hR, hA⟩ := hF a ha
    have hD := h.dispatch (f1 a).1 (f1 a).2 (f2 a).2
      (by rw [h1, MonadAttach.mem_support_bind]; exact ⟨a, ha, by rw [mem_support_pure_iff]⟩)
      (by rw [h2, MonadAttach.mem_support_bind]; exact ⟨a, ha, by rw [mem_support_pure_iff]; exact Prod.ext hR rfl⟩) hA
    have hE2 : ((f1 a).1, (f2 a).2) = f2 a := Prod.ext hR rfl
    rwa [hE2] at hD
  have hBaseEqs : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals ∧
      bs2.tr.mst.hyb.base.spkBundles = bs1.tr.mst.hyb.base.spkBundles ∧
      bs2.tr.mst.hyb.base.opkEntries = bs1.tr.mst.hyb.base.opkEntries ∧
      bs2.tr.mst.hyb.base.advKeys = bs1.tr.mst.hyb.base.advKeys ∧
      bs2.tr.mst.hyb.base.rootRoCache = bs1.tr.mst.hyb.base.rootRoCache := by
    rw [h.ag.base]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  cases q with
  | initPrin u =>
    by_cases h1 : (bs1.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
    · exact hPure (r := .noneResp) (bs1' := bs1) (bs2' := bs2)
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; simp [h1, StateT.run_bind, StateT.run_get, StateT.run_pure])
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; simp [hBaseEqs.1, h1, StateT.run_bind, StateT.run_get, StateT.run_pure]) h.ag
    · have h1F := Bool.eq_false_iff.mpr h1
      let mk (bs : AuthM5B2TraceState S) (sec : Bytes) : AuthResponse × AuthM5B2TraceState S :=
        let e : PrincipalEntry :=
          { secIKA0 := sec, ikAPk := P.x25519Base sec, secIKAsign := sec,
            ikSignPk := P.x25519Base sec, corrupted := false }
        (.initPrinResp (P.x25519Base sec) (P.x25519Base sec),
         { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with base :=
           { bs.tr.mst.hyb.base with principals := (u.val, e) :: bs.tr.mst.hyb.base.principals } } } } })
      exact hBindEq sampleScalar32 (f1 := mk bs1) (f2 := mk bs2)
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
              pure_bind, h1F, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc]; rfl)
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
              pure_bind, hBaseEqs.1, h1F, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc]
            dsimp only [mk]; rw [hBaseEqs.1])
        (fun _ _ => ⟨rfl, { h.ag with base := by dsimp only [mk]; rw [h.ag.base] }⟩)
  | corruptIK u =>
    have hLatchEq :
        latchDh1M5ForPrincipal S P u.val bs2.tr.mst.hyb.base bs2.tr.advRoLog bs2.tr.sendRecs
          bs2.tr.respRecs bs2.tr.latchedDh1 =
        latchDh1M5ForPrincipal S P u.val bs1.tr.mst.hyb.base bs1.tr.advRoLog bs1.tr.sendRecs
          bs1.tr.respRecs bs1.tr.latchedDh1 := by
      unfold latchDh1M5ForPrincipal badAuthM5Dh1At
      rw [h.ag.base, h.ag.advRo, h.ag.snd, h.ag.rsp, h.ag.latD]
    cases hFU : bs1.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      apply hPure
      · unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
          pure_bind, hFU, StateT.run_pure]; rfl
      · unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
          pure_bind, hBaseEqs.1, hFU, StateT.run_pure]; rfl
      · exact { h.ag with latD := hLatchEq.symm }
    | some pu =>
      rcases pu with ⟨_, uEntry⟩
      have hNotInLat' :
          (if (!uEntry.corrupted) = true then
            List.map (fun r => r.srcSlot)
              (List.filter (fun r => r.uIdx == u.val && bs1.nonB2RootKeys.contains r.rkStar)
                bs1.b2SrcRecs) ++ bs1.b2SrcHitLatched
           else bs1.b2SrcHitLatched).contains srcSlot = false := by
        by_cases hNCu : (!uEntry.corrupted) = true
        · simp only [hNCu, ↓reduceIte]; apply Bool.eq_false_iff.mpr; intro hIn
          rcases List.mem_append.mp (List.contains_iff_mem.mp hIn) with hL | hR
          · rcases List.mem_map.mp hL with ⟨r1, hr1F, hr1S⟩
            have hr1Rk := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hr1F).2).2
            rcases h.ag.phase with ⟨_, hNoSrc⟩ | ⟨sr, _, _, hSrRk, _, _, hUniq, _, _, _⟩
            · exact hNoSrc r1 (List.mem_filter.mp hr1F).1 hr1S
            · have hEqR := hUniq r1 (List.mem_filter.mp hr1F).1 hr1S; subst hEqR; rw [hSrRk, h.ag.nb] at hr1Rk
              unfold win2M5B2 at hWin2F; rw [hWin2F] at hr1Rk; cases hr1Rk
          · have hLF := h.ag.latF; rw [List.contains_iff_mem.mpr hR] at hLF; cases hLF
        · simp only [hNCu]; exact h.ag.latF
      apply hPure
      · unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
          pure_bind, hFU, StateT.run_set, StateT.run_pure]; rfl
      · unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
          pure_bind, hBaseEqs.1, hFU, StateT.run_set, StateT.run_pure]; rfl
      · exact { h.ag with latF := hNotInLat', latD := hLatchEq.symm, base := by dsimp only; rw [h.ag.base] }
  | genSPK u j =>
    by_cases h1 : (bs1.tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
    · exact hPure (r := .noneResp) (bs1' := bs1) (bs2' := bs2)
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; simp [h1, StateT.run_bind, StateT.run_get, StateT.run_pure])
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; simp [hBaseEqs.2.1, h1, StateT.run_bind, StateT.run_get, StateT.run_pure]) h.ag
    · have h1F := Bool.eq_false_iff.mpr h1
      cases hFU : bs1.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        exact hPure (r := .noneResp) (bs1' := bs1) (bs2' := bs2)
          (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; simp [h1F, hFU, StateT.run_bind, StateT.run_get, StateT.run_pure])
          (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; simp [hBaseEqs.2.1, hBaseEqs.1, h1F, hFU, StateT.run_bind, StateT.run_get, StateT.run_pure]) h.ag
      | some pu =>
        let mx := do
          let spkSk ← sampleScalar32; let rSpk ← sampleRandom64
          let kem ← sampleKemKeyGen P; let rPq ← sampleRandom64
          pure (spkSk, rSpk, kem, rPq)
        let mk (bs : AuthM5B2TraceState S) (t : Bytes × Bytes × (Bytes × Bytes) × Bytes) :
            AuthResponse × AuthM5B2TraceState S :=
          let (spkSk, rSpk, (pqspkPk, pqspkSk), rPq) := t
          let spkPk := P.x25519Base spkSk
          let spkSig := P.sigSign pu.2.secIKAsign (encodeEC spkPk) rSpk
          let pqspkSig := P.sigSign pu.2.secIKAsign (encodeKEM pqspkPk) rPq
          let bResp : PreKeyBundleInput :=
            { ikB := pu.2.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
              opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig }
          let bEnt : SpkBundleEntry :=
            { spkSk := spkSk, spkPk := spkPk, spkSig := spkSig, pqspkSk := pqspkSk,
              pqspkPk := pqspkPk, pqspkSig := pqspkSig }
          (.bundleResp bResp,
           { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with base :=
             { bs.tr.mst.hyb.base with spkBundles := ((u.val, j.val), bEnt) :: bs.tr.mst.hyb.base.spkBundles } } } } })
        exact hBindEq mx (f1 := mk bs1) (f2 := mk bs2)
          (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; dsimp only [mx]
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
                pure_bind, h1F, hFU, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc]; rfl)
          (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; dsimp only [mx]
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
                pure_bind, hBaseEqs.2.1, hBaseEqs.1, h1F, hFU, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc]
              dsimp only [mk]; rw [hBaseEqs.2.1, hBaseEqs.1])
          (fun _ _ => ⟨rfl, { h.ag with base := by dsimp only [mk]; rw [h.ag.base] }⟩)
  | genOPK u j o =>
    by_cases h1 : (bs1.tr.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = true
    · exact hPure (r := .noneResp) (bs1' := bs1) (bs2' := bs2)
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; simp [h1, StateT.run_bind, StateT.run_get, StateT.run_pure])
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; simp [hBaseEqs.2.2.1, h1, StateT.run_bind, StateT.run_get, StateT.run_pure]) h.ag
    · have h1F := Bool.eq_false_iff.mpr h1
      let mk (bs : AuthM5B2TraceState S) (opkSk : Bytes) : AuthResponse × AuthM5B2TraceState S :=
        (.pkResp (P.x25519Base opkSk),
         { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with base :=
           { bs.tr.mst.hyb.base with opkEntries := ((u.val, j.val, o.val),
             { opkSk := opkSk, opkPk := P.x25519Base opkSk, consumed := false }) :: bs.tr.mst.hyb.base.opkEntries } } } } })
      exact hBindEq sampleScalar32 (f1 := mk bs1) (f2 := mk bs2)
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
              pure_bind, h1F, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc]; rfl)
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
              pure_bind, hBaseEqs.2.2.1, h1F, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc]
            dsimp only [mk]; rw [hBaseEqs.2.2.1])
        (fun _ _ => ⟨rfl, { h.ag with base := by dsimp only [mk]; rw [h.ag.base] }⟩)
  | registerKey sk =>
    cases hReg : registerAdvKey P bs1.tr.mst.hyb.base.advKeys sk with
    | none =>
      exact hPure (r := .noneResp) (bs1' := bs1) (bs2' := bs2)
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; simp [hReg, StateT.run_bind, StateT.run_get, StateT.run_pure])
        (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; simp [hBaseEqs.2.2.2.1, hReg, StateT.run_bind, StateT.run_get, StateT.run_pure]) h.ag
    | some p =>
      apply hPure
      · unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
          pure_bind, hReg, StateT.run_set, StateT.run_pure]; rfl
      · unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
          pure_bind, hBaseEqs.2.2.2.1, hReg, StateT.run_set, StateT.run_pure]; rfl
      · exact { h.ag with base := by dsimp only; rw [h.ag.base] }
  | revealDhSecrets =>
    exact hPure (r := .noneResp) (bs1' := bs1) (bs2' := bs2)
      (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; simp [StateT.run_pure])
      (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG; simp [StateT.run_pure]) h.ag
  | roRootQuery rk dh =>
    let mk (bs : AuthM5B2TraceState S) (p : (Bytes × Bytes) × List ((Bytes × Bytes) × (Bytes × Bytes))) :
        AuthResponse × AuthM5B2TraceState S :=
      (.rootKdfResp p.1.1 p.1.2,
       { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with base :=
         { bs.tr.mst.hyb.base with rootRoCache := p.2 } } } }, nonB2RootKeys := rk :: bs.nonB2RootKeys })
    exact hBindEq (evalRootKdfOrRo true P bs1.tr.mst.hyb.base.rootRoCache rk dh) (f1 := mk bs1) (f2 := mk bs2)
      (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, StateT.run_bind,
            StateT.run_get, pure_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc]; rfl)
      (by unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, StateT.run_bind,
            StateT.run_get, pure_bind, hBaseEqs.2.2.2.2, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc]; rfl)
      (fun _ _ => ⟨rfl, { h.ag with nb := by dsimp only [mk]; rw [h.ag.nb], base := by dsimp only [mk]; rw [h.ag.base] }⟩)
  | roQuery secrets =>
    have hStepEq : ∀ (samp : ProbComp Bytes) (bs : AuthM5B2TraceState S),
        authM5B2StepCore true (some srcSlot) samp S P (.roQuery secrets) bs =
        (evalHkdfOrRo true P bs.tr.mst.hyb.base.roCache secrets >>= fun p =>
          pure (.drKeyResp p.1,
            { bs with
              tr := { bs.tr with
                mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with
                  base := { bs.tr.mst.hyb.base with roCache := p.2 } } },
                advRoLog := secrets :: bs.tr.advRoLog } })) := fun _ _ => by
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        StateT.run_monadLift, monadLift_self, StateT.run_set]
    rw [hStepEq _ bs1, hStepEq _ bs2]; simp only [bind_assoc, pure_bind]
    refine evalHkdfOrRo_phaseRel_coupling P h.ag.phase _ _ (fun dk ro1' ro2' hS1 hS2 hPh' =>
      h.dispatch _ _ _
        (by rw [hStepEq, MonadAttach.mem_support_bind]; exact ⟨(dk, ro1'), hS1, by simp⟩)
        (by rw [hStepEq, MonadAttach.mem_support_bind]; exact ⟨(dk, ro2'), hS2, by simp⟩)
        { h.ag with advRo := by dsimp only; rw [h.ag.advRo], base := by dsimp only; rw [h.ag.base], phase := hPh' })
      (fun sr hSrSlot hSrMem hHit dk ro1' hS1 => by
        subst hHit
        have hSup1 : (.drKeyResp dk, { bs1 with
            tr := { bs1.tr with
              mst := { bs1.tr.mst with hyb := { bs1.tr.mst.hyb with
                base := { bs1.tr.mst.hyb.base with roCache := ro1' } } },
              advRoLog := sr.secrets :: bs1.tr.advRoLog } }) ∈
            support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P (.roQuery sr.secrets) bs1) := by
          rw [hStepEq, MonadAttach.mem_support_bind]; exact ⟨(dk, ro1'), hS1, by simp⟩
        have hI1' := (authM5B2StepCore_preserves_inv b P hP true (some srcSlot) (pure rkStar)
          (.roQuery sr.secrets) remT remRR remS remR bs1 h.inv1 h.roRootPos h.sendPos h.recvPos hSup1).1
        refine h.contDead _ _ hI1' ?_
        have hNC := srcPrin_uncorrupted_of_not_dead1 b P srcSlot h.dead1F h.ag.latF hSrSlot hSrMem
        have hBad := b2SrcRec_hit_by_roQuery_imp_badDh1 P hP b.q_total bs1 h.inv1.validKS
          (by have := h.inv1.advRoLen; omega) (h.inv1.validB2Srcs sr hSrMem) hNC
        have hEq := badAuthM5Dh1StrongLatched_of_fields_eq P b.q_total
          (tr1 := { bs1.tr with
            mst := { bs1.tr.mst with hyb := { bs1.tr.mst.hyb with base := { bs1.tr.mst.hyb.base with roCache := ro1' } } },
            advRoLog := sr.secrets :: bs1.tr.advRoLog })
          (tr2 := { bs1.tr with advRoLog := sr.secrets :: bs1.tr.advRoLog })
          rfl rfl rfl rfl rfl rfl rfl
        unfold dead1M5B2; rw [hEq, hBad]; simp)
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim hBasic

/-- Step-level continuation coupling for `authM5B2SendStep` (handles both `sendOPK` and `sendNoOPK`). -/
private theorem authM5B2StepCore_coupling_sendStep_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (q : AuthQuery S) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (m0 m1 : Bytes) (hSid : (∃ i0, sid = .sendOPK u i0) ∨ (∃ i0, sid = .sendNoOPK u i0))
    (remT remRR remS remR : ℕ) (bs1 bs2 : AuthM5B2TraceState S)
    (cont1 cont2 : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (h : CoupleStepHyp b P srcSlot rkStar rkZero q remT remRR remS remR bs1 bs2 cont1 cont2)
    (hLift1 : ∀ x ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs1),
      x ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1))
    (hLift2 : ∀ x ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs2),
      x ∈ support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2)) :
    𝒟[authM5B2SendStep S P sid u bundle m0 m1 bs1 >>= cont1] {true} ≤
    𝒟[authM5B2SendStep S P sid u bundle m0 m1 bs2 >>= cont2] {true} := by
  have hUsedEq : bs2.tr.mst.hyb.base.usedSendSessions = bs1.tr.mst.hyb.base.usedSendSessions := by rw [h.ag.base]
  have hPrinEq : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals := by rw [h.ag.base]
  have hSpkEq : bs2.tr.mst.hyb.base.spkBundles = bs1.tr.mst.hyb.base.spkBundles := by rw [h.ag.base]
  have hOpkEq : bs2.tr.mst.hyb.base.opkEntries = bs1.tr.mst.hyb.base.opkEntries := by rw [h.ag.base]
  have hAdvEq : bs2.tr.mst.hyb.base.advKeys = bs1.tr.mst.hyb.base.advKeys := by rw [h.ag.base]
  have hSecbEq : bs2.tr.mst.hyb.base.secb = bs1.tr.mst.hyb.base.secb := by rw [h.ag.base]
  have hRrcEq : bs2.tr.mst.hyb.base.rootRoCache = bs1.tr.mst.hyb.base.rootRoCache := by rw [h.ag.base]
  set P1 : AuthResponse × AuthM5B2TraceState S → Prop :=
    fun x => x ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1)
  set P2 : AuthResponse × AuthM5B2TraceState S → Prop :=
    fun y => y ∈ support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2)
  have hS1 : ∀ x ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs1), P1 x := hLift1
  have hS2 : ∀ y ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs2), P2 y := hLift2
  have hEarly : (∀ x ∈ support (pure (.noneResp, bs1) : ProbComp _), P1 x) →
      (∀ y ∈ support (pure (.noneResp, bs2) : ProbComp _), P2 y) →
      𝒟[pure (.noneResp, bs1) >>= cont1] {true} ≤ 𝒟[pure (.noneResp, bs2) >>= cont2] {true} :=
    fun h1 h2 => by
      rw [pure_bind, pure_bind]
      exact h.dispatch .noneResp bs1 bs2 (h1 _ (by rw [mem_support_pure_iff])) (h2 _ (by rw [mem_support_pure_iff])) h.ag
  unfold authM5B2SendStep at hS1 hS2 ⊢; dsimp only at hS1 hS2 ⊢
  rw [hUsedEq, hPrinEq, hSpkEq, hOpkEq, hAdvEq, hSecbEq, hRrcEq, ← h.ag.snd, ← h.ag.nb] at hS2 ⊢
  refine ite_step_le hS1 hS2 (fun _ => hEarly) (fun _ hS1 hS2 => ?_)
  refine ite_step_le hS1 hS2 (fun _ => hEarly) (fun _ hS1 hS2 => ?_)
  cases hFU : bs1.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp only [hFU] at hS1 hS2; exact hEarly hS1 hS2
  | some pu =>
    simp only [hFU] at hS1 hS2; rcases pu with ⟨uIdx0, uEntry⟩; dsimp only at hS1 hS2 ⊢
    have huK : uIdx0 = u.val :=
      beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
    subst huK; have huMem := List.mem_of_find?_eq_some hFU
    set isFresh : Bool :=
      (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB).elim false (fun p => !p.2.corrupted)
    refine ite_step_le hS1 hS2 (fun _ => hEarly) (fun _ hS1 hS2 => ?_)
    refine ite_step_le hS1 hS2 (fun _ => hEarly) (fun h4F hS1 hS2 => ?_)
    have hKosk : koskBundleOk P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles
        bs1.tr.mst.hyb.base.opkEntries bs1.tr.mst.hyb.base.advKeys bundle = true := by
      simpa only [Bool.not_eq_false'] using h4F
    refine bind_step_le sampleScalar32 _ _ _ _ _ _ hS1 hS2 (fun ekASk hek hS1 hS2 => ?_)
    refine bind_step_le sampleCoins32 _ _ _ _ _ _ hS1 hS2 (fun kemCoins hkc hS1 hS2 => ?_)
    refine bind_step_le sampleScalar32 _ _ _ _ _ _ hS1 hS2 (fun ephASk heph hS1 hS2 => ?_)
    refine bind_step_le sampleCoins32 _ _ _ _ _ _ hS1 hS2 (fun spqrCoins hspqr hS1 hS2 => ?_)
    refine ite_step_le hS1 hS2 (fun _ => hEarly) (fun _ hS1 hS2 => ?_)
    cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
    | none => simp only [hEnc] at hS1 hS2; exact hEarly hS1 hS2
    | some sc =>
      simp only [hEnc] at hS1 hS2; rcases sc with ⟨ss, kemCt⟩; dsimp only at hS1 hS2 ⊢
      set prov := checkBundleProvenanceExact P bs1.tr.mst.hyb.base.principals
        bs1.tr.mst.hyb.base.spkBundles bs1.tr.mst.hyb.base.opkEntries bundle
      set isId : Bool :=
        isFresh || ((findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB).isSome &&
          checkBundleSpkHonIdeal P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.spkBundles bundle && prov.2.2)
      set secrets := buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB)
        (P.x25519 ekASk bundle.ikB) (P.x25519 ekASk bundle.spkB)
        (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss
      have hSpqrSome : ∀ pqrKey, ∃ pqrStA spqrSalt? pqMsg,
          P.spqrInitSend pqrKey spqrCoins = some (pqrStA, spqrSalt?, pqMsg) := fun pqrKey => by
        have hS := hP.toWellFormedPrimitivesδ.spqrInitSend_some pqrKey spqrCoins
        cases hP0 : P.spqrInitSend pqrKey spqrCoins with
        | none => rw [hP0] at hS; cases hS
        | some triple => rcases triple with ⟨a, b0, c⟩; exact ⟨a, b0, c, rfl⟩
      cases hId : isId
      · simp only [hId, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] at hS1 hS2 ⊢
        refine evalHkdfOrRo_step_coupling' P h.ag.phase _ _ _ _ _ _ hS1 hS2
          (fun dk roC1' roC2' hS1 hS2 hPh' =>
            bind_step_le' (evalRootKdfOrRo true P bs1.tr.mst.hyb.base.rootRoCache dk.rootKey
              (P.x25519 ephASk bundle.spkB)) _ _ _ _ _ _ hS1 hS2
              (fun rRes _ hS1 hS2 => by
                rcases rRes with ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩
                rcases hSpqrSome dk.pqrKey with ⟨pqrStA, spqrSalt?, pqRatchetMsg, hSpqrEq⟩
                simp only [hSpqrEq, pure_bind] at hS1 hS2 ⊢
                have hFin := finishAuthM5Send_agree_step P srcSlot rkStar rkZero h.ag sid uEntry isFresh false
                  bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk)
                  prov.1 prov.2.1 prov.2.2 dk rk1 ck1_0 (P.chainKdfSeed ck1_0) (P.chainKdfNext ck1_0)
                  spqrSalt? pqRatchetMsg (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
                  (firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg)
                  (P.aeadEnc (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
                    (firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg)
                    (if isFresh then (if bs1.tr.mst.hyb.base.secb then m1 else m0) else m0))
                  (if isFresh then (if bs1.tr.mst.hyb.base.secb then m1 else m0) else m0)
                  roC1' roC2' rootRoCache' ((u.val, bundle.spkB) :: bs1.tr.sendRecs)
                  (dk.rootKey :: bs1.nonB2RootKeys) hPh'
                have hR12 := hFin.1; rw [hPrinEq] at hR12
                have hAg' := hFin.2; rw [hPrinEq] at hAg'
                rw [← hR12]
                exact h.dispatch _ _ _ (hS1 _ (by rw [mem_support_pure_iff])) (by rw [hR12]; exact hS2 _ (by rw [mem_support_pure_iff])) hAg'))
          (fun sr hSrSlot hSrMem hHitSr dk roC1' hS1 =>
            bind_zero_step' (evalRootKdfOrRo true P bs1.tr.mst.hyb.base.rootRoCache dk.rootKey
              (P.x25519 ephASk bundle.spkB)) _ _ _ hS1
              (fun rRes _ hS1 => by
                rcases rRes with ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩
                rcases hSpqrSome dk.pqrKey with ⟨pqrStA, spqrSalt?, pqRatchetMsg, hSpqrEq⟩
                simp only [hSpqrEq, pure_bind] at hS1 ⊢
                rcases authM5B2StepCore_preserves_inv b P hP true (some srcSlot) (pure rkStar) q
                  remT remRR remS remR bs1 h.inv1 h.roRootPos h.sendPos h.recvPos (hS1 _ (by rw [mem_support_pure_iff])) with
                  ⟨hI1', hSub1, _, _, _, _, _, _⟩
                set mk := P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?
                set ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
                set msgPlain := if isFresh then (if bs1.tr.mst.hyb.base.secb then m1 else m0) else m0
                set sessEntry : AuthInitiatorEntry S := {
                  sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                  peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
                  spkHonest := prov.1, opkHonest := prov.2.1, pqspkHonest := prov.2.2,
                  ekASk := ekASk, ephASk := ephASk, fresh := isFresh, challenged := isFresh && (m0 != m1) }
                set initRec : _root_.SignalPqxdh.Security.InitKemRecord S :=
                  { sid := sid, pqspkPk := bundle.pqspkB, kemCt := kemCt, kemSs := ss }
                set s_ideal : IdealAuthSession S := {
                  sid := sid, ikAPk := uEntry.ikAPk, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
                  peerOpkPk? := bundle.opkB?.map Prod.snd, ekAPk := P.x25519Base ekASk,
                  peerPqspkPk := bundle.pqspkB, kemCt := kemCt, ephAPk := P.x25519Base ephASk,
                  spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg, ad := ad,
                  aeadCt := P.aeadEnc mk ad msgPlain, msgPlain := msgPlain, drKey := dk, rk1 := rk1,
                  ck1_0 := ck1_0, mkSeed := P.chainKdfSeed ck1_0, ck1_1 := P.chainKdfNext ck1_0,
                  deriveMessageKeys := mk }
                have hFinF :
                    let fin := finishAuthM5Send P sid uEntry
                      (findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB)
                      isFresh false bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt
                      ephASk (P.x25519Base ephASk) prov.1 prov.2.1 prov.2.2 dk rk1 ck1_0
                      (P.chainKdfSeed ck1_0) (P.chainKdfNext ck1_0) spqrSalt? pqRatchetMsg
                      mk ad (P.aeadEnc mk ad msgPlain) msgPlain roC1' rootRoCache' bs1.tr.mst
                    fin.2.hyb.base.principals = bs1.tr.mst.hyb.base.principals ∧
                    fin.2.hyb.base.sessions = sessEntry :: bs1.tr.mst.hyb.base.sessions ∧
                    fin.2.hyb.initKemRecs = initRec :: bs1.tr.mst.hyb.initKemRecs := by
                  unfold finishAuthM5Send
                  cases findHonestPrincipal P bs1.tr.mst.hyb.base.principals bundle.ikB <;>
                    cases hOpk : bundle.opkB? <;> simp only [hOpk, sessEntry, initRec] <;> exact ⟨rfl, rfl, rfl⟩
                have hValidPeer := koskBundleOk_imp_validPeerKeys P bs1.tr.mst.hyb.base h.inv1.validKS.1 bundle hKosk
                have hVi' : ValidIdealAuthSession S P _ s_ideal sessEntry u.val uEntry kemCoins ss initRec :=
                  ⟨by rw [hFinF.2.1]; exact List.mem_cons_self .., rfl,
                   FgGapDh.length_of_mem_support_sampleScalar32 hek, rfl, rfl, rfl, rfl, rfl,
                   by rw [hFinF.1]; exact huMem, by rcases hSid with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl,
                   rfl, hEnc, by rw [hFinF.2.2]; exact List.mem_cons_self .., rfl, rfl, rfl,
                   hValidPeer.1, hValidPeer.2.1, hValidPeer.2.2⟩
                have hNC := srcPrin_uncorrupted_of_not_dead1 b P srcSlot h.dead1F h.ag.latF hSrSlot hSrMem
                have hAbOrDh := b2SrcRec_hit_by_nonIdealSend_imp_abort_or_badDh1 P hP b.q_total
                  bs1 _ h.inv1.validKS hI1'.validKS hSub1
                  (by have : S.N_send_tot ≤ S.N_dh := (by unfold Setup.N_dh; omega)
                      have := hI1'.sendRecsLen; omega)
                  (h.inv1.validB2Srcs sr hSrMem) (fun uE hF => hNC uE (by rw [hFinF.1] at hF; exact hF))
                  (by unfold koskBundleOk at hKosk; exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKosk).1).2)
                  rfl rfl rfl hVi'
                  (by unfold idealSessionSecrets; dsimp only [s_ideal, sessEntry]; rw [Option.map_map]; exact hHitSr)
                  (List.mem_cons_self ..) hId
                refine h.contDead _ _ hI1' ?_
                unfold dead1M5B2
                rcases hAbOrDh with hAb | hDh
                · simp [hAb]
                · simp [hDh]))
      · simp only [hId, ↓reduceIte, bind_assoc, pure_bind] at hS1 hS2 ⊢
        refine bind_step_le' sampleDRKey96 _ _ _ _ _ _ hS1 hS2 (fun dk _ hS1 hS2 => ?_)
        refine bind_step_le' sampleBytes32 _ _ _ _ _ _ hS1 hS2 (fun rk1 _ hS1 hS2 => ?_)
        refine bind_step_le' sampleBytes32 _ _ _ _ _ _ hS1 hS2 (fun ck1_0 _ hS1 hS2 => ?_)
        refine bind_step_le' sampleBytes32 _ _ _ _ _ _ hS1 hS2 (fun mkSeed _ hS1 hS2 => ?_)
        refine bind_step_le' sampleBytes32 _ _ _ _ _ _ hS1 hS2 (fun ck1_1 _ hS1 hS2 => ?_)
        rcases hSpqrSome dk.pqrKey with ⟨pqrStA, spqrSalt?, pqRatchetMsg, hSpqrEq⟩
        simp only [hSpqrEq, bind_assoc, pure_bind] at hS1 hS2 ⊢
        refine bind_step_le' sampleMessageKeys80 _ _ _ _ _ _ hS1 hS2 (fun mk _ hS1 hS2 => ?_)
        have hFin := finishAuthM5Send_agree_step P srcSlot rkStar rkZero h.ag sid uEntry isFresh true
          bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk)
          prov.1 prov.2.1 prov.2.2 dk rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk
          (firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg)
          (P.aeadEnc mk (firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg)
            (if isFresh then (if bs1.tr.mst.hyb.base.secb then m1 else m0) else m0))
          (if isFresh then (if bs1.tr.mst.hyb.base.secb then m1 else m0) else m0)
          bs1.tr.mst.hyb.base.roCache bs2.tr.mst.hyb.base.roCache bs1.tr.mst.hyb.base.rootRoCache
          bs1.tr.sendRecs bs1.nonB2RootKeys h.ag.phase
        have hR12 := hFin.1; rw [hPrinEq] at hR12
        have hAg' := hFin.2; rw [hPrinEq] at hAg'
        rw [← hR12]
        exact h.dispatch _ _ _ (hS1 _ (by rw [mem_support_pure_iff])) (by rw [hR12]; exact hS2 _ (by rw [mem_support_pure_iff])) hAg'

private abbrev RecvSchedTuple (S : Setup) :=
  Option (DRKey × Bytes × Bytes × Bytes) × List (Bytes × DRKey) ×
  List ((Bytes × Bytes) × (Bytes × Bytes)) × List ((SessionId S × Bytes) × (Bytes × Bytes)) ×
  List ((SessionId S × List.Vector UInt8 32) × MessageKeys)

private abbrev withRK {S : Setup} (bs : AuthM5B2TraceState S)
    (rKem : _root_.SignalPqxdh.Security.RecvKemRecord) : AuthM5B2TraceState S :=
  { bs with tr := { bs.tr with mst := { bs.tr.mst with
      hyb := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } } } }

/-- Unified schedule-level coupling for both `recvOPK` and `recvNoOPK`. -/
private theorem authM5B2RecvSched_coupling_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (q : AuthQuery S) (k : Fin S.N_id) (j : Fin S.N_recv)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (rKem : _root_.SignalPqxdh.Security.RecvKemRecord)
    (remT remRR remS remR : ℕ) (bs1 bs2 : AuthM5B2TraceState S)
    (cont1 cont2 : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (h : CoupleStepHyp b P srcSlot rkStar rkZero q remT remRR remS remR bs1 bs2 cont1 cont2)
    (hIsRecv : isAuthRecvQuery (.inr q))
    (hbMem : ((k.val, j.val), bEntry) ∈ bs1.tr.mst.hyb.base.spkBundles)
    (hKosk : koskSenderOk P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.advKeys msg.hdr.ikAPk = true)
    (hIkLen : msg.hdr.ikAPk.length = 32) (hEkLen : msg.hdr.ekAPk.length = 32)
    (hDh1Sec : P.x25519 bEntry.spkSk msg.hdr.ikAPk = FgGapDh.extractDh1 secrets)
    (fin1 fin2 : RecvSchedTuple S → AuthResponse × AuthM5State S)
    (respRecs1' : List AuthRespRecord)
    (hRespEq : respRecs1' =
      if (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true then
        { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs1.tr.respRecs
      else bs1.tr.respRecs)
    (hFinAg : ∀ res? roC1' roC2' rrc' irc' mkc' nb' srcs1' srcs2' hit1' hit2',
      PhaseRel srcSlot rkStar rkZero roC1' roC2' srcs1' →
      let f1 := fin1 (res?, roC1', rrc', irc', mkc')
      let f2 := fin2 (res?, roC2', rrc', irc', mkc')
      f1.1 = f2.1 ∧
      AgreeOffSrcRk srcSlot rkStar rkZero
        { tr := { bs1.tr with mst := f1.2, respRecs := respRecs1' }
          recvCount := bs1.recvCount + 1, nonB2RootKeys := nb',
          b2SrcRecs := srcs1', b2RootHitAtRec := hit1', b2SrcHitLatched := bs1.b2SrcHitLatched }
        { tr := { bs2.tr with mst := f2.2, respRecs := respRecs1' }
          recvCount := bs1.recvCount + 1, nonB2RootKeys := nb',
          b2SrcRecs := srcs2', b2RootHitAtRec := hit2', b2SrcHitLatched := bs2.b2SrcHitLatched })
    (hFinFields : ∀ tup,
      (fin1 tup).2.hyb.base.principals = bs1.tr.mst.hyb.base.principals ∧
      (fin1 tup).2.hyb.base.spkBundles = bs1.tr.mst.hyb.base.spkBundles ∧
      (fin1 tup).2.hyb.base.advKeys = bs1.tr.mst.hyb.base.advKeys)
    (hStepSup1 : ∀ sr1 ∈ support (evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkStar) P
        (withRK bs1 rKem) k.val j.val kEntry bEntry opkPk? secrets msg),
      let f1 := fin1 sr1.1
      (f1.1, { tr := { bs1.tr with mst := f1.2, respRecs := respRecs1' }
               recvCount := bs1.recvCount + 1, nonB2RootKeys := sr1.2.1,
               b2SrcRecs := sr1.2.2.1, b2RootHitAtRec := sr1.2.2.2,
               b2SrcHitLatched := bs1.b2SrcHitLatched }) ∈
      support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1))
    (hStepSup2 : ∀ sr2 ∈ support (evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkZero) P
        (withRK bs2 rKem) k.val j.val kEntry bEntry opkPk? secrets msg),
      let f2 := fin2 sr2.1
      (f2.1, { tr := { bs2.tr with mst := f2.2, respRecs := respRecs1' }
               recvCount := bs1.recvCount + 1, nonB2RootKeys := sr2.2.1,
               b2SrcRecs := sr2.2.2.1, b2RootHitAtRec := sr2.2.2.2,
               b2SrcHitLatched := bs2.b2SrcHitLatched }) ∈
      support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2)) :
    𝒟[(evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkStar) P
        (withRK bs1 rKem) k.val j.val kEntry bEntry opkPk? secrets msg >>= fun sr =>
      let f1 := fin1 sr.1
      cont1 (f1.1, { tr := { bs1.tr with mst := f1.2, respRecs := respRecs1' }
                     recvCount := bs1.recvCount + 1, nonB2RootKeys := sr.2.1,
                     b2SrcRecs := sr.2.2.1, b2RootHitAtRec := sr.2.2.2,
                     b2SrcHitLatched := bs1.b2SrcHitLatched }))] {true} ≤
    𝒟[(evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkZero) P
        (withRK bs2 rKem) k.val j.val kEntry bEntry opkPk? secrets msg >>= fun sr =>
      let f2 := fin2 sr.1
      cont2 (f2.1, { tr := { bs2.tr with mst := f2.2, respRecs := respRecs1' }
                     recvCount := bs1.recvCount + 1, nonB2RootKeys := sr.2.1,
                     b2SrcRecs := sr.2.2.1, b2RootHitAtRec := sr.2.2.2,
                     b2SrcHitLatched := bs2.b2SrcHitLatched }))] {true} := by
  have hPrinEq : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals := by rw [h.ag.base]
  have hRrcEq : bs2.tr.mst.hyb.base.rootRoCache = bs1.tr.mst.hyb.base.rootRoCache := by rw [h.ag.base]
  let wrap1 (sr : AuthM5B2RecvSchedRes S) : AuthResponse × AuthM5B2TraceState S :=
    let f1 := fin1 sr.1
    (f1.1, { tr := { bs1.tr with mst := f1.2, respRecs := respRecs1' }
             recvCount := bs1.recvCount + 1, nonB2RootKeys := sr.2.1,
             b2SrcRecs := sr.2.2.1, b2RootHitAtRec := sr.2.2.2,
             b2SrcHitLatched := bs1.b2SrcHitLatched })
  let wrap2 (sr : AuthM5B2RecvSchedRes S) : AuthResponse × AuthM5B2TraceState S :=
    let f2 := fin2 sr.1
    (f2.1, { tr := { bs2.tr with mst := f2.2, respRecs := respRecs1' }
             recvCount := bs1.recvCount + 1, nonB2RootKeys := sr.2.1,
             b2SrcRecs := sr.2.2.1, b2RootHitAtRec := sr.2.2.2,
             b2SrcHitLatched := bs2.b2SrcHitLatched })
  set P1 : AuthM5B2RecvSchedRes S → Prop :=
    fun sr => wrap1 sr ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1)
  set P2 : AuthM5B2RecvSchedRes S → Prop :=
    fun sr => wrap2 sr ∈ support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2)
  have hS1 : ∀ sr ∈ support (evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkStar) P
      (withRK bs1 rKem) k.val j.val kEntry bEntry opkPk? secrets msg), P1 sr := hStepSup1
  have hS2 : ∀ sr ∈ support (evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkZero) P
      (withRK bs2 rKem) k.val j.val kEntry bEntry opkPk? secrets msg), P2 sr := hStepSup2
  have hDispPure : ∀ res? roC1' roC2' rrc' irc' mkc' nb' srcs1' srcs2' hit1' hit2',
      PhaseRel srcSlot rkStar rkZero roC1' roC2' srcs1' →
      (∀ sr ∈ support (pure ((res?, roC1', rrc', irc', mkc'), nb', srcs1', hit1') : ProbComp _), P1 sr) →
      (∀ sr ∈ support (pure ((res?, roC2', rrc', irc', mkc'), nb', srcs2', hit2') : ProbComp _), P2 sr) →
      𝒟[pure ((res?, roC1', rrc', irc', mkc'), nb', srcs1', hit1') >>= fun sr => cont1 (wrap1 sr)] {true} ≤
      𝒟[pure ((res?, roC2', rrc', irc', mkc'), nb', srcs2', hit2') >>= fun sr => cont2 (wrap2 sr)] {true} := by
    intro res? roC1' roC2' rrc' irc' mkc' nb' srcs1' srcs2' hit1' hit2' hPh' h1 h2
    rw [pure_bind, pure_bind]
    have hF := hFinAg res? roC1' roC2' rrc' irc' mkc' nb' srcs1' srcs2' hit1' hit2' hPh'
    simpa only [wrap1, wrap2, ← hF.1] using
      h.dispatch _ _ _ (h1 _ (by rw [mem_support_pure_iff])) (by rw [hF.1]; exact h2 _ (by rw [mem_support_pure_iff])) hF.2
  change 𝒟[evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkStar) P
      (withRK bs1 rKem) k.val j.val kEntry bEntry opkPk? secrets msg >>= fun sr => cont1 (wrap1 sr)] {true} ≤
    𝒟[evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkZero) P
      (withRK bs2 rKem) k.val j.val kEntry bEntry opkPk? secrets msg >>= fun sr => cont2 (wrap2 sr)] {true}
  unfold evalAuthM5B2RecvSchedule at hS1 hS2 ⊢; dsimp only [withRK] at hS1 hS2 ⊢
  rw [← h.ag.idl, hPrinEq, hRrcEq, ← h.ag.irc, ← h.ag.mkc, ← h.ag.nb, ← h.ag.rc] at hS2 ⊢
  cases hMatch : bs1.tr.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    simp only [hMatch] at hS1 hS2; dsimp only at hS1 hS2 ⊢
    refine ite_step_le hS1 hS2
      (fun _ hS1 hS2 => hDispPure _ _ _ _ _ _ _ _ _ _ _ h.ag.phase hS1 hS2)
      (fun _ hS1 hS2 =>
        bind_step_le (evalIdealRootCache bs1.tr.mst.idealRootCache s.sid (P.x25519 bEntry.spkSk msg.ephAPk))
          _ _ _ _ _ _ hS1 hS2 (fun p _ hS1 hS2 => hDispPure none _ _ _ p.2 _ _ _ _ _ _ h.ag.phase hS1 hS2))
  | none =>
    simp only [hMatch] at hS1 hS2; dsimp only at hS1 hS2 ⊢
    cases hB2 : (findHonestPrincipal P bs1.tr.mst.hyb.base.principals msg.hdr.ikAPk).bind
        (fun (sIdx, sEntry) => if !sEntry.corrupted then some sIdx else none) with
    | none =>
      simp only [hB2] at hS1 hS2; unfold evalAuthM5B2RecvNonB2 at hS1 hS2 ⊢; dsimp only at hS1 hS2 ⊢
      rw [hRrcEq] at hS2 ⊢
      refine evalHkdfOrRo_step_coupling P h.ag.phase _ _ _ _ _ _ hS1 hS2
        (fun dk roC1' roC2' hS1 hS2 hPh' =>
          bind_step_le (evalRootKdfOrRo true P bs1.tr.mst.hyb.base.rootRoCache dk.rootKey
            (P.x25519 bEntry.spkSk msg.ephAPk)) _ _ _ _ _ _ hS1 hS2 (fun rRes _ hS1 hS2 =>
            hDispPure _ roC1' roC2' rRes.2 _ _ (dk.rootKey :: bs1.nonB2RootKeys) _ _ _ _ hPh' hS1 hS2))
        (fun sr hSrSlot hSrMem hHitSr dk roC1' hS1 =>
          bind_zero_step (evalRootKdfOrRo true P bs1.tr.mst.hyb.base.rootRoCache dk.rootKey
            (P.x25519 bEntry.spkSk msg.ephAPk)) _ _ _ hS1 (fun rRes _ hS1 => by
              rw [pure_bind]
              rcases authM5B2StepCore_preserves_inv b P hP true (some srcSlot) (pure rkStar)
                q remT remRR remS remR bs1 h.inv1 h.roRootPos h.sendPos h.recvPos (hS1 _ (by rw [mem_support_pure_iff])) with
                ⟨hI1', hSub1, _, _, _, _, _, _⟩
              have hNC := srcPrin_uncorrupted_of_not_dead1 b P srcSlot h.dead1F h.ag.latF hSrSlot hSrMem
              have hRP := h.recvPos hIsRecv
              have hAbOrDh := b2SrcRec_hit_by_nonB2Recv_imp_abort_or_badDh1 P hP b.q_total
                bs1 h.inv1.validKS (by have := h.inv1.advKeyLen; omega)
                (by have : S.N_recv_tot ≤ S.N_sess_tot := (by unfold Setup.N_sess_tot; omega)
                    have := h.inv1.respRecsLen; omega)
                (h.inv1.validB2Srcs sr hSrMem) hNC hbMem hKosk hIkLen hB2 (hHitSr ▸ hDh1Sec)
              have hResp1Eq : respRecs1' =
                  { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs1.tr.respRecs := by
                rw [hRespEq, hIkLen, hEkLen]; rfl
              dsimp only [wrap1] at hSub1 ⊢
              refine h.contDead _ _ hI1' ?_
              unfold dead1M5B2
              rcases hAbOrDh with hAb | hDh
              · simp [isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSub1) hAb]
              · refine Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inr ?_)))
                rw [badAuthM5Dh1StrongLatched_of_fields_eq P b.q_total
                  (tr1 := { bs1.tr with mst := (fin1 _).2, respRecs := respRecs1' })
                  (tr2 := { bs1.tr with respRecs :=
                    { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs1.tr.respRecs })
                  (hFinFields _).1 (hFinFields _).2.1 (hFinFields _).2.2 rfl rfl hResp1Eq rfl]
                exact hDh))
    | some sIdx =>
      simp only [hB2] at hS1 hS2; dsimp only at hS1 hS2 ⊢
      rcases h.ag.phase with ⟨hRoEq, hNoSrc⟩ |
          ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩
      · rw [← hRoEq] at hS2 ⊢
        cases hRF : bs1.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
        | some p0 =>
          simp only [hRF] at hS1 hS2
          exact hDispPure none _ _ _ _ _ _ _ _ _ _ (Or.inl ⟨rfl, hNoSrc⟩) hS1 hS2
        | none =>
          simp only [hRF] at hS1 hS2
          refine ite_step_le hS1 hS2
            (fun hTgt hS1 hS2 => by
              have hSlotEq : bs1.recvCount = srcSlot := (Option.some.inj (beq_iff_eq.mp hTgt)).symm
              simp only [bind_assoc, pure_bind] at hS1 hS2 ⊢
              refine bind_step_le' sampleBytes32 _ _ _ _ _ _ hS1 hS2 (fun ck _ hS1 hS2 => ?_)
              refine bind_step_le' sampleBytes32 _ _ _ _ _ _ hS1 hS2 (fun pk _ hS1 hS2 => ?_)
              simp only [↓reduceIte] at hS1 hS2 ⊢
              let sr1 : AuthM5B2SrcRec :=
                { srcSlot := bs1.recvCount, uIdx := sIdx, bKey := (k.val, j.val),
                  secrets := secrets, rkStar := rkStar }
              let dk1 : DRKey := { rootKey := rkStar, chainKey := ck, pqrKey := pk }
              have hPh1 : PhaseRel srcSlot rkStar rkZero
                  ((secrets, dk1) :: bs1.tr.mst.hyb.base.roCache)
                  ((secrets, { dk1 with rootKey := rkZero }) :: bs1.tr.mst.hyb.base.roCache)
                  (sr1 :: bs1.b2SrcRecs) := by
                refine Or.inr ⟨sr1, dk1, hSlotEq, rfl, rfl, List.mem_cons_self .., ?_, ?_, ?_, ?_⟩
                · intro r hr hSl; rcases List.mem_cons.mp hr with rfl | hTl
                  · rfl
                  · exact False.elim (hNoSrc r hTl hSl)
                · intro s hs; rw [List.find?_cons, List.find?_cons]; dsimp only
                  rw [beq_eq_false_iff_ne.mpr (Ne.symm hs)]
                · rw [List.find?_cons]; dsimp only [sr1]; rw [beq_self_eq_true]
                · rw [List.find?_cons]; dsimp only [sr1]; rw [beq_self_eq_true]
              exact hDispPure none _ _ _ _ _ _ _ _ _ _ hPh1 hS1 hS2)
            (fun hTgtF hS1 hS2 => by
              have hSlotNe : bs1.recvCount ≠ srcSlot := fun hEq => by
                rw [hEq, beq_self_eq_true] at hTgtF; cases hTgtF
              refine bind_step_le sampleDRKey96 _ _ _ _ _ _ hS1 hS2 (fun dk _ hS1 hS2 => ?_)
              simp only [↓reduceIte] at hS1 hS2 ⊢
              let srNew : AuthM5B2SrcRec :=
                { srcSlot := bs1.recvCount, uIdx := sIdx, bKey := (k.val, j.val),
                  secrets := secrets, rkStar := dk.rootKey }
              have hNoSrc' : ∀ r ∈ srNew :: bs1.b2SrcRecs, r.srcSlot ≠ srcSlot :=
                fun r hr => by rcases List.mem_cons.mp hr with rfl | hTl; exact hSlotNe; exact hNoSrc r hTl
              exact hDispPure none _ _ _ _ _ _ _ _ _ _ (Or.inl ⟨rfl, hNoSrc'⟩) hS1 hS2)
      · have hSlotLt : srcSlot < bs1.recvCount := by
          rw [← hSrSlot]; exact (h.inv1.validB2Srcs sr hSrMem).1
        have hTgtF : (some srcSlot == some bs1.recvCount) = false :=
          beq_eq_false_iff_ne.mpr (fun hEq => by have := Option.some.inj hEq; omega)
        by_cases hHitSr : secrets = sr.secrets
        · rw [hHitSr] at hS1 hS2 ⊢; rw [hF1] at hS1 ⊢; rw [hF2] at hS2 ⊢
          simp only [↓reduceIte] at hS1 hS2 ⊢
          exact hDispPure none _ _ _ _ _ _ _ _ _ _
            (Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩) hS1 hS2
        · have hFEq := hOff secrets hHitSr; rw [← hFEq] at hS2 ⊢
          cases hRF : bs1.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
          | some p0 =>
            simp only [hRF] at hS1 hS2
            exact hDispPure none _ _ _ _ _ _ _ _ _ _
              (Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, hSrMem, hUniq, hOff, hF1, hF2⟩) hS1 hS2
          | none =>
            simp only [hRF, hTgtF, Bool.false_eq_true, ↓reduceIte] at hS1 hS2 ⊢
            refine bind_step_le sampleDRKey96 _ _ _ _ _ _ hS1 hS2 (fun dk _ hS1 hS2 => ?_)
            rcases roCache_find_cons_agree (dk := dk) hHitSr hOff hF1 hF2 with ⟨hOff', hF1', hF2'⟩
            let srNew : AuthM5B2SrcRec :=
              { srcSlot := bs1.recvCount, uIdx := sIdx, bKey := (k.val, j.val),
                secrets := secrets, rkStar := dk.rootKey }
            have hUniq' : ∀ r ∈ srNew :: bs1.b2SrcRecs,
                r.srcSlot = srcSlot → r = sr := fun r hr hSl => by
              rcases List.mem_cons.mp hr with rfl | hTl
              · dsimp only [srNew] at hSl; omega
              · exact hUniq r hTl hSl
            exact hDispPure none _ _ _ _ _ _ _ _ _ _
              (Or.inr ⟨sr, dkBase, hSrSlot, hSrRk, hDkRk, List.mem_cons_of_mem _ hSrMem, hUniq', hOff', hF1', hF2'⟩)
              hS1 hS2

/-- Unified step-level continuation coupling for `authM5B2RecvStep` (`recvOPK` and `recvNoOPK`). -/
private theorem authM5B2StepCore_coupling_recv_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (k : Fin S.N_id) (j : Fin S.N_recv) (slot : Fin S.N_opk ⊕ Fin S.N_no_opk) (msg : PreKeyMsg)
    (remT remRR remS remR : ℕ) (bs1 bs2 : AuthM5B2TraceState S)
    (q : AuthQuery S)
    (hq : q = match slot with | .inl o => .recvOPK k j o msg | .inr l => .recvNoOPK k j l msg)
    (cont1 cont2 : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (h : CoupleStepHyp b P srcSlot rkStar rkZero q remT remRR remS remR bs1 bs2 cont1 cont2) :
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1 >>= cont1] {true} ≤
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2 >>= cont2] {true} := by
  have hStepEq : ∀ samp bs, authM5B2StepCore true (some srcSlot) samp S P q bs =
      authM5B2RecvStep true (some srcSlot) samp P k j slot msg bs := fun _ _ => by
    subst hq; cases slot <;> rfl
  have hIsRecv : isAuthRecvQuery (.inr q) := by subst hq; cases slot <;> trivial
  have hUsedOPK : bs2.tr.mst.hyb.base.usedRecvOPK = bs1.tr.mst.hyb.base.usedRecvOPK := by rw [h.ag.base]
  have hUsedNoOPK : bs2.tr.mst.hyb.base.usedRecvNoOPK = bs1.tr.mst.hyb.base.usedRecvNoOPK := by rw [h.ag.base]
  have hPrinEq : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals := by rw [h.ag.base]
  have hSpkEq : bs2.tr.mst.hyb.base.spkBundles = bs1.tr.mst.hyb.base.spkBundles := by rw [h.ag.base]
  have hOpkEq : bs2.tr.mst.hyb.base.opkEntries = bs1.tr.mst.hyb.base.opkEntries := by rw [h.ag.base]
  have hAdvEq : bs2.tr.mst.hyb.base.advKeys = bs1.tr.mst.hyb.base.advKeys := by rw [h.ag.base]
  have hSeenEq : bs2.tr.mst.hyb.base.seenKyberBaseKeys = bs1.tr.mst.hyb.base.seenKyberBaseKeys := by rw [h.ag.base]
  set P1 : AuthResponse × AuthM5B2TraceState S → Prop :=
    fun x => x ∈ support (authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1)
  set P2 : AuthResponse × AuthM5B2TraceState S → Prop :=
    fun y => y ∈ support (authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2)
  have hS1 : ∀ x ∈ support (authM5B2RecvStep true (some srcSlot) (pure rkStar) P k j slot msg bs1), P1 x :=
    fun x hx => by dsimp only [P1]; rw [hStepEq]; exact hx
  have hS2 : ∀ y ∈ support (authM5B2RecvStep true (some srcSlot) (pure rkZero) P k j slot msg bs2), P2 y :=
    fun y hy => by dsimp only [P2]; rw [hStepEq]; exact hy
  let respRecs1' :=
    if (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true then
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs1.tr.respRecs
    else bs1.tr.respRecs
  let bs1E : AuthM5B2TraceState S :=
    { bs1 with tr := { bs1.tr with respRecs := respRecs1' }, recvCount := bs1.recvCount + 1 }
  let bs2E : AuthM5B2TraceState S :=
    { bs2 with tr := { bs2.tr with respRecs := respRecs1' }, recvCount := bs1.recvCount + 1 }
  have hEarly : (∀ x ∈ support (pure (.noneResp, bs1E) : ProbComp _), P1 x) →
      (∀ y ∈ support (pure (.noneResp, bs2E) : ProbComp _), P2 y) →
      𝒟[pure (.noneResp, bs1E) >>= cont1] {true} ≤ 𝒟[pure (.noneResp, bs2E) >>= cont2] {true} :=
    fun h1 h2 => by
      rw [pure_bind, pure_bind]
      exact h.dispatch .noneResp bs1E bs2E (h1 _ (by rw [mem_support_pure_iff])) (h2 _ (by rw [mem_support_pure_iff])) { h.ag with rc := rfl, rsp := rfl }
  rw [hStepEq, hStepEq]; unfold authM5B2RecvStep at hS1 hS2 ⊢; dsimp only at hS1 hS2 ⊢
  rw [← h.ag.rsp, ← h.ag.rc, hUsedOPK, hUsedNoOPK, hPrinEq, hSpkEq, hOpkEq, hAdvEq, hSeenEq] at hS2 ⊢
  refine ite_step_le hS1 hS2 (fun _ => hEarly) (fun h1F hS1 hS2 => ?_)
  have hHdrOk : msg.hdr.ikAPk.length = 32 ∧ msg.hdr.ekAPk.length = 32 := by
    simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h1F; exact ⟨h1F.1.1.2, h1F.1.2⟩
  refine ite_step_le hS1 hS2 (fun _ => hEarly) (fun _ hS1 hS2 => ?_)
  refine ite_step_le hS1 hS2 (fun _ => hEarly) (fun h3F hS1 hS2 => ?_)
  have hKosk : koskSenderOk P bs1.tr.mst.hyb.base.principals bs1.tr.mst.hyb.base.advKeys msg.hdr.ikAPk = true := by
    simpa only [Bool.not_eq_false'] using h3F
  cases hFK : bs1.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => simp only [hFK] at hS1 hS2; exact hEarly hS1 hS2
  | some pk =>
    simp only [hFK] at hS1 hS2
    cases hFB : bs1.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => simp only [hFB] at hS1 hS2; exact hEarly hS1 hS2
    | some pb =>
      simp only [hFB] at hS1 hS2; rcases pk with ⟨_, kEntry⟩; rcases pb with ⟨bIdx, bEntry⟩
      dsimp only at hS1 hS2 ⊢
      have hbEq : bIdx = (k.val, j.val) :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) => x.1 == (k.val, j.val)) hFB)
      subst hbEq; have hbMem := List.mem_of_find?_eq_some hFB
      let post (opkPk? dh4? : Option Bytes)
          (finFn : List (ℕ × UInt32 × UInt32 × Bytes) → AuthHybridState S →
            RecvSchedTuple S → AuthResponse × AuthM5State S)
          (samp : ProbComp Bytes) (bs : AuthM5B2TraceState S) :
          ProbComp (AuthResponse × AuthM5B2TraceState S) :=
        if !(checkAndMarkKyberBaseKeySeen bs1.tr.mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
            !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
          pure (.noneResp, { bs with tr := { bs.tr with respRecs := respRecs1' }, recvCount := bs1.recvCount + 1 })
        else match P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | some ss =>
          let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
            { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk,
              kemCt := msg.hdr.kemCt, kemSs := ss }
          let hstDec := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
          let bsDec := { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDec } } }
          let secrets := buildSecrets (P.x25519 bEntry.spkSk msg.hdr.ikAPk)
            (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk) (P.x25519 bEntry.spkSk msg.hdr.ekAPk) dh4? ss
          evalAuthM5B2RecvSchedule true (some srcSlot) samp P bsDec k.val j.val kEntry bEntry
            opkPk? secrets msg >>= fun sr =>
          let ut' := (checkAndMarkKyberBaseKeySeen bs1.tr.mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2
          let f := finFn ut' hstDec sr.1
          pure (f.1, { tr := { bs.tr with mst := f.2, respRecs := respRecs1' }
                       recvCount := bs1.recvCount + 1, nonB2RootKeys := sr.2.1,
                       b2SrcRecs := sr.2.2.1, b2RootHitAtRec := sr.2.2.2,
                       b2SrcHitLatched := bs.b2SrcHitLatched })
        | none => pure (.noneResp, { bs with tr := { bs.tr with respRecs := respRecs1' }, recvCount := bs1.recvCount + 1 })
      have hAfterOpk : ∀ (opkPk? dh4? : Option Bytes) finFn e1 e2,
          e1 = post opkPk? dh4? finFn (pure rkStar) bs1 →
          e2 = post opkPk? dh4? finFn (pure rkZero) bs2 →
          (∀ x ∈ support e1, P1 x) → (∀ y ∈ support e2, P2 y) →
          (∀ ut' rKem res? roC1' roC2' rrc' irc' mkc' nb' srcs1' srcs2' hit1' hit2',
            PhaseRel srcSlot rkStar rkZero roC1' roC2' srcs1' →
            let f1 := finFn ut' { bs1.tr.mst.hyb with recvKemRecs := rKem :: bs1.tr.mst.hyb.recvKemRecs } (res?, roC1', rrc', irc', mkc')
            let f2 := finFn ut' { bs2.tr.mst.hyb with recvKemRecs := rKem :: bs2.tr.mst.hyb.recvKemRecs } (res?, roC2', rrc', irc', mkc')
            f1.1 = f2.1 ∧
            AgreeOffSrcRk srcSlot rkStar rkZero
              { tr := { bs1.tr with mst := f1.2, respRecs := respRecs1' }
                recvCount := bs1.recvCount + 1, nonB2RootKeys := nb',
                b2SrcRecs := srcs1', b2RootHitAtRec := hit1', b2SrcHitLatched := bs1.b2SrcHitLatched }
              { tr := { bs2.tr with mst := f2.2, respRecs := respRecs1' }
                recvCount := bs1.recvCount + 1, nonB2RootKeys := nb',
                b2SrcRecs := srcs2', b2RootHitAtRec := hit2', b2SrcHitLatched := bs2.b2SrcHitLatched }) →
          (∀ ut' rKem tup,
            let f1 := finFn ut' { bs1.tr.mst.hyb with recvKemRecs := rKem :: bs1.tr.mst.hyb.recvKemRecs } tup
            f1.2.hyb.base.principals = bs1.tr.mst.hyb.base.principals ∧
            f1.2.hyb.base.spkBundles = bs1.tr.mst.hyb.base.spkBundles ∧
            f1.2.hyb.base.advKeys = bs1.tr.mst.hyb.base.advKeys) →
          𝒟[e1 >>= cont1] {true} ≤ 𝒟[e2 >>= cont2] {true} := by
        intro opkPk? dh4? finFn _ _ he1 he2 hP1 hP2 hFinAg0 hFinF0
        rw [he1] at hP1 ⊢; rw [he2] at hP2 ⊢; dsimp only [post] at hP1 hP2 ⊢
        refine ite_step_le hP1 hP2 (fun _ => hEarly) (fun _ hP1 hP2 => ?_)
        cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => simp only [hDec] at hP1 hP2; exact hEarly hP1 hP2
        | some ss =>
          simp only [hDec] at hP1 hP2; dsimp only at hP1 hP2 ⊢
          simp only [bind_assoc, pure_bind]
          set rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
            { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk,
              kemCt := msg.hdr.kemCt, kemSs := ss }
          set ut' := (checkAndMarkKyberBaseKeySeen bs1.tr.mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2
          exact authM5B2RecvSched_coupling_le b P hP srcSlot rkStar rkZero q k j kEntry bEntry opkPk?
            (buildSecrets (P.x25519 bEntry.spkSk msg.hdr.ikAPk) (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk)
              (P.x25519 bEntry.spkSk msg.hdr.ekAPk) dh4? ss)
            msg rKem remT remRR remS remR bs1 bs2 cont1 cont2 h hIsRecv hbMem hKosk hHdrOk.1 hHdrOk.2
            (extractDh1_buildSecrets (hP.toWellFormedPrimitivesδ.x25519_len bEntry.spkSk msg.hdr.ikAPk)).symm
            (finFn ut' { bs1.tr.mst.hyb with recvKemRecs := rKem :: bs1.tr.mst.hyb.recvKemRecs })
            (finFn ut' { bs2.tr.mst.hyb with recvKemRecs := rKem :: bs2.tr.mst.hyb.recvKemRecs })
            respRecs1' rfl (hFinAg0 ut' rKem) (hFinF0 ut' rKem)
            (fun sr1 hSr1 => hP1 _ (by rw [MonadAttach.mem_support_bind]; exact ⟨sr1, hSr1, by simp⟩))
            (fun sr2 hSr2 => hP2 _ (by rw [MonadAttach.mem_support_bind]; exact ⟨sr2, hSr2, by simp⟩))
      cases slot with
      | inl o =>
        dsimp only at hS1 hS2 ⊢
        cases hFO : bs1.tr.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => simp only [hFO] at hS1 hS2; exact hEarly hS1 hS2
        | some po =>
          simp only [hFO] at hS1 hS2; dsimp only at hS1 hS2 ⊢
          by_cases h4 : po.2.consumed = true
          · simp only [h4, ↓reduceIte] at hS1 hS2 ⊢; exact hEarly hS1 hS2
          · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at hS1 hS2 ⊢
            refine hAfterOpk (some po.2.opkPk) (some (P.x25519 po.2.opkSk msg.hdr.ekAPk))
              (fun ut hstD sr => finishAuthM5RecvOPK false P k j o kEntry bEntry po.2 ut msg hstD sr)
              _ _
              (by dsimp only [post]
                  by_cases hC : (!(checkAndMarkKyberBaseKeySeen bs1.tr.mst.hyb.base.seenKyberBaseKeys k.val
                      msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
                      !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
                  · simp only [hC, ↓reduceIte]; rfl
                  · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]
                    cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt <;> rfl)
              (by dsimp only [post]; rw [← h.ag.rsp, ← h.ag.rc]
                  by_cases hC : (!(checkAndMarkKyberBaseKeySeen bs1.tr.mst.hyb.base.seenKyberBaseKeys k.val
                      msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
                      !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
                  · simp only [hC, ↓reduceIte]; rfl
                  · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]
                    cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt <;> rfl)
              hS1 hS2 ?_ ?_
            · intro _ _ res? _ _ _ _ _ _ _ _ _ _ hPh'
              dsimp only; unfold finishAuthM5RecvOPK; dsimp only; rw [h.ag.base, h.ag.init, h.ag.recv, h.ag.idl]
              cases res? with
              | none => exact ⟨rfl, ⟨h.ag.latF, rfl, rfl, h.ag.advRo, h.ag.snd, rfl, h.ag.latD, rfl, rfl, rfl, rfl, rfl, rfl, hPh'⟩⟩
              | some _ => cases findHonestPrincipal P bs1.tr.mst.hyb.base.principals msg.hdr.ikAPk with
                | none => exact ⟨rfl, ⟨h.ag.latF, rfl, rfl, h.ag.advRo, h.ag.snd, rfl, h.ag.latD, rfl, rfl, rfl, rfl, rfl, rfl, hPh'⟩⟩
                | some sp => dsimp only; cases (!sp.2.corrupted) <;>
                    exact ⟨rfl, ⟨h.ag.latF, rfl, rfl, h.ag.advRo, h.ag.snd, rfl, h.ag.latD, rfl, rfl, rfl, rfl, rfl, rfl, hPh'⟩⟩
            · intro _ _ ⟨res?, _, _, _, _⟩; dsimp only; unfold finishAuthM5RecvOPK; dsimp only
              cases res? with
              | none => exact ⟨rfl, rfl, rfl⟩
              | some _ => cases findHonestPrincipal P bs1.tr.mst.hyb.base.principals msg.hdr.ikAPk with
                | none => exact ⟨rfl, rfl, rfl⟩ | some sp => dsimp only; cases (!sp.2.corrupted) <;> exact ⟨rfl, rfl, rfl⟩
      | inr l =>
        dsimp only at hS1 hS2 ⊢
        refine hAfterOpk none none
          (fun ut hstD sr => finishAuthM5RecvNoOPK false P k j l kEntry bEntry ut msg hstD sr)
          _ _
          (by dsimp only [post]
              by_cases hC : (!(checkAndMarkKyberBaseKeySeen bs1.tr.mst.hyb.base.seenKyberBaseKeys k.val
                  msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
                  !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
              · simp only [hC, ↓reduceIte]; rfl
              · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]
                cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt <;> rfl)
          (by dsimp only [post]; rw [← h.ag.rsp, ← h.ag.rc]
              by_cases hC : (!(checkAndMarkKyberBaseKeySeen bs1.tr.mst.hyb.base.seenKyberBaseKeys k.val
                  msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
                  !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
              · simp only [hC, ↓reduceIte]; rfl
              · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]
                cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt <;> rfl)
          hS1 hS2 ?_ ?_
        · intro _ _ res? _ _ _ _ _ _ _ _ _ _ hPh'
          dsimp only; unfold finishAuthM5RecvNoOPK; dsimp only; rw [h.ag.base, h.ag.init, h.ag.recv, h.ag.idl]
          cases res? with
          | none => exact ⟨rfl, ⟨h.ag.latF, rfl, rfl, h.ag.advRo, h.ag.snd, rfl, h.ag.latD, rfl, rfl, rfl, rfl, rfl, rfl, hPh'⟩⟩
          | some _ => cases findHonestPrincipal P bs1.tr.mst.hyb.base.principals msg.hdr.ikAPk with
            | none => exact ⟨rfl, ⟨h.ag.latF, rfl, rfl, h.ag.advRo, h.ag.snd, rfl, h.ag.latD, rfl, rfl, rfl, rfl, rfl, rfl, hPh'⟩⟩
            | some sp => dsimp only; cases (!sp.2.corrupted) <;>
                exact ⟨rfl, ⟨h.ag.latF, rfl, rfl, h.ag.advRo, h.ag.snd, rfl, h.ag.latD, rfl, rfl, rfl, rfl, rfl, rfl, hPh'⟩⟩
        · intro _ _ ⟨res?, _, _, _, _⟩; dsimp only; unfold finishAuthM5RecvNoOPK; dsimp only
          cases res? with
          | none => exact ⟨rfl, rfl, rfl⟩
          | some _ => cases findHonestPrincipal P bs1.tr.mst.hyb.base.principals msg.hdr.ikAPk with
            | none => exact ⟨rfl, rfl, rfl⟩ | some sp => dsimp only; cases (!sp.2.corrupted) <;> exact ⟨rfl, rfl, rfl⟩

private theorem authM5B2StepCore_coupling_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes)
    (q : AuthQuery S) (remT remRR remS remR : ℕ) (bs1 bs2 : AuthM5B2TraceState S)
    (hInv1 : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs1)
    (hInv2 : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs2)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (hDead1F : dead1M5B2 b P srcSlot bs1 = false)
    (hWin2F : win2M5B2 rkStar bs2 = false)
    (hAg : AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2)
    (cont1 cont2 : AuthResponse × AuthM5B2TraceState S → ProbComp Bool)
    (hContDead : ∀ r bs1',
      AuthM5B2RunInv S b P remT
        (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs1' →
      dead1M5B2 b P srcSlot bs1' = true →
      𝒟[cont1 (r, bs1')] {true} = 0)
    (hContWin : ∀ r bs2',
      AuthM5B2RunInv S b P remT
        (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs2' →
      win2M5B2 rkStar bs2' = true →
      𝒟[cont2 (r, bs2')] {true} = 1)
    (hContSync : ∀ r bs1' bs2',
      AuthM5B2RunInv S b P remT
        (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs1' →
      AuthM5B2RunInv S b P remT
        (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs2' →
      dead1M5B2 b P srcSlot bs1' = false →
      win2M5B2 rkStar bs2' = false →
      AgreeOffSrcRk srcSlot rkStar rkZero bs1' bs2' →
      𝒟[cont1 (r, bs1')] {true} ≤ 𝒟[cont2 (r, bs2')] {true}) :
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkStar) S P q bs1 >>= cont1] {true} ≤
    𝒟[authM5B2StepCore true (some srcSlot) (pure rkZero) S P q bs2 >>= cont2] {true} := by
  have hHyp : CoupleStepHyp b P srcSlot rkStar rkZero q remT remRR remS remR bs1 bs2 cont1 cont2 :=
    ⟨hInv1, hRoRootPos, hSendPos, hRecvPos, hDead1F, hAg, fun r bs1' bs2' hSup1 hSup2 hAg' => by
      have hI1' := (authM5B2StepCore_preserves_inv b P hP true (some srcSlot) (pure rkStar) q
        remT remRR remS remR bs1 hInv1 hRoRootPos hSendPos hRecvPos hSup1).1
      have hI2' := (authM5B2StepCore_preserves_inv b P hP true (some srcSlot) (pure rkZero) q
        remT remRR remS remR bs2 hInv2 hRoRootPos hSendPos hRecvPos hSup2).1
      cases hD1 : dead1M5B2 b P srcSlot bs1'
      · cases hW2 : win2M5B2 rkStar bs2'
        · exact hContSync r bs1' bs2' hI1' hI2' hD1 hW2 hAg'
        · rw [hContWin r bs2' hI2' hW2]; exact MeasureTheory.prob_le_one
      · rw [hContDead r bs1' hI1' hD1]; exact zero_le, hContDead⟩
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold authM5B2StepCore; dsimp only
    by_cases hOpt : bundle.opkB?.isNone = true
    · simp only [hOpt, ↓reduceIte, pure_bind]
      exact hHyp.dispatch .noneResp bs1 bs2
        (by unfold authM5B2StepCore; simp [hOpt]) (by unfold authM5B2StepCore; simp [hOpt]) hAg
    · simp only [hOpt, Bool.false_eq_true, ↓reduceIte]
      exact authM5B2StepCore_coupling_sendStep_le b P hP srcSlot rkStar rkZero
        (.sendOPK u i bundle m0 m1) (.sendOPK u i) u bundle m0 m1 (Or.inl ⟨i, rfl⟩)
        remT remRR remS remR bs1 bs2 cont1 cont2 hHyp
        (fun x hx => by unfold authM5B2StepCore; simp only [hOpt, Bool.false_eq_true, ↓reduceIte]; exact hx)
        (fun x hx => by unfold authM5B2StepCore; simp only [hOpt, Bool.false_eq_true, ↓reduceIte]; exact hx)
  | sendNoOPK u i bundle m0 m1 =>
    unfold authM5B2StepCore; dsimp only
    by_cases hOpt : bundle.opkB?.isSome = true
    · simp only [hOpt, ↓reduceIte, pure_bind]
      exact hHyp.dispatch .noneResp bs1 bs2
        (by unfold authM5B2StepCore; simp [hOpt]) (by unfold authM5B2StepCore; simp [hOpt]) hAg
    · simp only [hOpt, Bool.false_eq_true, ↓reduceIte]
      exact authM5B2StepCore_coupling_sendStep_le b P hP srcSlot rkStar rkZero
        (.sendNoOPK u i bundle m0 m1) (.sendNoOPK u i) u bundle m0 m1 (Or.inr ⟨i, rfl⟩)
        remT remRR remS remR bs1 bs2 cont1 cont2 hHyp
        (fun x hx => by unfold authM5B2StepCore; simp only [hOpt, Bool.false_eq_true, ↓reduceIte]; exact hx)
        (fun x hx => by unfold authM5B2StepCore; simp only [hOpt, Bool.false_eq_true, ↓reduceIte]; exact hx)
  | recvOPK k j o msg =>
    exact authM5B2StepCore_coupling_recv_le b P hP srcSlot rkStar rkZero k j (.inl o) msg
      remT remRR remS remR bs1 bs2 _ rfl cont1 cont2 hHyp
  | recvNoOPK k j l msg =>
    exact authM5B2StepCore_coupling_recv_le b P hP srcSlot rkStar rkZero k j (.inr l) msg
      remT remRR remS remR bs1 bs2 _ rfl cont1 cont2 hHyp
  | _ =>
    exact authM5B2StepCore_coupling_basic_le b P hP srcSlot rkStar rkZero _
      remT remRR remS remR bs1 bs2 cont1 cont2 hHyp hWin2F trivial

/-! ## Section 4: Stop-on-hit simulation coupling, `rkStar` integration, and union bound -/

private theorem authM5B2RunInv_mono {S : Setup} {b : QueryBudget} {P : Primitives}
    {remT remT' remRR remRR' remS remS' remR remR' : ℕ} {bs : AuthM5B2TraceState S}
    (hT : remT' ≤ remT) (hRR : remRR' ≤ remRR) (hS : remS' ≤ remS) (hR : remR' ≤ remR)
    (hInv : AuthM5B2RunInv S b P remT remRR remS remR bs) :
    AuthM5B2RunInv S b P remT' remRR' remS' remR' bs :=
  { hInv with
    advRoLen := by have := hInv.advRoLen; omega
    advKeyLen := by have := hInv.advKeyLen; omega
    sendRecsLen := by have := hInv.sendRecsLen; omega
    respRecsLen := by have := hInv.respRecsLen; omega
    recvCountLe := by have := hInv.recvCountLe; omega
    nonB2Len := by have := hInv.nonB2Len; omega }

private theorem simulateQ_b2Stop_preserves_inv {S : Setup} (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (lazyB2 : Bool)
    (targetSrc : Option ℕ) (sampRk : ProbComp Bytes) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S),
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT →
      OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR →
      OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS →
      OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR →
      AuthM5B2RunInv S b P remT remRR remS remR bs →
      ∀ x ∈ support ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplStop lazyB2 targetSrc sampRk S P) oa).run bs),
        AuthM5B2RunInv S b P 0 0 0 0 x.2 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro remT remRR remS remR bs _ _ _ _ hInv x hx
    rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hx; subst hx
    exact authM5B2RunInv_mono (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hInv
  | query_bind t mx ih =>
    intro remT remRR remS remR bs hT hRR hS hR hInv x hx
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hT hRR hS hR
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨u, _, hx⟩
      have hT' := hT.2 u; have hRR' := hRR.2 u; have hS' := hS.2 u; have hR' := hR.2 u
      simp only [isGameQuery, isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery,
        Bool.false_eq_true, ↓reduceIte] at hT' hRR' hS' hR'
      exact ih u remT remRR remS remR bs hT' hRR' hS' hR' hInv x hx
    · rw [simulateQ_run_query_inr, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨r, bs'⟩, hStep, hx⟩
      have hTPos : 0 < remT := hT.1.resolve_left (fun h => h rfl)
      obtain ⟨remT', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remT ≠ 0)
      have hT' := hT.2 r; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
      simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
      have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ), (n - if Q then 1 else 0) = if Q then n - 1 else n :=
        fun _ _ _ => by split_ifs <;> omega
      dsimp only [pqxdhAuthM5B2ImplStop, StateT.run_mk] at hStep; unfold authM5B2StepStop at hStep
      by_cases hStop : (!bs.b2RootHitAtRec.isEmpty) = true
      · simp only [hStop, ↓reduceIte, mem_support_pure_iff] at hStep
        injection hStep with _ hBsEq; subst hBsEq
        exact ih r remT' _ _ _ bs' hT' (hRR.2 r) (hS.2 r) (hR.2 r)
          (authM5B2RunInv_mono (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) hInv) x hx
      · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hStep
        have hInv' := (authM5B2StepCore_preserves_inv b P hP lazyB2 targetSrc sampRk gq
          remT' remRR remS remR bs hInv (fun h => hRR.1.resolve_left (fun hn => hn h))
          (fun h => hS.1.resolve_left (fun hn => hn h)) (fun h => hR.1.resolve_left (fun hn => hn h)) hStep).1
        rw [hSubIf, hSubIf, hSubIf] at hInv'
        exact ih r remT' _ _ _ bs' hT' (hRR.2 r) (hS.2 r) (hR.2 r) hInv' x hx

private theorem simulateQ_b2_stop_const_of_stopped {S : Setup} (lazyB2 : Bool)
    (targetSrc : Option ℕ) (sampRk : ProbComp Bytes) (P : Primitives) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (bs : AuthM5B2TraceState S),
      (!bs.b2RootHitAtRec.isEmpty) = true →
      ∀ x ∈ support ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplStop lazyB2 targetSrc sampRk S P) oa).run bs),
        x.2 = bs := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro bs _ x hx
    rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hx; subst hx; rfl
  | query_bind t mx ih =>
    intro bs hStop x hx
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨u, _, hx⟩
      exact ih u bs hStop x hx
    · rw [simulateQ_run_query_inr, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨r, bs'⟩, hStep, hx⟩
      dsimp only [pqxdhAuthM5B2ImplStop, StateT.run_mk] at hStep
      unfold authM5B2StepStop at hStep; simp only [hStop, ↓reduceIte, mem_support_pure_iff] at hStep
      injection hStep with _ hBsEq; subst hBsEq; exact ih r bs' hStop x hx

private theorem evalDist_sim1_stop_eq_zero_of_dead1 {S : Setup} (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar : Bytes) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S),
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT →
      OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR →
      OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS →
      OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR →
      AuthM5B2RunInv S b P remT remRR remS remR bs →
      dead1M5B2 b P srcSlot bs = true →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplStop true (some srcSlot) (pure rkStar) S P) oa).run bs >>=
        fun p => pure (obs1M5B2 b P srcSlot p.2)] {true} = 0 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro remT remRR remS remR bs _ _ _ _ hInv hDead
    rw [simulateQ_pure, StateT.run_pure, pure_bind, obs1M5B2_eq_false_of_dead1 b P srcSlot _ _ _ _ _ hInv hDead]; simp
  | query_bind t mx ih =>
    intro remT remRR remS remR bs hT hRR hS hR hInv hDead
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hT hRR hS hR
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl, bind_assoc]
      refine evalDist_bind_true_eq_zero_of_support ($ᵗ Fin (uq + 1)) _ (fun u _ => ?_)
      have hT' := hT.2 u; have hRR' := hRR.2 u; have hS' := hS.2 u; have hR' := hR.2 u
      simp only [isGameQuery, isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery,
        Bool.false_eq_true, ↓reduceIte] at hT' hRR' hS' hR'
      exact ih u remT remRR remS remR bs hT' hRR' hS' hR' hInv hDead
    · rw [simulateQ_run_query_inr, bind_assoc]
      have hTPos : 0 < remT := hT.1.resolve_left (fun h => h rfl)
      obtain ⟨remT', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remT ≠ 0)
      have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ), (n - if Q then 1 else 0) = if Q then n - 1 else n :=
        fun _ _ _ => by split_ifs <;> omega
      dsimp only [pqxdhAuthM5B2ImplStop, StateT.run_mk]; unfold authM5B2StepStop
      by_cases hStop : (!bs.b2RootHitAtRec.isEmpty) = true
      · simp only [hStop, ↓reduceIte, pure_bind]
        have hT' := hT.2 .noneResp; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
        simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
        exact ih .noneResp remT' _ _ _ bs hT' (hRR.2 _) (hS.2 _) (hR.2 _)
          (authM5B2RunInv_mono (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega) hInv) hDead
      · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
        refine evalDist_bind_true_eq_zero_of_support _ _ (fun x hx => ?_)
        rcases authM5B2StepCore_preserves_inv b P hP true (some srcSlot) (pure rkStar) gq
          remT' remRR remS remR bs hInv
          (fun h => hRR.1.resolve_left (fun hn => hn h))
          (fun h => hS.1.resolve_left (fun hn => hn h))
          (fun h => hR.1.resolve_left (fun hn => hn h)) hx with
          ⟨hI', _, _, hSrcSub, _, hAb1, hDh1, _⟩
        have hD' : dead1M5B2 b P srcSlot x.2 = true := by
          unfold dead1M5B2 at hDead ⊢
          rcases Bool.or_eq_true_iff.mp hDead with h12 | h3
          · rcases Bool.or_eq_true_iff.mp h12 with hAb | hDh
            · simp [hAb1 hAb]
            · simp [hDh1 hDh]
          · simp [isSrcPrinCorruptedAndUnlatched_mono_step b P true (some srcSlot) (pure rkStar) srcSlot gq
              remT' remRR remS remR bs hInv hx hSrcSub h3]
        rw [hSubIf, hSubIf, hSubIf] at hI'
        have hT' := hT.2 x.1; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
        simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
        exact ih x.1 remT' _ _ _ x.2 hT' (hRR.2 x.1) (hS.2 x.1) (hR.2 x.1) hI' hD'

private theorem simulateQ_b2_stop_coupling_le {S : Setup} (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (srcSlot : ℕ) (rkStar rkZero : Bytes) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (remT remRR remS remR : ℕ) (bs1 bs2 : AuthM5B2TraceState S),
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT →
      OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR →
      OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS →
      OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR →
      AuthM5B2RunInv S b P remT remRR remS remR bs1 →
      AuthM5B2RunInv S b P remT remRR remS remR bs2 →
      dead1M5B2 b P srcSlot bs1 = false →
      win2M5B2 rkStar bs2 = false →
      AgreeOffSrcRk srcSlot rkStar rkZero bs1 bs2 →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplStop true (some srcSlot) (pure rkStar) S P) oa).run bs1 >>=
        fun p => pure (obs1M5B2 b P srcSlot p.2)] {true} ≤
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplCore true (some srcSlot) (pure rkZero) S P) oa).run bs2 >>=
        fun p => pure (win2M5B2 rkStar p.2)] {true} := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro remT remRR remS remR bs1 bs2 _ _ _ _ _ _ _ hWinF hAg
    rw [simulateQ_pure, StateT.run_pure, pure_bind, simulateQ_pure, StateT.run_pure, pure_bind]
    rw [obs1M5B2_eq_false_of_agree_not_win2 b P srcSlot rkStar rkZero hWinF hAg]; simp
  | query_bind t mx ih =>
    intro remT remRR remS remR bs1 bs2 hT hRR hS hR hInv1 hInv2 hDeadF hWinF hAg
    by_cases hStop : (!bs1.b2RootHitAtRec.isEmpty) = true
    · have hZero :
          𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                (StateT (AuthM5B2TraceState S) ProbComp) +
              pqxdhAuthM5B2ImplStop true (some srcSlot) (pure rkStar) S P)
              (liftM (OracleSpec.query t) >>= mx)).run bs1 >>=
            fun p => pure (obs1M5B2 b P srcSlot p.2)] {true} = 0 :=
        evalDist_bind_true_eq_zero_of_support _ _ (fun x hx => by
          rw [simulateQ_b2_stop_const_of_stopped true (some srcSlot) (pure rkStar) P _ bs1 hStop x hx,
            obs1M5B2_eq_false_of_agree_not_win2 b P srcSlot rkStar rkZero hWinF hAg]; simp)
      rw [hZero]; exact zero_le
    · rw [OracleComp.isQueryBoundP_query_bind_iff] at hT hRR hS hR
      rcases hT with ⟨hT0, hTCont⟩; rcases hRR with ⟨hRR0, hRRCont⟩
      rcases hS with ⟨hS0, hSCont⟩; rcases hR with ⟨hR0, hRCont⟩
      rcases t with uq | gq
      · rw [simulateQ_run_query_inl, simulateQ_run_query_inl, bind_assoc, bind_assoc]
        refine evalDist_bind_true_le_of_support ($ᵗ Fin (uq + 1)) _ _ (fun u _ => ?_)
        have hT' := hTCont u; have hRR' := hRRCont u; have hS' := hSCont u; have hR' := hRCont u
        simp only [isGameQuery, isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery,
          Bool.false_eq_true, ↓reduceIte] at hT' hRR' hS' hR'
        exact ih u remT remRR remS remR bs1 bs2 hT' hRR' hS' hR' hInv1 hInv2 hDeadF hWinF hAg
      · rw [simulateQ_run_query_inr, simulateQ_run_query_inr, bind_assoc, bind_assoc]
        have hTPos : 0 < remT := hT0.resolve_left (fun h => h rfl)
        obtain ⟨remT', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remT ≠ 0)
        have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ), (n - if Q then 1 else 0) = if Q then n - 1 else n :=
          fun _ _ _ => by split_ifs <;> omega
        have hStepEq : (pqxdhAuthM5B2ImplStop true (some srcSlot) (pure rkStar) S P gq).run bs1 =
            authM5B2StepCore true (some srcSlot) (pure rkStar) S P gq bs1 := by
          dsimp only [pqxdhAuthM5B2ImplStop, StateT.run_mk]; unfold authM5B2StepStop
          simp only [Bool.eq_false_iff.mpr hStop, Bool.false_eq_true, ↓reduceIte]
        rw [hStepEq]; dsimp only [pqxdhAuthM5B2ImplCore]
        exact authM5B2StepCore_coupling_le b P hP srcSlot rkStar rkZero gq remT' remRR remS remR
          bs1 bs2 hInv1 hInv2
          (fun h => hRR0.resolve_left (fun hn => hn h))
          (fun h => hS0.resolve_left (fun hn => hn h))
          (fun h => hR0.resolve_left (fun hn => hn h))
          hDeadF hWinF hAg _ _
          (fun r bs1' hI1' hD1 => by
            rw [hSubIf, hSubIf, hSubIf] at hI1'
            have hT' := hTCont r; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
            simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
            exact evalDist_sim1_stop_eq_zero_of_dead1 b P hP srcSlot rkStar (mx r) remT' _ _ _ bs1'
              hT' (hRRCont r) (hSCont r) (hRCont r) hI1' hD1)
          (fun r bs2' hI2' hW2 => by
            rw [hSubIf, hSubIf, hSubIf] at hI2'
            have hT' := hTCont r; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
            simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
            exact evalDist_sim2_eq_one_of_win2 b P hP srcSlot rkStar rkZero (mx r) remT' _ _ _ bs2'
              hT' (hRRCont r) (hSCont r) (hRCont r) hI2' hW2)
          (fun r bs1' bs2' hI1' hI2' hD1 hW2 hAg' => by
            rw [hSubIf, hSubIf, hSubIf] at hI1' hI2'
            have hT' := hTCont r; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
            simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
            exact ih r remT' _ _ _ bs1' bs2' hT' (hRRCont r) (hSCont r) (hRCont r) hI1' hI2' hD1 hW2 hAg')

private theorem prob_badRootHitB2StopFromSrc_le {S : Setup} {b : QueryBudget}
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) (srcSlot : ℕ) :
    𝒟[runAuthM5B2TraceStopCore true none sampleBytes32 S P A.1 >>= fun (_, _, bs) => pure (obs1M5B2 b P srcSlot bs)] {true} ≤
      ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256 := by
  let rkZero : Bytes := List.replicate 32 0
  change 𝒟[runAuthM5B2TraceStopLazy S P A.1 >>= fun p => pure (obs1M5B2 b P srcSlot p.2.2)] {true} ≤ _
  rw [← evalDist_runAuthM5B2TraceStopLazy_eq_preSample P A.1 srcSlot (fun p => pure (obs1M5B2 b P srcSlot p.2.2))]
  have hCoupled :
      𝒟[sampleBytes32 >>= fun rkStar =>
          runAuthM5B2TraceStopCore true (some srcSlot) (pure rkStar) S P A.1 >>= fun p =>
            pure (obs1M5B2 b P srcSlot p.2.2)] {true} ≤
      𝒟[sampleBytes32 >>= fun rkStar =>
          runAuthM5B2TraceCore true (some srcSlot) (pure rkZero) S P A.1 >>= fun p =>
            pure (win2M5B2 rkStar p.2.2)] {true} := by
    refine evalDist_bind_true_le_of_support sampleBytes32 _ _ (fun rkStar _ => ?_)
    unfold runAuthM5B2TraceStopCore runAuthM5B2TraceCore; simp only [bind_assoc, pure_bind]
    refine evalDist_bind_true_le_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
    have hDead0 : dead1M5B2 b P srcSlot (AuthM5B2TraceState.empty S secb) = false := by
      unfold dead1M5B2 isAuthG3Abort hasEcPkCollisionAuth hasBadSigAuth hasKemPkCollisionAuth
        hasBadKemShCrAuth badAuthM5Dh1StrongLatched badAuthM5Dh1StrongLatchedAt
        badAuthM5Dh1StrongAt isSrcPrinCorruptedAndUnlatched
      simp [AuthM5B2TraceState.empty, AuthM5G4TraceState.empty, AuthM5State.empty,
        AuthHybridState.empty, AuthState.empty, allHonestEcPksAuth, allHonestKemPksAuth,
        hasDuplicateBytes, _root_.SignalPqxdh.Security.hasBadKemShCrRecords,
        HasAuthState.toAuthState, HasAuthState.toInitKemRecs, HasAuthState.toRecvKemRecs]
    exact simulateQ_b2_stop_coupling_le b P hP srcSlot rkStar rkZero A.1.run
      b.q_total b.q_roRoot S.N_send_tot S.N_recv_tot
      (AuthM5B2TraceState.empty S secb) (AuthM5B2TraceState.empty S secb)
      A.2.2.2.2.2.1 A.2.2.2.2.1 A.2.2.1 A.2.2.2.1
      (authM5B2RunInv_empty S b P secb) (authM5B2RunInv_empty S b P secb)
      hDead0 rfl (agreeOffSrcRk_empty S srcSlot rkStar rkZero secb)
  refine hCoupled.trans ?_
  rw [OracleComp.evalDist_bind_bind_swap sampleBytes32, evalDist_bind_true_eq_probExpect_c]
  refine probExpect_const_le_of_support _ _ _ (fun p hp => ?_)
  unfold runAuthM5B2TraceCore at hp
  rw [MonadAttach.mem_support_bind] at hp; rcases hp with ⟨secb, _, hp⟩
  rw [MonadAttach.mem_support_bind] at hp; rcases hp with ⟨⟨b', bsF⟩, hSim, hPure⟩
  rw [mem_support_pure_iff] at hPure; subst hPure
  have hInvF := (simulateQ_authM5B2ImplCore_preserves_inv b P hP true (some srcSlot) (pure rkZero)
    A.1.run b.q_total b.q_roRoot S.N_send_tot S.N_recv_tot (AuthM5B2TraceState.empty S secb)
    A.2.2.2.2.2.1 A.2.2.2.2.1 A.2.2.1 A.2.2.2.1 (authM5B2RunInv_empty S b P secb) (b', bsF) hSim).1
  have hLen : bsF.nonB2RootKeys.length ≤ b.q_roRoot + S.N_sess_tot := by
    have hL := hInvF.nonB2Len; dsimp only at hL; unfold Setup.N_sess_tot; omega
  have hAnyEq :
      (sampleBytes32 >>= fun rkStar => pure (win2M5B2 rkStar bsF)) =
      (sampleBytes32 >>= fun rkStar => pure (bsF.nonB2RootKeys.any (fun x => x == rkStar))) := by
    congr 1; funext rkStar; unfold win2M5B2; rw [contains_eq_any_beq]
  rw [hAnyEq]
  have hInv256 : ENNReal.ofReal (1 / (2 : ℝ) ^ 256) = 1 / (2 : ℝ≥0∞) ^ 256 := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
  calc 𝒟[sampleBytes32 >>= fun rkStar => pure (bsF.nonB2RootKeys.any (fun x => x == rkStar))] {true}
      ≤ (bsF.nonB2RootKeys.length : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) :=
        evalDist_sampleBytes32_any_leM5 bsF.nonB2RootKeys
    _ ≤ ((b.q_roRoot + S.N_sess_tot : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hLen) zero_le
    _ = ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256 := by
        rw [hInv256, Nat.cast_add, mul_one_div]

/-- Stop-on-hit Type-(b2) bad-root-collision bound with the monotone `badAuthM5Dh1StrongLatched`
    guard: freezing on the first hit avoids any post-hit abort masking. -/
theorem prob_b2RootHitStopStrong_le {S : Setup} {b : QueryBudget} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[runAuthM5B2TraceStop S P A.1 >>= fun (_, _, bs) =>
        pure (!isAuthG3Abort P bs.tr.mst.hyb &&
              !badAuthM5Dh1StrongLatched P b.q_total bs.tr &&
              !bs.b2RootHitAtRec.isEmpty)] {true} ≤
      (S.N_recv_tot : ℝ≥0∞) * ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256 := by
  have hToLazy := evalDist_runAuthM5B2TraceStop_eq_lazy P A.1
    (fun p => pure (!isAuthG3Abort P p.2.2.tr.mst.hyb &&
      !badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr && !p.2.2.b2RootHitAtRec.isEmpty))
    (fun _ _ _ _ _ => rfl)
  change 𝒟[runAuthM5B2TraceStop S P A.1 >>= fun p =>
      pure (!isAuthG3Abort P p.2.2.tr.mst.hyb &&
        !badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr && !p.2.2.b2RootHitAtRec.isEmpty)] {true} ≤ _
  rw [hToLazy]
  have hUnion :
      𝒟[runAuthM5B2TraceStopCore true none sampleBytes32 S P A.1 >>= fun p =>
          pure (!isAuthG3Abort P p.2.2.tr.mst.hyb &&
                !badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr &&
                !p.2.2.b2RootHitAtRec.isEmpty)] {true} ≤
      ∑ srcSlot ∈ Finset.range S.N_recv_tot,
        𝒟[runAuthM5B2TraceStopCore true none sampleBytes32 S P A.1 >>= fun p =>
          pure (obs1M5B2 b P srcSlot p.2.2)] {true} := by
    refine evalDist_bind_finset_union_le (runAuthM5B2TraceStopCore true none sampleBytes32 S P A.1) _
      (fun srcSlot p => obs1M5B2 b P srcSlot p.2.2) S.N_recv_tot (fun p hp hT => ?_)
    unfold runAuthM5B2TraceStopCore at hp
    rw [MonadAttach.mem_support_bind] at hp; rcases hp with ⟨secb, _, hp⟩
    rw [MonadAttach.mem_support_bind] at hp; rcases hp with ⟨⟨b', bsF⟩, hSim, hPure⟩
    rw [mem_support_pure_iff] at hPure; subst hPure
    have hInvF := simulateQ_b2Stop_preserves_inv b P hP true none sampleBytes32
      A.1.run b.q_total b.q_roRoot S.N_send_tot S.N_recv_tot (AuthM5B2TraceState.empty S secb)
      A.2.2.2.2.2.1 A.2.2.2.2.1 A.2.2.1 A.2.2.2.1 (authM5B2RunInv_empty S b P secb) (b', bsF) hSim
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hT
    rcases hT with ⟨⟨hAbF, hDhF⟩, hNE⟩
    rcases hInvF.hitSound (by rw [hNE]; rfl) with hAb | hDh | ⟨sr, hsrMem, hHit⟩
    · rw [hAb] at hAbF; cases hAbF
    · rw [hDh] at hDhF; cases hDhF
    · have hLt : sr.srcSlot < S.N_recv_tot := by
        have h1 := (hInvF.validB2Srcs sr hsrMem).1; have h2 := hInvF.recvCountLe; omega
      exact ⟨sr.srcSlot, Finset.mem_range.mpr hLt, by unfold obs1M5B2; simp [hAbF, hDhF, hHit]⟩
  refine hUnion.trans ?_
  calc ∑ srcSlot ∈ Finset.range S.N_recv_tot,
        𝒟[runAuthM5B2TraceStopCore true none sampleBytes32 S P A.1 >>= fun p =>
          pure (obs1M5B2 b P srcSlot p.2.2)] {true}
      ≤ ∑ _srcSlot ∈ Finset.range S.N_recv_tot,
          (((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256) :=
        Finset.sum_le_sum (fun srcSlot _ => prob_badRootHitB2StopFromSrc_le P hP A srcSlot)
    _ = (S.N_recv_tot : ℝ≥0∞) * (((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (S.N_recv_tot : ℝ≥0∞) * ((b.q_roRoot : ℝ≥0∞) + (S.N_sess_tot : ℝ≥0∞)) / (2 : ℝ≥0∞) ^ 256 := by
        rw [mul_div_assoc]

end Proofs.SignalPqxdh.Security

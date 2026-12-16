/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.BlankedPrivRed -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.FSAEAD.PubDefs
public import Computational.Proofs.CryptoGames.SM.Theorem1.Lemma18 -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem1
import VCVio.CryptoFoundations.SecExp.Measure
public import Computational.Proofs.CryptoGames.FSAEAD.PubProofDefs

/-!
# Lemma 18 with a blanking map

**Checked by Lean.** Ports ACD19 Lemma 18 (privacy hybrid `H3,i`) to a blanking map
`blank : Msg → Msg` so `ThmB.privRedB` preserves public message parts (DEV-LS13).
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory
open CryptoGames.SM CryptoGames.SM.Thm1 CryptoGames.SM.Thm1.L18

namespace CryptoGames.LibsignalSM.Proofs.BlankLemma18

variable {Key St Msg Coins C Pub : Type}

/-! ### Blanked H3 hybrid game -/

section Defs

variable (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ)

@[expose] def challMsgB (i : ℕ) (blank : Msg → Msg) : ℕ → Option (Msg → Msg) :=
  fun t => if t < i then some blank else none

lemma challMsgB_zero (blank : Msg → Msg) :
    challMsgB 0 blank = fun _ => none := by funext t; simp [challMsgB]

@[expose] def challImplB (challMsg : ℕ → Option (Msg → Msg)) [SampleableType Coins] :
    QueryImpl ((Party × Msg × Msg × Option Coins) →ₒ Option C)
      (StateT (GameState St Msg C) ProbComp) :=
  fun ⟨P, m₀, m₁, r⟩ => do
    let s ← get
    if s.win then return none
    let (coins, bad) ← (samIfNec r : ProbComp _)
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      if !(s₁.safeCh Δ P) || !((Config.h2 : Config Msg).challAllowedIn (s₁.epoch P)) then return none
      let m := ((challMsg (s₁.epoch P)).map (· (if s.b then m₁ else m₀))).getD
        (if s.b then m₁ else m₀)
      let out := sm.send (s₁.st P) m coins
      set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ true)
      return some out.2

@[expose] def oracleImplB (challMsg : ℕ → Option (Msg → Msg))
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] :
    QueryImpl (spec St Msg Coins C) (StateT (GameState St Msg C) ProbComp) :=
  transmitImpl sm Δ qep + challImplB sm Δ qep challMsg + deliverImpl sm Config.h2
    + injectImpl sm Δ qep Config.h2 + (corrImpl : QueryImpl _ (StateT (GameState St Msg C) ProbComp))

abbrev runImplB [DecidableEq Msg] [DecidableEq C] [SampleableType Coins]
    (challMsg : ℕ → Option (Msg → Msg)) :
    QueryImpl (unifSpec + spec St Msg Coins C) (StateT (GameState St Msg C) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (GameState St Msg C) ProbComp) + oracleImplB sm Δ qep challMsg

@[expose] def runB [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (challMsg : ℕ → Option (Msg → Msg)) (b : Bool) (A : Adversary St Msg Coins C) :
    ProbComp (Bool × GameState St Msg C) := do
  let k ← $ᵗ Key
  (simulateQ (runImplB sm Δ qep challMsg) A).run (initState sm k b)

@[expose] def gameB [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (challMsg : ℕ → Option (Msg → Msg)) (A : Adversary St Msg Coins C) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let (b', s) ← runB sm Δ qep challMsg b A
  return (b == b' || s.win)

@[expose] noncomputable def hybridAdvantageB
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (challMsg : ℕ → Option (Msg → Msg)) (A : Adversary St Msg Coins C) : ℝ≥0∞ :=
  𝒟[gameB sm Δ qep challMsg A].boolBias

end Defs

/-! ### Shared `runImplB` step lemma, final hybrid bias, and frozen-canon telescoping -/

private abbrev projB (useF : Bool) (s : GameState St Msg C) : GameState St Msg C :=
  if useF then withBFalse s else s

private lemma projB_epMgmt [DecidableEq Msg] [DecidableEq C] (Δ qep : ℕ) (useF : Bool)
    (s : GameState St Msg C) (P : Party) (bad : Bool) :
    (projB useF s).epMgmt Δ qep P bad = (s.epMgmt Δ qep P bad).map (projB useF) := by
  cases useF
  · cases h : s.epMgmt Δ qep P bad <;> simp [projB, h]
  · exact epMgmt_withBFalse Δ qep s P bad

private lemma projB_win (u : Bool) (s : GameState St Msg C) : (projB u s).win = s.win := by
  cases u <;> rfl
private lemma projB_st (u : Bool) (s : GameState St Msg C) : (projB u s).st = s.st := by
  cases u <;> rfl
private lemma projB_epoch (u : Bool) (s : GameState St Msg C) : (projB u s).epoch = s.epoch := by
  cases u <;> rfl
private lemma projB_idx (u : Bool) (s : GameState St Msg C) : (projB u s).idx = s.idx := by
  cases u <;> rfl
private lemma projB_chall (u : Bool) (s : GameState St Msg C) : (projB u s).chall = s.chall := by
  cases u <;> rfl
private lemma projB_safeCh (Δ : ℕ) (u : Bool) (s : GameState St Msg C) (P : Party) :
    (projB u s).safeCh Δ P = s.safeCh Δ P := by cases u <;> rfl
private lemma projB_safeInj (Δ : ℕ) (u : Bool) (s : GameState St Msg C) :
    (projB u s).safeInj Δ = s.safeInj Δ := by cases u <;> rfl
private lemma projB_inTransit [DecidableEq C] (u : Bool) (s : GameState St Msg C) (Q : Party) (c : C) :
    (projB u s).inTransit Q c = s.inTransit Q c := by cases u <;> rfl
private lemma projB_trivial [DecidableEq C] (Δ : ℕ) (u : Bool) (s : GameState St Msg C) (pos : Pos) :
    (projB u s).trivial Δ pos = s.trivial Δ pos := by cases u <;> rfl
private lemma projB_corrAllowed (u : Bool) (s : GameState St Msg C) (P : Party) :
    (projB u s).corrAllowed P = s.corrAllowed P := by cases u <;> rfl
private lemma projB_record (Δ : ℕ) (u : Bool) (s : GameState St Msg C) (P : Party) (st' : St)
    (r : Record Msg C) (isChall : Bool) :
    (projB u s).record Δ P st' r isChall = projB u (s.record Δ P st' r isChall) := by
  cases u <;> rfl
private lemma projB_accept (u : Bool) (s : GameState St Msg C) (P : Party) (st' : St) (pos : Pos) :
    (projB u s).accept P st' pos = projB u (s.accept P st' pos) := by cases u <;> rfl
private lemma projB_afterCorr (u : Bool) (s : GameState St Msg C) (P : Party) :
    (projB u s).afterCorr P = projB u (s.afterCorr P) := by cases u <;> rfl

section StepAndInvB

variable [DecidableEq Msg] [DecidableEq C] (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ)
  [SampleableType Coins]

/-- Unified `InvEpoch` step lemma for `runImplB`: handles all five non-challenge oracles once,
optionally projecting the RHS state via `withBFalse` (`useF = true`), delegating only safe
challenges to `hchall`. -/
private lemma runImplB_step_rel (useF : Bool) (challMsg₁ challMsg₂ : ℕ → Option (Msg → Msg))
    (t : (unifSpec + spec St Msg Coins C).Domain)
    (s : GameState St Msg C) (hi : InvEpoch s)
    (k₁ k₂ : (unifSpec + spec St Msg Coins C).Range t → GameState St Msg C → ProbComp Bool)
    (hstep : ∀ u s', InvEpoch s' → (∀ Q, s.epoch Q ≤ s'.epoch Q) →
      (∀ i, i ≤ max (s.epoch .A) (s.epoch .B) → canon i s' = canon i s) →
      𝒟[k₁ u s'] = 𝒟[k₂ u (projB useF s')])
    (hchall : ∀ P m₀ m₁ r (ht : t = .inr (.inl (.inl (.inl (.inr ⟨P, m₀, m₁, r⟩)))))
      (cb : Coins × Bool) s₁, s.epMgmt Δ qep P cb.2 = some s₁ → InvEpoch s₁ →
      (∀ Q, s.epoch Q ≤ s₁.epoch Q) →
      (∀ i, i ≤ max (s.epoch .A) (s.epoch .B) → canon i s₁ = canon i s) →
      s₁.safeCh Δ P = true →
      let mk (cm : ℕ → Option (Msg → Msg)) (bval : Bool) :=
        let msg := ((cm (s₁.epoch P)).map (· (if bval then m₁ else m₀))).getD (if bval then m₁ else m₀)
        let out := sm.send (s₁.st P) msg cb.1
        (out.2, s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ true)
      𝒟[k₁ (ht ▸ some (mk challMsg₁ s.b).1) (mk challMsg₁ s.b).2] =
        𝒟[k₂ (ht ▸ some (mk challMsg₂ (projB useF s).b).1)
          (projB useF (mk challMsg₂ (projB useF s).b).2)]) :
    𝒟[(runImplB sm Δ qep challMsg₁ t).run s >>= fun p => k₁ p.1 p.2] =
      𝒟[(runImplB sm Δ qep challMsg₂ t).run (projB useF s) >>= fun p => k₂ p.1 p.2] := by
  have hstay := fun u => hstep u s hi (fun _ => le_rfl) (fun _ _ => rfl)
  rcases t with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · change 𝒟[(StateT.lift (query (spec := unifSpec) n) : StateT _ ProbComp _).run s >>= _] =
      𝒟[(StateT.lift (query (spec := unifSpec) n) : StateT _ ProbComp _).run (projB useF s) >>= _]
    simp only [stateT_lift_run, bind_assoc, pure_bind]
    exact evalDist_bind_congr _ _ _ hstay
  · change 𝒟[(transmitImpl sm Δ qep (P, m, r)).run s >>= _] =
      𝒟[(transmitImpl sm Δ qep (P, m, r)).run (projB useF s) >>= _]
    unfold transmitImpl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, projB_win, hi.win_false,
      Bool.false_eq_true, ↓reduceIte, StateT.run_monadLift, L18.monadLift_self, bind_assoc,
      projB_epMgmt]
    refine evalDist_bind_congr _ _ _ fun cb => ?_
    cases hep : s.epMgmt Δ qep P cb.2 with
    | none => simp only [Option.map_none, StateT.run_pure, pure_bind]; exact hstay none
    | some s₁ =>
      rcases hi.epMgmt Δ qep hep with ⟨hi₁, hm₁, hcan₁⟩
      rcases hi₁.record Δ P (sm.send (s₁.st P) m cb.1).1 m (sm.send (s₁.st P) m cb.1).2 false
        with ⟨hi₂, hep₂, hcan₂⟩
      simp only [Option.map_some, projB_st, projB_epoch, projB_idx, projB_record,
        StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      exact hstep _ _ hi₂ (fun Q => by rw [hep₂]; exact hm₁ Q)
        (fun i hle => (hcan₂ i).trans (hcan₁ i hle))
  · change 𝒟[(challImplB sm Δ qep challMsg₁ (P, m₀, m₁, r)).run s >>= _] =
      𝒟[(challImplB sm Δ qep challMsg₂ (P, m₀, m₁, r)).run (projB useF s) >>= _]
    unfold challImplB
    have hok : ∀ t, (Config.h2 : Config Msg).challAllowedIn t = true := fun _ => rfl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, projB_win, hi.win_false,
      Bool.false_eq_true, ↓reduceIte, StateT.run_monadLift, L18.monadLift_self, bind_assoc,
      hok, Bool.not_true, Bool.or_false, projB_epMgmt]
    refine evalDist_bind_congr _ _ _ fun cb => ?_
    cases hep : s.epMgmt Δ qep P cb.2 with
    | none => simp only [Option.map_none, StateT.run_pure, pure_bind]; exact hstay none
    | some s₁ =>
      simp only [Option.map_some, projB_safeCh, projB_epoch]
      rcases hi.epMgmt Δ qep hep with ⟨hi₁, hm₁, hcan₁⟩
      cases hsafe : s₁.safeCh Δ P with
      | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; exact hstay none
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, projB_st, projB_idx,
          projB_record, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        exact hchall P m₀ m₁ r rfl cb s₁ hep hi₁ hm₁ hcan₁ hsafe
  · change 𝒟[(deliverImpl sm Config.h2 (P, c)).run s >>= _] =
      𝒟[(deliverImpl sm Config.h2 (P, c)).run (projB useF s) >>= _]
    unfold deliverImpl
    have hdw : (Config.h2 : Config Msg).deliverWin = false := rfl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, projB_win, hi.win_false,
      Bool.false_eq_true, ↓reduceIte, projB_inTransit, hdw, Bool.false_and]
    cases htr : s.inTransit P.other c with
    | none => simp only [StateT.run_pure, pure_bind]; exact hstay none
    | some r =>
      rcases inTransit_mem_and_sender htr with ⟨hr_mem, hr_send⟩
      have hpos_le : r.pos.epoch ≤ s.epoch P.other := by
        have h0 := hi.trans_ep r hr_mem; rwa [hr_send] at h0
      simp only [projB_st]
      cases sm.receive (s.st P) c with
      | none => simp only [StateT.run_pure, pure_bind]; exact hstay (some .rejected)
      | some res =>
        rcases res with ⟨st', t', i', m'⟩
        rcases hi.accept P st' r.pos hpos_le with ⟨hi₁, hm₁, hcan₁⟩
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          projB_accept, projB_chall]
        exact hstep _ _ hi₁ hm₁ (fun i _ => hcan₁ i)
  · change 𝒟[(injectImpl sm Δ qep Config.h2 (P, c)).run s >>= _] =
      𝒟[(injectImpl sm Δ qep Config.h2 (P, c)).run (projB useF s) >>= _]
    unfold injectImpl
    have hij : ∀ t, (Config.h2 : Config Msg).injectFull t = false := fun _ => rfl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, projB_win, hi.win_false, Bool.false_or,
      projB_inTransit, projB_safeInj, projB_st]
    cases hreq : ((s.inTransit P.other c).isSome || !s.safeInj Δ) with
    | true => simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hstay none
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hsafe_inj : s.safeInj Δ = true := by cases h : s.safeInj Δ <;> simp [h] at hreq ⊢
      cases sm.receive (s.st P) c with
      | none => simp only [StateT.run_pure, pure_bind]; exact hstay (some .rejected)
      | some res =>
        rcases res with ⟨st', t', i', m'⟩; dsimp only
        by_cases hqep : qep + 1 < t'
        · simp only [hqep, ↓reduceIte, StateT.run_pure, pure_bind]; exact hstay (some .rejected)
        · simp only [hqep, ↓reduceIte, projB_trivial, hij, Bool.false_eq_true]
          cases htriv : s.trivial Δ ⟨P.other, t', i'⟩ with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
            exact hstay (some .rejected)
          | true =>
            rcases hi.accept P st' ⟨P.other, t', i'⟩ (trivial_epoch_le Δ hi hsafe_inj rfl htriv)
              with ⟨hi₁, hm₁, hcan₁⟩
            simp only [↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
              projB_accept]
            exact hstep _ _ hi₁ hm₁ (fun i _ => hcan₁ i)
  · change 𝒟[(corrImpl (St := St) (Msg := Msg) (C := C) P).run s >>= _] =
      𝒟[(corrImpl (St := St) (Msg := Msg) (C := C) P).run (projB useF s) >>= _]
    unfold corrImpl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, projB_win, hi.win_false, Bool.false_or,
      projB_corrAllowed]
    cases hcorr : (!s.corrAllowed P) with
    | true => simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hstay none
    | false =>
      rcases hi.afterCorr P with ⟨hi₁, hep₁, hcan₁⟩
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure, pure_bind, projB_afterCorr, projB_st]
      exact hstep _ _ hi₁ (fun Q => by rw [hep₁]) hcan₁

lemma simulateQ_h3B_final [DecidableEq Pub] (pubOf : Msg → Pub) (blank : Msg → Msg)
    (hblank : ∀ m₀ m₁, pubOf m₀ = pubOf m₁ → blank m₀ = blank m₁)
    {α : Type} (oa : AdversaryComp St Msg Coins C α)
    (hoa : oa.IsQueryBoundP
      (fun t => unequalPubChall (St := St) (Coins := Coins) (C := C) pubOf t = true) 0)
    (s : GameState St Msg C) (hi : InvEpoch s)
    (k₁ k₂ : α → GameState St Msg C → ProbComp Bool)
    (hk : ∀ a s', InvEpoch s' → 𝒟[k₁ a s'] = 𝒟[k₂ a (withBFalse s')]) :
    𝒟[(simulateQ (runImplB sm Δ qep (challMsgB (qep + 1) blank)) oa).run s >>= fun p => k₁ p.1 p.2] =
      𝒟[(simulateQ (runImplB sm Δ qep (challMsgB (qep + 1) blank)) oa).run (withBFalse s) >>=
        fun p => k₂ p.1 p.2] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hk a s hi
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    have ht : ¬ (unequalPubChall (St := St) (Coins := Coins) (C := C) pubOf t = true) :=
      hoa.1.elim id (fun h => by omega)
    simp only [simulateQ_query_bind, StateT.run_bind, bind_assoc]
    refine runImplB_step_rel sm Δ qep true (challMsgB (qep + 1) blank) (challMsgB (qep + 1) blank)
      t s hi
      (fun u s' => (simulateQ (runImplB sm Δ qep (challMsgB (qep + 1) blank)) (mx u)).run s' >>=
        fun p => k₁ p.1 p.2)
      (fun u s' => (simulateQ (runImplB sm Δ qep (challMsgB (qep + 1) blank)) (mx u)).run s' >>=
        fun p => k₂ p.1 p.2)
      (fun u s' hi' _ _ => ih u (by simpa using hoa.2 u) s' hi')
      (fun P m₀ m₁ r hteq cb s₁ hep hi₁ _ _ _ => ?_)
    subst hteq
    have hbl : blank m₀ = blank m₁ :=
      hblank m₀ m₁ (by unfold unequalPubChall at ht; by_contra hne; exact ht (decide_eq_true hne))
    have hlt : s₁.epoch P < qep + 1 := Nat.lt_succ_of_le (epMgmt_epoch_le Δ qep hep)
    have hm : ∀ b_val : Bool, (((challMsgB (qep + 1) blank (s₁.epoch P)).map
        (· (if b_val then m₁ else m₀))).getD (if b_val then m₁ else m₀)) = blank m₀ :=
      fun b_val => by cases b_val <;> simp [challMsgB, hlt, hbl]
    dsimp only; simp only [hm]
    rcases hi₁.record Δ P _ _ _ true with ⟨hi₂, _, _⟩
    exact ih _ (by simpa using hoa.2 _) _ hi₂

theorem h3B_final_proof [DecidableEq Pub] [SampleableType Key] (pubOf : Msg → Pub)
    (blank : Msg → Msg) (hblank : ∀ m₀ m₁, pubOf m₀ = pubOf m₁ → blank m₀ = blank m₁)
    (A : Adversary St Msg Coins C) (heq : EqualPubChalls pubOf A) :
    hybridAdvantageB sm Δ qep (challMsgB (qep + 1) blank) A = 0 := by
  let real : ProbComp Bool := do
    let (b', _) ← runB sm Δ qep (challMsgB (qep + 1) blank) false A
    return b'
  rw [← Measure.boolDist_self 𝒟[real], ← evalDist_boolBias_bind_uniformBool real real]
  unfold hybridAdvantageB gameB
  congr 1
  refine evalDist_bind_congr ($ᵗ Bool : ProbComp Bool) _ _ fun b => ?_
  have hstep : 𝒟[runB sm Δ qep (challMsgB (qep + 1) blank) b A >>=
      fun (b', s') => pure (b == b' || s'.win)] = 𝒟[real >>= fun z => pure (b == z)] := by
    unfold real runB; simp only [bind_assoc, pure_bind]
    exact evalDist_bind_congr ($ᵗ Key : ProbComp Key) _ _ fun k =>
      simulateQ_h3B_final sm Δ qep pubOf blank hblank A heq (initState sm k b) (InvEpoch.init sm k b)
        (fun b' s' => pure (b == b' || s'.win)) (fun b' _ => pure (b == b'))
        (fun _ _ hi' => by simp [hi'.win_false])
  cases b <;> exact hstep

end StepAndInvB

/-! ### Relational equivalence for `privRedB` -/

section SimRelB

variable (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ)

@[expose] def challMsgHybB (i : ℕ) (blank : Msg → Msg) (b_priv : Bool) : ℕ → Option (Msg → Msg) :=
  if b_priv then challMsgB i blank else challMsgB (i + 1) blank

private lemma challMsgHybB_eq (i : ℕ) (blank : Msg → Msg) (b_priv : Bool) {t : ℕ}
    (hm : t = i) (mb : Msg) :
    (((challMsgHybB i blank b_priv t).map (· mb)).getD mb) =
      (if b_priv then mb else blank mb) := by
  subst hm; cases b_priv <;> simp [challMsgHybB, challMsgB]

private lemma challMsgHybB_ne (i : ℕ) (blank : Msg → Msg) (b_priv : Bool) {t : ℕ}
    (hne : t ≠ i) (mb : Msg) :
    (((challMsgHybB i blank b_priv t).map (· mb)).getD mb) =
      (((challMsgB i blank t).map (· mb)).getD mb) := by
  have hiff : (t < i + 1) ↔ (t < i) := by omega
  cases b_priv <;> simp [challMsgHybB, challMsgB, hiff]

variable [DecidableEq Msg] [DecidableEq C] [SampleableType Coins]

private lemma simStep_privRedB (i : ℕ) (blank : Msg → Msg) (b_priv : Bool)
    (t : (unifSpec + spec St Msg Coins C).Domain)
    (s : GameState St Msg C) (m : Mirror Msg C) (h : GameState St Msg C)
    (hr : SimRel i b_priv s m h)
    (k₁ : (unifSpec + spec St Msg Coins C).Range t → Mirror Msg C → GameState St Msg C → ProbComp Bool)
    (k₂ : (unifSpec + spec St Msg Coins C).Range t → GameState St Msg C → ProbComp Bool)
    (hk : ∀ u s' m' h', SimRel i b_priv s' m' h' → 𝒟[k₁ u m' s'] = 𝒟[k₂ u h']) :
    𝒟[((simulateQ (runImpl sm Δ qep (Config.priv i))
        ((ThmB.simImpl (St := St) (Coins := Coins) Δ qep (challMsgB i blank) (some (i, blank)) t).run m)).run s) >>=
        fun p => k₁ p.1.1 p.1.2 p.2] =
      𝒟[((runImplB sm Δ qep (challMsgHybB i blank b_priv) t).run h) >>= fun p => k₂ p.1 p.2] := by
  rcases t with n | ((((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · change 𝒟[((simulateQ (runImpl sm Δ qep (Config.priv i))
        ((ThmB.simCoins (St := St) (Msg := Msg) (Coins := Coins) (C := C) n).run m)).run s) >>= _] =
      𝒟[((StateT.lift (query (spec := unifSpec) n) : StateT _ ProbComp _).run h) >>= _]
    unfold ThmB.simCoins
    simp only [stateT_lift_run, query_eq_liftM, simulateQ_bind, simulateQ_query,
      OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, pure_bind, bind_assoc]
    change 𝒟[((StateT.lift (query (spec := unifSpec) n) : StateT _ ProbComp _).run s) >>= _] = _
    simp only [stateT_lift_run, bind_assoc, pure_bind]
    exact evalDist_bind_congr _ _ _ fun u => hk u s m h hr
  · change 𝒟[((simulateQ (runImpl sm Δ qep (Config.priv i))
        ((ThmB.simTransmit (St := St) Δ qep (P, msg, r)).run m)).run s) >>= _] =
      𝒟[((transmitImpl sm Δ qep (P, msg, r)).run h) >>= _]
    unfold ThmB.simTransmit transmitQuery
    simp only [StateT.run_bind, StateT.run_get, pure_bind, stateT_lift_run, bind_assoc,
      query_eq_liftM, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    change 𝒟[((transmitImpl sm Δ qep (P, msg, r)).run s) >>= _] = _
    unfold transmitImpl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hr.win_s, hr.win_h,
      Bool.false_eq_true, ↓reduceIte, StateT.run_monadLift, L18.monadLift_self, bind_assoc]
    conv_lhs => rw [samIfNec_bind r]
    conv_rhs => rw [samIfNec_bind r]
    dsimp only
    refine evalDist_bind_congr _ _ _ fun cb => ?_
    cases hep_h : h.epMgmt Δ qep P r.isSome with
    | none =>
      rcases hr.epMgmt_none Δ qep P r.isSome hep_h with ⟨hep_s, hep_m⟩
      simp only [hep_s, hep_m, StateT.run_pure, simulateQ_pure, pure_bind]; exact hk none s m h hr
    | some h₁ =>
      rcases hr.epMgmt_some Δ qep P r.isSome hep_h with ⟨s₁, m_ep, hep_s, hep_m, hr₁⟩
      simp only [hep_s, hep_m, hr₁.st_eq, hr₁.ep_s, hr₁.idx_s, hr₁.ep_m, hr₁.idx_m,
        StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind]
      exact hk _ _ _ _ (hr₁.record_transmit Δ P _ msg _)
  · change 𝒟[((simulateQ (runImpl sm Δ qep (Config.priv i))
        ((ThmB.simChall (St := St) Δ qep (challMsgB i blank) (some (i, blank))
          (P, m₀, m₁, r)).run m)).run s) >>= _] =
      𝒟[((challImplB sm Δ qep (challMsgHybB i blank b_priv) (P, m₀, m₁, r)).run h) >>= _]
    unfold ThmB.simChall challImplB
    have hok_h2 : ∀ t, (Config.h2 : Config Msg).challAllowedIn t = true := fun _ => rfl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hr.win_h, Bool.false_eq_true,
      ↓reduceIte, StateT.run_monadLift, L18.monadLift_self, bind_assoc, hok_h2, Bool.not_true,
      Bool.or_false]
    rw [samIfNec_bind r]; dsimp only
    cases hep_h : h.epMgmt Δ qep P r.isSome with
    | none =>
      rcases hr.epMgmt_none Δ qep P r.isSome hep_h with ⟨_, hep_m⟩
      simp only [hep_m, StateT.run_pure, simulateQ_pure, pure_bind]
      rw [evalDist_samIfNec_const]; exact hk none s m h hr
    | some h₁ =>
      rcases hr.epMgmt_some Δ qep P r.isSome hep_h with ⟨s₁, m_ep, hep_s, hep_m, hr₁⟩
      simp only [hep_m, hr₁.safeCh_m]
      cases hsafe : h₁.safeCh Δ P with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
        rw [evalDist_samIfNec_const]; exact hk none s m h hr
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          stateT_lift_run, bind_assoc, pure_bind, hr.b_m, hr₁.ep_m, StateT.run_set,
          StateT.run_pure]
        unfold ThmB.simSend; dsimp only
        by_cases hti : h₁.epoch P = i
        · have hchallOK_priv : (Config.priv i : Config Msg).challAllowedIn i = true := by
            simp [Config.priv]
          have hchallMsg_priv : (Config.priv i : Config Msg).challMsg i = none := rfl
          have hsafe_s : s₁.safeCh Δ P = true := (hr₁.safeCh_s Δ P).trans hsafe
          simp only [hti, ↓reduceIte, challQuery, query_eq_liftM, simulateQ_bind, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
          change 𝒟[((challImpl sm Δ qep (Config.priv i)
              (P, blank (if h.b then m₁ else m₀), if h.b then m₁ else m₀, r)).run s) >>= _] = _
          unfold challImpl
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hr.win_s, Bool.false_eq_true,
            ↓reduceIte, StateT.run_monadLift, L18.monadLift_self, bind_assoc]
          rw [samIfNec_bind r]; dsimp only
          simp only [hep_s, hsafe_s, hr₁.ep_s, hti, hchallOK_priv, Bool.not_true, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, hchallMsg_priv, Option.getD_none, hr.b_s, hr₁.st_eq,
            hr₁.idx_s, StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure, pure_bind]
          refine evalDist_bind_congr _ _ _ fun cb => ?_
          rw [challMsgHybB_eq i blank b_priv rfl (if h.b then m₁ else m₀)]
          let mb := if h.b then m₁ else m₀
          let msg := if b_priv then mb else blank mb
          let out := sm.send (h₁.st P) msg cb.1
          have hr' := hr₁.record_chall Δ P hsafe out.1 msg mb out.2 true
          rw [hti] at hr'; rw [hr₁.idx_m]; exact hk _ _ _ _ hr'
        · simp only [hti, ↓reduceIte, transmitQuery, query_eq_liftM, simulateQ_bind,
            simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
            StateT.run_bind, bind_assoc]
          change 𝒟[((transmitImpl sm Δ qep (P, ((challMsgB i blank (h₁.epoch P)).map
              (· (if h.b then m₁ else m₀))).getD (if h.b then m₁ else m₀), r)).run s) >>= _] = _
          unfold transmitImpl
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hr.win_s, Bool.false_eq_true,
            ↓reduceIte, StateT.run_monadLift, L18.monadLift_self, bind_assoc]
          rw [samIfNec_bind r]; dsimp only
          simp only [hep_s, hr₁.st_eq, hr₁.ep_s, hr₁.idx_s, StateT.run_bind, StateT.run_set,
            StateT.run_pure, simulateQ_pure, pure_bind]
          refine evalDist_bind_congr _ _ _ fun cb => ?_
          rw [challMsgHybB_ne i blank b_priv hti (if h.b then m₁ else m₀), hr₁.idx_m]
          exact hk _ _ _ _ (hr₁.record_chall Δ P hsafe _ _ _ _ false)
  · change 𝒟[((simulateQ (runImpl sm Δ qep (Config.priv i))
        ((ThmB.simDeliver (St := St) (Coins := Coins) (P, c)).run m)).run s) >>= _] =
      𝒟[((deliverImpl sm Config.h2 (P, c)).run h) >>= _]
    unfold ThmB.simDeliver deliverQuery
    simp only [StateT.run_bind, StateT.run_get, pure_bind, stateT_lift_run, bind_assoc,
      query_eq_liftM, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    change 𝒟[((deliverImpl sm (Config.priv i) (P, c)).run s) >>= _] = _
    unfold deliverImpl
    have hdw_priv : (Config.priv i : Config Msg).deliverWin = false := rfl
    have hdw_h2 : (Config.h2 : Config Msg).deliverWin = false := rfl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hr.win_s, hr.win_h,
      Bool.false_eq_true, ↓reduceIte, hr.inTransit_s, hdw_priv, hdw_h2, Bool.false_and]
    cases htr_h : h.inTransit P.other c with
    | none => simp only [StateT.run_pure, simulateQ_pure, pure_bind]; exact hk none s m h hr
    | some r =>
      have ⟨rm, htr_m, hrm_pos⟩ : ∃ rm, m.inTransit P.other c = some rm ∧ rm.pos = r.pos := by
        have hpos := hr.inTransit_m_pos P.other c; rw [htr_h] at hpos
        cases hm_tr : m.inTransit P.other c with
        | none => simp [hm_tr] at hpos
        | some rm => simp only [hm_tr, Option.map_some, Option.some.injEq] at hpos; exact ⟨rm, rfl, hpos⟩
      simp only [hr.st_eq]
      cases sm.receive (h.st P) c with
      | none => simp only [StateT.run_pure, simulateQ_pure, pure_bind]; exact hk (some .rejected) s m h hr
      | some res =>
        rcases res with ⟨st', t', i', m'⟩
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, htr_m, hrm_pos,
          simulateQ_pure, deliver_msg_eq hr r.pos m']
        exact hk _ _ _ _ (hr.accept P st' r.pos)
  · change 𝒟[((simulateQ (runImpl sm Δ qep (Config.priv i))
        ((ThmB.simInject (St := St) (Coins := Coins) (P, c)).run m)).run s) >>= _] =
      𝒟[((injectImpl sm Δ qep Config.h2 (P, c)).run h) >>= _]
    unfold ThmB.simInject injectQuery
    simp only [StateT.run_bind, StateT.run_get, pure_bind, stateT_lift_run, bind_assoc,
      query_eq_liftM, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    change 𝒟[((injectImpl sm Δ qep (Config.priv i) (P, c)).run s) >>= _] = _
    unfold injectImpl
    have hij_priv : ∀ t', (Config.priv i : Config Msg).injectFull t' = false := fun _ => rfl
    have hij_h2 : ∀ t', (Config.h2 : Config Msg).injectFull t' = false := fun _ => rfl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hr.win_s, hr.win_h, Bool.false_or,
      hr.inTransit_s, hr.safeInj_s, hr.st_eq]
    by_cases hreq : ((h.inTransit P.other c).isSome || !h.safeInj Δ) = true
    · simp only [hreq, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]; exact hk none s m h hr
    · simp only [hreq, Bool.false_eq_true, ↓reduceIte]
      cases sm.receive (h.st P) c with
      | none => simp only [StateT.run_pure, simulateQ_pure, pure_bind]; exact hk (some .rejected) s m h hr
      | some res =>
        rcases res with ⟨st', t', i', m'⟩; dsimp only
        by_cases hqep : qep + 1 < t'
        · simp only [hqep, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
          exact hk (some .rejected) s m h hr
        · simp only [hqep, ↓reduceIte, hr.trivial_s, hij_priv, hij_h2, Bool.false_eq_true]
          by_cases htriv : h.trivial Δ ⟨P.other, t', i'⟩ = true
          · simp only [htriv, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
              simulateQ_pure, pure_bind]
            exact hk _ _ _ _ (hr.accept P st' ⟨P.other, t', i'⟩)
          · simp only [htriv, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure,
              pure_bind]
            exact hk (some .rejected) s m h hr
  · change 𝒟[((simulateQ (runImpl sm Δ qep (Config.priv i))
        ((ThmB.simCorr (St := St) (Msg := Msg) (Coins := Coins) (C := C) P).run m)).run s) >>= _] =
      𝒟[((corrImpl (St := St) (Msg := Msg) (C := C) P).run h) >>= _]
    unfold ThmB.simCorr corrQuery
    simp only [StateT.run_bind, StateT.run_get, pure_bind, stateT_lift_run, bind_assoc,
      query_eq_liftM, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    change 𝒟[((corrImpl (St := St) (Msg := Msg) (C := C) P).run s) >>= _] = _
    unfold corrImpl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hr.win_s, hr.win_h, Bool.false_or,
      hr.corrAllowed_s]
    cases hcorr : h.corrAllowed P with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, Option.isSome_none,
        Bool.false_eq_true, simulateQ_pure, pure_bind]
      exact hk none s m h hr
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
        StateT.run_pure, Option.isSome_some, simulateQ_pure, pure_bind, hr.st_eq]
      exact hk _ _ _ _ (hr.afterCorr P hcorr)

lemma simulateQ_privRedB (i : ℕ) (blank : Msg → Msg) (b_priv : Bool)
    {α : Type} (oa : AdversaryComp St Msg Coins C α)
    (s : GameState St Msg C) (m : Mirror Msg C) (h : GameState St Msg C)
    (hr : SimRel i b_priv s m h)
    (k₁ : α → Mirror Msg C → GameState St Msg C → ProbComp Bool)
    (k₂ : α → GameState St Msg C → ProbComp Bool)
    (hk : ∀ a s' m' h', SimRel i b_priv s' m' h' → 𝒟[k₁ a m' s'] = 𝒟[k₂ a h']) :
    𝒟[((simulateQ (runImpl sm Δ qep (Config.priv i))
        ((simulateQ (ThmB.simImpl (St := St) (Coins := Coins) Δ qep (challMsgB i blank) (some (i, blank))) oa).run m)).run s) >>=
        fun p => k₁ p.1.1 p.1.2 p.2] =
      𝒟[((simulateQ (runImplB sm Δ qep (challMsgHybB i blank b_priv)) oa).run h) >>=
        fun p => k₂ p.1 p.2] := by
  induction oa using OracleComp.inductionOn generalizing s m h with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hk a s m h hr
  | query_bind t mx ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    exact simStep_privRedB sm Δ qep i blank b_priv t s m h hr _ _ (fun u => ih u)

variable [SampleableType Key]

@[expose] def hybBranchB (tL : Option ℕ) (i : ℕ) (challMsg : ℕ → Option (Msg → Msg))
    (A : Adversary St Msg Coins C) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let (b', h) ← runB sm Δ qep challMsg b A
  if lastLeakGuessAdmissible Δ tL i && canon i h == tL then return (b == b' || h.win)
  else $ᵗ Bool

lemma evalDist_privRedB_run_cond (cond : Option ℕ → Bool) (i : ℕ) (blank : Msg → Msg)
    (b_priv : Bool) (A : Adversary St Msg Coins C) :
    𝒟[do
        let (out, s) ← run sm Δ qep (Config.priv i) b_priv (ThmB.privRedB Δ qep i blank A)
        if cond (canon i s) then return (b_priv == out) else $ᵗ Bool] =
      𝒟[do
        let z ← (do
          let b ← $ᵗ Bool
          let (b', h) ← runB sm Δ qep (challMsgHybB i blank b_priv) b A
          if cond (canon i h) then return (b == b' || h.win) else $ᵗ Bool)
        return (b_priv == z)] := by
  unfold runB run ThmB.privRedB ThmB.simRun
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, pure_bind, bind_assoc, simulateQ_liftM_unif]
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ Key : ProbComp Key) ($ᵗ Bool : ProbComp Bool)]
  refine evalDist_bind_congr ($ᵗ Bool : ProbComp Bool) _ _ fun b_sim =>
    evalDist_bind_congr ($ᵗ Key : ProbComp Key) _ _ fun k =>
      simulateQ_privRedB sm Δ qep i blank b_priv A (initState sm k b_priv)
        ({ st := fun _ => (), b := b_sim } : Mirror Msg C) (initState sm k b_sim)
        (SimRel.init sm i k b_priv b_sim)
        (fun b' _ s' => if cond (canon i s') = true then pure (b_priv == (b_sim == b')) else $ᵗ Bool)
        (fun b' h' => (if cond (canon i h') = true then pure (b_sim == b' || h'.win)
          else $ᵗ Bool) >>= fun z => pure (b_priv == z))
        (fun b' s' m' h' hr' => ?_)
  rw [hr'.canon_s i, hr'.win_h, Bool.or_false]
  cases hcond : cond (canon i h')
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases b_priv
    · simpa using (ProbComp.evalDist_bind_not_uniformBool (pure : Bool → ProbComp Bool)).symm
    · simp
  · simp

lemma evalDist_privRedB_run (tL : Option ℕ) (i : ℕ) (blank : Msg → Msg) (b_priv : Bool)
    (A : Adversary St Msg Coins C) :
    𝒟[do
        let (out, s) ← run sm Δ qep (Config.priv i) b_priv (ThmB.privRedB Δ qep i blank A)
        if lastLeakGuessAdmissible Δ tL i && canon i s == tL then return (b_priv == out)
        else $ᵗ Bool] =
      𝒟[do
        let z ← hybBranchB sm Δ qep tL i (challMsgHybB i blank b_priv) A
        return (b_priv == z)] :=
  evalDist_privRedB_run_cond sm Δ qep (fun c => lastLeakGuessAdmissible Δ tL i && c == tL)
    i blank b_priv A

end SimRelB

/-! ### Frozen guess and hybrid telescoping -/

section InvAndMaskB

variable (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ)
  [DecidableEq Msg] [DecidableEq C] [SampleableType Coins]

private lemma simulateQ_canon_frozenB (challMsg : ℕ → Option (Msg → Msg)) (i : ℕ)
    {α : Type} (oa : AdversaryComp St Msg Coins C α)
    (s : GameState St Msg C) (hi : InvEpoch s) (hle : i ≤ max (s.epoch .A) (s.epoch .B))
    (k : α → GameState St Msg C → ProbComp Bool) (c₀ : ProbComp Bool)
    (hk : ∀ a s', InvEpoch s' → i ≤ max (s'.epoch .A) (s'.epoch .B) →
      canon i s' = canon i s → k a s' = c₀) :
    𝒟[(simulateQ (runImplB sm Δ qep challMsg) oa).run s >>= fun p => k p.1 p.2] =
      𝒟[(simulateQ (runImplB sm Δ qep challMsg) oa).run s >>= fun _ => c₀] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind, hk a s hi hle rfl]
  | query_bind t mx ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    have hmax : ∀ {s' : GameState St Msg C}, (∀ Q, s.epoch Q ≤ s'.epoch Q) →
        i ≤ max (s'.epoch .A) (s'.epoch .B) := fun hm => by
      have hA := hm .A; have hB := hm .B; omega
    refine runImplB_step_rel sm Δ qep false challMsg challMsg t s hi
      (fun u s' => (simulateQ (runImplB sm Δ qep challMsg) (mx u)).run s' >>= fun p => k p.1 p.2)
      (fun u s' => (simulateQ (runImplB sm Δ qep challMsg) (mx u)).run s' >>= fun _ => c₀)
      (fun u s' hi' hm' hcan' => ih u s' hi' (hmax hm')
        (fun a s'' hi'' hle'' hcan'' => hk a s'' hi'' hle'' (hcan''.trans (hcan' i hle))))
      (fun P m₀ m₁ r ht cb s₁ _ hi₁ hm₁ hcan₁ _ => ?_)
    subst ht
    rcases hi₁.record Δ P _ _ _ true with ⟨hi₂, hep₂, hcan₂⟩
    exact ih _ _ hi₂ (hmax fun Q => by rw [hep₂]; exact hm₁ Q)
      (fun a s'' hi'' hle'' hcan'' =>
        hk a s'' hi'' hle'' (hcan''.trans ((hcan₂ i).trans (hcan₁ i hle))))

private lemma simulateQ_h3B_pre (hΔ : 0 < Δ) (i : ℕ) (blank : Msg → Msg)
    {α : Type} (oa : AdversaryComp St Msg Coins C α)
    (s : GameState St Msg C) (hi : InvEpoch s)
    (k : α → GameState St Msg C → ProbComp Bool) (c₀ : ProbComp Bool)
    (hk : ∀ a s', InvEpoch s' → canon i s' ∈ admissibleLastLeakGuesses Δ i → k a s' = c₀) :
    𝒟[(simulateQ (runImplB sm Δ qep (challMsgB i blank)) oa).run s >>= fun p => k p.1 p.2] =
      𝒟[(simulateQ (runImplB sm Δ qep (challMsgB (i + 1) blank)) oa).run s >>=
        fun p => k p.1 p.2] := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t mx ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    refine runImplB_step_rel sm Δ qep false (challMsgB i blank) (challMsgB (i + 1) blank) t s hi
      (fun u s' => (simulateQ (runImplB sm Δ qep (challMsgB i blank)) (mx u)).run s' >>=
        fun p => k p.1 p.2)
      (fun u s' => (simulateQ (runImplB sm Δ qep (challMsgB (i + 1) blank)) (mx u)).run s' >>=
        fun p => k p.1 p.2)
      (fun u s' hi' _ _ => ih u s' hi') (fun P m₀ m₁ r ht cb s₁ _ hi₁ _ _ hsafe => ?_)
    subst ht; dsimp only [projB]
    by_cases hti : s₁.epoch P = i
    · have hcan_mem : canon i s₁ ∈ admissibleLastLeakGuesses Δ i :=
        canon_mem_targetsL_of_safeCh Δ hΔ hi₁ hsafe hti
      have hle_max : i ≤ max (s₁.epoch .A) (s₁.epoch .B) := by cases P <;> omega
      let mk (cm : ℕ → Option (Msg → Msg)) :=
        let msg := ((cm (s₁.epoch P)).map (· (if s.b then m₁ else m₀))).getD (if s.b then m₁ else m₀)
        let out := sm.send (s₁.st P) msg cb.1
        (msg, out, s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ true)
      have hfrz : ∀ cm : ℕ → Option (Msg → Msg),
          𝒟[(simulateQ (runImplB sm Δ qep cm) (mx (some (mk cm).2.1.2))).run (mk cm).2.2 >>=
            fun p => k p.1 p.2] = 𝒟[c₀] := fun cm => by
        rcases hi₁.record Δ P (mk cm).2.1.1 (mk cm).1 (mk cm).2.1.2 true with ⟨hi', hep', hcan'⟩
        rw [simulateQ_canon_frozenB sm Δ qep cm i (mx (some (mk cm).2.1.2)) (mk cm).2.2 hi'
          (by rw [hep']; exact hle_max) k c₀
          (fun a s' hi'' _ hcan'' => hk a s' hi'' (by rw [hcan'', hcan']; exact hcan_mem)),
          OracleComp.evalDist_bind_const]
      exact (hfrz (challMsgB i blank)).trans (hfrz (challMsgB (i + 1) blank)).symm
    · have hmsg : ((challMsgB i blank (s₁.epoch P)).map (· (if s.b then m₁ else m₀))).getD
          (if s.b then m₁ else m₀) =
        ((challMsgB (i + 1) blank (s₁.epoch P)).map (· (if s.b then m₁ else m₀))).getD
          (if s.b then m₁ else m₀) := by
        have hiff : (s₁.epoch P < i + 1) ↔ (s₁.epoch P < i) := by omega
        simp [challMsgB, hiff]
      rw [hmsg]
      rcases hi₁.record Δ P _ _ _ true with ⟨hi₂, _, _⟩
      exact ih _ _ hi₂

variable [SampleableType Key]

@[expose] def gameKillB (i : ℕ) (S : Finset (Option ℕ)) (challMsg : ℕ → Option (Msg → Msg))
    (A : Adversary St Msg Coins C) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let (b', h) ← runB sm Δ qep challMsg b A
  if canon i h ∈ S then $ᵗ Bool
  else return (b == b' || h.win)

lemma gameKillB_empty (i : ℕ) (challMsg : ℕ → Option (Msg → Msg))
    (A : Adversary St Msg Coins C) :
    gameKillB sm Δ qep i ∅ challMsg A = gameB sm Δ qep challMsg A := by simp [gameKillB, gameB]

lemma evalDist_gameKillB_targetsL_eq (hΔ : 0 < Δ) (i : ℕ) (blank : Msg → Msg)
    (A : Adversary St Msg Coins C) :
    𝒟[gameKillB sm Δ qep i (admissibleLastLeakGuesses Δ i) (challMsgB i blank) A] =
      𝒟[gameKillB sm Δ qep i (admissibleLastLeakGuesses Δ i) (challMsgB (i + 1) blank) A] := by
  unfold gameKillB runB; simp only [bind_assoc]
  exact evalDist_bind_congr ($ᵗ Bool : ProbComp Bool) _ _ fun b =>
    evalDist_bind_congr ($ᵗ Key : ProbComp Key) _ _ fun k =>
      simulateQ_h3B_pre sm Δ qep hΔ i blank A (initState sm k b) (InvEpoch.init sm k b)
        (fun b' h => if canon i h ∈ admissibleLastLeakGuesses Δ i then $ᵗ Bool
          else pure (b == b' || h.win))
        ($ᵗ Bool) (fun _ _ _ hmem => by simp [hmem])

/-- Generic selection-swap lemma over `runB`: equates `sel ? f₁ : $ᵗ Bool` with `sel ? f₂ : f₃`
pointwise on `(b, b', h)`. -/
lemma evalDist_select_runB (challMsg : ℕ → Option (Msg → Msg)) (A : Adversary St Msg Coins C)
    (f₁ f₂ f₃ : Bool → Bool × GameState St Msg C → ProbComp Bool)
    (hpt : ∀ b p,
      𝒟[do let sel ← $ᵗ Bool; if sel then f₁ b p else $ᵗ Bool] =
        𝒟[do let sel ← $ᵗ Bool; if sel then f₂ b p else f₃ b p]) :
    𝒟[do
        let sel ← $ᵗ Bool
        if sel then (do let b ← $ᵗ Bool; let p ← runB sm Δ qep challMsg b A; f₁ b p)
        else $ᵗ Bool] =
      𝒟[do
        let sel ← $ᵗ Bool
        if sel then (do let b ← $ᵗ Bool; let p ← runB sm Δ qep challMsg b A; f₂ b p)
        else (do let b ← $ᵗ Bool; let p ← runB sm Δ qep challMsg b A; f₃ b p)] := by
  have hcoin : 𝒟[do
      let sel ← $ᵗ Bool
      if sel then (do let b ← $ᵗ Bool; let p ← runB sm Δ qep challMsg b A; f₁ b p)
      else $ᵗ Bool] =
    𝒟[do
      let sel ← $ᵗ Bool
      if sel then (do let b ← $ᵗ Bool; let p ← runB sm Δ qep challMsg b A; f₁ b p)
      else (do let b ← $ᵗ Bool; let _ ← runB sm Δ qep challMsg b A; $ᵗ Bool)] :=
    evalDist_bind_congr ($ᵗ Bool : ProbComp Bool) _ _ fun sel => by
      cases sel
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← bind_assoc, OracleComp.evalDist_bind_const]
      · rfl
  rw [hcoin]
  simp only [ite_bind ($ᵗ Bool : ProbComp Bool)]
  conv_lhs => rw [OracleComp.evalDist_bind_bind_swap ($ᵗ Bool : ProbComp Bool) ($ᵗ Bool : ProbComp Bool)]
  conv_rhs => rw [OracleComp.evalDist_bind_bind_swap ($ᵗ Bool : ProbComp Bool) ($ᵗ Bool : ProbComp Bool)]
  refine evalDist_bind_congr ($ᵗ Bool : ProbComp Bool) _ _ fun b => ?_
  simp only [ite_bind (runB sm Δ qep challMsg b A)]
  conv_lhs => rw [OracleComp.evalDist_bind_bind_swap ($ᵗ Bool : ProbComp Bool) (runB sm Δ qep challMsg b A)]
  conv_rhs => rw [OracleComp.evalDist_bind_bind_swap ($ᵗ Bool : ProbComp Bool) (runB sm Δ qep challMsg b A)]
  exact evalDist_bind_congr (runB sm Δ qep challMsg b A) _ _ (hpt b)

lemma evalDist_select_gameKillB_insert (i : ℕ) (S : Finset (Option ℕ)) (tL : Option ℕ)
    (htL_not : tL ∉ S) (hval : lastLeakGuessAdmissible Δ tL i = true)
    (challMsg : ℕ → Option (Msg → Msg)) (A : Adversary St Msg Coins C) :
    𝒟[do
        let sel ← $ᵗ Bool
        if sel then gameKillB sm Δ qep i S challMsg A else $ᵗ Bool] =
      𝒟[do
        let sel ← $ᵗ Bool
        if sel then gameKillB sm Δ qep i (insert tL S) challMsg A
        else hybBranchB sm Δ qep tL i challMsg A] :=
  evalDist_select_runB sm Δ qep challMsg A _ _ _ fun b p => by
    by_cases hcan : canon i p.2 = tL
    · simp only [hcan, htL_not, ↓reduceIte, Finset.mem_insert_self, hval, beq_self_eq_true,
        Bool.and_self]
      exact evalDist_select_swap (pure (b == p.1 || p.2.win)) ($ᵗ Bool)
    · have hmem : canon i p.2 ∈ insert tL S ↔ canon i p.2 ∈ S := by simp [Finset.mem_insert, hcan]
      simp [hmem, beq_false_of_ne hcan]

end InvAndMaskB

end CryptoGames.LibsignalSM.Proofs.BlankLemma18

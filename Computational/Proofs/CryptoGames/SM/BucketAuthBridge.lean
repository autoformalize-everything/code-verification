/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.GameProofDefs -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem1Reductions -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem1.Lemma17
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.Monad.Bool

/-!
# Stage-2 `canon`-Bucketed Authenticity Game and Lemma 17 / First-Win Bridges

**Not trusted.** Additive Stage-2 bridge module partitioning the single first-win authenticity
event of `Config.h1` directly by `tL = canon tWin s ∈ admissibleLastLeakGuesses Δ (qep + 1)`
without overcounting multi-epoch forgers across separate `Config.auth t` runs.-/

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open CryptoGames (Party SMScheme)
open CryptoGames.SM (Adversary Config GameState Pos RecvResult admissibleLastLeakGuesses
  authLosingConditionsAvoided challImpl corrImpl deliverImpl game hybridAdvantage initState
  lastLeakGuessAdmissible run spec transmitImpl)
open CryptoGames.SM.Thm1 (challSim)

namespace CryptoGames.SM.BucketAuthBridge

public section

variable {Key St Msg Coins C : Type}

/-- Authenticity `Config` for a `tL`-bucket (`injectFull t' := lastLeakGuessAdmissible Δ tL t'`). -/
@[expose] def bucketCfg (Δ : ℕ) (tL : Option ℕ) : Config Msg where
  deliverWin := false
  injectFull := fun t' => lastLeakGuessAdmissible Δ tL t'
  challAllowedIn := fun _ => false
  challMsg := fun _ => none

/-- State of `bucketRun`: `GameState` paired with the first winning injection epoch `winEp`. -/
abbrev BucketState (St Msg C : Type) := GameState St Msg C × Option ℕ

/-- Lift a `StateT (GameState St Msg C) ProbComp` oracle step to `BucketState`, leaving `winEp`
unchanged. -/
@[expose] def liftGameStep {α : Type}
    (m : StateT (GameState St Msg C) ProbComp α) :
    StateT (BucketState St Msg C) ProbComp α :=
  StateT.mk fun (s, winEp) => do
    let (a, s') ← m.run s
    return (a, (s', winEp))

/-- `inject` oracle of `bucketAuthGame`: identical to `injectImpl` at `bucketCfg Δ tL`,
additionally recording `some t'` in `winEp` when `win` transitions from `false` to `true`. -/
@[expose] def bucketInjectImpl (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (tL : Option ℕ)
    [DecidableEq Msg] [DecidableEq C] :
    QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
      (StateT (BucketState St Msg C) ProbComp) :=
  fun ⟨P, c⟩ => do
    let (s, winEp) ← get
    if s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) then return none
    match sm.receive (s.st P) c with
    | none => return some .rejected
    | some (st', t', i', m') =>
      if qep + 1 < t' then return some .rejected
      let pos : Pos := ⟨P.other, t', i'⟩
      if s.trivial Δ pos then
        set (s.accept P st' pos, winEp)
        return some (.accepted t' i' (some m'))
      else
        if lastLeakGuessAdmissible Δ tL t' then
          set ({ s with win := true }, some t')
        return some .rejected

/-- Full Fig. 2 oracle implementation for `bucketAuthGame`. -/
@[expose] def bucketOracleImpl (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (tL : Option ℕ)
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] :
    QueryImpl (spec St Msg Coins C) (StateT (BucketState St Msg C) ProbComp) :=
  let cfg : Config Msg := bucketCfg Δ tL
  let i₁ : QueryImpl ((Party × Msg × Option Coins) →ₒ Option C)
      (StateT (BucketState St Msg C) ProbComp) :=
    fun q => liftGameStep (transmitImpl sm Δ qep q)
  let i₂ : QueryImpl ((Party × Msg × Msg × Option Coins) →ₒ Option C)
      (StateT (BucketState St Msg C) ProbComp) :=
    fun q => liftGameStep (challImpl sm Δ qep cfg q)
  let i₃ : QueryImpl ((Party × C) →ₒ Option (RecvResult Msg))
      (StateT (BucketState St Msg C) ProbComp) :=
    fun q => liftGameStep (deliverImpl sm cfg q)
  let i₅ : QueryImpl (Party →ₒ Option St)
      (StateT (BucketState St Msg C) ProbComp) :=
    fun q => liftGameStep (corrImpl q)
  i₁ + i₂ + i₃ + bucketInjectImpl sm Δ qep tL + i₅

/-- Run `A` in the `tL`-bucketed authenticity game with hidden bit `b`. -/
@[expose] def bucketRun (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (tL : Option ℕ)
    (b : Bool) (A : Adversary St Msg Coins C)
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins] :
    ProbComp (Bool × BucketState St Msg C) := do
  let k ← $ᵗ Key
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (BucketState St Msg C) ProbComp) + bucketOracleImpl sm Δ qep tL
  (simulateQ impl A).run (initState sm k b, none)

/-- Stage-2 `tL`-bucketed authenticity game: `A` wins on its first non-trivial accepted injection
in an epoch `tWin ≤ qep + 1` admissible for `tL`, provided `authLosingConditionsAvoided Δ tL tWin`
holds on the final state. -/
@[expose] def bucketAuthGame (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (tL : Option ℕ)
    (A : Adversary St Msg Coins C)
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins] :
    ProbComp Bool := do
  let (_, (s, winEp)) ← bucketRun sm Δ qep tL false A
  return match winEp with
    | none => false
    | some tWin => s.win && authLosingConditionsAvoided Δ tL tWin s

/-- Win probability of `bucketAuthGame`. -/
@[expose] noncomputable def bucketAuthAdvantage (sm : SMScheme Key St Msg Coins C)
    (Δ qep : ℕ) (tL : Option ℕ) (A : Adversary St Msg Coins C)
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins] : ℝ≥0∞ :=
  𝒟[bucketAuthGame sm Δ qep tL A] {true}

section BucketLemma17Helpers

open _root_.CryptoGames.SM (canon)
open _root_.CryptoGames.SM.Thm1L17 (CloseByFinset authOK_toAuth authOK_with_win
  boolBias_le_of_closeByFinset challSim_evalDist_gen closeByFinset_bind closeByFinset_simulateQ
  eq_of_mem_support_fullImpl_of_win_true mem_support_liftM_run wfState_init)

private abbrev bucketFullImpl (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (tL : Option ℕ)
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] :
    QueryImpl (unifSpec + spec St Msg Coins C) (StateT (BucketState St Msg C) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (BucketState St Msg C) ProbComp) + bucketOracleImpl sm Δ qep tL

@[simp] private theorem liftGameStep_run {α : Type}
    (m : StateT (GameState St Msg C) ProbComp α) (s : GameState St Msg C) (w : Option ℕ) :
    (liftGameStep m).run (s, w) = (m.run s >>= fun z => pure (z.1, (z.2, w))) := rfl

private theorem mem_admissibleLastLeakGuesses_of_le {Δ t₁ t₂ : ℕ} {tL : Option ℕ}
    (ht : t₁ ≤ t₂) (h : tL ∈ admissibleLastLeakGuesses Δ t₁) :
    tL ∈ admissibleLastLeakGuesses Δ t₂ := by
  unfold admissibleLastLeakGuesses at h ⊢
  cases tL with
  | none => simp
  | some l =>
    simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_image, Finset.mem_range,
      Option.some.injEq, exists_eq_right, false_or] at h ⊢
    omega

private theorem lastLeakGuessAdmissible_of_authOK {Δ t : ℕ} {tL : Option ℕ}
    {s : GameState St Msg C} (hok : authLosingConditionsAvoided Δ tL t s = true) :
    lastLeakGuessAdmissible Δ tL t = true := by
  unfold authLosingConditionsAvoided at hok
  revert hok
  cases lastLeakGuessAdmissible Δ tL t <;> simp

private theorem eq_of_mem_support_bucketFullImpl_of_win_true
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (tL : Option ℕ)
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins]
    (t : (unifSpec + spec St Msg Coins C).Domain)
    {bs : BucketState St Msg C} (hwin : bs.1.win = true)
    {z : (unifSpec + spec St Msg Coins C).Range t × BucketState St Msg C}
    (hz : z ∈ support ((bucketFullImpl sm Δ qep tL t).run bs)) :
    z.2 = bs := by
  rcases bs with ⟨sa, w⟩
  dsimp only at hwin
  have hlift : ∀ {α : Type} (m : StateT (GameState St Msg C) ProbComp α)
      {u : α × BucketState St Msg C},
      (∀ z' ∈ support (m.run sa), z'.2 = sa) →
      u ∈ support ((liftGameStep m).run (sa, w)) → u.2 = (sa, w) := fun {_} m {_} hm hu => by
    rw [liftGameStep_run, MonadAttach.mem_support_bind] at hu
    rcases hu with ⟨⟨a, sa'⟩, h1, h2⟩
    have hsa' : sa' = sa := hm _ h1
    subst hsa'
    simp only [support_pure, Set.mem_singleton_iff] at h2
    rw [h2]
  rcases t with n | ((((q | q) | q) | q) | q)
  · exact mem_support_liftM_run hz
  · exact hlift _ (fun _ => eq_of_mem_support_fullImpl_of_win_true sm Δ qep (bucketCfg Δ tL)
      (.inr (.inl (.inl (.inl (.inl q))))) hwin) hz
  · exact hlift _ (fun _ => eq_of_mem_support_fullImpl_of_win_true sm Δ qep (bucketCfg Δ tL)
      (.inr (.inl (.inl (.inl (.inr q))))) hwin) hz
  · exact hlift _ (fun _ => eq_of_mem_support_fullImpl_of_win_true sm Δ qep (bucketCfg Δ tL)
      (.inr (.inl (.inl (.inr q)))) hwin) hz
  · change z ∈ support ((bucketInjectImpl sm Δ qep tL q).run (sa, w)) at hz
    unfold bucketInjectImpl at hz; simp [hwin] at hz; rw [hz]
  · exact hlift _ (fun _ => eq_of_mem_support_fullImpl_of_win_true sm Δ qep (bucketCfg Δ tL)
      (.inr (.inr q)) hwin) hz

private theorem bucketInject_step
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (tL : Option ℕ)
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins]
    (P : Party) (c : C) (s : GameState St Msg C) (hwin : s.win = false) :
    (bucketFullImpl sm Δ qep tL (.inr (.inl (.inr ⟨P, c⟩)))).run (s, none) =
      if (s.inTransit P.other c).isSome || !(s.safeInj Δ) then pure (none, (s, none))
      else
        match sm.receive (s.st P) c with
        | none => pure (some .rejected, (s, none))
        | some (st', t', i', m') =>
          if qep + 1 < t' then pure (some .rejected, (s, none))
          else
            let pos : Pos := ⟨P.other, t', i'⟩
            if s.trivial Δ pos then
              pure (some (.accepted t' i' (some m')), (s.accept P st' pos, none))
            else
              pure (some .rejected,
                if lastLeakGuessAdmissible Δ tL t' then ({ s with win := true }, some t')
                else (s, none)) := by
  change (bucketInjectImpl sm Δ qep tL ⟨P, c⟩).run (s, none) = _
  unfold bucketInjectImpl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hwin, Bool.false_or]
  split
  · simp
  · cases sm.receive (s.st P) c with
    | none => simp
    | some res =>
      rcases res with ⟨st', t', i', m'⟩; dsimp only
      split
      · simp
      · split
        · simp [StateT.run_set]
        · split <;> simp [StateT.run_set]

private theorem closeByBucketSum_run
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (hΔ : 0 < Δ)
    (A : Adversary St Msg Coins C)
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    (f1 f2 : Bool → Bool × GameState St Msg C → ProbComp Bool)
    (hf12 : ∀ b a s, s.win = false → f1 b (a, s) = f2 b (a, s)) :
    CloseByFinset (admissibleLastLeakGuesses Δ (qep + 1))
      (($ᵗ Bool : ProbComp Bool) >>= fun b => run sm Δ qep Config.h1 b A >>= f1 b)
      (($ᵗ Bool : ProbComp Bool) >>= fun b => run sm Δ qep Config.h2 b A >>= f2 b)
      (fun tL => bucketAuthGame sm Δ qep tL (challSim Δ qep A)) := by
  let post (tL : Option ℕ) (bs : BucketState St Msg C) : Bool :=
    match bs.2 with
    | none => false
    | some tWin => bs.1.win && authLosingConditionsAvoided Δ tL tWin bs.1
  have hclose : CloseByFinset (admissibleLastLeakGuesses Δ (qep + 1))
      (($ᵗ Bool : ProbComp Bool) >>= fun b => run sm Δ qep Config.h1 b A >>= f1 b)
      (($ᵗ Bool : ProbComp Bool) >>= fun b => run sm Δ qep Config.h2 b A >>= f2 b)
      (fun tL => ($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ Key : ProbComp Key) >>= fun k =>
        (simulateQ (bucketFullImpl sm Δ qep tL)
          ((simulateQ (CryptoGames.SM.Thm1.simImpl Δ qep (fun _ => none) none) A).run
            (CryptoGames.SM.Thm1.toMirror (initState sm k b)))).run
              (CryptoGames.SM.Thm1L17.toAuth (initState sm k b), none) >>=
          fun z => pure (post tL z.2)) := by
    unfold run
    simp only [bind_assoc]
    refine closeByFinset_bind ($ᵗ Bool : ProbComp Bool) fun b =>
      closeByFinset_bind ($ᵗ Key : ProbComp Key) fun k => ?_
    exact closeByFinset_simulateQ sm Δ qep hΔ (admissibleLastLeakGuesses Δ (qep + 1))
      (fun s : GameState St Msg C => ((s, none) : BucketState St Msg C))
      (bucketCfg Δ) (fun tL => bucketFullImpl sm Δ qep tL)
      (fun tL s t' =>
        if lastLeakGuessAdmissible Δ tL t' then ({ s with win := true }, some t') else (s, none))
      (fun _ => rfl)
      (fun _ n s => by
        change (liftM (OracleSpec.query (spec := unifSpec) n) :
          StateT (BucketState St Msg C) ProbComp _).run (s, none) = _
        rw [StateT.run_monadLift])
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun tL P c s hw => bucketInject_step sm Δ qep tL P c s hw)
      A (f1 b) (f2 b) (fun tL z => pure (post tL z.2)) (hf12 b)
      (fun {s t'} ht' hok htL => by
        refine ⟨canon t' s, mem_admissibleLastLeakGuesses_of_le ht' htL, ?_⟩
        simp only [lastLeakGuessAdmissible_of_authOK hok, ↓reduceIte]
        exact ⟨fun t z hz => eq_of_mem_support_bucketFullImpl_of_win_true sm Δ qep (canon t' s)
            t rfl hz,
          fun z hz => by
            simp only [post, hz, Bool.true_and, authOK_with_win, authOK_toAuth, hok]⟩)
      (wfState_init sm Δ k b) rfl
  intro ev
  have htr := hclose ev
  have heq : ∀ tL, 𝒟[bucketAuthGame sm Δ qep tL (challSim Δ qep A)] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ Key : ProbComp Key) >>= fun k =>
        (simulateQ (bucketFullImpl sm Δ qep tL)
          ((simulateQ (CryptoGames.SM.Thm1.simImpl Δ qep (fun _ => none) none) A).run
            (CryptoGames.SM.Thm1.toMirror (initState sm k b)))).run
              (CryptoGames.SM.Thm1L17.toAuth (initState sm k b), none) >>=
          fun z => pure (post tL z.2)] := fun tL =>
    challSim_evalDist_gen sm Δ qep (fun s => ((s, none) : BucketState St Msg C))
      (bucketOracleImpl sm Δ qep tL) (post tL) A
  simp_rw [← heq] at htr
  exact htr

end BucketLemma17Helpers

/-- Stage-2 `canon`-bucket Lemma 17 (`H1 → H2`): bounds the `H1`/`H2` advantage gap by twice the
sum of `bucketAuthAdvantage` over `tL ∈ admissibleLastLeakGuesses Δ (qep + 1)`. -/
theorem lemma17_bucket (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (hΔ : 0 < Δ)
    (A : Adversary St Msg Coins C)
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins] :
    hybridAdvantage sm Δ qep Config.h1 A ≤
      hybridAdvantage sm Δ qep Config.h2 A +
        2 * ∑ tL ∈ admissibleLastLeakGuesses Δ (qep + 1),
          bucketAuthAdvantage sm Δ qep tL (challSim Δ qep A) :=
  CryptoGames.SM.Thm1L17.boolBias_le_of_closeByFinset
    (closeByBucketSum_run sm Δ qep hΔ A (fun b z => pure (b == z.1 || z.2.win))
      (fun b z => pure (b == z.1 || z.2.win)) (fun _ _ _ _ => rfl))

/-- Mixture (`oa : ProbComp α`) Stage-2 `canon`-bucket Lemma 17 (`H1 → H2`). -/
theorem lemma17_bucket_mix {α : Type} (sm : α → SMScheme Key St Msg Coins C)
    (Δ qep : ℕ) (hΔ : 0 < Δ) (oa : ProbComp α) (A : α → Adversary St Msg Coins C)
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins] :
    𝒟[oa >>= fun o => game (sm o) Δ qep Config.h1 (A o)].boolBias ≤
      𝒟[oa >>= fun o => game (sm o) Δ qep Config.h2 (A o)].boolBias +
        2 * ∑ tL ∈ admissibleLastLeakGuesses Δ (qep + 1),
          𝒟[oa >>= fun o => bucketAuthGame (sm o) Δ qep tL
            (challSim Δ qep (A o))] {true} :=
  CryptoGames.SM.Thm1L17.boolBias_le_of_closeByFinset
    (CryptoGames.SM.Thm1L17.closeByFinset_bind oa fun o =>
      closeByBucketSum_run (sm o) Δ qep hΔ (A o) (fun b z => pure (b == z.1 || z.2.win))
        (fun b z => pure (b == z.1 || z.2.win)) (fun _ _ _ _ => rfl))

/-- Stage-2 `canon`-bucket bound on the `Config.h1` `s.win` probability (bucketed counterpart of
`CryptoGames.LibsignalSM.Proofs.Refinement.run_win_prob_le_auth`). -/
theorem run_win_prob_le_bucketAuth (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (hΔ : 0 < Δ)
    (A : Adversary St Msg Coins C)
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins] :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
      run sm Δ qep Config.h1 b A >>= fun (_, s) => pure s.win] {true} ≤
      ∑ tL ∈ admissibleLastLeakGuesses Δ (qep + 1),
        bucketAuthAdvantage sm Δ qep tL (challSim Δ qep A) := by
  have h1 := (closeByBucketSum_run sm Δ qep hΔ A (fun _ z => pure z.2.win)
    (fun _ _ => pure false) (fun _ _ _ hw => by simp [hw]) {true}).1
  have hfalse : 𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
      run sm Δ qep Config.h2 b A >>= fun _ => (pure false : ProbComp Bool)] {true} = 0 := by
    rw [evalDist_bind_congr_of_support _ _ (fun _ => (pure false : ProbComp Bool))
      (fun _ _ => OracleComp.evalDist_bind_const _ _), OracleComp.evalDist_bind_const]
    simp
  rwa [hfalse, zero_add] at h1

end

end CryptoGames.SM.BucketAuthBridge

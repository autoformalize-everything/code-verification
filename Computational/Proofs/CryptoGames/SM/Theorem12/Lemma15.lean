/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Reductions -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.FSAEAD.Lazy -- proof-setup: allow-public-import
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Proof of Lemma 15

**Checked by Lean.** Proves `PrivL15.lemma15_proof` (ACD19 §5.3.3, Lemma 15): in the ideal
PRF-PRNG world (`b = true`), the privacy bias of `redPRNGPriv` is at most
`FSAEAD.advantage fs redFSPriv + 2 * FSAEAD.advantage fs redFSPrivCoin` (`DEV-SM25`).
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory CryptoGames.Lazy

namespace CryptoGames.SM.Construction.PrivL15

open CryptoGames.SM.Construction Engine
open Function (update update_self update_of_ne)
open SM.GameState (safeCh safeInj corrAllowed inTransit afterCorr leak accept delete record epMgmt)

/-! ### `CloseBy` and post-`win` helpers -/

section Helpers

theorem DEq.of_evalDist_eq {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {x y : ProbComp α} (h : 𝒟[x] = 𝒟[y]) : DEq x y := fun F => by
  rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete, h]

theorem evalDist_uniformBool_beq (x : Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => pure (b == x)] =
      𝒟[($ᵗ Bool : ProbComp Bool)] := by
  cases x
  · conv_rhs => rw [← bind_pure ($ᵗ Bool : ProbComp Bool)]
    ext s hs
    rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete,
      Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
      Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
      lintegral_fintype, lintegral_fintype, Fintype.sum_bool, Fintype.sum_bool]
    simp [add_comm]
  · simp

theorem boolBias_uniformBool : 𝒟[($ᵗ Bool : ProbComp Bool)].boolBias = 0 := by
  rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure]; simp

@[expose] def CloseBy (cR cM cL : ProbComp Bool) : Prop :=
  ∀ s : Set Bool,
    𝒟[cR] s ≤ 𝒟[cM] s + 𝒟[cL] {true} ∧ 𝒟[cM] s ≤ 𝒟[cR] s + 𝒟[cL] {true}

theorem closeBy_of_eq {cR cM cL : ProbComp Bool} (h : cR = cM) : CloseBy cR cM cL := fun s => by
  rw [h]; exact ⟨le_self_add, le_self_add⟩

theorem closeBy_of_evalDist_eq_one {cR cM cL : ProbComp Bool}
    (h : 𝒟[cL] {true} = 1) : CloseBy cR cM cL := fun s => by
  rw [h]; exact ⟨prob_le_one.trans le_add_self, prob_le_one.trans le_add_self⟩

theorem closeBy_bind {α : Type} (oa : ProbComp α) {fR fM fL : α → ProbComp Bool}
    (h : ∀ a, CloseBy (fR a) (fM a) (fL a)) : CloseBy (oa >>= fR) (oa >>= fM) (oa >>= fL) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a
  | query_bind t k ih =>
    intro s
    have h1 : ∀ (g : unifSpec.Range t → ProbComp Bool) (ev : Set Bool),
        𝒟[(liftM (OracleSpec.query t) : ProbComp _) >>= g] ev =
          ∫⁻ u, 𝒟[g u] ev ∂𝒟[(liftM (OracleSpec.query t) : ProbComp _)] := fun _ _ => by
      rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    simp only [bind_assoc]
    rw [h1 _ s, h1 _ s, h1 _ {true}, ← lintegral_add_left Measurable.of_discrete, ← lintegral_add_left Measurable.of_discrete]
    exact ⟨lintegral_mono fun u => (ih u s).1, lintegral_mono fun u => (ih u s).2⟩

theorem boolDist_le_of_closeBy {cR cM cL : ProbComp Bool} (h : CloseBy cR cM cL) :
    𝒟[cR].boolDist 𝒟[cM] ≤ 𝒟[cL] {true} := by
  rw [Measure.boolDist]; exact ENNReal.absDiff_le_iff.mpr (h {true})

end Helpers

/-! ### `redFSPrivCoin` advantage -/

section FSAEADWin

variable {K SS RS AD M E : Type} [DecidableEq AD] [DecidableEq M] [DecidableEq E]
  (fs : FSAEADScheme K SS RS AD M E)

local notation "FSSt" => FSAEAD.State SS RS AD M E

abbrev fsFullImpl : QueryImpl (unifSpec + FSAEAD.spec SS RS AD M E) (StateT FSSt ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT FSSt ProbComp) + FSAEAD.oracleImpl fs

private theorem win_of_mem_support_simulateQ_fsFullImpl {α : Type}
    (oa : FSAEAD.AdversaryComp SS RS AD M E α) :
    ∀ {st : FSSt} {z : α × FSSt}, st.win = true →
      z ∈ support ((simulateQ (fsFullImpl fs) oa).run st) → z.2.win = true := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st z hwin hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hwin
  | query_bind q k ih =>
    intro st z hwin hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨⟨u, st₁⟩, h₁, h₂⟩
    refine ih u ?_ h₂
    rcases q with n | (((((q | q) | _) | _) | q) | q)
    · change (u, st₁) ∈ support ((liftM (query (spec := unifSpec) n : ProbComp _) : StateT FSSt ProbComp _).run st) at h₁
      rw [StateT.run_monadLift, MonadAttach.mem_support_bind] at h₁
      rcases h₁ with ⟨_, _, h₁⟩; rw [support_pure, Set.mem_singleton_iff] at h₁; cases h₁; exact hwin
    all_goals
      simp only [fsFullImpl, QueryImpl.add_apply, FSAEAD.oracleImpl,
        FSAEAD.transmitImpl, FSAEAD.transmit, FSAEAD.challengeImpl, FSAEAD.challenge,
        FSAEAD.corruptSenderImpl, FSAEAD.corruptSender, FSAEAD.corruptReceiverImpl, FSAEAD.corruptReceiver,
        FSAEAD.deliverImpl, FSAEAD.deliver, FSAEAD.injectImpl, FSAEAD.inject,
        StateT.run_modifyGet, support_pure, Set.mem_singleton_iff] at h₁
      repeat (any_goals split at h₁)
      all_goals (injection h₁ with _ hst; subst hst; simp [FSAEAD.State.removeFromTransit, hwin])

theorem measure_bool_true_add_false (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ {true} + μ {false} = 1 := by
  have huniv : μ Set.univ = 1 := measure_univ
  have heq : (Set.univ : Set Bool) = {true} ∪ {false} := by ext x; cases x <;> simp
  rwa [heq, measure_union (by simp) MeasurableSet.of_discrete] at huniv

theorem boolBias_coin_or_win (X : ProbComp Bool) :
    𝒟[X >>= fun w => if w then pure true else ($ᵗ Bool : ProbComp Bool)].boolBias = 𝒟[X] {true} := by
  have htrue : 𝒟[X >>= fun w => if w then pure true else ($ᵗ Bool : ProbComp Bool)] {true} = 2⁻¹ + 2⁻¹ * 𝒟[X] {true} := by
    have hcoin : 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 2⁻¹ := by simp
    rw [evalDist_bind_of_discrete, Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      lintegral_fintype, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, evalDist_pure, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator_of_mem (Set.mem_singleton true), Pi.one_apply, one_mul, hcoin]
    have hsum := measure_bool_true_add_false 𝒟[X]
    have h1 : (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := by simpa only [one_div] using (ENNReal.add_halves 1).symm
    calc 𝒟[X] {true} + 2⁻¹ * 𝒟[X] {false} = (2⁻¹ + 2⁻¹) * 𝒟[X] {true} + 2⁻¹ * 𝒟[X] {false} := by rw [← h1, one_mul]
      _ = 2⁻¹ * (𝒟[X] {true} + 𝒟[X] {false}) + 2⁻¹ * 𝒟[X] {true} := by ring
      _ = 2⁻¹ + 2⁻¹ * 𝒟[X] {true} := by rw [hsum, mul_one]
  rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure, one_div, htrue]
  have hsub : ENNReal.absDiff (2⁻¹ + 2⁻¹ * 𝒟[X] {true}) 2⁻¹ = 2⁻¹ * 𝒟[X] {true} := le_antisymm
    (ENNReal.absDiff_le_iff.mpr ⟨le_rfl, le_self_add.trans le_self_add⟩)
    ((ENNReal.add_le_add_iff_left (by norm_num)).mp (ENNReal.absDiff_le_iff.mp le_rfl).1)
  rw [hsub, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

theorem evalDist_sampleT_bool_run (st : FSSt) :
    ((simulateQ (fsFullImpl fs) (sampleT Bool)).run st : ProbComp _) =
      (·, st) <$> ($ᵗ Bool : ProbComp Bool) := by
  simp [sampleT, fsFullImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]

theorem evalDist_coin_or_win (b : Bool) (st : FSSt) :
    𝒟[((simulateQ (fsFullImpl fs) (sampleT Bool)).run st : ProbComp _) >>=
        fun z => pure (b == z.1 || z.2.win)] =
      𝒟[if st.win then (pure true : ProbComp Bool) else ($ᵗ Bool : ProbComp Bool)] := by
  rw [evalDist_sampleT_bool_run, bind_map_left]
  cases hwin : st.win
  · simpa [hwin, Bool.beq_comm] using evalDist_uniformBool_beq b
  · simp [hwin]

theorem advantage_bind_sampleT_bool [SampleableType K] {α : Type}
    (C : FSAEAD.AdversaryComp SS RS AD M E α) :
    FSAEAD.advantage fs
        (show FSAEAD.AdversaryComp SS RS AD M E Bool from C >>= fun _ => sampleT Bool) =
      𝒟[do
        let b ← $ᵗ Bool; let k ← $ᵗ K
        let (_, st) ← (simulateQ (fsFullImpl fs) C).run (FSAEAD.initState fs k b)
        pure st.win] {true} := by
  unfold FSAEAD.advantage; rw [← boolBias_coin_or_win]; congr 1
  refine DEq.evalDist_eq ?_; unfold FSAEAD.game; simp only [bind_assoc, pure_bind]
  refine DEq.bind_right _ fun b => DEq.bind_right _ fun k => ?_
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
  exact DEq.bind_right _ fun z => DEq.of_evalDist_eq (evalDist_coin_or_win fs b z.2)

end FSAEADWin

/-! ### Engine execution helpers -/

section GenericEngine

variable {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS K : Type}
  {Γ T Sig SS RS M E CCoins : Type} {Γv Sv SSv RSv HS : Type}

local notation "OIm" => QueryImpl tspec (StateT OS ProbComp)
local notation "ESv" => EState (VP Γv T Sv SSv RSv) M (Header T × E) HS
local notation "EMv" => EM tspec Γv T Sv SSv RSv M E HS
local notation "Hkv" => Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv
local notation "HkFS" => Hooks (FSAEAD.spec SS RS (Header T) M E) HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv
local notation "FSSt" => FSAEAD.State SS RS (Header T) M E
local notation "FSS" => FSAEADScheme K SS RS (Header T) M E
local notation "AdvS" => unifSpec + spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

@[expose] def outerFull (oimpl : OIm) : QueryImpl (unifSpec + tspec) (StateT OS ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT OS ProbComp) + oimpl

@[expose] def runHM (oimpl : OIm) {α : Type} (x : HM tspec HS α) (h : HS) (os : OS) :
    ProbComp ((α × HS) × OS) :=
  (simulateQ (outerFull oimpl) (x.run h)).run os

@[expose] def runEM (oimpl : OIm) {α : Type} (x : EMv α) (s : ESv × OS) :
    ProbComp (α × (ESv × OS)) :=
  (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ (outerFull oimpl) (x.run s.1)).run s.2

@[expose] def privOutP [DecidableEq M] {VPt C HSt : Type} (Δ : ℕ) (π : Policy) (b b' : Bool)
    (es : EState VPt M C HSt) : ProbComp Bool :=
  if !es.abort && lastLeakGuessAdmissible Δ π.tL π.tStar && canon π.tStar es.g == π.tL then pure (b == b')
  else ($ᵗ Bool : ProbComp Bool)

@[expose] def fsPrivOut [DecidableEq M] {VPt C HSt : Type} (Δ : ℕ) (π : Policy) (b b' : Bool)
    (es : EState VPt M C HSt) (win : Bool) : ProbComp Bool :=
  if win then pure true else privOutP Δ π b b' es

section EngEval
variable [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]

@[expose] def evalEng (oimpl : OIm) (hk : Hkv) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (π : Policy) (b : Bool) (oa : OracleComp AdvS Bool) (s : ESv × OS) : ProbComp Bool :=
  runEM oimpl (simulateQ (implE hk Δ qep maxSkip cfg π) oa) s >>= fun r => privOutP Δ π b r.1 r.2.1

@[expose] def evalEngM (fs : FSS) (hk : HkFS) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (π : Policy) (b : Bool) (oa : OracleComp AdvS Bool) (s : ESv × FSSt) : ProbComp Bool :=
  runEM (FSAEAD.oracleImpl fs) (simulateQ (implE hk Δ qep maxSkip cfg π) oa) s >>=
    fun r => fsPrivOut Δ π b r.1 r.2.1 r.2.2.win

@[expose] def evalEngL (fs : FSS) (hk : HkFS) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (π : Policy) (oa : OracleComp AdvS Bool) (s : ESv × FSSt) : ProbComp Bool :=
  runEM (FSAEAD.oracleImpl fs) (simulateQ (implE hk Δ qep maxSkip cfg π) oa) s >>=
    fun r => pure r.2.2.win

end EngEval

theorem runEM_pure (oimpl : OIm) {α : Type} (a : α) (s : ESv × OS) :
    runEM oimpl (pure a : EMv α) s = pure (a, s) := by simp [runEM]

theorem runEM_bind (oimpl : OIm) {α β : Type} (x : EMv α) (f : α → EMv β) (s : ESv × OS) :
    runEM oimpl (x >>= f) s = runEM oimpl x s >>= fun r => runEM oimpl (f r.1) r.2 := by
  simp [runEM, StateT.run_bind, simulateQ_bind, map_bind, bind_map_left]

private theorem runEM_get (oimpl : OIm) (s : ESv × OS) :
    runEM oimpl (get : EMv _) s = pure (s.1, s) := by simp [runEM]

private theorem runEM_abort_pure (oimpl : OIm) {α : Type} (a : α) (s : ESv × OS) :
    runEM oimpl (do abortE; pure a) s = pure (a, ({ s.1 with abort := true }, s.2)) := by
  simp [runEM, abortE]

theorem simulateQ_outerFull_sampleT (oimpl : OIm) (α : Type) [SampleableType α] (os : OS) :
    (simulateQ (outerFull oimpl) (sampleT (tspec := tspec) α)).run os =
      (·, os) <$> ($ᵗ α : ProbComp α) := by
  simp [sampleT, outerFull, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]

theorem simulateQ_outerFull_privOut [DecidableEq M] {VPt C HSt : Type}
    (oimpl : OIm) (Δ : ℕ) (π : Policy) (b b' : Bool) (es : EState VPt M C HSt) (os : OS) :
    Prod.fst <$> (simulateQ (outerFull oimpl) (privOut Δ π b b' es)).run os =
      privOutP Δ π b b' es := by
  unfold privOut privOutP
  split <;> simp [outerFull, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]

section EngEval2
variable [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]

@[expose] def evalAfterInitL (oimpl : OIm) (hk : Hkv) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (π : Policy) (b : Bool) (oa : OracleComp AdvS Bool)
    (r : (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv) × HS) × OS) : ProbComp Bool :=
  match r.1.1 with
  | none => ($ᵗ Bool : ProbComp Bool)
  | some (vA, vB) =>
    evalEng oimpl hk Δ qep maxSkip cfg π b oa
      ({ g := { st := fun P => match P with | .A => vA | .B => vB, b }, h := r.1.2 }, r.2)

@[expose] def evalAfterInitM (fs : FSS) (hk : HkFS) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (π : Policy) (b b₀ : Bool) (oa : OracleComp AdvS Bool)
    (r : (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv) × HS) × FSSt) : ProbComp Bool :=
  match r.1.1 with
  | none => if r.2.win then pure true else ($ᵗ Bool : ProbComp Bool)
  | some (vA, vB) =>
    evalEngM fs hk Δ qep maxSkip cfg π b oa
      ({ g := { st := fun P => match P with | .A => vA | .B => vB, b := b₀ }, h := r.1.2 }, r.2)

@[expose] def evalAfterInitCoin (fs : FSS) (hk : HkFS) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (π : Policy) (b₀ : Bool) (oa : OracleComp AdvS Bool)
    (r : (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv) × HS) × FSSt) : ProbComp Bool :=
  match r.1.1 with
  | none => pure r.2.win
  | some (vA, vB) =>
    evalEngL fs hk Δ qep maxSkip cfg π oa
      ({ g := { st := fun P => match P with | .A => vA | .B => vB, b := b₀ }, h := r.1.2 }, r.2)

end EngEval2

section EngEvalLemmas
variable [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]

private theorem evalEng_query_bind (oimpl : OIm) (hk : Hkv) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (π : Policy) (b : Bool) (q : (AdvS).Domain) (k : (AdvS).Range q → OracleComp AdvS Bool)
    (s : ESv × OS) :
    evalEng oimpl hk Δ qep maxSkip cfg π b (query q >>= k) s =
      runEM oimpl (implE hk Δ qep maxSkip cfg π q) s >>=
        fun r => evalEng oimpl hk Δ qep maxSkip cfg π b (k r.1) r.2 := by
  simp [evalEng, simulateQ_bind, simulateQ_query, runEM_bind]

private theorem evalEngM_query_bind (fs : FSS) (hk : HkFS) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (π : Policy) (b : Bool) (q : (AdvS).Domain) (k : (AdvS).Range q → OracleComp AdvS Bool)
    (s : ESv × FSSt) :
    evalEngM fs hk Δ qep maxSkip cfg π b (query q >>= k) s =
      runEM (FSAEAD.oracleImpl fs) (implE hk Δ qep maxSkip cfg π q) s >>=
        fun r => evalEngM fs hk Δ qep maxSkip cfg π b (k r.1) r.2 := by
  simp [evalEngM, simulateQ_bind, simulateQ_query, runEM_bind]

theorem evalEngL_query_bind (fs : FSS) (hk : HkFS) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (π : Policy) (q : (AdvS).Domain) (k : (AdvS).Range q → OracleComp AdvS Bool)
    (s : ESv × FSSt) :
    evalEngL fs hk Δ qep maxSkip cfg π (query q >>= k) s =
      runEM (FSAEAD.oracleImpl fs) (implE hk Δ qep maxSkip cfg π q) s >>=
        fun r => evalEngL fs hk Δ qep maxSkip cfg π (k r.1) r.2 := by
  simp [evalEngL, simulateQ_bind, simulateQ_query, runEM_bind]

theorem evalEngL_eq_one_of_win (fs : FSS) (hk : HkFS) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (π : Policy) (oa : OracleComp AdvS Bool) (s : ESv × FSSt) (hwin : s.2.win = true) :
    𝒟[evalEngL fs hk Δ qep maxSkip cfg π oa s] {true} = 1 := by
  unfold evalEngL runEM; rw [bind_map_left]
  rw [evalDist_bind_congr_of_support _ _ (fun _ => pure true)
    (fun z hz => by simp [win_of_mem_support_simulateQ_fsFullImpl fs _ hwin hz]),
    OracleComp.evalDist_bind_const]; simp

end EngEvalLemmas

end GenericEngine

/-! ### Eager `PRFPRNG` key slot -/

section EagerPRNG

variable {KR Sig I K : Type}

local notation "PGS" => PRFPRNG.GameState Sig I K

/-- A 3-state slot for pre-sampling the first uniform output of `chall-prng` or `chall-prf`. -/
inductive KeySlot (K : Type) where
  | unknown : KeySlot K
  | ready : K → KeySlot K
  | done : KeySlot K

@[expose] def fillKey [SampleableType K] (_ : PGS) : KeySlot K → ProbComp (KeySlot K)
  | .unknown => KeySlot.ready <$> ($ᵗ K)
  | sl => pure sl

@[expose] def consumeKey [SampleableType K] : KeySlot K → ProbComp (K × KeySlot K)
  | .unknown => (·, .done) <$> ($ᵗ K)
  | .ready k => pure (k, .done)
  | .done => (·, .done) <$> ($ᵗ K)

abbrev EagerState (Sig I K : Type) := PRFPRNG.GameState Sig I K × KeySlot K
abbrev EagerM (Sig I K : Type) := StateT (EagerState Sig I K) ProbComp

@[expose] def liftPG {α : Type} (x : StateT PGS ProbComp α) : EagerM Sig I K α :=
  StateT.mk fun s => (fun r => (r.1, (r.2, s.2))) <$> x.run s.1

@[expose] def drawKey [SampleableType K] : EagerM Sig I K K :=
  StateT.mk fun s => (fun r => (r.1, (s.1, r.2))) <$> consumeKey s.2

local notation "fk" => fillKey (Sig := Sig) (I := I) (K := K)
local notation "EMg" => EagerM Sig I K

private theorem fillKey_idem [SampleableType K] : Idem fk := fun _ sl => by
  cases sl <;> simp only [fillKey, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] <;> exact DEq.refl _

private theorem comm_liftPG [SampleableType K] {α : Type} (x : StateT PGS ProbComp α) : Comm fk (liftPG x) := by
  rintro ⟨g, sl⟩
  have hfg : ∀ g' : PGS, fillKey g' = fillKey g := fun _ => rfl
  simp only [fillSt, fillOut, liftPG, StateT.run_mk, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind, hfg]
  exact (DEq.swap _ _ _).trans (DEq.bind_right _ fun _ => by simpa only [bind_assoc] using DEq.bind_left (fillKey_idem g sl) _)

private theorem comm_drawKey [SampleableType K] : Comm fk drawKey := by
  rintro ⟨g, sl⟩
  cases sl <;> simp only [fillSt, fillOut, fillKey, drawKey, consumeKey, StateT.run_mk,
    map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] <;> exact DEq.refl _

@[expose] def NonReady : KeySlot K → Prop
  | .ready _ => False
  | _ => True

theorem consumeKey_of_nonReady [SampleableType K] {sl : KeySlot K} (h : NonReady sl) :
    consumeKey sl = (·, .done) <$> ($ᵗ K) := by cases sl <;> first | rfl | cases h

@[expose] def StepNR {α : Type} (m₁ : EMg α) (m₂ : StateT PGS ProbComp α) : Prop :=
  ∀ g sl, NonReady sl →
    Prod.map id Prod.fst <$> m₁.run (g, sl) = m₂.run g ∧ ∀ z ∈ support (m₁.run (g, sl)), NonReady z.2.2

private theorem stepNR_pure {α : Type} (a : α) : StepNR (Sig := Sig) (I := I) (K := K) (Pure.pure a) (Pure.pure a) :=
  fun _ _ hsl => by simp [hsl]

private theorem stepNR_bind {α β : Type} {x₁ : EMg α} {x₂ : StateT PGS ProbComp α}
    {f₁ : α → EMg β} {f₂ : α → StateT PGS ProbComp β}
    (hx : StepNR x₁ x₂) (hf : ∀ a, StepNR (f₁ a) (f₂ a)) : StepNR (x₁ >>= f₁) (x₂ >>= f₂) := by
  intro g sl hsl; obtain ⟨h1, h2⟩ := hx g sl hsl
  refine ⟨?_, fun z hz => ?_⟩
  · simp only [StateT.run_bind, map_bind]; rw [← h1, bind_map_left]
    exact bind_congr_of_forall_mem_support _ fun z hz => (hf z.1 z.2.1 z.2.2 (h2 z hz)).1
  · simp only [StateT.run_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨w, hw, hz⟩; exact (hf w.1 w.2.1 w.2.2 (h2 w hw)).2 z hz

private theorem stepNR_liftPG {α : Type} (x : StateT PGS ProbComp α) : StepNR (liftPG x) x := fun g sl hsl =>
  ⟨by simp [liftPG], fun z hz => by simp only [liftPG, StateT.run_mk, support_map, Set.mem_image] at hz; rcases hz with ⟨_, _, rfl⟩; exact hsl⟩

private theorem stepNR_drawKey [SampleableType K] : StepNR (Sig := Sig) (I := I) (K := K) drawKey (liftM ($ᵗ K : ProbComp K)) := by
  intro g sl hsl; have hc := consumeKey_of_nonReady hsl
  refine ⟨by simp [drawKey, hc, StateT.run_monadLift, map_eq_bind_pure_comp], fun z hz => ?_⟩
  simp only [drawKey, hc, StateT.run_mk, support_map, Set.mem_image] at hz; rcases hz with ⟨_, ⟨_, _, rfl⟩, rfl⟩; trivial

private theorem comm_ite [SampleableType K] {α : Type} {c : Bool} {x y : EMg α} (ht : Comm fk x) (hf : Comm fk y) :
    Comm fk (if c then x else y) := by cases c <;> assumption

private theorem stepNR_ite {α : Type} {c : Bool} {x₁ y₁ : EMg α} {x₂ y₂ : StateT PGS ProbComp α}
    (ht : StepNR x₁ x₂) (hf : StepNR y₁ y₂) : StepNR (if c then x₁ else y₁) (if c then x₂ else y₂) := by cases c <;> assumption

variable [DecidableEq I] [SampleableType I] [SampleableType K] (prng : PRFPRNG KR Sig I K)

@[expose] def eagerProcess : QueryImpl (Option I →ₒ Option K) (EagerM Sig I K) := fun inp =>
  liftPG (PRFPRNG.processImpl prng inp)

@[expose] def eagerChallPrng : QueryImpl (Option I →ₒ Option K) (EagerM Sig I K) := fun inp => do
  let s ← liftPG get
  let (inp', fresh) ← liftPG (PRFPRNG.samIfNec inp : ProbComp (I × Bool))
  if (s.corr && !fresh) || s.prf then return none
  let (σ', R) := prng.up s.σ inp'
  liftPG (set { s with σ := σ', corr := false, prng := true })
  if s.b then let R' ← drawKey; return some R' else return some R

@[expose] def eagerChallPrf : QueryImpl (I →ₒ Option (Sig × K)) (EagerM Sig I K) := fun inp => do
  let s ← liftPG get
  if s.corr || s.prng then return none
  let (σ', R) := prng.up s.σ inp
  liftPG (set { s with prf := true })
  if s.b then
    match s.table.lookup inp with
    | some R' => return some (σ', R')
    | none =>
      let R' ← drawKey
      liftPG (modify fun s => { s with table := (inp, R') :: s.table })
      return some (σ', R')
  else return some (σ', R)

@[expose] def eagerCorr : QueryImpl (Unit →ₒ Option Sig) (EagerM Sig I K) := fun u =>
  liftPG (PRFPRNG.corrImpl u)

@[expose] def eagerOracleImpl : QueryImpl (PRFPRNG.spec Sig I K) (EagerM Sig I K) :=
  eagerProcess prng + eagerChallPrng prng + eagerChallPrf prng +
    (eagerCorr : QueryImpl _ (EagerM Sig I K))

private theorem comm_eagerOracleImpl (q : (unifSpec + PRFPRNG.spec Sig I K).Domain) :
    Comm (fillKey (Sig := Sig) (I := I) (K := K)) (outerFull (eagerOracleImpl prng) q) := by
  rcases q with n | (((inp | inp) | inp) | _)
  · exact comm_liftPG (query (spec := unifSpec) n)
  · exact comm_liftPG _
  · change Comm fillKey (eagerChallPrng prng inp); unfold eagerChallPrng
    refine Comm.bind (comm_liftPG _) fun s => Comm.bind (comm_liftPG _) fun ⟨_, _⟩ =>
      comm_ite (Comm.pure fillKey_idem _) (Comm.bind (comm_liftPG _) fun _ =>
        comm_ite (Comm.bind comm_drawKey fun _ => Comm.pure fillKey_idem _) (Comm.pure fillKey_idem _))
  · change Comm fillKey (eagerChallPrf prng inp); unfold eagerChallPrf
    refine Comm.bind (comm_liftPG _) fun s => comm_ite (Comm.pure fillKey_idem _)
      (Comm.bind (comm_liftPG _) fun _ => comm_ite ?_ (Comm.pure fillKey_idem _))
    cases s.table.lookup inp
    · exact Comm.bind comm_drawKey fun _ => Comm.bind (comm_liftPG _) fun _ => Comm.pure fillKey_idem _
    · exact Comm.pure fillKey_idem _
  · exact comm_liftPG _

private theorem eagerOracleImpl_step (q : (unifSpec + PRFPRNG.spec Sig I K).Domain) :
    StepNR (outerFull (eagerOracleImpl prng) q) (outerFull (PRFPRNG.oracleImpl prng) q) := by
  rcases q with n | (((inp | inp) | inp) | _)
  · exact stepNR_liftPG (query (spec := unifSpec) n)
  · exact stepNR_liftPG (PRFPRNG.processImpl prng inp)
  · change StepNR (eagerChallPrng prng inp) (PRFPRNG.challPrngImpl prng inp)
    unfold eagerChallPrng PRFPRNG.challPrngImpl
    refine stepNR_bind (stepNR_liftPG _) fun s => stepNR_bind (stepNR_liftPG _) fun ⟨_, _⟩ =>
      stepNR_ite (stepNR_pure _) (stepNR_bind (stepNR_liftPG _) fun _ =>
        stepNR_ite (stepNR_bind stepNR_drawKey fun _ => stepNR_pure _) (stepNR_pure _))
  · change StepNR (eagerChallPrf prng inp) (PRFPRNG.challPrfImpl prng inp)
    unfold eagerChallPrf PRFPRNG.challPrfImpl
    refine stepNR_bind (stepNR_liftPG _) fun s => stepNR_ite (stepNR_pure _)
      (stepNR_bind (stepNR_liftPG _) fun _ => stepNR_ite ?_ (stepNR_pure _))
    cases s.table.lookup inp
    · exact stepNR_bind stepNR_drawKey fun _ => stepNR_bind (stepNR_liftPG _) fun _ => stepNR_pure _
    · exact stepNR_pure _
  · exact stepNR_liftPG (PRFPRNG.corrImpl ())

theorem branch_true_eq_eager [SampleableType KR] (B : PRFPRNG.Adversary Sig I K) :
    𝒟[PRFPRNG.branch prng true B] =
      𝒟[do
        let kr ← $ᵗ KR; let k_fs ← $ᵗ K
        (simulateQ (outerFull (eagerOracleImpl prng)) B).run'
          ({ σ := prng.init kr, b := true }, .ready k_fs)] := by
  have hnr_all : ∀ {α : Type} (oa : PRFPRNG.AdversaryComp Sig I K α) (s : EagerState Sig I K), NonReady s.2 →
      Prod.map id Prod.fst <$> (simulateQ (outerFull (eagerOracleImpl prng)) oa).run s =
        (simulateQ (outerFull (PRFPRNG.oracleImpl prng)) oa).run s.1 := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure a => intro s _; simp
    | query_bind q k ih =>
      intro s hs; obtain ⟨h1, h2⟩ := eagerOracleImpl_step prng q s.1 s.2 hs
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, map_bind]
      rw [← h1, bind_map_left]
      exact bind_congr_of_forall_mem_support _ fun z hz => ih z.1 z.2 (h2 z hz)
  refine DEq.evalDist_eq (DEq.bind_right _ fun kr => ?_)
  set g₀ : PGS := { σ := prng.init kr, b := true }
  set mE := (simulateQ (outerFull (eagerOracleImpl prng)) B).run (g₀, .unknown)
  have hnr : Prod.fst <$> mE = (simulateQ (outerFull (PRFPRNG.oracleImpl prng)) B).run' g₀ := by
    change Prod.fst <$> mE = Prod.fst <$> (simulateQ (outerFull (PRFPRNG.oracleImpl prng)) B).run g₀
    rw [← hnr_all B (g₀, .unknown) trivial]; simp [mE]
  change DEq ((simulateQ (outerFull (PRFPRNG.oracleImpl prng)) B).run' g₀) _; rw [← hnr]
  have hcomm := Comm.simulateQ fillKey_idem (comm_eagerOracleImpl prng) B (g₀, .unknown)
  refine ((map_fillOut (fill := fillKey) (fun a _ => a) mE).symm.trans
    ((DEq.map hcomm.symm Prod.fst).trans (map_fillOut (fill := fillKey) (fun a _ => a) _))).trans ?_
  simp only [fillSt, fillKey, StateT.run', map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  exact DEq.refl _

end EagerPRNG

/-! ### Simulation invariant `Inv15` -/

section Invariant

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}

local notation "CKAS" => CKAScheme KC Γ CCoins T I
local notation "PRNGS" => PRFPRNG KR Sig I K
local notation "FSS" => FSAEADScheme K SS RS (Header T) M E
local notation "FSSt" => FSAEAD.State SS RS (Header T) M E
local notation "FSs" => FSState T Sig K I SS RS E
local notation "PRNGs" => PRNGState T Sig K
local notation "EagSt" => EagerState Sig I K
local notation "VPL" => VP Γ T (Option Sig) SS RS
local notation "VPR" => VP Γ T Sig (Option SS) (Option RS)
local notation "CtxL" => Ctx Γ T (Option Sig) SS RS M E
local notation "CtxR" => Ctx Γ T Sig (Option SS) (Option RS) M E
local notation "moP(" l "," s ")" => Mode.mk false l s
local notation "poP(" l "," s ")" => Policy.mk false l s
local notation "hkP(" c "," p "," f "," l "," s ")" => hooksPRNG c p f (Mode.mk false l s)
local notation "hkF(" c "," p "," f "," d "," l "," s ")" => hooksFS c p f d (Mode.mk false l s) 0
local notation "epMax(" g ")" => max (GameState.epoch g Party.A) (GameState.epoch g Party.B)
local notation "unhealed(" l "," e "," s ")" => e < s ∧ ¬(Option.isSome l && decide (e < healEpoch l))

private theorem upd_f {α β : Type} {f : Party → α} {P : Party} {v : α} {g : Party → β} {p : α → β}
    (hP : p v = g P) (hO : ∀ Q, p (f Q) = g Q) (Q : Party) : p (update f P v Q) = g Q := by
  rcases eq_or_ne Q P with rfl | hne
  · simpa using hP
  · simpa [update_of_ne hne] using hO Q

private theorem upd_eq {α β γ : Type} {f : Party → α} {g : Party → β} {P : Party} {v : α} {w : β}
    {p : α → γ} {q : β → γ} (hP : p v = q w) (hO : ∀ Q, p (f Q) = q (g Q)) (Q : Party) :
    p (update f P v Q) = q (update g P w Q) := by
  rcases eq_or_ne Q P with rfl | hne
  · simpa using hP
  · simpa [update_of_ne hne] using hO Q

private theorem upd_rel3 {α β γ : Type} {f : Party → α} {g : Party → β} {k : Party → γ}
    {P : Party} {v : α} {w : β} {u : γ} {R : α → β → γ → Prop}
    (hP : R v w u) (hO : ∀ Q, R (f Q) (g Q) (k Q)) (Q : Party) :
    R (update f P v Q) (update g P w Q) (update k P u Q) := by
  rcases eq_or_ne Q P with rfl | hne
  · simpa using hP
  · simpa [update_of_ne hne] using hO Q

private theorem upd_proj_eq {α β : Type} {f : Party → α} {P : Party} {v : α} (p : α → β)
    (hP : p v = p (f P)) (Q : Party) : p (update f P v Q) = p (f Q) :=
  upd_f hP (fun _ => rfl) Q

private theorem Party.sendsIn_eq_senderOf (P : Party) (e : ℕ) :
    P.sendsIn e = true ↔ P = Party.senderOf e := by cases P <;> simp [Party.sendsIn, Party.senderOf]

theorem Party.sendsIn_false_iff_receiverOf (P : Party) (e : ℕ) :
    P.sendsIn e = false ↔ P = Party.receiverOf e := by
  unfold Party.sendsIn Party.receiverOf Party.senderOf
  cases P <;> split_ifs <;> simp_all [Party.other]

theorem Party.sendsIn_succ (P : Party) (e : ℕ) : P.sendsIn (e + 1) = !P.sendsIn e := by
  cases P <;> simp only [Party.sendsIn]
  · cases h1 : decide ((e + 1) % 2 = 1) <;> cases h2 : decide (e % 2 = 1) <;> simp_all <;> omega
  · cases h1 : decide ((e + 1) % 2 = 0) <;> cases h2 : decide (e % 2 = 0) <;> simp_all <;> omega

theorem Party.senderOf_ne_receiverOf (e : ℕ) : Party.senderOf e ≠ Party.receiverOf e := by
  simp [Party.receiverOf]; exact (Party.other_ne _).symm

theorem Party.other_receiverOf (e : ℕ) : (Party.receiverOf e).other = Party.senderOf e :=
  Party.other_other (Party.senderOf e)

private theorem Party.le_max_apply (f : Party → ℕ) (P : Party) : f P ≤ max (f .A) (f .B) := by
  cases P; exact le_max_left _ _; exact le_max_right _ _

theorem Party.eq_senderOf_or_receiverOf (P : Party) (e : ℕ) :
    P = Party.senderOf e ∨ P = Party.receiverOf e := by
  cases h : P.sendsIn e
  · exact Or.inr ((Party.sendsIn_false_iff_receiverOf P e).mp h)
  · exact Or.inl ((Party.sendsIn_eq_senderOf P e).mp h)

theorem find?_filter_of_imp {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ a ∈ l, q a = true → p a = true) : (l.filter p).find? q = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    by_cases hq : q a = true
    · simp [List.filter, h a List.mem_cons_self hq, List.find?, hq]
    · simp only [Bool.not_eq_true] at hq
      cases hp : p a <;> simp [List.filter, hp, List.find?, hq, ih']

private theorem healedBy_maxOpt_false_of_false {tL : Option ℕ} {Δ l t : ℕ}
    (h : healedBy tL Δ t = false) : healedBy (some (maxOpt tL l)) Δ t = false := by
  cases tL with
  | none => cases h
  | some l₀ => dsimp only [healedBy, maxOpt] at h ⊢; rw [decide_eq_false_iff_not] at h ⊢; omega

private theorem healedBy_maxOpt_false_of_le {tL : Option ℕ} {Δ l t : ℕ}
    (hl : t ≤ l) (hΔ : 0 < Δ) : healedBy (some (maxOpt tL l)) Δ t = false := by
  cases tL <;> (dsimp only [healedBy, maxOpt]; rw [decide_eq_false_iff_not]; omega)

theorem canon_eq_of_leaks_eq {St₁ St₂ Msg C₁ C₂ : Type} (t : ℕ)
    (g₁ : GameState St₁ Msg C₁) (g₂ : GameState St₂ Msg C₂) (h : g₁.leaks = g₂.leaks) :
    canon t g₁ = canon t g₂ := by simp only [canon, h]

@[expose] def curSS (h : FSs) (st : FSSt) : SS :=
  match h.ext with | some (ss, _) => ss | none => st.senderState

@[expose] def curRS (h : FSs) (st : FSSt) : RS :=
  match h.ext with | some (_, rs) => rs | none => st.receiverState

abbrev StateL (Γ T Sig SS RS M E K I : Type) :=
  EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGState T Sig K) × EagerState Sig I K

abbrev StateR (Γ T Sig K I SS RS M E : Type) :=
  EState (VP Γ T Sig (Option SS) (Option RS)) M (Header T × E) (FSState T Sig K I SS RS E) ×
    FSAEAD.State SS RS (Header T) M E

local notation "StL" => StateL Γ T Sig SS RS M E K I
local notation "StR" => StateR Γ T Sig K I SS RS M E

@[expose] def AbortInv (b : Bool) (sL : StL) (sR : StR) : Prop :=
  sL.1.abort = true ∧ sR.1.abort = true ∧ sR.2.win = false ∧ sR.2.b = b

abbrev ExtSomeP (g : CtxR) (Δcka t : ℕ) : Prop :=
  healedBy g.tL (2 + Δcka) t = false ∧ ∀ r ∈ g.trans, r.pos.epoch = t → r.pos ∈ g.comp

abbrev ExtNoneP (g : CtxR) (hR : FSs) (osR : FSSt) (Δcka t : ℕ) : Prop :=
  osR.ended = false ∧ hR.fsCount = osR.lastSentIdx ∧ hR.fsSCorr = osR.senderCorruptedAt.isSome ∧
  (g.epoch (Party.senderOf t) = t → g.idx (Party.senderOf t) = osR.lastSentIdx) ∧
  hR.fsTrans = osR.inTransit.map (fun r => (r.idx, r.ad, r.ct)) ∧
  (g.trans.filter (fun r => r.pos.epoch == t)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2)) =
    osR.inTransit.map (fun r => (r.idx, r.ad, r.ct)) ∧
  (g.chall.filter (fun pos => pos.epoch == t)).map Pos.idx = osR.challengesInTransit ∧
  (∀ r ∈ osR.inTransit, r.idx ≤ osR.lastSentIdx) ∧
  (∀ r ∈ g.trans, r.pos.epoch = t → (r.pos ∈ g.comp ↔ osR.isCompromised r.pos.idx = true)) ∧
  ((osR.senderCorruptedAt.isSome = true → healedBy g.tL (2 + Δcka) t = false) ∧
    (∀ j, osR.senderCorruptedAt = some j → j ≤ osR.lastSentIdx))

/-- Active simulation invariant relating `hooksPRNG` + `eagerOracleImpl` and
`hooksFS` + `FSAEAD`. -/
structure ActiveInv (fs : FSS) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (b : Bool)
    (sL : StL) (sR : StR) : Prop where
  abortL : sL.1.abort = false
  abortR : sR.1.abort = false
  winL : sL.1.g.win = false
  winR : sR.1.g.win = false
  winFS : sR.2.win = false
  bL : sL.1.g.b = b
  bR : sR.1.g.b = false
  bFS : sR.2.b = b
  epoch_eq : sL.1.g.epoch = sR.1.g.epoch
  idx_eq : sL.1.g.idx = sR.1.g.idx
  tL_eq : sL.1.g.tL = sR.1.g.tL
  chall_eq : sL.1.g.chall = sR.1.g.chall
  comp_eq : sL.1.g.comp = sR.1.g.comp
  maxAcc_eq : sL.1.g.maxAcc = sR.1.g.maxAcc
  leaks_eq : sL.1.g.leaks = sR.1.g.leaks
  corrs_eq : sL.1.g.corrs = sR.1.g.corrs
  trans_eq :
    sL.1.g.trans.map (fun r => (r.pos, r.ct)) = sR.1.g.trans.map (fun r => (r.pos, r.ct))
  idL : ∀ P, (sL.1.g.st P).id = P
  idR : ∀ P, (sR.1.g.st P).id = P
  tcurL : ∀ P, (sL.1.g.st P).tcur = sR.1.g.epoch P
  tcurR : ∀ P, (sR.1.g.st P).tcur = sR.1.g.epoch P
  γ_eq : ∀ P, (sL.1.g.st P).γ = (sR.1.g.st P).γ
  Tcur_eq : ∀ P, (sL.1.g.st P).curCkaMsg = (sR.1.g.st P).curCkaMsg
  root_eq : ∀ P, (sL.1.g.st P).root =
    if unhealed(tL, sR.1.g.epoch P, t) then none else some (sR.1.g.st P).root
  vS_eq : ∀ P, (sL.1.g.st P).vS = ((sR.1.g.st P).vS).map (·.getD (curSS sR.1.h sR.2))
  vR_eq : ∀ P t', (sL.1.g.st P).vR t' = ((sR.1.g.st P).vR t').map (·.getD (curRS sR.1.h sR.2))
  sender_epoch : sR.1.g.epoch (Party.senderOf epMax(sR.1.g)) = epMax(sR.1.g)
  receiver_epoch :
    let epM := epMax(sR.1.g)
    sR.1.g.epoch (Party.receiverOf epM) = epM ∨ (1 ≤ epM ∧ sR.1.g.epoch (Party.receiverOf epM) + 1 = epM)
  maxEp_le_qep : epMax(sR.1.g) ≤ qep
  tL_le_maxEp : ∀ l₀, sR.1.g.tL = some l₀ → l₀ ≤ epMax(sR.1.g)
  vS_none : ∀ P, (sR.1.g.st P).vS = some none → P = Party.senderOf t ∧ t ≤ sR.1.g.epoch P
  vS_sending : ∀ P, P.sendsIn (sR.1.g.epoch P) = true →
    (sR.1.g.epoch P = t → (sR.1.g.st P).vS = some none) ∧
    (sR.1.g.epoch P ≠ t → ∃ ss, (sR.1.g.st P).vS = some (some ss))
  vR_sender : (sR.1.g.st (Party.senderOf t)).vR t = none
  vR_receiver : (sR.1.g.st (Party.receiverOf t)).vR t =
    if t ≤ sR.1.g.epoch (Party.receiverOf t) then some none else none
  vR_other : ∀ P t' x, t' ≠ t → (sR.1.g.st P).vR t' = some x →
    x.isSome = true ∧ P = Party.receiverOf t' ∧ t' ≤ sR.1.g.epoch P
  cache_none : ∀ t', (t' = 0 ∨ epMax(sR.1.g) < t') → sL.1.h.cache t' = none ∧ sR.1.h.cache t' = none
  cache_other : ∀ t', t' ≠ t →
    sL.1.h.cache t' = (sR.1.h.cache t').map (fun x =>
      (x.1, if unhealed(tL, t', t) then none else some x.2.1, x.2.2.1))
  cache_other_ext : ∀ t' Tc σc kc ext, t' ≠ t →
    sR.1.h.cache t' = some (Tc, σc, kc, ext) → ext = false
  cache_t_none : sR.1.h.cache t = none → sL.1.h.cache t = none
  cache_t : ∀ Tc σc kc ext,
    sR.1.h.cache t = some (Tc, σc, kc, ext) →
      ext = true ∧ ∃ k₀, sL.1.h.cache t = some (Tc, some σc, k₀) ∧
        (sR.1.g.epoch (Party.receiverOf t) < t →
          sR.2.receiverState = fs.initReceiver k₀ ∧ sR.1.h.ext = none)
  trans_wf : ∀ r ∈ sR.1.g.trans,
    r.pos.epoch = r.ct.1.1 ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧ r.pos.epoch ≤ epMax(sR.1.g)
  chall_wf : ∀ pos ∈ sR.1.g.chall, pos.sender = Party.senderOf pos.epoch ∧ pos.epoch ≤ epMax(sR.1.g)
  comp_t : ∀ pos ∈ sR.1.g.comp, pos.epoch = t → healedBy sR.1.g.tL (2 + Δcka) t = false
  before_t :
    let epM := epMax(sR.1.g)
    epM < t →
      sL.2.1.b = true ∧ sL.2.1.corr = (tL.isSome && decide (epM < healEpoch tL)) ∧
      sL.2.1.prng = false ∧ sL.2.1.prf = false ∧ sL.2.1.table = [] ∧
      (∀ P, sR.1.g.epoch P = epM → (sR.1.g.st P).root = sL.2.1.σ) ∧
      (∀ Tc σc kc ext, sR.1.h.cache epM = some (Tc, σc, kc, ext) → σc = sL.2.1.σ) ∧
      sR.1.h.table = [] ∧ sR.1.h.sessions = [] ∧ sR.1.h.fsTrans = [] ∧
      sR.1.h.fsCount = 0 ∧ sR.1.h.fsSCorr = false ∧ sR.1.h.ext = none ∧
      ∃ k_fs, sL.2.2 = .ready k_fs ∧ sR.2 = FSAEAD.initState fs k_fs b
  ext_some : sR.1.h.ext.isSome = true → ExtSomeP sR.1.g Δcka t
  ext_none : sR.1.h.ext = none → ExtNoneP sR.1.g sR.1.h sR.2 Δcka t

/-- Full invariant: either both simulations have aborted, or `ActiveInv` holds. -/
@[expose] def Inv15 (fs : FSS) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (b : Bool)
    (sL : StL) (sR : StR) : Prop :=
  AbortInv b sL sR ∨ ActiveInv fs Δcka qep tL t b sL sR

abbrev AdvSpec (Γ T Sig SS RS M CCoins E : Type) :=
  unifSpec + spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

local notation "ASpec" => AdvSpec Γ T Sig SS RS M CCoins E

@[expose] def CloseByEng [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
    [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (b : Bool)
    (oa : OracleComp ASpec Bool) (sL : StL) (sR : StR) : Prop :=
  CloseBy
    (evalEng (eagerOracleImpl prng) hkP(cka, prng, fs, tL, t)
      (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) b oa sL)
    (evalEngM fs hkF(cka, prng, fs, Δcka, tL, t)
      (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) b oa sR)
    (evalEngL fs hkF(cka, prng, fs, Δcka, tL, t)
      (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) oa sR)

private theorem tL_le_maxOpt {tL : Option ℕ} {m k : ℕ} (h : ∀ l, tL = some l → l ≤ m) (hle : m ≤ k) :
    maxOpt tL k ≤ k := by
  cases tL with
  | none => exact le_rfl
  | some l => have := h l rfl; simp only [maxOpt]; omega

private theorem leak_if_eq {St Msg C : Type} (g : GameState St Msg C) (c : Bool) (t' : ℕ) :
    (if c then g.leak t' else g).win = g.win ∧ (if c then g.leak t' else g).b = g.b ∧
    (if c then g.leak t' else g).chall = g.chall ∧ (if c then g.leak t' else g).comp = g.comp ∧
    (if c then g.leak t' else g).maxAcc = g.maxAcc ∧ (if c then g.leak t' else g).corrs = g.corrs ∧
    (if c then g.leak t' else g).trans = g.trans ∧ (if c then g.leak t' else g).st = g.st := by
  split_ifs <;> simp [leak]

abbrev epStep {St Msg C : Type} (g : GameState St Msg C) (Δ : ℕ) (P : Party) (t' : ℕ) (bad : Bool) :
    GameState St Msg C :=
  { (if bad && !g.safeCh Δ P then g.leak t' else g) with epoch := update g.epoch P t', idx := update g.idx P 0 }

section WithInv
variable {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}
  {b : Bool} {sL : StateL Γ T Sig SS RS M E K I} {sR : StateR Γ T Sig K I SS RS M E}

local notation "AInv" => ActiveInv fs Δcka qep tL t b
local notation "I15" => Inv15 fs Δcka qep tL t b
local notation "oF" => FSAEAD.oracleImpl fs

section DetHelpers
variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
  [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}

local notation "oP" => eagerOracleImpl prng
local notation "CBE" => CloseByEng cka prng fs Δcka qep tL t b
local notation "implPL" => implE hkP(cka, prng, fs, tL, t) (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t)
local notation "implFR" => implE hkF(cka, prng, fs, Δcka, tL, t) (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t)

private theorem closeBy_of_det_step {q : (ASpec).Domain} {k : (ASpec).Range q → OracleComp ASpec Bool}
    {sL' : StL} {sR' : StR} {ansL ansR : (ASpec).Range q}
    (hL : runEM oP (implPL q) sL = pure (ansL, sL'))
    (hR : runEM oF (implFR q) sR = pure (ansR, sR'))
    (ih : ∀ u sL₁ sR₁, I15 sL₁ sR₁ → CBE (k u) sL₁ sR₁)
    (hpost : sR'.2.win = true ∨ (ansL = ansR ∧ I15 sL' sR')) : CBE (query q >>= k) sL sR := by
  unfold CloseByEng
  rw [evalEng_query_bind, evalEngM_query_bind, evalEngL_query_bind, hL, hR, pure_bind, pure_bind, pure_bind]
  rcases hpost with hwin | ⟨rfl, hInv'⟩
  · exact closeBy_of_evalDist_eq_one (evalEngL_eq_one_of_win fs _ _ _ _ _ _ (k ansR) sR' hwin)
  · exact ih ansL sL' sR' hInv'

private theorem closeBy_noop {q : (ASpec).Domain} {k : (ASpec).Range q → OracleComp ASpec Bool}
    {ans : (ASpec).Range q} (h : AInv sL sR)
    (hL : runEM oP (implPL q) sL = pure (ans, sL)) (hR : runEM oF (implFR q) sR = pure (ans, sR))
    (ih : ∀ u sL₁ sR₁, I15 sL₁ sR₁ → CBE (k u) sL₁ sR₁) : CBE (query q >>= k) sL sR :=
  closeBy_of_det_step hL hR ih (Or.inr ⟨rfl, Or.inr h⟩)

private theorem closeBy_abort {q : (ASpec).Domain} {k : (ASpec).Range q → OracleComp ASpec Bool}
    {ans : (ASpec).Range q} (h : AInv sL sR)
    (hL : runEM oP (implPL q) sL = pure (ans, ({ sL.1 with abort := true }, sL.2)))
    (hR : runEM oF (implFR q) sR = pure (ans, ({ sR.1 with abort := true }, sR.2)))
    (ih : ∀ u sL₁ sR₁, I15 sL₁ sR₁ → CBE (k u) sL₁ sR₁) : CBE (query q >>= k) sL sR :=
  closeBy_of_det_step hL hR ih (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl, h.winFS, h.bFS⟩⟩)

end DetHelpers

private theorem trans_any_eq {M₁ M₂ C : Type}
    {l₁ : List (Record M₁ C)} {l₂ : List (Record M₂ C)}
    (h : l₁.map (fun r => (r.pos, r.ct)) = l₂.map (fun r => (r.pos, r.ct))) (p : Pos × C → Bool) :
    l₁.any (fun r => p (r.pos, r.ct)) = l₂.any (fun r => p (r.pos, r.ct)) := by
  simpa [List.any_map, Function.comp_def] using congrArg (List.any · p) h

theorem ActiveInv.safeCh_eq (h : AInv sL sR) (Δ : ℕ) (P : Party) :
    sL.1.g.safeCh Δ P = sR.1.g.safeCh Δ P := by simp only [safeCh, h.tL_eq, h.epoch_eq]

theorem ActiveInv.trivial_eq (h : AInv sL sR) (Δ : ℕ) (pos : Pos) :
    sL.1.g.trivial Δ pos = sR.1.g.trivial Δ pos := by
  simp only [GameState.trivial, h.comp_eq, h.tL_eq]
  rw [trans_any_eq h.trans_eq (fun x => x.1 == pos)]

theorem ActiveInv.corrAllowed_eq (h : AInv sL sR) (P : Party) :
    sL.1.g.corrAllowed P = sR.1.g.corrAllowed P := by
  simp only [corrAllowed, h.chall_eq, h.comp_eq]
  rw [trans_any_eq h.trans_eq (fun x => x.1.sender == P.other && !(sR.1.g.comp.contains x.1))]

theorem ActiveInv.inTransit_map_eq [DecidableEq T] [DecidableEq E]
    (h : AInv sL sR) (Q : Party) (c : Header T × E) :
    (sL.1.g.inTransit Q c).map (fun r => (r.pos, r.ct)) =
      (sR.1.g.inTransit Q c).map (fun r => (r.pos, r.ct)) := by
  simpa [inTransit, List.find?_map, Function.comp_def] using
    congrArg (List.find? (fun x : Pos × Header T × E => x.1.sender == Q && decide (x.2 = c))) h.trans_eq

theorem ActiveInv.inTransit_isSome_eq [DecidableEq T] [DecidableEq E]
    (h : AInv sL sR) (Q : Party) (c : Header T × E) :
    (sL.1.g.inTransit Q c).isSome = (sR.1.g.inTransit Q c).isSome := by
  simpa [Option.isSome_map] using congrArg Option.isSome (h.inTransit_map_eq Q c)

private theorem ActiveInv.afterCorr_eq (h : AInv sL sR) (P : Party) :
    (sL.1.g.afterCorr P).tL = (sR.1.g.afterCorr P).tL ∧
    (sL.1.g.afterCorr P).leaks = (sR.1.g.afterCorr P).leaks ∧
    (sL.1.g.afterCorr P).corrs = (sR.1.g.afterCorr P).corrs ∧
    (sL.1.g.afterCorr P).comp = (sR.1.g.afterCorr P).comp ∧
    poP(tL, t).leakDoom sL.1.g (sL.1.g.afterCorr P) = poP(tL, t).leakDoom sR.1.g (sR.1.g.afterCorr P) ∧
    poP(tL, t).corrDoom sL.1.g P = poP(tL, t).corrDoom sR.1.g P := by
  have hcomp : (sL.1.g.trans.filter (fun r => r.pos.sender == P.other)).map (·.pos) =
      (sR.1.g.trans.filter (fun r => r.pos.sender == P.other)).map (·.pos) := by
    simpa [List.filter_map, List.map_map, Function.comp_def] using
      congrArg (fun l => (l.filter (fun x : Pos × Header T × E => x.1.sender == P.other)).map Prod.fst) h.trans_eq
  exact ⟨by simp only [afterCorr, leak, h.tL_eq, h.epoch_eq],
    by simp only [afterCorr, leak, h.tL_eq, h.epoch_eq, h.leaks_eq],
    by simp only [afterCorr, leak, h.epoch_eq, h.corrs_eq],
    by simp only [afterCorr, leak, h.comp_eq, hcomp],
    by simp only [Policy.leakDoom, afterCorr, leak, h.tL_eq, h.epoch_eq, h.leaks_eq],
    by simp only [Policy.corrDoom, h.epoch_eq]⟩

private theorem ActiveInv.trans_idx_le_lastSent (h : AInv sL sR)
    (hext : sR.1.h.ext = none) {r : Record M (Header T × E)} (hr : r ∈ sR.1.g.trans) (hrt : r.pos.epoch = t) :
    r.pos.idx ≤ sR.2.lastSentIdx := by
  rcases h.ext_none hext with ⟨_, _, _, _, _, hTr, _, hIn, _, _⟩
  rcases List.mem_map.mp (hTr ▸ List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hrt]⟩, rfl⟩) with ⟨r', hr', hreq⟩
  exact (show r'.idx = r.pos.idx by injection hreq) ▸ hIn r' hr'

private theorem afterCorr_mem_comp_iff {St Msg C : Type} {s : GameState St Msg C} {P : Party}
    (hca : s.corrAllowed P = true) (pos : Pos) : pos ∈ (s.afterCorr P).comp ↔ pos ∈ s.comp := by
  simp only [corrAllowed, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hca
  simp only [afterCorr, leak, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
  refine ⟨fun hm => ?_, Or.inr⟩
  rcases hm with ⟨r, ⟨hr, hps⟩, rfl⟩ | hm
  · simpa [hps] using hca.2 r hr
  · exact hm

@[expose] def realSt (sR : StR) (P : Party) : PartyState Γ T Sig SS RS :=
  realParty (sR.1.g.st P) (sR.1.g.st P).γ (sR.1.g.st P).root
    (((sR.1.g.st P).vS).map (·.getD (curSS sR.1.h sR.2)))
    (fun t' => ((sR.1.g.st P).vR t').map (·.getD (curRS sR.1.h sR.2)))

private theorem ActiveInv.afterCorr_preserves (h : AInv sL sR) (P : Party)
    (hR' : FSs) (osR' : FSSt) (hcur : curSS hR' osR' = curSS sR.1.h sR.2 ∧ curRS hR' osR' = curRS sR.1.h sR.2)
    (hFS' : osR'.win = false ∧ osR'.b = b) (hcache : hR'.cache = sR.1.h.cache)
    (hbefore : epMax(sR.1.g) < t → hR' = sR.1.h ∧ osR' = sR.2)
    (hrecv : sR.1.g.epoch (Party.receiverOf t) < t →
      osR'.receiverState = sR.2.receiverState ∧ hR'.ext = sR.1.h.ext)
    (hext_some : hR'.ext.isSome = true → ExtSomeP (sR.1.g.afterCorr P) Δcka t)
    (hext_none : hR'.ext = none → ExtNoneP (sR.1.g.afterCorr P) hR' osR' Δcka t) :
    AInv ({ sL.1 with g := sL.1.g.afterCorr P }, sL.2)
      ({ sR.1 with g := sR.1.g.afterCorr P, h := hR' }, osR') := by
  have hac := h.afterCorr_eq P
  exact
    { h with
      winFS := hFS'.1, bFS := hFS'.2, tL_eq := hac.1, comp_eq := hac.2.2.2.1,
      leaks_eq := hac.2.1, corrs_eq := hac.2.2.1,
      vS_eq := fun Q => by simp only [afterCorr, leak, hcur.1, h.vS_eq Q]
      vR_eq := fun Q t' => by simp only [afterCorr, leak, hcur.2, h.vR_eq Q t']
      tL_le_maxEp := fun l₀ hl₀ => by
        simp only [afterCorr, leak, Option.some.injEq] at hl₀ ⊢; subst hl₀
        exact tL_le_maxOpt h.tL_le_maxEp le_rfl
      cache_none := fun t' ht' => hcache.symm ▸ h.cache_none t' ht'
      cache_other := fun t' ht' => hcache.symm ▸ h.cache_other t' ht'
      cache_other_ext := fun t' Tc σc kc ext ht' hc => h.cache_other_ext t' Tc σc kc ext ht' (hcache ▸ hc)
      cache_t_none := fun hc => h.cache_t_none (hcache ▸ hc)
      cache_t := fun Tc σc kc ext hc => by
        rcases h.cache_t Tc σc kc ext (hcache ▸ hc) with ⟨hext, k₀, hcL, hrec⟩
        exact ⟨hext, k₀, hcL, fun hlt => by rcases hrecv hlt with ⟨hrs, hext'⟩; rw [hrs, hext']; exact hrec hlt⟩
      comp_t := fun pos hpos hpe => by
        simp only [afterCorr, leak, List.mem_append, List.mem_map, List.mem_filter] at hpos ⊢
        rcases hpos with ⟨r, ⟨hr, _⟩, rfl⟩ | hpos
        · exact healedBy_maxOpt_false_of_le (hpe ▸ (h.trans_wf r hr).2.2) (by omega)
        · exact healedBy_maxOpt_false_of_false (h.comp_t pos hpos hpe)
      before_t := fun hepM => by rcases hbefore hepM with ⟨rfl, rfl⟩; exact h.before_t hepM
      ext_some := hext_some, ext_none := hext_none }

theorem ActiveInv.afterCorr_unchanged (h : AInv sL sR) (P : Party)
    (hca : sR.1.g.corrAllowed P = true) :
    AInv ({ sL.1 with g := sL.1.g.afterCorr P }, sL.2) ({ sR.1 with g := sR.1.g.afterCorr P }, sR.2) := by
  refine h.afterCorr_preserves P sR.1.h sR.2 ⟨rfl, rfl⟩ ⟨h.winFS, h.bFS⟩ rfl
    (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) ?_ ?_
  · intro hext; rcases h.ext_some hext with ⟨hheal, hcomp⟩
    exact ⟨healedBy_maxOpt_false_of_false hheal, fun r hr hrt => (afterCorr_mem_comp_iff hca _).mpr (hcomp r hr hrt)⟩
  · intro hext; rcases h.ext_none hext with ⟨hEnd, hCnt, hSC, hIdx, hFTr, hTr, hCh, hIn, hCmp, hSH, hSJ⟩
    exact ⟨hEnd, hCnt, hSC, hIdx, hFTr, hTr, hCh, hIn,
      fun r hr hrt => by rw [afterCorr_mem_comp_iff hca]; exact hCmp r hr hrt,
      ⟨fun hsc => healedBy_maxOpt_false_of_false (hSH hsc), hSJ⟩⟩

theorem ActiveInv.vR_map_of_ne_some_none (h : AInv sL sR) (P : Party)
    (hnt : (sR.1.g.st P).vR t ≠ some none) (rs₀ : RS) (t' : ℕ) :
    (match (sR.1.g.st P).vR t' with | some (some rs) => some rs | some none => none | none => none) =
      ((sR.1.g.st P).vR t').map (·.getD rs₀) := by
  rcases eq_or_ne t' t with rfl | ht' <;> rcases hv : (sR.1.g.st P).vR t' with _ | _ | rs <;>
    first | rfl | exact absurd hv hnt | (have h1 := (h.vR_other P t' none ht' hv).1; simp at h1)

theorem ActiveInv.vR_map_some (opt : Option (Option RS)) (rs₀ : RS) :
    (match opt with | some (some rs) => some rs | some none => some rs₀ | none => none) =
      opt.map (·.getD rs₀) := by rcases opt with _ | _ | rs <;> rfl

theorem ActiveInv.afterCorr_corruptReceiver (h : AInv sL sR) (P : Party)
    (hca : sR.1.g.corrAllowed P = true) (hext : sR.1.h.ext = none)
    (hvR : (sR.1.g.st P).vR t = some none) :
    FSAEAD.corruptReceiver sR.2 =
      (some (sR.2.senderState, sR.2.receiverState), { sR.2 with ended := true }) ∧
    AInv ({ sL.1 with g := sL.1.g.afterCorr P }, sL.2)
      ({ sR.1 with g := sR.1.g.afterCorr P,
                   h := { sR.1.h with ext := some (sR.2.senderState, sR.2.receiverState) } },
       { sR.2 with ended := true }) := by
  have hPr : P = Party.receiverOf t ∧ t ≤ sR.1.g.epoch (Party.receiverOf t) := by
    rcases Party.eq_senderOf_or_receiverOf P t with hPs | hPr
    · have h1 := h.vR_sender; rw [← hPs, hvR] at h1; cases h1
    · refine ⟨hPr, ?_⟩
      have h1 := h.vR_receiver; rw [← hPr, hvR] at h1; rw [← hPr]; split_ifs at h1 with hle; exact hle
  have hca' := hca; simp only [corrAllowed, hPr.1, Party.other_receiverOf, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hca'
  refine ⟨?_, ?_⟩
  · rcases h.ext_none hext with ⟨hEnd, _, _, _, _, hTr, hCh, _, hCmp, _⟩
    have hchEmpty : sR.2.challengesInTransit = [] := by
      rw [← hCh, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro pos hpos; simp only [beq_iff_eq]; exact fun hpe => hca'.1 pos hpos (by simp [hpe ▸ (h.chall_wf pos hpos).1])
    have htrComp : sR.2.inTransit.any (fun r => !sR.2.isCompromised r.idx) = false := by
      rw [List.any_eq_false]; intro r' hr'
      rcases List.mem_map.mp (hTr.symm ▸ List.mem_map_of_mem hr') with ⟨r, hr, hreq⟩
      rcases List.mem_filter.mp hr with ⟨hr, hrt⟩; rw [beq_iff_eq] at hrt
      simp [(show r.pos.idx = r'.idx by injection hreq) ▸ (hCmp r hr hrt).mp (by simpa [hrt ▸ (h.trans_wf r hr).2.1] using hca'.2 r hr)]
    simp [FSAEAD.corruptReceiver, hEnd, hchEmpty, htrComp]
  · have hleM : t ≤ epMax(sR.1.g) := le_trans hPr.2 (Party.le_max_apply sR.1.g.epoch (Party.receiverOf t))
    refine h.afterCorr_preserves P _ _ ⟨by simp [curSS, hext], by simp [curRS, hext]⟩ ⟨h.winFS, h.bFS⟩ rfl
      (fun _ => by omega) (fun _ => by omega) ?_ (by simp)
    intro _; refine ⟨healedBy_maxOpt_false_of_le hleM (by omega), fun r hr hrt => ?_⟩
    rw [afterCorr_mem_comp_iff hca]; simpa [(h.trans_wf r hr).2.1, hrt] using hca'.2 r hr

theorem ActiveInv.afterCorr_corruptSender (h : AInv sL sR) (P : Party)
    (hca : sR.1.g.corrAllowed P = true) (hext : sR.1.h.ext = none)
    (hvS : (sR.1.g.st P).vS = some none) :
    (sR.1.g.st P).vR t = none ∧ sR.2.ended = false ∧
    AInv ({ sL.1 with g := sL.1.g.afterCorr P }, sL.2)
      ({ sR.1 with g := sR.1.g.afterCorr P, h := { sR.1.h with fsSCorr := true } },
       { sR.2 with senderCorruptedAt := some (sR.2.senderCorruptedAt.getD sR.2.lastSentIdx) }) := by
  rcases h.vS_none P hvS with ⟨rfl, htep⟩
  rcases h.ext_none hext with ⟨hEnd, hCnt, _, hIdx, hFTr, hTr, hCh, hIn, hCmp, _, hSJ⟩
  refine ⟨h.vR_sender, hEnd, ?_⟩
  have hleM : t ≤ epMax(sR.1.g) := le_trans htep (Party.le_max_apply sR.1.g.epoch (Party.senderOf t))
  refine h.afterCorr_preserves (Party.senderOf t) _ _ ⟨by simp [curSS, hext], by simp [curRS, hext]⟩
    ⟨h.winFS, h.bFS⟩ rfl (fun _ => by omega) (fun _ => ⟨rfl, rfl⟩)
    (by simp [hext]) fun _ => ⟨hEnd, hCnt, rfl, hIdx, hFTr, hTr, hCh, hIn, ?_, ?_⟩
  · intro r hr hrt; rw [afterCorr_mem_comp_iff hca, hCmp r hr hrt]
    have hle := h.trans_idx_le_lastSent hext hr hrt
    cases hsc : sR.2.senderCorruptedAt <;> simp [FSAEAD.State.isCompromised, hsc, not_lt.mpr hle]
  · refine ⟨fun _ => healedBy_maxOpt_false_of_le hleM (by omega), fun j hj => ?_⟩
    cases hsc : sR.2.senderCorruptedAt with
    | none => simp only [hsc, Option.getD_none, Option.some.injEq] at hj; exact le_of_eq hj.symm
    | some j₀ => simp only [hsc, Option.getD_some, Option.some.injEq] at hj; subst hj; exact hSJ j₀ hsc

theorem StateT_run_liftH {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γv T Sv SSv RSv M E HS α : Type}
    (x : HM tspec HS α) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    StateT.run (liftH x : EM tspec Γv T Sv SSv RSv M E HS α) es =
      (do let (a, h') ← StateT.run x es.h; pure (a, { es with h := h' })) := rfl

private theorem closeBy_corrE [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
    [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {cka : CKAS} {prng : PRNGS} (P : Party)
    (k : (ASpec).Range (Sum.inr (Sum.inr P)) → OracleComp ASpec Bool) (h : AInv sL sR)
    (ih : ∀ u sL₁ sR₁, I15 sL₁ sR₁ → CloseByEng cka prng fs Δcka qep tL t b (k u) sL₁ sR₁) :
    CloseByEng cka prng fs Δcka qep tL t b (query (Sum.inr (Sum.inr P)) >>= k) sL sR := by
  have hca_eq := h.corrAllowed_eq P
  cases hca : sR.1.g.corrAllowed P
  · refine closeBy_noop h (ans := none) ?_ ?_ ih <;>
      simp [runEM, implE, corrE, h.abortL, h.winL, h.abortR, h.winR, hca_eq, hca]
  · have hac := h.afterCorr_eq P
    have hld_eq := hac.2.2.2.2.1; have hcd_eq := hac.2.2.2.2.2
    cases hdoom : (poP(tL, t).leakDoom sR.1.g (sR.1.g.afterCorr P) || poP(tL, t).corrDoom sR.1.g P)
    · have hroot : (sL.1.g.st P).root = some (sR.1.g.st P).root := by
        rw [h.root_eq P, ite_eq_right_iff]; rintro ⟨hep, hnh⟩; exfalso
        have hmaxOpt : maxOpt sR.1.g.tL epMax(sR.1.g) = epMax(sR.1.g) := by
          cases htL : sR.1.g.tL with
          | none => rfl
          | some l₀ => have := h.tL_le_maxEp l₀ htL; simp only [maxOpt]; omega
        have hle := Party.le_max_apply sR.1.g.epoch P
        have hlt : ltOpt tL epMax(sR.1.g) = true := by
          cases tL with
          | none => rfl
          | some l =>
            have : ¬(sR.1.g.epoch P < l + 2) := fun h' => hnh (by simp [healEpoch, h'])
            simp only [ltOpt, decide_eq_true_eq]; omega
        rcases lt_or_ge epMax(sR.1.g) t with hepM | hepM
        · simp [Policy.leakDoom, afterCorr, leak, hmaxOpt, hlt, hepM, -max_lt_iff] at hdoom
        · have hP : P = Party.receiverOf t := by
            rcases Party.eq_senderOf_or_receiverOf P epMax(sR.1.g) with hPs | hPr
            · have hs := h.sender_epoch; rw [← hPs] at hs; omega
            · rcases h.receiver_epoch with hre | ⟨_, hre⟩ <;> (rw [← hPr] at hre; try omega)
              rwa [show epMax(sR.1.g) = t by omega] at hPr
          simp [Policy.corrDoom, hP, hP ▸ hep, hepM, -le_max_iff] at hdoom
      have hrevL : (hkP(cka, prng, fs, tL, t).reveal sL.1.g P (sL.1.g.st P)).run sL.1.h =
          pure (some (realSt sR P), sL.1.h) := by
        have hst : realParty (sL.1.g.st P) (sL.1.g.st P).γ (sR.1.g.st P).root
            (sL.1.g.st P).vS (sL.1.g.st P).vR = realSt sR P := by
          simp only [realSt, realParty, h.idL P, h.idR P, h.γ_eq P, h.Tcur_eq P, h.tcurL P, h.tcurR P, h.vS_eq P]
          congr 1; funext t'; exact h.vR_eq P t'
        simp [hooksPRNG, hroot, hst, StateT.run_pure]
      have hrev : ∃ hR' osR',
          runHM oF (hkF(cka, prng, fs, Δcka, tL, t).reveal sR.1.g P (sR.1.g.st P)) sR.1.h sR.2 =
            pure ((some (realSt sR P), hR'), osR') ∧
          AInv ({ sL.1 with g := sL.1.g.afterCorr P }, sL.2) ({ sR.1 with g := sR.1.g.afterCorr P, h := hR' }, osR') := by
        cases hext : sR.1.h.ext with
        | some p =>
          rcases p with ⟨ss₀, rs₀⟩; refine ⟨sR.1.h, sR.2, ?_, h.afterCorr_unchanged P hca⟩
          rcases hvS : (sR.1.g.st P).vS with _ | _ | ss <;> rcases hvR : (sR.1.g.st P).vR t with _ | _ | rs <;>
          · simp [runHM, hooksFS, curSS, curRS, hext, hvS, hvR, realSt]; congr 1; funext t'
            first | exact h.vR_map_of_ne_some_none P (by simp [hvR]) rs₀ t'
                  | exact ActiveInv.vR_map_some ((sR.1.g.st P).vR t') rs₀
        | none =>
          by_cases hvSn : (sR.1.g.st P).vS = some none
          · rcases h.afterCorr_corruptSender P hca hext hvSn with ⟨hvR, hended, hInv'⟩
            refine ⟨_, _, ?_, hInv'⟩
            simp [runHM, hooksFS, liftF, FSAEAD.corruptSenderQuery, FSAEAD.oracleImpl, FSAEAD.corruptSenderImpl,
              FSAEAD.corruptSender, curSS, curRS, hext, hvSn, hvR, hended, realSt, outerFull]
            congr 1; funext t'; exact h.vR_map_of_ne_some_none P (by simp [hvR]) sR.2.receiverState t'
          · by_cases hvRn : (sR.1.g.st P).vR t = some none
            · rcases h.afterCorr_corruptReceiver P hca hext hvRn with ⟨hcr, hInv'⟩
              refine ⟨_, _, ?_, hInv'⟩
              rcases hvS : (sR.1.g.st P).vS with _ | _ | ss <;>
                first | exact absurd hvS hvSn |
                  (simp [runHM, hooksFS, liftF, FSAEAD.corruptReceiverQuery, FSAEAD.oracleImpl,
                    FSAEAD.corruptReceiverImpl, curSS, curRS, hext, hvS, hvRn, hcr, realSt, outerFull]
                   congr 1; funext t'; exact ActiveInv.vR_map_some ((sR.1.g.st P).vR t') sR.2.receiverState)
            · refine ⟨sR.1.h, sR.2, ?_, h.afterCorr_unchanged P hca⟩
              rcases hvS : (sR.1.g.st P).vS with _ | _ | ss <;> rcases hvR : (sR.1.g.st P).vR t with _ | _ | rs <;>
                first | exact absurd hvS hvSn | exact absurd hvR hvRn |
                  (simp [runHM, hooksFS, curSS, curRS, hext, hvS, hvR, realSt]; congr 1; funext t'
                   exact h.vR_map_of_ne_some_none P hvRn sR.2.receiverState t')
      rcases hrev with ⟨hR', osR', hrevR, hInv'⟩
      simp only [runHM] at hrevR
      refine closeBy_of_det_step (ansL := some (realSt sR P)) (ansR := some (realSt sR P))
        ?_ ?_ ih (Or.inr ⟨rfl, Or.inr hInv'⟩)
      · simp [runEM, implE, corrE, StateT_run_liftH, h.abortL, h.winL, hca_eq, hca,
          hld_eq, hcd_eq, hdoom, hrevL, -Bool.or_eq_true]
      · simp [runEM, implE, corrE, StateT_run_liftH, h.abortR, h.winR, hca, hdoom, hrevR, -Bool.or_eq_true]
    · refine closeBy_abort h (ans := none) ?_ ?_ ih
      · simp [runEM, implE, corrE, abortE, h.abortL, h.winL, hca_eq, hca, hld_eq, hcd_eq, hdoom, -Bool.or_eq_true]
      · simp [runEM, implE, corrE, abortE, h.abortR, h.winR, hca, hdoom, -Bool.or_eq_true]

/-! ### Receive step (`deliverE` and `injectE`) -/

theorem ActiveInv.cache_some_le_maxEp (h : AInv sL sR) (t' : ℕ)
    (hc : sR.1.h.cache t' ≠ none) : 0 < t' ∧ t' ≤ epMax(sR.1.g) := by
  refine ⟨?_, ?_⟩ <;> by_contra h'
  · exact hc (h.cache_none t' (Or.inl (by omega))).2
  · exact hc (h.cache_none t' (Or.inr (by omega))).2

theorem ActiveInv.cache_lookup (h : AInv sL sR) {P : Party} {t' : ℕ}
    {Tc : T} {σc : Sig} {kc : K} {ext : Bool}
    (hPr : P = Party.receiverOf t') (ht_succ : t' = sR.1.g.epoch P + 1)
    (hc : sR.1.h.cache t' = some (Tc, σc, kc, ext)) :
    ∃ σL k₀, sL.1.h.cache t' = some (Tc, σL, k₀) ∧
      σL = (if unhealed(tL, t', t) then none else some σc) ∧
      (if ext then none else some (fs.initReceiver kc)).getD (curRS sR.1.h sR.2) = fs.initReceiver k₀ ∧
      ext = decide (t' = t) := by
  rcases eq_or_ne t' t with rfl | hne
  · rcases h.cache_t Tc σc kc ext hc with ⟨rfl, k₀, hcL, hrec⟩
    rcases hrec (by rw [← hPr]; omega) with ⟨hrs, hext⟩
    exact ⟨some σc, k₀, hcL, by simp, by simp [curRS, hext, hrs], by simp⟩
  · have hext := h.cache_other_ext t' Tc σc kc ext hne hc; subst hext
    have hcL := h.cache_other t' hne; rw [hc] at hcL
    exact ⟨_, kc, hcL, rfl, rfl, by simp [hne]⟩

end WithInv

structure SteppedVP (fs : FSS) (tL : Option ℕ) (t : ℕ) (sL : StL) (sR : StR)
    (P : Party) (t' : ℕ) (s₁L : VPL) (s₁R : VPR) : Prop where
  P_eq : P = Party.receiverOf t'
  t'_le_succ : t' ≤ sR.1.g.epoch P + 1
  t'_le_maxEp : t' ≤ epMax(sR.1.g)
  idL : s₁L.id = P
  idR : s₁R.id = P
  tcurL : s₁L.tcur = max (sR.1.g.epoch P) t'
  tcurR : s₁R.tcur = max (sR.1.g.epoch P) t'
  γ_eq : s₁L.γ = s₁R.γ
  Tcur_eq : s₁L.curCkaMsg = s₁R.curCkaMsg
  root_eq : s₁L.root = if unhealed(tL, max (sR.1.g.epoch P) t', t) then none else some s₁R.root
  vS_R : s₁R.vS = (sR.1.g.st P).vS
  vS_L : s₁L.vS = s₁R.vS.map (·.getD (curSS sR.1.h sR.2))
  vR_eq : ∀ t'', s₁L.vR t'' = (s₁R.vR t'').map (·.getD (curRS sR.1.h sR.2))
  vR_t_sender : P = Party.senderOf t → s₁R.vR t = none
  vR_t_receiver : P = Party.receiverOf t →
    s₁R.vR t = if t ≤ max (sR.1.g.epoch P) t' then some none else none
  vR_other : ∀ t'' x, t'' ≠ t → s₁R.vR t'' = some x →
    x.isSome = true ∧ P = Party.receiverOf t'' ∧ t'' ≤ max (sR.1.g.epoch P) t'
  root_before_t : epMax(sR.1.g) < t → max (sR.1.g.epoch P) t' = epMax(sR.1.g) →
    s₁R.root = sL.2.1.σ

section WithInv2
variable {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}
  {b : Bool} {sL : StateL Γ T Sig SS RS M E K I} {sR : StateR Γ T Sig K I SS RS M E}

local notation "AInv" => ActiveInv fs Δcka qep tL t b

theorem ActiveInv.steppedVP_stay (h : AInv sL sR) {P : Party} {t' : ℕ}
    (hPr : P = Party.receiverOf t') (hle : t' ≤ sR.1.g.epoch P) :
    SteppedVP fs tL t sL sR P t' (sL.1.g.st P) (sR.1.g.st P) := by
  have hmax : max (sR.1.g.epoch P) t' = sR.1.g.epoch P := Nat.max_eq_left hle
  exact
    { P_eq := hPr, t'_le_succ := by omega
      t'_le_maxEp := le_trans hle (Party.le_max_apply sR.1.g.epoch P)
      idL := h.idL P, idR := h.idR P, tcurL := by rw [hmax, h.tcurL P],
      tcurR := by rw [hmax, h.tcurR P], γ_eq := h.γ_eq P, Tcur_eq := h.Tcur_eq P,
      root_eq := by rw [hmax, h.root_eq P], vS_R := rfl, vS_L := h.vS_eq P, vR_eq := h.vR_eq P,
      vR_t_sender := fun hPs => hPs ▸ h.vR_sender
      vR_t_receiver := fun hPrt => by rw [hmax, hPrt, h.vR_receiver]
      vR_other := fun t'' x hne hv => by rw [hmax]; exact h.vR_other P t'' x hne hv
      root_before_t := fun hepM heq => (h.before_t hepM).2.2.2.2.2.1 P (hmax ▸ heq) }

theorem ActiveInv.steppedVP_advance (cka : CKAS) (h : ActiveInv fs Δcka qep tL t b sL sR)
    {P : Party} {t' : ℕ} {Tc : T} {σc : Sig} {kc : K} {ext : Bool} {σL : Option Sig} {k₀ : K}
    (hPr : P = Party.receiverOf t') (ht_succ : t' = sR.1.g.epoch P + 1)
    (hc : sR.1.h.cache t' = some (Tc, σc, kc, ext))
    (hσL : σL = if unhealed(tL, t', t) then none else some σc)
    (hrs₀ : (if ext then none else some (fs.initReceiver kc)).getD (curRS sR.1.h sR.2) =
      fs.initReceiver k₀) (hext_eq : ext = decide (t' = t)) :
    SteppedVP fs tL t sL sR P t'
      { sL.1.g.st P with
          tcur := t', γ := (cka.receive (sL.1.g.st P).γ Tc).1, root := σL,
          vR := update (sL.1.g.st P).vR t' (some (fs.initReceiver k₀)) }
      { sR.1.g.st P with
          tcur := t', γ := (cka.receive (sR.1.g.st P).γ Tc).1, root := σc,
          vR := update (sR.1.g.st P).vR t' (some (if ext then none else some (fs.initReceiver kc))) } := by
  have hmax : max (sR.1.g.epoch P) t' = t' := Nat.max_eq_right (by omega)
  exact
    { P_eq := hPr, t'_le_succ := by omega
      t'_le_maxEp := (h.cache_some_le_maxEp t' (by simp [hc])).2
      idL := h.idL P, idR := h.idR P, tcurL := by simp [hmax], tcurR := by simp [hmax],
      γ_eq := by simp [h.γ_eq P], Tcur_eq := h.Tcur_eq P, root_eq := by simp [hmax, hσL],
      vS_R := rfl, vS_L := h.vS_eq P,
      vR_eq := fun t'' => by
        rcases eq_or_ne t'' t' with rfl | hne
        · simp [hrs₀]
        · simp [update_of_ne hne, h.vR_eq P t'']
      vR_t_sender := fun hPs => by
        simp [update_of_ne (show t ≠ t' from fun heq => Party.senderOf_ne_receiverOf t (heq ▸ hPs.symm.trans hPr)), hPs, h.vR_sender]
      vR_t_receiver := fun hPrt => by
        simp only [hmax]; subst hPrt
        rcases eq_or_ne t t' with rfl | hne
        · simp [hext_eq]
        · simp only [update_of_ne hne, h.vR_receiver]; split_ifs <;> first | rfl | omega
      vR_other := fun t'' x hne_t hv => by
        rw [hmax]; rcases eq_or_ne t'' t' with rfl | hne_t'
        · simp only [update_self, Option.some.injEq] at hv; subst hv; simp [hext_eq, hne_t, hPr]
        · simp only [update_of_ne hne_t'] at hv
          rcases h.vR_other P t'' x hne_t hv with ⟨hx, hPr'', hle''⟩; exact ⟨hx, hPr'', by omega⟩
      root_before_t := fun hepM heq => by rw [hmax] at heq; subst heq; exact (h.before_t hepM).2.2.2.2.2.2.1 Tc σc kc ext hc }

theorem accept_update_st_self {St Msg C : Type} (s : GameState St Msg C) (P : Party)
    (st' : St) (pos : Pos) :
    { s.accept P st' pos with st := update (s.accept P st' pos).st P st' } = s.accept P st' pos := by
  simp [accept]

private theorem SteppedVP.accept_core {P : Party} {t' : ℕ} {s₁L : VPL} {s₁R : VPR}
    (h : AInv sL sR) (hs : SteppedVP fs tL t sL sR P t' s₁L s₁R)
    (rs' : RS) (vR_R' : Option RS) (idx₀ : ℕ) (hR' : FSs) (osR' : FSSt)
    (hFS' : osR'.win = false ∧ osR'.b = b) (hvR_getD : vR_R'.getD (curRS hR' osR') = rs')
    (hcurSS : curSS hR' osR' = curSS sR.1.h sR.2)
    (hvR_t : t' = t → vR_R' = none) (hcache : hR'.cache = sR.1.h.cache)
    (hne_t : t' ≠ t → vR_R' = some rs' ∧ hR' = sR.1.h ∧ osR' = sR.2)
    (hext_some : hR'.ext.isSome = true → ExtSomeP (sR.1.g.delete ⟨P.other, t', idx₀⟩) Δcka t)
    (hext_none : hR'.ext = none →
      ExtNoneP { sR.1.g.delete ⟨P.other, t', idx₀⟩ with
        epoch := update sR.1.g.epoch P (max (sR.1.g.epoch P) t') } hR' osR' Δcka t) :
    let pos : Pos := ⟨P.other, t', idx₀⟩
    AInv ({ sL.1 with g := sL.1.g.accept P { s₁L with vR := update s₁L.vR t' (some rs') } pos }, sL.2)
      ({ sR.1 with g := sR.1.g.accept P { s₁R with vR := update s₁R.vR t' (some vR_R') } pos, h := hR' }, osR') := by
  intro pos
  let ep' := update sR.1.g.epoch P (max (sR.1.g.epoch P) t')
  let epM := epMax(sR.1.g)
  have hbound : ∀ Q, sR.1.g.epoch Q ≤ ep' Q ∧ ep' Q ≤ epM := fun Q => by
    rcases eq_or_ne Q P with rfl | hne
    · simp only [ep', update_self]; have := Party.le_max_apply sR.1.g.epoch Q; have := hs.t'_le_maxEp; omega
    · simp only [ep', update_of_ne hne]; exact ⟨le_rfl, Party.le_max_apply sR.1.g.epoch Q⟩
  have hmax_eq : max (ep' .A) (ep' .B) = epM := by have := hbound .A; have := hbound .B; dsimp only [epM] at *; omega
  have hsend_ep : ep' (Party.senderOf epM) = epM := by have := hbound (Party.senderOf epM); have := h.sender_epoch; dsimp only [epM] at *; omega
  have hrecv_ep : ep' (Party.receiverOf epM) = epM ∨ (1 ≤ epM ∧ ep' (Party.receiverOf epM) + 1 = epM) := by
    have := hbound (Party.receiverOf epM); have := h.receiver_epoch; dsimp only [epM] at *; omega
  have hsend_stay : ∀ Q, Q.sendsIn (ep' Q) = true → ep' Q = sR.1.g.epoch Q := fun Q hsend => by
    rcases eq_or_ne Q P with rfl | hne
    · simp only [ep', update_self] at hsend ⊢
      rcases le_or_gt t' (sR.1.g.epoch Q) with hle | hgt
      · exact Nat.max_eq_left hle
      · have := hs.t'_le_succ; rw [Nat.max_eq_right (by omega), hs.P_eq, (Party.sendsIn_false_iff_receiverOf _ _).mpr rfl] at hsend; cases hsend
    · simp [ep', update_of_ne hne]
  have hvS_R : ∀ Q, ((sR.1.g.accept P { s₁R with vR := update s₁R.vR t' (some vR_R') } pos).st Q).vS =
      (sR.1.g.st Q).vS := upd_proj_eq PartyState.vS hs.vS_R
  dsimp only [ep', epM] at hmax_eq hsend_ep hrecv_ep hsend_stay
  exact
    { h with
      winFS := hFS'.1, bFS := hFS'.2,
      epoch_eq := by simp [accept, delete, h.epoch_eq]
      chall_eq := by simp [accept, delete, h.chall_eq]
      comp_eq := by simp [accept, delete, h.comp_eq]
      maxAcc_eq := by simp [accept, delete, h.maxAcc_eq]
      trans_eq := by
        simpa [accept, delete, List.filter_map, Function.comp_def] using
          congrArg (List.filter (fun x : Pos × Header T × E => x.1 != pos)) h.trans_eq
      idL := upd_f hs.idL h.idL, idR := upd_f hs.idR h.idR,
      tcurL := upd_eq (q := id) hs.tcurL h.tcurL, tcurR := upd_eq (q := id) hs.tcurR h.tcurR,
      γ_eq := upd_eq hs.γ_eq h.γ_eq, Tcur_eq := upd_eq hs.Tcur_eq h.Tcur_eq,
      root_eq := upd_rel3
        (R := fun a b e => PartyState.root a = if unhealed(tL, e, t) then none else some (PartyState.root b))
        hs.root_eq h.root_eq
      vS_eq := fun Q => by
        rcases eq_or_ne Q P with rfl | hne
        · simp only [accept, delete, update_self, hcurSS]; exact hs.vS_L
        · simp only [accept, delete, update_of_ne hne, hcurSS]; exact h.vS_eq Q
      vR_eq := fun Q t'' => by
        have hmap : ∀ {x : Option (Option RS)} {a b : RS},
            (∀ y, x = some y → y.isSome = true) → x.map (·.getD a) = x.map (·.getD b) := fun {x} _ _ hx => by
          rcases x with _ | _ | _ <;> first | rfl | (have := hx none rfl; simp at this)
        rcases eq_or_ne Q P with rfl | hne_Q
        · simp only [accept, delete, update_self]
          rcases eq_or_ne t'' t' with rfl | hne_t'
          · simp [hvR_getD]
          · simp only [update_of_ne hne_t', hs.vR_eq t'']
            rcases eq_or_ne t' t with rfl | hne
            · exact hmap fun y hy => (hs.vR_other t'' y hne_t' hy).1
            · rcases hne_t hne with ⟨_, rfl, rfl⟩; rfl
        · simp only [accept, delete, update_of_ne hne_Q, h.vR_eq Q t'']
          rcases eq_or_ne t' t with ht | hne
          · rcases eq_or_ne t'' t with rfl | hne_t''
            · rw [(Party.eq_senderOf_or_receiverOf Q t'').resolve_right (fun hQr => hne_Q (hQr.trans (ht ▸ hs.P_eq).symm)),
                h.vR_sender]; rfl
            · exact hmap fun y hy => (h.vR_other Q t'' y hne_t'' hy).1
          · rcases hne_t hne with ⟨_, rfl, rfl⟩; rfl
      sender_epoch := by simp only [accept, delete, pos, hmax_eq]; exact hsend_ep
      receiver_epoch := by simp only [accept, delete, pos, hmax_eq]; exact hrecv_ep
      maxEp_le_qep := by simp only [accept, delete, pos, hmax_eq]; exact h.maxEp_le_qep
      tL_le_maxEp := fun l₀ hl₀ => by simp only [accept, delete, pos, hmax_eq] at hl₀ ⊢; exact h.tL_le_maxEp l₀ hl₀
      vS_none := fun Q hvS => by
        rw [hvS_R Q] at hvS; rcases h.vS_none Q hvS with ⟨hQs, hle⟩
        exact ⟨hQs, le_trans hle (hbound Q).1⟩
      vS_sending := fun Q hsend => by
        simp only [accept, delete, pos] at hsend ⊢
        have hstay := hsend_stay Q hsend; rw [hstay] at hsend ⊢
        have := hvS_R Q; dsimp only [accept, delete] at this; rw [this]; exact h.vS_sending Q hsend
      vR_sender := by
        simp only [accept, delete]
        rcases eq_or_ne (Party.senderOf t) P with heq | hne
        · rw [heq, update_self]
          simp [update_of_ne (show t ≠ t' from fun ht => Party.senderOf_ne_receiverOf t (ht ▸ heq.trans hs.P_eq)),
            hs.vR_t_sender heq.symm]
        · rw [update_of_ne hne]; exact h.vR_sender
      vR_receiver := by
        simp only [accept, delete, pos]
        rcases eq_or_ne (Party.receiverOf t) P with heq | hne
        · simp only [heq, update_self]
          rcases eq_or_ne t t' with rfl | hne'
          · simp [hvR_t rfl]
          · simp [update_of_ne hne', hs.vR_t_receiver heq.symm]
        · simp only [update_of_ne hne]; exact h.vR_receiver
      vR_other := fun Q t'' x hne hv => by
        simp only [accept, delete, pos] at hv ⊢
        rcases eq_or_ne Q P with rfl | hne_Q
        · simp only [update_self] at hv ⊢
          rcases eq_or_ne t'' t' with rfl | hne_t'
          · simp only [update_self, Option.some.injEq] at hv; subst hv; simp [(hne_t hne).1, hs.P_eq]
          · simp only [update_of_ne hne_t'] at hv; exact hs.vR_other t'' x hne hv
        · simp only [update_of_ne hne_Q] at hv ⊢; exact h.vR_other Q t'' x hne hv
      cache_none := fun t'' ht'' => by simp only [accept, delete, pos, hmax_eq] at ht''; exact hcache.symm ▸ h.cache_none t'' ht''
      cache_other := fun t'' ht'' => hcache.symm ▸ h.cache_other t'' ht''
      cache_other_ext := fun t'' Tc σc kc ext ht'' hc => h.cache_other_ext t'' Tc σc kc ext ht'' (hcache ▸ hc)
      cache_t_none := fun hc => h.cache_t_none (hcache ▸ hc)
      cache_t := fun Tc σc kc ext hc => by
        rcases h.cache_t Tc σc kc ext (hcache ▸ hc) with ⟨hext, k₀, hcL, hrec⟩
        refine ⟨hext, k₀, hcL, fun hlt => ?_⟩; simp only [accept, delete, pos] at hlt
        rcases eq_or_ne t' t with rfl | hne
        · rw [← hs.P_eq, update_self] at hlt; omega
        · rcases hne_t hne with ⟨_, rfl, rfl⟩
          exact hrec (lt_of_le_of_lt (hbound (Party.receiverOf t)).1 hlt)
      trans_wf := fun r hr => by simp only [accept, delete, pos, hmax_eq, List.mem_filter] at hr ⊢; exact h.trans_wf r hr.1
      chall_wf := fun p hp => by simp only [accept, delete, pos, hmax_eq, List.mem_filter] at hp ⊢; exact h.chall_wf p hp.1
      comp_t := fun p hp hpe => by simp only [accept, delete, List.mem_filter] at hp ⊢; exact h.comp_t p hp.1 hpe
      before_t := by
        simp only [accept, delete, pos, hmax_eq]; intro hepM
        rcases hne_t (by have := hs.t'_le_maxEp; omega) with ⟨_, rfl, rfl⟩
        have hb := h.before_t hepM
        refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, fun Q hQ => ?_, hb.2.2.2.2.2.2⟩
        rcases eq_or_ne Q P with rfl | hne_Q
        · simp only [update_self] at hQ ⊢; exact hs.root_before_t hepM hQ
        · simp only [update_of_ne hne_Q] at hQ ⊢; exact hb.2.2.2.2.2.1 Q hQ
      ext_some := hext_some, ext_none := hext_none }

private theorem filter_filter_eq_of_mem {α : Type} (l : List α) (p q₁ q₂ : α → Bool)
    (h : ∀ x ∈ l, p x = true → q₁ x = q₂ x) :
    (l.filter q₁).filter p = (l.filter p).filter q₂ := by
  rw [List.filter_filter]; symm; rw [List.filter_filter]
  exact List.filter_congr fun x hx => by cases hp : p x; simp; simp [h x hx hp]

theorem SteppedVP.accept_other {P : Party} {t' : ℕ} {s₁L : VPL} {s₁R : VPR}
    (h : AInv sL sR) (hs : SteppedVP fs tL t sL sR P t' s₁L s₁R)
    (hne : t' ≠ t) (rs' : RS) (idx₀ : ℕ) :
    let pos : Pos := ⟨P.other, t', idx₀⟩
    let stL' := { s₁L with vR := update s₁L.vR t' (some rs') }
    let stR' := { s₁R with vR := update s₁R.vR t' (some (some rs')) }
    AInv ({ sL.1 with g := sL.1.g.accept P stL' pos }, sL.2)
      ({ sR.1 with g := sR.1.g.accept P stR' pos, h := sR.1.h }, sR.2) := by
  have hpos_ne : ∀ p : Pos, p.epoch = t → (p != ⟨P.other, t', idx₀⟩) = true := fun p hp => by
    simp only [bne_iff_ne, ne_eq]; intro heq; exact hne (by rw [← hp, heq])
  refine hs.accept_core h rs' (some rs') idx₀ sR.1.h sR.2 ⟨h.winFS, h.bFS⟩
    rfl rfl (fun ht => absurd ht hne) rfl (fun _ => ⟨rfl, rfl, rfl⟩) ?_ ?_
  · intro hext; rcases h.ext_some hext with ⟨hheal, hcomp⟩
    exact ⟨hheal, fun r hr hrt => by simp only [delete, List.mem_filter] at hr ⊢; exact ⟨hcomp r hr.1 hrt, hpos_ne r.pos hrt⟩⟩
  · intro hext; rcases h.ext_none hext with ⟨hEnd, hCnt, hSC, hIdx, hFTr, hTr, hCh, hIn, hCmp, hS⟩
    have htr : (sR.1.g.delete ⟨P.other, t', idx₀⟩).trans.filter (fun r => r.pos.epoch == t) =
        sR.1.g.trans.filter (fun r => r.pos.epoch == t) := by
      simpa [delete] using filter_filter_eq_of_mem sR.1.g.trans (fun r => r.pos.epoch == t)
        (·.pos != ⟨P.other, t', idx₀⟩) (fun _ => true) fun r _ hr => hpos_ne r.pos (beq_iff_eq.mp hr)
    have hch : (sR.1.g.delete ⟨P.other, t', idx₀⟩).chall.filter (fun p => p.epoch == t) =
        sR.1.g.chall.filter (fun p => p.epoch == t) := by
      simpa [delete] using filter_filter_eq_of_mem sR.1.g.chall (fun p => p.epoch == t)
        (· != ⟨P.other, t', idx₀⟩) (fun _ => true) fun p _ hp => hpos_ne p (beq_iff_eq.mp hp)
    refine ⟨hEnd, hCnt, hSC, fun hep => hIdx ?_, hFTr, by dsimp only; rw [htr, hTr], by dsimp only; rw [hch, hCh], hIn,
      fun r hr hrt => by simp only [delete, List.mem_filter] at hr ⊢; rw [and_iff_left (hpos_ne r.pos hrt)]; exact hCmp r hr.1 hrt, hS⟩
    dsimp only at hep; rcases eq_or_ne (Party.senderOf t) P with heq | hne_P
    · rw [heq, update_self] at hep; rw [heq]; omega
    · rwa [update_of_ne hne_P] at hep

theorem SteppedVP.accept_t_ext_some {P : Party} {s₁L : VPL} {s₁R : VPR}
    (h : AInv sL sR) (hs : SteppedVP fs tL t sL sR P t s₁L s₁R)
    (ss_val : SS) (rs_val rs' : RS) (idx₀ : ℕ) (hext : sR.1.h.ext = some (ss_val, rs_val)) :
    let pos : Pos := ⟨P.other, t, idx₀⟩
    let stL' := { s₁L with vR := update s₁L.vR t (some rs') }
    let stR' := { s₁R with vR := update s₁R.vR t (some none) }
    AInv ({ sL.1 with g := sL.1.g.accept P stL' pos }, sL.2)
      ({ sR.1 with g := sR.1.g.accept P stR' pos,
                   h := { sR.1.h with ext := some (ss_val, rs') } }, sR.2) := by
  refine hs.accept_core h rs' none idx₀ { sR.1.h with ext := some (ss_val, rs') } sR.2
    ⟨h.winFS, h.bFS⟩ (by simp [curRS]) (by simp [curSS, hext])
    (fun _ => rfl) rfl (fun hne => absurd rfl hne) ?_ (by simp)
  intro _; rcases h.ext_some (by simp [hext]) with ⟨hheal, hcomp⟩
  exact ⟨hheal, fun r hr hrt => by simp only [delete, List.mem_filter] at hr ⊢; exact ⟨hcomp r hr.1 hrt, hr.2⟩⟩

theorem SteppedVP.accept_t_ext_none {P : Party} {s₁L : VPL} {s₁R : VPR}
    (h : AInv sL sR) (hs : SteppedVP fs tL t sL sR P t s₁L s₁R)
    (rs' : RS) (i' idx₀ : ℕ) (win' : Bool) (hwin' : win' = false) (hext : sR.1.h.ext = none) :
    let pos : Pos := ⟨P.other, t, idx₀⟩
    let stL' := { s₁L with vR := update s₁L.vR t (some rs') }
    let stR' := { s₁R with vR := update s₁R.vR t (some none) }
    let hR' := { sR.1.h with fsTrans := sR.1.h.fsTrans.filter (·.1 != idx₀) }
    let osR' := ({ sR.2 with receiverState := rs', receiverIdx := max sR.2.receiverIdx i',
                             win := win' }).removeFromTransit idx₀
    AInv ({ sL.1 with g := sL.1.g.accept P stL' pos }, sL.2)
      ({ sR.1 with g := sR.1.g.accept P stR' pos, h := hR' }, osR') := by
  intro pos stL' stR' hR' osR'
  have hPo : P.other = Party.senderOf t := by rw [hs.P_eq, Party.other_receiverOf]
  have hpos_eq : ∀ p : Pos, p.sender = Party.senderOf p.epoch → p.epoch = t →
      (p != pos) = (p.idx != idx₀) := by
    rintro ⟨s, e, i⟩ hps hpe; dsimp only [pos] at hps hpe ⊢; subst hpe hps
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, hPo]
    exact ⟨fun h heq => h (congrArg _ heq), fun h heq => h (congrArg Pos.idx heq)⟩
  refine hs.accept_core h rs' none idx₀ hR' osR'
    ⟨by simp [osR', FSAEAD.State.removeFromTransit, hwin'], by simp [osR', FSAEAD.State.removeFromTransit, h.bFS]⟩
    (by simp [curRS, hR', osR', FSAEAD.State.removeFromTransit, hext])
    (by simp [curSS, hR', osR', FSAEAD.State.removeFromTransit, hext])
    (fun _ => rfl) rfl (fun hne => absurd rfl hne) (by simp [hR', hext]) fun _ => ?_
  rcases h.ext_none hext with ⟨hEnd, hCnt, hSC, hIdx, hFTr, hTr, hCh, hIn, hCmp, hS⟩
  have hne_SP : Party.senderOf t ≠ P := by rw [hs.P_eq]; exact Party.senderOf_ne_receiverOf t
  have htr := filter_filter_eq_of_mem sR.1.g.trans (fun r => r.pos.epoch == t) (·.pos != pos)
    ((fun x : ℕ × Header T × E => x.1 != idx₀) ∘ fun r => (r.pos.idx, r.ct.1, r.ct.2))
    fun r hr hrt => hpos_eq r.pos (h.trans_wf r hr).2.1 (beq_iff_eq.mp hrt)
  have hch := filter_filter_eq_of_mem sR.1.g.chall (fun p => p.epoch == t) (· != pos)
    ((fun x : ℕ => x != idx₀) ∘ Pos.idx) fun p hp hpt => hpos_eq p (h.chall_wf p hp).1 (beq_iff_eq.mp hpt)
  refine ⟨hEnd, hCnt, hSC, by dsimp only; rw [update_of_ne hne_SP]; exact hIdx,
    by simp only [hR', osR', FSAEAD.State.removeFromTransit, hFTr, List.filter_map]; rfl,
    by dsimp only [delete]; rw [htr, ← List.filter_map, hTr]; simp only [osR', FSAEAD.State.removeFromTransit, List.filter_map]; rfl,
    by dsimp only [delete]; rw [hch, ← List.filter_map, hCh]; rfl,
    fun r hr => hIn r (by simpa [osR', FSAEAD.State.removeFromTransit] using hr : r ∈ sR.2.inTransit ∧ _).1,
    fun r hr hrt => by simp only [delete, List.mem_filter] at hr ⊢; rw [and_iff_left hr.2]; exact hCmp r hr.1 hrt, hS⟩

theorem ActiveInv.trivial_of_ext_some (h : ActiveInv fs Δcka qep tL t b sL sR) (Q : Party) (i' : ℕ)
    (hext : sR.1.h.ext.isSome = true) : sR.1.g.trivial (2 + Δcka) ⟨Q, t, i'⟩ = true := by
  rcases h.ext_some hext with ⟨hheal, hcomp⟩
  simp only [GameState.trivial, hheal, Bool.not_false, Bool.and_true]
  cases hany : sR.1.g.trans.any (fun r => r.pos == ⟨Q, t, i'⟩)
  · simp
  · rcases List.any_eq_true.mp hany with ⟨r, hr, hpos⟩
    rw [beq_iff_eq] at hpos; simp [hpos ▸ hcomp r hr (by rw [hpos])]

theorem ActiveInv.trivial_of_isCompromised (h : ActiveInv fs Δcka qep tL t b sL sR) (Q : Party) (i' : ℕ)
    (hext : sR.1.h.ext = none) (hcomp_i : sR.2.isCompromised i' = true) :
    sR.1.g.trivial (2 + Δcka) ⟨Q, t, i'⟩ = true := by
  rcases h.ext_none hext with ⟨_, _, _, _, _, _, _, _, hCmp, hSH, _⟩
  have hsc : sR.2.senderCorruptedAt.isSome = true := by
    cases h1 : sR.2.senderCorruptedAt
    · simp [FSAEAD.State.isCompromised, h1] at hcomp_i
    · rfl
  simp only [GameState.trivial, hSH hsc, Bool.not_false, Bool.and_true]
  cases hany : sR.1.g.trans.any (fun r => r.pos == ⟨Q, t, i'⟩)
  · simp
  · rcases List.any_eq_true.mp hany with ⟨r, hr, hpos⟩
    rw [beq_iff_eq] at hpos; simp [hpos ▸ (hCmp r hr (by rw [hpos])).mpr (hpos ▸ hcomp_i)]

theorem ActiveInv.inTransit_deliver_t [DecidableEq T] [DecidableEq E]
    (h : ActiveInv fs Δcka qep tL t b sL sR) {P : Party} {c : Header T × E}
    {rR : Record M (Header T × E)} (hPr : P = Party.receiverOf t) (hct_t : c.1.1 = t)
    (hext : sR.1.h.ext = none) (hitr : sR.1.g.inTransit P.other c = some rR) :
    rR.pos = ⟨P.other, t, rR.pos.idx⟩ ∧
    sR.1.h.fsTrans.find? (fun x => x.2 == (c.1, c.2)) = some (rR.pos.idx, c.1, c.2) ∧
    ∃ r_fs,
      sR.2.inTransit.find?
        (fun r => @BEq.beq (Header T) instBEqOfDecidableEq r.ad c.1 && r.ct == c.2) = some r_fs ∧
      r_fs.idx = rR.pos.idx ∧ (rR.pos.idx ∈ sR.2.challengesInTransit ↔ rR.pos ∈ sR.1.g.chall) := by
  rcases h.ext_none hext with ⟨_, _, _, _, hFTr, hTr, hCh, _, _, _⟩
  have hPo : P.other = Party.senderOf t := by rw [hPr, Party.other_receiverOf]
  have hr_pred := List.find?_some hitr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_pred
  have hr_ep : rR.pos.epoch = t := by rw [(h.trans_wf rR (List.mem_of_find?_eq_some hitr)).1, hr_pred.2, hct_t]
  have hr_pos : rR.pos = ⟨P.other, t, rR.pos.idx⟩ := by
    rcases rR with ⟨⟨_, _, i⟩, _, _⟩; exact congrArg₂ (Pos.mk · · i) hr_pred.1 hr_ep
  have hfs_find : sR.1.h.fsTrans.find? (fun x => x.2 == (c.1, c.2)) = some (rR.pos.idx, c.1, c.2) := by
    have hcongr : (sR.1.g.trans.filter (fun r => r.pos.epoch == t)).find?
        ((fun x : ℕ × Header T × E => x.2 == (c.1, c.2)) ∘ fun r => (r.pos.idx, r.ct.1, r.ct.2)) =
        (sR.1.g.trans.filter (fun r => r.pos.epoch == t)).find?
          (fun r => r.pos.sender == P.other && decide (r.ct = c)) :=
      List.find?_congr fun r hr => by
        simp only [List.mem_filter, beq_iff_eq] at hr
        rw [Bool.eq_iff_iff]; simp [(h.trans_wf r hr.1).2.1, hr.2, hPo, Prod.ext_iff]
    dsimp only [inTransit] at hitr
    rw [hFTr, ← hTr, List.find?_map, hcongr, find?_filter_of_imp, hitr, ← hr_pred.2]; rfl
    intro r hr hq; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq ⊢
    rw [(h.trans_wf r hr).1, hq.2, hct_t]
  have hin_map : Option.map (fun r : FSAEAD.Record (Header T) M E => (r.idx, r.ad, r.ct))
      (sR.2.inTransit.find? (fun r => @BEq.beq (Header T) instBEqOfDecidableEq r.ad c.1 && r.ct == c.2)) =
      some (rR.pos.idx, c.1, c.2) := by
    rw [show (fun r : FSAEAD.Record (Header T) M E => @BEq.beq (Header T) instBEqOfDecidableEq r.ad c.1 && r.ct == c.2) =
      ((fun x : ℕ × Header T × E => x.2 == (c.1, c.2)) ∘ fun r => (r.idx, r.ad, r.ct)) from by
        funext r; rw [Bool.eq_iff_iff]; simp [Prod.ext_iff], ← List.find?_map, ← hFTr, hfs_find]
  rcases Option.map_eq_some_iff.mp hin_map with ⟨r_fs, hr_fs, hr_fs_eq⟩
  refine ⟨hr_pos, hfs_find, r_fs, hr_fs, by injection hr_fs_eq, ?_⟩
  rw [← hCh]; simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  refine ⟨fun ⟨⟨s, e, i⟩, ⟨hp, hpt⟩, hp_idx⟩ => ?_, fun hp => ⟨rR.pos, ⟨hp, hr_ep⟩, rfl⟩⟩
  have hps : s = P.other := by
    have h1 := (h.chall_wf ⟨s, e, i⟩ hp).1; dsimp only at h1 hpt hp_idx; rw [h1, hpt, hPo]
  dsimp only at hpt hp_idx; subst hps hpt hp_idx; exact hr_pos ▸ hp

theorem ActiveInv.inTransit_inject_t [DecidableEq T] [DecidableEq E]
    (h : ActiveInv fs Δcka qep tL t b sL sR) {P : Party} {c : Header T × E}
    (hPr : P = Party.receiverOf t) (hext : sR.1.h.ext = none)
    (hitr : (sR.1.g.inTransit P.other c).isSome = false) :
    sR.1.h.fsTrans.find? (fun x => x.2 == (c.1, c.2)) = none ∧
    (¬∃ r ∈ sR.2.inTransit, r.ad = c.1 ∧ r.ct = c.2) := by
  rcases h.ext_none hext with ⟨_, _, _, _, hFTr, hTr, _, _, _, _⟩
  have hPo : P.other = Party.senderOf t := by rw [hPr, Party.other_receiverOf]
  simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, inTransit,
    List.find?_eq_none, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at hitr
  have hnone : ∀ x ∈ sR.1.h.fsTrans, (x.2 == (c.1, c.2)) = false := by
    intro x hx; rw [hFTr, ← hTr, List.mem_map] at hx
    rcases hx with ⟨r, hr, rfl⟩; simp only [List.mem_filter, beq_iff_eq] at hr
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact fun heq => hitr r hr.1 (by rw [(h.trans_wf r hr.1).2.1, hr.2, hPo]) (Prod.ext (by injection heq) (by injection heq))
  exact ⟨List.find?_eq_none.mpr fun x hx => by simp [hnone x hx],
    fun ⟨r, hr, had, hct⟩ => by have h1 := hnone (r.idx, r.ad, r.ct) (hFTr ▸ List.mem_map_of_mem hr); simp [had, hct] at h1⟩

private theorem EState_mk_h_eq {VPt M' C HS : Type} {es : EState VPt M' C HS} {h' : HS}
    (hab : es.abort = false) :
    ({ g := es.g, h := h', abort := false } : EState VPt M' C HS) = { es with h := h' } := by
  cases es; dsimp only at hab; subst hab; rfl

end WithInv2

section HooksFSRecv
variable [DecidableEq T] [DecidableEq E] [DecidableEq I]
  [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode) (j : ℕ)

theorem hooksFS_fsRecv_some (g : CtxR) (P : Party) (t' : ℕ) (rs : RS) (hdr : Header T) (e : E)
    (rec : Option (Record M (Header T × E))) (s : FSs) :
    ((hooksFS cka prng fs Δcka mo j).fsRecv g P t' (some rs) hdr e rec).run s =
      pure (some ((fs.receive rs hdr e).map fun o => (some o.1, o.2)), s) := rfl

theorem hooksFS_fsRecv_ext_some (g : CtxR) (P : Party) (t' : ℕ) (hdr : Header T) (e : E)
    (rec : Option (Record M (Header T × E))) (s : FSs) (ss_val : SS) (rs_val : RS)
    (hext : s.ext = some (ss_val, rs_val)) :
    ((hooksFS cka prng fs Δcka mo j).fsRecv g P t' none hdr e rec).run s =
      pure (match fs.receive rs_val hdr e with
        | none => (some none, s)
        | some (rs', i, m) => (some (some (none, i, m)), { s with ext := some (ss_val, rs') })) := by
  simp only [hooksFS, StateT.run_bind, StateT.run_get, pure_bind, hext]
  cases fs.receive rs_val hdr e <;> rfl

theorem hooksFS_fsRecv_deliver (g : CtxR) (P : Party) (t' : ℕ) (hdr : Header T) (e : E)
    (rec : Option (Record M (Header T × E))) (s : FSs) (idx : ℕ) (ad' : Header T) (ct' : E)
    (hext : s.ext = none) (hfind : s.fsTrans.find? (fun x => x.2 == (hdr, e)) = some (idx, ad', ct')) :
    ((hooksFS cka prng fs Δcka mo j).fsRecv g P t' none hdr e rec).run s =
      (do
        let (res, s₀) ← (liftF (FSAEAD.deliverQuery hdr e)).run s
        match res with
        | none => return (none, s₀)
        | some .rejected => return (some none, s₀)
        | some (.accepted i mo') =>
          let s' := { s₀ with fsTrans := s₀.fsTrans.filter (·.1 != idx) }
          match mo', rec with
          | some m, _ => return (some (some (none, i, m)), s')
          | none, some r => return (some (some (none, i, r.msg)), s')
          | none, none => return (none, s')) := by
  simp only [hooksFS, StateT.run_bind, StateT.run_get, pure_bind, hext, hfind,
    Option.isSome_some, ↓reduceIte, Option.map_some, Option.getD_some]
  refine bind_congr fun ⟨res, s₀⟩ => ?_; rcases res with _ | _ | ⟨i, _ | m⟩ <;> cases rec <;> rfl

theorem hooksFS_fsRecv_inject (g : CtxR) (P : Party) (t' : ℕ) (hdr : Header T) (e : E)
    (rec : Option (Record M (Header T × E))) (s : FSs) (hext : s.ext = none)
    (hfind : s.fsTrans.find? (fun x => x.2 == (hdr, e)) = none) :
    ((hooksFS cka prng fs Δcka mo j).fsRecv g P t' none hdr e rec).run s =
      (do
        let (res, s₀) ← (liftF (FSAEAD.injectQuery hdr e)).run s
        match res with
        | none => return (none, s₀)
        | some .rejected => return (some none, s₀)
        | some (.accepted i mo') =>
          let s' := { s₀ with fsTrans := s₀.fsTrans.filter (·.1 != i) }
          match mo', rec with
          | some m, _ => return (some (some (none, i, m)), s')
          | none, some r => return (some (some (none, i, r.msg)), s')
          | none, none => return (none, s')) := by
  simp only [hooksFS, StateT.run_bind, StateT.run_get, pure_bind, hext, hfind,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none]
  refine bind_congr fun ⟨res, s₀⟩ => ?_; rcases res with _ | _ | ⟨i, _ | m⟩ <;> cases rec <;> rfl

theorem StateT_run_commitE_fs (s : CtxR) (P : Party) (old new : VPR) (pos : Pos) (es : EState VPR M (Header T × E) FSs) :
    (commitE (hooksFS cka prng fs Δcka mo j) s P old new pos).run es =
      pure (some (s.accept P new pos), es) := by
  simp [commitE, hooksFS, StateT_run_liftH, accept_update_st_self]

end HooksFSRecv

section RecvStepEq
variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS HS Γv Sv SSv RSv : Type}
  (oimpl : QueryImpl tspec (StateT OS ProbComp))
  (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
  (Δ qep maxSkip t : ℕ) (π : Policy)

local notation "ESv" => EState (VP Γv T Sv SSv RSv) M (Header T × E) HS

private theorem runEM_deliver_eq {P : Party} {c : Header T × E} {s : ESv × OS} {r : Record M (Header T × E)}
    (hab : s.1.abort = false) (hwin : s.1.g.win = false) (hitr : s.1.g.inTransit P.other c = some r)
    (hcom : ∀ st' h', (commitE hk s.1.g P (s.1.g.st P) st' r.pos).run { s.1 with h := h' } =
      pure (some (s.1.g.accept P st' r.pos), { s.1 with h := h' })) :
    runEM oimpl (implE hk Δ qep maxSkip (Config.priv t) π (Sum.inr (Sum.inl (Sum.inl (Sum.inr (P, c)))))) s =
      runHM oimpl (vRecv hk s.1.g P (s.1.g.st P) c (some r)) s.1.h s.2 >>= fun p =>
        match p.1.1 with
        | none => pure (none, ({ s.1 with h := p.1.2, abort := true }, p.2))
        | some none => pure (some .rejected, ({ s.1 with h := p.1.2 }, p.2))
        | some (some (st', t', i', m')) =>
          pure (some (.accepted t' i' (if s.1.g.chall.contains r.pos then none else some m')),
            ({ s.1 with g := s.1.g.accept P st' r.pos, h := p.1.2 }, p.2)) := by
  change runEM oimpl (deliverE hk maxSkip (Config.priv t) (P, c)) s = _
  simp only [runEM, runHM, deliverE, Config.priv, StateT_run_liftH, hab, hwin, hitr,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
    simulateQ_bind, pure_bind, map_bind, bind_assoc]
  congr 1; funext p; rcases p with ⟨⟨_ | _ | ⟨st', t', i', m'⟩, h'⟩, os'⟩ <;>
    simp [abortE, EState_mk_h_eq hab, hcom, hab]

private theorem runEM_inject_eq {P : Party} {c : Header T × E} {s : ESv × OS}
    (hab : s.1.abort = false) (hwin : s.1.g.win = false)
    (hitr : (s.1.g.inTransit P.other c).isSome = false) (hsafe : s.1.g.safeInj Δ = true)
    (hcom : ∀ st' pos h', (commitE hk s.1.g P (s.1.g.st P) st' pos).run { s.1 with h := h' } =
      pure (some (s.1.g.accept P st' pos), { s.1 with h := h' })) :
    runEM oimpl (implE hk Δ qep maxSkip (Config.priv t) π (Sum.inr (Sum.inl (Sum.inr (P, c))))) s =
      runHM oimpl (vRecv hk s.1.g P (s.1.g.st P) c none) s.1.h s.2 >>= fun p =>
        match p.1.1 with
        | none => pure (none, ({ s.1 with h := p.1.2, abort := true }, p.2))
        | some none => pure (some .rejected, ({ s.1 with h := p.1.2 }, p.2))
        | some (some (st', t', i', m')) =>
          if decide (qep + 1 < t') || !(s.1.g.trivial Δ ⟨P.other, t', i'⟩) then
            pure (some .rejected, ({ s.1 with h := p.1.2 }, p.2))
          else
            pure (some (.accepted t' i' (some m')),
              ({ s.1 with g := s.1.g.accept P st' ⟨P.other, t', i'⟩, h := p.1.2 }, p.2)) := by
  change runEM oimpl (injectE hk Δ qep (Config.priv t) (P, c)) s = _
  simp only [runEM, runHM, injectE, Config.priv, StateT_run_liftH, hab, hwin, hitr, hsafe,
    Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
    simulateQ_bind, pure_bind, map_bind, bind_assoc]
  congr 1; funext p; rcases p with ⟨⟨_ | _ | ⟨st', t', i', m'⟩, h'⟩, os'⟩
  · simp [abortE, EState_mk_h_eq hab]
  · simp [EState_mk_h_eq hab, hab]
  · by_cases hlt : qep + 1 < t' <;> cases htr : s.1.g.trivial Δ ⟨P.other, t', i'⟩ <;>
      simp [hlt, htr, EState_mk_h_eq hab, hcom, hab]

end RecvStepEq

section RecvCloseBy
variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
  [SampleableType CCoins] [SampleableType I] [SampleableType K]
  {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
  {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ} {b : Bool}
  {sL : StateL Γ T Sig SS RS M E K I} {sR : StateR Γ T Sig K I SS RS M E}

local notation "AInv" => ActiveInv fs Δcka qep tL t b
local notation "I15" => Inv15 fs Δcka qep tL t b
local notation "CBE" => CloseByEng cka prng fs Δcka qep tL t b
local notation "oP" => eagerOracleImpl prng
local notation "oF" => FSAEAD.oracleImpl fs
local notation "hkPL" => hooksPRNG cka prng fs (Mode.mk false tL t)
local notation "hkFR" => hooksFS cka prng fs Δcka (Mode.mk false tL t) 0
local notation "vRL(" P "," c "," r ")" =>
  runHM oP (vRecv hkPL (EState.g (Prod.fst sL)) P (GameState.st (EState.g (Prod.fst sL)) P) c r)
    (EState.h (Prod.fst sL)) (Prod.snd sL)
local notation "vRR(" P "," c "," r ")" =>
  runHM oF (vRecv hkFR (EState.g (Prod.fst sR)) P (GameState.st (EState.g (Prod.fst sR)) P) c r)
    (EState.h (Prod.fst sR)) (Prod.snd sR)

private theorem step_vRecv (h : AInv sL sR) (P : Party)
    (c : Header T × E) (recL recR : Option (Record M (Header T × E))) :
    (vRL(P, c, recL) = pure ((some none, sL.1.h), sL.2) ∧
     vRR(P, c, recR) = pure ((some none, sR.1.h), sR.2)) ∨
    (∃ stL' stR' hR' i' m',
      vRL(P, c, recL) = pure ((some (some (stL', c.1.1, i', m')), sL.1.h), sL.2) ∧
      vRR(P, c, recR) = pure ((some (some (stR', c.1.1, i', m')), hR'), sR.2) ∧
      (hR' = sR.1.h ∨ sR.1.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true) ∧
      c.1.1 ≤ epMax(sR.1.g) ∧
      ∀ idx₀, AInv ({ sL.1 with g := sL.1.g.accept P stL' ⟨P.other, c.1.1, idx₀⟩ }, sL.2)
        ({ sR.1 with g := sR.1.g.accept P stR' ⟨P.other, c.1.1, idx₀⟩, h := hR' }, sR.2)) ∨
    (∃ s₁L s₁R, c.1.1 = t ∧ sR.1.h.ext = none ∧ SteppedVP fs tL t sL sR P t s₁L s₁R ∧
      vRL(P, c, recL) = pure ((match fs.receive sR.2.receiverState c.1 c.2 with
        | none => some none
        | some (v', i, m) => some (some ({ s₁L with vR := update s₁L.vR t (some v') }, t, i, m)), sL.1.h), sL.2) ∧
      vRR(P, c, recR) = (runHM oF ((hkFR).fsRecv sR.1.g P t none c.1 c.2 recR) sR.1.h sR.2 >>=
        fun p => pure ((match p.1.1 with
          | none => none | some none => some none
          | some (some (v', i, m)) =>
            some (some ({ s₁R with vR := update s₁R.vR t (some v') }, t, i, m)), p.1.2), p.2))) := by
  have hprep :
      ((vRecv hkPL sL.1.g P (sL.1.g.st P) c recL).run sL.1.h = pure (some none, sL.1.h) ∧
       (vRecv hkFR sR.1.g P (sR.1.g.st P) c recR).run sR.1.h = pure (some none, sR.1.h)) ∨
      ∃ s₁L s₁R rsv, SteppedVP fs tL t sL sR P c.1.1 s₁L s₁R ∧ s₁R.vR c.1.1 = some rsv ∧
        (vRecv hkPL sL.1.g P (sL.1.g.st P) c recL).run sL.1.h =
          pure (match fs.receive (rsv.getD (curRS sR.1.h sR.2)) c.1 c.2 with
            | none => some none
            | some (v', i, m) => some (some ({ s₁L with vR := update s₁L.vR c.1.1 (some v') }, c.1.1, i, m)), sL.1.h) ∧
        (vRecv hkFR sR.1.g P (sR.1.g.st P) c recR).run sR.1.h =
          (((hkFR).fsRecv sR.1.g P c.1.1 rsv c.1 c.2 recR).run sR.1.h >>=
            fun p => pure (match p.1 with
              | none => none | some none => some none
              | some (some (v', i, m)) =>
                some (some ({ s₁R with vR := update s₁R.vR c.1.1 (some v') }, c.1.1, i, m)), p.2)) := by
    cases hcond : (P.sendsIn c.1.1 || decide (sR.1.g.epoch P + 1 < c.1.1))
    · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hcond
      have hPr : P = Party.receiverOf c.1.1 := (Party.sendsIn_false_iff_receiverOf P c.1.1).mp hcond.1
      rcases eq_or_ne c.1.1 (sR.1.g.epoch P + 1) with ht_succ | ht_ne
      · cases hc2 : c.1.2 with
        | none =>
          exact Or.inl ⟨by simp [vRecv, h.idL P, h.tcurL P, hcond.1, ← ht_succ, hc2],
            by simp [vRecv, h.idR P, h.tcurR P, hcond.1, ← ht_succ, hc2]⟩
        | some Tn =>
          cases hcache : sR.1.h.cache c.1.1 with
          | none =>
            have hcacheL : sL.1.h.cache c.1.1 = none := by
              rcases eq_or_ne c.1.1 t with ht | hne
              · exact ht ▸ h.cache_t_none (ht ▸ hcache)
              · rw [h.cache_other c.1.1 hne, hcache]; rfl
            exact Or.inl ⟨by simp [vRecv, hooksPRNG, h.idL P, h.tcurL P, hcond.1, ← ht_succ, hc2, hcacheL],
              by simp [vRecv, hooksFS, h.idR P, h.tcurR P, hcond.1, ← ht_succ, hc2, hcache]⟩
          | some val =>
            rcases val with ⟨Tc, σc, kc, ext⟩
            rcases h.cache_lookup hPr ht_succ hcache with ⟨σL, k₀, hcacheL, hσL, hrs₀, hext_eq⟩
            rcases eq_or_ne Tc Tn with rfl | hne_T
            · right; refine ⟨_, _, if ext then none else some (fs.initReceiver kc),
                h.steppedVP_advance cka hPr ht_succ hcache hσL hrs₀ hext_eq, by simp, ?_, ?_⟩
              · cases hrecv : fs.receive (fs.initReceiver k₀) c.1 c.2 <;>
                  simp [vRecv, hooksPRNG, h.idL P, h.tcurL P, hcond.1, hcacheL, ← ht_succ, hc2, hrs₀, hrecv]
              · have hstartR : ((hkFR).startRecv sR.1.g P c.1.1 (sR.1.g.st P).γ (sR.1.g.st P).root Tc).run sR.1.h =
                    pure (some (some ((cka.receive (sR.1.g.st P).γ Tc).1, σc,
                      if ext then none else some (fs.initReceiver kc))), sR.1.h) := by simp [hooksFS, hcache]
                simp only [vRecv, h.idR P, h.tcurR P, hcond.1, ← ht_succ, hc2, Nat.lt_irrefl, decide_false,
                  Bool.or_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, hstartR, pure_bind, update_self]
                congr 1; funext ⟨res, h'⟩; rcases res with _ | _ | ⟨v', i, m⟩ <;> simp
            · exact Or.inl ⟨by simp [vRecv, hooksPRNG, h.idL P, h.tcurL P, hcond.1, ← ht_succ, hc2, hcacheL, hne_T],
                by simp [vRecv, hooksFS, h.idR P, h.tcurR P, hcond.1, ← ht_succ, hc2, hcache, hne_T]⟩
      · cases hvR : (sR.1.g.st P).vR c.1.1 with
        | none =>
          have hvRL : (sL.1.g.st P).vR c.1.1 = none := by rw [h.vR_eq P c.1.1, hvR]; rfl
          exact Or.inl ⟨by simp [vRecv, h.idL P, h.tcurL P, hcond.1, not_lt.mpr hcond.2, ht_ne, hvRL],
            by simp [vRecv, h.idR P, h.tcurR P, hcond.1, not_lt.mpr hcond.2, ht_ne, hvR]⟩
        | some rsv =>
          have hvRL : (sL.1.g.st P).vR c.1.1 = some (rsv.getD (curRS sR.1.h sR.2)) := by rw [h.vR_eq P c.1.1, hvR]; rfl
          right; refine ⟨sL.1.g.st P, sR.1.g.st P, rsv, h.steppedVP_stay hPr (by omega), hvR, ?_, ?_⟩
          · cases hrecv : fs.receive (rsv.getD (curRS sR.1.h sR.2)) c.1 c.2 <;>
              simp [vRecv, hooksPRNG, h.idL P, h.tcurL P, hcond.1, not_lt.mpr hcond.2, ht_ne, hvRL, hrecv]
          · simp only [vRecv, h.idR P, h.tcurR P, hcond.1, not_lt.mpr hcond.2, decide_false,
              Bool.or_false, Bool.false_eq_true, ht_ne, ↓reduceIte, StateT.run_bind, pure_bind, hvR]
            congr 1; funext ⟨res, h'⟩; rcases res with _ | _ | ⟨v', i, m⟩ <;> simp
    · exact Or.inl ⟨by simp [vRecv, h.idL P, h.tcurL P, hcond, -Bool.or_eq_true],
        by simp [vRecv, h.idR P, h.tcurR P, hcond, -Bool.or_eq_true]⟩
  rcases hprep with ⟨hvL, hvR⟩ | ⟨s₁L, s₁R, rsv, hs, hvR_R, hvL, hvR⟩
  · exact Or.inl ⟨by simp [runHM, hvL], by simp [runHM, hvR]⟩
  · rcases c with ⟨⟨t', c2⟩, e⟩; dsimp only at hs hvR_R hvL hvR ⊢
    rcases eq_or_ne t' t with rfl | hne
    · have hvR_t := hs.vR_t_receiver hs.P_eq
      simp only [Nat.le_max_right, ↓reduceIte, hvR_R] at hvR_t; injection hvR_t with hrsv; subst hrsv
      cases hext : sR.1.h.ext with
      | none =>
        exact Or.inr (Or.inr ⟨s₁L, s₁R, rfl, rfl, hs, by simp [runHM, hvL, curRS, hext], by simp [runHM, hvR]⟩)
      | some val =>
        rcases val with ⟨ss_val, rs_val⟩
        have hfs := hooksFS_fsRecv_ext_some cka prng fs Δcka moP(tL, t') 0 sR.1.g P t' (t', c2) e recR sR.1.h ss_val rs_val hext
        cases hrecv : fs.receive rs_val (t', c2) e with
        | none => exact Or.inl ⟨by simp [runHM, hvL, curRS, hext, hrecv], by simp [runHM, hvR, hfs, hrecv]⟩
        | some r =>
          rcases r with ⟨rs', i', m'⟩
          exact Or.inr (Or.inl ⟨_, _, _, i', m', by simp [runHM, hvL, curRS, hext, hrecv], by simp [runHM, hvR, hfs, hrecv],
            Or.inr (h.trivial_of_ext_some P.other i' (by simp [hext])), hs.t'_le_maxEp,
            fun idx₀ => hs.accept_t_ext_some h ss_val rs_val rs' idx₀ hext⟩)
    · rcases Option.isSome_iff_exists.mp (hs.vR_other t' rsv hne hvR_R).1 with ⟨rs, rfl⟩
      cases hrecv : fs.receive rs (t', c2) e with
      | none => exact Or.inl ⟨by simp [runHM, hvL, hrecv], by simp [runHM, hvR, hooksFS_fsRecv_some, hrecv]⟩
      | some r =>
        rcases r with ⟨rs', i', m'⟩
        exact Or.inr (Or.inl ⟨_, _, sR.1.h, i', m', by simp [runHM, hvL, hrecv],
          by simp [runHM, hvR, hooksFS_fsRecv_some, hrecv], Or.inl rfl, hs.t'_le_maxEp,
          fun idx₀ => hs.accept_other h hne rs' idx₀⟩)

variable [Inhabited E]

private theorem closeBy_deliverE (P : Party) (c : Header T × E)
    (k : (ASpec).Range (Sum.inr (Sum.inl (Sum.inl (Sum.inr (P, c))))) → OracleComp ASpec Bool)
    (h : AInv sL sR) (ih : ∀ u sL₁ sR₁, I15 sL₁ sR₁ → CBE (k u) sL₁ sR₁) :
    CBE (query (Sum.inr (Sum.inl (Sum.inl (Sum.inr (P, c))))) >>= k) sL sR := by
  have hmap := h.inTransit_map_eq P.other c
  cases hitr : sR.1.g.inTransit P.other c with
  | none =>
    rw [hitr, Option.map_none, Option.map_eq_none_iff] at hmap
    refine closeBy_noop h (ans := none) ?_ ?_ ih <;>
      simp [runEM, implE, deliverE, h.abortL, h.winL, h.abortR, h.winR, hmap, hitr]
  | some rR =>
    rw [hitr, Option.map_some, Option.map_eq_some_iff] at hmap
    rcases hmap with ⟨rL, hitrL, hr_eq⟩
    have hrpos_eq : rL.pos = rR.pos := by injection hr_eq
    have hr_pred := List.find?_some hitr
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_pred
    have hr_pos : rR.pos = ⟨P.other, c.1.1, rR.pos.idx⟩ := by
      have hr_ep : rR.pos.epoch = c.1.1 := by rw [(h.trans_wf rR (List.mem_of_find?_eq_some hitr)).1, hr_pred.2]
      rcases rR with ⟨⟨_, _, i⟩, _, _⟩; exact congrArg₂ (Pos.mk · · i) hr_pred.1 hr_ep
    have hL0 := runEM_deliver_eq oP hkPL (2 + Δcka) qep fs.maxSkip t poP(tL, t) h.abortL h.winL hitrL
      (fun _ _ => by simp [commitE, hooksPRNG, StateT_run_liftH, accept_update_st_self])
    have hR0 := runEM_deliver_eq oF hkFR (2 + Δcka) qep fs.maxSkip t poP(tL, t) h.abortR h.winR hitr
      (fun _ _ => StateT_run_commitE_fs ..)
    rcases step_vRecv (cka := cka) (prng := prng) h P c (some rL) (some rR) with
      ⟨hL, hR⟩ | ⟨stL', stR', hR', i', m', hL, hR, _, _, hAcc⟩ | ⟨s₁L, s₁R, hct, hext, hs, hvL, hvR⟩
    · exact closeBy_noop h (ans := some .rejected) (by simp [hL0, hL]) (by simp [hR0, hR]) ih
    · have hInv' := hAcc rR.pos.idx; rw [← hr_pos] at hInv'
      exact closeBy_of_det_step (by rw [hL0, hL, pure_bind]) (by rw [hR0, hR, pure_bind]) ih
        (Or.inr ⟨by simp [h.chall_eq, hrpos_eq], Or.inr (by simpa [hrpos_eq] using hInv')⟩)
    · have hended := (h.ext_none hext).1
      rcases h.inTransit_deliver_t hs.P_eq hct hext hitr with ⟨hr_post, hfs_find, r_fs, hr_fs, hidx_eq, hchall_eq⟩
      have hfs := hooksFS_fsRecv_deliver cka prng fs Δcka moP(tL, t) 0 sR.1.g P t c.1 c.2 (some rR)
        sR.1.h rR.pos.idx c.1 c.2 hext hfs_find
      cases hrecv : fs.receive sR.2.receiverState c.1 c.2 with
      | none =>
        let win' := sR.2.win ||
          (!sR.2.isCompromised r_fs.idx && decide (r_fs.idx ≤ sR.2.receiverIdx + fs.maxSkip + 1))
        refine closeBy_of_det_step (sL' := sL) (ansL := some .rejected) (by simp [hL0, hvL, hrecv])
          (sR' := (sR.1, { sR.2 with win := win' })) (ansR := some .rejected)
          (by rw [hR0, hvR]; simp [runHM, hfs, liftF, FSAEAD.deliverQuery, FSAEAD.oracleImpl, FSAEAD.deliverImpl,
            FSAEAD.deliver, outerFull, hended, hr_fs, hrecv, win']) ih ?_
        cases hwin' : win'
        · right; have hw := h.winFS
          have hos : { sR.2 with win := false } = sR.2 := by cases hsR : sR.2; rw [hsR] at hw; dsimp only at hw; subst hw; rfl
          rw [hos]; exact ⟨rfl, Or.inr h⟩
        · exact Or.inl rfl
      | some val =>
        rcases val with ⟨rs', i', m'⟩
        let win' := sR.2.win ||
          ((!sR.2.isCompromised r_fs.idx && decide (r_fs.idx ≤ sR.2.receiverIdx + fs.maxSkip + 1)) &&
            (i' != r_fs.idx || m' != r_fs.msg))
        let osR' := ({ sR.2 with receiverState := rs', receiverIdx := max sR.2.receiverIdx i',
                                 win := win' }).removeFromTransit rR.pos.idx
        let stR' := { s₁R with vR := update s₁R.vR t (some none) }
        refine closeBy_of_det_step (by simp only [hL0, hvL, hrecv, pure_bind]; rfl)
          (sR' := ({ sR.1 with g := sR.1.g.accept P stR' rR.pos,
                               h := { sR.1.h with fsTrans := sR.1.h.fsTrans.filter (·.1 != rR.pos.idx) } }, osR'))
          (ansR := some (.accepted t i' (if sR.1.g.chall.contains rR.pos then none else some (if rR.pos ∈ sR.1.g.chall then rR.msg else m'))))
          (by rw [hR0, hvR]; by_cases hch : rR.pos ∈ sR.1.g.chall <;>
                simp [runHM, osR', stR', hfs, liftF, FSAEAD.deliverQuery, FSAEAD.oracleImpl, FSAEAD.deliverImpl,
                  FSAEAD.deliver, outerFull, hended, hr_fs, hrecv, hidx_eq, hchall_eq, hch, win']) ih ?_
        cases hwin' : win'
        · right; have hInv' := hs.accept_t_ext_none h rs' i' rR.pos.idx win' hwin' hext
          dsimp only at hInv'; rw [← hr_post] at hInv'
          exact ⟨by by_cases hch : rR.pos ∈ sR.1.g.chall <;> simp [h.chall_eq, hrpos_eq, hch],
            Or.inr (by simpa [hrpos_eq, osR', stR'] using hInv')⟩
        · exact Or.inl (by simp [osR', FSAEAD.State.removeFromTransit, hwin'])

private theorem closeBy_injectE (P : Party) (c : Header T × E)
    (k : (ASpec).Range (Sum.inr (Sum.inl (Sum.inr (P, c)))) → OracleComp ASpec Bool)
    (h : AInv sL sR) (ih : ∀ u sL₁ sR₁, I15 sL₁ sR₁ → CBE (k u) sL₁ sR₁) :
    CBE (query (Sum.inr (Sum.inl (Sum.inr (P, c)))) >>= k) sL sR := by
  have hitr_eq := h.inTransit_isSome_eq P.other c
  have hsafe_eq : sL.1.g.safeInj (2 + Δcka) = sR.1.g.safeInj (2 + Δcka) := by simp only [safeInj, h.tL_eq, h.epoch_eq]
  cases hguard : ((sR.1.g.inTransit P.other c).isSome || !sR.1.g.safeInj (2 + Δcka))
  · simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hguard
    rcases hguard with ⟨hitr, hsafe⟩
    have hL0 := runEM_inject_eq oP hkPL (2 + Δcka) qep fs.maxSkip t poP(tL, t)
      h.abortL h.winL (hitr_eq.trans hitr) (hsafe_eq.trans hsafe)
      (fun _ _ _ => by simp [commitE, hooksPRNG, StateT_run_liftH, accept_update_st_self])
    have hR0 := runEM_inject_eq oF hkFR (2 + Δcka) qep fs.maxSkip t poP(tL, t)
      h.abortR h.winR hitr hsafe (fun _ _ _ => StateT_run_commitE_fs ..)
    rcases step_vRecv (cka := cka) (prng := prng) h P c none none with
      ⟨hL, hR⟩ | ⟨stL', stR', hR', i', m', hL, hR, htr, hle, hAcc⟩ | ⟨s₁L, s₁R, hct, hext, hs, hvL, hvR⟩
    · exact closeBy_noop h (ans := some .rejected) (by simp [hL0, hL]) (by simp [hR0, hR]) ih
    · have hng : ¬(qep + 1 < c.1.1) := by have := h.maxEp_le_qep; omega
      have htriv_eq := h.trivial_eq (2 + Δcka) ⟨P.other, c.1.1, i'⟩
      cases htriv : sR.1.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩
      · rcases htr with rfl | ht
        · exact closeBy_noop h (ans := some .rejected)
            (by simp [hL0, hL, hng, htriv_eq, htriv]) (by simp [hR0, hR, hng, htriv]) ih
        · rw [ht] at htriv; cases htriv
      · exact closeBy_of_det_step
          (by simp only [hL0, hL, pure_bind, hng, htriv_eq, htriv, decide_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rfl)
          (by simp only [hR0, hR, pure_bind, hng, htriv, decide_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte])
          ih (Or.inr ⟨rfl, Or.inr (hAcc i')⟩)
    · have hng : ¬(qep + 1 < t) := by have := hs.t'_le_maxEp; have := h.maxEp_le_qep; omega
      have hended := (h.ext_none hext).1
      rcases h.inTransit_inject_t hs.P_eq hext hitr with ⟨hfs_find, hin_any⟩
      have hfs := hooksFS_fsRecv_inject cka prng fs Δcka moP(tL, t) 0 sR.1.g P t c.1 c.2 none sR.1.h hext hfs_find
      cases hrecv : fs.receive sR.2.receiverState c.1 c.2 with
      | none =>
        exact closeBy_noop h (ans := some .rejected) (by simp [hL0, hvL, hrecv])
          (by rw [hR0, hvR]; simp [runHM, hfs, liftF, FSAEAD.injectQuery, FSAEAD.oracleImpl, FSAEAD.injectImpl,
            FSAEAD.inject, outerFull, hended, hin_any, hrecv]) ih
      | some val =>
        rcases val with ⟨rs', i', m'⟩
        have htriv_eq := h.trivial_eq (2 + Δcka) ⟨P.other, t, i'⟩
        let hR' := { sR.1.h with fsTrans := sR.1.h.fsTrans.filter (·.1 != i') }
        let mkOsR := fun w => ({ sR.2 with receiverState := rs', receiverIdx := max sR.2.receiverIdx i',
                                           win := w }).removeFromTransit i'
        have hvR_eval : ∀ w, sR.2.isCompromised i' = !w →
            vRR(P, c, none) =
            pure ((some (some ({ s₁R with vR := update s₁R.vR t (some none) }, t, i', m')), hR'),
              mkOsR w) := fun w hcomp_i => by
          rw [hvR]; cases w <;> simp [runHM, hR', mkOsR, hfs, liftF, FSAEAD.injectQuery, FSAEAD.oracleImpl,
            FSAEAD.injectImpl, FSAEAD.inject, outerFull, hended, hin_any, hrecv, hcomp_i, h.winFS]
        cases hcomp_i : sR.2.isCompromised i'
        · cases htriv : sR.1.g.trivial (2 + Δcka) ⟨P.other, t, i'⟩ <;>
            exact closeBy_of_det_step
              (by rw [hL0, hvL, hrecv, pure_bind]; simp only [hng, htriv_eq, htriv, decide_false, Bool.false_or, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl)
              (by rw [hR0, hvR_eval true hcomp_i, pure_bind]; simp only [hng, htriv, decide_false, Bool.false_or, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl)
              ih (Or.inl (by simp [mkOsR, FSAEAD.State.removeFromTransit]))
        · have htriv := h.trivial_of_isCompromised P.other i' hext hcomp_i
          exact closeBy_of_det_step
            (by rw [hL0, hvL, hrecv, pure_bind]; simp only [hng, htriv_eq, htriv, decide_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rfl)
            (by rw [hR0, hvR_eval false hcomp_i, pure_bind]; simp only [hng, htriv, decide_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]; rfl)
            ih (Or.inr ⟨rfl, Or.inr (hs.accept_t_ext_none h rs' i' i' false rfl hext)⟩)
  · refine closeBy_noop h (ans := none) ?_ ?_ ih
    · simp [runEM, implE, injectE, h.abortL, h.winL, hitr_eq, hsafe_eq, hguard, -Bool.or_eq_true]
    · simp [runEM, implE, injectE, h.abortR, h.winR, hguard, -Bool.or_eq_true]

end RecvCloseBy

/-! ### Send step (`transmitE` and `challE`) -/

@[expose] def vSendRecord [Inhabited E] {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ : ℕ) (s₁ : Ctx Γv T Sv SSv RSv M E) (P : Party) (m : M) (pair : Option (M × M))
    (r : Option CCoins) (bad : Bool) :
    EM tspec Γv T Sv SSv RSv M E HS (Option (Header T × E)) := do
  match ← liftH (vSend hk s₁ P (s₁.st P) m pair r) with
  | none => abortE; return none
  | some (st', c) =>
    modify fun es => { es with g := s₁.record Δ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ bad }
    return some c

section WithInv3
variable {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}
  {b : Bool} {sL : StateL Γ T Sig SS RS M E K I} {sR : StateR Γ T Sig K I SS RS M E}

local notation "AInv" => ActiveInv fs Δcka qep tL t b
local notation "oF" => FSAEAD.oracleImpl fs

private abbrev recGR (g : CtxR) (Δcka : ℕ) (P : Party) (mR : M) (isC : Bool) (ssv' : Option SS) (e : E) : CtxR :=
  g.record (2 + Δcka) P { g.st P with vS := some ssv' }
    ⟨⟨P, g.epoch P, g.idx P + 1⟩, mR, ((g.epoch P, (g.st P).curCkaMsg), e)⟩ isC

private abbrev recInv (fs : FSS) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (b : Bool)
    (sL : StL) (sR : StR) (P : Party) (mL mR : M) (isC : Bool)
    (ss' : SS) (ssv' : Option SS) (e : E) (hR' : FSs) (osR' : FSSt) : Prop :=
  ActiveInv fs Δcka qep tL t b
    ({ sL.1 with g := (sL.1.g.record (2 + Δcka) P { sL.1.g.st P with vS := some ss' }
        ⟨⟨P, sR.1.g.epoch P, sR.1.g.idx P + 1⟩, mL, ((sR.1.g.epoch P, (sR.1.g.st P).curCkaMsg), e)⟩ isC) }, sL.2)
    ({ sR.1 with g := recGR sR.1.g Δcka P mR isC ssv' e, h := hR' }, osR')

private theorem ActiveInv.record_core (h : AInv sL sR)
    {P : Party} (hPs : P.sendsIn (sR.1.g.epoch P) = true) (mL mR : M) (isC : Bool)
    (ss' : SS) (ssv' : Option SS) (e : E) (hR' : FSs) (osR' : FSSt)
    (hFS' : osR'.win = false ∧ osR'.b = b) (hvS_getD : ssv'.getD (curSS hR' osR') = ss')
    (hcurRS : curRS hR' osR' = curRS sR.1.h sR.2) (hvS_t : sR.1.g.epoch P = t → ssv' = none)
    (hcache : hR'.cache = sR.1.h.cache)
    (hne_t : sR.1.g.epoch P ≠ t → ssv' = some ss' ∧ hR' = sR.1.h ∧ osR' = sR.2)
    (hrs : osR'.receiverState = sR.2.receiverState ∧ (hR'.ext = none ↔ sR.1.h.ext = none))
    (hext_some : hR'.ext.isSome = true → ExtSomeP (recGR sR.1.g Δcka P mR isC ssv' e) Δcka t)
    (hext_none : hR'.ext = none → ExtNoneP (recGR sR.1.g Δcka P mR isC ssv' e) hR' osR' Δcka t) :
    recInv fs Δcka qep tL t b sL sR P mL mR isC ss' ssv' e hR' osR' := by
  have hPs_eq : P = Party.senderOf (sR.1.g.epoch P) := (Party.sendsIn_eq_senderOf P _).mp hPs
  have hle_max := Party.le_max_apply sR.1.g.epoch P
  have hrootR : ∀ Q, (update sR.1.g.st P { sR.1.g.st P with vS := some ssv' } Q).root = (sR.1.g.st Q).root :=
    upd_proj_eq PartyState.root rfl
  have hvRR : ∀ Q, (update sR.1.g.st P { sR.1.g.st P with vS := some ssv' } Q).vR = (sR.1.g.st Q).vR :=
    upd_proj_eq PartyState.vR rfl
  exact
    { h with
      winFS := hFS'.1, bFS := hFS'.2,
      idx_eq := by simp [record, h.idx_eq], chall_eq := by simp [record, h.chall_eq]
      comp_eq := by simp [record, h.safeCh_eq (2 + Δcka) P, h.comp_eq]
      trans_eq := by simp [record, h.trans_eq]
      idL := upd_f (h.idL P) h.idL, idR := upd_f (h.idR P) h.idR,
      tcurL := upd_f (h.tcurL P) h.tcurL, tcurR := upd_f (h.tcurR P) h.tcurR,
      γ_eq := upd_eq (h.γ_eq P) h.γ_eq, Tcur_eq := upd_eq (h.Tcur_eq P) h.Tcur_eq,
      root_eq := fun Q => by
        simp only [record, upd_proj_eq (f := sL.1.g.st) (v := { sL.1.g.st P with vS := some ss' }) PartyState.root rfl Q, hrootR Q]
        exact h.root_eq Q
      vS_eq := fun Q => by
        rcases eq_or_ne Q P with rfl | hne_Q
        · simp [record, hvS_getD]
        · simp only [record, update_of_ne hne_Q, h.vS_eq Q]
          rcases eq_or_ne (sR.1.g.epoch P) t with ht | hne
          · rcases hv : (sR.1.g.st Q).vS with _ | _ | ss <;>
              first | rfl | (have h1 := (h.vS_none Q hv).1; rw [← ht, ← hPs_eq] at h1; exact absurd h1 hne_Q)
          · rcases hne_t hne with ⟨_, rfl, rfl⟩; rfl
      vR_eq := fun Q t'' => by
        simp only [record, upd_proj_eq (f := sL.1.g.st) (v := { sL.1.g.st P with vS := some ss' }) PartyState.vR rfl Q, hvRR Q, hcurRS]
        exact h.vR_eq Q t''
      vS_none := fun Q hvS => by
        simp only [record] at hvS ⊢
        rcases eq_or_ne Q P with rfl | hne_Q
        · simp only [update_self, Option.some.injEq] at hvS
          have ht : sR.1.g.epoch Q = t := by by_contra hne; rw [(hne_t hne).1] at hvS; cases hvS
          exact ⟨ht ▸ hPs_eq, le_of_eq ht.symm⟩
        · simp only [update_of_ne hne_Q] at hvS; exact h.vS_none Q hvS
      vS_sending := fun Q hQs => by
        simp only [record] at hQs ⊢
        rcases eq_or_ne Q P with rfl | hne_Q
        · simp only [update_self]; exact ⟨fun ht => by rw [hvS_t ht], fun hne => ⟨ss', by rw [(hne_t hne).1]⟩⟩
        · simp only [update_of_ne hne_Q]; exact h.vS_sending Q hQs
      vR_sender := by simp only [record, hvRR]; exact h.vR_sender
      vR_receiver := by simp only [record, hvRR]; exact h.vR_receiver
      vR_other := fun Q t'' x hne hv => by simp only [record, hvRR] at hv; exact h.vR_other Q t'' x hne hv
      cache_none := fun t'' ht'' => hcache.symm ▸ h.cache_none t'' ht''
      cache_other := fun t'' ht'' => hcache.symm ▸ h.cache_other t'' ht''
      cache_other_ext := fun t'' Tc σc kc ext ht'' hc => h.cache_other_ext t'' Tc σc kc ext ht'' (hcache ▸ hc)
      cache_t_none := fun hc => h.cache_t_none (hcache ▸ hc)
      cache_t := fun Tc σc kc ext hc => by
        rcases h.cache_t Tc σc kc ext (hcache ▸ hc) with ⟨hext, k₀, hcL, hrec⟩
        exact ⟨hext, k₀, hcL, fun hlt => by rw [hrs.1, hrs.2]; exact hrec hlt⟩
      trans_wf := fun r hr => by
        simp only [record, List.mem_cons] at hr ⊢
        rcases hr with rfl | hr; exact ⟨rfl, hPs_eq, hle_max⟩; exact h.trans_wf r hr
      chall_wf := fun p hp => by
        simp only [record] at hp ⊢
        split_ifs at hp
        · simp only [List.mem_cons] at hp; rcases hp with rfl | hp; exact ⟨hPs_eq, hle_max⟩; exact h.chall_wf p hp
        · exact h.chall_wf p hp
      comp_t := fun p hp hpe => by
        simp only [record] at hp ⊢
        split_ifs at hp with hsafe
        · exact h.comp_t p hp hpe
        · simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · dsimp only at hpe; simpa [safeCh, hpe] using hsafe
          · exact h.comp_t p hp hpe
      before_t := by
        simp only [record]; intro hepM
        rcases hne_t (by omega) with ⟨_, rfl, rfl⟩
        have hb := h.before_t hepM
        exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, fun Q hQ => by rw [hrootR Q]; exact hb.2.2.2.2.2.1 Q hQ, hb.2.2.2.2.2.2⟩
      ext_some := hext_some, ext_none := hext_none }

private theorem ActiveInv.record_t_ext_none (h : AInv sL sR)
    {P : Party} (hPs : P.sendsIn (sR.1.g.epoch P) = true) (ht : sR.1.g.epoch P = t)
    (hext : sR.1.h.ext = none) (mL mR : M) (isC : Bool) (ss' : SS) (e : E) :
    let hdr : Header T := (sR.1.g.epoch P, (sR.1.g.st P).curCkaMsg)
    let corrAt' := if sR.1.g.safeCh (2 + Δcka) P then sR.2.senderCorruptedAt
      else some (sR.2.senderCorruptedAt.getD sR.2.lastSentIdx)
    let i := sR.2.lastSentIdx + 1
    recInv fs Δcka qep tL t b sL sR P mL mR isC ss' none e
      { sR.1.h with fsSCorr := corrAt'.isSome, fsCount := i, fsTrans := (i, hdr, e) :: sR.1.h.fsTrans }
      { sR.2 with senderState := ss', lastSentIdx := i, senderCorruptedAt := corrAt',
                  inTransit := ⟨i, hdr, mL, e⟩ :: sR.2.inTransit,
                  challengesInTransit := if isC then i :: sR.2.challengesInTransit else sR.2.challengesInTransit } := by
  intro hdr corrAt' i
  have hPs_eq : P = Party.senderOf t := ht ▸ (Party.sendsIn_eq_senderOf P _).mp hPs
  rcases h.ext_none hext with ⟨hEnd, _, _, hIdx, hFTr, hTr, hCh, hIn, hCmp, hSH, hSJ⟩
  have hidxP : sR.1.g.idx P = sR.2.lastSentIdx := hPs_eq ▸ hIdx (hPs_eq ▸ ht)
  refine h.record_core hPs mL mR isC ss' none e _ _ ⟨h.winFS, h.bFS⟩
    (by simp [curSS, hext]) (by simp [curRS, hext]) (fun _ => rfl) rfl
    (fun hne => absurd ht hne) (by simp [hext]) (by intro hs; simp [hext] at hs) fun _ => ?_
  refine ⟨hEnd, rfl, rfl, fun _ => by simp only [record, ← hPs_eq, update_self, hidxP, i],
    by simp only [List.map_cons, hFTr],
    by simp only [record, List.filter_cons, ht, beq_self_eq_true, ↓reduceIte, List.map_cons, hidxP, hdr, i, hTr],
    by cases isC <;> simp only [record, Bool.false_eq_true, ↓reduceIte, List.filter_cons, ht,
        beq_self_eq_true, List.map_cons, hidxP, i, hCh],
    fun r hr => by
      simp only [List.mem_cons] at hr ⊢
      rcases hr with rfl | hr; exact le_rfl; have := hIn r hr; dsimp only [i]; omega,
    ?_, ?_⟩
  · intro r hr hrt
    cases hsafe : sR.1.g.safeCh (2 + Δcka) P
    · simp only [record, hsafe, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hr ⊢
      rcases hr with rfl | hr
      · simp only [true_or, true_iff, FSAEAD.State.isCompromised, corrAt', hsafe, Bool.false_eq_true, ↓reduceIte, hidxP]
        cases hsc : sR.2.senderCorruptedAt with
        | none => simp
        | some j => have := hSJ j hsc; simp only [Option.getD_some, decide_eq_true_eq]; omega
      · have hle_idx := h.trans_idx_le_lastSent hext hr hrt
        have hne_pos : r.pos ≠ ⟨P, sR.1.g.epoch P, sR.1.g.idx P + 1⟩ := fun heq => by
          have : r.pos.idx = sR.1.g.idx P + 1 := congrArg Pos.idx heq; omega
        simp only [hne_pos, false_or, hCmp r hr hrt, FSAEAD.State.isCompromised, corrAt', hsafe, Bool.false_eq_true, ↓reduceIte]
        cases hsc : sR.2.senderCorruptedAt <;> simp [not_lt.mpr hle_idx]
    · have hheal : healedBy sR.1.g.tL (2 + Δcka) t = true := by simpa [safeCh, ht] using hsafe
      have hsc_none : sR.2.senderCorruptedAt = none := by
        cases hsc : sR.2.senderCorruptedAt; rfl; rw [hSH (by simp [hsc])] at hheal; cases hheal
      simp only [record, hsafe, ↓reduceIte, FSAEAD.State.isCompromised, corrAt', hsc_none, Bool.false_eq_true, iff_false]
      exact fun hcomp => by rw [h.comp_t r.pos hcomp hrt] at hheal; cases hheal
  · refine ⟨fun hsc => (by simp only [record, corrAt'] at hsc ⊢; split_ifs at hsc with hsafe; exact hSH hsc; simpa [safeCh, ht] using hsafe),
      fun j hj => ?_⟩
    simp only [corrAt', i] at hj ⊢
    split_ifs at hj with hsafe
    · have := hSJ j hj; omega
    · simp only [Option.some.injEq] at hj; subst hj
      cases hsc : sR.2.senderCorruptedAt with
      | none => simp
      | some j₀ => have := hSJ j₀ hsc; simp only [Option.getD_some]; omega

section VSendStay
variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
  [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]

omit [DecidableEq M] [DecidableEq E] in
private theorem runEM_vSendRec_prng (cka : CKAS) (prng : PRNGS) (h : AInv sL sR) {P : Party}
    (hPs_next : P.sendsIn (sR.1.g.epoch P + 1) = false) {ss : SS} (hvL : (sL.1.g.st P).vS = some ss)
    (m : M) (pair : Option (M × M)) (r : Option CCoins) (bad : Bool) (gL₀ : CtxL) :
    let hdr : Header T := (sR.1.g.epoch P, (sR.1.g.st P).curCkaMsg)
    let res := fs.send ss hdr m
    runEM (eagerOracleImpl prng) (vSendRecord hkP(cka, prng, fs, tL, t) (2 + Δcka) sL.1.g P m pair r bad)
      ({ sL.1 with g := gL₀ }, sL.2) =
      pure (some (hdr, res.2),
        ({ sL.1 with g := (sL.1.g.record (2 + Δcka) P { sL.1.g.st P with vS := some res.1 }
            ⟨⟨P, sR.1.g.epoch P, sR.1.g.idx P + 1⟩, m, (hdr, res.2)⟩ bad) }, sL.2)) := by
  have hepP : sL.1.g.epoch P = sR.1.g.epoch P := congrFun h.epoch_eq P
  have hidxP : sL.1.g.idx P = sR.1.g.idx P := congrFun h.idx_eq P
  simp [vSendRecord, runEM, StateT_run_liftH, vSend, hooksPRNG, h.idL P, h.tcurL P, h.Tcur_eq P,
    hepP, hidxP, hPs_next, hvL]

theorem ActiveInv.vSend_stay_transmit (cka : CKAS) (prng : PRNGS)
    (h : AInv sL sR) {P : Party} (hPs : P.sendsIn (sR.1.g.epoch P) = true)
    (m : M) (r : Option CCoins) (gL₀ : CtxL) (gR₀ : CtxR) :
    ∃ (c : Header T × E) (sL' : StL) (sR' : StR),
      runEM (eagerOracleImpl prng) (vSendRecord hkP(cka, prng, fs, tL, t) (2 + Δcka) sL.1.g P m none r false)
        ({ sL.1 with g := gL₀ }, sL.2) = pure (some c, sL') ∧
      runEM oF (vSendRecord hkF(cka, prng, fs, Δcka, tL, t) (2 + Δcka) sR.1.g P m none r false)
        ({ sR.1 with g := gR₀ }, sR.2) = pure (some c, sR') ∧
      AInv sL' sR' := by
  have hPs_next : P.sendsIn (sR.1.g.epoch P + 1) = false := by rw [Party.sendsIn_succ, hPs]; rfl
  let hdr : Header T := (sR.1.g.epoch P, (sR.1.g.st P).curCkaMsg)
  rcases eq_or_ne (sR.1.g.epoch P) t with ht | hne
  · have hvR := (h.vS_sending P hPs).1 ht
    have hvL : (sL.1.g.st P).vS = some (curSS sR.1.h sR.2) := by rw [h.vS_eq P, hvR]; rfl
    cases hext : sR.1.h.ext with
    | some val =>
      rcases val with ⟨ss_val, rs_val⟩
      let res := fs.send ss_val hdr m
      refine ⟨(hdr, res.2), _, _, runEM_vSendRec_prng cka prng h hPs_next (by simpa [curSS, hext] using hvL) m none r false gL₀,
        by simp [vSendRecord, runEM, StateT_run_liftH, vSend, hooksFS, recGR, h.idR P, h.tcurR P, hPs_next, hvR, hext, hdr, res],
        h.record_core hPs m m false res.1 none res.2 { sR.1.h with ext := some (res.1, rs_val) } sR.2
          ⟨h.winFS, h.bFS⟩ rfl (by simp [curRS, hext]) (fun _ => rfl) rfl (fun hne => absurd ht hne) (by simp [hext]) ?_ (by simp)⟩
      intro _; rcases h.ext_some (by simp [hext]) with ⟨hheal, hcomp⟩
      have hsafe : sR.1.g.safeCh (2 + Δcka) P = false := by simp [safeCh, ht, hheal]
      refine ⟨hheal, fun r hr hrt => ?_⟩
      simp only [record, hsafe, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hr ⊢
      rcases hr with rfl | hr; exact Or.inl rfl; exact Or.inr (hcomp r hr hrt)
    | none =>
      rcases h.ext_none hext with ⟨hEnd, hCnt, hSC, _, _, _, _, _, _, _⟩
      let res := fs.send sR.2.senderState hdr m
      refine ⟨(hdr, res.2), _, _, runEM_vSendRec_prng cka prng h hPs_next (by simpa [curSS, hext] using hvL) m none r false gL₀,
        ?_, h.record_t_ext_none hPs ht hext m m false res.1 res.2⟩
      cases hsafe : sR.1.g.safeCh (2 + Δcka) P <;> cases hsc : sR.2.senderCorruptedAt <;>
        simp [vSendRecord, runEM, StateT_run_liftH, vSend, hooksFS, recGR, outerFull, liftF,
          FSAEAD.corruptSenderQuery, FSAEAD.transmitQuery, FSAEAD.oracleImpl, FSAEAD.corruptSenderImpl,
          FSAEAD.transmitImpl, FSAEAD.corruptSender, FSAEAD.transmit,
          h.idR P, h.tcurR P, hPs_next, hvR, hext, hsafe, hSC, hEnd, hCnt, hsc, hdr, res]
  · rcases (h.vS_sending P hPs).2 hne with ⟨ss, hvR⟩
    have hvL : (sL.1.g.st P).vS = some ss := by rw [h.vS_eq P, hvR]; rfl
    let res := fs.send ss hdr m
    refine ⟨(hdr, res.2), _, _, runEM_vSendRec_prng cka prng h hPs_next hvL m none r false gL₀,
      by simp [vSendRecord, runEM, StateT_run_liftH, vSend, hooksFS, recGR, h.idR P, h.tcurR P, hPs_next, hvR, hdr, res],
      h.record_core hPs m m false res.1 (some res.1) res.2 sR.1.h sR.2 ⟨h.winFS, h.bFS⟩ rfl rfl
        (fun ht => absurd ht hne) rfl (fun _ => ⟨rfl, rfl, rfl⟩) ⟨rfl, Iff.rfl⟩ ?_ ?_⟩
    · intro hext; rcases h.ext_some hext with ⟨hheal, hcomp⟩
      refine ⟨hheal, fun r hr hrt => ?_⟩
      simp only [record, List.mem_cons] at hr ⊢
      rcases hr with rfl | hr
      · exact absurd hrt hne
      · have hc := hcomp r hr hrt; split_ifs; exact hc; exact List.mem_cons_of_mem _ hc
    · intro hext; rcases h.ext_none hext with ⟨hEnd, hCnt, hSC, hIdx, hFTr, hTr, hCh, hIn, hCmp, hS⟩
      have hflt : ¬((sR.1.g.epoch P == t) = true) := by simp [hne]
      refine ⟨hEnd, hCnt, hSC, fun hep => by
          simp only [record] at hep ⊢
          rw [update_of_ne (show Party.senderOf t ≠ P from fun heq => hne (heq ▸ hep))]; exact hIdx hep,
        hFTr, by simp only [record, List.filter_cons, hflt]; exact hTr, hCh, hIn, fun r hr hrt => ?_, hS⟩
      simp only [record, List.mem_cons] at hr ⊢
      rcases hr with rfl | hr
      · exact absurd hrt hne
      · have hiff := hCmp r hr hrt; split_ifs; exact hiff
        have hne_pos : r.pos ≠ ⟨P, sR.1.g.epoch P, sR.1.g.idx P + 1⟩ := fun heq => hne ((by rw [heq] : r.pos.epoch = _).symm.trans hrt)
        simp [hne_pos, hiff]

theorem ActiveInv.vSend_stay_chall (cka : CKAS) (prng : PRNGS)
    (h : AInv sL sR) {P : Party} (hPs : P.sendsIn (sR.1.g.epoch P) = true)
    (ht : sR.1.g.epoch P = t) (hsafe : sR.1.g.safeCh (2 + Δcka) P = true)
    (m₀ m₁ : M) (r : Option CCoins) (gL₀ : CtxL) (gR₀ : CtxR) :
    let mL := if b then m₁ else m₀
    ∃ (c : Header T × E) (sL' : StL) (sR' : StR),
      runEM (eagerOracleImpl prng)
        (vSendRecord hkP(cka, prng, fs, tL, t) (2 + Δcka) sL.1.g P mL (some (m₀, m₁)) r true)
        ({ sL.1 with g := gL₀ }, sL.2) = pure (some c, sL') ∧
      runEM oF
        (vSendRecord hkF(cka, prng, fs, Δcka, tL, t) (2 + Δcka) sR.1.g P m₀ (some (m₀, m₁)) r true)
        ({ sR.1 with g := gR₀ }, sR.2) = pure (some c, sR') ∧
      AInv sL' sR' := by
  intro mL
  have hPs_next : P.sendsIn (sR.1.g.epoch P + 1) = false := by rw [Party.sendsIn_succ, hPs]; rfl
  have hheal : healedBy sR.1.g.tL (2 + Δcka) t = true := by simpa [safeCh, ht] using hsafe
  have hext : sR.1.h.ext = none := by
    cases hx : sR.1.h.ext with
    | none => rfl
    | some _ => rw [(h.ext_some (by simp [hx])).1] at hheal; cases hheal
  rcases h.ext_none hext with ⟨hEnd, hCnt, hSC, _, _, _, _, _, _, hSH, _⟩
  have hsc_none : sR.2.senderCorruptedAt = none := by
    cases hsc : sR.2.senderCorruptedAt with
    | none => rfl
    | some _ => rw [hSH (by simp [hsc])] at hheal; cases hheal
  have hvR := (h.vS_sending P hPs).1 ht
  have hvL : (sL.1.g.st P).vS = some sR.2.senderState := by rw [h.vS_eq P, hvR]; simp [curSS, hext]
  let hdr : Header T := (sR.1.g.epoch P, (sR.1.g.st P).curCkaMsg)
  let res := fs.send sR.2.senderState hdr mL
  refine ⟨(hdr, res.2), _, _, runEM_vSendRec_prng cka prng h hPs_next hvL mL (some (m₀, m₁)) r true gL₀,
    ?_, h.record_t_ext_none hPs ht hext mL m₀ true res.1 res.2⟩
  simp [vSendRecord, runEM, StateT_run_liftH, vSend, hooksFS, recGR, outerFull,
    liftF, FSAEAD.challengeQuery, FSAEAD.oracleImpl, FSAEAD.challengeImpl, FSAEAD.challenge,
    h.idR P, h.tcurR P, hPs_next, hvR, hext, hsafe, hSC, hEnd, hCnt, hsc_none, h.bFS, hdr, res, mL]

end VSendStay

private theorem decide_mode_tH_eq (auth : Bool) (tL : Option ℕ) (tStar x : ℕ) :
    decide (x = (Mode.mk auth tL tStar).tH) = decide (x = healEpoch tL) := rfl

private theorem decide_mode_tH_lt (auth : Bool) (tL : Option ℕ) (tStar x : ℕ) :
    decide (x < (Mode.mk auth tL tStar).tH) = decide (x < healEpoch tL) := rfl

theorem ActiveInv.epoch_of_sendsIn_succ (h : ActiveInv fs Δcka qep tL t b sL sR) {P : Party}
    (hPs_next : P.sendsIn (sR.1.g.epoch P + 1) = true) :
    let ep := sR.1.g.epoch P
    P.sendsIn ep = false ∧ P = Party.receiverOf ep ∧ P = Party.senderOf (ep + 1) ∧
    epMax(sR.1.g) = ep ∧ ∀ Q, sR.1.g.epoch Q = ep := by
  intro ep
  have hPs_stay : P.sendsIn ep = false := by have := Party.sendsIn_succ P ep; rw [hPs_next] at this; simpa using this.symm
  have hPr : P = Party.receiverOf ep := (Party.sendsIn_false_iff_receiverOf P ep).mp hPs_stay
  have hPs1 : P = Party.senderOf (ep + 1) := (Party.sendsIn_eq_senderOf P (ep + 1)).mp hPs_next
  let epM := epMax(sR.1.g)
  have hepM : epM = ep := by
    rcases Party.eq_senderOf_or_receiverOf P epM with hPsM | hPrM
    · have h1 : ep = epM := by dsimp only [ep]; rw [hPsM]; exact h.sender_epoch
      rw [← h1] at hPsM; exact absurd (hPr.symm.trans hPsM).symm (Party.senderOf_ne_receiverOf ep)
    · rcases h.receiver_epoch with hre | ⟨_, hre⟩
      · exact (hPrM ▸ hre).symm
      · have h1 : ep + 1 = epM := by dsimp only [ep]; rw [hPrM]; exact hre
        rw [← h1] at hPrM; exact absurd (hPs1.symm.trans hPrM) (Party.senderOf_ne_receiverOf (ep + 1))
  refine ⟨hPs_stay, hPr, hPs1, hepM, fun Q => ?_⟩
  rcases Party.eq_senderOf_or_receiverOf Q epM with rfl | rfl
  · exact h.sender_epoch.trans hepM
  · rw [hepM, ← hPr]

abbrev BeforeStepP (fs : FSS) (tL : Option ℕ) (b : Bool) (t' : ℕ) (pgL' : EagSt)
    (σR' : Sig) (hR_mid : FSs) (osR : FSSt) : Prop :=
  pgL'.1.b = true ∧ pgL'.1.corr = (tL.isSome && decide (t' < healEpoch tL)) ∧
  pgL'.1.prng = false ∧ pgL'.1.prf = false ∧ pgL'.1.table = [] ∧ σR' = pgL'.1.σ ∧
  hR_mid.table = [] ∧ hR_mid.sessions = [] ∧ hR_mid.fsTrans = [] ∧
  hR_mid.fsCount = 0 ∧ hR_mid.fsSCorr = false ∧ hR_mid.ext = none ∧
  ∃ k_fs, pgL'.2 = .ready k_fs ∧ osR = FSAEAD.initState fs k_fs b

theorem ActiveInv.advance_core (h : ActiveInv fs Δcka qep tL t b sL sR) {P : Party}
    (hPs_next : P.sendsIn (sR.1.g.epoch P + 1) = true) (hqep : ¬(qep < sR.1.g.epoch P + 1))
    (bad : Bool) (γ' : Γ) (T' : T) (σL' : Option Sig) (kL : K) (pgL' : EagSt)
    (σR' : Sig) (kR : K) (ext : Bool) (hR_mid : FSs)
    (hext_iff : ext = true ↔ sR.1.g.epoch P + 1 = t)
    (hk_ne : sR.1.g.epoch P + 1 ≠ t → kL = kR)
    (hrootP : σL' = if unhealed(tL, sR.1.g.epoch P + 1, t) then none else some σR')
    (hR_mid_fields : hR_mid.ext = sR.1.h.ext ∧ hR_mid.fsCount = sR.1.h.fsCount ∧
      hR_mid.fsSCorr = sR.1.h.fsSCorr ∧ hR_mid.fsTrans = sR.1.h.fsTrans)
    (hcache_t : sR.1.g.epoch P + 1 = t →
      sR.2.senderState = fs.initSender kL ∧ sR.2.receiverState = fs.initReceiver kL ∧
      sR.1.h.ext = none ∧ sR.2.lastSentIdx = 0)
    (hbefore : sR.1.g.epoch P + 1 < t → BeforeStepP fs tL b (sR.1.g.epoch P + 1) pgL' σR' hR_mid sR.2) :
    let t' := sR.1.g.epoch P + 1
    let s₁L := if bad && !sL.1.g.safeCh (2 + Δcka) P then sL.1.g.leak t' else sL.1.g
    let s₁R := if bad && !sR.1.g.safeCh (2 + Δcka) P then sR.1.g.leak t' else sR.1.g
    let stL₁ : VPL :=
      { sL.1.g.st P with root := σL', vS := some (fs.initSender kL), γ := γ', curCkaMsg := some T', tcur := t' }
    let stR₁ : VPR :=
      { sR.1.g.st P with root := σR', vS := some (if ext then none else some (fs.initSender kR)),
                         γ := γ', curCkaMsg := some T', tcur := t' }
    let gMidL : CtxL := { s₁L with st := update sL.1.g.st P stL₁, epoch := update sL.1.g.epoch P t', idx := update sL.1.g.idx P 0 }
    let gMidR : CtxR := { s₁R with st := update sR.1.g.st P stR₁, epoch := update sR.1.g.epoch P t', idx := update sR.1.g.idx P 0 }
    let hL' : PRNGs := { cache := update sL.1.h.cache t' (some (T', σL', kL)) }
    let hR' : FSs := { hR_mid with cache := update sR.1.h.cache t' (some (T', σR', kR, ext)) }
    ActiveInv fs Δcka qep tL t b ({ sL.1 with g := gMidL, h := hL' }, pgL')
      ({ sR.1 with g := gMidR, h := hR' }, sR.2) := by
  intro t' s₁L s₁R stL₁ stR₁ gMidL gMidR hL' hR'
  rcases h.epoch_of_sendsIn_succ hPs_next with ⟨_, _, hPs1, _, hall_ep⟩
  have hsafe_eq := h.safeCh_eq (2 + Δcka) P
  rcases leak_if_eq sL.1.g (bad && !sL.1.g.safeCh (2 + Δcka) P) t' with ⟨hwinL, hbL, hchL, hcpL, hmaL, hcrL, htrL, _⟩
  rcases leak_if_eq sR.1.g (bad && !sR.1.g.safeCh (2 + Δcka) P) t' with ⟨hwinR, hbR, hchR, hcpR, hmaR, hcrR, htrR, _⟩
  have hs₁_tL : s₁L.tL = s₁R.tL := by dsimp only [s₁L, s₁R]; rw [hsafe_eq]; split_ifs <;> simp [leak, h.tL_eq]
  have hs₁_leaks : s₁L.leaks = s₁R.leaks := by dsimp only [s₁L, s₁R]; rw [hsafe_eq]; split_ifs <;> simp [leak, h.tL_eq, h.leaks_eq]
  have hep' : ∀ Q, gMidR.epoch Q = if Q = P then t' else sR.1.g.epoch P := fun Q => by
    rcases eq_or_ne Q P with rfl | hne
    · simp [gMidR]
    · simp [gMidR, hall_ep Q, hne]
  have hmax_ep' : epMax(gMidR) = t' := by cases P <;> simp [hep' .A, hep' .B, t']
  have hcurSS : curSS hR' sR.2 = curSS sR.1.h sR.2 := by simp [curSS, hR', hR_mid_fields.1]
  have hcurRS : curRS hR' sR.2 = curRS sR.1.h sR.2 := by simp [curRS, hR', hR_mid_fields.1]
  have hvRL : ∀ Q, (gMidL.st Q).vR = (sL.1.g.st Q).vR := upd_proj_eq PartyState.vR rfl
  have hvRR : ∀ Q, (gMidR.st Q).vR = (sR.1.g.st Q).vR := upd_proj_eq PartyState.vR rfl
  have hext_false : t' ≠ t → ext = false := fun hne => by cases he : ext; rfl; exact absurd (hext_iff.mp he) hne
  have hheal_step : healedBy sR.1.g.tL (2 + Δcka) t = false → healedBy gMidR.tL (2 + Δcka) t = false := fun hc => by
    simp only [gMidR, s₁R, leak]; split_ifs; exact healedBy_maxOpt_false_of_false hc; exact hc
  exact
    { h with
      winL := hwinL.trans h.winL, winR := hwinR.trans h.winR,
      bL := hbL.trans h.bL, bR := hbR.trans h.bR,
      epoch_eq := congrArg (update · P t') h.epoch_eq, idx_eq := congrArg (update · P 0) h.idx_eq,
      tL_eq := hs₁_tL, chall_eq := hchL.trans (h.chall_eq.trans hchR.symm),
      comp_eq := hcpL.trans (h.comp_eq.trans hcpR.symm),
      maxAcc_eq := hmaL.trans (h.maxAcc_eq.trans hmaR.symm),
      leaks_eq := hs₁_leaks, corrs_eq := hcrL.trans (h.corrs_eq.trans hcrR.symm),
      trans_eq := by dsimp only [gMidL, gMidR]; rw [htrL, htrR]; exact h.trans_eq
      idL := upd_f (h.idL P) h.idL, idR := upd_f (h.idR P) h.idR,
      tcurL := upd_eq (q := id) rfl h.tcurL, tcurR := upd_eq (q := id) rfl h.tcurR,
      γ_eq := upd_eq rfl h.γ_eq, Tcur_eq := upd_eq rfl h.Tcur_eq,
      root_eq := upd_rel3
        (R := fun a b e => PartyState.root a = if unhealed(tL, e, t) then none else some (PartyState.root b))
        hrootP h.root_eq
      vS_eq := fun Q => by
        rcases eq_or_ne Q P with rfl | hne
        · simp only [gMidL, gMidR, update_self, stL₁, stR₁, hcurSS]
          cases hext : ext
          · simp [hk_ne (fun ht => by rw [hext_iff.mpr ht] at hext; cases hext)]
          · rcases hcache_t (hext_iff.mp hext) with ⟨hss, _, hext_none, _⟩; simp [curSS, hext_none, hss]
        · simp [gMidL, gMidR, update_of_ne hne, hcurSS, h.vS_eq]
      vR_eq := fun Q t'' => by simp only [hvRL Q, hvRR Q, hcurRS]; exact h.vR_eq Q t''
      sender_epoch := by rw [hmax_ep', ← hPs1]; simp [gMidR]
      receiver_epoch := by
        dsimp only; rw [hmax_ep']; right
        exact ⟨by omega, by simp [hep' (Party.receiverOf t'),
          show Party.receiverOf t' ≠ P from fun heq => Party.senderOf_ne_receiverOf t' (hPs1.symm.trans heq.symm), t']⟩
      maxEp_le_qep := by rw [hmax_ep']; omega
      tL_le_maxEp := fun l₀ hl₀ => by
        rw [hmax_ep']; simp only [gMidR, s₁R] at hl₀
        split_ifs at hl₀
        · simp only [leak, Option.some.injEq] at hl₀; subst hl₀; exact tL_le_maxOpt h.tL_le_maxEp (by omega)
        · have := h.tL_le_maxEp l₀ hl₀; omega
      vS_none := fun Q hvS => by
        rcases eq_or_ne Q P with rfl | hne
        · simp only [gMidR, update_self, stR₁, Option.some.injEq] at hvS ⊢
          have ht : t' = t := hext_iff.mp (by cases he : ext; simp [he] at hvS; rfl)
          exact ⟨ht ▸ hPs1, le_of_eq ht.symm⟩
        · simp only [gMidR, update_of_ne hne] at hvS ⊢; exact h.vS_none Q hvS
      vS_sending := fun Q hQs => by
        rcases eq_or_ne Q P with rfl | hne
        · simp only [gMidR, update_self, stR₁]
          exact ⟨fun ht => by simp [hext_iff.mpr ht], fun hne_t => ⟨fs.initSender kR, by simp [hext_false hne_t]⟩⟩
        · simp only [gMidR, update_of_ne hne] at hQs ⊢; exact h.vS_sending Q hQs
      vR_sender := by rw [hvRR]; exact h.vR_sender
      vR_receiver := by
        rw [hvRR, h.vR_receiver]
        rcases eq_or_ne (Party.receiverOf t) P with heq | hne
        · have hne_t : t ≠ t' := fun ht => Party.senderOf_ne_receiverOf t' (hPs1.symm.trans (ht ▸ heq).symm)
          simp only [gMidR, heq, update_self]
          by_cases hle : t ≤ sR.1.g.epoch P <;> simp [hle, show (t ≤ t') ↔ (t ≤ sR.1.g.epoch P) by omega]
        · simp [gMidR, update_of_ne hne]
      vR_other := fun Q t'' x hne_t hv => by
        rw [hvRR] at hv; rcases h.vR_other Q t'' x hne_t hv with ⟨hx, hQr, hle⟩
        refine ⟨hx, hQr, ?_⟩
        rcases eq_or_ne Q P with rfl | hne
        · simp only [gMidR, update_self]; omega
        · simp only [gMidR, update_of_ne hne]; exact hle
      cache_none := fun t'' ht'' => by
        rw [hmax_ep'] at ht''; simp [hL', hR', update_of_ne (show t'' ≠ t' by omega), h.cache_none t'' (by omega)]
      cache_other := fun t'' ht'' => by
        rcases eq_or_ne t'' t' with rfl | hne_t'
        · simp [hL', hR', hk_ne ht'', hrootP, t']
        · simp [hL', hR', update_of_ne hne_t', h.cache_other t'' ht'']
      cache_other_ext := fun t'' Tc σc kc ext' ht'' hc => by
        rcases eq_or_ne t'' t' with rfl | hne_t'
        · simp only [hR', update_self, Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨_, _, _, rfl⟩; exact hext_false ht''
        · simp only [hR', update_of_ne hne_t'] at hc; exact h.cache_other_ext t'' Tc σc kc ext' ht'' hc
      cache_t_none := fun hc => by
        rcases eq_or_ne t t' with rfl | hne_t'
        · simp [hR'] at hc
        · simp only [hL', hR', update_of_ne hne_t'] at hc ⊢; exact h.cache_t_none hc
      cache_t := fun Tc σc kc ext' hc => by
        rcases eq_or_ne t t' with rfl | hne_t'
        · simp only [hR', update_self, Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl, rfl, rfl⟩; rcases hcache_t rfl with ⟨_, hrs, hext_none, _⟩
          exact ⟨hext_iff.mpr rfl, kL, by simp [hL', hrootP, t'], fun _ => ⟨hrs, by simp [hR', hR_mid_fields.1, hext_none]⟩⟩
        · simp only [hL', hR', update_of_ne hne_t'] at hc ⊢
          rcases h.cache_t Tc σc kc ext' hc with ⟨hext, k₀, hcL, hrec⟩
          refine ⟨hext, k₀, hcL, fun hlt => ?_⟩; rw [hR_mid_fields.1]; apply hrec
          rcases eq_or_ne (Party.receiverOf t) P with heq | hne_P
          · simp only [gMidR, heq, update_self] at hlt; rw [heq]; omega
          · simpa [gMidR, update_of_ne hne_P] using hlt
      trans_wf := fun r hr => by rw [hmax_ep']; rcases h.trans_wf r (htrR ▸ hr) with ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
      chall_wf := fun p hp => by rw [hmax_ep']; rcases h.chall_wf p (hchR ▸ hp) with ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      comp_t := fun pos hpos hpe => hheal_step (h.comp_t pos (hcpR ▸ hpos) hpe)
      before_t := by
        dsimp only; rw [hmax_ep']; intro ht'
        rcases hbefore ht' with ⟨hb1, hb2, hb3, hb4, hb5, hσ, ht1, ht2, ht3, ht4, ht5, ht6, hfs⟩
        refine ⟨hb1, hb2, hb3, hb4, hb5, fun Q hQ => ?_, fun Tc σc kc ext' hc => ?_,
          ht1, ht2, ht3, ht4, ht5, ht6, hfs⟩
        · rw [hep' Q] at hQ; rcases eq_or_ne Q P with rfl | hne
          · simp [gMidR, stR₁, hσ]
          · simp only [hne, ↓reduceIte] at hQ; omega
        · simp only [hR', update_self, Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨_, rfl, _, _⟩; exact hσ
      ext_some := fun hs => by
        simp only [hR', hR_mid_fields.1] at hs; rcases h.ext_some hs with ⟨hheal, hcomp⟩
        exact ⟨hheal_step hheal, by dsimp only [gMidR]; rw [htrR, hcpR]; exact hcomp⟩
      ext_none := fun hn => by
        simp only [hR', hR_mid_fields] at hn ⊢
        rcases h.ext_none hn with ⟨hEnd, hCnt, hSC, hIdx, hFTr, hTr, hCh, hIn, hCmp, hSH, hSJ⟩
        refine ⟨hEnd, hCnt, hSC, fun hep_t => ?_, hFTr, htrR.symm ▸ hTr, hchR.symm ▸ hCh, hIn,
          by dsimp only [gMidR]; rw [htrR, hcpR]; exact hCmp, ⟨fun hsc => hheal_step (hSH hsc), hSJ⟩⟩
        rcases eq_or_ne t' t with ht | hne_t
        · rcases hcache_t ht with ⟨_, _, _, hlast⟩; simp [gMidR, show Party.senderOf t = P from ht ▸ hPs1.symm, hlast]
        · have hne_SP : Party.senderOf t ≠ P := fun heq => hne_t (by simpa [gMidR, heq] using hep_t)
          simp only [gMidR, update_of_ne hne_SP] at hep_t ⊢; exact hIdx hep_t }

end WithInv3

theorem closeBy_bind_right_const {α : Type} [SampleableType α]
    {cR : ProbComp Bool} {cM cL : α → ProbComp Bool} (h : ∀ a, CloseBy cR (cM a) (cL a)) :
    CloseBy cR (($ᵗ α : ProbComp α) >>= cM) (($ᵗ α : ProbComp α) >>= cL) := by
  have h' : CloseBy (($ᵗ α : ProbComp α) >>= fun _ => cR)
      (($ᵗ α : ProbComp α) >>= cM) (($ᵗ α : ProbComp α) >>= cL) := closeBy_bind ($ᵗ α) h
  unfold CloseBy at h' ⊢; simpa only [OracleComp.evalDist_bind_const] using h'

theorem runEM_liftH_bind {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {OS HS Γv Sv SSv RSv α β γ : Type} (oimpl : QueryImpl tspec (StateT OS ProbComp))
    (x : HM tspec HS α) (f : α → HM tspec HS β) (k : β → EM tspec Γv T Sv SSv RSv M E HS γ)
    (s : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × OS) :
    runEM oimpl (liftH (x >>= f) >>= k) s =
      runHM oimpl x s.1.h s.2 >>= fun r =>
        runEM oimpl (liftH (f r.1.1) >>= k) ({ s.1 with h := r.1.2 }, r.2) := by
  simp [runEM, runHM, StateT_run_liftH, StateT.run_bind, simulateQ_bind]

theorem runEM_vSend_advance [Inhabited E] {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {OS HS Γv Sv SSv RSv : Type} (oimpl : QueryImpl tspec (StateT OS ProbComp))
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ : ℕ) (s₁ : Ctx Γv T Sv SSv RSv M E) (P : Party) (m : M) (pair : Option (M × M))
    (r : Option CCoins) (bad : Bool)
    (s : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × OS)
    (hid : (s₁.st P).id = P) (hPs_next : P.sendsIn ((s₁.st P).tcur + 1) = true)
    (hfsSend : ∀ st₁ : VP Γv T Sv SSv RSv,
      hk.fsSend { s₁ with st := update s₁.st P st₁ } P = hk.fsSend s₁ P) :
    runEM oimpl (vSendRecord hk Δ s₁ P m pair r bad) s =
      (runHM oimpl (hk.startSend s₁ P ((s₁.st P).tcur + 1) (s₁.st P).γ (s₁.st P).root r) s.1.h s.2 >>=
        fun res => match res.1.1 with
          | none => pure (none, ({ s.1 with h := res.1.2, abort := true }, res.2))
          | some (γ', T', σ', ss) =>
            let st₁ : VP Γv T Sv SSv RSv :=
              { s₁.st P with root := σ', vS := some ss, γ := γ', curCkaMsg := some T', tcur := (s₁.st P).tcur + 1 }
            let gMid := { s₁ with st := update s₁.st P st₁ }
            runEM oimpl (vSendRecord hk Δ gMid P m pair r bad) ({ s.1 with h := res.1.2 }, res.2)) := by
  have hPs_next2 : P.sendsIn ((s₁.st P).tcur + 1 + 1) = false := by rw [Party.sendsIn_succ, hPs_next]; rfl
  have hv : vSend hk s₁ P (s₁.st P) m pair r = (hk.startSend s₁ P ((s₁.st P).tcur + 1) (s₁.st P).γ (s₁.st P).root r >>=
      fun | none => pure none
          | some (γ', T', σ', ss) =>
            let gMid := { s₁ with st := update s₁.st P { s₁.st P with root := σ', vS := some ss, γ := γ', curCkaMsg := some T', tcur := (s₁.st P).tcur + 1 } }
            vSend hk gMid P (gMid.st P) m pair r) := by
    simp only [vSend, hid, hPs_next, ↓reduceIte]
    refine bind_congr fun | none => by simp | some (γ', T', σ', ss) => by simp [hPs_next2, hfsSend]
  unfold vSendRecord; rw [hv, runEM_liftH_bind]
  refine bind_congr fun res => ?_
  rcases res.1.1 with _ | ⟨γ', T', σ', ss⟩
  · simp [runEM, StateT_run_liftH, abortE]
  · simp only [show ∀ st₁ st' rc, ({ s₁ with st := update s₁.st P st₁ }).record Δ P st' rc bad = s₁.record Δ P st' rc bad from
      fun _ _ _ => by cases s₁; dsimp only [record, safeCh]; rw [Function.update_idem]; rfl]

@[expose] def optSample (α : Type) [SampleableType α] : Option α → ProbComp α
  | some a => pure a
  | none => $ᵗ α

theorem runHM_startSend_fs_eq [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (s₁ : CtxR) (P : Party) (t' : ℕ) (γ : Γ) (σ : Sig) (r : Option CCoins)
    (hR : FSs) (osR : FSSt) :
    runHM (FSAEAD.oracleImpl fs) ((hooksFS cka prng fs Δcka mo j).startSend s₁ P t' γ σ r) hR osR =
      optSample CCoins r >>= fun coins =>
        runHM (FSAEAD.oracleImpl fs) ((hooksFS cka prng fs Δcka mo j).startSend s₁ P t' γ σ (some coins)) hR osR := by
  cases r with
  | some _ => simp [optSample]
  | none => simp [optSample, hooksFS, runHM, StateT.run_bind, simulateQ_bind,
      simulateQ_outerFull_sampleT, bind_map_left]

section RootEvalP
variable [DecidableEq I] [SampleableType I] [SampleableType K]
  {prng : PRFPRNG KR Sig I K} {tL : Option ℕ} {t : ℕ} {inp : I} {σ : Option Sig}
  {hL : PRNGState T Sig K} {pg : PRFPRNG.GameState Sig I K}

private theorem runHM_rootP_eq_noheal {k_fs : K}
    (hheal : (tL.isSome && decide (t = healEpoch tL)) = false)
    (hb : pg.b = true) (hcorr : pg.corr = false) (hprng : pg.prng = false) (htab : pg.table = []) :
    runHM (eagerOracleImpl prng) (rootPRNG prng moP(tL, t) t inp σ) hL (pg, .ready k_fs) =
      pure ((some (some (prng.up pg.σ inp).1, k_fs), hL), ({ pg with prf := true, table := [(inp, k_fs)] }, .done)) := by
  simp only [rootPRNG, decide_mode_tH_eq, lt_self_iff_false, ↓reduceIte, hheal, Bool.false_eq_true]
  simp [runHM, liftP, PRFPRNG.challPrfQuery, outerFull, eagerOracleImpl, eagerChallPrf,
    liftPG, drawKey, consumeKey, hcorr, hprng, hb, htab]

private theorem runHM_rootP_lt_noheal {t' : ℕ} {sl : KeySlot K} (corr : Bool)
    (hng : ¬(t < t')) (hne : t' ≠ t) (hheal : (tL.isSome && decide (t' = healEpoch tL)) = false)
    (hcorr : (tL.isSome && decide (t' < healEpoch tL)) = corr)
    (hpg_corr : corr = false → pg.corr = false) (hprf : pg.prf = false) :
    runHM (eagerOracleImpl prng) (rootPRNG prng moP(tL, t) t' inp σ) hL (pg, sl) =
      pure ((some (if corr then some (prng.up pg.σ inp).1 else none, (prng.up pg.σ inp).2), hL),
        ({ pg with σ := (prng.up pg.σ inp).1, corr := corr }, sl)) := by
  cases corr
  · have hcorr0 := hpg_corr rfl
    simp only [rootPRNG, decide_mode_tH_eq, decide_mode_tH_lt, hng, hne, hheal, hcorr, Bool.false_eq_true, ↓reduceIte]
    simp [runHM, liftP, PRFPRNG.processQuery, PRFPRNG.processImpl, PRFPRNG.samIfNec,
      outerFull, eagerOracleImpl, eagerProcess, liftPG, hcorr0, hprf]
  · simp only [rootPRNG, processCorr, decide_mode_tH_eq, decide_mode_tH_lt, hng, hne, hheal, hcorr,
      Bool.false_eq_true, ↓reduceIte]
    simp [runHM, liftP, PRFPRNG.processQuery, PRFPRNG.corrQuery, PRFPRNG.processImpl,
      PRFPRNG.corrImpl, PRFPRNG.samIfNec, outerFull, eagerOracleImpl, eagerProcess, eagerCorr, liftPG, hprf]

end RootEvalP

section RootEvalF
variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
  [SampleableType I] [SampleableType K]

private def rootFSExt (prng : PRNGS) (mo : Mode) (t' : ℕ) (inp : I) (σ : Sig) :
    HM (FSAEAD.spec SS RS (Header T) M E) FSs (Sig × K × Bool) := do
  let (σ', k, sid) ← rootFS prng mo t' inp σ
  let ext ← extOf 0 sid
  return (σ', k, ext)

variable {prng : PRFPRNG KR Sig I K} {fs : FSAEADScheme K SS RS (Header T) M E} {tL : Option ℕ} {t : ℕ}
  {inp : I} {σ₀ : Sig} {hR : FSState T Sig K I SS RS E} {osR : FSAEAD.State SS RS (Header T) M E}

private theorem runHM_rootF_ne {t' : ℕ}
    (hcase : t < t' ∨ (t' ≠ t ∧ (tL.isSome && decide (t' = healEpoch tL)) = false)) :
    runHM (FSAEAD.oracleImpl fs) (rootFSExt prng moP(tL, t) t' inp σ₀) hR osR =
      pure ((((prng.up σ₀ inp).1, (prng.up σ₀ inp).2, false), hR), osR) := by
  rcases hcase with hgt | ⟨hne, hheal⟩
  · simp [rootFSExt, runHM, rootFS, extOf, hgt]
  · simp only [rootFSExt, rootFS, extOf, decide_mode_tH_eq, hne, hheal, Bool.false_eq_true, ↓reduceIte]
    by_cases hgt : t < t' <;> simp [runHM, hgt]

private theorem runHM_rootF_eq_noheal
    (hheal : (tL.isSome && decide (t = healEpoch tL)) = false) (htab : hR.table = []) (hsess : hR.sessions = []) :
    runHM (FSAEAD.oracleImpl fs) (rootFSExt prng moP(tL, t) t inp σ₀) hR osR =
      (($ᵗ K : ProbComp K) >>= fun k =>
        pure ((((prng.up σ₀ inp).1, k, true), { hR with table := [(inp, k)], sessions := [inp] }), osR)) := by
  simp only [rootFSExt, rootFS, extOf, isExt, decide_mode_tH_eq, lt_self_iff_false, ↓reduceIte, hheal, Bool.false_eq_true]
  simp [runHM, lookupF, htab, hsess, StateT.run_bind, simulateQ_outerFull_sampleT, bind_map_left]

end RootEvalF

section EpMgmt
variable {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}
  {b : Bool} {sL : StateL Γ T Sig SS RS M E K I} {sR : StateR Γ T Sig K I SS RS M E}

theorem ActiveInv.epMgmt_advance (h : ActiveInv fs Δcka qep tL t b sL sR) {P : Party}
    (hPs_next : P.sendsIn (sR.1.g.epoch P + 1) = true) (hqep : ¬(qep < sR.1.g.epoch P + 1)) (bad : Bool) :
    sL.1.g.epMgmt (2 + Δcka) qep P bad = some (epStep sL.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) bad) ∧
    sR.1.g.epMgmt (2 + Δcka) qep P bad = some (epStep sR.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) bad) ∧
    poP(tL, t).leakDoom sL.1.g (epStep sL.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) bad) =
      poP(tL, t).leakDoom sR.1.g (epStep sR.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) bad) ∧
    (epStep sL.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) bad).safeCh (2 + Δcka) P =
      (epStep sR.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) bad).safeCh (2 + Δcka) P ∧
    (epStep sL.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) bad).epoch P = sR.1.g.epoch P + 1 ∧
    (epStep sR.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) bad).epoch P = sR.1.g.epoch P + 1 := by
  set s₁L := epStep sL.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) bad
  set s₁R := epStep sR.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) bad
  have hepP : sL.1.g.epoch P = sR.1.g.epoch P := congrFun h.epoch_eq P
  have hsafe := h.safeCh_eq (2 + Δcka) P
  have hs₁_tL : s₁L.tL = s₁R.tL := by dsimp only [s₁L, s₁R, epStep]; rw [hsafe]; split_ifs <;> simp [leak, h.tL_eq]
  have hs₁_leaks : s₁L.leaks = s₁R.leaks := by dsimp only [s₁L, s₁R, epStep]; rw [hsafe]; split_ifs <;> simp [leak, h.tL_eq, h.leaks_eq]
  refine ⟨?_, ?_, by simp only [Policy.leakDoom, hs₁_leaks, h.epoch_eq],
    by simp only [safeCh, hs₁_tL]; simp only [s₁L, s₁R, h.epoch_eq], by simp [s₁L], by simp [s₁R]⟩
  · dsimp only [epMgmt, s₁L, epStep]
    simp only [hepP, hPs_next, ↓reduceIte, hqep, Option.some.injEq]; split_ifs <;> simp [leak, hepP]
  · dsimp only [epMgmt, s₁R, epStep]
    simp only [hPs_next, ↓reduceIte, hqep, Option.some.injEq]; split_ifs <;> rfl

theorem ActiveInv.epMgmt_stay (h : ActiveInv fs Δcka qep tL t b sL sR) {P : Party}
    (hPs_next : P.sendsIn (sR.1.g.epoch P + 1) = false) (bad : Bool) :
    P.sendsIn (sR.1.g.epoch P) = true ∧
    sL.1.g.epMgmt (2 + Δcka) qep P bad = some sL.1.g ∧
    sR.1.g.epMgmt (2 + Δcka) qep P bad = some sR.1.g ∧
    poP(tL, t).leakDoom sL.1.g sL.1.g = poP(tL, t).leakDoom sR.1.g sR.1.g := by
  have hPs : P.sendsIn (sR.1.g.epoch P) = true := by rw [Party.sendsIn_succ] at hPs_next; simpa using hPs_next
  have hepP : sL.1.g.epoch P = sR.1.g.epoch P := congrFun h.epoch_eq P
  have hqep : ¬(qep < sR.1.g.epoch P) := by
    have := Party.le_max_apply sR.1.g.epoch P; have := h.maxEp_le_qep; omega
  exact ⟨hPs, by simp [epMgmt, hepP, hPs_next, hqep], by simp [epMgmt, hPs_next, hqep],
    by simp only [Policy.leakDoom, h.leaks_eq, h.epoch_eq]⟩

end EpMgmt

theorem runEM_implE_transmitE [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS HS Γv Sv SSv RSv : Type}
    (oimpl : QueryImpl tspec (StateT OS ProbComp))
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) (P : Party) (m : M) (r : Option CCoins)
    (s : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × OS)
    (habort : s.1.abort = false) (hwin : s.1.g.win = false) :
    runEM oimpl
      (implE hk Δ qep maxSkip cfg π (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl (P, m, r))))))) s =
    match s.1.g.epMgmt Δ qep P r.isSome with
    | none => pure (none, s)
    | some s₁ =>
      if π.leakDoom s.1.g s₁ then pure (none, ({ s.1 with abort := true }, s.2))
      else runEM oimpl (vSendRecord hk Δ s₁ P m none r false) s := by
  change runEM oimpl (transmitE hk Δ qep π (P, m, r)) s = _
  dsimp only [transmitE]; rw [runEM_bind, runEM_get, pure_bind]
  simp only [habort, hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases s.1.g.epMgmt Δ qep P r.isSome with
  | none => exact runEM_pure oimpl none s
  | some s₁ => dsimp only; split_ifs; exact runEM_abort_pure oimpl none s; rfl

theorem runEM_implE_challE [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS HS Γv Sv SSv RSv : Type}
    (oimpl : QueryImpl tspec (StateT OS ProbComp))
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip t : ℕ) (π : Policy) (P : Party) (m₀ m₁ : M) (r : Option CCoins)
    (s : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × OS)
    (habort : s.1.abort = false) (hwin : s.1.g.win = false) :
    runEM oimpl
      (implE hk Δ qep maxSkip (Config.priv t) π
        (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr (P, m₀, m₁, r))))))) s =
    match s.1.g.epMgmt Δ qep P r.isSome with
    | none => pure (none, s)
    | some s₁ =>
      if !(s₁.safeCh Δ P) || !((Config.priv (Msg := M) t).challAllowedIn (s₁.epoch P)) then pure (none, s)
      else if π.leakDoom s.1.g s₁ then pure (none, ({ s.1 with abort := true }, s.2))
      else runEM oimpl (vSendRecord hk Δ s₁ P (if s.1.g.b then m₁ else m₀) (some (m₀, m₁)) r true) s := by
  change runEM oimpl (challE hk Δ qep (Config.priv t) π (P, m₀, m₁, r)) s = _
  dsimp only [challE]; rw [runEM_bind, runEM_get, pure_bind]
  simp only [habort, hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases s.1.g.epMgmt Δ qep P r.isSome with
  | none => exact runEM_pure oimpl none s
  | some s₁ =>
    dsimp only; split_ifs
    · exact runEM_pure oimpl none s
    · exact runEM_abort_pure oimpl none s
    · rfl
    · simp only [Config.priv, Option.getD_none]; rfl

section SendCloseBy
variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
  [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
  {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ} {b : Bool}
  {sL : StateL Γ T Sig SS RS M E K I} {sR : StateR Γ T Sig K I SS RS M E}

local notation "AInv" => ActiveInv fs Δcka qep tL t b
local notation "I15" => Inv15 fs Δcka qep tL t b
local notation "CBE" => CloseByEng cka prng fs Δcka qep tL t b
local notation "oP" => eagerOracleImpl prng
local notation "oF" => FSAEAD.oracleImpl fs
local notation "hkPL" => hooksPRNG cka prng fs (Mode.mk false tL t)
local notation "hkFR" => hooksFS cka prng fs Δcka (Mode.mk false tL t) 0

private theorem closeBy_vSend_advance {k : Option (Header T × E) → OracleComp ASpec Bool}
    {P : Party} {mL mR : M} {pair : Option (M × M)} {r : Option CCoins} {isChall : Bool}
    (h : AInv sL sR) (hvalid : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (hPs_next : P.sendsIn (sR.1.g.epoch P + 1) = true) (hqep : ¬(qep < sR.1.g.epoch P + 1))
    (hstay : ∀ (sLm : StL) (sRm : StR),
      sLm.1.g.epoch P = sR.1.g.epoch P + 1 → sRm.1.g.epoch P = sR.1.g.epoch P + 1 →
      sRm.1.g.tL = (epStep sR.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) r.isSome).tL →
      AInv sLm sRm →
      ∃ (c : Header T × E) (sL' : StL) (sR' : StR),
        runEM oP (vSendRecord hkPL (2 + Δcka) sLm.1.g P mL pair r isChall) ({ sLm.1 with g := sL.1.g }, sLm.2) = pure (some c, sL') ∧
        runEM oF (vSendRecord hkFR (2 + Δcka) sRm.1.g P mR pair r isChall) ({ sRm.1 with g := sR.1.g }, sRm.2) = pure (some c, sR') ∧
        AInv sL' sR')
    (ih : ∀ u sL₁ sR₁, I15 sL₁ sR₁ → CBE (k u) sL₁ sR₁) :
    let s₁_epL := epStep sL.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) r.isSome
    let s₁_epR := epStep sR.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) r.isSome
    CloseBy
      (runEM oP (vSendRecord hkPL (2 + Δcka) s₁_epL P mL pair r isChall) sL >>=
        fun p => evalEng oP hkPL (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) b (k p.1) p.2)
      (runEM oF (vSendRecord hkFR (2 + Δcka) s₁_epR P mR pair r isChall) sR >>=
        fun p => evalEngM fs hkFR (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) b (k p.1) p.2)
      (runEM oF (vSendRecord hkFR (2 + Δcka) s₁_epR P mR pair r isChall) sR >>=
        fun p => evalEngL fs hkFR (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) (k p.1) p.2) := by
  intro s₁_epL s₁_epR
  let t' := sR.1.g.epoch P + 1
  have hs₁L_st : s₁_epL.st = sL.1.g.st := (leak_if_eq sL.1.g _ _).2.2.2.2.2.2.2
  have hs₁R_st : s₁_epR.st = sR.1.g.st := (leak_if_eq sR.1.g _ _).2.2.2.2.2.2.2
  rw [runEM_vSend_advance _ _ (2 + Δcka) s₁_epL P mL pair r isChall sL
      (by rw [hs₁L_st]; exact h.idL P) (by rw [hs₁L_st, h.tcurL P]; exact hPs_next) (fun _ => rfl),
    runEM_vSend_advance _ _ (2 + Δcka) s₁_epR P mR pair r isChall sR
      (by rw [hs₁R_st]; exact h.idR P) (by rw [hs₁R_st, h.tcurR P]; exact hPs_next) (fun _ => rfl),
    bind_assoc, bind_assoc, bind_assoc]
  simp only [hs₁L_st, hs₁R_st, h.tcurL P, h.tcurR P, h.γ_eq P]
  have hssL_eq : runHM oP ((hkPL).startSend s₁_epL P t' (sR.1.g.st P).γ (sL.1.g.st P).root r) sL.1.h sL.2 =
      optSample CCoins r >>= fun coins =>
        runHM oP ((hkPL).startSend s₁_epL P t' (sR.1.g.st P).γ (sL.1.g.st P).root (some coins)) sL.1.h sL.2 := by
    cases r <;> simp [optSample, hooksPRNG, runHM, StateT.run_bind, simulateQ_bind,
      simulateQ_outerFull_sampleT, bind_map_left]
  rw [hssL_eq, runHM_startSend_fs_eq, bind_assoc, bind_assoc, bind_assoc]
  refine closeBy_bind (optSample CCoins r) fun coins => ?_
  set c := cka.send (sR.1.g.st P).γ coins
  have hssL : runHM oP ((hkPL).startSend s₁_epL P t' (sR.1.g.st P).γ (sL.1.g.st P).root (some coins)) sL.1.h sL.2 =
      runHM oP (rootPRNG prng moP(tL, t) t' c.2.2 (sL.1.g.st P).root) sL.1.h sL.2 >>= fun p =>
        match p.1.1 with
        | none => pure ((none, p.1.2), p.2)
        | some (σ', k) => pure ((some (c.1, c.2.1, σ', fs.initSender k),
            { cache := update p.1.2.cache t' (some (c.2.1, σ', k)) }), p.2) := by
    simp only [hooksPRNG, runHM, StateT.run_bind, simulateQ_bind, pure_bind]
    congr 1; funext p; rcases p with ⟨⟨_ | ⟨σ', k⟩, _⟩, _⟩ <;> simp [c]
  have hssR : runHM oF ((hkFR).startSend s₁_epR P t' (sR.1.g.st P).γ (sR.1.g.st P).root (some coins)) sR.1.h sR.2 =
      runHM oF (rootFSExt prng moP(tL, t) t' c.2.2 (sR.1.g.st P).root) sR.1.h sR.2 >>= fun p =>
        pure ((some (c.1, c.2.1, p.1.1.1, if p.1.1.2.2 then none else some (fs.initSender p.1.1.2.1)),
          { p.1.2 with cache := update p.1.2.cache t' (some (c.2.1, p.1.1.1, p.1.1.2.1, p.1.1.2.2)) }), p.2) := by
    simp [hooksFS, rootFSExt, runHM, StateT.run_bind, simulateQ_bind, c]
  rw [hssL, hssR, bind_assoc, bind_assoc, bind_assoc]
  let fR (p : Option (Header T × E) × StL) := evalEng oP hkPL (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) b (k p.1) p.2
  let fM (p : Option (Header T × E) × StR) := evalEngM fs hkFR (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) b (k p.1) p.2
  let fL (p : Option (Header T × E) × StR) := evalEngL fs hkFR (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) (k p.1) p.2
  have finish : ∀ (σL' : Option Sig) (kL : K) (pgL' : EagSt) (σR' : Sig) (kR : K) (ext : Bool) (hR_mid : FSs),
      let gMidL := { s₁_epL with st := update sL.1.g.st P { sL.1.g.st P with root := σL', vS := some (fs.initSender kL), γ := c.1, curCkaMsg := some c.2.1, tcur := t' } }
      let gMidR := { s₁_epR with st := update sR.1.g.st P { sR.1.g.st P with root := σR', vS := some (if ext then none else some (fs.initSender kR)), γ := c.1, curCkaMsg := some c.2.1, tcur := t' } }
      let hL' : PRNGs := { cache := update sL.1.h.cache t' (some (c.2.1, σL', kL)) }
      let hR' : FSs := { hR_mid with cache := update sR.1.h.cache t' (some (c.2.1, σR', kR, ext)) }
      (ext = true ↔ t' = t) → (t' ≠ t → kL = kR) →
      σL' = (if unhealed(tL, t', t) then none else some σR') →
      (hR_mid.ext = sR.1.h.ext ∧ hR_mid.fsCount = sR.1.h.fsCount ∧
        hR_mid.fsSCorr = sR.1.h.fsSCorr ∧ hR_mid.fsTrans = sR.1.h.fsTrans) →
      (t' = t → sR.2.senderState = fs.initSender kL ∧ sR.2.receiverState = fs.initReceiver kL ∧
        sR.1.h.ext = none ∧ sR.2.lastSentIdx = 0) →
      (t' < t → BeforeStepP fs tL b t' pgL' σR' hR_mid sR.2) →
      CloseBy
        (runEM oP (vSendRecord hkPL (2 + Δcka) gMidL P mL pair r isChall) ({ sL.1 with h := hL' }, pgL') >>= fR)
        (runEM oF (vSendRecord hkFR (2 + Δcka) gMidR P mR pair r isChall) ({ sR.1 with h := hR' }, sR.2) >>= fM)
        (runEM oF (vSendRecord hkFR (2 + Δcka) gMidR P mR pair r isChall) ({ sR.1 with h := hR' }, sR.2) >>= fL) := by
    intro σL' kL pgL' σR' kR ext hR_mid gMidL gMidR hL' hR' h1 h2 h3 h4 h5 h6
    have h_mid := h.advance_core hPs_next hqep r.isSome c.1 c.2.1 σL' kL pgL' σR' kR ext hR_mid h1 h2 h3 h4 h5 h6
    rcases hstay _ _ (by simp) (by simp) rfl h_mid with ⟨c', sL', sR', hvL, hvR, hInv'⟩
    rw [hvL, hvR, pure_bind, pure_bind, pure_bind]; exact ih (some c') sL' sR' (Or.inr hInv')
  rcases h.epoch_of_sendsIn_succ hPs_next with ⟨_, _, _, hepM, hall_ep⟩
  rcases lt_or_ge t (sR.1.g.epoch P + 1) with hgt | hle
  · have hrootL : (sL.1.g.st P).root = some (sR.1.g.st P).root := by
      rw [h.root_eq P]; simp [show ¬(sR.1.g.epoch P < t) by omega]
    rw [hrootL, runHM_rootF_ne (Or.inl hgt)]
    simp only [runHM, rootPRNG, t', hgt, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
    exact finish _ _ sL.2 _ _ false sR.1.h (by simp; omega) (fun _ => rfl) (by simp; omega)
      ⟨rfl, rfl, rfl, rfl⟩ (fun ht => absurd ht (by omega)) (fun ht => absurd ht (by omega))
  · rcases h.before_t (by rw [hepM]; omega) with
      ⟨hbL, hcorrL, hprngL, hprfL, htableL, hroot_σ, _,
       htableR, hsessR, hfsTransR, hfsCountR, hfsSCorrR, hextR, k_fs, hslot, hosR⟩
    rw [hepM] at hcorrL
    have hrootP_σ : (sR.1.g.st P).root = sL.2.1.σ := hroot_σ P ((hall_ep P).trans hepM.symm)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hpg : sL.2 = (sL.2.1, .ready k_fs) := Prod.ext rfl hslot
      have hfeq := fun (σR' : Sig) (pgL' : EagSt) (k' : K) (hR_mid : FSs)
          (hm : hR_mid.ext = sR.1.h.ext ∧ hR_mid.fsCount = sR.1.h.fsCount ∧
            hR_mid.fsSCorr = sR.1.h.fsSCorr ∧ hR_mid.fsTrans = sR.1.h.fsTrans) =>
        finish (some σR') k_fs pgL' σR' k' true hR_mid (by simp [t']) (fun hne => absurd rfl hne)
          (by simp [t']) hm (fun _ => by simp [hosR, FSAEAD.initState, hextR]) (fun ht => absurd ht (by omega))
      cases hheal : tL.isSome && decide (sR.1.g.epoch P + 1 = healEpoch tL)
      · have hcorr0 : sL.2.1.corr = false := hcorrL.trans (by
          cases tL with
          | none => rfl
          | some l =>
            rw [Option.isSome, Bool.true_and, decide_eq_false_iff_not] at hheal ⊢
            rw [lastLeakGuessAdmissible, healedBy, decide_eq_true_eq] at hvalid
            dsimp only [healEpoch] at hheal ⊢; omega)
        rw [hpg, runHM_rootP_eq_noheal hheal hbL hcorr0 hprngL htableL, hrootP_σ, runHM_rootF_eq_noheal hheal htableR hsessR]
        simp only [pure_bind, bind_assoc]; refine closeBy_bind_right_const fun k' => ?_
        exact hfeq _ ({ sL.2.1 with prf := true, table := [(c.2.2, k_fs)] }, .done) k'
          { sR.1.h with table := [(c.2.2, k')], sessions := [c.2.2] } ⟨rfl, rfl, rfl, rfl⟩
      · have hP : runHM oP (rootPRNG prng moP(tL, t') t' c.2.2 (sL.1.g.st P).root) sL.1.h (sL.2.1, .ready k_fs) =
            (($ᵗ I : ProbComp I) >>= fun Ir => pure ((some (some (prng.up sL.2.1.σ Ir).1, k_fs), sL.1.h),
              ({ sL.2.1 with σ := (prng.up sL.2.1.σ Ir).1, corr := true, prng := true }, .done))) := by
          simp only [rootPRNG, decide_mode_tH_eq, t', lt_self_iff_false, ↓reduceIte, hheal]
          simp [runHM, liftP, PRFPRNG.challPrngQuery, PRFPRNG.corrQuery, PRFPRNG.samIfNec, PRFPRNG.corrImpl,
            outerFull, eagerOracleImpl, eagerChallPrng, eagerCorr, liftPG, drawKey, consumeKey, hbL, hprfL,
            StateT.run_bind, simulateQ_bind, bind_map_left]
        have hF : runHM oF (rootFSExt prng moP(tL, t') t' c.2.2 sL.2.1.σ) sR.1.h sR.2 =
            (($ᵗ I : ProbComp I) >>= fun Ir => ($ᵗ K : ProbComp K) >>= fun k' =>
              pure ((((prng.up sL.2.1.σ Ir).1, k', true), { sR.1.h with sessions := [Ir] }), sR.2)) := by
          simp only [rootFSExt, rootFS, extOf, isExt, decide_mode_tH_eq, t', lt_self_iff_false, ↓reduceIte, hheal]
          simp [runHM, hsessR, StateT.run_bind, simulateQ_outerFull_sampleT, bind_map_left]
        rw [hpg, hP, hrootP_σ, hF]; simp only [bind_assoc]
        refine closeBy_bind ($ᵗ I) fun Ir => ?_; simp only [pure_bind]
        refine closeBy_bind_right_const fun k' => ?_
        exact hfeq _ ({ sL.2.1 with σ := (prng.up sL.2.1.σ Ir).1, corr := true, prng := true }, .done) k'
          { sR.1.h with sessions := [Ir] } ⟨rfl, rfl, rfl, rfl⟩
    · have hng : ¬(t < sR.1.g.epoch P + 1) := by omega
      have hne : sR.1.g.epoch P + 1 ≠ t := by omega
      have hflt := fun (σL' : Option Sig) (k₀ : K) (σR' : Sig) (corr : Bool)
          (hr : σL' = if unhealed(tL, t', t) then none else some σR')
          (hc : corr = (tL.isSome && decide (t' < healEpoch tL))) =>
        finish σL' k₀ ({ sL.2.1 with σ := σR', corr := corr }, sL.2.2) σR' k₀ false sR.1.h
          (by simp [t', hne]) (fun _ => rfl) hr ⟨rfl, rfl, rfl, rfl⟩ (fun ht => absurd ht hne)
          (fun _ => ⟨hbL, hc, hprngL, hprfL, htableL, rfl, htableR, hsessR, hfsTransR, hfsCountR, hfsSCorrR, hextR, k_fs, hslot, hosR⟩)
      cases hheal : tL.isSome && decide (sR.1.g.epoch P + 1 = healEpoch tL)
      · have hcorr_eq : (tL.isSome && decide (sR.1.g.epoch P + 1 < healEpoch tL)) =
            (tL.isSome && decide (sR.1.g.epoch P < healEpoch tL)) := by
          cases tL with
          | none => rfl
          | some l =>
            rw [Option.isSome, Bool.true_and, decide_eq_false_iff_not] at hheal
            rw [Option.isSome, Bool.true_and, Bool.true_and, decide_eq_decide]
            dsimp only [healEpoch] at hheal ⊢; omega
        set corr := tL.isSome && decide (sR.1.g.epoch P + 1 < healEpoch tL)
        rw [show sL.2 = (sL.2.1, sL.2.2) from rfl,
          runHM_rootP_lt_noheal corr hng hne hheal rfl (fun hc => hcorrL.trans (hcorr_eq.symm.trans hc)) hprfL,
          hrootP_σ, runHM_rootF_ne (Or.inr ⟨hne, hheal⟩)]
        simp only [pure_bind]
        exact hflt _ _ _ corr (by cases hc : corr <;> simp [t', hlt]) rfl
      · have hcorr_next : (tL.isSome && decide (sR.1.g.epoch P + 1 < healEpoch tL)) = false := by
          cases tL with
          | none => rfl
          | some l => simp [healEpoch] at hheal ⊢; omega
        have hP : runHM oP (rootPRNG prng moP(tL, t) t' c.2.2 (sL.1.g.st P).root) sL.1.h sL.2 =
            (($ᵗ I : ProbComp I) >>= fun Ir => pure ((some (none, (prng.up sL.2.1.σ Ir).2), sL.1.h),
              ({ sL.2.1 with σ := (prng.up sL.2.1.σ Ir).1, corr := false }, sL.2.2))) := by
          simp only [rootPRNG, decide_mode_tH_eq, t', hng, hne, hheal, ↓reduceIte]
          simp [runHM, liftP, PRFPRNG.processQuery, PRFPRNG.processImpl, PRFPRNG.samIfNec,
            outerFull, eagerOracleImpl, eagerProcess, liftPG, hprfL, StateT.run_bind, simulateQ_bind, bind_map_left]
        have hF : runHM oF (rootFSExt prng moP(tL, t) t' c.2.2 sL.2.1.σ) sR.1.h sR.2 =
            (($ᵗ I : ProbComp I) >>= fun Ir =>
              pure ((((prng.up sL.2.1.σ Ir).1, (prng.up sL.2.1.σ Ir).2, false), sR.1.h), sR.2)) := by
          simp only [rootFSExt, rootFS, extOf, decide_mode_tH_eq, t', hng, hne, hheal, ↓reduceIte]
          simp [runHM, simulateQ_outerFull_sampleT, bind_map_left]
        rw [hP, hrootP_σ, hF]; simp only [bind_assoc]
        refine closeBy_bind ($ᵗ I) fun Ir => ?_; simp only [pure_bind]
        exact hflt none _ _ false (by simp only [t', hlt, hcorr_next, Bool.false_eq_true, not_false_eq_true, and_self, ↓reduceIte]) hcorr_next.symm

private theorem closeBy_transmitE (hvalid : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (q : ((Party × M × Option CCoins) →ₒ Option (Header T × E)).Domain)
    (k : (ASpec).Range (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl q))))) → OracleComp ASpec Bool)
    (h : AInv sL sR) (ih : ∀ u sL₁ sR₁, I15 sL₁ sR₁ → CBE (k u) sL₁ sR₁) :
    CBE (query (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl q))))) >>= k) sL sR := by
  rcases q with ⟨P, m, r⟩
  have hepP : sL.1.g.epoch P = sR.1.g.epoch P := congrFun h.epoch_eq P
  have hL0 := runEM_implE_transmitE oP hkPL (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) P m r sL h.abortL h.winL
  have hR0 := runEM_implE_transmitE oF hkFR (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) P m r sR h.abortR h.winR
  cases hPs_next : P.sendsIn (sR.1.g.epoch P + 1)
  · rcases h.epMgmt_stay hPs_next r.isSome with ⟨hPs, hepL, hepR, hdoom_eq⟩
    cases hdoom : poP(tL, t).leakDoom sR.1.g sR.1.g
    · rcases h.vSend_stay_transmit cka prng hPs m r sL.1.g sR.1.g with ⟨c, sL', sR', hvL, hvR, hInv'⟩
      refine closeBy_of_det_step (ansL := some c) (ansR := some c) ?_ ?_ ih (Or.inr ⟨rfl, Or.inr hInv'⟩)
      · rw [hL0]; simpa only [hepL, hdoom_eq, hdoom, Bool.false_eq_true, ↓reduceIte] using hvL
      · rw [hR0]; simpa only [hepR, hdoom, Bool.false_eq_true, ↓reduceIte] using hvR
    · refine closeBy_abort h (ans := none) ?_ ?_ ih
      · rw [hL0]; simp only [hepL, hdoom_eq, hdoom, ↓reduceIte]
      · rw [hR0]; simp only [hepR, hdoom, ↓reduceIte]
  · by_cases hqep : qep < sR.1.g.epoch P + 1
    · refine closeBy_noop h (ans := none) ?_ ?_ ih
      · rw [hL0]; simp [epMgmt, hepP, hPs_next, hqep]
      · rw [hR0]; simp [epMgmt, hPs_next, hqep]
    · rcases h.epMgmt_advance hPs_next hqep r.isSome with ⟨hepL, hepR, hdoom_eq, _, _, _⟩
      cases hdoom : poP(tL, t).leakDoom sR.1.g (epStep sR.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) r.isSome)
      · unfold CloseByEng; rw [evalEng_query_bind, evalEngM_query_bind, evalEngL_query_bind, hL0, hR0]
        simp only [hepL, hepR, hdoom_eq, hdoom, Bool.false_eq_true, ↓reduceIte]
        exact closeBy_vSend_advance h hvalid hPs_next hqep
          (fun _ _ _ hepRm _ h_mid => h_mid.vSend_stay_transmit cka prng (hepRm ▸ hPs_next) m r sL.1.g sR.1.g) ih
      · refine closeBy_abort h (ans := none) ?_ ?_ ih
        · rw [hL0]; simp only [hepL, hdoom_eq, hdoom, ↓reduceIte]
        · rw [hR0]; simp only [hepR, hdoom, ↓reduceIte]

private theorem closeBy_challE (hvalid : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (q : ((Party × M × M × Option CCoins) →ₒ Option (Header T × E)).Domain)
    (k : (ASpec).Range (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr q))))) → OracleComp ASpec Bool)
    (h : AInv sL sR) (ih : ∀ u sL₁ sR₁, I15 sL₁ sR₁ → CBE (k u) sL₁ sR₁) :
    CBE (query (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr q))))) >>= k) sL sR := by
  rcases q with ⟨P, m₀, m₁, r⟩
  have hepP : sL.1.g.epoch P = sR.1.g.epoch P := congrFun h.epoch_eq P
  have hsafe_eq := h.safeCh_eq (2 + Δcka) P
  have hL0 := runEM_implE_challE oP hkPL (2 + Δcka) qep fs.maxSkip t poP(tL, t) P m₀ m₁ r sL h.abortL h.winL
  have hR0 := runEM_implE_challE oF hkFR (2 + Δcka) qep fs.maxSkip t poP(tL, t) P m₀ m₁ r sR h.abortR h.winR
  cases hPs_next : P.sendsIn (sR.1.g.epoch P + 1)
  · rcases h.epMgmt_stay hPs_next r.isSome with ⟨hPs, hepL, hepR, hdoom_eq⟩
    cases hcond : (!(sR.1.g.safeCh (2 + Δcka) P) || !((Config.priv (Msg := M) t).challAllowedIn (sR.1.g.epoch P)))
    · rcases Bool.or_eq_false_iff.mp hcond with ⟨hsafe, ht⟩
      simp only [Bool.not_eq_false'] at hsafe ht; simp only [Config.priv, beq_iff_eq] at ht
      cases hdoom : poP(tL, t).leakDoom sR.1.g sR.1.g
      · rcases h.vSend_stay_chall cka prng hPs ht hsafe m₀ m₁ r sL.1.g sR.1.g with ⟨c, sL', sR', hvL, hvR, hInv'⟩
        refine closeBy_of_det_step (ansL := some c) (ansR := some c) ?_ ?_ ih (Or.inr ⟨rfl, Or.inr hInv'⟩)
        · rw [hL0]; simpa only [h.bL, hepL, hsafe_eq, hepP, hcond, Bool.false_eq_true, ↓reduceIte, hdoom_eq, hdoom] using hvL
        · rw [hR0]; simpa only [h.bR, hepR, hcond, Bool.false_eq_true, ↓reduceIte, hdoom] using hvR
      · refine closeBy_abort h (ans := none) ?_ ?_ ih
        · rw [hL0]; simp only [hepL, hsafe_eq, hepP, hcond, Bool.false_eq_true, ↓reduceIte, hdoom_eq, hdoom]
        · rw [hR0]; simp only [hepR, hcond, Bool.false_eq_true, ↓reduceIte, hdoom]
    · refine closeBy_noop h (ans := none) ?_ ?_ ih
      · rw [hL0]; simp only [hepL, hsafe_eq, hepP, hcond, ↓reduceIte]
      · rw [hR0]; simp only [hepR, hcond, ↓reduceIte]
  · by_cases hqep : qep < sR.1.g.epoch P + 1
    · refine closeBy_noop h (ans := none) ?_ ?_ ih
      · rw [hL0]; simp [epMgmt, hepP, hPs_next, hqep]
      · rw [hR0]; simp [epMgmt, hPs_next, hqep]
    · rcases h.epMgmt_advance hPs_next hqep r.isSome with ⟨hepL, hepR, hdoom_eq, hsafe_s₁, hep_s₁L, hep_s₁R⟩
      set s₁_epL := epStep sL.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) r.isSome
      set s₁_epR := epStep sR.1.g (2 + Δcka) P (sR.1.g.epoch P + 1) r.isSome
      have hcond_eq :
          (!(s₁_epL.safeCh (2 + Δcka) P) || !((Config.priv (Msg := M) t).challAllowedIn (s₁_epL.epoch P))) =
          (!(s₁_epR.safeCh (2 + Δcka) P) || !((Config.priv (Msg := M) t).challAllowedIn (s₁_epR.epoch P))) := by
        rw [hsafe_s₁, hep_s₁L, hep_s₁R]
      rw [hepL] at hL0; rw [hepR] at hR0; dsimp only at hL0 hR0
      cases hcond : (!(s₁_epR.safeCh (2 + Δcka) P) || !((Config.priv (Msg := M) t).challAllowedIn (s₁_epR.epoch P)))
      · rcases Bool.or_eq_false_iff.mp hcond with ⟨hsafe₁, ht₁⟩
        simp only [Bool.not_eq_false'] at hsafe₁ ht₁; simp only [Config.priv, beq_iff_eq] at ht₁
        cases hdoom : poP(tL, t).leakDoom sR.1.g s₁_epR
        · unfold CloseByEng; rw [evalEng_query_bind, evalEngM_query_bind, evalEngL_query_bind, hL0, hR0]
          simp only [hcond_eq, hcond, hdoom_eq, hdoom, h.bL, h.bR, Bool.false_eq_true, ↓reduceIte]
          exact closeBy_vSend_advance h hvalid hPs_next hqep
            (fun _ _ _ hepRm htLRm h_mid =>
              h_mid.vSend_stay_chall cka prng (hepRm ▸ hPs_next) (hepRm.trans (hep_s₁R ▸ ht₁))
                (by simpa [safeCh, hepRm, htLRm, s₁_epR, hep_s₁R] using hsafe₁) m₀ m₁ r sL.1.g sR.1.g) ih
        · refine closeBy_abort h (ans := none) ?_ ?_ ih
          · rw [hL0]; simp only [hcond_eq, hcond, hdoom_eq, hdoom, Bool.false_eq_true, ↓reduceIte]
          · rw [hR0]; simp only [hcond, hdoom, Bool.false_eq_true, ↓reduceIte]
      · refine closeBy_noop h (ans := none) ?_ ?_ ih
        · rw [hL0]; simp only [hcond_eq, hcond, ↓reduceIte]
        · rw [hR0]; simp only [hcond, ↓reduceIte]

end SendCloseBy

/-! ### Adversary coupling and main proof -/

private theorem closeBy_evalEng [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
    [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (b : Bool)
    (hvalid : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (oa : OracleComp ASpec Bool) (sL : StL) (sR : StR)
    (hInv : Inv15 fs Δcka qep tL t b sL sR) :
    CloseByEng cka prng fs Δcka qep tL t b oa sL sR := by
  induction oa using OracleComp.inductionOn generalizing sL sR with
  | pure b' =>
    unfold CloseByEng; simp only [evalEng, evalEngM, simulateQ_pure, runEM_pure, pure_bind]
    refine closeBy_of_eq ?_
    rcases hInv with ⟨habL, habR, hwinFS, _⟩ | h
    · simp [fsPrivOut, privOutP, habL, habR, hwinFS]
    · simp [fsPrivOut, privOutP, h.abortL, h.abortR, h.winFS, canon_eq_of_leaks_eq _ _ _ h.leaks_eq]
  | query_bind i t_oa ih =>
    rcases i with n | q_sm
    · change CloseByEng cka prng fs Δcka qep tL t b (query (Sum.inl n) >>= t_oa) sL sR
      unfold CloseByEng; rw [evalEng_query_bind, evalEngM_query_bind, evalEngL_query_bind]
      have hcoin : ∀ {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS HS Γv Sv SSv RSv : Type}
          (oimpl : QueryImpl tspec (StateT OS ProbComp))
          (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) (s : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × OS),
          runEM oimpl (implE hk (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) (.inl n)) s =
            (·, s) <$> (query (spec := unifSpec) n : ProbComp _) := fun _ _ _ => by
        simp [runEM, implE, coinsE, outerFull, StateT.run_lift, map_eq_bind_pure_comp]
      rw [hcoin, hcoin, bind_map_left, bind_map_left, bind_map_left]
      exact closeBy_bind _ fun u => ih u sL sR hInv
    · rcases hInv with hAbort | hAct
      · rcases q_sm with ((((q | q) | q) | q) | q) <;>
          refine closeBy_of_det_step (ansL := none) (ansR := none) ?_ ?_ ih (Or.inr ⟨rfl, Or.inl hAbort⟩) <;>
          simp [runEM, implE, transmitE, challE, deliverE, injectE, corrE, hAbort.1, hAbort.2.1]
      · rcases q_sm with (((q_tr | q_ch) | ⟨P, c⟩) | ⟨P, c⟩) | q_corr
        · exact closeBy_transmitE hvalid q_tr t_oa hAct ih
        · exact closeBy_challE hvalid q_ch t_oa hAct ih
        · exact closeBy_deliverE P c t_oa hAct ih
        · exact closeBy_injectE P c t_oa hAct ih
        · exact closeBy_corrE q_corr t_oa hAct ih

theorem ActiveInv.init_mkParties {fs : FSS} {Δcka qep : ℕ}
    {tL : Option ℕ} {t : ℕ} {b : Bool} (γA γB : Γ) (σL : Option Sig) (kL : K)
    (σR : Sig) (kR : K) (ext : Bool) (pgL : EagSt) (hR : FSs) (k_fs : K)
    (hext_iff : ext = true ↔ t = 0) (hk_ne : t ≠ 0 → kL = kR)
    (hroot : σL = if unhealed(tL, 0, t) then none else some σR)
    (hhR_cache : hR.cache = fun _ => none)
    (hhR_fields : hR.ext = none ∧ hR.fsCount = 0 ∧ hR.fsSCorr = false ∧ hR.fsTrans = [])
    (ht0 : t = 0 → kL = k_fs)
    (hbefore : 0 < t →
      pgL.1.b = true ∧ pgL.1.corr = (tL.isSome && decide (0 < healEpoch tL)) ∧
      pgL.1.prng = false ∧ pgL.1.prf = false ∧ pgL.1.table = [] ∧ σR = pgL.1.σ ∧
      hR.table = [] ∧ hR.sessions = [] ∧ pgL.2 = .ready k_fs) :
    let pL := mkParties (T := T) γA γB σL (fs.initSender kL) (fs.initReceiver kL)
    let gL : CtxL := { st := fun P => match P with | .A => pL.1 | .B => pL.2, b := b }
    let pR := mkParties (T := T) γA γB σR (if ext then none else some (fs.initSender kR))
                (if ext then none else some (fs.initReceiver kR))
    let gR : CtxR := { st := fun P => match P with | .A => pR.1 | .B => pR.2, b := false }
    let osR : FSSt := FSAEAD.initState fs k_fs b
    ActiveInv fs Δcka qep tL t b ({ g := gL, h := {} }, pgL) ({ g := gR, h := hR }, osR) := by
  intro pL gL pR gR osR
  have hext_false : t ≠ 0 → ext = false := fun hne => by cases he : ext; rfl; exact absurd (hext_iff.mp he) hne
  exact
    { abortL := rfl, abortR := rfl, winL := rfl, winR := rfl, winFS := rfl,
      bL := rfl, bR := rfl, bFS := rfl, epoch_eq := rfl, idx_eq := rfl, tL_eq := rfl,
      chall_eq := rfl, comp_eq := rfl, maxAcc_eq := rfl, leaks_eq := rfl, corrs_eq := rfl, trans_eq := rfl,
      idL := fun P => by cases P <;> rfl, idR := fun P => by cases P <;> rfl,
      tcurL := fun P => by cases P <;> rfl, tcurR := fun P => by cases P <;> rfl,
      γ_eq := fun P => by cases P <;> rfl, Tcur_eq := fun P => by cases P <;> rfl,
      root_eq := fun P => by cases P <;> exact hroot
      vS_eq := fun P => by
        cases P
        · rfl
        · dsimp only [gL, gR, pL, pR, mkParties, curSS, osR, FSAEAD.initState]; rw [hhR_fields.1]
          rcases eq_or_ne t 0 with rfl | hne
          · simp [hext_iff.mpr rfl, ht0 rfl]
          · simp [hext_false hne, hk_ne hne]
      vR_eq := fun P t' => by
        cases P
        · dsimp only [gL, gR, pL, pR, mkParties, curRS, osR, FSAEAD.initState]; rw [hhR_fields.1]
          rcases eq_or_ne t' 0 with rfl | ht'
          · rcases eq_or_ne t 0 with rfl | hne
            · simp [hext_iff.mpr rfl, ht0 rfl]
            · simp [hext_false hne, hk_ne hne]
          · simp [ht']
        · rfl
      sender_epoch := rfl, receiver_epoch := Or.inl rfl, maxEp_le_qep := Nat.zero_le qep,
      tL_le_maxEp := fun _ h => (by nomatch h),
      vS_none := fun P hvS => by
        cases P; · nomatch hvS
        · dsimp only [gR, pR, mkParties] at hvS ⊢
          rcases eq_or_ne t 0 with rfl | hne; exact ⟨rfl, le_rfl⟩; rw [hext_false hne] at hvS; nomatch hvS
      vS_sending := fun P hPs => by
        cases P; · nomatch hPs
        · dsimp only [gR, pR, mkParties]
          exact ⟨fun ht => by simp [hext_iff.mpr ht.symm], fun hne => ⟨fs.initSender kR, by simp [hext_false hne.symm]⟩⟩
      vR_sender := by rcases eq_or_ne t 0 with rfl | hne; rfl; cases Party.senderOf t <;> simp [gR, pR, mkParties, hne]
      vR_receiver := by
        rcases eq_or_ne t 0 with rfl | hne
        · change (gR.st .A).vR 0 = some none; dsimp only [gR, pR, mkParties]; simp [hext_iff.mpr rfl]
        · cases Party.receiverOf t <;> simp [gR, pR, mkParties, show ¬(t ≤ 0) by omega, hne]
      vR_other := fun P t' x hne hv => by
        cases P; swap; nomatch hv
        dsimp only [gR, pR, mkParties] at hv
        rcases eq_or_ne t' 0 with rfl | ht'
        · simp only [↓reduceIte, hext_false hne.symm, Bool.false_eq_true, Option.some.injEq] at hv; subst hv; exact ⟨rfl, rfl, le_rfl⟩
        · simp only [ht', ↓reduceIte] at hv; nomatch hv
      cache_none := fun t' _ => ⟨rfl, congrFun hhR_cache t'⟩
      cache_other := fun _ _ => by simp [hhR_cache]
      cache_other_ext := fun _ _ _ _ _ _ hc => by rw [hhR_cache] at hc; nomatch hc
      cache_t_none := fun _ => rfl
      cache_t := fun _ _ _ _ hc => by rw [hhR_cache] at hc; nomatch hc
      trans_wf := fun _ h => (by nomatch h), chall_wf := fun _ h => (by nomatch h), comp_t := fun _ h => (by nomatch h),
      before_t := fun hlt => by
        rcases hbefore hlt with ⟨hb, hcorr, hprng, hprf, htabL, hσ, htabR, hsessR, hsl⟩
        exact ⟨hb, hcorr, hprng, hprf, htabL, (fun P _ => by cases P <;> exact hσ),
          (fun _ _ _ _ hc => by rw [hhR_cache] at hc; nomatch hc),
          htabR, hsessR, hhR_fields.2.2.2, hhR_fields.2.1, hhR_fields.2.2.1, hhR_fields.1, ⟨k_fs, hsl, rfl⟩⟩
      ext_some := fun hs => by rw [hhR_fields.1] at hs; nomatch hs
      ext_none := fun _ => ⟨rfl, hhR_fields.2.1, hhR_fields.2.2.1, fun _ => rfl, hhR_fields.2.2.2,
        rfl, rfl, fun _ h => (by cases h), fun _ h => (by cases h), ⟨fun h => (by cases h), fun _ h => (by cases h)⟩⟩ }

def initPRNGBody [DecidableEq I] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (mo : Mode) (kc : KC) :
    HM (PRFPRNG.spec Sig I K) PRNGs
      (Option (PartyState Γ T (Option Sig) SS RS × PartyState Γ T (Option Sig) SS RS)) := do
  match ← rootPRNG prng mo 0 lam none with
  | none => return none
  | some (σ, k) =>
    return some (mkParties (T := T) (cka.initA kc) (cka.initB kc) σ (fs.initSender k) (fs.initReceiver k))

@[expose] def initFSBody [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
    [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (mo : Mode) (j : ℕ) (kr : KR) (kc : KC) :
    HM (FSAEAD.spec SS RS (Header T) M E) FSs
      (Option (PartyState Γ T Sig (Option SS) (Option RS) × PartyState Γ T Sig (Option SS) (Option RS))) := do
  let (σ, k, sid) ← rootFS prng mo 0 lam (prng.init kr)
  let ext ← extOf j sid
  return some (mkParties (T := T) (cka.initA kc) (cka.initB kc) σ
    (if ext then none else some (fs.initSender k))
    (if ext then none else some (fs.initReceiver k)))

theorem runHM_initPRNG_eq [DecidableEq I] [SampleableType I] [SampleableType K] [SampleableType KC]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (mo : Mode) (hL : PRNGs) (pgL : EagSt) :
    runHM (eagerOracleImpl prng) (initPRNG cka prng fs lam mo) hL pgL =
      ($ᵗ KC : ProbComp KC) >>= fun kc =>
        runHM (eagerOracleImpl prng) (initPRNGBody cka prng fs lam mo kc) hL pgL := by
  simp [initPRNG, initPRNGBody, runHM, StateT.run_bind, simulateQ_bind,
    simulateQ_outerFull_sampleT, bind_map_left]
  refine bind_congr fun kc => bind_congr fun p => ?_; rcases p with ⟨⟨_ | ⟨σ, k⟩, _⟩, _⟩ <;> rfl

theorem runHM_initFS_eq [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
    [SampleableType I] [SampleableType K] [SampleableType KR] [SampleableType KC]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (mo : Mode) (j : ℕ) (hR : FSs) (osR : FSSt) :
    runHM (FSAEAD.oracleImpl fs) (initFS cka prng fs lam mo j) hR osR =
      ($ᵗ KR : ProbComp KR) >>= fun kr => ($ᵗ KC : ProbComp KC) >>= fun kc =>
        runHM (FSAEAD.oracleImpl fs) (initFSBody cka prng fs lam mo j kr kc) hR osR := by
  simp [initFS, initFSBody, runHM, StateT.run_bind, simulateQ_bind,
    simulateQ_outerFull_sampleT, bind_map_left]

section MainTheorems
variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I]
  [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]

theorem simulateQ_redPRNGPriv [SampleableType KC]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (t : ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) (os₀ : EagSt) :
    (simulateQ (outerFull (eagerOracleImpl prng)) (redPRNGPriv cka prng fs lam Δcka qep tL t A)).run' os₀ =
    (do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let r ← runHM (eagerOracleImpl prng) (initPRNG cka prng fs lam moP(tL, t)) ({} : PRNGs) os₀
      evalAfterInitL (eagerOracleImpl prng) hkP(cka, prng, fs, tL, t)
        (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) b A r) := by
  change Prod.fst <$> (simulateQ (outerFull (eagerOracleImpl prng)) _).run os₀ = _
  unfold redPRNGPriv runPRNG Mode.cfg Mode.policy
  simp only [engRun, simulateQ_bind, StateT.run_bind, bind_assoc,
    simulateQ_outerFull_sampleT, bind_map_left, map_bind, runHM, Bool.false_eq_true, ↓reduceIte]
  refine bind_congr fun b => bind_congr fun ⟨⟨vs, h⟩, os₁⟩ => ?_
  rcases vs with _ | ⟨vA, vB⟩
  · simp [evalAfterInitL, simulateQ_outerFull_sampleT]
  · simp only [evalAfterInitL, evalEng, runEM, simulateQ_bind, StateT.run_bind, bind_assoc,
      simulateQ_pure, StateT.run_pure, pure_bind, bind_map_left, simulateQ_outerFull_privOut]; rfl

theorem evalDist_game_redFSPriv [SampleableType KR] [SampleableType KC]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (t : ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[FSAEAD.game fs (redFSPriv cka prng fs lam Δcka qep tL t A)] =
    𝒟[do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let k ← ($ᵗ K : ProbComp K)
      let r ← runHM (FSAEAD.oracleImpl fs) (initFS cka prng fs lam moP(tL, t) 0)
        ({} : FSs) (FSAEAD.initState fs k b)
      evalAfterInitM fs hkF(cka, prng, fs, Δcka, tL, t)
        (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) b false A r] := by
  refine DEq.evalDist_eq ?_
  unfold FSAEAD.game redFSPriv runFS Mode.cfg Mode.policy
  refine DEq.bind_right _ fun b => DEq.bind_right _ fun k => ?_
  simp only [engRun, simulateQ_bind, StateT.run_bind, bind_assoc, runHM, outerFull, Bool.false_eq_true, ↓reduceIte]
  refine DEq.bind_right _ fun ⟨⟨vs, h⟩, st₁⟩ => ?_
  rcases vs with _ | ⟨vA, vB⟩
  · simp only [evalAfterInitM, simulateQ_pure, StateT.run_pure, pure_bind]
    exact DEq.of_evalDist_eq (evalDist_coin_or_win fs b st₁)
  · simp only [evalAfterInitM, evalEngM, runEM, outerFull, simulateQ_bind, StateT.run_bind,
      bind_assoc, simulateQ_pure, StateT.run_pure, pure_bind, bind_map_left]
    exact DEq.bind_right _ fun ⟨⟨b', es⟩, st₂⟩ => DEq.of_evalDist_eq (by
      by_cases hval : privValid (2 + Δcka) poP(tL, t) es = true
      · have hval' : (!es.abort && lastLeakGuessAdmissible (2 + Δcka) tL t && canon t es.g == tL) = true := hval
        simp only [hval, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind, fsPrivOut, privOutP, hval']
        cases st₂.win <;> simp
      · have hval' : ¬(!es.abort && lastLeakGuessAdmissible (2 + Δcka) tL t && canon t es.g == tL) = true := hval
        simp only [hval, fsPrivOut, privOutP, hval']; exact evalDist_coin_or_win fs b st₂)

theorem advantage_redFSPrivCoin [SampleableType KR] [SampleableType KC]
    (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (t : ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    FSAEAD.advantage fs (redFSPrivCoin cka prng fs lam Δcka qep tL t A) =
    𝒟[do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let k ← ($ᵗ K : ProbComp K)
      let r ← runHM (FSAEAD.oracleImpl fs) (initFS cka prng fs lam moP(tL, t) 0)
        ({} : FSs) (FSAEAD.initState fs k b)
      evalAfterInitCoin fs hkF(cka, prng, fs, Δcka, tL, t)
        (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) false A r] {true} := by
  unfold redFSPrivCoin runFS Mode.cfg Mode.policy
  rw [advantage_bind_sampleT_bool]; congr 1
  refine DEq.evalDist_eq (DEq.bind_right _ fun b => DEq.bind_right _ fun k => ?_)
  simp only [engRun, simulateQ_bind, StateT.run_bind, bind_assoc, runHM, outerFull, Bool.false_eq_true, ↓reduceIte]
  refine DEq.bind_right _ fun ⟨⟨vs, h⟩, st₁⟩ => ?_
  rcases vs with _ | ⟨vA, vB⟩
  · simp only [evalAfterInitCoin, simulateQ_pure, StateT.run_pure, pure_bind]; exact DEq.refl _
  · simp only [evalAfterInitCoin, evalEngL, runEM, outerFull, simulateQ_bind, StateT.run_bind,
      bind_assoc, simulateQ_pure, StateT.run_pure, pure_bind, bind_map_left]; exact DEq.refl _

theorem closeBy_init_after_keys (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (t : ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (hvalid : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (b : Bool) (k_fs : K) (kr : KR) (kc : KC) :
    let σ₀ := prng.init kr
    let sL₀ : EagSt := ({ σ := σ₀, b := true }, .ready k_fs)
    let sR₀ : FSSt := FSAEAD.initState fs k_fs b
    CloseBy
      (runHM (eagerOracleImpl prng) (initPRNGBody cka prng fs lam moP(tL, t) kc) ({} : PRNGs) sL₀ >>=
        evalAfterInitL (eagerOracleImpl prng) hkP(cka, prng, fs, tL, t)
          (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) b A)
      (runHM (FSAEAD.oracleImpl fs) (initFSBody cka prng fs lam moP(tL, t) 0 kr kc) ({} : FSs) sR₀ >>=
        evalAfterInitM fs hkF(cka, prng, fs, Δcka, tL, t)
          (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) b false A)
      (runHM (FSAEAD.oracleImpl fs) (initFSBody cka prng fs lam moP(tL, t) 0 kr kc) ({} : FSs) sR₀ >>=
        evalAfterInitCoin fs hkF(cka, prng, fs, Δcka, tL, t)
          (2 + Δcka) qep fs.maxSkip (Config.priv t) poP(tL, t) false A) := by
  intro σ₀ sL₀ sR₀
  have hheal0 : (tL.isSome && decide (0 = healEpoch tL)) = false := by cases tL <;> rfl
  let γA := cka.initA kc; let γB := cka.initB kc; let up := prng.up σ₀ lam
  have hinitL : runHM (eagerOracleImpl prng) (initPRNGBody cka prng fs lam moP(tL, t) kc) {} sL₀ =
      runHM (eagerOracleImpl prng) (rootPRNG prng moP(tL, t) 0 lam none) {} sL₀ >>= fun r =>
        match r.1.1 with
        | none => pure ((none, r.1.2), r.2)
        | some (σ, k) => pure ((some (mkParties (T := T) γA γB σ (fs.initSender k) (fs.initReceiver k)), r.1.2), r.2) := by
    simp only [initPRNGBody, runHM, StateT.run_bind, simulateQ_bind]
    congr 1; funext p; rcases p with ⟨⟨_ | ⟨σ, k⟩, _⟩, _⟩ <;> simp [γA, γB]
  have hinitR : runHM (FSAEAD.oracleImpl fs) (initFSBody cka prng fs lam moP(tL, t) 0 kr kc) {} sR₀ =
      runHM (FSAEAD.oracleImpl fs) (rootFSExt prng moP(tL, t) 0 lam σ₀) {} sR₀ >>= fun r =>
        pure ((some (mkParties (T := T) γA γB r.1.1.1
          (if r.1.1.2.2 then none else some (fs.initSender r.1.1.2.1))
          (if r.1.1.2.2 then none else some (fs.initReceiver r.1.1.2.1))), r.1.2), r.2) := by
    simp [initFSBody, rootFSExt, runHM, StateT.run_bind, simulateQ_bind, γA, γB, σ₀]
  rw [hinitL, hinitR]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [runHM_rootP_eq_noheal hheal0 rfl rfl rfl rfl, runHM_rootF_eq_noheal hheal0 rfl rfl]
    simp only [pure_bind, bind_assoc]; refine closeBy_bind_right_const fun k => ?_
    simp only [evalAfterInitL, evalAfterInitM, evalAfterInitCoin]
    exact closeBy_evalEng cka prng fs Δcka qep tL 0 b hvalid A _ _
      (Or.inr (ActiveInv.init_mkParties γA γB (some up.1) k_fs up.1 k true _ _ k_fs
        (by simp) (fun hne => absurd rfl hne) (by simp) rfl ⟨rfl, rfl, rfl, rfl⟩ (fun _ => rfl) (fun hlt => by omega)))
  · have hng : ¬(t < 0) := by omega
    have hne : 0 ≠ t := by omega
    set corr := tL.isSome && decide (0 < healEpoch tL)
    rw [runHM_rootP_lt_noheal corr hng hne hheal0 rfl (fun _ => rfl) rfl, runHM_rootF_ne (Or.inr ⟨hne, hheal0⟩)]
    simp only [pure_bind, evalAfterInitL, evalAfterInitM, evalAfterInitCoin]
    exact closeBy_evalEng cka prng fs Δcka qep tL t b hvalid A _ _
      (Or.inr (ActiveInv.init_mkParties γA γB _ up.2 up.1 up.2 false _ {} k_fs
        (by simp [hne.symm]) (fun _ => rfl) (by cases hc : corr <;> simp [ht, hc, corr, up])
        rfl ⟨rfl, rfl, rfl, rfl⟩ (fun ht0 => absurd ht0 hne.symm) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))

end MainTheorems

theorem evalDist_swap_three [SampleableType K] [SampleableType KR]
    (f : KR → K → Bool → ProbComp Bool) :
    𝒟[do let kr ← $ᵗ KR; let k_fs ← $ᵗ K; let b ← $ᵗ Bool; f kr k_fs b] =
    𝒟[do let b ← $ᵗ Bool; let k_fs ← $ᵗ K; let kr ← $ᵗ KR; f kr k_fs b] := by
  refine DEq.evalDist_eq ((DEq.bind_right ($ᵗ KR) fun kr => DEq.swap ($ᵗ K) ($ᵗ Bool) (f kr)).trans
    ((DEq.swap ($ᵗ KR) ($ᵗ Bool) fun kr b => ($ᵗ K : ProbComp K) >>= fun k_fs => f kr k_fs b).trans
      (DEq.bind_right ($ᵗ Bool) fun b => DEq.swap ($ᵗ KR) ($ᵗ K) fun kr k_fs => f kr k_fs b)))

end Invariant

end CryptoGames.SM.Construction.PrivL15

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
# Proof of Lemma 13

**Checked by Lean.** Proves `PrivL13.privGame_dEq_redCKAPriv` (ACD19 §5.3.3, Lemma 13): `privGame`
for the Fig. 8 SM scheme is distributionally equal to the real world (`b = false`) of `redCKAPriv`
in the CKA game.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec ENNReal MeasureTheory CryptoGames.Lazy
open CryptoGames.SM.Engine
open Function (update update_self update_of_ne)
namespace CryptoGames.SM.Construction.PrivL13

open SM.GameState (accept delete record leak epMgmt afterCorr safeCh inTransit safeInj corrAllowed)
open SM (healedBy maxOpt ltOpt canon lastLeakGuessAdmissible)
open StateT (run_pure run_bind run_get run_set run_modify run_lift run_liftM run_monadLift)

/-! ### Public helpers & `DEq` utilities -/

local notation "uB" => ($ᵗ Bool : ProbComp Bool)

private theorem mem_pure_eq {α : Type} {a b : α} (h : a ∈ support (pure b : ProbComp α)) : a = b := by
  simpa using h

private theorem DEq.bind_right_supp {α β : Type} (x : ProbComp α) {f g : α → ProbComp β}
    (h : ∀ a ∈ support x, DEq (f a) (g a)) : DEq (x >>= f) (x >>= g) := fun F => by
  simp only [bind_assoc]; exact evalDist_bind_congr_of_support x _ _ fun a ha => h a ha F

private theorem deq_uniformBool_cond (c x : Bool) :
    DEq (uB >>= fun b => if c then pure (b == x) else uB)
      uB := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact DEq.bind_const _ _
  · simp only [↓reduceIte]
    have hdist : 𝒟[uB >>= fun b => pure (b == x)] = 𝒟[uB] := by
      cases x
      · conv_rhs => rw [← bind_pure uB]
        ext s hs
        rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete,
          Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
          Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
          lintegral_fintype, lintegral_fintype, Fintype.sum_bool, Fintype.sum_bool]
        simp [add_comm]
      · simp
    exact fun F => by rw [evalDist_bind_of_discrete, hdist, ← evalDist_bind_of_discrete]

public theorem boolBias_uniformBool : 𝒟[uB].boolBias = 0 := by
  rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure]; simp

public theorem list_le_max?_of_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    ∃ m, l.max? = some m ∧ a ≤ m := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    rcases xs with _ | ⟨y, ys⟩
    · simp only [List.not_mem_nil, or_false] at ha; subst ha; exact ⟨a, rfl, le_rfl⟩
    · rcases ha with rfl | ha
      · exact ⟨max a (ys.foldl max y), by rw [List.max?_cons]; rfl, Nat.le_max_left a _⟩
      · obtain ⟨m, hm, ham⟩ := ih ha
        exact ⟨max x m, by rw [List.max?_cons, hm]; rfl, le_trans ham (Nat.le_max_right x m)⟩

private theorem party_other_of_ne {P Q : Party} (h : Q ≠ P) : Q = P.other := by
  cases P <;> cases Q <;> first | rfl | contradiction

private theorem party_other_ne (P : Party) : P.other ≠ P := by cases P <;> decide

private theorem sendsIn_succ_eq_not (P : Party) (n : ℕ) : P.sendsIn (n + 1) = !P.sendsIn n := by
  rw [Bool.eq_iff_iff]; cases P <;> simp [Party.sendsIn] <;> omega

private theorem sendsIn_other_eq_not (P : Party) (n : ℕ) : P.other.sendsIn n = !P.sendsIn n := by
  rw [Bool.eq_iff_iff]; cases P <;> simp [Party.other, Party.sendsIn]

private theorem sendsIn_iff_eq_senderOf (P : Party) (n : ℕ) :
    P.sendsIn n = true ↔ P = Party.senderOf n := by
  cases P <;> simp [Party.sendsIn, Party.senderOf]

private theorem epMgmt_sendsIn_epoch {St Msg C : Type} {s s₁ : SM.GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool} (h : s.epMgmt Δ qep P bad = some s₁) :
    P.sendsIn (s₁.epoch P) = true ∧ P = Party.senderOf (s₁.epoch P) := by
  have hs : P.sendsIn (s₁.epoch P) = true := by
    unfold epMgmt at h
    split at h <;> split at h
    · cases h
    · injection h with h; subst h; split <;> simp [leak, *]
    · cases h
    · injection h with h; subst h
      rename_i h1 _; have hnot := sendsIn_succ_eq_not P (s.epoch P)
      revert h1 hnot; cases P.sendsIn (s.epoch P) <;> simp
  exact ⟨hs, (sendsIn_iff_eq_senderOf P (s₁.epoch P)).mp hs⟩

/-! ### Two-way doom lemmas -/

section TwoWayDoom

variable {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType Coins]

local notation "GS" => SM.GameState St Msg C

private def privEnd (Δ : ℕ) (tL : Option ℕ) (t : ℕ) (b : Bool) (res : Bool × GS) : ProbComp Bool :=
  if lastLeakGuessAdmissible Δ tL t && canon t res.2 == tL then pure (b == res.1) else uB

private abbrev implP (sm : SMScheme Key St Msg Coins C) (Δ qep t : ℕ) :
    QueryImpl (unifSpec + SM.spec St Msg Coins C) (StateT GS ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT GS ProbComp) + SM.oracleImpl sm Δ qep (SM.Config.priv t)

private def gsWithB (s : GS) (b : Bool) : GS := { s with b := b }

private theorem epMgmt_gsWithB (s : GS) (Δ qep : ℕ) (P : Party) (bad b : Bool) :
    (gsWithB s b).epMgmt Δ qep P bad = Option.map (fun s₁ => gsWithB s₁ b) (s.epMgmt Δ qep P bad) := by
  unfold epMgmt gsWithB safeCh leak; dsimp only
  split <;> [split <;> [rfl; split <;> rfl]; split <;> rfl]

private def DoomD1 (tL : Option ℕ) (t : ℕ) (s : GS) : Prop :=
  ∃ l ∈ s.leaks, ltOpt tL l = true ∧ l < t

private def DoomD2 (Δ t : ℕ) (s : GS) : Prop := healedBy s.tL Δ t = false

private def DoomD3 (l : ℕ) (s : GS) : Prop :=
  l ∉ s.leaks ∧ l < max (s.epoch .A) (s.epoch .B) ∧ l ≤ s.epoch .A ∧ l ≤ s.epoch .B

private theorem le_maxOpt_right (tL : Option ℕ) (x : ℕ) : x ≤ maxOpt tL x := by
  cases tL with | none => exact le_rfl | some l => exact Nat.le_max_right l x

private theorem healedBy_leak_false {s : GS} {Δ t l : ℕ}
    (h : healedBy s.tL Δ t = false) : healedBy (s.leak l).tL Δ t = false := by
  unfold leak
  cases htL : s.tL with
  | none => simp [healedBy, htL] at h
  | some l₀ => simp only [healedBy, htL, decide_eq_false_iff_not] at h ⊢; simp only [maxOpt]; omega

private theorem healedBy_epMgmt_false {s s₁ : GS} {Δ qep t : ℕ} {P : Party} {bad : Bool}
    (h : healedBy s.tL Δ t = false) (hep : s.epMgmt Δ qep P bad = some s₁) :
    healedBy s₁.tL Δ t = false := by
  unfold epMgmt at hep
  split at hep <;> split at hep
  · contradiction
  · injection hep with hep; subst hep; split <;> [exact healedBy_leak_false h; exact h]
  · contradiction
  · injection hep with hep; subst hep; exact h

private theorem canon_ne_of_doomD1 {tL : Option ℕ} {t : ℕ} {s : GS}
    (hd : DoomD1 tL t s) : (canon t s == tL) = false := by
  rcases hd with ⟨l, hl_mem, hlt, hlt_t⟩
  have hmem : l ∈ s.leaks.filter (· < t) := List.mem_filter.mpr ⟨hl_mem, decide_eq_true hlt_t⟩
  obtain ⟨m, hmax, hlm⟩ := list_le_max?_of_mem hmem
  unfold canon; rw [hmax]
  cases tL with
  | none => rfl
  | some l₀ =>
    simp only [ltOpt, decide_eq_true_eq] at hlt
    rw [beq_eq_false_iff_ne]; intro heq; injection heq with heq; omega

private theorem canon_ne_of_doomD3 {l t : ℕ} {s : GS}
    (hd : DoomD3 l s) : (canon t s == some l) = false := by
  rw [beq_eq_false_iff_ne]; intro heq
  exact hd.1 (List.mem_filter.mp (List.max?_mem heq)).1

private theorem doomD1_epMgmt {tL : Option ℕ} {t Δ qep : ℕ} {P : Party} {bad : Bool}
    {s s₁ : GS} (hd : DoomD1 tL t s)
    (hep : s.epMgmt Δ qep P bad = some s₁) : DoomD1 tL t s₁ := by
  rcases hd with ⟨l, hl, h1, h2⟩; unfold epMgmt at hep
  split at hep <;> split at hep
  · contradiction
  · injection hep with hep; subst hep; split
    · exact ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩
    · exact ⟨l, hl, h1, h2⟩
  · contradiction
  · injection hep with hep; subst hep; exact ⟨l, hl, h1, h2⟩

private theorem doomD3_epMgmt {l Δ qep : ℕ} {P : Party} {bad : Bool}
    {s s₁ : GS} (hd : DoomD3 l s)
    (hep : s.epMgmt Δ qep P bad = some s₁) : DoomD3 l s₁ := by
  rcases hd with ⟨hnot, hmax, hA, hB⟩; unfold epMgmt at hep
  split at hep <;> split at hep
  · contradiction
  · injection hep with hep; subst hep
    refine ⟨?_, ?_, ?_, ?_⟩
    · split
      · simp only [leak, List.mem_cons, not_or]
        have hle := le_maxOpt_right s.tL (s.epoch P + 1); exact ⟨by cases P <;> omega, hnot⟩
      · exact hnot
    · split <;> (cases P <;> simp [leak, update] <;> omega)
    · split <;> (cases P <;> simp [leak, update] <;> omega)
    · split <;> (cases P <;> simp [leak, update] <;> omega)
  · contradiction
  · injection hep with hep; subst hep; exact ⟨hnot, hmax, hA, hB⟩

private theorem doomD3_accept {l : ℕ} {P : Party} {st' : St} {pos : SM.Pos}
    {s : GS} (hd : DoomD3 l s) : DoomD3 l (s.accept P st' pos) := by
  rcases hd with ⟨hnot, hmax, hA, hB⟩
  refine ⟨hnot, ?_, ?_, ?_⟩ <;> (cases P <;> simp [accept, delete, update] <;> omega)

private theorem doomD3_afterCorr {l : ℕ} {P : Party} {s : GS}
    (hd : DoomD3 l s) : DoomD3 l (s.afterCorr P) := by
  rcases hd with ⟨hnot, hmax, hA, hB⟩
  have hle := le_maxOpt_right s.tL (max (s.epoch .A) (s.epoch .B))
  exact ⟨by simp only [afterCorr, leak, List.mem_cons, not_or]; exact ⟨by omega, hnot⟩,
    hmax, hA, hB⟩

private theorem doom_oracleImpl_gen (sm : SMScheme Key St Msg Coins C) (Δ qep t : ℕ)
    (P : GS → Prop)
    (hEp : ∀ {s s₁ : GS} {Q : Party} {bad : Bool}, P s → s.epMgmt Δ qep Q bad = some s₁ → P s₁)
    (hRec : ∀ {s : GS} {Q : Party} {st' : St} {r : SM.Record Msg C} {ic : Bool}, P s → P (s.record Δ Q st' r ic))
    (hAcc : ∀ {s : GS} {Q : Party} {st' : St} {pos : SM.Pos}, P s → P (s.accept Q st' pos))
    (hWin : ∀ {s : GS}, P s → P { s with win := true })
    (hCorr : ∀ {s : GS} {Q : Party}, P s → P (s.afterCorr Q))
    (q : (unifSpec + SM.spec St Msg Coins C).Domain) {s : GS} (hd : P s) :
    ∀ z ∈ support ((implP sm Δ qep t q).run s), P z.2 := by
  intro z hz
  rcases q with n | ((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | Q)
  · change z ∈ support ((fun u => (u, s)) <$> ($ᵗ (Fin (n + 1)) : ProbComp (Fin (n + 1)))) at hz
    simp only [support_map, Set.mem_image] at hz; rcases hz with ⟨_, _, rfl⟩; exact hd
  · change z ∈ support ((SM.transmitImpl sm Δ qep (Q, m, r)).run s) at hz
    simp only [SM.transmitImpl, run_bind, run_get, pure_bind] at hz
    split at hz
    · rw [mem_pure_eq hz]; exact hd
    · simp only [run_bind, run_liftM, bind_assoc, pure_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨coins, bad⟩, _, hz⟩
      split at hz
      · rw [mem_pure_eq hz]; exact hd
      · rename_i s₁ hep; simp only [run_bind, run_set, pure_bind] at hz; rw [mem_pure_eq hz]; exact hRec (hEp hd hep)
  · change z ∈ support ((SM.challImpl sm Δ qep (SM.Config.priv t) (Q, m₀, m₁, r)).run s) at hz
    simp only [SM.challImpl, run_bind, run_get, pure_bind] at hz
    split at hz
    · rw [mem_pure_eq hz]; exact hd
    · simp only [run_bind, run_liftM, bind_assoc, pure_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨coins, bad⟩, _, hz⟩
      split at hz
      · rw [mem_pure_eq hz]; exact hd
      · rename_i s₁ hep; split at hz
        · rw [mem_pure_eq hz]; exact hd
        · simp only [run_bind, run_set, pure_bind] at hz; rw [mem_pure_eq hz]; exact hRec (hEp hd hep)
  · change z ∈ support ((SM.deliverImpl sm (SM.Config.priv t) (Q, c)).run s) at hz
    simp only [SM.deliverImpl, run_bind, run_get, pure_bind] at hz
    split at hz
    · rw [mem_pure_eq hz]; exact hd
    · split at hz
      · rw [mem_pure_eq hz]; exact hd
      · split at hz <;> split at hz <;> (try simp only [run_bind, run_set, pure_bind] at hz) <;> rw [mem_pure_eq hz]
        · exact hWin hd
        · exact hd
        · exact hWin (hAcc hd)
        · exact hAcc hd
  · change z ∈ support ((SM.injectImpl sm Δ qep (SM.Config.priv t) (Q, c)).run s) at hz
    simp only [SM.injectImpl, run_bind, run_get, pure_bind] at hz
    split at hz
    · rw [mem_pure_eq hz]; exact hd
    · split at hz
      · rw [mem_pure_eq hz]; exact hd
      · split at hz
        · rw [mem_pure_eq hz]; exact hd
        · split at hz
          · simp only [run_bind, run_set, pure_bind] at hz; rw [mem_pure_eq hz]; exact hAcc hd
          · split at hz <;> (try simp only [run_bind, run_set, pure_bind] at hz) <;> rw [mem_pure_eq hz]
            · exact hWin hd
            · exact hd
  · change z ∈ support ((SM.corrImpl Q).run s) at hz
    simp only [SM.corrImpl, run_bind, run_get, pure_bind] at hz
    split at hz
    · rw [mem_pure_eq hz]; exact hd
    · simp only [run_bind, run_set, pure_bind] at hz; rw [mem_pure_eq hz]; exact hCorr hd

private theorem doom_simulateQ_gen (sm : SMScheme Key St Msg Coins C) (Δ qep t : ℕ)
    (P : GS → Prop)
    (hStep : ∀ q {s}, P s → ∀ z ∈ support ((implP sm Δ qep t q).run s), P z.2)
    {α : Type} (oa : SM.AdversaryComp St Msg Coins C α) :
    ∀ {s : GS}, P s →
      ∀ z ∈ support ((simulateQ (implP sm Δ qep t) oa).run s), P z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hd z hz
    simp only [simulateQ_pure, run_pure, support_pure, Set.mem_singleton_iff] at hz; rw [hz]; exact hd
  | query_bind q mx ih =>
    intro s hd z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, run_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨⟨u, s'⟩, hu, hz⟩; exact ih u (hStep q hd ⟨u, s'⟩ hu) z hz

private theorem deq_privEnd_of_doom (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (b : Bool) (P : GS → Prop)
    (hStep : ∀ q {s}, P s → ∀ z ∈ support ((implP sm Δ qep t q).run s), P z.2)
    (hEnd : ∀ {s}, P s → (canon t s == tL) = false)
    (oa : SM.Adversary St Msg Coins C) {s : GS} (hd : P s) :
    DEq ((simulateQ (implP sm Δ qep t) oa).run s >>= privEnd Δ tL t b) uB := by
  refine (DEq.bind_right_supp _ (g := fun _ => uB) fun z hz => ?_).trans (DEq.bind_const _ _)
  simp only [privEnd, hEnd (doom_simulateQ_gen sm Δ qep t P hStep oa hd z hz), Bool.and_false]
  exact DEq.refl _

private theorem implP_gsWithB (sm : SMScheme Key St Msg Coins C) (Δ qep t : ℕ)
    (q : (unifSpec + SM.spec St Msg Coins C).Domain) (s : GS) (b : Bool)
    (hch : ∀ P m₀ m₁ r, q = .inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))) → DoomD2 Δ t s) :
    (implP sm Δ qep t q).run (gsWithB s b) =
      Prod.map id (fun s' => gsWithB s' b) <$> (implP sm Δ qep t q).run s := by
  rcases q with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · change ((fun u => (u, gsWithB s b)) <$> ($ᵗ (Fin (n + 1)) : ProbComp (Fin (n + 1)))) =
      Prod.map id (fun s' => gsWithB s' b) <$> ((fun u => (u, s)) <$> ($ᵗ (Fin (n + 1)) : ProbComp (Fin (n + 1))))
    simp only [Functor.map_map]; rfl
  · change (SM.transmitImpl sm Δ qep (P, m, r)).run (gsWithB s b) =
      Prod.map id (fun s' => gsWithB s' b) <$> (SM.transmitImpl sm Δ qep (P, m, r)).run s
    simp only [SM.transmitImpl, run_bind, run_get, pure_bind]
    have hw : (gsWithB s b).win = s.win := rfl; rw [hw]
    split
    · simp [run_pure]
    · simp only [run_bind, run_liftM, bind_assoc, pure_bind, map_bind]
      refine bind_congr fun ⟨coins, bad⟩ => ?_; rw [epMgmt_gsWithB]
      cases s.epMgmt Δ qep P bad <;>
        simp only [Option.map, run_pure, run_bind, run_set, pure_bind, map_pure] <;> rfl
  · have hd := hch P m₀ m₁ r rfl
    change (SM.challImpl sm Δ qep (SM.Config.priv t) (P, m₀, m₁, r)).run (gsWithB s b) =
      Prod.map id (fun s' => gsWithB s' b) <$> (SM.challImpl sm Δ qep (SM.Config.priv t) (P, m₀, m₁, r)).run s
    simp only [SM.challImpl, run_bind, run_get, pure_bind]
    have hw : (gsWithB s b).win = s.win := rfl; rw [hw]
    split
    · simp [run_pure]
    · simp only [run_bind, run_liftM, bind_assoc, pure_bind, map_bind]
      refine bind_congr fun ⟨coins, bad⟩ => ?_; rw [epMgmt_gsWithB]
      cases hep : s.epMgmt Δ qep P bad with
      | none => simp [run_pure]
      | some s₁ =>
        have hne : (!(s₁.safeCh Δ P) || !((SM.Config.priv (Msg := Msg) t).challAllowedIn (s₁.epoch P))) = true := by
          have hd₁ := healedBy_epMgmt_false hd hep
          simp only [safeCh, SM.Config.priv, Bool.or_eq_true, Bool.not_eq_true']
          by_cases heq : s₁.epoch P = t
          · left; rw [heq]; exact hd₁
          · right; exact beq_eq_false_iff_ne.mpr heq
        have hne' : (!((gsWithB s₁ b).safeCh Δ P) ||
            !((SM.Config.priv (Msg := Msg) t).challAllowedIn ((gsWithB s₁ b).epoch P))) = true := hne
        simp only [Option.map_some, hne, hne', ↓reduceIte, run_pure, map_pure, Prod.map_apply, id_eq]
  · change (SM.deliverImpl sm (SM.Config.priv t) (P, c)).run (gsWithB s b) =
      Prod.map id (fun s' => gsWithB s' b) <$> (SM.deliverImpl sm (SM.Config.priv t) (P, c)).run s
    simp only [SM.deliverImpl, run_bind, run_get, pure_bind]
    have hwin : (gsWithB s b).win = s.win := rfl
    have hin : (gsWithB s b).inTransit P.other c = s.inTransit P.other c := rfl
    have hst : (gsWithB s b).st = s.st := rfl; have hch' : (gsWithB s b).chall = s.chall := rfl
    rw [hwin, hin, hst, hch']
    split
    · simp [run_pure]
    · cases s.inTransit P.other c with
      | none => simp [run_pure]
      | some r =>
        dsimp only; cases sm.receive (s.st P) c with
        | none => simp [SM.Config.priv, run_pure]
        | some x => rcases x with ⟨st', t', i', m'⟩; simp [SM.Config.priv, run_set, gsWithB, accept, delete]
  · change (SM.injectImpl sm Δ qep (SM.Config.priv t) (P, c)).run (gsWithB s b) =
      Prod.map id (fun s' => gsWithB s' b) <$> (SM.injectImpl sm Δ qep (SM.Config.priv t) (P, c)).run s
    simp only [SM.injectImpl, run_bind, run_get, pure_bind]
    have hcond : ((gsWithB s b).win || ((gsWithB s b).inTransit P.other c).isSome || !((gsWithB s b).safeInj Δ)) =
        (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ)) := rfl
    have hst : (gsWithB s b).st = s.st := rfl; rw [hcond, hst]
    split
    · simp [run_pure]
    · cases sm.receive (s.st P) c with
      | none => simp [run_pure]
      | some x =>
        rcases x with ⟨st', t', i', m'⟩; dsimp only; split
        · simp [run_pure]
        · have htriv : (gsWithB s b).trivial Δ ⟨P.other, t', i'⟩ = s.trivial Δ ⟨P.other, t', i'⟩ := rfl
          rw [htriv]; split
          · simp [run_set, gsWithB, accept, delete]
          · simp [SM.Config.priv, run_pure]
  · change (SM.corrImpl P).run (gsWithB s b) =
      Prod.map id (fun s' => gsWithB s' b) <$> (SM.corrImpl P).run s
    simp only [SM.corrImpl, run_bind, run_get, pure_bind]
    have hcond : ((gsWithB s b).win || !((gsWithB s b).corrAllowed P)) = (s.win || !(s.corrAllowed P)) := rfl
    have hst : (gsWithB s b).st = s.st := rfl; rw [hcond, hst]
    split
    · simp [run_pure]
    · simp [run_set, gsWithB, afterCorr, leak]

private theorem deq_privEnd_of_doomD2 (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (oa : SM.Adversary St Msg Coins C) {s : GS} (hd : DoomD2 Δ t s) :
    DEq (uB >>= fun b =>
          (simulateQ (implP sm Δ qep t) oa).run (gsWithB s b) >>= privEnd Δ tL t b)
        uB := by
  have hd2_step : ∀ q {s0 : GS}, DoomD2 Δ t s0 →
      ∀ z ∈ support ((implP sm Δ qep t q).run s0), DoomD2 Δ t z.2 :=
    fun q _ h => doom_oracleImpl_gen sm Δ qep t (DoomD2 Δ t) healedBy_epMgmt_false id id id healedBy_leak_false q h
  have hsim : ∀ b (c : SM.AdversaryComp St Msg Coins C Bool) {s0 : GS}, DoomD2 Δ t s0 →
      (simulateQ (implP sm Δ qep t) c).run (gsWithB s0 b) =
        Prod.map id (fun s' => gsWithB s' b) <$> (simulateQ (implP sm Δ qep t) c).run s0 := by
    intro b c; induction c using OracleComp.inductionOn with
    | pure a => intro s0 _; simp [run_pure]
    | query_bind q mx ih =>
      intro s0 hd0
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, run_bind, implP_gsWithB sm Δ qep t q s0 b (fun _ _ _ _ _ => hd0), map_bind, bind_map_left]
      exact bind_congr_of_forall_mem_support _ fun z hz => ih z.1 (hd2_step q hd0 z hz)
  have hrew : ∀ b, (simulateQ (implP sm Δ qep t) oa).run (gsWithB s b) >>= privEnd Δ tL t b =
      (simulateQ (implP sm Δ qep t) oa).run s >>= fun z => privEnd Δ tL t b z := fun b => by
    rw [hsim b oa hd, bind_map_left]; exact bind_congr fun z => rfl
  simp_rw [hrew]
  refine (DEq.swap uB ((simulateQ (implP sm Δ qep t) oa).run s) (fun b z => privEnd Δ tL t b z)).trans ?_
  refine (DEq.bind_right ((simulateQ (implP sm Δ qep t) oa).run s) (g := fun _ => uB) fun z => by
    unfold privEnd
    exact deq_uniformBool_cond (lastLeakGuessAdmissible Δ tL t && canon t z.2 == tL) z.1).trans
      (DEq.bind_const ((simulateQ (implP sm Δ qep t) oa).run s) uB)

end TwoWayDoom

/-! ### `redCKAPriv` simulation and invariant -/

section RedCKASim

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]

variable {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
  {fs : FSAEADScheme K SS RS (Header T) M E} {lam : I} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}

local notation "VP" => PartyState (Option Γ) T Sig SS RS
local notation "RP" => PartyState Γ T Sig SS RS
local notation "ES" => EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)
local notation "JS" => EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I) × CKA.GameState Γ T
local notation "EMc" => EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAState T I)
local notation "CHMc" => HM (CKA.spec Γ CCoins T I) (CKAState T I)
local notation "SMS" => unifSpec + SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "Δ2" => 2 + Δcka
local notation "pCfg" => SM.Config.priv t
local notation "CG" => CKA.GameState Γ T
local notation "GS_VP" => SM.GameState VP M (Header T × E)
local notation "GS_RP" => SM.GameState RP M (Header T × E)

private abbrev moP (tL : Option ℕ) (t : ℕ) : Mode := ⟨false, tL, t⟩
private abbrev polP (tL : Option ℕ) (t : ℕ) : Policy := ⟨false, tL, t⟩

private abbrev implC (tH : ℕ) :
    QueryImpl (unifSpec + CKA.spec Γ CCoins T I) (StateT (CG) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CG) ProbComp) +
    CKA.oracleImpl cka Δcka tH

private abbrev implEc : QueryImpl SMS EMc :=
  implE (hooksCKA cka prng fs Δcka (moP tL t)) Δ2 qep fs.maxSkip pCfg (polP tL t)

private abbrev implPs := implP (scheme cka prng fs lam) Δ2 qep t

private def Y {α : Type} (y : EMc α) (σ : JS) : ProbComp (α × JS) :=
  (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ (implC (cka := cka) (Δcka := Δcka) (healEpoch tL)) (y.run σ.1)).run σ.2

private def ckaEnd (b : Bool) (r : Bool × JS) : ProbComp Bool :=
  if !r.2.1.abort && lastLeakGuessAdmissible Δ2 tL t && canon t r.2.1.g == tL then
    pure (b == r.1)
  else uB

local notation "Hk" => hooksCKA cka prng fs Δcka (moP tL t)
local notation "Yc" => Y (cka := cka) (Δcka := Δcka) (tL := tL)
local notation "iEc" => implEc (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (qep := qep) (tL := tL) (t := t)
local notation "iPs" => implPs (cka := cka) (prng := prng) (fs := fs) (lam := lam) (Δcka := Δcka) (qep := qep) (t := t)
local notation "iC" => implC (cka := cka) (Δcka := Δcka) (healEpoch tL)
local notation "cEnd" => ckaEnd (Δcka := Δcka) (tL := tL) (t := t)

private theorem Y_pure {α : Type} (a : α) (σ : JS) : Yc (pure a) σ = pure (a, σ) := by
  simp [Y, run_pure]

private theorem Y_bind {α β : Type} (y : EMc α) (f : α → EMc β) (σ : JS) :
    Yc (y >>= f) σ = Yc y σ >>= fun r => Yc (f r.1) r.2 := by
  simp [Y, run_bind, simulateQ_bind, map_bind, bind_map_left]

private theorem Y_get (σ : JS) : Yc get σ = pure (σ.1, σ) := by simp [Y, run_get]

private theorem Y_modify (f : ES → ES) (σ : JS) : Yc (modify f) σ = pure ((), (f σ.1, σ.2)) := by
  simp [Y, run_modify]

private theorem Y_abortE (σ : JS) : Yc abortE σ = pure ((), ({ σ.1 with abort := true }, σ.2)) := by
  simp [abortE, Y_modify]

private theorem liftH_run {α : Type} (x : CHMc α) (es : ES) :
    (liftH x : EMc α).run es = (do let (a, h') ← x.run es.h; pure (a, { es with h := h' })) := rfl

private theorem Y_liftH_pure {α : Type} (a : α) (σ : JS) : Yc (liftH (pure a)) σ = pure (a, σ) := by
  simp [Y, liftH_run, run_pure]

private theorem Y_liftH_bind {α β : Type} (x : CHMc α) (f : α → CHMc β) (σ : JS) :
    Yc (liftH (x >>= f)) σ = Yc (liftH x) σ >>= fun r => Yc (liftH (f r.1)) r.2 := by
  have h : (liftH (x >>= f) : EMc β) = liftH x >>= fun a => liftH (f a) := by
    funext es; change (liftH (x >>= f) : EMc β).run es = (liftH x >>= fun a => liftH (f a) : EMc β).run es
    simp only [liftH_run, run_bind, bind_assoc, pure_bind]
  rw [h, Y_bind]

private theorem Y_liftH_get (σ : JS) : Yc (liftH get) σ = pure (σ.1.h, σ) := by
  simp [Y, liftH_run, run_get]

private theorem Y_cacheC (ep : ℕ) (x : T × I) (σ : JS) :
    Yc (liftH (cacheC ep x)) σ = pure ((), ({ σ.1 with h := { cache := update σ.1.h.cache ep (some x) } }, σ.2)) := by
  simp [Y, liftH_run, cacheC, run_modify]

private theorem Y_liftC {α : Type} (x : CKA.AdversaryComp Γ CCoins T I α) (σ : JS) :
    Yc (liftH (liftC x)) σ = (fun r => (r.1, (σ.1, r.2))) <$> (simulateQ iC x).run σ.2 := by
  simp [Y, liftH_run, liftC, run_lift]

private theorem Y_corrQuery (P : Party) (σ : JS) :
    Yc (liftH (liftC (CKA.corrQuery P))) σ =
      pure (if σ.2.allowCorr (healEpoch tL) || σ.2.finished Δcka (healEpoch tL) P then some (σ.2.st P) else none, σ) := by
  rw [Y_liftC]; simp [CKA.corrQuery, implC, CKA.oracleImpl, CKA.corrImpl]; split <;> simp

private theorem Y_challQuery (P : Party) (σ : JS)
    (hc : σ.2.canSend P = true) (hb : σ.2.b = false) (he : σ.2.epoch P + 1 = healEpoch tL) :
    Yc (liftH (liftC (CKA.challQuery P))) σ =
      ($ᵗ CCoins >>= fun coins =>
        let c := cka.send (σ.2.st P) coins
        pure (some (c.2.1, c.2.2), (σ.1, σ.2.afterSend P c.1 c.2.1))) := by
  rw [Y_liftC]
  simp [CKA.challQuery, implC, CKA.oracleImpl, CKA.challImpl, hc, hb, he, map_eq_bind_pure_comp]

private theorem Y_sendQuery (P : Party) (σ : JS)
    (hc : σ.2.canSend P = true) (hne : σ.2.epoch P + 1 ≠ healEpoch tL) :
    Yc (liftH (liftC (CKA.sendQuery P))) σ =
      ($ᵗ CCoins >>= fun coins =>
        let c := cka.send (σ.2.st P) coins
        pure (some (c.2.1, c.2.2), (σ.1, σ.2.afterSend P c.1 c.2.1))) := by
  rw [Y_liftC]
  simp [CKA.sendQuery, implC, CKA.oracleImpl, CKA.sendImpl, hc, hne, map_eq_bind_pure_comp]

private theorem Y_sendBadQuery (P : Party) (coins : CCoins) (σ : JS)
    (hc : σ.2.canSend P = true) (hle : σ.2.epoch P + 1 + 2 ≤ healEpoch tL) :
    Yc (liftH (liftC (CKA.sendWithAdversaryCoinsQuery P coins))) σ =
      (let c := cka.send (σ.2.st P) coins
       pure (some (c.2.1, c.2.2), (σ.1, σ.2.afterSend P c.1 c.2.1))) := by
  rw [Y_liftC]
  simp [CKA.sendWithAdversaryCoinsQuery, implC, CKA.oracleImpl, CKA.sendWithAdversaryCoinsImpl, hc, Nat.not_lt.mpr hle]

private theorem Y_sampleT {α : Type} [SampleableType α] (σ : JS) :
    Yc (liftH (StateT.lift (sampleT α))) σ = (fun a => (a, σ)) <$> ($ᵗ α : ProbComp α) := by
  change Yc (liftH (liftC (sampleT α))) σ = _
  rw [Y_liftC]; simp [sampleT, implC, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget, Functor.map_map]

private theorem Y_coinsE (n : ℕ) (σ : JS) :
    Yc (coinsE n) σ = (fun u => (u, σ)) <$> (QueryImpl.ofLift unifSpec ProbComp n) := by
  have hrun : (coinsE n : EMc (Fin (n + 1))).run σ.1 =
      (do let a ← (query (spec := unifSpec + CKA.spec Γ CCoins T I) (.inl n)); pure (a, σ.1)) := rfl
  simp only [Y, hrun, simulateQ_bind, run_bind, simulateQ_pure, run_pure]
  change (fun r => (r.1.1, r.1.2, r.2)) <$>
    (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CG) ProbComp) n).run σ.2 >>=
      fun x => pure ((x.1, σ.1), x.2)) = _
  simp [Functor.map_map]

private theorem abort_preserved_step (q : (SMS).Domain) {σ : JS} (hab : σ.1.abort = true) :
    ∀ r ∈ support (Yc (iEc q) σ), r.2.1.abort = true := by
  rcases q with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · intro r hr; change r ∈ support (Yc (coinsE n) σ) at hr
    rw [Y_coinsE] at hr; simp only [support_map, Set.mem_image] at hr; rcases hr with ⟨_, _, rfl⟩; exact hab
  · intro z hz; change z ∈ support (Yc (transmitE Hk Δ2 qep (polP tL t) (P, m, r)) σ) at hz
    simp only [transmitE, Y_bind, Y_get, pure_bind, hab, Bool.true_or, ↓reduceIte, Y_pure,
      support_pure, Set.mem_singleton_iff] at hz; rw [hz]; exact hab
  · intro z hz; change z ∈ support (Yc (challE Hk Δ2 qep pCfg (polP tL t) (P, m₀, m₁, r)) σ) at hz
    simp only [challE, Y_bind, Y_get, pure_bind, hab, Bool.true_or, ↓reduceIte, Y_pure,
      support_pure, Set.mem_singleton_iff] at hz; rw [hz]; exact hab
  · intro z hz; change z ∈ support (Yc (deliverE Hk fs.maxSkip pCfg (P, c)) σ) at hz
    simp only [deliverE, Y_bind, Y_get, pure_bind, hab, Bool.true_or, ↓reduceIte, Y_pure,
      support_pure, Set.mem_singleton_iff] at hz; rw [hz]; exact hab
  · intro z hz; change z ∈ support (Yc (injectE Hk Δ2 qep pCfg (P, c)) σ) at hz
    simp only [injectE, Y_bind, Y_get, pure_bind, hab, Bool.true_or, ↓reduceIte, Y_pure,
      support_pure, Set.mem_singleton_iff] at hz; rw [hz]; exact hab
  · intro z hz; change z ∈ support (Yc (corrE Hk (polP tL t) P) σ) at hz
    simp only [corrE, Y_bind, Y_get, pure_bind, hab, Bool.true_or, ↓reduceIte, Y_pure,
      support_pure, Set.mem_singleton_iff] at hz; rw [hz]; exact hab

private theorem deq_ckaEnd_of_abort (b : Bool) (oa : SchemeAdversary Γ T Sig SS RS M CCoins E)
    {σ : JS} (hab : σ.1.abort = true) :
    DEq (Yc (simulateQ iEc oa) σ >>= cEnd b) uB := by
  have hpres : ∀ {α : Type} (c : SM.AdversaryComp RP M CCoins (Header T × E) α) {σ₀ : JS},
      σ₀.1.abort = true → ∀ r ∈ support (Yc (simulateQ iEc c) σ₀), r.2.1.abort = true := by
    intro α c; induction c using OracleComp.inductionOn with
    | pure a =>
      intro σ₀ h r hr; simp only [simulateQ_pure, Y_pure, support_pure, Set.mem_singleton_iff] at hr
      rw [hr]; exact h
    | query_bind q mx ih =>
      intro σ₀ h r hr
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, Y_bind, mem_support_bind_iff] at hr
      rcases hr with ⟨r₁, hr₁, hr⟩
      exact ih r₁.1 (abort_preserved_step q h r₁ hr₁) r hr
  refine (DEq.bind_right_supp _ (g := fun _ => uB) fun r hr => ?_).trans (DEq.bind_const _ _)
  simp only [ckaEnd, hpres oa hab r hr, Bool.not_true, Bool.false_and]; exact DEq.refl _

private def rΓ (σ : JS) (P : Party) : Γ := (σ.1.g.st P).γ.getD (σ.2.st P)

private def projParty (vp : VP) (γck : Γ) : RP := realParty vp (vp.γ.getD γck) vp.root vp.vS vp.vR

private def projGame (σ : JS) : GS_RP :=
  { σ.1.g with st := fun P => projParty (σ.1.g.st P) (σ.2.st P) }

private def σWithB (σ : JS) (b : Bool) : JS := ({ σ.1 with g := gsWithB σ.1.g b }, σ.2)

private def DoomFixedB (Δ : ℕ) (tL : Option ℕ) (t : ℕ) (gs : GS_RP) : Prop :=
  lastLeakGuessAdmissible Δ tL t = false ∨ DoomD1 tL t gs ∨ ∃ l, tL = some l ∧ DoomD3 l gs

private theorem deq_privEnd_of_doomFixedB (b : Bool) (oa : SchemeAdversary Γ T Sig SS RS M CCoins E)
    {gs : GS_RP} (hd : DoomFixedB Δ2 tL t gs) :
    DEq ((simulateQ iPs oa).run gs >>= privEnd Δ2 tL t b) uB := by
  rcases hd with hvg | h1 | ⟨l, rfl, h3⟩
  · refine (DEq.bind_right _ (g := fun _ => uB) fun z => ?_).trans (DEq.bind_const _ _)
    simp only [privEnd, hvg, Bool.false_and]; exact DEq.refl _
  · exact deq_privEnd_of_doom (scheme cka prng fs lam) Δ2 qep tL t b (DoomD1 tL t)
      (fun q _ h => doom_oracleImpl_gen _ _ _ _ _ doomD1_epMgmt id id id
        (fun ⟨l, hl, h1, h2⟩ => ⟨l, List.mem_cons_of_mem _ hl, h1, h2⟩) q h)
      canon_ne_of_doomD1 oa h1
  · exact deq_privEnd_of_doom (scheme cka prng fs lam) Δ2 qep (some l) t b (DoomD3 l)
      (fun q _ h => doom_oracleImpl_gen _ _ _ _ _ doomD3_epMgmt id doomD3_accept id doomD3_afterCorr q h)
      canon_ne_of_doomD3 oa h3

private def PostChall (t : ℕ) (g : GS_VP) : Prop :=
  t ≤ g.epoch (Party.senderOf t) ∧ ((∃ pos ∈ g.chall, pos.sender = Party.senderOf t) ∨ t ≤ g.epoch (Party.receiverOf t))

private structure Inv (σ : JS) : Prop where
  habort : σ.1.abort = false
  hckb : σ.2.b = false
  hid : ∀ P, (σ.1.g.st P).id = P
  htcur : ∀ P, (σ.1.g.st P).tcur = σ.1.g.epoch P
  hepoch_le : ∀ P, σ.1.g.epoch P ≤ σ.1.g.epoch P.other + 1
  hepoch_sync : ∀ P, P.sendsIn (σ.1.g.epoch P) = false → σ.1.g.epoch P = σ.1.g.epoch P.other
  hcomp : ∀ pos ∈ σ.1.g.comp, healedBy σ.1.g.tL Δ2 pos.epoch = false
  hchall : ∀ pos ∈ σ.1.g.chall, pos.sender = Party.senderOf t ∧ pos.epoch = t ∧ t ≤ σ.1.g.epoch (Party.senderOf t)
  hleaks_tL : ∀ l' ∈ σ.1.g.leaks, ∃ l₀, σ.1.g.tL = some l₀ ∧ l' ≤ l₀ ∧ l₀ ≤ max (σ.1.g.epoch .A) (σ.1.g.epoch .B)
  htL_leaks : ∀ l₀, σ.1.g.tL = some l₀ → l₀ ∈ σ.1.g.leaks
  htrans : ∀ r ∈ σ.1.g.trans, r.pos.epoch ≤ σ.1.g.epoch r.pos.sender ∧ r.ct.1.1 = r.pos.epoch ∧
    (r.pos.epoch = σ.1.g.epoch r.pos.sender.other + 1 → r.ct.1.2 = (σ.1.g.st r.pos.sender).curCkaMsg)
  hγ_none : tL = none → ∀ P, (σ.1.g.st P).γ.isSome = true
  hγ_some : ∀ l, tL = some l → ∀ P,
    (σ.1.g.st P).γ.isSome = decide (healEpoch tL + Δcka ≤ σ.1.g.epoch P) ∧
    σ.2.epoch P = min (σ.1.g.epoch P) (healEpoch tL + Δcka)
  hcka_sync : ∀ P, σ.1.g.epoch P = σ.1.g.epoch P.other → P.sendsIn (σ.1.g.epoch P + 1) = true →
    ∀ rs, cka.AgreesFrom (rΓ σ P) (rΓ σ P.other) rs
  hcka_split : ∀ P, σ.1.g.epoch P = σ.1.g.epoch P.other + 1 →
    ∃ T_e : T, (σ.1.g.st P).curCkaMsg = some T_e ∧
      σ.1.h.cache (σ.1.g.epoch P) = some (T_e, (cka.receive (rΓ σ P.other) T_e).2) ∧
      ((σ.1.g.st P.other).γ = none → σ.2.lastMsg = some T_e) ∧
      ∀ rs, cka.AgreesFrom (cka.receive (rΓ σ P.other) T_e).1 (rΓ σ P) rs

local notation "InvS" => Inv (cka := cka) (Δcka := Δcka) (tL := tL) (t := t)

private theorem postChall_accept {σ : JS} (hI : InvS σ) (hp : PostChall t σ.1.g)
    (P : Party) (st' : VP) (pos : SM.Pos) (hpos : pos.sender = P.other) :
    PostChall t (σ.1.g.accept P st' pos) := by
  have hep_le : ∀ Q, σ.1.g.epoch Q ≤ (σ.1.g.accept P st' pos).epoch Q := fun Q => by
    by_cases hQ : Q = P <;> simp [accept, delete, hQ]
  rcases hp with ⟨hS, ⟨pos₀, hmem, hsend⟩ | hR⟩
  · refine ⟨hS.trans (hep_le _), ?_⟩
    by_cases heq : pos₀ = pos
    · subst heq; have hch := hI.hchall pos₀ hmem
      have hP : P = Party.receiverOf t := by rw [← Party.other_other P, hpos.symm.trans hch.1]; rfl
      subst hP; exact Or.inr (by simp [accept, delete, hch.2.1])
    · exact Or.inl ⟨pos₀, by simp [accept, delete, List.mem_filter, hmem, heq], hsend⟩
  · exact ⟨hS.trans (hep_le _), Or.inr (hR.trans (hep_le _))⟩

private def initJSt (kr : KR) (kc kc₀ : KC) (b : Bool) : JS :=
  let out := prng.up (prng.init kr) lam
  let γA : Option Γ := if tL.isNone then some (cka.initA kc) else none
  let γB : Option Γ := if tL.isNone then some (cka.initB kc) else none
  let vs := mkParties (T := T) γA γB out.1 (fs.initSender out.2) (fs.initReceiver out.2)
  ({ g := { st := fun P => match P with | .A => vs.1 | .B => vs.2, b := b }, h := {} },
   CKA.initState cka kc₀ false)

private theorem init_inv (hc : cka.Correct) (kr : KR) (kc kc₀ : KC) (b : Bool)
    (hkc : tL.isSome = true → kc₀ = kc) :
    projGame (initJSt (cka := cka) (prng := prng) (fs := fs) (lam := lam) (tL := tL) kr kc kc₀ b) =
      SM.initState (scheme cka prng fs lam) (kr, kc) b ∧
      InvS (initJSt (cka := cka) (prng := prng) (fs := fs) (lam := lam) (tL := tL) kr kc kc₀ b) := by
  refine ⟨?_, ?_⟩
  · dsimp only [projGame, initJSt, SM.initState]; congr 1; funext P
    cases tL with
    | none => cases P <;> rfl
    | some l => rw [hkc rfl]; cases P <;> rfl
  · refine
      { habort := rfl, hckb := rfl
        hid := fun P => by cases P <;> rfl
        htcur := fun P => by cases P <;> rfl
        hepoch_le := fun _ => Nat.le_succ 0
        hepoch_sync := fun _ _ => rfl
        hcomp := fun _ h => nomatch h
        hchall := fun _ h => nomatch h
        hleaks_tL := fun _ h => nomatch h
        htL_leaks := fun _ h => nomatch h
        htrans := fun _ h => nomatch h
        hγ_none := fun hn P => by subst hn; cases P <;> rfl
        hγ_some := fun l hl P => by subst hl; cases P <;> simp [initJSt, mkParties, CKA.initState, healEpoch]
        hcka_sync := fun P _ hs rs => by
          cases P with
          | A =>
            cases tL with
            | none => exact hc kc rs
            | some l => rw [hkc rfl]; exact hc kc rs
          | B => simp [initJSt, Party.sendsIn] at hs
        hcka_split := fun _ h => by simp [initJSt] at h }

private theorem step_pure {α : Type} {a : α} {σ σ' : JS}
    (hI' : InvS σ') (hpc : PostChall t σ.1.g → PostChall t σ'.1.g) :
    DEq (pure (a, projGame σ')) ((fun r => (r.1, projGame r.2)) <$> (pure (a, σ') : ProbComp _)) ∧
      ∀ r ∈ support (pure (a, σ') : ProbComp _), InvS r.2 ∧ (PostChall t σ.1.g → PostChall t r.2.1.g) :=
  ⟨by rw [map_pure], fun r hr => by rw [mem_pure_eq hr]; exact ⟨hI', hpc⟩⟩

private theorem step_coin (n : ℕ) {σ : JS} (hI : InvS σ) :
    DEq ((iPs (.inl n)).run (projGame σ)) ((fun r => (r.1, projGame r.2)) <$> Yc (iEc (.inl n)) σ) ∧
      ∀ r ∈ support (Yc (iEc (.inl n)) σ), InvS r.2 ∧ (PostChall t σ.1.g → PostChall t r.2.1.g) := by
  have h1 : (iPs (.inl n)).run (projGame σ) =
      (fun u => (u, projGame σ)) <$> ($ᵗ (Fin (n + 1)) : ProbComp (Fin (n + 1))) := rfl
  have h2 : iEc (.inl n) = coinsE n := rfl
  have h3 : (QueryImpl.ofLift unifSpec ProbComp n) = ($ᵗ (Fin (n + 1)) : ProbComp (Fin (n + 1))) := rfl
  rw [h1, h2, Y_coinsE, h3, Functor.map_map]; refine ⟨DEq.refl _, fun r hr => ?_⟩
  simp only [support_map, Set.mem_image] at hr; rcases hr with ⟨_, _, rfl⟩; exact ⟨hI, id⟩

/-! ### Receive, inject, deliver, and corrupt steps -/

private def updVR {γ : Type} (st : PartyState γ T Sig SS RS) (e : ℕ) (v : Option RS) : PartyState γ T Sig SS RS :=
  { st with vR := update st.vR e v }

private def updVRStart {γ : Type} (st : PartyState γ T Sig SS RS) (γ' : γ) (Ik : I) (v' : RS) :
    PartyState γ T Sig SS RS :=
  let e := st.tcur + 1; let p := prng.up st.root Ik
  { st with tcur := e, γ := γ', root := p.1, vR := update (update st.vR e (some (fs.initReceiver p.2))) e (some v') }

private theorem inv_accept_updVR {σ : JS} (hI : InvS σ) (P : Party) (e : ℕ) (v' : RS)
    (pos : SM.Pos) (hle : pos.epoch ≤ σ.1.g.epoch P) :
    let st' : VP := updVR (σ.1.g.st P) e (some v')
    let σ' : JS := ({ σ.1 with g := σ.1.g.accept P st' pos }, σ.2)
    (projGame σ).accept P (updVR ((projGame σ).st P) e (some v')) pos = projGame σ' ∧ InvS σ' := by
  intro st' σ'
  have hmax : max (σ.1.g.epoch P) pos.epoch = σ.1.g.epoch P := Nat.max_eq_left hle
  have hep' : ∀ Q, σ'.1.g.epoch Q = σ.1.g.epoch Q := fun Q => by
    by_cases hQ : Q = P <;> simp [σ', accept, delete, hQ, hmax]
  have hrΓ' : ∀ Q, rΓ σ' Q = rΓ σ Q := fun Q => by
    by_cases hQ : Q = P <;> simp [rΓ, σ', st', updVR, accept, delete, hQ]
  have hT' : ∀ Q, (σ'.1.g.st Q).curCkaMsg = (σ.1.g.st Q).curCkaMsg := fun Q => by
    by_cases hQ : Q = P <;> simp [σ', st', updVR, accept, delete, hQ]
  have hγ' : ∀ Q, (σ'.1.g.st Q).γ = (σ.1.g.st Q).γ := fun Q => by
    by_cases hQ : Q = P <;> simp [σ', st', updVR, accept, delete, hQ]
  refine ⟨by dsimp only [accept, delete, projGame, σ', st']; congr 1; funext Q
             by_cases hQ : Q = P <;> simp [hQ, updVR, projParty, realParty],
    { habort := hI.habort, hckb := hI.hckb
      hid := fun Q => by rcases eq_or_ne Q P with rfl | hQ <;> simp [σ', st', updVR, accept, delete, hI.hid, *]
      htcur := fun Q => by rw [hep' Q]; rcases eq_or_ne Q P with rfl | hQ <;> simp [σ', st', updVR, accept, delete, hI.htcur, *]
      hepoch_le := fun Q => by rw [hep' Q, hep' Q.other]; exact hI.hepoch_le Q
      hepoch_sync := fun Q h => by rw [hep' Q] at h ⊢; rw [hep' Q.other]; exact hI.hepoch_sync Q h
      hcomp := fun pos' hp => hI.hcomp pos' (by simp only [σ', accept, delete, List.mem_filter] at hp; exact hp.1)
      hchall := fun pos' hp => by simp only [σ', accept, delete, List.mem_filter] at hp; rw [hep']; exact hI.hchall pos' hp.1
      hleaks_tL := fun l' hl' => by rw [hep' .A, hep' .B]; exact hI.hleaks_tL l' hl'
      htL_leaks := hI.htL_leaks
      htrans := fun r hr => by
        simp only [σ', accept, delete, List.mem_filter] at hr
        rw [hep' r.pos.sender, hep' r.pos.sender.other, hT' r.pos.sender]; exact hI.htrans r hr.1
      hγ_none := fun hn Q => by rw [hγ' Q]; exact hI.hγ_none hn Q
      hγ_some := fun l hl Q => by rw [hγ' Q, hep' Q]; exact hI.hγ_some l hl Q
      hcka_sync := fun Q h1 h2 rs => by
        rw [hep' Q, hep' Q.other] at h1; rw [hep' Q] at h2; rw [hrΓ' Q, hrΓ' Q.other]; exact hI.hcka_sync Q h1 h2 rs
      hcka_split := fun Q h1 => by
        rw [hep' Q, hep' Q.other] at h1; rw [hep' Q, hT' Q, hγ' Q.other, hrΓ' Q, hrΓ' Q.other]; exact hI.hcka_split Q h1 }⟩

private theorem receive_ne_succ (P : Party) (c : Header T × E) (σ : JS) (hne : c.1.1 ≠ (σ.1.g.st P).tcur + 1) :
    (scheme cka prng fs lam).receive ((projGame σ).st P) c =
      if (σ.1.g.st P).id.sendsIn c.1.1 || decide ((σ.1.g.st P).tcur + 1 < c.1.1) then none
      else match (σ.1.g.st P).vR c.1.1 with
        | none => none
        | some v => match fs.receive v c.1 c.2 with
          | none => none | some (v', i, m') => some (updVR ((projGame σ).st P) c.1.1 (some v'), c.1.1, i, m') := by
  dsimp only [scheme]; unfold receive updVR; dsimp only
  have hid : ((projGame σ).st P).id = (σ.1.g.st P).id := rfl
  have htcur : ((projGame σ).st P).tcur = (σ.1.g.st P).tcur := rfl
  have hvR : ((projGame σ).st P).vR = (σ.1.g.st P).vR := rfl
  simp only [hid, htcur, hvR, hne, ↓reduceIte]; split_ifs
  · rfl
  · cases (σ.1.g.st P).vR c.1.1 with | none => rfl | some v => cases fs.receive v c.1 c.2 <;> rfl

private theorem Y_vRecv_ne_succ (P : Party) (c : Header T × E) (rec : Option (SM.Record M (Header T × E)))
    (σ : JS) (hne : c.1.1 ≠ (σ.1.g.st P).tcur + 1) :
    Yc (liftH (vRecv Hk σ.1.g P (σ.1.g.st P) c rec)) σ =
      pure (some (if (σ.1.g.st P).id.sendsIn c.1.1 || decide ((σ.1.g.st P).tcur + 1 < c.1.1) then none
        else match (σ.1.g.st P).vR c.1.1 with
          | none => none
          | some v => match fs.receive v c.1 c.2 with
            | none => none | some (v', i, m') => some (updVR (σ.1.g.st P) c.1.1 (some v'), c.1.1, i, m')), σ) := by
  unfold vRecv updVR; dsimp only; simp only [hne, ↓reduceIte, pure_bind]
  by_cases hbad : ((σ.1.g.st P).id.sendsIn c.1.1 || decide ((σ.1.g.st P).tcur + 1 < c.1.1)) = true
  · simp [hbad, Y_liftH_pure]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    rcases (σ.1.g.st P).vR c.1.1 with _ | v
    · simp [Y_liftH_pure]
    · dsimp only [hooksCKA, pure_bind]; rcases fs.receive v c.1 c.2 with _ | ⟨v', i', m'⟩ <;> simp [Y_liftH_pure]

private theorem Y_vRecv_eq_succ_shape (P : Party) (c : Header T × E) (rec : Option (SM.Record M (Header T × E)))
    (σ : JS) (heq : c.1.1 = (σ.1.g.st P).tcur + 1) :
    Yc (liftH (vRecv Hk σ.1.g P (σ.1.g.st P) c rec)) σ = pure (some none, σ) ∨
    ∃ st' i' m', Yc (liftH (vRecv Hk σ.1.g P (σ.1.g.st P) c rec)) σ = pure (some (some (st', c.1.1, i', m')), σ) := by
  unfold vRecv
  by_cases hbad : ((σ.1.g.st P).id.sendsIn c.1.1 || decide ((σ.1.g.st P).tcur + 1 < c.1.1)) = true
  · left; simp [hbad, Y_liftH_pure]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    simp only [heq, ↓reduceIte]
    cases c.1.2 with
    | none => left; simp [Y_liftH_pure]
    | some Tn =>
      simp only [hooksCKA, moP, Bool.false_and, Y_liftH_bind, Y_liftH_get, pure_bind]
      cases σ.1.h.cache ((σ.1.g.st P).tcur + 1) with
      | none => left; simp [Y_liftH_pure]
      | some p =>
        rcases p with ⟨Tc, Ik⟩; by_cases hT : Tc = Tn
        · simp only [hT, ↓reduceIte, Y_liftH_pure, pure_bind, update_self]
          let s₁ : VP :=
            { σ.1.g.st P with
              tcur := (σ.1.g.st P).tcur + 1, γ := Option.map (fun γ => (cka.receive γ Tn).1) (σ.1.g.st P).γ
              root := (prng.up (σ.1.g.st P).root Ik).1
              vR := update (σ.1.g.st P).vR ((σ.1.g.st P).tcur + 1) (some (fs.initReceiver (prng.up (σ.1.g.st P).root Ik).2)) }
          cases fs.receive (fs.initReceiver (prng.up (σ.1.g.st P).root Ik).2) c.1 c.2 with
          | none => left; simp [Y_liftH_pure]
          | some res =>
            rcases res with ⟨v', i', m'⟩; right
            exact ⟨{ s₁ with vR := update s₁.vR ((σ.1.g.st P).tcur + 1) (some v') }, i', m', by simp [s₁, Y_liftH_pure]⟩
        · left; simp [hT, Y_liftH_pure]

private theorem trivial_succ_epoch_false {σ : JS} (hI : InvS σ) (P : Party) (i' : ℕ)
    (hsafe : σ.1.g.safeInj Δ2 = true) :
    σ.1.g.trivial Δ2 ⟨P.other, (σ.1.g.st P).tcur + 1, i'⟩ = false := by
  rw [hI.htcur P]
  have hheal : healedBy σ.1.g.tL Δ2 (σ.1.g.epoch P + 1) = true := by
    unfold safeInj at hsafe
    cases htL : σ.1.g.tL with
    | none => rfl
    | some l₀ => simp only [htL, healedBy, decide_eq_true_eq] at hsafe ⊢; cases P <;> omega
  have hnm : ⟨P.other, σ.1.g.epoch P + 1, i'⟩ ∉ σ.1.g.comp := fun hm => by
    have := hI.hcomp _ hm; simp [hheal] at this
  simp [SM.GameState.trivial, hnm, hheal]

private theorem Y_commitE_of_tcur_eq (P : Party) (st' : VP) (pos : SM.Pos) (σ : JS)
    (htcur : st'.tcur = (σ.1.g.st P).tcur) :
    Yc (commitE Hk σ.1.g P (σ.1.g.st P) st' pos) σ = pure (some (σ.1.g.accept P st' pos), σ) := by
  unfold commitE hooksCKA
  simp only [htcur, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Y_bind, Y_liftH_pure, pure_bind, Y_pure]
  dsimp only [accept]; congr 4; funext Q; by_cases hQ : Q = P <;> simp [hQ]

private theorem receive_eq_succ_shape (P : Party) (c : Header T × E) (σ : JS)
    (heq : c.1.1 = (σ.1.g.st P).tcur + 1) :
    (scheme cka prng fs lam).receive ((projGame σ).st P) c = none ∨
    ∃ st' i' m', (scheme cka prng fs lam).receive ((projGame σ).st P) c =
      some (st', (σ.1.g.st P).tcur + 1, i', m') := by
  dsimp only [scheme]; unfold receive; dsimp only
  have hid : ((projGame σ).st P).id = (σ.1.g.st P).id := rfl
  have htcur : ((projGame σ).st P).tcur = (σ.1.g.st P).tcur := rfl
  simp only [hid, htcur, heq, ↓reduceIte]; split_ifs
  · left; rfl
  · cases c.1.2 with
    | none => left; rfl
    | some Tn =>
      simp only [update_self]
      rcases fs.receive (fs.initReceiver (prng.up ((projGame σ).st P).root
          (cka.receive ((projGame σ).st P).γ Tn).2).2) c.1 c.2 with _ | ⟨v', i', m'⟩
      · left; rfl
      · right; exact ⟨_, i', m', rfl⟩

private theorem step_inject (P : Party) (c : Header T × E) {σ : JS} (hI : InvS σ) :
    DEq ((iPs (.inr (.inl (.inr (P, c))))).run (projGame σ))
        ((fun r => (r.1, projGame r.2)) <$> Yc (iEc (.inr (.inl (.inr (P, c))))) σ) ∧
      ∀ r ∈ support (Yc (iEc (.inr (.inl (.inr (P, c))))) σ),
        InvS r.2 ∧ (PostChall t σ.1.g → PostChall t r.2.1.g) := by
  change DEq ((SM.injectImpl (scheme cka prng fs lam) Δ2 qep pCfg (P, c)).run (projGame σ))
    ((fun r => (r.1, projGame r.2)) <$> Yc (injectE Hk Δ2 qep pCfg (P, c)) σ) ∧
    ∀ r ∈ support (Yc (injectE Hk Δ2 qep pCfg (P, c)) σ), _
  have hab := hI.habort
  have hwin : (projGame σ).win = σ.1.g.win := rfl
  have hinT : (projGame σ).inTransit P.other c = σ.1.g.inTransit P.other c := rfl
  have hsafe : (projGame σ).safeInj Δ2 = σ.1.g.safeInj Δ2 := rfl
  simp only [SM.injectImpl, injectE, SM.Config.priv, Bool.false_eq_true, ↓reduceIte,
    run_bind, run_get, Y_bind, Y_get, pure_bind, hab, Bool.false_or, hwin, hinT, hsafe]
  by_cases hguard : (σ.1.g.win || (σ.1.g.inTransit P.other c).isSome || !σ.1.g.safeInj Δ2) = true
  · simp only [hguard, ↓reduceIte, run_pure, Y_pure]; exact step_pure hI id
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hsafe_true : σ.1.g.safeInj Δ2 = true := by
      revert hguard; cases σ.1.g.win <;> cases (σ.1.g.inTransit P.other c).isSome <;> cases σ.1.g.safeInj Δ2 <;> decide
    by_cases heq : c.1.1 = (σ.1.g.st P).tcur + 1
    · rw [Y_bind]
      rcases receive_eq_succ_shape (cka := cka) (prng := prng) (fs := fs) (lam := lam) P c σ heq with hL | ⟨stL, iL, mL, hL⟩ <;>
        rcases Y_vRecv_eq_succ_shape (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (tL := tL) (t := t) P c none σ heq with hR | ⟨stR, iR, mR, hR⟩ <;>
        (try have htrivL : (projGame σ).trivial Δ2 ⟨P.other, (σ.1.g.st P).tcur + 1, iL⟩ = false := trivial_succ_epoch_false hI P iL hsafe_true) <;>
        (try have htrivR : σ.1.g.trivial Δ2 ⟨P.other, c.1.1, iR⟩ = false := heq ▸ trivial_succ_epoch_false hI P iR hsafe_true) <;>
        (simp only [hL, hR, pure_bind, run_pure, Y_pure]; try simp only [htrivL, Bool.false_eq_true, ↓reduceIte, ite_self, run_pure]) <;>
        (try simp only [htrivR, Bool.false_eq_true, ↓reduceIte, ite_self, Y_pure]) <;>
        exact step_pure hI id
    · rw [receive_ne_succ P c σ heq, Y_bind, Y_vRecv_ne_succ P c none σ heq, pure_bind]
      by_cases hbad : ((σ.1.g.st P).id.sendsIn c.1.1 || decide ((σ.1.g.st P).tcur + 1 < c.1.1)) = true
      · simp only [hbad, ↓reduceIte, run_pure, Y_pure]; exact step_pure hI id
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        rcases (σ.1.g.st P).vR c.1.1 with _ | v
        · simp only [run_pure, Y_pure]; exact step_pure hI id
        · dsimp only; rcases fs.receive v c.1 c.2 with _ | ⟨v', i', m'⟩
          · simp only [run_pure, Y_pure]; exact step_pure hI id
          · dsimp only; by_cases hqep : qep + 1 < c.1.1
            · simp only [hqep, ↓reduceIte, run_pure, Y_pure]; exact step_pure hI id
            · simp only [hqep, ↓reduceIte]
              have htriv_eq : (projGame σ).trivial Δ2 ⟨P.other, c.1.1, i'⟩ = σ.1.g.trivial Δ2 ⟨P.other, c.1.1, i'⟩ := rfl
              rw [htriv_eq]
              by_cases htriv : σ.1.g.trivial Δ2 ⟨P.other, c.1.1, i'⟩ = true
              · have hle : c.1.1 ≤ σ.1.g.epoch P := by
                  have : ¬ ((σ.1.g.st P).tcur + 1 < c.1.1) := by revert hbad; cases (σ.1.g.st P).id.sendsIn c.1.1 <;> simp
                  have := hI.htcur P; omega
                have hcomm := Y_commitE_of_tcur_eq (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (tL := tL) (t := t) P (updVR (σ.1.g.st P) c.1.1 (some v')) ⟨P.other, c.1.1, i'⟩ σ rfl
                simp only [htriv, ↓reduceIte, run_bind, run_set, pure_bind, run_pure,
                  Y_bind, hcomm, Y_modify, Y_pure]
                obtain ⟨hproj, hI'⟩ := inv_accept_updVR hI P c.1.1 v' ⟨P.other, c.1.1, i'⟩ hle
                rw [hproj]
                exact step_pure hI' (fun hp => postChall_accept hI hp P _ ⟨P.other, c.1.1, i'⟩ rfl)
              · simp only [htriv, Bool.false_eq_true, ↓reduceIte, run_pure, Y_pure]
                exact step_pure hI id

private theorem receive_eq_succ_of_cache (P : Party) (c : Header T × E) (T_e : T) (σ : JS)
    (heq : c.1.1 = (σ.1.g.st P).tcur + 1) (hc2 : c.1.2 = some T_e) :
    (scheme cka prng fs lam).receive ((projGame σ).st P) c =
      if (σ.1.g.st P).id.sendsIn c.1.1 then none
      else
        let k := cka.receive (rΓ σ P) T_e; let p := prng.up (σ.1.g.st P).root k.2
        match fs.receive (fs.initReceiver p.2) c.1 c.2 with
        | none => none | some (v', i, m') => some (updVRStart (prng := prng) (fs := fs) ((projGame σ).st P) k.1 k.2 v', c.1.1, i, m') := by
  dsimp only [scheme]; unfold receive updVRStart; dsimp only
  have hid : ((projGame σ).st P).id = (σ.1.g.st P).id := rfl
  have htcur : ((projGame σ).st P).tcur = (σ.1.g.st P).tcur := rfl
  have hroot : ((projGame σ).st P).root = (σ.1.g.st P).root := rfl
  have hvR : ((projGame σ).st P).vR = (σ.1.g.st P).vR := rfl
  have hγ : ((projGame σ).st P).γ = rΓ σ P := rfl
  simp only [hid, htcur, hroot, hvR, hγ, heq, Nat.lt_irrefl, decide_false, Bool.or_false, ↓reduceIte, hc2, update_self]
  split_ifs
  · rfl
  · cases fs.receive (fs.initReceiver (prng.up (σ.1.g.st P).root (cka.receive (rΓ σ P) T_e).2).2) c.1 c.2 <;> rfl

private theorem Y_vRecv_eq_succ_of_cache (P : Party) (c : Header T × E) (rec : Option (SM.Record M (Header T × E)))
    (T_e : T) (σ : JS) (heq : c.1.1 = (σ.1.g.st P).tcur + 1) (hc2 : c.1.2 = some T_e)
    (hcache : σ.1.h.cache ((σ.1.g.st P).tcur + 1) = some (T_e, (cka.receive (rΓ σ P) T_e).2)) :
    Yc (liftH (vRecv Hk σ.1.g P (σ.1.g.st P) c rec)) σ =
      pure (some (if (σ.1.g.st P).id.sendsIn c.1.1 then none
        else
          let k := cka.receive (rΓ σ P) T_e; let p := prng.up (σ.1.g.st P).root k.2
          match fs.receive (fs.initReceiver p.2) c.1 c.2 with
          | none => none
          | some (v', i, m') => some (updVRStart (prng := prng) (fs := fs) (σ.1.g.st P)
              ((σ.1.g.st P).γ.map fun γ => (cka.receive γ T_e).1) k.2 v', c.1.1, i, m')), σ) := by
  unfold vRecv updVRStart; dsimp only; simp only [heq, Nat.lt_irrefl, decide_false, Bool.or_false]
  by_cases hs : (σ.1.g.st P).id.sendsIn ((σ.1.g.st P).tcur + 1) = true
  · simp [hs, Y_liftH_pure]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, hc2, hooksCKA, Y_liftH_bind, Y_liftH_get,
      pure_bind, hcache, Y_liftH_pure, update_self]
    cases fs.receive (fs.initReceiver (prng.up (σ.1.g.st P).root (cka.receive (rΓ σ P) T_e).2).2) c.1 c.2 <;>
      simp [Y_liftH_pure]

private theorem Y_commitE_of_tcur_succ {σ : JS} (hI : InvS σ) (P : Party) (T_e : T) (v' : RS)
    (pos : SM.Pos) (hsplit : σ.1.g.epoch P.other = σ.1.g.epoch P + 1)
    (hlast : (σ.1.g.st P).γ = none → σ.2.lastMsg = some T_e) :
    let k := cka.receive (rΓ σ P) T_e
    let st' := updVRStart (prng := prng) (fs := fs) (σ.1.g.st P) ((σ.1.g.st P).γ.map fun γ => (cka.receive γ T_e).1) k.2 v'
    ∃ (st'' : VP) (ck' : CG),
      Yc (commitE Hk σ.1.g P (σ.1.g.st P) st' pos) σ = pure (some (σ.1.g.accept P st'' pos), (σ.1, ck')) ∧
      projParty st'' (ck'.st P) = updVRStart (prng := prng) (fs := fs) ((projGame σ).st P) k.1 k.2 v' ∧
      st''.id = P ∧ st''.tcur = σ.1.g.epoch P + 1 ∧ st''.curCkaMsg = (σ.1.g.st P).curCkaMsg ∧
      (tL = none → st''.γ.isSome = true) ∧
      (∀ l, tL = some l → st''.γ.isSome = decide (healEpoch tL + Δcka ≤ σ.1.g.epoch P + 1) ∧
        ck'.epoch P = min (σ.1.g.epoch P + 1) (healEpoch tL + Δcka) ∧ ck'.epoch P.other = σ.2.epoch P.other) ∧
      ck'.b = false ∧ ck'.st P.other = σ.2.st P.other ∧ st''.γ.getD (ck'.st P) = k.1 := by
  intro k st'
  have htcur_st' : st'.tcur = σ.1.g.epoch P + 1 := congrArg (· + 1) (hI.htcur P)
  have htcur_lt : decide ((σ.1.g.st P).tcur < σ.1.g.epoch P + 1) = true := by rw [hI.htcur P]; simp
  have hupd : ∀ (f : Party → VP) v₁ v₂, update (update f P v₁) P v₂ = update f P v₂ :=
    fun f v₁ v₂ => by funext Q; by_cases hQ : Q = P <;> simp [hQ]
  cases hγ : (σ.1.g.st P).γ with
  | some γ₀ =>
    have hrΓ : rΓ σ P = γ₀ := by simp [rΓ, hγ]
    refine ⟨st', σ.2, ?_, ?_, hI.hid P, htcur_st', rfl, fun _ => by simp [st', updVRStart, hγ],
      fun l hl => ?_, hI.hckb, rfl, by simp [st', updVRStart, hγ, k, hrΓ]⟩
    · unfold commitE hooksCKA
      simp only [hγ, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Y_bind, Y_liftH_pure, pure_bind, Y_pure, accept, hupd]
    · dsimp only [projParty, realParty, st', updVRStart, projGame, k]; simp [hγ, hrΓ]
    · have hle : healEpoch tL + Δcka ≤ σ.1.g.epoch P := by simpa [hγ] using (hI.hγ_some l hl P).1
      have hep_ck := (hI.hγ_some l hl P).2
      exact ⟨by simp only [st', updVRStart, hγ, Option.map_some, Option.isSome_some]; exact (decide_eq_true (by omega)).symm,
        by rw [hep_ck]; omega, rfl⟩
  | none =>
    have hrΓ : rΓ σ P = σ.2.st P := by simp [rΓ, hγ]
    have ⟨l, hl⟩ : ∃ l, tL = some l := by
      cases htL : tL with | none => have := hI.hγ_none htL P; simp [hγ] at this | some l => exact ⟨l, rfl⟩
    have hγP := (hI.hγ_some l hl P).1; have hepP := (hI.hγ_some l hl P).2; have hepO := (hI.hγ_some l hl P.other).2
    rw [hγ, Option.isSome_none, eq_comm, decide_eq_false_iff_not] at hγP
    have hcanR : σ.2.canReceive P = true := by simp only [CKA.GameState.canReceive, beq_iff_eq]; rw [hepP, hepO, hsplit]; omega
    have hlm := hlast hγ
    let ck' := σ.2.afterReceive P k.1
    have hck'_eq : σ.2.afterReceive P (cka.receive (σ.2.st P) T_e).1 = ck' := by dsimp [ck', k]; rw [hrΓ]
    have hck_stP : ck'.st P = k.1 := by simp [ck', CKA.GameState.afterReceive]
    have hck_stO : ck'.st P.other = σ.2.st P.other := by simp [ck', CKA.GameState.afterReceive, party_other_ne P]
    have hck_epP : ck'.epoch P = min (σ.1.g.epoch P + 1) (healEpoch tL + Δcka) := by
      simp only [ck', CKA.GameState.afterReceive, update_self, hepP]; omega
    have hck_epO : ck'.epoch P.other = σ.2.epoch P.other := by simp [ck', CKA.GameState.afterReceive, party_other_ne P]
    have hrecQ : Yc (liftH (liftC (CKA.receiveQuery P))) σ = pure (some (), (σ.1, ck')) := by
      rw [Y_liftC]; simp [CKA.receiveQuery, implC, CKA.oracleImpl, CKA.receiveImpl, hcanR, hlm, hck'_eq]
    have hmo : (moP tL t).tH = healEpoch tL := rfl
    by_cases hfin : healEpoch tL + Δcka ≤ σ.1.g.epoch P + 1
    · let st'' : VP := { st' with γ := some k.1 }
      have hfin_ck : (ck'.allowCorr (healEpoch tL) || ck'.finished Δcka (healEpoch tL) P) = true :=
        Bool.or_eq_true_iff.mpr (Or.inr (by simp only [CKA.GameState.finished, decide_eq_true_eq, hck_epP]; omega))
      have hcorrQ : Yc (liftH (liftC (CKA.corrQuery P))) (σ.1, ck') = pure (some k.1, (σ.1, ck')) := by
        rw [Y_corrQuery]; simp [hfin_ck, hck_stP]
      refine ⟨st'', ck', ?_, rfl, hI.hid P, htcur_st', rfl, fun hn => by simp [hl] at hn,
        fun _ _ => ⟨by simp [st'', hfin], hck_epP, hck_epO⟩, hI.hckb, hck_stO, by simp [st'']⟩
      unfold commitE hooksCKA
      simp only [htcur_st', htcur_lt, hγ, Option.isNone_none, Bool.and_true, ↓reduceIte,
        Y_bind, Y_liftH_bind, hrecQ, pure_bind, hmo, hfin, hcorrQ, Y_liftH_pure, Y_pure, accept, hupd]
      dsimp only [st'']; rw [htcur_st']
    · refine ⟨st', ck', ?_, by dsimp only [projParty, realParty, st', updVRStart, projGame]; simp [hγ, hck_stP],
        hI.hid P, htcur_st', rfl, fun hn => by simp [hl] at hn,
        fun _ _ => ⟨by simp [st', updVRStart, hγ, hfin], hck_epP, hck_epO⟩, hI.hckb, hck_stO, by simp [st', updVRStart, hγ, hck_stP]⟩
      unfold commitE hooksCKA
      simp only [htcur_st', htcur_lt, hγ, Option.isNone_none, Bool.and_true, ↓reduceIte,
        Y_bind, Y_liftH_bind, hrecQ, pure_bind, hmo, hfin, Y_liftH_pure, Y_pure, accept, hupd]

private theorem inv_accept_succ {σ : JS} (hI : InvS σ) (P : Party) (T_e : T) (pos : SM.Pos)
    (st'' : VP) (ck' : CG)
    (hsplit : σ.1.g.epoch P.other = σ.1.g.epoch P + 1) (hpos_ep : pos.epoch = σ.1.g.epoch P + 1)
    (hagr : ∀ rs, cka.AgreesFrom (cka.receive (rΓ σ P) T_e).1 (rΓ σ P.other) rs)
    (hid'' : st''.id = P) (htcur'' : st''.tcur = σ.1.g.epoch P + 1) (hTcur'' : st''.curCkaMsg = (σ.1.g.st P).curCkaMsg)
    (hγ_none'' : tL = none → st''.γ.isSome = true)
    (hγ_some'' : ∀ l, tL = some l → st''.γ.isSome = decide (healEpoch tL + Δcka ≤ σ.1.g.epoch P + 1) ∧
      ck'.epoch P = min (σ.1.g.epoch P + 1) (healEpoch tL + Δcka) ∧ ck'.epoch P.other = σ.2.epoch P.other)
    (hckb' : ck'.b = false) (hck_stO : ck'.st P.other = σ.2.st P.other)
    (hrΓ'' : st''.γ.getD (ck'.st P) = (cka.receive (rΓ σ P) T_e).1) :
    InvS ({ σ.1 with g := σ.1.g.accept P st'' pos }, ck') := by
  let σ' : JS := ({ σ.1 with g := σ.1.g.accept P st'' pos }, ck')
  have hmax : max (σ.1.g.epoch P) pos.epoch = σ.1.g.epoch P + 1 := by rw [hpos_ep]; omega
  have hep' : ∀ Q, σ'.1.g.epoch Q = σ.1.g.epoch P + 1 := fun Q => by
    by_cases hQ : Q = P
    · subst hQ; simp [σ', accept, delete, hmax]
    · rw [party_other_of_ne hQ]; simp [σ', accept, delete, party_other_ne P, hsplit]
  have hrΓ_P : rΓ σ' P = (cka.receive (rΓ σ P) T_e).1 := by simp [rΓ, σ', accept, delete, hrΓ'']
  have hrΓ_O : rΓ σ' P.other = rΓ σ P.other := by simp [rΓ, σ', accept, delete, party_other_ne P, hck_stO]
  have hep_mono : ∀ Q, σ.1.g.epoch Q ≤ σ.1.g.epoch P + 1 := fun Q => by
    by_cases hQ : Q = P
    · subst hQ; exact Nat.le_succ _
    · rw [party_other_of_ne hQ, hsplit]
  exact
    { habort := hI.habort, hckb := hckb'
      hid := fun Q => by by_cases hQ : Q = P <;> simp [accept, delete, hQ, hid'', hI.hid Q]
      htcur := fun Q => by
        rw [hep' Q]; by_cases hQ : Q = P
        · subst hQ; simp [accept, delete, htcur'']
        · rw [party_other_of_ne hQ]; simp [accept, delete, party_other_ne P, hI.htcur P.other, hsplit]
      hepoch_le := fun Q => by rw [hep' Q, hep' Q.other]; exact Nat.le_succ _
      hepoch_sync := fun Q _ => by rw [hep' Q, hep' Q.other]
      hcomp := fun pos' hp => hI.hcomp pos' (by simp only [accept, delete, List.mem_filter] at hp; exact hp.1)
      hchall := fun pos' hp => by
        simp only [accept, delete, List.mem_filter] at hp
        have hch := hI.hchall pos' hp.1; rw [hep' (Party.senderOf t)]; exact ⟨hch.1, hch.2.1, hch.2.2.trans (hep_mono _)⟩
      hleaks_tL := fun l' hl' => by
        obtain ⟨l₀, htL₀, h1, h2⟩ := hI.hleaks_tL l' hl'
        have hA := hep_mono .A; have hB := hep_mono .B
        exact ⟨l₀, htL₀, h1, by rw [hep' .A, hep' .B, Nat.max_self]; omega⟩
      htL_leaks := hI.htL_leaks
      htrans := fun r hr => by
        simp only [accept, delete, List.mem_filter] at hr
        have htr := hI.htrans r hr.1; have hle := htr.1.trans (hep_mono r.pos.sender)
        exact ⟨by rw [hep' r.pos.sender]; exact hle, htr.2.1, fun h => by rw [hep' r.pos.sender.other] at h; omega⟩
      hγ_none := fun hn Q => by
        by_cases hQ : Q = P
        · subst hQ; simp [accept, delete, hγ_none'' hn]
        · simp [accept, delete, hQ, hI.hγ_none hn Q]
      hγ_some := fun l hl Q => by
        rw [hep' Q]; by_cases hQ : Q = P
        · subst hQ; obtain ⟨h1, h2, _⟩ := hγ_some'' l hl; simp [accept, delete, h1, h2]
        · rw [party_other_of_ne hQ]; obtain ⟨_, _, h3⟩ := hγ_some'' l hl
          have hO := hI.hγ_some l hl P.other; rw [hsplit] at hO
          simp [accept, delete, party_other_ne P, h3, hO.1, hO.2]
      hcka_sync := fun Q _ hs rs => by
        rw [hep' Q] at hs; by_cases hQ : Q = P
        · subst hQ; rw [hrΓ_P, hrΓ_O]; exact hagr rs
        · rw [party_other_of_ne hQ] at hs ⊢
          have hsO : P.other.sendsIn (σ.1.g.epoch P.other) = true := by
            by_cases h : P.other.sendsIn (σ.1.g.epoch P.other) = true
            · exact h
            · simp only [Bool.not_eq_true] at h; have := hI.hepoch_sync P.other h; rw [Party.other_other] at this; omega
          have hnot := sendsIn_succ_eq_not P.other (σ.1.g.epoch P.other)
          rw [hsO, Bool.not_true, hsplit] at hnot; simp [hs] at hnot
      hcka_split := fun Q h => by rw [hep' Q, hep' Q.other] at h; omega }

private theorem step_deliver (P : Party) (c : Header T × E) {σ : JS} (hI : InvS σ) :
    DEq ((iPs (.inr (.inl (.inl (.inr (P, c)))))).run (projGame σ))
        ((fun r => (r.1, projGame r.2)) <$> Yc (iEc (.inr (.inl (.inl (.inr (P, c)))))) σ) ∧
      ∀ r ∈ support (Yc (iEc (.inr (.inl (.inl (.inr (P, c)))))) σ),
        InvS r.2 ∧ (PostChall t σ.1.g → PostChall t r.2.1.g) := by
  change DEq ((SM.deliverImpl (scheme cka prng fs lam) pCfg (P, c)).run (projGame σ))
    ((fun r => (r.1, projGame r.2)) <$> Yc (deliverE Hk fs.maxSkip pCfg (P, c)) σ) ∧
    ∀ r ∈ support (Yc (deliverE Hk fs.maxSkip pCfg (P, c)) σ), _
  have hab := hI.habort
  have hwin : (projGame σ).win = σ.1.g.win := rfl
  have hinT : (projGame σ).inTransit P.other c = σ.1.g.inTransit P.other c := rfl
  have hch_eq : (projGame σ).chall = σ.1.g.chall := rfl
  simp only [SM.deliverImpl, deliverE, SM.Config.priv, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    run_bind, run_get, Y_bind, Y_get, pure_bind, hab, Bool.false_or, hwin, hinT, hch_eq]
  by_cases hw : σ.1.g.win = true
  · simp only [hw, ↓reduceIte, run_pure, Y_pure]; exact step_pure hI id
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    cases hin : σ.1.g.inTransit P.other c with
    | none => simp only [run_pure, Y_pure]; exact step_pure hI id
    | some rec =>
      dsimp only; unfold inTransit at hin
      have hrec_mem := List.mem_of_find?_eq_some hin
      have hrec_pred := List.find?_some hin
      rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrec_pred
      rcases hrec_pred with ⟨hrec_sender, hrec_ct⟩
      obtain ⟨hrec_ep_le, hrec_c11, hrec_c12⟩ := hI.htrans rec hrec_mem
      rw [hrec_sender] at hrec_ep_le hrec_c12; rw [Party.other_other] at hrec_c12; rw [hrec_ct] at hrec_c11 hrec_c12
      by_cases heq : c.1.1 = (σ.1.g.st P).tcur + 1
      · have hrec_ep : rec.pos.epoch = σ.1.g.epoch P + 1 := by have := hI.htcur P; omega
        have hsplit : σ.1.g.epoch P.other = σ.1.g.epoch P + 1 := by
          have hle := hI.hepoch_le P.other; rw [Party.other_other] at hle; omega
        obtain ⟨T_e, hTcur, hcache, hlast, hagr⟩ := hI.hcka_split P.other (by rw [Party.other_other]; exact hsplit)
        rw [Party.other_other] at hcache hlast hagr
        have hc2 : c.1.2 = some T_e := by rw [hrec_c12 hrec_ep, hTcur]
        have hcache' : σ.1.h.cache ((σ.1.g.st P).tcur + 1) = some (T_e, (cka.receive (rΓ σ P) T_e).2) := by
          rw [hI.htcur P, ← hsplit]; exact hcache
        rw [receive_eq_succ_of_cache P c T_e σ heq hc2, Y_bind,
          Y_vRecv_eq_succ_of_cache P c (some rec) T_e σ heq hc2 hcache', pure_bind]
        by_cases hs : (σ.1.g.st P).id.sendsIn c.1.1 = true
        · simp only [hs, ↓reduceIte, run_pure, Y_pure]; exact step_pure hI id
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          cases fs.receive (fs.initReceiver (prng.up (σ.1.g.st P).root (cka.receive (rΓ σ P) T_e).2).2) c.1 c.2 with
          | none => simp only [run_pure, Y_pure]; exact step_pure hI id
          | some res =>
            rcases res with ⟨v', i', m'⟩; dsimp only
            obtain ⟨st'', ck', hcommit, hproj_st, hid'', htcur'', hTcur'', hγ_none'', hγ_some'', hckb', hck_stO, hrΓ''⟩ :=
              Y_commitE_of_tcur_succ (prng := prng) (fs := fs) hI P T_e v' rec.pos hsplit hlast
            simp only [run_bind, run_set, pure_bind, run_pure, Y_bind, hcommit, Y_modify, Y_pure]
            let σ' : JS := ({ σ.1 with g := σ.1.g.accept P st'' rec.pos }, ck')
            have hproj : (projGame σ).accept P
                (updVRStart (prng := prng) (fs := fs) ((projGame σ).st P) (cka.receive (rΓ σ P) T_e).1
                  (cka.receive (rΓ σ P) T_e).2 v') rec.pos = projGame σ' := by
              rw [← hproj_st]; dsimp only [accept, delete, projGame, σ']
              congr 1; funext Q; by_cases hQ : Q = P
              · subst Q; simp
              · rw [party_other_of_ne hQ]; simp [party_other_ne P, projParty, realParty, hck_stO]
            rw [hproj]
            exact step_pure
              (inv_accept_succ hI P T_e rec.pos st'' ck' hsplit hrec_ep hagr
                hid'' htcur'' hTcur'' hγ_none'' hγ_some'' hckb' hck_stO hrΓ'')
              (fun hp => postChall_accept hI hp P st'' rec.pos hrec_sender)
      · rw [receive_ne_succ P c σ heq, Y_bind, Y_vRecv_ne_succ P c (some rec) σ heq, pure_bind]
        by_cases hbad : ((σ.1.g.st P).id.sendsIn c.1.1 || decide ((σ.1.g.st P).tcur + 1 < c.1.1)) = true
        · simp only [hbad, ↓reduceIte, run_pure, Y_pure]; exact step_pure hI id
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          rcases (σ.1.g.st P).vR c.1.1 with _ | v
          · simp only [run_pure, Y_pure]; exact step_pure hI id
          · dsimp only; rcases fs.receive v c.1 c.2 with _ | ⟨v', i', m'⟩
            · simp only [run_pure, Y_pure]; exact step_pure hI id
            · dsimp only
              have hle : rec.pos.epoch ≤ σ.1.g.epoch P := by
                have : ¬ ((σ.1.g.st P).tcur + 1 < c.1.1) := by revert hbad; cases (σ.1.g.st P).id.sendsIn c.1.1 <;> simp
                have := hI.htcur P; omega
              have hcomm := Y_commitE_of_tcur_eq (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (tL := tL) (t := t) P (updVR (σ.1.g.st P) c.1.1 (some v')) rec.pos σ rfl
              simp only [run_bind, run_set, pure_bind, run_pure, Y_bind, hcomm, Y_modify, Y_pure]
              obtain ⟨hproj, hI'⟩ := inv_accept_updVR hI P c.1.1 v' rec.pos hle
              rw [hproj]
              exact step_pure hI' (fun hp => postChall_accept hI hp P _ rec.pos hrec_sender)

private theorem inv_afterCorr {σ : JS} (hI : InvS σ) (P : Party) :
    let σ' : JS := ({ σ.1 with g := σ.1.g.afterCorr P }, σ.2)
    (projGame σ).afterCorr P = projGame σ' ∧ InvS σ' := by
  intro σ'; refine ⟨rfl, ?_⟩
  let M_ep := max (σ.1.g.epoch .A) (σ.1.g.epoch .B)
  let l_new := maxOpt σ.1.g.tL M_ep
  have hl_new_eq : l_new = M_ep := by
    dsimp only [l_new, maxOpt]
    cases htL : σ.1.g.tL with
    | none => rfl
    | some l₀ =>
      obtain ⟨l₁, htL₁, h1, h2⟩ := hI.hleaks_tL l₀ (hI.htL_leaks l₀ htL)
      rw [htL] at htL₁; injection htL₁ with rfl; exact Nat.max_eq_right (h1.trans h2)
  exact
    { habort := hI.habort, hckb := hI.hckb, hid := hI.hid, htcur := hI.htcur
      hepoch_le := hI.hepoch_le, hepoch_sync := hI.hepoch_sync, hchall := hI.hchall
      htrans := hI.htrans, hγ_none := hI.hγ_none, hγ_some := hI.hγ_some
      hcka_sync := hI.hcka_sync, hcka_split := hI.hcka_split
      hcomp := fun pos hp => by
        simp only [σ', afterCorr, leak, List.mem_append, List.mem_map,
          List.mem_filter, beq_iff_eq] at hp ⊢
        rcases hp with ⟨r, ⟨hr, _⟩, rfl⟩ | hp_old
        · have htr := (hI.htrans r hr).1; have hle := le_maxOpt_right σ.1.g.tL M_ep
          simp only [healedBy, decide_eq_false_iff_not]; dsimp only [M_ep] at hle
          cases hS : r.pos.sender <;> simp only [hS] at htr <;> omega
        · exact healedBy_leak_false (hI.hcomp pos hp_old)
      hleaks_tL := fun l' hl' => by
        simp only [σ', afterCorr, leak, List.mem_cons] at hl' ⊢
        refine ⟨l_new, rfl, ?_, by omega⟩
        rcases hl' with rfl | ho
        · exact le_rfl
        · obtain ⟨_, _, h1, h2⟩ := hI.hleaks_tL l' ho; omega
      htL_leaks := fun l₀ hl₀ => by
        simp only [σ', afterCorr, leak, Option.some.injEq] at hl₀ ⊢
        subst hl₀; exact List.mem_cons_self }

private theorem doom_of_corr_abort {σ : JS} (hI : InvS σ) (P : Party)
    (hcorr : σ.1.g.corrAllowed P = true)
    (hdoom : ((polP tL t).leakDoom σ.1.g (σ.1.g.afterCorr P) || (polP tL t).corrDoom σ.1.g P) = true) :
    DoomFixedB Δ2 tL t ((projGame σ).afterCorr P) ∨ (DoomD2 Δ2 t ((projGame σ).afterCorr P) ∧ ¬ PostChall t σ.1.g) := by
  unfold Policy.leakDoom Policy.corrDoom polP at hdoom
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hdoom
  rcases hdoom with (⟨l', hl', h1, h2⟩ | ⟨⟨l', hl', hle⟩, hlt_S⟩) | ⟨rfl, hlt_R, hle_max⟩
  · exact Or.inl (Or.inr (Or.inl ⟨l', hl', h1, h2⟩))
  · refine Or.inr ⟨?_, fun hp => by have := hp.1; omega⟩
    obtain ⟨l₀, htL₀, h1, _⟩ := (inv_afterCorr hI P).2.hleaks_tL l' hl'
    change healedBy (σ.1.g.afterCorr P).tL Δ2 t = false
    rw [htL₀]; simp only [healedBy, decide_eq_false_iff_not]; omega
  · refine Or.inr ⟨?_, ?_⟩
    · simp only [DoomD2, projGame, afterCorr, leak, healedBy, decide_eq_false_iff_not]
      have := le_maxOpt_right σ.1.g.tL (max (σ.1.g.epoch .A) (σ.1.g.epoch .B)); omega
    · rintro ⟨_, ⟨pos, hm, hS⟩ | hR⟩
      · unfold corrAllowed at hcorr
        rw [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hcorr
        have hf := hcorr.1 pos hm; rw [beq_iff_eq] at hf
        have hRO : (Party.receiverOf t).other = Party.senderOf t := by
          unfold Party.receiverOf Party.senderOf; cases t % 2 == 1 <;> rfl
        rw [hRO] at hf; exact hf hS
      · omega

private theorem step_corr (P : Party) {σ : JS} (hI : InvS σ) :
    (DEq ((iPs (.inr (.inr P))).run (projGame σ))
         ((fun r => (r.1, projGame r.2)) <$> Yc (iEc (.inr (.inr P))) σ) ∧
       ∀ r ∈ support (Yc (iEc (.inr (.inr P))) σ), InvS r.2 ∧ (PostChall t σ.1.g → PostChall t r.2.1.g)) ∨
    ((∀ r ∈ support (Yc (iEc (.inr (.inr P))) σ), r.2.1.abort = true) ∧
      ∀ z ∈ support ((iPs (.inr (.inr P))).run (projGame σ)),
        DoomFixedB Δ2 tL t z.2 ∨ (DoomD2 Δ2 t z.2 ∧ ¬ PostChall t σ.1.g)) := by
  change (DEq ((SM.corrImpl P).run (projGame σ)) ((fun r => (r.1, projGame r.2)) <$> Yc (corrE Hk (polP tL t) P) σ) ∧
      ∀ r ∈ support (Yc (corrE Hk (polP tL t) P) σ), _) ∨
    ((∀ r ∈ support (Yc (corrE Hk (polP tL t) P) σ), _) ∧ ∀ z ∈ support ((SM.corrImpl P).run (projGame σ)), _)
  have hab := hI.habort
  have hwin : (projGame σ).win = σ.1.g.win := rfl
  have hca : (projGame σ).corrAllowed P = σ.1.g.corrAllowed P := rfl
  simp only [SM.corrImpl, corrE, run_bind, run_get, Y_bind, Y_get, pure_bind, hab, Bool.false_or, hwin, hca]
  by_cases hguard : (σ.1.g.win || !σ.1.g.corrAllowed P) = true
  · left; simp only [hguard, ↓reduceIte, run_pure, Y_pure]; exact step_pure hI id
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hcorr : σ.1.g.corrAllowed P = true := by revert hguard; cases σ.1.g.win <;> cases σ.1.g.corrAllowed P <;> decide
    by_cases hdoom : ((polP tL t).leakDoom σ.1.g (σ.1.g.afterCorr P) || (polP tL t).corrDoom σ.1.g P) = true
    · right
      simp only [hdoom, ↓reduceIte, Y_bind, Y_abortE, pure_bind, Y_pure, run_bind, run_set, run_pure]
      refine ⟨fun r hr => by rw [mem_pure_eq hr],
        fun z hz => by rw [mem_pure_eq hz]; exact doom_of_corr_abort hI P hcorr hdoom⟩
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte]; rw [Bool.not_eq_true] at hdoom
      have hok : Yc (liftH ((Hk).reveal σ.1.g P (σ.1.g.st P))) σ = pure (some ((projGame σ).st P), σ) →
          DEq (pure (some ((projGame σ).st P), (projGame σ).afterCorr P))
            ((fun r => (r.1, projGame r.2)) <$> (Yc (liftH ((Hk).reveal σ.1.g P (σ.1.g.st P))) σ >>= fun r =>
              Yc (match r.1 with
                | none => do abortE; pure none
                | some st => do modify fun es => { es with g := σ.1.g.afterCorr P }; pure (some st)) r.2)) ∧
            ∀ r ∈ support (Yc (liftH ((Hk).reveal σ.1.g P (σ.1.g.st P))) σ >>= fun r =>
              Yc (match r.1 with
                | none => do abortE; pure none
                | some st => do modify fun es => { es with g := σ.1.g.afterCorr P }; pure (some st)) r.2),
              InvS r.2 ∧ (PostChall t σ.1.g → PostChall t r.2.1.g) := by
        intro hrev; simp only [hrev, pure_bind, Y_bind, Y_modify, Y_pure]
        obtain ⟨hproj, hI'⟩ := inv_afterCorr hI P; rw [hproj]; exact step_pure hI' id
      cases hγ : (σ.1.g.st P).γ with
      | some γ₀ =>
        left; simp only [run_bind, run_set, pure_bind, run_pure, Y_bind]
        exact hok (by
          unfold hooksCKA; dsimp only; rw [hγ]; simp only [pure_bind, Y_liftH_pure]
          dsimp only [projGame, projParty, realParty]; simp [hγ])
      | none =>
        have ⟨l, hl⟩ : ∃ l, tL = some l := by
          cases htL : tL with | none => have := hI.hγ_none htL P; simp [hγ] at this | some l => exact ⟨l, rfl⟩
        by_cases hallow : (σ.2.allowCorr (healEpoch tL) || σ.2.finished Δcka (healEpoch tL) P) = true
        · left; simp only [run_bind, run_set, pure_bind, run_pure, Y_bind]
          refine hok (by
            unfold hooksCKA; dsimp only; rw [hγ, Y_liftH_bind, Y_corrQuery]
            simp only [hallow, ↓reduceIte, pure_bind, Y_liftH_pure]
            dsimp only [projGame, projParty, realParty]; simp [hγ])
        · right
          rw [Bool.not_eq_true] at hallow
          have hrev : Yc (liftH ((Hk).reveal σ.1.g P (σ.1.g.st P))) σ = pure (none, σ) := by
            unfold hooksCKA; dsimp only; rw [hγ, Y_liftH_bind, Y_corrQuery]
            simp only [hallow, Bool.false_eq_true, ↓reduceIte, pure_bind, Y_liftH_pure]
          simp only [Y_bind, hrev, pure_bind, Y_abortE, Y_pure, run_bind, run_set, run_pure]
          refine ⟨fun r hr => by rw [mem_pure_eq hr], fun z hz => ?_⟩
          rw [mem_pure_eq hz]; left; left
          have hγP := (hI.hγ_some l hl P).1; have hepA := (hI.hγ_some l hl .A).2; have hepB := (hI.hγ_some l hl .B).2
          rw [hγ, Option.isSome_none, eq_comm, decide_eq_false_iff_not] at hγP
          have hmax_gt : l < max (σ.1.g.epoch .A) (σ.1.g.epoch .B) := by
            have h1 := (Bool.or_eq_false_iff.mp hallow).1
            simp only [CKA.GameState.allowCorr, decide_eq_false_iff_not] at h1
            rw [hepA, hepB, hl] at h1; simp only [healEpoch] at h1 hγP; omega
          let l_new := maxOpt σ.1.g.tL (max (σ.1.g.epoch .A) (σ.1.g.epoch .B))
          have hl_lt : l < l_new := by have := le_maxOpt_right σ.1.g.tL (max (σ.1.g.epoch .A) (σ.1.g.epoch .B)); omega
          rcases Bool.or_eq_false_iff.mp hdoom with ⟨hLD, hCD⟩
          unfold Policy.leakDoom polP at hLD; rcases Bool.or_eq_false_iff.mp hLD with ⟨hd1, hd2⟩
          rw [List.any_eq_false] at hd1
          have ht_le_lnew : t ≤ l_new := by
            have h := hd1 l_new List.mem_cons_self; dsimp only [ltOpt] at h; rw [hl] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at h; exact h hl_lt
          have ht_le_S : t ≤ σ.1.g.epoch (Party.senderOf t) := by
            rw [Bool.and_eq_false_imp, List.any_eq_true] at hd2
            exact Nat.not_lt.mp (decide_eq_false_iff_not.mp (hd2 ⟨l_new, List.mem_cons_self, decide_eq_true ht_le_lnew⟩))
          have ht_le_P : t ≤ σ.1.g.epoch P := by
            by_cases hPS : P = Party.senderOf t
            · rw [hPS]; exact ht_le_S
            · have hPR : P = Party.receiverOf t := by cases P <;> cases hS : Party.senderOf t <;> simp_all [Party.receiverOf, Party.senderOf]
              have hmax_t : t ≤ max (σ.1.g.epoch .A) (σ.1.g.epoch .B) := by cases hS : Party.senderOf t <;> simp only [hS] at ht_le_S <;> omega
              unfold Policy.corrDoom polP at hCD
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_false_imp, beq_iff_eq, decide_eq_true_eq,
                decide_eq_false_iff_not] at hCD
              by_cases hlt : σ.1.g.epoch P < t
              · exact False.elim (hCD hPR hlt hmax_t)
              · omega
          rw [hl]; simp only [lastLeakGuessAdmissible, healedBy, decide_eq_false_iff_not]
          simp only [hl, healEpoch] at hγP; omega

/-! ### Send step (`transmitE` and `challE`) -/

private def samIfNecFst (r : Option CCoins) : ProbComp CCoins :=
  match r with | some c => pure c | none => $ᵗ CCoins

private theorem samIfNec_eq_bind (r : Option CCoins) :
    SM.samIfNec r = (samIfNecFst r >>= fun c => pure (c, r.isSome)) := by
  cases r <;> simp [SM.samIfNec, samIfNecFst, map_eq_bind_pure_comp]

private theorem epMgmt_projGame (Δ qep : ℕ) (P : Party) (bad : Bool) (σ : JS) :
    (projGame σ).epMgmt Δ qep P bad =
      (σ.1.g.epMgmt Δ qep P bad).map (fun s₁ => projGame ({ σ.1 with g := s₁ }, σ.2)) := by
  unfold epMgmt safeCh leak projGame; dsimp only
  split <;> [split <;> [rfl; split <;> rfl]; split <;> rfl]

private theorem epMgmt_inv_props {σ : JS} {s₁ : GS_VP}
    (hI : InvS σ) (P : Party) (bad : Bool) (hep : σ.1.g.epMgmt Δ2 qep P bad = some s₁) :
    s₁.st = σ.1.g.st ∧ s₁.trans = σ.1.g.trans ∧ s₁.chall = σ.1.g.chall ∧ s₁.comp = σ.1.g.comp ∧
    s₁.b = σ.1.g.b ∧ s₁.win = σ.1.g.win ∧ P.sendsIn (s₁.epoch P) = true ∧
    (∀ Q, σ.1.g.epoch Q ≤ s₁.epoch Q) ∧
    (∀ pos ∈ s₁.comp, healedBy s₁.tL Δ2 pos.epoch = false) ∧
    (∀ l' ∈ s₁.leaks, ∃ l₀, s₁.tL = some l₀ ∧ l' ≤ l₀ ∧ l₀ ≤ max (s₁.epoch .A) (s₁.epoch .B)) ∧
    (∀ l₀, s₁.tL = some l₀ → l₀ ∈ s₁.leaks) ∧
    (P.sendsIn (σ.1.g.epoch P + 1) = false → s₁ = σ.1.g) ∧
    (P.sendsIn (σ.1.g.epoch P + 1) = true →
      σ.1.g.epoch P = σ.1.g.epoch P.other ∧ s₁.epoch P = σ.1.g.epoch P + 1 ∧ s₁.epoch P.other = σ.1.g.epoch P ∧
      s₁.tL = (if bad && !(σ.1.g.safeCh Δ2 P) then some (maxOpt σ.1.g.tL (σ.1.g.epoch P + 1)) else σ.1.g.tL) ∧
      s₁.leaks = (if bad && !(σ.1.g.safeCh Δ2 P) then maxOpt σ.1.g.tL (σ.1.g.epoch P + 1) :: σ.1.g.leaks else σ.1.g.leaks)) := by
  have hs_ep := (epMgmt_sendsIn_epoch hep).1; unfold epMgmt at hep
  by_cases hs : P.sendsIn (σ.1.g.epoch P + 1) = true
  · simp only [hs, ↓reduceIte] at hep; split at hep; · cases hep
    have hs0 : P.sendsIn (σ.1.g.epoch P) = false := by
      have h := sendsIn_succ_eq_not P (σ.1.g.epoch P); rw [hs] at h; revert h; cases P.sendsIn (σ.1.g.epoch P) <;> decide
    have hsync := hI.hepoch_sync P hs0
    have hsyncAB : σ.1.g.epoch .A = σ.1.g.epoch .B := by cases P <;> [exact hsync; exact hsync.symm]
    have hmax_new : max (update σ.1.g.epoch P (σ.1.g.epoch P + 1) .A) (update σ.1.g.epoch P (σ.1.g.epoch P + 1) .B) =
        σ.1.g.epoch P + 1 := by
      cases P with
      | A => change max (σ.1.g.epoch .A + 1) (σ.1.g.epoch .B) = σ.1.g.epoch .A + 1; omega
      | B => change max (σ.1.g.epoch .A) (σ.1.g.epoch .B + 1) = σ.1.g.epoch .B + 1; omega
    by_cases hleak : (bad && !σ.1.g.safeCh Δ2 P) = true
    · simp only [hleak, ↓reduceIte] at hep ⊢; injection hep with h_eq; subst h_eq
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hs_ep, fun Q => by by_cases hQ : Q = P <;> simp [leak, hQ],
        fun pos hp => healedBy_leak_false (hI.hcomp pos hp), ?_,
        fun l₀ hl₀ => by simp only [leak, Option.some.injEq] at hl₀ ⊢; subst hl₀; exact List.mem_cons_self,
        fun h => by simp [hs] at h,
        fun _ => ⟨hsync, by simp [leak], by simp [leak, party_other_ne P, hsync.symm], rfl, rfl⟩⟩
      intro l' hl'; simp only [leak, List.mem_cons] at hl' ⊢; rw [hmax_new]
      let l_new := maxOpt σ.1.g.tL (σ.1.g.epoch P + 1)
      have hl_new_le : l_new ≤ σ.1.g.epoch P + 1 := by
        dsimp only [l_new, maxOpt]; cases htL0 : σ.1.g.tL with
        | none => exact le_rfl
        | some l₀ =>
          obtain ⟨l₁, htL1, h1, h2⟩ := hI.hleaks_tL l₀ (hI.htL_leaks l₀ htL0)
          rw [htL0] at htL1; injection htL1 with rfl; exact Nat.max_le.mpr ⟨by cases P <;> omega, le_rfl⟩
      refine ⟨l_new, rfl, ?_, hl_new_le⟩
      rcases hl' with rfl | ho
      · exact le_rfl
      · obtain ⟨l₀, htL0, h1, _⟩ := hI.hleaks_tL l' ho
        have : l₀ ≤ l_new := by dsimp only [l_new, maxOpt]; rw [htL0]; exact Nat.le_max_left _ _
        omega
    · simp only [hleak, Bool.false_eq_true, ↓reduceIte] at hep ⊢; injection hep with h_eq; subst h_eq
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hs_ep, fun Q => by by_cases hQ : Q = P <;> simp [hQ],
        hI.hcomp, fun l' hl' => by
          dsimp only; rw [hmax_new]; obtain ⟨l₀, htL0, h1, h2⟩ := hI.hleaks_tL l' hl'
          exact ⟨l₀, htL0, h1, by cases P <;> omega⟩,
        hI.htL_leaks, fun h => by simp [hs] at h,
        fun _ => ⟨hsync, by simp, by simp [party_other_ne P, hsync.symm], rfl, rfl⟩⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hep; split at hep; · cases hep
    injection hep with h_eq; subst h_eq
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hs_ep, fun _ => le_rfl, hI.hcomp, hI.hleaks_tL, hI.htL_leaks,
      fun _ => rfl, fun h => by simp [hs] at h⟩

private theorem doom_of_epMgmt_leakDoom {σ : JS} {s₁ : GS_VP}
    {s_out : GS_RP} (hI : InvS σ) (P : Party) (bad : Bool)
    (hep : σ.1.g.epMgmt Δ2 qep P bad = some s₁) (hdoom : (polP tL t).leakDoom σ.1.g s₁ = true)
    (hleaks_out : s_out.leaks = s₁.leaks) (htL_out : s_out.tL = s₁.tL) :
    (DoomFixedB Δ2 tL t s_out ∨ (DoomD2 Δ2 t s_out ∧ ¬ PostChall t σ.1.g)) ∧
    (s₁.safeCh Δ2 P = true → s₁.epoch P = t → DoomFixedB Δ2 tL t s_out) := by
  have hleaks_tL := (epMgmt_inv_props hI P bad hep).2.2.2.2.2.2.2.2.2.1
  unfold Policy.leakDoom polP at hdoom
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hdoom
  rcases hdoom with ⟨l', hl', h1, h2⟩ | ⟨⟨l', hl', hle⟩, hlt_S⟩
  · have hd : DoomFixedB Δ2 tL t s_out := Or.inr (Or.inl ⟨l', hleaks_out ▸ hl', h1, h2⟩)
    exact ⟨Or.inl hd, fun _ _ => hd⟩
  · obtain ⟨l₀, htL₀, h1, _⟩ := hleaks_tL l' hl'
    have hd2 : DoomD2 Δ2 t s_out := by
      unfold DoomD2; rw [htL_out, htL₀]; simp only [healedBy, decide_eq_false_iff_not]; omega
    refine ⟨Or.inr ⟨hd2, fun hp => by have := hp.1; omega⟩, fun hsafe hep_t => ?_⟩
    exfalso; unfold safeCh at hsafe; rw [hep_t, htL₀] at hsafe
    simp only [healedBy, decide_eq_true_eq] at hsafe; omega

private def sendSameEpoch {γ : Type} (st : PartyState γ T Sig SS RS) (m : M) : PartyState γ T Sig SS RS × (Header T × E) :=
  let h : Header T := (st.tcur, st.curCkaMsg)
  match st.vS with
  | some v => let out := fs.send v h m; ({ st with vS := some out.1 }, (h, out.2))
  | none => (st, (h, default))

private theorem inv_record_not_sendsIn {σ : JS} (hI : InvS σ) (P : Party) (m : M) (isChall : Bool)
    (hs : P.sendsIn (σ.1.g.epoch P + 1) = false) (hch_ep : isChall = true → σ.1.g.epoch P = t) :
    let out := sendSameEpoch (fs := fs) (σ.1.g.st P) m
    let outL := sendSameEpoch (fs := fs) ((projGame σ).st P) m
    let rec_m : SM.Record M (Header T × E) := ⟨⟨P, σ.1.g.epoch P, σ.1.g.idx P + 1⟩, m, out.2⟩
    let σ' : JS := ({ σ.1 with g := σ.1.g.record Δ2 P out.1 rec_m isChall }, σ.2)
    outL.2 = out.2 ∧
    (projGame σ).record Δ2 P outL.1 ⟨⟨P, (projGame σ).epoch P, (projGame σ).idx P + 1⟩, m, outL.2⟩ isChall = projGame σ' ∧
    InvS σ' ∧ (PostChall t σ.1.g → PostChall t σ'.1.g) ∧ (isChall = true → PostChall t σ'.1.g) := by
  intro out outL rec_m σ'
  have hout_c : outL.2 = out.2 := by cases h : (σ.1.g.st P).vS <;> simp [outL, out, sendSameEpoch, projGame, projParty, realParty, h]
  have hout_st : outL.1 = projParty out.1 (σ.2.st P) := by
    cases h : (σ.1.g.st P).vS <;> simp [outL, out, sendSameEpoch, projGame, projParty, realParty, h]
  have hid_o : out.1.id = (σ.1.g.st P).id := by dsimp only [out, sendSameEpoch]; cases (σ.1.g.st P).vS <;> rfl
  have htcur_o : out.1.tcur = (σ.1.g.st P).tcur := by dsimp only [out, sendSameEpoch]; cases (σ.1.g.st P).vS <;> rfl
  have hT_o : out.1.curCkaMsg = (σ.1.g.st P).curCkaMsg := by dsimp only [out, sendSameEpoch]; cases (σ.1.g.st P).vS <;> rfl
  have hγ_o : out.1.γ = (σ.1.g.st P).γ := by dsimp only [out, sendSameEpoch]; cases (σ.1.g.st P).vS <;> rfl
  have hrΓ_eq : ∀ Q, rΓ σ' Q = rΓ σ Q := fun Q => by by_cases hQ : Q = P <;> simp [rΓ, σ', record, hQ, hγ_o]
  have hs0 : P.sendsIn (σ.1.g.epoch P) = true := by
    have h := sendsIn_succ_eq_not P (σ.1.g.epoch P); rw [hs] at h; revert h; cases P.sendsIn (σ.1.g.epoch P) <;> decide
  refine ⟨hout_c, by rw [hout_c, hout_st]; dsimp only [record, projGame, σ']; congr 1; funext Q; by_cases hQ : Q = P <;> simp [hQ],
    { habort := hI.habort, hckb := hI.hckb, hepoch_le := hI.hepoch_le, hepoch_sync := hI.hepoch_sync
      hleaks_tL := hI.hleaks_tL, htL_leaks := hI.htL_leaks
      hid := fun Q => by rcases eq_or_ne Q P with rfl | hQ <;> simp [σ', record, hI.hid, *]
      htcur := fun Q => by rcases eq_or_ne Q P with rfl | hQ <;> simp [σ', record, hI.htcur, *]
      hcomp := fun pos hp => by
        simp only [σ', record] at hp ⊢; split at hp
        · exact hI.hcomp pos hp
        · rename_i hns; rcases List.mem_cons.mp hp with rfl | ho
          · simp only [safeCh, Bool.not_eq_true] at hns; exact hns
          · exact hI.hcomp pos ho
      hchall := fun pos hp => by
        simp only [σ', record] at hp ⊢; split at hp
        · rename_i hch; rcases List.mem_cons.mp hp with rfl | ho
          · have hep_t := hch_ep hch; have hPS := (sendsIn_iff_eq_senderOf P t).mp (hep_t ▸ hs0)
            exact ⟨hPS, hep_t, by rw [← hPS, hep_t]⟩
          · exact hI.hchall pos ho
        · exact hI.hchall pos hp
      htrans := fun r' hr' => by
        simp only [σ', record, List.mem_cons] at hr' ⊢
        rcases hr' with rfl | ho
        · refine ⟨le_rfl, ?_, fun _ => by dsimp only [rec_m, out, sendSameEpoch]; simp only [update_self]; cases (σ.1.g.st P).vS <;> rfl⟩
          dsimp only [rec_m, out, sendSameEpoch]; cases (σ.1.g.st P).vS <;> exact hI.htcur P
        · obtain ⟨h1, h2, h3⟩ := hI.htrans r' ho
          exact ⟨h1, h2, fun h => by rw [h3 h]; by_cases hQ : r'.pos.sender = P <;> simp [hQ, hT_o]⟩
      hγ_none := fun hn Q => by rcases eq_or_ne Q P with rfl | hQ <;> simp [σ', record, hI.hγ_none hn, *]
      hγ_some := fun l hl Q => ⟨by rcases eq_or_ne Q P with rfl | hQ <;> simp [σ', record, (hI.hγ_some l hl Q).1, *],
        (hI.hγ_some l hl Q).2⟩
      hcka_sync := fun Q h1 h2 rs => by rw [hrΓ_eq Q, hrΓ_eq Q.other]; exact hI.hcka_sync Q h1 h2 rs
      hcka_split := fun Q h1 => by
        obtain ⟨T_e, hT, hcache, hlast, hagr⟩ := hI.hcka_split Q h1
        exact ⟨T_e, by rcases eq_or_ne Q P with rfl | hQ <;> simp [σ', record, *],
          by rw [hrΓ_eq Q.other]; exact hcache,
          fun hγO => hlast (by
            by_cases hQ : Q.other = P
            · rw [hQ] at hγO ⊢; simp [σ', record, hγ_o] at hγO; exact hγO
            · simp [σ', record, hQ] at hγO; exact hγO),
          fun rs => by rw [hrΓ_eq Q, hrΓ_eq Q.other]; exact hagr rs⟩ },
    fun ⟨hS, h⟩ => ⟨hS, h.elim (fun ⟨pos, hm, hs'⟩ => Or.inl ⟨pos, by simp only [σ', record]; split <;> [exact List.mem_cons_of_mem _ hm; exact hm], hs'⟩) Or.inr⟩,
    fun hch => by
      have hep_t := hch_ep hch; have hPS := (sendsIn_iff_eq_senderOf P t).mp (hep_t ▸ hs0)
      exact ⟨by simp only [σ', record, ← hPS, hep_t, le_rfl],
        Or.inl ⟨rec_m.pos, by simp only [σ', record, hch, ↓reduceIte, List.mem_cons_self], hPS⟩⟩⟩

private def updVSend (st : VP) (rΓP : Γ) (γ' : Option Γ) (m : M) (coins : CCoins) : VP × (Header T × E) :=
  let c := cka.send rΓP coins; let p := prng.up st.root c.2.2
  let h : Header T := (st.tcur + 1, some c.2.1); let out := fs.send (fs.initSender p.2) h m
  ({ st with tcur := st.tcur + 1, γ := γ', curCkaMsg := some c.2.1, root := p.1, vS := some out.1 }, (h, out.2))

private def afterStartSend (σ : JS) (s₁ : GS_VP) (P : Party) (m : M)
    (isChall : Bool) (coins : CCoins) (γ' : Option Γ) (ck' : CG) : Option (Header T × E) × JS :=
  let c := cka.send (rΓ σ P) coins
  let out := updVSend (cka := cka) (prng := prng) (fs := fs) (σ.1.g.st P) (rΓ σ P) γ' m coins
  let h' : CKAState T I := { cache := update σ.1.h.cache (σ.1.g.epoch P + 1) (some (c.2.1, c.2.2)) }
  let g' := s₁.record Δ2 P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isChall
  (some out.2, ({ σ.1 with g := g', h := h' }, ck'))

private theorem inv_afterStartSend {σ : JS} {s₁ : GS_VP}
    (hI : InvS σ) (P : Party) (m : M) (bad isChall : Bool)
    (hep : σ.1.g.epMgmt Δ2 qep P bad = some s₁) (hs : P.sendsIn (σ.1.g.epoch P + 1) = true)
    (hch_ep : isChall = true → s₁.epoch P = t) (coins : CCoins) (γ' : Option Γ) (ck' : CG)
    (hγ_none' : tL = none → γ'.isSome = true)
    (hγ_some' : ∀ l, tL = some l → γ'.isSome = decide (healEpoch tL + Δcka ≤ σ.1.g.epoch P + 1) ∧
      ck'.epoch P = min (σ.1.g.epoch P + 1) (healEpoch tL + Δcka) ∧ ck'.epoch P.other = σ.2.epoch P.other)
    (hckb' : ck'.b = false) (hck_stO : ck'.st P.other = σ.2.st P.other)
    (hrΓ' : γ'.getD (ck'.st P) = (cka.send (rΓ σ P) coins).1)
    (hlast' : (σ.1.g.st P.other).γ = none → ck'.lastMsg = some (cka.send (rΓ σ P) coins).2.1) :
    let sL₁ := projGame ({ σ.1 with g := s₁ }, σ.2)
    let outL := send cka prng fs (sL₁.st P) m coins
    let res := afterStartSend (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) σ s₁ P m isChall coins γ' ck'
    (res.1, projGame res.2) = (some outL.2, sL₁.record Δ2 P outL.1 ⟨⟨P, sL₁.epoch P, sL₁.idx P + 1⟩, m, outL.2⟩ isChall) ∧
    InvS res.2 ∧ (PostChall t σ.1.g → PostChall t res.2.1.g) ∧ (isChall = true → PostChall t res.2.1.g) := by
  intro sL₁ outL res
  rcases epMgmt_inv_props hI P bad hep with
    ⟨hst₁, htr₁, hch₁, hcomp₁, _, _, hs_ep₁, hep_mono, hcomp_s₁, hleaks_s₁, htL_s₁, _, hs_true⟩
  obtain ⟨hsync, hep₁_P, hep₁_O, _, _⟩ := hs_true hs
  have hs_stL : (sL₁.st P).id.sendsIn ((sL₁.st P).tcur + 1) = true := by
    dsimp only [sL₁, projGame, projParty, realParty]; rw [hst₁, hI.hid P, hI.htcur P]; exact hs
  have houtL_2 : outL.2 = (updVSend (cka := cka) (prng := prng) (fs := fs) (σ.1.g.st P) (rΓ σ P) γ' m coins).2 := by
    dsimp only [outL, send, updVSend]; simp only [hs_stL, ↓reduceIte]; dsimp only [sL₁, projGame, projParty, realParty, rΓ]; rw [hst₁]
  have houtL_1 : outL.1 = projParty (updVSend (cka := cka) (prng := prng) (fs := fs) (σ.1.g.st P) (rΓ σ P) γ' m coins).1 (ck'.st P) := by
    dsimp only [outL, send, updVSend]; simp only [hs_stL, ↓reduceIte]
    dsimp only [sL₁, projGame, projParty, realParty, rΓ]; rw [hst₁, hrΓ']; rfl
  have hrΓ_P : rΓ res.2 P = (cka.send (rΓ σ P) coins).1 := by
    simp [rΓ, res, afterStartSend, record, updVSend, hrΓ']
  have hrΓ_O : rΓ res.2 P.other = rΓ σ P.other := by
    simp [rΓ, res, afterStartSend, record, party_other_ne P, hst₁, hck_stO]
  refine ⟨by dsimp only [res, afterStartSend]; rw [houtL_2, houtL_1]; congr 1
             dsimp only [record, projGame, sL₁]; congr 1; funext Q
             by_cases hQ : Q = P
             · subst Q; simp
             · rw [party_other_of_ne hQ]; simp [party_other_ne P, projParty, realParty, hck_stO],
    { habort := hI.habort, hckb := hckb', hleaks_tL := hleaks_s₁, htL_leaks := htL_s₁
      hid := fun Q => by rcases eq_or_ne Q P with rfl | hQ <;> simp [res, afterStartSend, record, updVSend, hI.hid, *]
      htcur := fun Q => by
        by_cases hQ : Q = P
        · subst Q; simp [res, afterStartSend, record, updVSend, hI.htcur P, hep₁_P]
        · rw [party_other_of_ne hQ]; simp [res, afterStartSend, record, party_other_ne P, hst₁, hI.htcur P.other, hep₁_O, hsync]
      hepoch_le := fun Q => by
        by_cases hQ : Q = P
        · subst Q; simp only [res, afterStartSend, record, hep₁_P, hep₁_O]; exact le_rfl
        · rw [party_other_of_ne hQ]; simp only [res, afterStartSend, record, Party.other_other, hep₁_P, hep₁_O]; omega
      hepoch_sync := fun Q hns => by
        exfalso; by_cases hQ : Q = P
        · subst Q; simp only [res, afterStartSend, record, hep₁_P] at hns; rw [hs] at hns; cases hns
        · rw [party_other_of_ne hQ] at hns; simp only [res, afterStartSend, record, hep₁_O] at hns
          have h1 := sendsIn_other_eq_not P (σ.1.g.epoch P); have h2 := sendsIn_succ_eq_not P (σ.1.g.epoch P)
          rw [hs] at h2; rw [hns] at h1; revert h1 h2; cases P.sendsIn (σ.1.g.epoch P) <;> decide
      hcomp := fun pos hp => by
        simp only [res, afterStartSend, record] at hp ⊢; split at hp
        · exact hcomp_s₁ pos hp
        · rename_i hns; rcases List.mem_cons.mp hp with rfl | ho
          · simp only [safeCh, Bool.not_eq_true] at hns; exact hns
          · exact hcomp_s₁ pos ho
      hchall := fun pos hp => by
        simp only [res, afterStartSend, record] at hp ⊢; split at hp
        · rename_i hch; rcases List.mem_cons.mp hp with rfl | ho
          · have hep_t := hch_ep hch; have hPS := (sendsIn_iff_eq_senderOf P t).mp (hep_t ▸ hs_ep₁)
            exact ⟨hPS, hep_t, by rw [← hPS, hep_t]⟩
          · rw [hch₁] at ho; obtain ⟨h1, h2, h3⟩ := hI.hchall pos ho; exact ⟨h1, h2, h3.trans (hep_mono _)⟩
        · rw [hch₁] at hp; obtain ⟨h1, h2, h3⟩ := hI.hchall pos hp; exact ⟨h1, h2, h3.trans (hep_mono _)⟩
      htrans := fun r' hr' => by
        simp only [res, afterStartSend, record, List.mem_cons] at hr' ⊢
        rcases hr' with rfl | ho
        · exact ⟨le_rfl, by dsimp only [updVSend]; rw [hI.htcur P, hep₁_P], fun _ => by simp [updVSend]⟩
        · rw [htr₁] at ho; obtain ⟨h1, h2, _⟩ := hI.htrans r' ho
          refine ⟨h1.trans (hep_mono _), h2, fun h => False.elim ?_⟩
          by_cases hQ : r'.pos.sender = P
          · rw [hQ, hep₁_O] at h; rw [hQ] at h1; omega
          · rw [party_other_of_ne hQ, Party.other_other, hep₁_P] at h; rw [party_other_of_ne hQ, ← hsync] at h1; omega
      hγ_none := fun hn Q => by
        by_cases hQ : Q = P
        · subst Q; simp [res, afterStartSend, record, updVSend, hγ_none' hn]
        · simp [res, afterStartSend, record, hQ, hst₁, hI.hγ_none hn Q]
      hγ_some := fun l hl Q => by
        by_cases hQ : Q = P
        · subst Q; obtain ⟨h1, h2, _⟩ := hγ_some' l hl; simp [res, afterStartSend, record, updVSend, hep₁_P, h1, h2]
        · rw [party_other_of_ne hQ]; obtain ⟨_, _, h3⟩ := hγ_some' l hl
          have hO := hI.hγ_some l hl P.other; rw [← hsync] at hO
          simp [res, afterStartSend, record, party_other_ne P, hst₁, hep₁_O, h3, hO.1, hO.2]
      hcka_sync := fun Q h => by
        exfalso; by_cases hQ : Q = P
        · subst Q; simp only [res, afterStartSend, record, hep₁_P, hep₁_O] at h; omega
        · rw [party_other_of_ne hQ] at h; simp only [res, afterStartSend, record, Party.other_other, hep₁_P, hep₁_O] at h; omega
      hcka_split := fun Q h => by
        by_cases hQ : Q = P
        · subst Q; let c := cka.send (rΓ σ P) coins
          refine ⟨c.2.1, by simp [res, afterStartSend, record, updVSend, c], ?_, ?_, ?_⟩
          · rw [hrΓ_O]; simp only [res, afterStartSend, record, hep₁_P, update_self]
            have hagr := hI.hcka_sync P hsync hs [coins]; dsimp only [CKAScheme.AgreesFrom] at hagr; rw [hagr.1]
          · intro hγO
            simp only [res, afterStartSend, record, update_of_ne (party_other_ne P), hst₁] at hγO
            exact hlast' hγO
          · intro rs; rw [hrΓ_P, hrΓ_O]
            have hagr := hI.hcka_sync P hsync hs (coins :: rs); dsimp only [CKAScheme.AgreesFrom] at hagr; exact hagr.2
        · exfalso; rw [party_other_of_ne hQ] at h
          simp only [res, afterStartSend, record, Party.other_other, hep₁_P, hep₁_O] at h; omega },
    fun ⟨hS, h⟩ => ⟨hS.trans (hep_mono _), h.elim (fun ⟨pos, hm, hs'⟩ => Or.inl ⟨pos, by
      simp only [res, afterStartSend, record, hch₁]; split <;> [exact List.mem_cons_of_mem _ hm; exact hm], hs'⟩)
      (fun hR => Or.inr (hR.trans (hep_mono _)))⟩,
    fun hch => by
      have hep_t := hch_ep hch; have hPS := (sendsIn_iff_eq_senderOf P t).mp (hep_t ▸ hs_ep₁)
      exact ⟨by simp only [res, afterStartSend, record, ← hPS, hep_t, le_rfl],
        Or.inl ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, by simp only [res, afterStartSend, record, hch, ↓reduceIte, List.mem_cons_self], hPS⟩⟩⟩

private theorem doom_of_sendBad_abort {σ : JS} {s₁ : GS_VP}
    {s_out : GS_RP} (hI : InvS σ) (P : Party) (l : ℕ) (hl : tL = some l)
    (hep : σ.1.g.epMgmt Δ2 qep P true = some s₁) (hs : P.sendsIn (σ.1.g.epoch P + 1) = true)
    (hγ : (σ.1.g.st P).γ = none) (hLD : (polP tL t).leakDoom σ.1.g s₁ = false)
    (hbad_cka : ¬ (σ.1.g.epoch P + 1 + 2 ≤ healEpoch tL)) (hleaks_out : s_out.leaks = s₁.leaks)
    (hepoch_out : s_out.epoch = s₁.epoch) : DoomFixedB Δ2 tL t s_out := by
  obtain ⟨hsync, hep₁_P, hep₁_O, _, hleaks₁⟩ := (epMgmt_inv_props hI P true hep).2.2.2.2.2.2.2.2.2.2.2.2 hs
  have hsyncAB : σ.1.g.epoch .A = σ.1.g.epoch .B := by cases P <;> [exact hsync; exact hsync.symm]
  have hγP := (hI.hγ_some l hl P).1
  rw [hγ, Option.isSome_none, eq_comm, decide_eq_false_iff_not] at hγP; simp only [hl, healEpoch] at hγP hbad_cka
  by_cases hsafe : σ.1.g.safeCh Δ2 P = true
  · right; right; refine ⟨l, hl, ?_⟩; unfold DoomD3; rw [hleaks_out, hepoch_out]
    simp only [hsafe, Bool.not_true, Bool.and_false] at hleaks₁; rw [hleaks₁]
    have hl_nm : l ∉ σ.1.g.leaks := fun hm => by
      obtain ⟨l₀, htL₀, h1, _⟩ := hI.hleaks_tL l hm
      unfold safeCh at hsafe; rw [htL₀] at hsafe; simp only [healedBy, decide_eq_true_eq] at hsafe; omega
    refine ⟨hl_nm, ?_, ?_, ?_⟩ <;> (cases P <;> (dsimp only [Party.other] at hep₁_O; simp only [hep₁_P, hep₁_O] at *; omega))
  · left; simp only [hsafe, Bool.not_false, Bool.and_true, ↓reduceIte] at hleaks₁
    let l_new := maxOpt σ.1.g.tL (σ.1.g.epoch P + 1)
    have hl_mem : l_new ∈ s₁.leaks := by rw [hleaks₁]; exact List.mem_cons_self
    have hl_lt : l < l_new := by have := le_maxOpt_right σ.1.g.tL (σ.1.g.epoch P + 1); omega
    unfold Policy.leakDoom polP at hLD; rcases Bool.or_eq_false_iff.mp hLD with ⟨hd1, hd2⟩
    rw [List.any_eq_false] at hd1
    have ht_le_lnew : t ≤ l_new := by
      have h := hd1 l_new hl_mem; dsimp only [ltOpt] at h; rw [hl] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at h; exact h hl_lt
    have ht_le_S : t ≤ σ.1.g.epoch (Party.senderOf t) := by
      rw [Bool.and_eq_false_imp, List.any_eq_true] at hd2
      exact Nat.not_lt.mp (decide_eq_false_iff_not.mp (hd2 ⟨l_new, hl_mem, decide_eq_true ht_le_lnew⟩))
    have ht_le_P : t ≤ σ.1.g.epoch P := by cases P <;> cases hS : Party.senderOf t <;> (simp only [hS] at ht_le_S; omega)
    rw [hl]; simp only [lastLeakGuessAdmissible, healedBy, decide_eq_false_iff_not]; omega

private abbrev rhsSendStep (s₁ : GS_VP) (P : Party) (m : M)
    (pair : Option (M × M)) (r : Option CCoins) (isChall : Bool) : EMc (Option (Header T × E)) := do
  match ← liftH (vSend Hk s₁ P (s₁.st P) m pair r) with
  | none => abortE; return none
  | some (st', c) =>
    modify fun es => { es with g := s₁.record Δ2 P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ isChall }
    return some c

private abbrev lhsSendStepCoins (sL₁ : GS_RP) (P : Party) (m : M)
    (coins : CCoins) (isChall : Bool) : Option (Header T × E) × GS_RP :=
  let out := send cka prng fs (sL₁.st P) m coins
  (some out.2, sL₁.record Δ2 P out.1 ⟨⟨P, sL₁.epoch P, sL₁.idx P + 1⟩, m, out.2⟩ isChall)

local notation "aSS" => afterStartSend (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka)
local notation "rSS" => rhsSendStep (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (tL := tL) (t := t)
local notation "lSS" => lhsSendStepCoins (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka)

private theorem Y_eq_rhsSendStep (s₁ : GS_VP) (P : Party) (m : M)
    (pair : Option (M × M)) (r : Option CCoins) (isChall : Bool)
    (f : Option (VP × (Header T × E)) → EMc (Option (Header T × E))) (σ : JS)
    (hn : f none = (do abortE; pure none))
    (hs : ∀ st' c, f (some (st', c)) = (do
      modify fun es => { es with g := s₁.record Δ2 P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ isChall }
      pure (some c))) :
    Yc (liftH (vSend Hk s₁ P (s₁.st P) m pair r) >>= f) σ =
      Yc (rSS s₁ P m pair r isChall) σ := by
  unfold rhsSendStep; rw [Y_bind, Y_bind]; congr 1; funext ⟨x, _⟩
  rcases x with _ | ⟨st', c⟩
  · rw [hn]
  · rw [hs]

private theorem Y_startSend_tail_some {σ : JS} (P : Party) (coins : CCoins) (ck' : CG)
    (hck_stP : ck'.st P = (cka.send (rΓ σ P) coins).1) (hck_epP : ck'.epoch P = σ.1.g.epoch P + 1) :
    let c := cka.send (rΓ σ P) coins; let e := σ.1.g.epoch P + 1; let p := prng.up (σ.1.g.st P).root c.2.2
    let γ' : Option Γ := if healEpoch tL + Δcka ≤ e then some c.1 else none
    let h' : CKAState T I := { cache := update σ.1.h.cache e (some (c.2.1, c.2.2)) }
    Yc (liftH (do
      cacheC e (c.2.1, c.2.2)
      if (moP tL t).tH + Δcka ≤ e then
        match ← liftC (CKA.corrQuery P) with | none => return none | some γ => return some (some γ, c.2.1, p.1, fs.initSender p.2)
      else return some (none, c.2.1, p.1, fs.initSender p.2))) (σ.1, ck') =
    pure (some (γ', c.2.1, p.1, fs.initSender p.2), ({ σ.1 with h := h' }, ck')) := by
  intro c e p γ' h'; rw [Y_liftH_bind, Y_cacheC, pure_bind]; dsimp only [moP, Mode.tH, γ']
  by_cases hfin : healEpoch tL + Δcka ≤ e
  · simp only [hfin, ↓reduceIte]; rw [Y_liftH_bind, Y_corrQuery]
    have hfinished : ck'.finished Δcka (healEpoch tL) P = true := by
      unfold CKA.GameState.finished; rw [hck_epP]; exact decide_eq_true hfin
    simp only [hfinished, Bool.or_true, ↓reduceIte, pure_bind, Y_liftH_pure, hck_stP]; rfl
  · simp only [hfin, ↓reduceIte, Y_liftH_pure]; rfl

private theorem sendStep_sim {σ : JS} {s₁ : GS_VP}
    (hI : InvS σ) (P : Party) (m : M) (pair : Option (M × M)) (r : Option CCoins) (isChall : Bool)
    (hep : σ.1.g.epMgmt Δ2 qep P r.isSome = some s₁) (hLD : (polP tL t).leakDoom σ.1.g s₁ = false)
    (hch_ep : isChall = true → s₁.epoch P = t) :
    let sL₁ := projGame ({ σ.1 with g := s₁ }, σ.2)
    let lhs := samIfNecFst r >>= fun coins => pure (lSS sL₁ P m coins isChall)
    let rhs := Yc (rSS s₁ P m pair r isChall) σ
    (DEq lhs ((fun z => (z.1, projGame z.2)) <$> rhs) ∧
      ∀ z ∈ support rhs, InvS z.2 ∧ (PostChall t σ.1.g → PostChall t z.2.1.g) ∧ (isChall = true → PostChall t z.2.1.g)) ∨
    ((∀ z ∈ support rhs, z.2.1.abort = true) ∧ ∀ z ∈ support lhs, DoomFixedB Δ2 tL t z.2) := by
  intro sL₁ lhs rhs
  have hprops := epMgmt_inv_props hI P r.isSome hep
  have hst₁ := hprops.1
  have finish_bind : ∀ (f : CCoins → Option (Header T × E) × JS),
      rhs = (samIfNecFst r >>= fun coins => pure (f coins)) →
      (∀ coins, (f coins).1 = (lSS sL₁ P m coins isChall).1 ∧
        projGame (f coins).2 = (lSS sL₁ P m coins isChall).2 ∧
        InvS (f coins).2 ∧ (PostChall t σ.1.g → PostChall t (f coins).2.1.g) ∧
        (isChall = true → PostChall t (f coins).2.1.g)) →
      DEq lhs ((fun z => (z.1, projGame z.2)) <$> rhs) ∧
        ∀ z ∈ support rhs, InvS z.2 ∧ (PostChall t σ.1.g → PostChall t z.2.1.g) ∧ (isChall = true → PostChall t z.2.1.g) := by
    intro f hrhs hall
    have hmap : ((fun z => (z.1, projGame z.2)) <$> rhs) = lhs := by
      rw [hrhs, map_eq_bind_pure_comp]; dsimp only [lhs]
      simp only [Function.comp_apply, bind_assoc, pure_bind]
      exact bind_congr fun coins => congrArg pure (Prod.ext (hall coins).1 (hall coins).2.1)
    refine ⟨DEq.of_eq hmap.symm, fun z hz => ?_⟩
    rw [hrhs, mem_support_bind_iff] at hz; rcases hz with ⟨coins, _, hzx⟩
    rw [mem_pure_eq hzx]; exact (hall coins).2.2
  by_cases hs : P.sendsIn (σ.1.g.epoch P + 1) = true
  · obtain ⟨hsync, _, _, _, _⟩ := hprops.2.2.2.2.2.2.2.2.2.2.2.2 hs
    have hs_st : (σ.1.g.st P).id.sendsIn ((σ.1.g.st P).tcur + 1) = true := by rw [hI.hid P, hI.htcur P]; exact hs
    have hrhs_base : rhs = (Yc (liftH ((Hk).startSend s₁ P (σ.1.g.epoch P + 1) (σ.1.g.st P).γ (σ.1.g.st P).root r)) σ >>=
        fun z => match z.1 with
        | none => pure (none, ({ z.2.1 with abort := true }, z.2.2))
        | some (γ', T', σ', ss) =>
          let st := σ.1.g.st P; let h : Header T := (st.tcur + 1, some T'); let out := fs.send ss h m
          let st' : VP := { st with tcur := st.tcur + 1, γ := γ', curCkaMsg := some T', root := σ', vS := some out.1 }
          pure (some (h, out.2), ({ z.2.1 with g := s₁.record Δ2 P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, (h, out.2)⟩ isChall }, z.2.2))) := by
      dsimp only [rhs, rhsSendStep]; rw [hst₁]
      have hvS : vSend Hk s₁ P (σ.1.g.st P) m pair r =
          ((Hk).startSend s₁ P ((σ.1.g.st P).tcur + 1) (σ.1.g.st P).γ (σ.1.g.st P).root r >>= fun res =>
            match res with
            | none => pure none
            | some (γ', T', σ', ss) =>
              let h := ((σ.1.g.st P).tcur + 1, some T'); let out := fs.send ss h m
              pure (some ({ σ.1.g.st P with tcur := (σ.1.g.st P).tcur + 1, γ := γ', curCkaMsg := some T', root := σ', vS := some out.1 }, (h, out.2)))) := by
        unfold vSend; simp only [hs_st, ↓reduceIte]; congr 1; funext x; cases x <;> rfl
      rw [hvS, hI.htcur P, Y_bind, Y_liftH_bind, bind_assoc]; congr 1; funext ⟨res, σ₁⟩
      cases res with
      | none => rw [Y_liftH_pure, pure_bind, Y_bind, Y_abortE, pure_bind, Y_pure]
      | some val => rcases val with ⟨γ', T', σ', ss⟩; rw [Y_liftH_pure, pure_bind, Y_bind, Y_modify, pure_bind, Y_pure]
    cases hγ : (σ.1.g.st P).γ with
    | some γ =>
      left
      refine finish_bind (fun coins => aSS σ s₁ P m isChall coins (some (cka.send (rΓ σ P) coins).1) σ.2) ?_ (fun coins => ?_)
      · have hstS : Yc (liftH ((Hk).startSend s₁ P (σ.1.g.epoch P + 1) (σ.1.g.st P).γ (σ.1.g.st P).root r)) σ =
            (samIfNecFst r >>= fun coins =>
              let c := cka.send (rΓ σ P) coins; let p := prng.up (σ.1.g.st P).root c.2.2
              pure (some (some c.1, c.2.1, p.1, fs.initSender p.2),
                ({ σ.1 with h := { cache := update σ.1.h.cache (σ.1.g.epoch P + 1) (some (c.2.1, c.2.2)) } }, σ.2))) := by
          have hrΓ : rΓ σ P = γ := by simp [rΓ, hγ]
          rw [hγ, hrΓ]; cases r with
          | some coins => unfold hooksCKA samIfNecFst; dsimp only; rw [pure_bind, pure_bind, Y_liftH_bind, Y_cacheC, pure_bind, Y_liftH_pure]
          | none => unfold hooksCKA samIfNecFst; dsimp only; rw [Y_liftH_bind, Y_sampleT, map_eq_bind_pure_comp]; simp only [Function.comp_apply, bind_assoc, pure_bind]; congr 1
        rw [hrhs_base, hstS, bind_assoc]; congr 1
      · have h := inv_afterStartSend (prng := prng) (fs := fs) hI P m r.isSome isChall hep hs hch_ep
          coins (some (cka.send (rΓ σ P) coins).1) σ.2 (fun _ => rfl)
          (fun l hl => by
            have hγP := (hI.hγ_some l hl P).1; rw [hγ, Option.isSome_some, eq_comm, decide_eq_true_eq] at hγP
            exact ⟨by simp; omega, by rw [(hI.hγ_some l hl P).2]; omega, rfl⟩)
          hI.hckb rfl rfl (fun hγO => by
            exfalso; cases htL : tL with
            | none => have := hI.hγ_none htL P.other; simp [hγO] at this
            | some l =>
              have h1 := (hI.hγ_some l htL P).1; have h2 := (hI.hγ_some l htL P.other).1
              rw [← hsync, ← h1] at h2; simp [hγ, hγO] at h2)
        exact ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1, h.2⟩
    | none =>
      have ⟨l, hl⟩ : ∃ l, tL = some l := by
        cases htL : tL with | none => have := hI.hγ_none htL P; simp [hγ] at this | some l => exact ⟨l, rfl⟩
      have hγP := (hI.hγ_some l hl P).1; have hepP := (hI.hγ_some l hl P).2; have hepO := (hI.hγ_some l hl P.other).2
      rw [hγ, Option.isSome_none, eq_comm, decide_eq_false_iff_not] at hγP
      have hck_epP : σ.2.epoch P = σ.1.g.epoch P := by rw [hepP]; omega
      have hck_epO : σ.2.epoch P.other = σ.1.g.epoch P := by rw [hepO, ← hsync]; omega
      have hcanSend : σ.2.canSend P = true := by unfold CKA.GameState.canSend; rw [hck_epP, hck_epO]; simp [hs]
      have hrΓ_P : rΓ σ P = σ.2.st P := by simp [rΓ, hγ]
      have hall_none : ∀ coins : CCoins,
          let c := cka.send (rΓ σ P) coins
          let γ' : Option Γ := if healEpoch tL + Δcka ≤ σ.1.g.epoch P + 1 then some c.1 else none
          let res := aSS σ s₁ P m isChall coins γ' (σ.2.afterSend P c.1 c.2.1)
          res.1 = (lSS sL₁ P m coins isChall).1 ∧
          projGame res.2 = (lSS sL₁ P m coins isChall).2 ∧
          InvS res.2 ∧ (PostChall t σ.1.g → PostChall t res.2.1.g) ∧ (isChall = true → PostChall t res.2.1.g) := fun coins => by
        intro c γ'
        have h := inv_afterStartSend (prng := prng) (fs := fs) hI P m r.isSome isChall hep hs hch_ep
          coins γ' (σ.2.afterSend P c.1 c.2.1) (fun hn => by rw [hl] at hn; cases hn)
          (fun _ _ => ⟨by dsimp only [γ']; split <;> rename_i h <;> simp [h],
            by simp only [CKA.GameState.afterSend, update_self, hck_epP]; omega,
            by simp [CKA.GameState.afterSend, party_other_ne P]⟩)
          hI.hckb (by simp [CKA.GameState.afterSend, party_other_ne P])
          (by dsimp only [γ', CKA.GameState.afterSend, c]; split <;> simp) (fun _ => rfl)
        exact ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1, h.2⟩
      cases r with
      | none =>
        left
        refine finish_bind (fun coins => let c := cka.send (rΓ σ P) coins;
          aSS σ s₁ P m isChall coins
            (if healEpoch tL + Δcka ≤ σ.1.g.epoch P + 1 then some c.1 else none) (σ.2.afterSend P c.1 c.2.1)) ?_ hall_none
        have hstN : Yc (liftH ((Hk).startSend s₁ P (σ.1.g.epoch P + 1) (σ.1.g.st P).γ (σ.1.g.st P).root none)) σ =
            ($ᵗ CCoins >>= fun coins =>
              let c := cka.send (rΓ σ P) coins; let e := σ.1.g.epoch P + 1; let p := prng.up (σ.1.g.st P).root c.2.2
              pure (some (if healEpoch tL + Δcka ≤ e then some c.1 else none, c.2.1, p.1, fs.initSender p.2),
                ({ σ.1 with h := { cache := update σ.1.h.cache e (some (c.2.1, c.2.2)) } }, σ.2.afterSend P c.1 c.2.1))) := by
          rw [hγ]; unfold hooksCKA; dsimp only
          split <;> rename_i he
          · change σ.1.g.epoch P + 1 = healEpoch tL at he
            rw [Y_liftH_bind, Y_challQuery P σ hcanSend hI.hckb (by rw [hck_epP]; exact he), bind_assoc]
            exact bind_congr fun coins => by
              simp only [pure_bind, ← hrΓ_P]
              exact Y_startSend_tail_some P coins _
                (by simp [CKA.GameState.afterSend]) (by simp [CKA.GameState.afterSend, hck_epP])
          · change σ.1.g.epoch P + 1 ≠ healEpoch tL at he
            rw [Y_liftH_bind, Y_sendQuery P σ hcanSend (by rw [hck_epP]; exact he), bind_assoc]
            exact bind_congr fun coins => by
              simp only [pure_bind, ← hrΓ_P]
              exact Y_startSend_tail_some P coins _
                (by simp [CKA.GameState.afterSend]) (by simp [CKA.GameState.afterSend, hck_epP])
        rw [hrhs_base, hstN, bind_assoc]; rfl
      | some coins =>
        by_cases hbad_cka : σ.1.g.epoch P + 1 + 2 ≤ healEpoch tL
        · left
          refine finish_bind (fun coins => let c := cka.send (rΓ σ P) coins;
            aSS σ s₁ P m isChall coins
              (if healEpoch tL + Δcka ≤ σ.1.g.epoch P + 1 then some c.1 else none) (σ.2.afterSend P c.1 c.2.1)) ?_ hall_none
          have hstB : Yc (liftH ((Hk).startSend s₁ P (σ.1.g.epoch P + 1) (σ.1.g.st P).γ (σ.1.g.st P).root (some coins))) σ =
              (let c := cka.send (rΓ σ P) coins; let e := σ.1.g.epoch P + 1; let p := prng.up (σ.1.g.st P).root c.2.2
               pure (some (if healEpoch tL + Δcka ≤ e then some c.1 else none, c.2.1, p.1, fs.initSender p.2),
                 ({ σ.1 with h := { cache := update σ.1.h.cache e (some (c.2.1, c.2.2)) } }, σ.2.afterSend P c.1 c.2.1))) := by
            rw [hγ]; unfold hooksCKA; dsimp only
            rw [Y_liftH_bind, Y_sendBadQuery P coins σ hcanSend (by rw [hck_epP]; exact hbad_cka)]
            simp only [pure_bind, ← hrΓ_P]
            exact Y_startSend_tail_some P coins _
              (by simp [CKA.GameState.afterSend]) (by simp [CKA.GameState.afterSend, hck_epP])
          rw [hrhs_base, hstB, pure_bind]; rfl
        · right
          have hfail : Yc (liftH ((Hk).startSend s₁ P (σ.1.g.epoch P + 1) (σ.1.g.st P).γ (σ.1.g.st P).root (some coins))) σ = pure (none, σ) := by
            rw [hγ]; unfold hooksCKA; dsimp only; rw [Y_liftH_bind, Y_liftC]
            simp [CKA.sendWithAdversaryCoinsQuery, implC, CKA.oracleImpl, CKA.sendWithAdversaryCoinsImpl,
              hcanSend, hck_epP, Nat.lt_of_not_le hbad_cka, Y_liftH_pure]
          have hrhs : rhs = pure (none, ({ σ.1 with abort := true }, σ.2)) := by rw [hrhs_base, hfail, pure_bind]
          refine ⟨fun z hz => by rw [hrhs, support_pure, Set.mem_singleton_iff] at hz; rw [hz], fun z hz => ?_⟩
          dsimp only [lhs, samIfNecFst] at hz; rw [pure_bind, support_pure, Set.mem_singleton_iff] at hz; rw [hz]
          exact doom_of_sendBad_abort hI P l hl hep hs hγ hLD hbad_cka rfl rfl
  · left; rw [Bool.not_eq_true] at hs
    have hs₁_eq := hprops.2.2.2.2.2.2.2.2.2.2.2.1 hs; subst s₁
    have hs_st : (σ.1.g.st P).id.sendsIn ((σ.1.g.st P).tcur + 1) = false := by rw [hI.hid P, hI.htcur P]; exact hs
    have hs_stL : ((projGame σ).st P).id.sendsIn (((projGame σ).st P).tcur + 1) = false := by
      dsimp only [projGame, projParty, realParty]; rw [hI.hid P, hI.htcur P]; exact hs
    let out := sendSameEpoch (fs := fs) (σ.1.g.st P) m; let outL := sendSameEpoch (fs := fs) ((projGame σ).st P) m
    let rec_m : SM.Record M (Header T × E) := ⟨⟨P, σ.1.g.epoch P, σ.1.g.idx P + 1⟩, m, out.2⟩
    let σ' : JS := ({ σ.1 with g := σ.1.g.record Δ2 P out.1 rec_m isChall }, σ.2)
    have hrhs : rhs = pure (some out.2, σ') := by
      have hvS : vSend Hk σ.1.g P (σ.1.g.st P) m pair r = pure (some out) := by
        unfold vSend hooksCKA; simp only [hs_st, Bool.false_eq_true, ↓reduceIte, pure_bind]; dsimp only [out, sendSameEpoch]; cases (σ.1.g.st P).vS <;> rfl
      dsimp only [rhs, rhsSendStep]; rw [hvS, Y_bind, Y_liftH_pure, pure_bind, Y_bind, Y_modify, pure_bind, Y_pure]
    have hlhs : lhs = (samIfNecFst r >>= fun _ =>
        pure (some outL.2, (projGame σ).record Δ2 P outL.1 ⟨⟨P, (projGame σ).epoch P, (projGame σ).idx P + 1⟩, m, outL.2⟩ isChall)) := by
      dsimp only [lhs, lhsSendStepCoins, sL₁]; refine bind_congr fun coins => ?_
      have hsE : send cka prng fs ((projGame σ).st P) m coins = outL := by
        unfold send; simp only [hs_stL, Bool.false_eq_true, ↓reduceIte]; dsimp only [outL, sendSameEpoch]; cases ((projGame σ).st P).vS <;> rfl
      rw [hsE]
    obtain ⟨hout_c, hproj, hI', hpc1, hpc2⟩ := inv_record_not_sendsIn hI P m isChall hs hch_ep
    rw [hrhs, hlhs, map_pure, hproj, hout_c]
    exact ⟨DEq.bind_const _ _, fun z hz => by rw [mem_pure_eq hz]; exact ⟨hI', hpc1, hpc2⟩⟩

private theorem step_transmit (q : Party × M × Option CCoins) {σ : JS} (hI : InvS σ) :
    (DEq ((iPs (.inr (.inl (.inl (.inl (.inl q)))))).run (projGame σ))
         ((fun r => (r.1, projGame r.2)) <$> Yc (iEc (.inr (.inl (.inl (.inl (.inl q)))))) σ) ∧
       ∀ r ∈ support (Yc (iEc (.inr (.inl (.inl (.inl (.inl q)))))) σ),
         InvS r.2 ∧ (PostChall t σ.1.g → PostChall t r.2.1.g)) ∨
    ((∀ r ∈ support (Yc (iEc (.inr (.inl (.inl (.inl (.inl q)))))) σ), r.2.1.abort = true) ∧
      ∀ z ∈ support ((iPs (.inr (.inl (.inl (.inl (.inl q)))))).run (projGame σ)),
        DoomFixedB Δ2 tL t z.2 ∨ (DoomD2 Δ2 t z.2 ∧ ¬ PostChall t σ.1.g)) := by
  rcases q with ⟨P, m, r⟩
  change (DEq ((SM.transmitImpl (scheme cka prng fs lam) Δ2 qep (P, m, r)).run (projGame σ))
      ((fun z => (z.1, projGame z.2)) <$> Yc (transmitE Hk Δ2 qep (polP tL t) (P, m, r)) σ) ∧
      ∀ z ∈ support (Yc (transmitE Hk Δ2 qep (polP tL t) (P, m, r)) σ), _) ∨
    ((∀ z ∈ support (Yc (transmitE Hk Δ2 qep (polP tL t) (P, m, r)) σ), _) ∧
      ∀ z ∈ support ((SM.transmitImpl (scheme cka prng fs lam) Δ2 qep (P, m, r)).run (projGame σ)), _)
  have hab := hI.habort; have hwin : (projGame σ).win = σ.1.g.win := rfl
  simp only [SM.transmitImpl, transmitE, run_bind, run_get, Y_bind, Y_get, pure_bind, hab, Bool.false_or, hwin]
  by_cases hw : σ.1.g.win = true
  · left; simp only [hw, ↓reduceIte, run_pure, Y_pure]; exact step_pure hI id
  · rw [Bool.not_eq_true] at hw
    simp only [hw, Bool.false_eq_true, ↓reduceIte, run_bind, run_monadLift, monadLift_self]
    rw [samIfNec_eq_bind r]
    simp only [bind_assoc, pure_bind, epMgmt_projGame Δ2 qep P r.isSome σ]
    cases hep : σ.1.g.epMgmt Δ2 qep P r.isSome with
    | none =>
      left; simp only [Option.map_none, run_pure, Y_pure, map_pure]
      exact ⟨DEq.bind_const _ _, fun z hz => by rw [mem_pure_eq hz]; exact ⟨hI, id⟩⟩
    | some s₁ =>
      simp only [Option.map_some, run_bind, run_set, pure_bind, run_pure]
      by_cases hLD : (polP tL t).leakDoom σ.1.g s₁ = true
      · right; simp only [hLD, ↓reduceIte, Y_bind, Y_abortE, pure_bind, Y_pure]
        refine ⟨fun z hz => by rw [mem_pure_eq hz], fun z hz => ?_⟩
        rw [mem_support_bind_iff] at hz; rcases hz with ⟨_, _, hzx⟩
        rw [mem_pure_eq hzx]
        exact (doom_of_epMgmt_leakDoom hI P r.isSome hep hLD rfl rfl).1
      · rw [Bool.not_eq_true] at hLD; simp only [hLD, Bool.false_eq_true, ↓reduceIte]
        rw [Y_eq_rhsSendStep s₁ P m none r false _ σ rfl (fun _ _ => rfl)]
        rcases sendStep_sim (prng := prng) (fs := fs) hI P m none r false hep hLD (fun h => by cases h) with
          ⟨hdeq, hsupp⟩ | ⟨hab_s, hdoom_s⟩
        · exact Or.inl ⟨hdeq, fun z hz => ⟨(hsupp z hz).1, (hsupp z hz).2.1⟩⟩
        · exact Or.inr ⟨hab_s, fun z hz => Or.inl (hdoom_s z hz)⟩

private theorem step_chall_ok (P : Party) (m₀ m₁ : M) (r : Option CCoins) {σ : JS}
    {s₁ : GS_VP} (hI : InvS σ) (hwin_b : σ.1.g.win = false)
    (hep : σ.1.g.epMgmt Δ2 qep P r.isSome = some s₁)
    (hguard : (!s₁.safeCh Δ2 P || !(SM.Config.priv (Msg := M) t).challAllowedIn (s₁.epoch P)) = false) :
    (DEq ((iPs (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run (projGame σ))
         ((fun r => (r.1, projGame r.2)) <$> Yc (iEc (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) σ) ∧
       ∀ z ∈ support (Yc (iEc (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) σ),
         InvS z.2 ∧ PostChall t z.2.1.g) ∨
    ((∀ z ∈ support (Yc (iEc (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) σ), z.2.1.abort = true) ∧
      ∀ z ∈ support ((iPs (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run (projGame σ)),
        DoomFixedB Δ2 tL t z.2) := by
  change (DEq ((SM.challImpl (scheme cka prng fs lam) Δ2 qep pCfg (P, m₀, m₁, r)).run (projGame σ))
      ((fun r => (r.1, projGame r.2)) <$> Yc (challE Hk Δ2 qep pCfg (polP tL t) (P, m₀, m₁, r)) σ) ∧
      ∀ z ∈ support (Yc (challE Hk Δ2 qep pCfg (polP tL t) (P, m₀, m₁, r)) σ), _) ∨
    ((∀ z ∈ support (Yc (challE Hk Δ2 qep pCfg (polP tL t) (P, m₀, m₁, r)) σ), _) ∧
      ∀ z ∈ support ((SM.challImpl (scheme cka prng fs lam) Δ2 qep pCfg (P, m₀, m₁, r)).run (projGame σ)), _)
  have hab := hI.habort; have hwin : (projGame σ).win = false := hwin_b; have hb : (projGame σ).b = σ.1.g.b := rfl
  have hsafe : s₁.safeCh Δ2 P = true := by revert hguard; cases s₁.safeCh Δ2 P <;> simp
  have hep_t : s₁.epoch P = t := by
    have hok : (SM.Config.priv (Msg := M) t).challAllowedIn (s₁.epoch P) = true := by
      revert hguard; cases s₁.safeCh Δ2 P <;> cases (SM.Config.priv (Msg := M) t).challAllowedIn (s₁.epoch P) <;> decide
    simpa [SM.Config.priv] using hok
  have hguardL : (!(projGame ({ σ.1 with g := s₁ }, σ.2)).safeCh Δ2 P ||
      !(SM.Config.priv (Msg := M) t).challAllowedIn ((projGame ({ σ.1 with g := s₁ }, σ.2)).epoch P)) = false := hguard
  simp only [SM.challImpl, challE, run_bind, run_get, Y_bind, Y_get, pure_bind, hab, Bool.false_or,
    hwin, hwin_b, Bool.false_eq_true, ↓reduceIte, run_monadLift, monadLift_self]
  rw [samIfNec_eq_bind r]
  simp only [bind_assoc, pure_bind, epMgmt_projGame Δ2 qep P r.isSome σ, hep, Option.map_some, hguard, hguardL,
    Bool.false_eq_true, ↓reduceIte, hb, run_bind, run_set, run_pure]
  by_cases hLD : (polP tL t).leakDoom σ.1.g s₁ = true
  · right; simp only [hLD, ↓reduceIte, Y_bind, Y_abortE, pure_bind, Y_pure]
    refine ⟨fun z hz => by rw [mem_pure_eq hz], fun z hz => ?_⟩
    rw [mem_support_bind_iff] at hz; rcases hz with ⟨_, _, hzx⟩
    rw [mem_pure_eq hzx]
    exact (doom_of_epMgmt_leakDoom hI P r.isSome hep hLD rfl rfl).2 hsafe hep_t
  · rw [Bool.not_eq_true] at hLD; simp only [hLD, Bool.false_eq_true, ↓reduceIte]
    set m := ((SM.Config.priv (Msg := M) t).challMsg (s₁.epoch P)).getD (if σ.1.g.b = true then m₁ else m₀)
    rw [Y_eq_rhsSendStep s₁ P m (some (m₀, m₁)) r true _ σ rfl (fun _ _ => rfl)]
    rcases sendStep_sim (prng := prng) (fs := fs) hI P m (some (m₀, m₁)) r true hep hLD (fun _ => hep_t) with
      ⟨hdeq, hsupp⟩ | ⟨hab_s, hdoom_s⟩
    · exact Or.inl ⟨hdeq, fun z hz => ⟨(hsupp z hz).1, (hsupp z hz).2.2 rfl⟩⟩
    · exact Or.inr ⟨hab_s, hdoom_s⟩

private theorem step_chall_noop (P : Party) (m₀ m₁ : M) (r : Option CCoins) {σ : JS} (hI : InvS σ)
    (hnoop : σ.1.g.win = true ∨ σ.1.g.epMgmt Δ2 qep P r.isSome = none ∨
      ∃ s₁, σ.1.g.epMgmt Δ2 qep P r.isSome = some s₁ ∧
        (!s₁.safeCh Δ2 P || !(SM.Config.priv (Msg := M) t).challAllowedIn (s₁.epoch P)) = true) :
    DEq ((SM.challImpl (scheme cka prng fs lam) Δ2 qep pCfg (P, m₀, m₁, r)).run (projGame σ))
        (pure (none, projGame σ)) ∧
    Yc (challE Hk Δ2 qep pCfg (polP tL t) (P, m₀, m₁, r)) σ = pure (none, σ) := by
  have hab := hI.habort; have hwin : (projGame σ).win = σ.1.g.win := rfl
  by_cases hw : σ.1.g.win = true
  · constructor
    · simp only [SM.challImpl, run_bind, run_get, pure_bind, hwin, hw, ↓reduceIte, run_pure]; exact DEq.refl _
    · simp only [challE, Y_bind, Y_get, pure_bind, hab, hw, Bool.or_true, ↓reduceIte, Y_pure]
  · rw [Bool.not_eq_true] at hw
    rcases hnoop with hw' | hep | ⟨s₁, hep, hguard⟩
    · exact absurd hw' (by rw [hw]; decide)
    · constructor
      · simp only [SM.challImpl, run_bind, run_get, pure_bind, hwin, hw, Bool.false_eq_true, ↓reduceIte,
          run_monadLift, monadLift_self]; rw [samIfNec_eq_bind r]
        simp only [bind_assoc, pure_bind, epMgmt_projGame Δ2 qep P r.isSome σ, hep, Option.map_none, run_pure]
        exact DEq.bind_const _ _
      · simp only [challE, Y_bind, Y_get, pure_bind, hab, hw, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hep, Y_pure]
    · have hguardL : (!(projGame ({ σ.1 with g := s₁ }, σ.2)).safeCh Δ2 P ||
          !(SM.Config.priv (Msg := M) t).challAllowedIn ((projGame ({ σ.1 with g := s₁ }, σ.2)).epoch P)) = true := hguard
      constructor
      · simp only [SM.challImpl, run_bind, run_get, pure_bind, hwin, hw, Bool.false_eq_true, ↓reduceIte,
          run_monadLift, monadLift_self]; rw [samIfNec_eq_bind r]
        simp only [bind_assoc, pure_bind, epMgmt_projGame Δ2 qep P r.isSome σ, hep, Option.map_some, hguardL, ↓reduceIte, run_pure]
        exact DEq.bind_const _ _
      · simp only [challE, Y_bind, Y_get, pure_bind, hab, hw, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hep, hguard, Y_pure]

private theorem step_chall (q : Party × M × M × Option CCoins) {σ : JS} (hI : InvS σ) :
    (DEq ((iPs (.inr (.inl (.inl (.inl (.inr q)))))).run (projGame σ))
         ((fun r => (r.1, projGame r.2)) <$> Yc (iEc (.inr (.inl (.inl (.inl (.inr q)))))) σ) ∧
       ∀ r ∈ support (Yc (iEc (.inr (.inl (.inl (.inl (.inr q)))))) σ),
         InvS r.2 ∧ (PostChall t σ.1.g → PostChall t r.2.1.g)) ∨
    ((∀ r ∈ support (Yc (iEc (.inr (.inl (.inl (.inl (.inr q)))))) σ), r.2.1.abort = true) ∧
      ∀ z ∈ support ((iPs (.inr (.inl (.inl (.inl (.inr q)))))).run (projGame σ)), DoomFixedB Δ2 tL t z.2) := by
  rcases q with ⟨P, m₀, m₁, r⟩
  have ofNoop : (σ.1.g.win = true ∨ σ.1.g.epMgmt Δ2 qep P r.isSome = none ∨
      ∃ s₁, σ.1.g.epMgmt Δ2 qep P r.isSome = some s₁ ∧
        (!s₁.safeCh Δ2 P || !(SM.Config.priv (Msg := M) t).challAllowedIn (s₁.epoch P)) = true) →
      (DEq ((iPs (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run (projGame σ))
           ((fun z => (z.1, projGame z.2)) <$> Yc (iEc (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) σ) ∧
         ∀ z ∈ support (Yc (iEc (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) σ),
           InvS z.2 ∧ (PostChall t σ.1.g → PostChall t z.2.1.g)) ∨
      ((∀ z ∈ support (Yc (iEc (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) σ), z.2.1.abort = true) ∧
        ∀ z ∈ support ((iPs (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run (projGame σ)), DoomFixedB Δ2 tL t z.2) := fun h => by
    obtain ⟨hL, hR⟩ := step_chall_noop (prng := prng) (fs := fs) (lam := lam) P m₀ m₁ r hI h
    left
    change DEq ((SM.challImpl (scheme cka prng fs lam) Δ2 qep pCfg (P, m₀, m₁, r)).run (projGame σ))
      ((fun z => (z.1, projGame z.2)) <$> Yc (challE Hk Δ2 qep pCfg (polP tL t) (P, m₀, m₁, r)) σ) ∧
      ∀ z ∈ support (Yc (challE Hk Δ2 qep pCfg (polP tL t) (P, m₀, m₁, r)) σ),
        InvS z.2 ∧ (PostChall t σ.1.g → PostChall t z.2.1.g)
    rw [hR, map_pure]
    exact ⟨hL, fun z hz => by rw [mem_pure_eq hz]; exact ⟨hI, id⟩⟩
  by_cases hw : σ.1.g.win = true
  · exact ofNoop (Or.inl hw)
  · rw [Bool.not_eq_true] at hw
    cases hep : σ.1.g.epMgmt Δ2 qep P r.isSome with
    | none => exact ofNoop (Or.inr (Or.inl hep))
    | some s₁ =>
      by_cases hguard : (!s₁.safeCh Δ2 P || !(SM.Config.priv (Msg := M) t).challAllowedIn (s₁.epoch P)) = true
      · exact ofNoop (Or.inr (Or.inr ⟨s₁, hep, hguard⟩))
      · rw [Bool.not_eq_true] at hguard
        rcases step_chall_ok (prng := prng) (fs := fs) (lam := lam) P m₀ m₁ r hI hw hep hguard with ⟨hdeq, hsupp⟩ | hbad
        · exact Or.inl ⟨hdeq, fun z hz => ⟨(hsupp z hz).1, fun _ => (hsupp z hz).2⟩⟩
        · exact Or.inr hbad

/-! ### Adversary simulation and main proof -/

private theorem deq_doomFixedB_abort {α : Type} (b : Bool)
    (xL : ProbComp (α × GS_RP)) (xR : ProbComp (α × JS)) (k : α → SchemeAdversary Γ T Sig SS RS M CCoins E)
    (hdoom : ∀ z ∈ support xL, DoomFixedB Δ2 tL t z.2) (hab : ∀ r ∈ support xR, r.2.1.abort = true) :
    DEq (xL >>= fun z => (simulateQ iPs (k z.1)).run z.2 >>= privEnd Δ2 tL t b)
        (xR >>= fun r => Yc (simulateQ iEc (k r.1)) r.2 >>= cEnd b) :=
  ((DEq.bind_right_supp xL (g := fun _ => uB) fun z hz =>
    deq_privEnd_of_doomFixedB b (k z.1) (hdoom z hz)).trans (DEq.bind_const _ _)).trans
    ((DEq.bind_right_supp xR (g := fun _ => uB) fun r hr =>
      deq_ckaEnd_of_abort b (k r.1) (hab r hr)).trans (DEq.bind_const _ _)).symm

private theorem sim_postChall (b : Bool) (oa : SchemeAdversary Γ T Sig SS RS M CCoins E)
    {σ : JS} (hI : InvS σ) (hpc : PostChall t σ.1.g) :
    DEq ((simulateQ iPs oa).run (projGame σ) >>= privEnd Δ2 tL t b)
        (Yc (simulateQ iEc oa) σ >>= cEnd b) := by
  induction oa using OracleComp.inductionOn generalizing σ with
  | pure x =>
    simp only [simulateQ_pure, run_pure, Y_pure, pure_bind]
    exact DEq.of_eq (by simp [ckaEnd, privEnd, projGame, canon, hI.habort])
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, run_bind, Y_bind, bind_assoc]
    have hstep :
        (DEq ((iPs q).run (projGame σ)) ((fun r => (r.1, projGame r.2)) <$> Yc (iEc q) σ) ∧
          ∀ r ∈ support (Yc (iEc q) σ), InvS r.2 ∧ PostChall t r.2.1.g) ∨
        ((∀ r ∈ support (Yc (iEc q) σ), r.2.1.abort = true) ∧
          ∀ z ∈ support ((iPs q).run (projGame σ)), DoomFixedB Δ2 tL t z.2) := by
      rcases q with n | ((((q | q) | ⟨P, c⟩) | ⟨P, c⟩) | P)
      · obtain ⟨h1, h2⟩ := step_coin (prng := prng) (fs := fs) (lam := lam) (qep := qep) n hI
        exact Or.inl ⟨h1, fun r hr => ⟨(h2 r hr).1, (h2 r hr).2 hpc⟩⟩
      · rcases step_transmit (prng := prng) (fs := fs) (lam := lam) (qep := qep) q hI with ⟨h1, h2⟩ | ⟨ha, hd⟩
        · exact Or.inl ⟨h1, fun r hr => ⟨(h2 r hr).1, (h2 r hr).2 hpc⟩⟩
        · exact Or.inr ⟨ha, fun z hz => (hd z hz).elim id (fun ⟨_, hnpc⟩ => False.elim (hnpc hpc))⟩
      · rcases step_chall (prng := prng) (fs := fs) (lam := lam) (qep := qep) q hI with ⟨h1, h2⟩ | hbad
        · exact Or.inl ⟨h1, fun r hr => ⟨(h2 r hr).1, (h2 r hr).2 hpc⟩⟩
        · exact Or.inr hbad
      · obtain ⟨h1, h2⟩ := step_deliver (prng := prng) (fs := fs) (lam := lam) (qep := qep) P c hI
        exact Or.inl ⟨h1, fun r hr => ⟨(h2 r hr).1, (h2 r hr).2 hpc⟩⟩
      · obtain ⟨h1, h2⟩ := step_inject (prng := prng) (fs := fs) (lam := lam) (qep := qep) P c hI
        exact Or.inl ⟨h1, fun r hr => ⟨(h2 r hr).1, (h2 r hr).2 hpc⟩⟩
      · rcases step_corr (prng := prng) (fs := fs) (lam := lam) (qep := qep) P hI with ⟨h1, h2⟩ | ⟨ha, hd⟩
        · exact Or.inl ⟨h1, fun r hr => ⟨(h2 r hr).1, (h2 r hr).2 hpc⟩⟩
        · exact Or.inr ⟨ha, fun z hz => (hd z hz).elim id (fun ⟨_, hnpc⟩ => False.elim (hnpc hpc))⟩
    rcases hstep with ⟨hdeq, hsupp⟩ | ⟨hab, hdoom⟩
    · refine (DEq.bind hdeq (fun _ => DEq.refl _)).trans ?_; rw [bind_map_left]
      exact DEq.bind_right_supp _ (fun r hr => ih r.1 (hsupp r hr).1 (hsupp r hr).2)
    · exact deq_doomFixedB_abort b _ _ k hdoom hab

private theorem Y_liftH_σWithB {α : Type} (x : CHMc α) (σ : JS) (b : Bool) :
    Yc (liftH x) (σWithB σ b) = Prod.map id (fun σ' => σWithB σ' b) <$> Yc (liftH x) σ := by
  simp only [Y, liftH_run, σWithB, simulateQ_bind, run_bind, simulateQ_pure,
    run_pure, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]; rfl

private theorem Y_commitE_σWithB (s : GS_VP) (P : Party) (old new : VP)
    (pos : SM.Pos) (σ : JS) (b : Bool) :
    Yc (commitE Hk (gsWithB s b) P old new pos) (σWithB σ b) =
      Prod.map (Option.map (fun s' => gsWithB s' b)) (fun σ' => σWithB σ' b) <$>
        Yc (commitE Hk s P old new pos) σ := by
  have hhk : (Hk).commit ((gsWithB s b).accept P new pos) P old new = (Hk).commit (s.accept P new pos) P old new := rfl
  unfold commitE; dsimp only
  rw [Y_bind, Y_bind, hhk, Y_liftH_σWithB, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  simp only [Function.comp_apply, bind_assoc, pure_bind]
  congr 1; funext ⟨r₁, σ₁⟩; dsimp only [Prod.map_apply, id_eq]
  cases r₁ with
  | none => simp only [Y_bind, Y_abortE, pure_bind, Y_pure]; rfl
  | some new' => simp only [Y_pure, pure_bind]; rfl

private theorem Y_bind_liftH_σWithB {α β : Type} (x : CHMc α) (f₁ f₂ : α → EMc β) (σ : JS) (b : Bool)
    (hf : ∀ a σ₁, Yc (f₁ a) (σWithB σ₁ b) = Prod.map id (fun σ' => σWithB σ' b) <$> Yc (f₂ a) σ₁) :
    Yc (liftH x >>= f₁) (σWithB σ b) = Prod.map id (fun σ' => σWithB σ' b) <$> Yc (liftH x >>= f₂) σ := by
  rw [Y_bind, Y_bind, Y_liftH_σWithB, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  simp only [Function.comp_apply, bind_assoc, pure_bind]
  exact bind_congr fun ⟨a, σ₁⟩ => by simp only [Prod.map_apply, id_eq, hf a σ₁, map_eq_bind_pure_comp]

private theorem Y_bind_commitE_σWithB {β : Type} (s : GS_VP) (P : Party) (old new : VP) (pos : SM.Pos)
    (f₁ f₂ : Option GS_VP → EMc β) (σ₁ : JS) (b : Bool)
    (hnone : ∀ σ₂, Yc (f₁ none) (σWithB σ₂ b) = Prod.map id (fun σ' => σWithB σ' b) <$> Yc (f₂ none) σ₂)
    (hsome : ∀ s₁ σ₂, Yc (f₁ (some (gsWithB s₁ b))) (σWithB σ₂ b) =
      Prod.map id (fun σ' => σWithB σ' b) <$> Yc (f₂ (some s₁)) σ₂) :
    Yc (commitE Hk (gsWithB s b) P old new pos >>= f₁) (σWithB σ₁ b) =
      Prod.map id (fun σ' => σWithB σ' b) <$> Yc (commitE Hk s P old new pos >>= f₂) σ₁ := by
  rw [Y_bind, Y_bind, Y_commitE_σWithB, map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  simp only [Function.comp_apply, bind_assoc, pure_bind]
  refine bind_congr fun ⟨w₁, σ₂⟩ => ?_; dsimp only [Prod.map_apply]
  cases w₁ with
  | none => simp only [Option.map_none, hnone σ₂, map_eq_bind_pure_comp]
  | some s₁ => simp only [Option.map_some, hsome s₁ σ₂, map_eq_bind_pure_comp]

private theorem Y_implEc_σWithB (q : (SMS).Domain) (σ : JS) (b : Bool)
    (hnc : ∀ P m₀ m₁ r, q ≠ .inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) :
    Yc (iEc q) (σWithB σ b) = Prod.map id (fun σ' => σWithB σ' b) <$> Yc (iEc q) σ := by
  rcases q with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · change Yc (coinsE n) (σWithB σ b) = _ <$> Yc (coinsE n) σ; rw [Y_coinsE, Y_coinsE, Functor.map_map]; rfl
  · change Yc (transmitE Hk Δ2 qep (polP tL t) (P, m, r)) (σWithB σ b) =
      Prod.map id (fun σ' => σWithB σ' b) <$> Yc (transmitE Hk Δ2 qep (polP tL t) (P, m, r)) σ
    unfold transmitE; simp only [Y_bind, Y_get, pure_bind]
    have hab : (σWithB σ b).1.abort = σ.1.abort := rfl; have hw : (σWithB σ b).1.g.win = σ.1.g.win := rfl
    rw [hab, hw]; split; · simp [Y_pure]
    have hep : (σWithB σ b).1.g.epMgmt Δ2 qep P r.isSome = (σ.1.g.epMgmt Δ2 qep P r.isSome).map (fun s' => gsWithB s' b) :=
      epMgmt_gsWithB σ.1.g Δ2 qep P r.isSome b
    rw [hep]
    cases σ.1.g.epMgmt Δ2 qep P r.isSome with
    | none => simp [Y_pure]
    | some s₁ =>
      simp only [Option.map_some]
      have hLD : (polP tL t).leakDoom (σWithB σ b).1.g (gsWithB s₁ b) = (polP tL t).leakDoom σ.1.g s₁ := rfl
      rw [hLD]; split
      · simp only [Y_bind, Y_abortE, pure_bind, Y_pure, map_pure]; rfl
      · exact Y_bind_liftH_σWithB _ _ _ σ b fun z₁ σ₁ => by
          rcases z₁ with _ | ⟨st', c⟩
          · simp only [Y_bind, Y_abortE, pure_bind, Y_pure, map_pure]; rfl
          · simp only [Y_bind, Y_modify, pure_bind, Y_pure, map_pure]; rfl
  · exact absurd rfl (hnc P m₀ m₁ r)
  · change Yc (deliverE Hk fs.maxSkip pCfg (P, c)) (σWithB σ b) =
      Prod.map id (fun σ' => σWithB σ' b) <$> Yc (deliverE Hk fs.maxSkip pCfg (P, c)) σ
    unfold deliverE; simp only [Y_bind, Y_get, pure_bind]
    have hab : (σWithB σ b).1.abort = σ.1.abort := rfl; have hw : (σWithB σ b).1.g.win = σ.1.g.win := rfl
    rw [hab, hw]; split; · simp [Y_pure]
    have htr : (σWithB σ b).1.g.inTransit P.other c = σ.1.g.inTransit P.other c := rfl
    rw [htr]; cases σ.1.g.inTransit P.other c with
    | none => simp [Y_pure]
    | some rec =>
      dsimp only
      exact Y_bind_liftH_σWithB _ _ _ σ b fun z₁ σ₁ => by
        rcases z₁ with _ | _ | ⟨st', t', i', m'⟩
        · simp only [Y_bind, Y_abortE, pure_bind, Y_pure, map_pure]; rfl
        · simp only [SM.Config.priv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Y_pure, map_pure]; rfl
        · exact Y_bind_commitE_σWithB σ.1.g P (σ.1.g.st P) st' rec.pos _ _ σ₁ b
            (fun _ => by simp only [Y_pure, map_pure]; rfl)
            (fun _ _ => by
              have hch : (σWithB σ b).1.g.chall = σ.1.g.chall := rfl
              simp only [SM.Config.priv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Y_bind, Y_modify, pure_bind, Y_pure, map_pure, hch]; rfl)
  · change Yc (injectE Hk Δ2 qep pCfg (P, c)) (σWithB σ b) =
      Prod.map id (fun σ' => σWithB σ' b) <$> Yc (injectE Hk Δ2 qep pCfg (P, c)) σ
    unfold injectE; simp only [Y_bind, Y_get, pure_bind]
    have hguard : ((σWithB σ b).1.abort || (σWithB σ b).1.g.win || ((σWithB σ b).1.g.inTransit P.other c).isSome ||
        !(σWithB σ b).1.g.safeInj Δ2) = (σ.1.abort || σ.1.g.win || (σ.1.g.inTransit P.other c).isSome || !σ.1.g.safeInj Δ2) := rfl
    rw [hguard]; split; · simp [Y_pure]
    exact Y_bind_liftH_σWithB _ _ _ σ b fun z₁ σ₁ => by
      rcases z₁ with _ | _ | ⟨st', t', i', m'⟩
      · simp only [Y_bind, Y_abortE, pure_bind, Y_pure, map_pure]; rfl
      · simp only [Y_pure, map_pure]; rfl
      · dsimp only; split
        · simp only [Y_pure, map_pure]; rfl
        · have htriv : (σWithB σ b).1.g.trivial Δ2 ⟨P.other, t', i'⟩ = σ.1.g.trivial Δ2 ⟨P.other, t', i'⟩ := rfl
          rw [htriv]; split
          · exact Y_bind_commitE_σWithB σ.1.g P (σ.1.g.st P) st' ⟨P.other, t', i'⟩ _ _ σ₁ b
              (fun _ => by simp only [Y_pure, map_pure]; rfl)
              (fun _ _ => by simp only [Y_bind, Y_modify, pure_bind, Y_pure, map_pure]; rfl)
          · simp only [SM.Config.priv, Bool.false_eq_true, ↓reduceIte, Y_pure, map_pure]; rfl
  · change Yc (corrE Hk (polP tL t) P) (σWithB σ b) =
      Prod.map id (fun σ' => σWithB σ' b) <$> Yc (corrE Hk (polP tL t) P) σ
    unfold corrE; simp only [Y_bind, Y_get, pure_bind]
    have hguard : ((σWithB σ b).1.abort || (σWithB σ b).1.g.win || !(σWithB σ b).1.g.corrAllowed P) =
        (σ.1.abort || σ.1.g.win || !σ.1.g.corrAllowed P) := rfl
    rw [hguard]; split; · simp [Y_pure]
    have hdoom : ((polP tL t).leakDoom (σWithB σ b).1.g ((σWithB σ b).1.g.afterCorr P) || (polP tL t).corrDoom (σWithB σ b).1.g P) =
        ((polP tL t).leakDoom σ.1.g (σ.1.g.afterCorr P) || (polP tL t).corrDoom σ.1.g P) := rfl
    rw [hdoom]; split
    · simp only [Y_bind, Y_abortE, pure_bind, Y_pure, map_pure]; rfl
    · exact Y_bind_liftH_σWithB _ _ _ σ b fun z₁ σ₁ => by
        rcases z₁ with _ | st
        · simp only [Y_bind, Y_abortE, pure_bind, Y_pure, map_pure]; rfl
        · simp only [Y_bind, Y_modify, pure_bind, Y_pure, map_pure]; rfl

private theorem sim_preChall_step_equiv (q : (SMS).Domain) (k : (SMS).Range q → SchemeAdversary Γ T Sig SS RS M CCoins E)
    {σ : JS} (hnc : ∀ P m₀ m₁ r, q ≠ .inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))
    (hstep :
      (DEq ((iPs q).run (projGame σ)) ((fun r => (r.1, projGame r.2)) <$> Yc (iEc q) σ) ∧
         ∀ r ∈ support (Yc (iEc q) σ), InvS r.2) ∨
      ((∀ r ∈ support (Yc (iEc q) σ), r.2.1.abort = true) ∧
        ∀ z ∈ support ((iPs q).run (projGame σ)), DoomFixedB Δ2 tL t z.2 ∨ (DoomD2 Δ2 t z.2 ∧ ¬ PostChall t σ.1.g)))
    (ih : ∀ a {σ' : JS}, InvS σ' →
      DEq (uB >>= fun b => (simulateQ iPs (k a)).run (projGame (σWithB σ' b)) >>= privEnd Δ2 tL t b)
          (uB >>= fun b => Yc (simulateQ iEc (k a)) (σWithB σ' b) >>= cEnd b)) :
    DEq (uB >>= fun b => (iPs q).run (projGame (σWithB σ b)) >>= fun z =>
            (simulateQ iPs (k z.1)).run z.2 >>= privEnd Δ2 tL t b)
        (uB >>= fun b => Yc (iEc q) (σWithB σ b) >>= fun r =>
            Yc (simulateQ iEc (k r.1)) r.2 >>= cEnd b) := by
  have hL_rw : ∀ b, ((iPs q).run (projGame (σWithB σ b)) >>= fun z => (simulateQ iPs (k z.1)).run z.2 >>= privEnd Δ2 tL t b) =
      ((iPs q).run (projGame σ) >>= fun z => (simulateQ iPs (k z.1)).run (gsWithB z.2 b) >>= privEnd Δ2 tL t b) := fun b => by
    change (iPs q).run (gsWithB (projGame σ) b) >>= _ = _
    rw [implP_gsWithB _ _ _ _ q (projGame σ) b (fun P m₀ m₁ r h => absurd h (hnc P m₀ m₁ r)), bind_map_left]; rfl
  have hR_rw : ∀ b, (Yc (iEc q) (σWithB σ b) >>= fun r => Yc (simulateQ iEc (k r.1)) r.2 >>= cEnd b) =
      (Yc (iEc q) σ >>= fun r => Yc (simulateQ iEc (k r.1)) (σWithB r.2 b) >>= cEnd b) := fun b => by
    rw [Y_implEc_σWithB q σ b hnc, bind_map_left]; rfl
  simp_rw [hL_rw, hR_rw]
  refine (DEq.swap uB ((iPs q).run (projGame σ)) _).trans ?_
  refine DEq.trans ?_ (DEq.swap uB (Yc (iEc q) σ) _).symm
  rcases hstep with ⟨hdeq, hsupp⟩ | ⟨hab, hdoom⟩
  · refine (DEq.bind hdeq (fun _ => DEq.refl _)).trans ?_; rw [bind_map_left]
    exact DEq.bind_right_supp _ (fun r hr => ih r.1 (hsupp r hr))
  · refine ((DEq.bind_right_supp ((iPs q).run (projGame σ)) (g := fun _ => uB) fun z hz => ?_).trans (DEq.bind_const _ _)).trans
      ((DEq.bind_right_supp (Yc (iEc q) σ) (g := fun _ => uB) fun r hr =>
        (DEq.bind_right ($ᵗ Bool) (g := fun _ => uB) fun b =>
          deq_ckaEnd_of_abort b (k r.1) (σ := σWithB r.2 b) (hab r hr)).trans (DEq.bind_const _ _)).trans
        (DEq.bind_const _ _)).symm
    rcases hdoom z hz with hdf | ⟨hd2, _⟩
    · exact (DEq.bind_right ($ᵗ Bool) (g := fun _ => uB) fun b =>
        deq_privEnd_of_doomFixedB b (k z.1) (gs := gsWithB z.2 b) hdf).trans (DEq.bind_const _ _)
    · exact deq_privEnd_of_doomD2 (scheme cka prng fs lam) Δ2 qep tL t (k z.1) hd2

private theorem sim_preChall (oa : SchemeAdversary Γ T Sig SS RS M CCoins E) {σ : JS} (hI : InvS σ) :
    DEq (uB >>= fun b => (simulateQ iPs oa).run (projGame (σWithB σ b)) >>= privEnd Δ2 tL t b)
        (uB >>= fun b => Yc (simulateQ iEc oa) (σWithB σ b) >>= cEnd b) := by
  induction oa using OracleComp.inductionOn generalizing σ with
  | pure x =>
    refine DEq.bind_right ($ᵗ Bool) fun b => ?_
    simp only [simulateQ_pure, run_pure, Y_pure, pure_bind]
    exact DEq.of_eq (by simp [ckaEnd, privEnd, projGame, canon, σWithB, gsWithB, hI.habort])
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, run_bind, Y_bind, bind_assoc]
    rcases q with n | ((((q | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · obtain ⟨h1, h2⟩ := step_coin (prng := prng) (fs := fs) (lam := lam) (qep := qep) n hI
      exact sim_preChall_step_equiv (.inl n) k (by rintro _ _ _ _ h; cases h)
        (Or.inl ⟨h1, fun r hr => (h2 r hr).1⟩) (fun a _ hI' => ih a hI')
    · exact sim_preChall_step_equiv (.inr (.inl (.inl (.inl (.inl q))))) k
        (by rintro _ _ _ _ h; cases h)
        ((step_transmit (prng := prng) (fs := fs) (lam := lam) (qep := qep) q hI).imp (fun ⟨h1, h2⟩ => ⟨h1, fun r hr => (h2 r hr).1⟩) id)
        (fun a _ hI' => ih a hI')
    · have hinvB : ∀ b, InvS (σWithB σ b) := fun b =>
        ⟨hI.habort, hI.hckb, hI.hid, hI.htcur, hI.hepoch_le, hI.hepoch_sync, hI.hcomp, hI.hchall,
          hI.hleaks_tL, hI.htL_leaks, hI.htrans, hI.hγ_none, hI.hγ_some, hI.hcka_sync, hI.hcka_split⟩
      have hnoop_ch :
          (∀ b, (σWithB σ b).1.g.win = true ∨ (σWithB σ b).1.g.epMgmt Δ2 qep P r.isSome = none ∨
            ∃ s₁, (σWithB σ b).1.g.epMgmt Δ2 qep P r.isSome = some s₁ ∧
              (!s₁.safeCh Δ2 P || !(SM.Config.priv (Msg := M) t).challAllowedIn (s₁.epoch P)) = true) →
          DEq (uB >>= fun b => (iPs (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))).run (projGame (σWithB σ b)) >>=
                fun z => (simulateQ iPs (k z.1)).run z.2 >>= privEnd Δ2 tL t b)
              (uB >>= fun b => Yc (iEc (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) (σWithB σ b) >>=
                fun z => Yc (simulateQ iEc (k z.1)) z.2 >>= cEnd b) := fun h => by
        refine (DEq.bind_right ($ᵗ Bool) fun b => (DEq.bind (step_chall_noop (prng := prng) (fs := fs) (lam := lam) P m₀ m₁ r (hinvB b) (h b)).1
          (fun _ => DEq.refl _)).trans (by rw [pure_bind])).trans ?_
        refine (ih none hI).trans (DEq.bind_right ($ᵗ Bool) fun b => ?_)
        change DEq _ (Yc (challE Hk Δ2 qep pCfg (polP tL t) (P, m₀, m₁, r)) (σWithB σ b) >>= _)
        rw [(step_chall_noop (prng := prng) (fs := fs) (lam := lam) P m₀ m₁ r (hinvB b) (h b)).2, pure_bind]
      by_cases hw : σ.1.g.win = true
      · exact hnoop_ch (fun _ => Or.inl hw)
      · rw [Bool.not_eq_true] at hw
        cases hep : σ.1.g.epMgmt Δ2 qep P r.isSome with
        | none => exact hnoop_ch (fun b => Or.inr (Or.inl (by dsimp only [σWithB]; rw [epMgmt_gsWithB _ _ _ _ _ b, hep]; rfl)))
        | some s₁ =>
          have hep_b : ∀ b, (σWithB σ b).1.g.epMgmt Δ2 qep P r.isSome = some (gsWithB s₁ b) := fun b => by
            dsimp only [σWithB]; rw [epMgmt_gsWithB _ _ _ _ _ b, hep]; rfl
          by_cases hguard : (!s₁.safeCh Δ2 P || !(SM.Config.priv (Msg := M) t).challAllowedIn (s₁.epoch P)) = true
          · exact hnoop_ch (fun b => Or.inr (Or.inr ⟨gsWithB s₁ b, hep_b b, hguard⟩))
          · rw [Bool.not_eq_true] at hguard
            refine DEq.bind_right ($ᵗ Bool) fun b => ?_
            rcases step_chall_ok (prng := prng) (fs := fs) (lam := lam) P m₀ m₁ r (hinvB b) hw (hep_b b) hguard with
              ⟨hdeq, hsupp⟩ | ⟨hab_s, hdoom_s⟩
            · refine (DEq.bind hdeq (fun _ => DEq.refl _)).trans ?_; rw [bind_map_left]
              exact DEq.bind_right_supp _ (fun z hz => sim_postChall b (k z.1) (hsupp z hz).1 (hsupp z hz).2)
            · exact deq_doomFixedB_abort b _ _ k hdoom_s hab_s
    · obtain ⟨h1, h2⟩ := step_deliver (prng := prng) (fs := fs) (lam := lam) (qep := qep) P c hI
      exact sim_preChall_step_equiv (.inr (.inl (.inl (.inr (P, c))))) k
        (by rintro _ _ _ _ h; cases h) (Or.inl ⟨h1, fun r hr => (h2 r hr).1⟩) (fun a _ hI' => ih a hI')
    · obtain ⟨h1, h2⟩ := step_inject (prng := prng) (fs := fs) (lam := lam) (qep := qep) P c hI
      exact sim_preChall_step_equiv (.inr (.inl (.inr (P, c)))) k
        (by rintro _ _ _ _ h; cases h) (Or.inl ⟨h1, fun r hr => (h2 r hr).1⟩) (fun a _ hI' => ih a hI')
    · exact sim_preChall_step_equiv (.inr (.inr P)) k
        (by rintro _ _ _ _ h; cases h)
        ((step_corr (prng := prng) (fs := fs) (lam := lam) (qep := qep) P hI).imp (fun ⟨h1, h2⟩ => ⟨h1, fun r hr => (h2 r hr).1⟩) id)
        (fun a _ hI' => ih a hI')

private theorem simulateQ_implC_sampleT {α : Type} [SampleableType α] (cs : CG) :
    (simulateQ iC (sampleT α)).run cs = (·, cs) <$> ($ᵗ α : ProbComp α) := by
  simp [sampleT, implC, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]

private theorem privGame_dEq_redCKAPriv_aux (hc : cka.Correct)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    DEq (SM.privGame (scheme cka prng fs lam) (2 + Δcka) qep tL t A)
        (CKA.branch cka Δcka (healEpoch tL) false
          (redCKAPriv cka prng fs lam Δcka qep tL t A)) := by
  have hpriv : SM.privGame (scheme cka prng fs lam) Δ2 qep tL t A =
      (uB >>= fun b => ($ᵗ KR : ProbComp KR) >>= fun kr => ($ᵗ KC : ProbComp KC) >>= fun kc =>
        (simulateQ iPs A).run (SM.initState (scheme cka prng fs lam) (kr, kc) b) >>= privEnd Δ2 tL t b) := by
    have hprod : ($ᵗ (KR × KC) : ProbComp (KR × KC)) = (($ᵗ KR) >>= fun kr => ($ᵗ KC) >>= fun kc => pure (kr, kc)) := by
      change (Prod.mk <$> ($ᵗ KR) <*> ($ᵗ KC)) = _; simp [seq_eq_bind_map, map_eq_bind_pure_comp]
    unfold SM.privGame SM.run privEnd implPs implP; rw [hprod]; simp only [bind_assoc, pure_bind]
  have hprivOut : ∀ b b' (es : ES) (cs : CG),
      Prod.fst <$> (simulateQ iC (privOut Δ2 (polP tL t) b b' es)).run cs = cEnd b (b', (es, cs)) := fun b b' es cs => by
    unfold privOut ckaEnd polP; dsimp only; split <;> simp [implC, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]
  have hbr : CKA.branch cka Δcka (healEpoch tL) false (redCKAPriv cka prng fs lam Δcka qep tL t A) =
      (($ᵗ KC : ProbComp KC) >>= fun kc => uB >>= fun b =>
        (simulateQ iC ((initCKA cka prng fs lam (moP tL t)).run {})).run (CKA.initState cka kc false) >>= fun x =>
        match x.1.1 with
        | none => uB
        | some (vA, vB) =>
          Yc (simulateQ iEc A) ({ g := { st := fun P => match P with | .A => vA | .B => vB, b }, h := x.1.2 }, x.2) >>=
            cEnd b) := by
    refine bind_congr fun kc => ?_; unfold redCKAPriv runCKA
    change Prod.fst <$> (simulateQ iC _).run (CKA.initState cka kc false) = _
    simp only [engRun, simulateQ_bind, run_bind, bind_assoc, simulateQ_implC_sampleT, bind_map_left, map_bind]
    refine bind_congr fun b => bind_congr fun ⟨⟨vs, h⟩, os₁⟩ => ?_
    cases vs with
    | none => simp [simulateQ_implC_sampleT]
    | some vAvB =>
      rcases vAvB with ⟨vA, vB⟩
      simp only [Y, simulateQ_bind, run_bind, bind_assoc, simulateQ_pure, run_pure, pure_bind, bind_map_left]
      change (do
        let x ← (simulateQ iC ((simulateQ iEc A).run
          { g := { st := fun P => match P with | .A => vA | .B => vB, b := b }, h := h })).run os₁
        Prod.fst <$> (simulateQ iC (privOut Δ2 (polP tL t) b x.1.1 x.1.2)).run x.2) = _
      simp only [hprivOut]
  rw [hpriv, hbr]
  refine ((DEq.swap ($ᵗ Bool) ($ᵗ KR) _).trans (DEq.bind_right ($ᵗ KR) fun _ => DEq.swap ($ᵗ Bool) ($ᵗ KC) _)).trans ?_
  have hstateL : ∀ {α : Type} (x : CKA.AdversaryComp Γ CCoins T I α) (h : CKAState T I),
      (StateT.lift x : CHMc α).run h = (x >>= fun a => pure (a, h)) := fun _ _ => rfl
  cases tL with
  | none =>
    refine (DEq.bind_const ($ᵗ KC) _).symm.trans (DEq.bind_right ($ᵗ KC) fun kc_game => ?_)
    have hinitC : (simulateQ (implC (cka := cka) (Δcka := Δcka) (healEpoch none)) ((initCKA cka prng fs lam (moP none t)).run {})).run
        (CKA.initState cka kc_game false) =
        (($ᵗ KR) >>= fun kr => ($ᵗ KC) >>= fun kc =>
          let out := prng.up (prng.init kr) lam
          pure ((some (mkParties (some (cka.initA kc)) (some (cka.initB kc)) out.1
            (fs.initSender out.2) (fs.initReceiver out.2)), {}), CKA.initState cka kc_game false)) := by
      unfold initCKA moP; dsimp only
      simp only [hstateL, run_bind, run_pure, simulateQ_bind, simulateQ_implC_sampleT,
        bind_map_left, bind_assoc, simulateQ_pure, pure_bind]
    simp only [hinitC, bind_assoc, pure_bind]
    refine DEq.trans ?_ (DEq.swap ($ᵗ Bool) ($ᵗ KR) _).symm
    refine DEq.bind_right ($ᵗ KR) fun kr => DEq.trans ?_ (DEq.swap ($ᵗ Bool) ($ᵗ KC) _).symm
    refine DEq.bind_right ($ᵗ KC) fun kc => ?_
    have hinit := init_inv (prng := prng) (fs := fs) (lam := lam) (Δcka := Δcka) (tL := none) (t := t) hc kr kc kc_game false (by simp)
    have hproj : ∀ b, SM.initState (scheme cka prng fs lam) (kr, kc) b =
        projGame (σWithB (initJSt (cka := cka) (prng := prng) (fs := fs) (lam := lam) (tL := none) kr kc kc_game false) b) := fun b =>
      (init_inv (prng := prng) (fs := fs) (lam := lam) (Δcka := Δcka) (tL := none) (t := t) hc kr kc kc_game b (by simp)).1.symm
    simp_rw [hproj]; exact sim_preChall A hinit.2
  | some l =>
    have hinitC : ∀ kc, (simulateQ (implC (cka := cka) (Δcka := Δcka) (healEpoch (some l))) ((initCKA cka prng fs lam (moP (some l) t)).run {})).run
        (CKA.initState cka kc false) =
        (($ᵗ KR) >>= fun kr => let out := prng.up (prng.init kr) lam
          pure ((some (mkParties none none out.1 (fs.initSender out.2) (fs.initReceiver out.2)), {}), CKA.initState cka kc false)) := fun kc => by
      unfold initCKA moP; dsimp only
      simp only [hstateL, run_bind, run_pure, simulateQ_bind, simulateQ_implC_sampleT,
        bind_map_left, bind_assoc, simulateQ_pure, pure_bind]
    simp only [hinitC, bind_assoc, pure_bind]
    refine DEq.trans ?_ (DEq.swap ($ᵗ KC) ($ᵗ Bool) _).symm
    refine DEq.trans ?_ (DEq.bind_right ($ᵗ Bool) fun _ => (DEq.swap ($ᵗ KC) ($ᵗ KR) _).symm)
    refine DEq.trans ?_ (DEq.swap ($ᵗ Bool) ($ᵗ KR) _).symm
    refine DEq.bind_right ($ᵗ KR) fun kr => DEq.trans ?_ (DEq.swap ($ᵗ Bool) ($ᵗ KC) _).symm
    refine DEq.bind_right ($ᵗ KC) fun kc => ?_
    have hinit := init_inv (prng := prng) (fs := fs) (lam := lam) (Δcka := Δcka) (tL := some l) (t := t) hc kr kc kc false (fun _ => rfl)
    have hproj : ∀ b, SM.initState (scheme cka prng fs lam) (kr, kc) b =
        projGame (σWithB (initJSt (cka := cka) (prng := prng) (fs := fs) (lam := lam) (tL := some l) kr kc kc false) b) := fun b =>
      (init_inv (prng := prng) (fs := fs) (lam := lam) (Δcka := Δcka) (tL := some l) (t := t) hc kr kc kc b (fun _ => rfl)).1.symm
    simp_rw [hproj]; exact sim_preChall A hinit.2

end RedCKASim

public theorem privGame_dEq_redCKAPriv
    {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hc : cka.Correct) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    DEq (SM.privGame (scheme cka prng fs lam) (2 + Δcka) qep tL t A)
        (CKA.branch cka Δcka (healEpoch tL) false
          (redCKAPriv cka prng fs lam Δcka qep tL t A)) :=
  privGame_dEq_redCKAPriv_aux hc A

end CryptoGames.SM.Construction.PrivL13

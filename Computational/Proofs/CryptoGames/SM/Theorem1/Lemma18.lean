/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem1.Queries -- proof-setup: allow-public-import
import VCVio.CryptoFoundations.SecExp.Measure
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Shared Simulation Relation, Epoch Invariant, and Masking Lemmas for Lemma 18

**Checked by Lean.** Provides `SimRel`, `InvEpoch`, and probability-masking lemmas used by
`BlankLemma18` and `Theorem6Libsignal` (`DEV-SM19`, `DEV-SM20`, `DEV-LS13`).
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Thm1.L18

variable {Key St Msg Coins C : Type}

section SimRelAndInv

variable (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ)

@[expose] def posBound (h : GameState St Msg C) (pos : Pos) : Prop :=
  pos.epoch < h.epoch pos.sender ∨
    (pos.epoch = h.epoch pos.sender ∧ pos.idx ≤ h.idx pos.sender)

private lemma posBound_mono {h h' : GameState St Msg C} {pos : Pos} (hp : posBound h pos)
    (he : h.epoch pos.sender < h'.epoch pos.sender ∨
      (h.epoch pos.sender = h'.epoch pos.sender ∧ h.idx pos.sender ≤ h'.idx pos.sender)) :
    posBound h' pos := by
  unfold posBound at hp ⊢; omega

private lemma not_posBound_next (h : GameState St Msg C) (P : Party) :
    ¬ posBound h ⟨P, h.epoch P, h.idx P + 1⟩ := by
  unfold posBound; dsimp only; omega

structure SimRel (i : ℕ) (b_priv : Bool)
    (s : GameState St Msg C) (m : Mirror Msg C) (h : GameState St Msg C) : Prop where
  win_s : s.win = false
  win_m : m.win = false
  win_h : h.win = false
  b_s : s.b = b_priv
  b_m : m.b = h.b
  st_eq : s.st = h.st
  ep_s : s.epoch = h.epoch
  ep_m : m.epoch = h.epoch
  idx_s : s.idx = h.idx
  idx_m : m.idx = h.idx
  tL_s : s.tL = h.tL
  tL_m : m.tL = h.tL
  trans_s : s.trans = h.trans
  trans_m : m.trans.map (fun r => (r.pos, r.ct)) = h.trans.map (fun r => (r.pos, r.ct))
  chall_m : m.chall = h.chall
  chall_sub : ∀ pos ∈ s.chall, pos ∈ h.chall
  chall_trans : ∀ pos ∈ h.chall, ∃ r ∈ h.trans, r.pos = pos ∧ pos ∉ h.comp
  comp_s : s.comp = h.comp
  comp_m : m.comp = h.comp
  maxAcc_s : s.maxAcc = h.maxAcc
  maxAcc_m : m.maxAcc = h.maxAcc
  leaks_s : s.leaks = h.leaks
  leaks_m : m.leaks = h.leaks
  corrs_s : s.corrs = h.corrs
  corrs_m : m.corrs = h.corrs
  bound_trans : ∀ r ∈ h.trans, posBound h r.pos
  bound_comp : ∀ pos ∈ h.comp, posBound h pos

lemma SimRel.init (i : ℕ) (k : Key) (b_priv b_sim : Bool) :
    SimRel i b_priv (initState sm k b_priv)
      ({ st := fun _ => (), b := b_sim } : Mirror Msg C) (initState sm k b_sim) where
  win_s := rfl; win_m := rfl; win_h := rfl; b_s := rfl; b_m := rfl; st_eq := rfl
  ep_s := rfl; ep_m := rfl; idx_s := rfl; idx_m := rfl; tL_s := rfl; tL_m := rfl
  trans_s := rfl; trans_m := rfl; chall_m := rfl
  chall_sub := by rintro _ ⟨⟩
  chall_trans := by rintro _ ⟨⟩
  comp_s := rfl; comp_m := rfl; maxAcc_s := rfl; maxAcc_m := rfl
  leaks_s := rfl; leaks_m := rfl; corrs_s := rfl; corrs_m := rfl
  bound_trans := by rintro _ ⟨⟩
  bound_comp := by rintro _ ⟨⟩

lemma SimRel.safeCh_s {i : ℕ} {b_priv : Bool} {s : GameState St Msg C} {m : Mirror Msg C}
    {h : GameState St Msg C} (hr : SimRel i b_priv s m h) (P : Party) :
    s.safeCh Δ P = h.safeCh Δ P := by simp [GameState.safeCh, hr.tL_s, hr.ep_s]

lemma SimRel.safeCh_m {i : ℕ} {b_priv : Bool} {s : GameState St Msg C} {m : Mirror Msg C}
    {h : GameState St Msg C} (hr : SimRel i b_priv s m h) (P : Party) :
    m.safeCh Δ P = h.safeCh Δ P := by simp [GameState.safeCh, hr.tL_m, hr.ep_m]

lemma SimRel.safeInj_s {i : ℕ} {b_priv : Bool} {s : GameState St Msg C} {m : Mirror Msg C}
    {h : GameState St Msg C} (hr : SimRel i b_priv s m h) :
    s.safeInj Δ = h.safeInj Δ := by simp [GameState.safeInj, hr.tL_s, hr.ep_s]

lemma SimRel.inTransit_s [DecidableEq C] {i : ℕ} {b_priv : Bool} {s : GameState St Msg C}
    {m : Mirror Msg C} {h : GameState St Msg C} (hr : SimRel i b_priv s m h) (Q : Party) (c : C) :
    s.inTransit Q c = h.inTransit Q c := by simp [GameState.inTransit, hr.trans_s]

private lemma list_map_pos_ct_eq {α : Type} {f : Record Msg C → Bool} {g : Record Msg C → α}
    (hf : ∀ r₁ r₂, (r₁.pos, r₁.ct) = (r₂.pos, r₂.ct) → f r₁ = f r₂)
    (hg : ∀ r₁ r₂, (r₁.pos, r₁.ct) = (r₂.pos, r₂.ct) → g r₁ = g r₂)
    {l₁ l₂ : List (Record Msg C)}
    (hm : l₁.map (fun r => (r.pos, r.ct)) = l₂.map (fun r => (r.pos, r.ct))) :
    (l₁.filter f).map g = (l₂.filter f).map g ∧
      (l₁.find? f).map g = (l₂.find? f).map g := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => cases hm
  | cons r₁ l₁ ih =>
    cases l₂ with
    | nil => cases hm
    | cons r₂ l₂ =>
      simp only [List.map_cons, List.cons.injEq] at hm
      have hfr := hf r₁ r₂ hm.1
      have hgr := hg r₁ r₂ hm.1
      have ⟨hfl, hfn⟩ := ih hm.2
      simp only [List.filter_cons, List.find?_cons, hfr]
      cases f r₂ <;> simp [hgr, hfl, hfn]

lemma SimRel.inTransit_m_pos [DecidableEq C] {i : ℕ} {b_priv : Bool} {s : GameState St Msg C}
    {m : Mirror Msg C} {h : GameState St Msg C} (hr : SimRel i b_priv s m h) (Q : Party) (c : C) :
    (m.inTransit Q c).map Record.pos = (h.inTransit Q c).map Record.pos :=
  (list_map_pos_ct_eq
    (f := fun r => r.pos.sender == Q && decide (r.ct = c)) (g := Record.pos)
    (fun _ _ h => by cases Prod.mk.inj h with | intro hp hc => rw [hp, hc])
    (fun _ _ h => (Prod.mk.inj h).1) hr.trans_m).2

lemma SimRel.trivial_s {i : ℕ} {b_priv : Bool} {s : GameState St Msg C} {m : Mirror Msg C}
    {h : GameState St Msg C} (hr : SimRel i b_priv s m h) (pos : Pos) :
    s.trivial Δ pos = h.trivial Δ pos := by
  simp [GameState.trivial, hr.comp_s, hr.trans_s, hr.tL_s]

lemma SimRel.canon_s {i : ℕ} {b_priv : Bool} {s : GameState St Msg C} {m : Mirror Msg C}
    {h : GameState St Msg C} (hr : SimRel i b_priv s m h) (tStar : ℕ) :
    canon tStar s = canon tStar h := by simp [canon, hr.leaks_s]

lemma SimRel.corrAllowed_s {i : ℕ} {b_priv : Bool} {s : GameState St Msg C} {m : Mirror Msg C}
    {h : GameState St Msg C} (hr : SimRel i b_priv s m h) (P : Party) :
    s.corrAllowed P = h.corrAllowed P := by
  unfold GameState.corrAllowed
  rw [hr.trans_s, hr.comp_s]
  cases htr : h.trans.any (fun r => r.pos.sender == P.other && !(h.comp.contains r.pos)) with
  | true => simp
  | false =>
    have hch_h : h.chall.any (fun pos => pos.sender == P.other) = false := by
      rw [List.any_eq_false]
      intro pos hpos hsend
      rcases hr.chall_trans pos hpos with ⟨r, hr_mem, hr_pos, hr_ncomp⟩
      have hnot := List.any_eq_false.mp htr r hr_mem
      simp [hr_pos, hsend, hr_ncomp] at hnot
    have hch_s : s.chall.any (fun pos => pos.sender == P.other) = false :=
      List.any_eq_false.mpr fun pos hpos => List.any_eq_false.mp hch_h pos (hr.chall_sub pos hpos)
    rw [hch_s, hch_h]

lemma SimRel.epMgmt_none {i : ℕ} {b_priv : Bool} {s : GameState St Msg C} {m : Mirror Msg C}
    {h : GameState St Msg C} (hr : SimRel i b_priv s m h) (P : Party) (bad : Bool)
    (hnone : h.epMgmt Δ qep P bad = none) :
    s.epMgmt Δ qep P bad = none ∧ m.epMgmt Δ qep P bad = none := by
  unfold GameState.epMgmt GameState.safeCh at hnone ⊢
  rw [hr.ep_s, hr.ep_m, hr.tL_s, hr.tL_m]
  split_ifs at hnone ⊢ <;> trivial

lemma SimRel.epMgmt_some {i : ℕ} {b_priv : Bool} {s : GameState St Msg C} {m : Mirror Msg C}
    {h h₁ : GameState St Msg C} (hr : SimRel i b_priv s m h) (P : Party) (bad : Bool)
    (hsome : h.epMgmt Δ qep P bad = some h₁) :
    ∃ s₁ m₁, s.epMgmt Δ qep P bad = some s₁ ∧ m.epMgmt Δ qep P bad = some m₁ ∧
      SimRel i b_priv s₁ m₁ h₁ := by
  have hmono : ∀ Q, h.epoch Q < Function.update h.epoch P (h.epoch P + 1) Q ∨
      (h.epoch Q = Function.update h.epoch P (h.epoch P + 1) Q ∧
        h.idx Q ≤ Function.update h.idx P 0 Q) := fun Q => by
    by_cases hQ : Q = P
    · subst hQ; left; simp
    · right; simp [hQ]
  unfold GameState.epMgmt GameState.safeCh at hsome ⊢
  rw [hr.ep_s, hr.ep_m, hr.tL_s, hr.tL_m]
  by_cases h1 : P.sendsIn (h.epoch P + 1) = true
  · by_cases h2 : qep < h.epoch P + 1
    · simp [h1, h2] at hsome
    · simp only [h1, h2, ↓reduceIte] at hsome ⊢
      cases hsome
      refine ⟨_, _, rfl, rfl, ?_⟩
      set flag := bad && !healedBy h.tL Δ (h.epoch P)
      refine {
        win_s := by cases flag <;> exact hr.win_s
        win_m := by cases flag <;> exact hr.win_m
        win_h := by cases flag <;> exact hr.win_h
        b_s := by cases flag <;> exact hr.b_s
        b_m := by cases flag <;> exact hr.b_m
        st_eq := by cases flag <;> exact hr.st_eq
        ep_s := by cases flag <;> simp [GameState.leak, hr.ep_s]
        ep_m := by cases flag <;> simp [GameState.leak, hr.ep_m]
        idx_s := by cases flag <;> simp [GameState.leak, hr.idx_s]
        idx_m := by cases flag <;> simp [GameState.leak, hr.idx_m]
        tL_s := by cases flag <;> simp [GameState.leak, hr.tL_s]
        tL_m := by cases flag <;> simp [GameState.leak, hr.tL_m]
        trans_s := by cases flag <;> exact hr.trans_s
        trans_m := by cases flag <;> exact hr.trans_m
        chall_m := by cases flag <;> exact hr.chall_m
        chall_sub := by cases flag <;> exact hr.chall_sub
        chall_trans := by cases flag <;> exact hr.chall_trans
        comp_s := by cases flag <;> exact hr.comp_s
        comp_m := by cases flag <;> exact hr.comp_m
        maxAcc_s := by cases flag <;> exact hr.maxAcc_s
        maxAcc_m := by cases flag <;> exact hr.maxAcc_m
        leaks_s := by cases flag <;> simp [GameState.leak, hr.leaks_s, hr.tL_s]
        leaks_m := by cases flag <;> simp [GameState.leak, hr.leaks_m, hr.tL_m]
        corrs_s := by cases flag <;> exact hr.corrs_s
        corrs_m := by cases flag <;> exact hr.corrs_m
        bound_trans := fun r hr_mem => by
          cases hflag : flag <;>
            simp only [hflag, ↓reduceIte, Bool.false_eq_true, GameState.leak] at hr_mem ⊢ <;>
            exact posBound_mono (hr.bound_trans r hr_mem) (hmono r.pos.sender)
        bound_comp := fun pos hp_mem => by
          cases hflag : flag <;>
            simp only [hflag, ↓reduceIte, Bool.false_eq_true, GameState.leak] at hp_mem ⊢ <;>
            exact posBound_mono (hr.bound_comp pos hp_mem) (hmono pos.sender)
      }
  · by_cases h2 : qep < h.epoch P
    · simp [h1, h2] at hsome
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome ⊢
      subst hsome
      exact ⟨s, m, rfl, rfl, hr⟩

private lemma SimRel.record_gen {i : ℕ} {b_priv : Bool} {s₁ : GameState St Msg C}
    {m₁ : Mirror Msg C} {h₁ : GameState St Msg C} (hr : SimRel i b_priv s₁ m₁ h₁) (P : Party)
    (st' : St) (msg_s msg_m : Msg) (ct : C) (isChall_s isChall_h : Bool)
    (hch : isChall_h = true → h₁.safeCh Δ P = true) (hsub : isChall_s = true → isChall_h = true) :
    let pos : Pos := ⟨P, h₁.epoch P, h₁.idx P + 1⟩
    SimRel i b_priv
      (s₁.record Δ P st' ⟨pos, msg_s, ct⟩ isChall_s)
      (m₁.record Δ P () ⟨pos, msg_m, ct⟩ isChall_h)
      (h₁.record Δ P st' ⟨pos, msg_s, ct⟩ isChall_h) := by
  intro pos
  have hsafe_s := hr.safeCh_s Δ P
  have hsafe_m := hr.safeCh_m Δ P
  have hmono : ∀ Q, h₁.epoch Q < h₁.epoch Q ∨
      (h₁.epoch Q = h₁.epoch Q ∧ h₁.idx Q ≤ Function.update h₁.idx P (h₁.idx P + 1) Q) :=
    fun Q => Or.inr ⟨rfl, by
      by_cases hQ : Q = P
      · subst hQ; simp
      · simp [hQ]⟩
  have hpos_new : posBound (h₁.record Δ P st' ⟨pos, msg_s, ct⟩ isChall_h) pos := by
    right; simp [pos, GameState.record]
  refine {
    win_s := hr.win_s, win_m := hr.win_m, win_h := hr.win_h, b_s := hr.b_s, b_m := hr.b_m
    st_eq := by simp [GameState.record, hr.st_eq]
    ep_s := hr.ep_s, ep_m := hr.ep_m
    idx_s := by simp [GameState.record, hr.idx_s]
    idx_m := by simp [GameState.record, hr.idx_m]
    tL_s := hr.tL_s, tL_m := hr.tL_m
    trans_s := by simp [GameState.record, hr.trans_s]
    trans_m := by simp [GameState.record, hr.trans_m]
    chall_m := by simp [GameState.record, hr.chall_m]
    chall_sub := fun pos₀ hpos₀ => by
      cases isChall_s <;> cases isChall_h
      · simpa [GameState.record] using hr.chall_sub pos₀ hpos₀
      · simp only [GameState.record, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hpos₀ ⊢
        exact Or.inr (hr.chall_sub pos₀ hpos₀)
      · cases hsub rfl
      · simp only [GameState.record, ↓reduceIte, List.mem_cons] at hpos₀ ⊢
        exact hpos₀.imp id (hr.chall_sub pos₀)
    chall_trans := fun pos₀ hpos₀ => by
      cases isChall_h
      · simp only [GameState.record, Bool.false_eq_true, ↓reduceIte] at hpos₀ ⊢
        rcases hr.chall_trans pos₀ hpos₀ with ⟨r, hr_mem, hr_pos, hr_ncomp⟩
        refine ⟨r, List.mem_cons_of_mem _ hr_mem, hr_pos, ?_⟩
        split_ifs
        · exact hr_ncomp
        · simp only [List.mem_cons, not_or]
          refine ⟨fun heq => not_posBound_next h₁ P ?_, hr_ncomp⟩
          have hb := hr.bound_trans r hr_mem; rwa [hr_pos, heq] at hb
      · have hsafe := hch rfl
        simp only [GameState.record, hsafe, ↓reduceIte, List.mem_cons] at hpos₀ ⊢
        rcases hpos₀ with rfl | hpos_old
        · exact ⟨⟨pos, msg_s, ct⟩, Or.inl rfl, rfl, fun hm =>
            not_posBound_next h₁ P (hr.bound_comp pos hm)⟩
        · rcases hr.chall_trans pos₀ hpos_old with ⟨r, hr_mem, hr_pos, hr_ncomp⟩
          exact ⟨r, Or.inr hr_mem, hr_pos, hr_ncomp⟩
    comp_s := by simp [GameState.record, hr.comp_s, hsafe_s]
    comp_m := by simp [GameState.record, hr.comp_m, hsafe_m]
    maxAcc_s := hr.maxAcc_s, maxAcc_m := hr.maxAcc_m
    leaks_s := hr.leaks_s, leaks_m := hr.leaks_m, corrs_s := hr.corrs_s, corrs_m := hr.corrs_m
    bound_trans := fun r hr_mem => by
      simp only [GameState.record, List.mem_cons] at hr_mem
      rcases hr_mem with rfl | hr_old
      · exact hpos_new
      · exact posBound_mono (hr.bound_trans r hr_old) (hmono r.pos.sender)
    bound_comp := fun pos₀ hpos₀ => by
      simp only [GameState.record] at hpos₀
      split_ifs at hpos₀
      · exact posBound_mono (hr.bound_comp pos₀ hpos₀) (hmono pos₀.sender)
      · simp only [List.mem_cons] at hpos₀
        rcases hpos₀ with rfl | hpos_old
        · exact hpos_new
        · exact posBound_mono (hr.bound_comp pos₀ hpos_old) (hmono pos₀.sender)
  }

lemma SimRel.record_transmit {i : ℕ} {b_priv : Bool} {s₁ : GameState St Msg C} {m₁ : Mirror Msg C}
    {h₁ : GameState St Msg C} (hr : SimRel i b_priv s₁ m₁ h₁) (P : Party) (st' : St)
    (msg : Msg) (ct : C) :
    let pos : Pos := ⟨P, h₁.epoch P, h₁.idx P + 1⟩
    SimRel i b_priv
      (s₁.record Δ P st' ⟨pos, msg, ct⟩ false)
      (m₁.record Δ P () ⟨pos, msg, ct⟩ false)
      (h₁.record Δ P st' ⟨pos, msg, ct⟩ false) :=
  hr.record_gen Δ P st' msg msg ct false false (fun h => by cases h) (fun h => by cases h)

lemma SimRel.record_chall {i : ℕ} {b_priv : Bool} {s₁ : GameState St Msg C} {m₁ : Mirror Msg C}
    {h₁ : GameState St Msg C} (hr : SimRel i b_priv s₁ m₁ h₁) (P : Party)
    (hsafe : h₁.safeCh Δ P = true) (st' : St) (msg_s msg_m : Msg) (ct : C) (isChall_s : Bool) :
    let pos : Pos := ⟨P, h₁.epoch P, h₁.idx P + 1⟩
    SimRel i b_priv
      (s₁.record Δ P st' ⟨pos, msg_s, ct⟩ isChall_s)
      (m₁.record Δ P () ⟨pos, msg_m, ct⟩ true)
      (h₁.record Δ P st' ⟨pos, msg_s, ct⟩ true) :=
  hr.record_gen Δ P st' msg_s msg_m ct isChall_s true (fun _ => hsafe) (fun _ => rfl)

lemma SimRel.accept {i : ℕ} {b_priv : Bool} {s : GameState St Msg C} {m : Mirror Msg C}
    {h : GameState St Msg C} (hr : SimRel i b_priv s m h) (P : Party) (st' : St) (pos : Pos) :
    SimRel i b_priv (s.accept P st' pos) (m.accept P () pos) (h.accept P st' pos) := by
  have hmono : ∀ Q, h.epoch Q < (h.accept P st' pos).epoch Q ∨
      (h.epoch Q = (h.accept P st' pos).epoch Q ∧ h.idx Q ≤ (h.accept P st' pos).idx Q) :=
    fun Q => by
      simp only [GameState.accept, GameState.delete]
      by_cases hQ : Q = P
      · subst hQ; simp only [Function.update_self]; omega
      · right; simp [hQ]
  refine {
    win_s := hr.win_s, win_m := hr.win_m, win_h := hr.win_h, b_s := hr.b_s, b_m := hr.b_m
    st_eq := by simp [GameState.accept, GameState.delete, hr.st_eq]
    ep_s := by simp [GameState.accept, GameState.delete, hr.ep_s]
    ep_m := by simp [GameState.accept, GameState.delete, hr.ep_m]
    idx_s := by simp [GameState.accept, GameState.delete, hr.idx_s]
    idx_m := by simp [GameState.accept, GameState.delete, hr.idx_m]
    tL_s := hr.tL_s, tL_m := hr.tL_m
    trans_s := by simp [GameState.accept, GameState.delete, hr.trans_s]
    trans_m := (list_map_pos_ct_eq
      (f := fun r => r.pos != pos) (g := fun r => (r.pos, r.ct))
      (fun _ _ h => by rw [(Prod.mk.inj h).1]) (fun _ _ h => h) hr.trans_m).1
    chall_m := by simp [GameState.accept, GameState.delete, hr.chall_m]
    chall_sub := fun pos₀ hpos₀ => by
      simp only [GameState.accept, GameState.delete, List.mem_filter] at hpos₀ ⊢
      exact ⟨hr.chall_sub pos₀ hpos₀.1, hpos₀.2⟩
    chall_trans := fun pos₀ hpos₀ => by
      simp only [GameState.accept, GameState.delete, List.mem_filter] at hpos₀ ⊢
      rcases hr.chall_trans pos₀ hpos₀.1 with ⟨r, hr_mem, hr_pos, hr_ncomp⟩
      exact ⟨r, ⟨hr_mem, by simpa [hr_pos] using hpos₀.2⟩, hr_pos, fun hm => hr_ncomp hm.1⟩
    comp_s := by simp [GameState.accept, GameState.delete, hr.comp_s]
    comp_m := by simp [GameState.accept, GameState.delete, hr.comp_m]
    maxAcc_s := by ext Q t; simp [GameState.accept, GameState.delete, hr.maxAcc_s]
    maxAcc_m := by ext Q t; simp [GameState.accept, GameState.delete, hr.maxAcc_m]
    leaks_s := hr.leaks_s, leaks_m := hr.leaks_m, corrs_s := hr.corrs_s, corrs_m := hr.corrs_m
    bound_trans := fun r hr_mem => by
      simp only [GameState.accept, GameState.delete, List.mem_filter] at hr_mem
      exact posBound_mono (hr.bound_trans r hr_mem.1) (hmono r.pos.sender)
    bound_comp := fun pos₀ hpos₀ => by
      simp only [GameState.accept, GameState.delete, List.mem_filter] at hpos₀
      exact posBound_mono (hr.bound_comp pos₀ hpos₀.1) (hmono pos₀.sender)
  }

lemma SimRel.afterCorr {i : ℕ} {b_priv : Bool} {s : GameState St Msg C} {m : Mirror Msg C}
    {h : GameState St Msg C} (hr : SimRel i b_priv s m h) (P : Party)
    (hcorr : h.corrAllowed P = true) :
    SimRel i b_priv (s.afterCorr P) (m.afterCorr P) (h.afterCorr P) := by
  have hno_chall : ∀ pos ∈ h.chall, (pos.sender == P.other) = false := by
    unfold GameState.corrAllowed at hcorr
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hcorr
    exact fun pos hpos => Bool.eq_false_iff.mpr (hcorr.1 pos hpos)
  refine {
    win_s := hr.win_s, win_m := hr.win_m, win_h := hr.win_h, b_s := hr.b_s, b_m := hr.b_m
    st_eq := hr.st_eq, ep_s := hr.ep_s, ep_m := hr.ep_m, idx_s := hr.idx_s, idx_m := hr.idx_m
    tL_s := by simp [GameState.afterCorr, GameState.leak, hr.ep_s, hr.tL_s]
    tL_m := by simp [GameState.afterCorr, GameState.leak, hr.ep_m, hr.tL_m]
    trans_s := hr.trans_s, trans_m := hr.trans_m, chall_m := hr.chall_m, chall_sub := hr.chall_sub
    chall_trans := fun pos₀ hpos₀ => by
      simp only [GameState.afterCorr, GameState.leak] at hpos₀ ⊢
      rcases hr.chall_trans pos₀ hpos₀ with ⟨r, hr_mem, hr_pos, hr_ncomp⟩
      refine ⟨r, hr_mem, hr_pos, ?_⟩
      simp only [List.mem_append, List.mem_map, List.mem_filter, not_or]
      exact ⟨fun ⟨_, ⟨_, hs⟩, hp⟩ => (by
        rw [hp, hno_chall pos₀ hpos₀] at hs
        cases hs), hr_ncomp⟩
    comp_s := by simp [GameState.afterCorr, GameState.leak, hr.trans_s, hr.comp_s]
    comp_m := by
      simp only [GameState.afterCorr, GameState.leak, hr.comp_m]
      rw [(list_map_pos_ct_eq
        (f := fun r => r.pos.sender == P.other) (g := Record.pos)
        (fun _ _ h => by rw [(Prod.mk.inj h).1]) (fun _ _ h => (Prod.mk.inj h).1) hr.trans_m).1]
    maxAcc_s := hr.maxAcc_s, maxAcc_m := hr.maxAcc_m
    leaks_s := by simp [GameState.afterCorr, GameState.leak, hr.leaks_s, hr.ep_s, hr.tL_s]
    leaks_m := by simp [GameState.afterCorr, GameState.leak, hr.leaks_m, hr.ep_m, hr.tL_m]
    corrs_s := by simp [GameState.afterCorr, GameState.leak, hr.corrs_s, hr.ep_s]
    corrs_m := by simp [GameState.afterCorr, GameState.leak, hr.corrs_m, hr.ep_m]
    bound_trans := hr.bound_trans
    bound_comp := fun pos₀ hpos₀ => by
      simp only [GameState.afterCorr, GameState.leak, List.mem_append, List.mem_map,
        List.mem_filter] at hpos₀
      rcases hpos₀ with ⟨r, ⟨hr_mem, _⟩, rfl⟩ | hpos_old
      · exact hr.bound_trans r hr_mem
      · exact hr.bound_comp pos₀ hpos_old
  }

lemma samIfNec_bind [SampleableType Coins] (r : Option Coins) {α : Type}
    (f : Coins × Bool → ProbComp α) :
    ((samIfNec r : ProbComp (Coins × Bool)) >>= f) =
      ((samIfNec r : ProbComp (Coins × Bool)) >>= fun cb => f (cb.1, r.isSome)) := by
  cases r <;> simp [samIfNec]

lemma evalDist_samIfNec_const [SampleableType Coins] (r : Option Coins) {α : Type}
    [MeasurableSpace α] (mx : ProbComp α) :
    𝒟[(samIfNec r : ProbComp (Coins × Bool)) >>= fun _ => mx] = 𝒟[mx] := by
  cases r <;> simp [samIfNec]

lemma deliver_msg_eq {i : ℕ} {b_priv : Bool} {s : GameState St Msg C} {m : Mirror Msg C}
    {h : GameState St Msg C} (hr : SimRel i b_priv s m h) (pos : Pos) (m' : Msg) :
    (if m.chall.contains pos then none else if s.chall.contains pos then none else some m') =
      (if h.chall.contains pos then none else some m') := by
  rw [hr.chall_m]
  simp only [List.contains_iff_mem]
  by_cases hh : pos ∈ h.chall
  · simp [hh]
  · have hs : pos ∉ s.chall := fun hs_mem => hh (hr.chall_sub pos hs_mem)
    simp [hh, hs]

lemma monadLift_self {m : Type → Type} {α : Type} (x : m α) : (monadLift x : m α) = x := rfl

lemma simulateQ_liftM_unif [DecidableEq Msg] [DecidableEq C] [SampleableType Coins]
    (cfg : Config Msg) {α : Type} (mx : ProbComp α) (s : GameState St Msg C) :
    (simulateQ (runImpl sm Δ qep cfg) (liftM mx : Comp St Msg Coins C α)).run s =
      (mx >>= fun a => pure (a, s)) := by
  change (simulateQ (runImpl sm Δ qep cfg) (liftComp mx (unifSpec + spec St Msg Coins C))).run s = _
  induction mx using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
    simp only [liftComp_bind, liftComp_query, OracleQuery.cont_query, id_map,
      OracleQuery.input_query, simulateQ_bind, StateT.run_bind, bind_assoc]
    change (StateT.lift (query (spec := unifSpec) t) : StateT _ ProbComp _).run s >>= _ = _
    simp only [stateT_lift_run, bind_assoc, pure_bind]
    exact bind_congr fun u => ih u

/-! ### Epoch and leak invariant `InvEpoch` -/

private lemma sendsIn_other_not (P : Party) (t : ℕ) (h : P.sendsIn t = true) :
    P.other.sendsIn t = false := by cases P <;> simp [Party.sendsIn, Party.other] at h ⊢ <;> omega

private lemma sendsIn_succ_not (P : Party) (t : ℕ) (h : P.sendsIn t = true) :
    P.sendsIn (t + 1) = false := by cases P <;> simp [Party.sendsIn] at h ⊢ <;> omega

lemma healedBy_mono {tL : Option ℕ} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : healedBy tL Δ t₁ = true) : healedBy tL Δ t₂ = true := by
  cases tL
  · rfl
  · simp only [healedBy, decide_eq_true_eq] at h ⊢; omega

lemma canon_leak_of_le (s : GameState St Msg C) {i l : ℕ} (hil : i ≤ l) :
    canon i (s.leak l) = canon i s := by
  have hnot : ¬ (maxOpt s.tL l < i) := by cases s.tL <;> simp [maxOpt] <;> omega
  simp [canon, GameState.leak, hnot]

lemma max?_mem_targetsL_of_forall {L : List ℕ} {i : ℕ}
    (hL : ∀ l ∈ L, l + Δ ≤ i) : L.max? ∈ admissibleLastLeakGuesses Δ i := by
  cases hm : L.max? with
  | none => exact Finset.mem_insert_self none _
  | some m =>
    have hm_le : m + Δ ≤ i := hL m (List.max?_mem hm)
    unfold admissibleLastLeakGuesses
    rw [Finset.mem_insert, Finset.mem_image]
    exact Or.inr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩

/-- Epoch and leak ordering invariant preserved by `Config.h3`. -/
structure InvEpoch (s : GameState St Msg C) : Prop where
  win_false : s.win = false
  leaks_le_tL : ∀ l ∈ s.leaks, ∃ m, s.tL = some m ∧ l ≤ m
  trans_ep : ∀ r ∈ s.trans, r.pos.epoch ≤ s.epoch r.pos.sender
  comp_ep : ∀ pos ∈ s.comp, pos.epoch ≤ s.epoch pos.sender
  ep_lead : ∀ P : Party,
    s.epoch P ≤ s.epoch P.other + 1 ∧
      (s.epoch P.other < s.epoch P → P.sendsIn (s.epoch P) = true)

lemma InvEpoch.init (k : Key) (b : Bool) : InvEpoch (initState sm k b) where
  win_false := rfl
  leaks_le_tL := by rintro _ ⟨⟩
  trans_ep := by rintro _ ⟨⟩
  comp_ep := by rintro _ ⟨⟩
  ep_lead := fun _ => ⟨Nat.zero_le _, fun h => absurd h (Nat.lt_irrefl 0)⟩

private lemma leaks_le_tL_leak {s : GameState St Msg C}
    (hleaks : ∀ l ∈ s.leaks, ∃ m, s.tL = some m ∧ l ≤ m) (l₀ : ℕ) :
    ∀ l ∈ (s.leak l₀).leaks, ∃ m, (s.leak l₀).tL = some m ∧ l ≤ m := fun l hl => by
  simp only [GameState.leak, List.mem_cons] at hl ⊢
  refine ⟨maxOpt s.tL l₀, rfl, ?_⟩
  rcases hl with rfl | hl_old
  · exact le_rfl
  · rcases hleaks l hl_old with ⟨m, hm, hlm⟩; simp [hm, maxOpt]; omega

lemma InvEpoch.epMgmt {s s₁ : GameState St Msg C} (hi : InvEpoch s)
    {P : Party} {bad : Bool} (hep : s.epMgmt Δ qep P bad = some s₁) :
    InvEpoch s₁ ∧ (∀ Q, s.epoch Q ≤ s₁.epoch Q) ∧
      (∀ i, i ≤ max (s.epoch .A) (s.epoch .B) → canon i s₁ = canon i s) := by
  unfold GameState.epMgmt at hep
  by_cases h1 : P.sendsIn (s.epoch P + 1) = true
  · by_cases h2 : qep < s.epoch P + 1
    · simp [h1, h2] at hep
    · have heq_other : s.epoch P = s.epoch P.other := by
        rcases hi.ep_lead P with ⟨hle₁, hlt₁⟩
        rcases hi.ep_lead P.other with ⟨hle₂, hlt₂⟩
        rw [Party.other_other] at hle₂ hlt₂
        by_cases hgt : s.epoch P.other < s.epoch P
        · have h0 := sendsIn_succ_not P (s.epoch P) (hlt₁ hgt); rw [h1] at h0; cases h0
        · by_cases hlt : s.epoch P < s.epoch P.other
          · have heq : s.epoch P.other = s.epoch P + 1 := by omega
            have h0 := hlt₂ hlt; rw [heq, sendsIn_other_not P _ h1] at h0; cases h0
          · omega
      have hmax_eq : max (s.epoch .A) (s.epoch .B) = s.epoch P := by
        cases P <;> simp [Party.other] at heq_other <;> omega
      simp only [h1, h2, ↓reduceIte, Option.some.injEq] at hep
      set s' : GameState St Msg C := if bad && !s.safeCh Δ P then s.leak (s.epoch P + 1) else s
      have hs'_ep : s'.epoch = s.epoch := by dsimp [s']; split_ifs <;> rfl
      have hs'_trans : s'.trans = s.trans := by dsimp [s']; split_ifs <;> rfl
      have hs'_comp : s'.comp = s.comp := by dsimp [s']; split_ifs <;> rfl
      rw [← hep]
      have hmono_ep : ∀ Q, s.epoch Q ≤ Function.update s'.epoch P (s'.epoch P + 1) Q := fun Q => by
        rw [hs'_ep]
        by_cases hQ : Q = P
        · subst hQ; simp
        · simp [hQ]
      refine ⟨{
        win_false := by dsimp [s']; split_ifs <;> exact hi.win_false
        leaks_le_tL := by
          dsimp [s']; split_ifs
          · exact leaks_le_tL_leak hi.leaks_le_tL (s.epoch P + 1)
          · exact hi.leaks_le_tL
        trans_ep := fun r hr => by
          dsimp only at hr ⊢; rw [hs'_trans] at hr
          exact (hi.trans_ep r hr).trans (hmono_ep r.pos.sender)
        comp_ep := fun pos hpos => by
          dsimp only at hpos ⊢; rw [hs'_comp] at hpos
          exact (hi.comp_ep pos hpos).trans (hmono_ep pos.sender)
        ep_lead := fun Q => by
          dsimp only; rw [hs'_ep]
          by_cases hQ : Q = P
          · subst hQ; simp only [Function.update_self, Function.update_of_ne (Party.other_ne Q)]
            exact ⟨by omega, fun _ => h1⟩
          · have hQo : Q.other = P := by cases Q <;> cases P <;> first | contradiction | rfl
            have hPQ : s.epoch Q = s.epoch P := by
              have hPo : P.other = Q := by rw [← hQo, Party.other_other]
              rw [← hPo]; exact heq_other.symm
            rw [hQo]; simp only [Function.update_self, Function.update_of_ne hQ]
            exact ⟨by omega, fun hlt => absurd hlt (by omega)⟩
      }, hmono_ep, fun i hi_le => by
        rw [hmax_eq] at hi_le
        change canon i s' = canon i s
        dsimp [s']
        split_ifs
        · exact canon_leak_of_le s (by omega)
        · rfl⟩
  · by_cases h2 : qep < s.epoch P
    · simp [h1, h2] at hep
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hep
      subst hep; exact ⟨hi, fun _ => le_rfl, fun _ _ => rfl⟩

lemma InvEpoch.record {s₁ : GameState St Msg C} (hi : InvEpoch s₁)
    (P : Party) (st' : St) (msg : Msg) (ct : C) (isChall : Bool) :
    let r : Record Msg C := ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, ct⟩
    InvEpoch (s₁.record Δ P st' r isChall) ∧
      (s₁.record Δ P st' r isChall).epoch = s₁.epoch ∧
      ∀ i, canon i (s₁.record Δ P st' r isChall) = canon i s₁ := by
  intro r
  refine ⟨{
    win_false := hi.win_false, leaks_le_tL := hi.leaks_le_tL, ep_lead := hi.ep_lead
    trans_ep := fun r' hr' => by
      simp only [GameState.record, List.mem_cons] at hr'
      rcases hr' with rfl | hr_old
      · exact le_rfl
      · exact hi.trans_ep r' hr_old
    comp_ep := fun pos hpos => by
      simp only [GameState.record] at hpos
      split_ifs at hpos
      · exact hi.comp_ep pos hpos
      · simp only [List.mem_cons] at hpos
        rcases hpos with rfl | hpos_old
        · exact le_rfl
        · exact hi.comp_ep pos hpos_old
  }, rfl, fun _ => rfl⟩

lemma InvEpoch.accept {s : GameState St Msg C} (hi : InvEpoch s)
    (P : Party) (st' : St) (pos : Pos) (hpos : pos.epoch ≤ s.epoch P.other) :
    InvEpoch (s.accept P st' pos) ∧
      (∀ Q, s.epoch Q ≤ (s.accept P st' pos).epoch Q) ∧
      ∀ i, canon i (s.accept P st' pos) = canon i s := by
  have hmono_ep : ∀ Q, s.epoch Q ≤ (s.accept P st' pos).epoch Q := fun Q => by
    simp only [GameState.accept, GameState.delete]
    by_cases hQ : Q = P
    · subst hQ; simp
    · simp [hQ]
  refine ⟨{
    win_false := hi.win_false, leaks_le_tL := hi.leaks_le_tL
    trans_ep := fun r hr => by
      simp only [GameState.accept, GameState.delete, List.mem_filter] at hr
      exact (hi.trans_ep r hr.1).trans (hmono_ep r.pos.sender)
    comp_ep := fun pos₀ hpos₀ => by
      simp only [GameState.accept, GameState.delete, List.mem_filter] at hpos₀
      exact (hi.comp_ep pos₀ hpos₀.1).trans (hmono_ep pos₀.sender)
    ep_lead := fun Q => by
      have hep_acc : (s.accept P st' pos).epoch =
          Function.update s.epoch P (max (s.epoch P) pos.epoch) := rfl
      rw [hep_acc]
      by_cases hle_p : pos.epoch ≤ s.epoch P
      · rw [Nat.max_eq_left hle_p, Function.update_eq_self]; exact hi.ep_lead Q
      · have hpeq : max (s.epoch P) pos.epoch = s.epoch P.other := by
          rcases hi.ep_lead P.other with ⟨hle_o, _⟩; rw [Party.other_other] at hle_o; omega
        rw [hpeq]
        by_cases hQ : Q = P
        · subst hQ; simp only [Function.update_self, Function.update_of_ne (Party.other_ne Q)]
          exact ⟨by omega, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
        · have hQo : Q.other = P := by cases Q <;> cases P <;> first | contradiction | rfl
          have hPo : P.other = Q := by rw [← hQo, Party.other_other]
          rw [hQo, hPo]; simp only [Function.update_self, Function.update_of_ne hQ]
          exact ⟨by omega, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
  }, hmono_ep, fun _ => rfl⟩

lemma InvEpoch.afterCorr {s : GameState St Msg C} (hi : InvEpoch s) (P : Party) :
    InvEpoch (s.afterCorr P) ∧
      (s.afterCorr P).epoch = s.epoch ∧
      (∀ i, i ≤ max (s.epoch .A) (s.epoch .B) → canon i (s.afterCorr P) = canon i s) :=
  ⟨{ win_false := hi.win_false
     leaks_le_tL := leaks_le_tL_leak hi.leaks_le_tL (max (s.epoch .A) (s.epoch .B))
     trans_ep := hi.trans_ep, ep_lead := hi.ep_lead
     comp_ep := fun pos hpos => by
       simp only [GameState.afterCorr, GameState.leak, List.mem_append, List.mem_map,
         List.mem_filter] at hpos
       rcases hpos with ⟨r, ⟨hr_mem, _⟩, rfl⟩ | hpos_old
       · exact hi.trans_ep r hr_mem
       · exact hi.comp_ep pos hpos_old }, rfl, fun _ hi_le => canon_leak_of_le _ hi_le⟩

lemma inTransit_mem_and_sender [DecidableEq C] {s : GameState St Msg C} {Q : Party} {c : C}
    {r : Record Msg C} (htr : s.inTransit Q c = some r) : r ∈ s.trans ∧ r.pos.sender = Q := by
  unfold GameState.inTransit at htr
  have hpred := List.find?_some htr
  simp only [Bool.and_eq_true, beq_iff_eq] at hpred
  exact ⟨List.mem_of_find?_eq_some htr, hpred.1⟩

lemma trivial_epoch_le {s : GameState St Msg C} (hi : InvEpoch s)
    (hsafe : s.safeInj Δ = true) {P : Party} {pos : Pos} (hsend : pos.sender = P.other)
    (htriv : s.trivial Δ pos = true) : pos.epoch ≤ s.epoch P.other := by
  unfold GameState.trivial at htriv
  simp only [Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, Bool.not_eq_true'] at htriv
  rcases htriv with hcomp | ⟨_, hnot_healed⟩
  · rw [← hsend]; exact hi.comp_ep pos hcomp
  · unfold GameState.safeInj at hsafe
    have hmin_le : min (s.epoch .A) (s.epoch .B) ≤ s.epoch P.other := by
      cases P <;> simp [Party.other]
    by_contra hlt
    have hle : s.epoch P.other ≤ pos.epoch := by omega
    have hh := healedBy_mono Δ hle (healedBy_mono Δ hmin_le hsafe)
    rw [hh] at hnot_healed; cases hnot_healed

lemma canon_mem_targetsL_of_safeCh (_hΔ : 0 < Δ) {s₁ : GameState St Msg C} (hi : InvEpoch s₁)
    {P : Party} {i : ℕ} (hsafe : s₁.safeCh Δ P = true) (hti : s₁.epoch P = i) :
    canon i s₁ ∈ admissibleLastLeakGuesses Δ i :=
  max?_mem_targetsL_of_forall Δ fun l hl => by
    simp only [List.mem_filter] at hl
    rcases hi.leaks_le_tL l hl.1 with ⟨m, hm, hlm⟩
    unfold GameState.safeCh at hsafe
    rw [hm, hti] at hsafe
    simp only [healedBy, decide_eq_true_eq] at hsafe
    omega

/-! ### Probability masking lemmas -/

lemma ite_bind {m : Type → Type} [Monad m] {α β : Type} {c : Bool}
    (x : m α) (f g : α → m β) :
    (if c then x >>= f else x >>= g) = (x >>= fun a => if c then f a else g a) := by
  cases c <;> rfl

lemma evalDist_select_swap (x y : ProbComp Bool) :
    𝒟[do let sel ← $ᵗ Bool; if sel then x else y] =
      𝒟[do let sel ← $ᵗ Bool; if sel then y else x] := by
  rw [← ProbComp.evalDist_bind_not_uniformBool (fun sel => if sel then y else x)]
  exact evalDist_bind_congr ($ᵗ Bool : ProbComp Bool) _ _ fun sel => by cases sel <;> rfl

lemma evalDist_uniformBool_ite_true (x y : ProbComp Bool) :
    𝒟[do let sel ← $ᵗ Bool; if sel then x else y] {true} =
      (𝒟[x] {true} + 𝒟[y] {true}) / 2 := by
  rw [evalDist_bind_of_discrete,
    Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable,
    lintegral_fintype, Fintype.sum_bool]
  simp [div_eq_mul_inv, add_mul]

lemma boolDist_le_of_select_eq (x₀ x₁ y₀ y₁ z₀ z₁ : ProbComp Bool)
    (h₀ : 𝒟[do let sel ← $ᵗ Bool; if sel then x₀ else $ᵗ Bool] =
      𝒟[do let sel ← $ᵗ Bool; if sel then y₀ else z₀])
    (h₁ : 𝒟[do let sel ← $ᵗ Bool; if sel then x₁ else $ᵗ Bool] =
      𝒟[do let sel ← $ᵗ Bool; if sel then y₁ else z₁]) :
    𝒟[x₀].boolDist 𝒟[x₁] ≤ 𝒟[y₀].boolDist 𝒟[y₁] + 𝒟[z₀].boolDist 𝒟[z₁] := by
  have ht₀ : (𝒟[do let sel ← $ᵗ Bool; if sel then x₀ else $ᵗ Bool] {true}).toReal =
      (𝒟[do let sel ← $ᵗ Bool; if sel then y₀ else z₀] {true}).toReal := by rw [h₀]
  have ht₁ : (𝒟[do let sel ← $ᵗ Bool; if sel then x₁ else $ᵗ Bool] {true}).toReal =
      (𝒟[do let sel ← $ᵗ Bool; if sel then y₁ else z₁] {true}).toReal := by rw [h₁]
  rw [evalDist_uniformBool_ite_true, evalDist_uniformBool_ite_true] at ht₀ ht₁
  have hfin : ∀ w : ProbComp Bool, 𝒟[w] {true} ≠ ⊤ := fun w => measure_ne_top 𝒟[w] {true}
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat,
    ENNReal.toReal_add (hfin _) (hfin _)] at ht₀ ht₁
  rw [← ENNReal.toReal_le_toReal (Measure.boolDist_ne_top 𝒟[x₀] 𝒟[x₁])
      (ENNReal.add_ne_top.mpr ⟨Measure.boolDist_ne_top 𝒟[y₀] 𝒟[y₁],
        Measure.boolDist_ne_top 𝒟[z₀] 𝒟[z₁]⟩),
    ENNReal.toReal_add (Measure.boolDist_ne_top 𝒟[y₀] 𝒟[y₁])
      (Measure.boolDist_ne_top 𝒟[z₀] 𝒟[z₁]),
    Measure.toReal_boolDist, Measure.toReal_boolDist, Measure.toReal_boolDist]
  have hdiff : (𝒟[x₀] {true}).toReal - (𝒟[x₁] {true}).toReal =
      ((𝒟[y₀] {true}).toReal - (𝒟[y₁] {true}).toReal) +
        ((𝒟[z₀] {true}).toReal - (𝒟[z₁] {true}).toReal) := by linarith
  rw [hdiff]
  exact abs_add_le _ _

lemma validGuess_of_mem_targetsL (_hΔ : 0 < Δ) {i : ℕ} {tL : Option ℕ}
    (htL : tL ∈ admissibleLastLeakGuesses Δ i) : lastLeakGuessAdmissible Δ tL i = true := by
  unfold admissibleLastLeakGuesses at htL
  unfold lastLeakGuessAdmissible healedBy
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at htL
  rcases htL with rfl | ⟨m, hm, rfl⟩
  · rfl
  · simp only [decide_eq_true_eq]; omega

lemma boolBias_le_add_two_mul_boolDist (μ ν : Measure Bool)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.boolBias ≤ ν.boolBias + 2 * μ.boolDist ν := by
  rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure μ,
    Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure ν,
    Measure.boolDist, ← mul_add]
  gcongr
  rw [add_comm]
  exact ENNReal.absDiff_triangle (μ {true}) (ν {true}) (1 / 2)

end SimRelAndInv

end CryptoGames.SM.Thm1.L18

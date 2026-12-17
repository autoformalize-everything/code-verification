/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.FSAEAD.HybridWith
public import Computational.Proofs.CryptoGames.FSAEAD.HybridProofDefs
public import Computational.Proofs.CryptoGames.FSAEAD.HybridWithProofDefs
import Computational.Proofs.CryptoGames.FSAEAD.HybridLazy

/-!
# Final Hybrids for ACD19 Theorem 5

**Checked by Lean.**

Proves that for a `q`-query adversary, `A_N^la` (`N ≥ q + maxSkip + 1`) accepts a lookahead forgery
with probability `0` (`final_la_idx`), and `A_N` (`N ≥ q`) outputs `true` with probability `1 / 2`
(`final_main_idx`).
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory CryptoGames.Lazy

namespace CryptoGames.FSAEAD.Thm5.Ends

variable {CK MK AD M C : Type}

local notation "St" => HSt CK MK AD M C
local notation "HS" => HState CK MK AD M C
local notation "SP" => StateT (HSt CK MK AD M C) ProbComp
local notation "noOps" => (none : Option (SpecialOps AD M C ProbComp))
local notation "GameDom" =>
  OracleSpec.Domain (unifSpec + spec (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M (ℕ × C))
local notation "AdvComp" =>
  AdversaryComp (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M (ℕ × C)

/-! ## Key-generation and oracle support lemmas -/

private theorem mem_support_pure_st {α : Type} {a u : α} {s s' : St}
    (h : (u, s') ∈ support ((pure a : SP α).run s)) : u = a ∧ s' = s := by
  simpa only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] using h

private theorem mem_support_mod_pure {α : Type} {f : HS → HS} {a u : α} {s s' : St}
    (h : (u, s') ∈ support ((do modifyH f; pure a : SP α).run s)) :
    u = a ∧ s'.1 = f s.1 ∧ s'.2 = s.2 := by
  simpa only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure,
    Set.mem_singleton_iff, Prod.ext_iff] using h

theorem mem_support_sampleH {α : Type} {p : ProbComp α} {s s' : St} {a : α}
    (h : (a, s') ∈ support ((sampleH p : SP α).run s)) : s' = s := by
  simp only [sampleH_run, map_eq_bind_pure_comp, Function.comp_apply,
    MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h
  rcases h with ⟨_, _, _, hs⟩; exact Prod.ext hs.1 hs.2

section GenSupport

variable [SampleableType MK] (G : ℕ → PRGScheme CK (CK × MK))

private theorem mem_support_genStep {P : Params} {D : ℕ → ProbComp (CK × MK)}
    {s s' : St} {u : Unit}
    (h : (u, s') ∈ support ((genStep G P D : SP Unit).run s)) :
    ∃ ks, s'.1 = { s.1 with keys := ks } := by
  rcases s with ⟨st, sl⟩
  cases sl with
  | seed _ =>
    simp only [genStep, StateT.run_mk, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h
    exact ⟨_, h.2.1⟩
  | mat pos _ =>
    by_cases hlt : st.keys.length < pos <;>
      simp only [genStep, StateT.run_mk, hlt, ↓reduceIte, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h
    · rcases h with ⟨_, _, _, hst, _⟩; exact ⟨_, hst⟩
    · exact ⟨_, h.2.1⟩
  | unknown =>
    by_cases hlt : st.keys.length < P.j <;>
      simp only [genStep, StateT.run_mk, hlt, ↓reduceIte, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h <;>
      · rcases h with ⟨_, _, _, hst, _⟩; exact ⟨_, hst⟩

theorem mem_support_genUpTo {P : Params} {D : ℕ → ProbComp (CK × MK)}
    {i : ℕ} {s s' : St} {u : Unit}
    (h : (u, s') ∈ support ((genUpTo G P D i : SP Unit).run s)) :
    ∃ ks, s'.1 = { s.1 with keys := ks } := by
  have hgenN : ∀ (n : ℕ) {s s' : St} {u : Unit},
      (u, s') ∈ support ((genN G P D n : SP Unit).run s) →
      ∃ ks, s'.1 = { s.1 with keys := ks } := by
    intro n; induction n with
    | zero => intro s _ _ h; exact ⟨s.1.keys, by rw [(mem_support_pure_st h).2]⟩
    | succ _ ih =>
      intro _ _ _ h
      simp only [genN, StateT.run_bind, MonadAttach.mem_support_bind] at h
      rcases h with ⟨⟨_, _⟩, h₁, h₂⟩
      rcases mem_support_genStep G h₁ with ⟨_, hks₁⟩
      rcases ih h₂ with ⟨ks₂, hks₂⟩
      exact ⟨ks₂, by rw [hks₂, hks₁]⟩
  simp only [genUpTo, StateT.run_bind, getH_run, pure_bind] at h
  exact hgenN _ h

end GenSupport

theorem mem_newSkipped_iff {iB i x : ℕ} : x ∈ newSkipped iB i ↔ iB < x ∧ x < i := by
  simp only [newSkipped, List.mem_reverse, List.mem_range'_1]; omega

theorem mem_support_decIdx (ae : AEADScheme MK (ℕ × AD) M C) {P : Params} {hint : Option M}
    {i : ℕ} {a : AD} {e : C} {s s' : St} {r : Option M}
    (h : (r, s') ∈ support ((decIdx ae P noOps hint i a e).run s)) :
    s' = s ∧ (∀ msg, hint = some msg → r = some msg) := by
  unfold decIdx at h
  cases hint with
  | some _ => rcases mem_support_pure_st h with ⟨hr, hs⟩; exact ⟨hs, by rintro _ ⟨⟩; exact hr⟩
  | none =>
    simp only [StateT.run_bind, getH_run, pure_bind, reduceCtorEq, false_implies, implies_true,
      and_true] at h ⊢
    split at h
    · exact (mem_support_pure_st h).2
    · exact absurd ‹noOps = some _› (by simp)
    · exact (mem_support_pure_st h).2

theorem mem_support_encIdx (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    {P : Params} {i : ℕ} {a : AD} {msg : M} {s s' : St} {e : C}
    (h : (e, s') ∈ support ((encIdxWith ideal ae P noOps i a msg).run s)) :
    s' = s := by
  unfold encIdxWith at h
  simp only [StateT.run_bind, getH_run, pure_bind] at h
  split at h
  · exact mem_support_sampleH h
  · exact absurd ‹noOps = some _› (by simp)
  · split at h
    · exact (mem_support_pure_st h).2
    · exact mem_support_sampleH h

theorem mem_support_senderKey [SampleableType CK] (G : ℕ → PRGScheme CK (CK × MK)) {s s' : St}
    {w : CK} (h : (w, s') ∈ support ((senderKey G : SP CK).run s)) : s'.1 = s.1 := by
  unfold senderKey at h
  simp only [StateT.run_bind, getH_run, pure_bind] at h
  split at h
  · exact congrArg Prod.fst (mem_support_pure_st h).2
  · rcases s with ⟨_, sl⟩
    cases sl <;>
      simp only [reveal, StateT.run_mk, support_pure, Set.mem_singleton_iff,
        MonadAttach.mem_support_bind, Prod.ext_iff] at h
    · rcases h with ⟨_, _, _, hst, _⟩; exact hst
    · exact h.2.1
    · rcases h with ⟨_, _, _, hst, _⟩; exact hst

section ReceiveSupport

variable [SampleableType MK]
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)

theorem mem_support_receiveH_none {P : Params} {D : ℕ → ProbComp (CK × MK)} {hint : Option M}
    {a : AD} {i : ℕ} {e : C} {s s' : St}
    (h : (none, s') ∈ support ((receiveH ae G maxSkip P D noOps hint a (i, e)).run s)) :
    (∃ ks, s'.1 = { s.1 with keys := ks }) ∧
      ∀ msg, hint = some msg → i ≤ s.1.receiverIdx + maxSkip + 1 → i ≤ s.1.lastSentIdx →
        (s.1.receiverIdx < i ∨ i ∈ s.1.skipped) → False := by
  unfold receiveH at h
  simp only [StateT.run_bind, getH_run, pure_bind] at h
  have hdec_none : ∀ {s₀ : St} {ks : List MK} (mod : HS → HS), s₀.1 = { s.1 with keys := ks } →
      (none, s') ∈ support
        ((decIdx ae P noOps hint i a e >>= fun r =>
          match r with
          | some msg => do modifyH mod; pure (some (i, msg))
          | none => pure none).run s₀) →
      (∃ ks, s'.1 = { s.1 with keys := ks }) ∧ ∀ msg, hint = some msg → False := by
    intro s₀ ks _ hs₀ hd
    rw [StateT.run_bind, MonadAttach.mem_support_bind] at hd
    rcases hd with ⟨⟨r, _⟩, h₁, h₂⟩
    rcases mem_support_decIdx ae h₁ with ⟨rfl, hhint⟩
    cases r with
    | some _ => exact absurd (mem_support_mod_pure h₂).1 (by simp)
    | none => exact ⟨⟨ks, by rw [(mem_support_pure_st h₂).2, hs₀]⟩, fun m hm => nomatch hhint m hm⟩
  split at h
  · have := hdec_none _ rfl h; exact ⟨this.1, fun m hm _ _ _ => this.2 m hm⟩
  · rename_i hmem
    split at h
    · refine ⟨⟨s.1.keys, by rw [(mem_support_pure_st h).2]⟩, fun _ _ _ _ hpos => ?_⟩
      exact hpos.elim (fun _ => by omega) fun hi_sk => hmem (List.elem_eq_true_of_mem hi_sk)
    · split at h
      · rename_i hla
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hla
        exact ⟨⟨s.1.keys, by rw [(mem_support_pure_st h).2]⟩, fun _ _ _ _ _ => by have := hla.1.2; omega⟩
      · rw [StateT.run_bind, MonadAttach.mem_support_bind] at h
        rcases h with ⟨⟨_, _⟩, h₁, h₂⟩
        rcases mem_support_genUpTo G h₁ with ⟨_, hks⟩
        have := hdec_none _ hks h₂; exact ⟨this.1, fun m hm _ _ _ => this.2 m hm⟩

theorem mem_support_receiveH_some {P : Params} {D : ℕ → ProbComp (CK × MK)} {hint : Option M}
    {a : AD} {i i' : ℕ} {e : C} {m' : M} {s s' : St}
    (hsk : ∀ x ∈ s.1.skipped, x ≤ s.1.receiverIdx)
    (h : (some (i', m'), s') ∈ support ((receiveH ae G maxSkip P D noOps hint a (i, e)).run s)) :
    i' = i ∧ (∀ msg, hint = some msg → m' = msg) ∧
      max s.1.receiverIdx i' ≤ s.1.receiverIdx + (maxSkip + 1) ∧
      (∀ x ∈ s'.1.skipped, x ≤ max s.1.receiverIdx i') ∧
      (∀ x, x ≠ i' → (s.1.receiverIdx < x ∨ x ∈ s.1.skipped) →
        max s.1.receiverIdx i' < x ∨ x ∈ s'.1.skipped) ∧
      (∃ ks sk, s'.1 = { s.1 with keys := ks, skipped := sk }) ∧
      ((i' ≤ s.1.receiverIdx ∨
          (P.la = false → s.1.isCompromised i' = false → i' ≤ s.1.lastSentIdx)) ∧
        (∀ N, P = hp N N P.la → i' ≤ N →
          hint = none → s.1.isCompromised i' = true)) := by
  have hdec_some : ∀ {s₀ : St} {ks : List MK} (mod : HS → HS), s₀.1 = { s.1 with keys := ks } →
      (some (i', m'), s') ∈ support
        ((decIdx ae P noOps hint i a e >>= fun r =>
          match r with
          | some msg => do modifyH mod; pure (some (i, msg))
          | none => pure none).run s₀) →
      i' = i ∧ (∀ msg, hint = some msg → m' = msg) ∧ s'.1 = mod s₀.1 ∧
        (∀ N, P = hp N N P.la → i ≤ N → hint = none → s.1.isCompromised i = true) := by
    intro s₀ ks mod hs₀ hd
    rw [StateT.run_bind, MonadAttach.mem_support_bind] at hd
    rcases hd with ⟨⟨r, s₁⟩, h₁, h₂⟩
    rcases mem_support_decIdx ae h₁ with ⟨rfl, hhint⟩
    cases r with
    | none => exact absurd (mem_support_pure_st h₂).1 (by simp)
    | some msg =>
      rcases mem_support_mod_pure h₂ with ⟨hpair, hst', _⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpair)
      refine ⟨rfl, fun m hm => Option.some.inj (hhint m hm), hst', fun N hP hN hnone => ?_⟩
      subst hnone; rw [hP] at h₁
      by_contra hc; simp only [Bool.not_eq_true] at hc
      have hk : kind (hp N N P.la) noOps s₁.1 i' = .ideal := by
        simp [kind, hp, hN, show s₁.1.isCompromised i' = false by rw [hs₀]; exact hc]
      simp [decIdx, getH, onH, hk] at h₁
  unfold receiveH at h
  simp only [StateT.run_bind, getH_run, pure_bind] at h
  split at h
  · rename_i hmem
    have hi_le : i ≤ s.1.receiverIdx := hsk i (List.mem_of_elem_eq_true hmem)
    rcases hdec_some _ rfl h with ⟨rfl, hm, hst', hcomp⟩
    refine ⟨rfl, hm, by omega, ?_, ?_, ⟨s.1.keys, _, by rw [hst']⟩, Or.inl hi_le, hcomp⟩
    · intro x hx; rw [hst'] at hx; have := hsk x (List.mem_filter.1 hx).1; omega
    · intro x hne hx; rw [hst']
      exact hx.imp (fun _ => by omega) fun hx => List.mem_filter.2 ⟨hx, by simpa [bne_iff_ne]⟩
  · split at h
    · simp at h
    · rename_i hwin
      split at h
      · simp at h
      · rename_i hguard
        rw [StateT.run_bind, MonadAttach.mem_support_bind] at h
        rcases h with ⟨⟨_, _⟩, h₁, h₂⟩
        rcases mem_support_genUpTo G h₁ with ⟨ks, hks⟩
        rcases hdec_some _ hks h₂ with ⟨rfl, hm, hst', hcomp⟩
        refine ⟨rfl, hm, by omega, ?_, ?_, ⟨ks, _, by rw [hst', hks]⟩, Or.inr fun hla hnc => ?_, hcomp⟩
        · intro x hx; rw [hst', hks] at hx; simp only [List.mem_append, mem_newSkipped_iff] at hx
          rcases hx with ⟨_, _⟩ | hx
          · omega
          · have := hsk x hx; omega
        · intro x hne hx; rw [hst', hks]; simp only [List.mem_append, mem_newSkipped_iff]
          rcases hx with hx | hx
          · by_cases hxi : x < i'
            · exact Or.inr (Or.inl ⟨hx, hxi⟩)
            · exact Or.inl (by omega)
          · exact Or.inr (Or.inr hx)
        · by_contra hgt; apply hguard
          simp only [hla, hnc, Bool.not_false, Bool.true_and, Bool.and_true, decide_eq_true_eq]
          omega

end ReceiveSupport

/-! ## Shared query-bounded support induction -/

section SimSupport

variable [SampleableType MK] [SampleableType CK]
  [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  (ideal : ℕ × AD → ProbComp C)
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)

private theorem inv_simulateQ {N : ℕ} {la : Bool} {α : Type}
    {I : ℕ → HS → Prop} {Q : HS → Prop}
    (hQ : ∀ rem st, I rem st → Q st)
    (htx : ∀ {rem} {s s' : St} {q u}, 0 < rem → I rem s.1 →
      (u, s') ∈ support ((transmitHWith ideal ae G (hp N N la) (DG G) noOps q).run s) → I (rem - 1) s'.1)
    (hch : ∀ {rem} {s s' : St} {q u}, 0 < rem → I rem s.1 →
      (u, s') ∈ support ((challengeHWith ideal ae G (hp N N la) (DG G) noOps q).run s) → I (rem - 1) s'.1)
    (hcs : ∀ {rem} {s s' : St} {q u}, I rem s.1 →
      (u, s') ∈ support ((corruptSenderH G (hp N N la) q : SP _).run s) → I (rem - 1) s'.1)
    (hcr : ∀ {rem} {s s' : St} {q u}, I rem s.1 →
      (u, s') ∈ support ((corruptReceiverH G (hp N N la) q : SP _).run s) → I (rem - 1) s'.1)
    (hdel : ∀ {rem} {s s' : St} {q u}, 0 < rem → I rem s.1 →
      (u, s') ∈ support ((deliverH ae G maxSkip (hp N N la) (DG G) noOps q).run s) → I (rem - 1) s'.1)
    (hinj : ∀ {rem} {s s' : St} {q u}, 0 < rem → I rem s.1 →
      (u, s') ∈ support ((injectH ae G maxSkip (hp N N la) (DG G) noOps q).run s) → I (rem - 1) s'.1)
    {p : GameDom → Prop} [DecidablePred p] (hp_inl : ∀ t, ¬ p (.inl t)) (hp_inr : ∀ t, p (.inr t))
    (oa : AdvComp α) :
    ∀ {rem : ℕ} {s : St} {z : α × St}, oa.IsQueryBoundP p rem → I rem s.1 →
      z ∈ support ((simulateQ (implWith ideal ae G maxSkip (hp N N la) (DG G) noOps) oa).run s) →
      Q z.2.1 := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro rem s z _ hinv hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ hQ rem s.1 hinv
  | query_bind t _ ih =>
    intro rem s z hq hinv hz
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [simulateQ_query_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨⟨u, s₁⟩, h₁, h₂⟩
    rcases t with t | (((((q | q) | q) | q) | q) | q)
    · have hs₁ := mem_support_sampleH h₁; subst hs₁
      exact ih u (by simpa [hp_inl t] using hq.2 u) hinv h₂
    all_goals
      have hrem : 0 < rem := hq.1.resolve_left (not_not.mpr (hp_inr _))
      have hq' := by simpa [hp_inr] using hq.2 u
      simp only [monadLift_self] at h₁
    · exact ih u hq' (htx hrem hinv h₁) h₂
    · exact ih u hq' (hch hrem hinv h₁) h₂
    · exact ih u hq' (hcs (q := q) hinv h₁) h₂
    · exact ih u hq' (hcr (q := q) hinv h₁) h₂
    · exact ih u hq' (hdel hrem hinv h₁) h₂
    · exact ih u hq' (hinj hrem hinv h₁) h₂

omit [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
private theorem mem_support_send_step {N : ℕ} {la : Bool} {s s' : St}
    {a : AD} {msg : M} {f : C → HS → HS} {u : Option (ℕ × C)}
    (h : (u, s') ∈ support
      ((do
        genUpTo G (hp N N la) (DG G) (s.1.lastSentIdx + 1)
        let e ← encIdxWith ideal ae (hp N N la) none (s.1.lastSentIdx + 1) a msg
        modifyH (f e)
        pure (some (s.1.lastSentIdx + 1, e)) : SP _).run s)) :
    ∃ ks e, s'.1 = f e { s.1 with keys := ks } := by
  simp only [StateT.run_bind, MonadAttach.mem_support_bind, modifyH_run, pure_bind,
    StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h
  rcases h with ⟨⟨_, _⟩, h₁, ⟨e, _⟩, h₂, _, hst', _⟩
  rcases mem_support_genUpTo G h₁ with ⟨ks, hks⟩
  rw [mem_support_encIdx ideal ae h₂, hks] at hst'
  exact ⟨ks, e, hst'⟩

end SimSupport

/-! ## Lookahead final hybrid -/

/-- Support invariant for the final lookahead hybrid `A_N^la`. -/
structure InvLA (maxSkip N rem : ℕ) (st : HS) : Prop where
  lf_false : st.lf = false
  corr_none : st.senderCorruptedAt = none
  sent_bound : st.lastSentIdx + rem + (maxSkip + 1) ≤ N
  rcv_le_sent : st.receiverIdx ≤ st.lastSentIdx
  skipped_le : ∀ x ∈ st.skipped, x ≤ st.receiverIdx
  inTransit_wf : ∀ r ∈ st.inTransit, r.ct.1 = r.idx ∧ r.idx ≤ st.lastSentIdx

theorem InvLA.mono {maxSkip N rem₁ rem₂ : ℕ} {st : HS} (h : InvLA maxSkip N rem₂ st)
    (hle : rem₁ ≤ rem₂) : InvLA maxSkip N rem₁ st :=
  ⟨h.lf_false, h.corr_none, by have := h.sent_bound; omega, h.rcv_le_sent,
    h.skipped_le, h.inTransit_wf⟩

section FinalLA

variable [SampleableType MK] [SampleableType CK]
  [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  (ideal : ℕ × AD → ProbComp C)
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)

omit [SampleableType MK] [SampleableType CK]
  [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
private theorem invLA_of_send {N rem : ℕ} (hrem : 0 < rem) {st : HS}
    (hinv : InvLA maxSkip N rem st) (a : AD) (msg : M) (e : C) (challs : List ℕ) (ks : List MK) :
    InvLA maxSkip N (rem - 1)
      { st with
        lastSentIdx := st.lastSentIdx + 1
        inTransit := ⟨st.lastSentIdx + 1, a, msg, (st.lastSentIdx + 1, e)⟩ :: st.inTransit
        challengesInTransit := challs
        keys := ks } :=
  ⟨hinv.lf_false, hinv.corr_none, by dsimp; have := hinv.sent_bound; omega,
    by dsimp; have := hinv.rcv_le_sent; omega, hinv.skipped_le, fun r hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · exact ⟨rfl, le_rfl⟩
      · rcases hinv.inTransit_wf r hr with ⟨h1, h2⟩; exact ⟨h1, by dsimp; omega⟩⟩

omit [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
theorem invLA_transmitH {N rem : ℕ} (hrem : 0 < rem) {s s' : St} {q : AD × M} {u : Option (ℕ × C)}
    (hinv : InvLA maxSkip N rem s.1)
    (h : (u, s') ∈ support ((transmitHWith ideal ae G (hp N N true) (DG G) noOps q).run s)) :
    InvLA maxSkip N (rem - 1) s'.1 := by
  unfold transmitHWith at h; simp only [StateT.run_bind, getH_run, pure_bind] at h; split at h
  · exact (mem_support_pure_st h).2 ▸ hinv.mono (by omega)
  · rcases mem_support_send_step ideal ae G h with ⟨ks, e, hst'⟩
    exact hst' ▸ invLA_of_send maxSkip hrem hinv q.1 q.2 e s.1.challengesInTransit ks

omit [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
theorem invLA_challengeH {N rem : ℕ} (hrem : 0 < rem) {s s' : St} {q : AD × M × M}
    {u : Option (ℕ × C)} (hinv : InvLA maxSkip N rem s.1)
    (h : (u, s') ∈ support ((challengeHWith ideal ae G (hp N N true) (DG G) noOps q).run s)) :
    InvLA maxSkip N (rem - 1) s'.1 := by
  unfold challengeHWith at h; simp only [StateT.run_bind, getH_run, pure_bind] at h; split at h
  · exact (mem_support_pure_st h).2 ▸ hinv.mono (by omega)
  · rcases mem_support_send_step ideal ae G h with ⟨ks, e, hst'⟩
    exact hst' ▸ invLA_of_send maxSkip hrem hinv q.1 _ e
      ((s.1.lastSentIdx + 1) :: s.1.challengesInTransit) ks

omit [SampleableType MK] [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
theorem invLA_corruptSenderH {N rem : ℕ} {s s' : St} (q : Unit)
    {u : Option (RatchetSenderState CK)} (hinv : InvLA maxSkip N rem s.1)
    (h : (u, s') ∈ support
      ((corruptSenderH (m := ProbComp) (AD := AD) (M := M) (C := C) G (hp N N true) q).run s)) :
    InvLA maxSkip N (rem - 1) s'.1 := by
  have hinv' := hinv.mono (rem₁ := rem - 1) (by omega)
  unfold corruptSenderH at h; simp only [StateT.run_bind, getH_run, pure_bind] at h; split at h
  · exact (mem_support_pure_st h).2 ▸ hinv'
  · simp only [hp_la, ↓reduceIte] at h
    rw [(mem_support_mod_pure h).2.1]; exact ⟨hinv'.1, hinv'.2, hinv'.3, hinv'.4, hinv'.5, hinv'.6⟩

omit [SampleableType MK] [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
theorem invLA_corruptReceiverH {N rem : ℕ} {s s' : St} (q : Unit)
    {u : Option (RatchetSenderState CK × RatchetReceiverState CK MK)}
    (hinv : InvLA maxSkip N rem s.1)
    (h : (u, s') ∈ support
      ((corruptReceiverH (m := ProbComp) (AD := AD) (M := M) (C := C) (MK := MK)
        G (hp N N true) q).run s)) :
    InvLA maxSkip N (rem - 1) s'.1 := by
  have hinv' := hinv.mono (rem₁ := rem - 1) (by omega)
  unfold corruptReceiverH at h; simp only [StateT.run_bind, getH_run, pure_bind] at h; split at h
  · exact (mem_support_pure_st h).2 ▸ hinv'
  · simp only [hp_la, ↓reduceIte] at h
    rw [(mem_support_mod_pure h).2.1]; exact ⟨hinv'.1, hinv'.2, hinv'.3, hinv'.4, hinv'.5, hinv'.6⟩

theorem invLA_deliverH {N rem : ℕ} (_hrem : 0 < rem) {s s' : St} {q : AD × (ℕ × C)}
    {u : Option (ReceiveResult M)} (hinv : InvLA maxSkip N rem s.1)
    (h : (u, s') ∈ support ((deliverH ae G maxSkip (hp N N true) (DG G) noOps q).run s)) :
    InvLA maxSkip N (rem - 1) s'.1 := by
  have hinv' := hinv.mono (rem₁ := rem - 1) (by omega)
  unfold deliverH at h; simp only [StateT.run_bind, getH_run, pure_bind] at h
  split at h
  · exact (mem_support_pure_st h).2 ▸ hinv'
  · split at h
    · exact (mem_support_pure_st h).2 ▸ hinv'
    · rename_i _ r hfind
      have hr_pred := List.find?_some hfind; simp only [Bool.and_eq_true, beq_iff_eq] at hr_pred
      rcases q with ⟨_, i, _⟩
      rcases hinv.inTransit_wf r (List.mem_of_find?_eq_some hfind) with ⟨hct1, hr_sent⟩
      have hi_eq : i = r.idx := by have := congrArg Prod.fst hr_pred.2; dsimp at this; omega
      rw [StateT.run_bind, MonadAttach.mem_support_bind] at h
      rcases h with ⟨⟨res, _⟩, h₁, h₂⟩
      cases res with
      | none =>
        rcases (mem_support_receiveH_none ae G maxSkip h₁).1 with ⟨_, hks⟩
        rw [(mem_support_mod_pure h₂).2.1, hks]
        exact ⟨hinv'.1, hinv'.2, hinv'.3, hinv'.4, hinv'.5, hinv'.6⟩
      | some p =>
        rcases p with ⟨i', m'⟩
        have ⟨rfl, _, _, hsk₁, _, ⟨_, _, hks⟩, _⟩ :=
          mem_support_receiveH_some ae G maxSkip hinv.skipped_le h₁
        rw [(mem_support_mod_pure h₂).2.1]
        refine ⟨by simp [HState.removeFromTransit, hks, hinv.lf_false],
          by simp [HState.removeFromTransit, hks, hinv.corr_none],
          by simp only [HState.removeFromTransit]; rw [hks]; exact hinv'.sent_bound,
          by simp only [HState.removeFromTransit]; rw [hks]; dsimp; have := hinv.rcv_le_sent; omega,
          fun x hx => by simp only [HState.removeFromTransit] at hx ⊢; rw [hks]; exact hsk₁ x hx,
          fun r' hr' => by
            simp only [HState.removeFromTransit, hks, List.mem_filter] at hr' ⊢
            exact hinv.inTransit_wf r' hr'.1⟩

omit [DecidableEq M] in
theorem invLA_injectH {N rem : ℕ} (_hrem : 0 < rem) {s s' : St} {q : AD × (ℕ × C)}
    {u : Option (ReceiveResult M)} (hinv : InvLA maxSkip N rem s.1)
    (h : (u, s') ∈ support ((injectH ae G maxSkip (hp N N true) (DG G) noOps q).run s)) :
    InvLA maxSkip N (rem - 1) s'.1 := by
  have hinv' := hinv.mono (rem₁ := rem - 1) (by omega)
  unfold injectH at h; simp only [StateT.run_bind, getH_run, pure_bind] at h
  split at h
  · exact (mem_support_pure_st h).2 ▸ hinv'
  · rw [StateT.run_bind, MonadAttach.mem_support_bind] at h
    rcases h with ⟨⟨res, _⟩, h₁, h₂⟩; rcases q with ⟨_, i, _⟩
    cases res with
    | none =>
      rcases (mem_support_receiveH_none ae G maxSkip h₁).1 with ⟨_, hks⟩
      rw [(mem_support_pure_st h₂).2, hks]
      exact ⟨hinv'.1, hinv'.2, hinv'.3, hinv'.4, hinv'.5, hinv'.6⟩
    | some p =>
      rcases p with ⟨i', m'⟩
      have ⟨rfl, _, hmax, _, _, _, _, hcomp⟩ :=
        mem_support_receiveH_some ae G maxSkip hinv.skipped_le h₁
      have hc := hcomp N rfl (by have := hinv.rcv_le_sent; have := hinv.sent_bound; omega) rfl
      simp [HState.isCompromised, hinv.corr_none] at hc

theorem final_la_idx (A : RatchetAdversary CK MK AD M C) (q : ℕ) (hq : MakesAtMostQueries A q) :
    𝒟[hybridA ideal ae G maxSkip (q + (maxSkip + 1)) true A] {true} = 0 := by
  let N := q + (maxSkip + 1)
  rw [MakesAtMostQueries] at hq
  have hrun : ∀ b : Bool,
      𝒟[(simulateQ (implWith ideal ae G maxSkip (hp N N true) (DG G) noOps) A).run (hInit b .unknown) >>=
        fun z => pure (hOut true z)] =
      𝒟[(pure false : ProbComp Bool)] := fun b => by
    have hinv₀ : InvLA maxSkip N q (hInit (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C) b .unknown).1 :=
      ⟨rfl, rfl, by simp [hInit, N], by simp [hInit], by simp [hInit], by simp [hInit]⟩
    rw [evalDist_bind_congr_of_support _ _ (fun _ => pure false)]
    · exact OracleComp.evalDist_bind_const _ _
    · intro z hz
      have hlf := inv_simulateQ ideal ae G maxSkip (I := InvLA maxSkip N)
        (Q := fun st => st.lf = false) (fun _ _ h => h.lf_false)
        (fun hr hi h => invLA_transmitH ideal ae G maxSkip hr hi h)
        (fun hr hi h => invLA_challengeH ideal ae G maxSkip hr hi h)
        (fun hi h => invLA_corruptSenderH G maxSkip _ hi h)
        (fun hi h => invLA_corruptReceiverH G maxSkip _ hi h)
        (fun hr hi h => invLA_deliverH ae G maxSkip hr hi h)
        (fun hr hi h => invLA_injectH ae G maxSkip hr hi h)
        (fun _ => by simp) (fun _ => by simp) A hq hinv₀ hz
      simp [hOut, hlf]
  unfold hybridA hRunWith; simp only [hp_la]
  rw [evalDist_bind_congr (liftM ($ᵗ Bool : ProbComp Bool)) _ (fun _ => pure false) hrun,
    OracleComp.evalDist_bind_const]; simp

end FinalLA

/-! ## Main final hybrid: `win = false` invariant -/

/-- Support invariant showing `st.b = b` and `st.win = false` in the final main hybrid `A_N`. -/
structure InvWin (b : Bool) (maxSkip N rem : ℕ) (st : HS) : Prop where
  b_eq : st.b = b
  win_false : st.win = false
  sent_bound : st.lastSentIdx + rem ≤ N
  skipped_le : ∀ x ∈ st.skipped, x ≤ st.receiverIdx
  corr_le : ∀ c, st.senderCorruptedAt = some c → c ≤ st.lastSentIdx
  rcv_le_sent : st.senderCorruptedAt = none → st.receiverIdx ≤ st.lastSentIdx
  inTransit_wf : ∀ r ∈ st.inTransit,
    r.ct.1 = r.idx ∧ r.idx ≤ st.lastSentIdx ∧
      (st.isCompromised r.idx = false → st.receiverIdx < r.idx ∨ r.idx ∈ st.skipped)

theorem InvWin.mono {b : Bool} {maxSkip N rem₁ rem₂ : ℕ} {st : HS}
    (h : InvWin b maxSkip N rem₂ st) (hle : rem₁ ≤ rem₂) : InvWin b maxSkip N rem₁ st :=
  ⟨h.b_eq, h.win_false, by have := h.sent_bound; omega,
    h.skipped_le, h.corr_le, h.rcv_le_sent, h.inTransit_wf⟩

section FinalMainWin

variable [SampleableType MK] [SampleableType CK]
  [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  (ideal : ℕ × AD → ProbComp C)
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)

omit [SampleableType MK] [SampleableType CK]
  [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
private theorem invWin_of_send {b : Bool} {N rem : ℕ} (hrem : 0 < rem) {st : HS}
    (hinv : InvWin b maxSkip N rem st) (a : AD) (msg : M) (e : C) (challs : List ℕ) (ks : List MK) :
    InvWin b maxSkip N (rem - 1)
      { st with
        lastSentIdx := st.lastSentIdx + 1
        inTransit := ⟨st.lastSentIdx + 1, a, msg, (st.lastSentIdx + 1, e)⟩ :: st.inTransit
        challengesInTransit := challs
        keys := ks } :=
  ⟨hinv.b_eq, hinv.win_false, by dsimp; have := hinv.sent_bound; omega, hinv.skipped_le,
    fun c hc => by dsimp at hc ⊢; have := hinv.corr_le c hc; omega,
    fun hn => by dsimp at hn ⊢; have := hinv.rcv_le_sent hn; omega,
    fun r hr => by
      dsimp only [HState.isCompromised] at hr ⊢
      rcases List.mem_cons.1 hr with rfl | hr
      · refine ⟨rfl, le_rfl, fun hc => ?_⟩
        cases hcorr : st.senderCorruptedAt with
        | none => exact Or.inl (by dsimp; have := hinv.rcv_le_sent hcorr; omega)
        | some c =>
          have := hinv.corr_le c hcorr
          simp only [hcorr, decide_eq_false_iff_not] at hc; omega
      · rcases hinv.inTransit_wf r hr with ⟨h1, h2, h3⟩; exact ⟨h1, by omega, h3⟩⟩

omit [SampleableType MK] [SampleableType CK]
  [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
private theorem invWin_of_accept {b : Bool} {N rem : ℕ} {st st₁ : HS} {i' remIdx : ℕ}
    {ks : List MK} {sk : List ℕ} {win' lf' ended' : Bool}
    (hinv : InvWin b maxSkip N rem st) (hinv' : InvWin b maxSkip N (rem - 1) st)
    (hks : st₁ = { st with keys := ks, skipped := sk })
    (hwin : win' = false) (hsk₁ : ∀ x ∈ st₁.skipped, x ≤ max st.receiverIdx i')
    (hsk_keep : ∀ x, x ≠ i' → (st.receiverIdx < x ∨ x ∈ st.skipped) →
      max st.receiverIdx i' < x ∨ x ∈ st₁.skipped)
    (hrcv : st.senderCorruptedAt = none → max st.receiverIdx i' ≤ st.lastSentIdx)
    (hidx_eq : remIdx = i') :
    InvWin b maxSkip N (rem - 1)
      (HState.removeFromTransit
        { st₁ with
          receiverIdx := max st₁.receiverIdx i'
          win := win'
          lf := lf'
          ended := ended' } remIdx) :=
  ⟨by simp [HState.removeFromTransit, hks, hinv.b_eq],
    by simp [HState.removeFromTransit, hwin],
    by simp only [HState.removeFromTransit]; rw [hks]; exact hinv'.sent_bound,
    fun x hx => by simp only [HState.removeFromTransit] at hx ⊢; rw [hks]; exact hsk₁ x hx,
    fun c hc => by simp only [HState.removeFromTransit, hks] at hc ⊢; exact hinv.corr_le c hc,
    fun hn => by simp only [HState.removeFromTransit, hks] at hn ⊢; exact hrcv hn,
    fun r' hr' => by
      simp only [HState.removeFromTransit, HState.isCompromised, hks, List.mem_filter,
        bne_iff_ne] at hr' ⊢
      rcases hinv.inTransit_wf r' hr'.1 with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun hc => by simpa [hks] using hsk_keep r'.idx (hidx_eq ▸ hr'.2) (h3 hc)⟩⟩

omit [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
theorem invWin_transmitH {b : Bool} {N rem : ℕ} (hrem : 0 < rem) {s s' : St} {q : AD × M}
    {u : Option (ℕ × C)} (hinv : InvWin b maxSkip N rem s.1)
    (h : (u, s') ∈ support ((transmitHWith ideal ae G (hp N N false) (DG G) noOps q).run s)) :
    InvWin b maxSkip N (rem - 1) s'.1 := by
  unfold transmitHWith at h; simp only [StateT.run_bind, getH_run, pure_bind] at h; split at h
  · exact (mem_support_pure_st h).2 ▸ hinv.mono (by omega)
  · rcases mem_support_send_step ideal ae G h with ⟨ks, e, hst'⟩
    exact hst' ▸ invWin_of_send maxSkip hrem hinv q.1 q.2 e s.1.challengesInTransit ks

omit [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
theorem invWin_challengeH {b : Bool} {N rem : ℕ} (hrem : 0 < rem) {s s' : St} {q : AD × M × M}
    {u : Option (ℕ × C)} (hinv : InvWin b maxSkip N rem s.1)
    (h : (u, s') ∈ support ((challengeHWith ideal ae G (hp N N false) (DG G) noOps q).run s)) :
    InvWin b maxSkip N (rem - 1) s'.1 := by
  unfold challengeHWith at h; simp only [StateT.run_bind, getH_run, pure_bind] at h; split at h
  · exact (mem_support_pure_st h).2 ▸ hinv.mono (by omega)
  · rcases mem_support_send_step ideal ae G h with ⟨ks, e, hst'⟩
    exact hst' ▸ invWin_of_send maxSkip hrem hinv q.1 _ e
      ((s.1.lastSentIdx + 1) :: s.1.challengesInTransit) ks

omit [SampleableType MK] [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
theorem invWin_corruptSenderH {b : Bool} {N rem : ℕ} {s s' : St} (q : Unit)
    {u : Option (RatchetSenderState CK)} (hinv : InvWin b maxSkip N rem s.1)
    (h : (u, s') ∈ support
      ((corruptSenderH (m := ProbComp) (AD := AD) (M := M) (C := C) G (hp N N false) q).run s)) :
    InvWin b maxSkip N (rem - 1) s'.1 := by
  have hinv' := hinv.mono (rem₁ := rem - 1) (by omega)
  unfold corruptSenderH at h; simp only [StateT.run_bind, getH_run, pure_bind] at h; split at h
  · exact (mem_support_pure_st h).2 ▸ hinv'
  · simp only [hp_la, Bool.false_eq_true, ↓reduceIte] at h
    rw [StateT.run_bind, MonadAttach.mem_support_bind] at h
    rcases h with ⟨⟨_, _⟩, h₁, h₂⟩
    have hst' := (mem_support_mod_pure h₂).2.1
    rw [mem_support_senderKey G h₁] at hst'; rw [hst']
    refine ⟨hinv'.1, hinv'.2, hinv'.3, hinv'.4, ?_, (fun h => nomatch h), ?_⟩
    · intro c hc; dsimp at hc ⊢; obtain rfl := Option.some.inj hc
      cases hcorr : s.1.senderCorruptedAt with
      | none => simp
      | some c₀ => simpa [hcorr] using hinv'.corr_le c₀ hcorr
    · intro r hr; dsimp [HState.isCompromised] at hr ⊢
      rcases hinv'.inTransit_wf r hr with ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun hc => h3 ?_⟩
      cases hcorr : s.1.senderCorruptedAt with
      | none => simp [HState.isCompromised, hcorr]
      | some _ => simpa [HState.isCompromised, hcorr] using hc

omit [SampleableType MK] [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
theorem invWin_corruptReceiverH {b : Bool} {N rem : ℕ} {s s' : St} (q : Unit)
    {u : Option (RatchetSenderState CK × RatchetReceiverState CK MK)}
    (hinv : InvWin b maxSkip N rem s.1)
    (h : (u, s') ∈ support
      ((corruptReceiverH (m := ProbComp) (AD := AD) (M := M) (C := C) (MK := MK)
        G (hp N N false) q).run s)) :
    InvWin b maxSkip N (rem - 1) s'.1 := by
  have hinv' := hinv.mono (rem₁ := rem - 1) (by omega)
  unfold corruptReceiverH at h; simp only [StateT.run_bind, getH_run, pure_bind] at h; split at h
  · exact (mem_support_pure_st h).2 ▸ hinv'
  · simp only [hp_la, Bool.false_eq_true, ↓reduceIte] at h
    rw [StateT.run_bind, MonadAttach.mem_support_bind] at h
    rcases h with ⟨⟨_, _⟩, h₁, h₂⟩
    rw [StateT.run_bind, getH_run, pure_bind] at h₂
    have hst' := (mem_support_mod_pure h₂).2.1
    rw [mem_support_senderKey G h₁] at hst'; rw [hst']
    exact ⟨hinv'.1, hinv'.2, hinv'.3, hinv'.4, hinv'.5, hinv'.6, hinv'.7⟩

theorem invWin_deliverH {b : Bool} {N rem : ℕ} (_hrem : 0 < rem) {s s' : St} {q : AD × (ℕ × C)}
    {u : Option (ReceiveResult M)} (hinv : InvWin b maxSkip N rem s.1)
    (h : (u, s') ∈ support ((deliverH ae G maxSkip (hp N N false) (DG G) noOps q).run s)) :
    InvWin b maxSkip N (rem - 1) s'.1 := by
  have hinv' := hinv.mono (rem₁ := rem - 1) (by omega)
  unfold deliverH at h; simp only [StateT.run_bind, getH_run, pure_bind] at h; split at h
  · exact (mem_support_pure_st h).2 ▸ hinv'
  · split at h
    · exact (mem_support_pure_st h).2 ▸ hinv'
    · rename_i _ r hfind
      have hr_pred := List.find?_some hfind; simp only [Bool.and_eq_true, beq_iff_eq] at hr_pred
      rcases q with ⟨_, i, _⟩
      rcases hinv.inTransit_wf r (List.mem_of_find?_eq_some hfind) with ⟨hct1, hr_sent, hr_pos⟩
      have hi_eq : i = r.idx := by have := congrArg Prod.fst hr_pred.2; dsimp at this; omega
      rw [StateT.run_bind, MonadAttach.mem_support_bind] at h; rcases h with ⟨⟨res, _⟩, h₁, h₂⟩
      cases res with
      | none =>
        rcases mem_support_receiveH_none ae G maxSkip h₁ with ⟨⟨_, hks⟩, hnot⟩
        rw [(mem_support_mod_pure h₂).2.1, hks]
        refine ⟨hinv'.1, ?_, hinv'.3, hinv'.4, hinv'.5, hinv'.6, hinv'.7⟩
        dsimp; rw [hinv.win_false, Bool.false_or]; by_contra hmust
        simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmust
        exact hnot r.msg rfl (by omega) (by omega) (by simpa [hi_eq] using hr_pos hmust.1)
      | some p =>
        rcases p with ⟨i', m'⟩
        have ⟨rfl, hm', _, hsk₁, hsk_keep, ⟨_, _, hks⟩, _⟩ :=
          mem_support_receiveH_some ae G maxSkip hinv.skipped_le h₁
        rw [(mem_support_mod_pure h₂).2.1]
        exact invWin_of_accept maxSkip hinv hinv' hks
          (by simp [hks, hinv.win_false, hi_eq, hm' r.msg rfl]) hsk₁ hsk_keep
          (fun hn => by have := hinv.rcv_le_sent hn; omega) hi_eq.symm

omit [DecidableEq M] in
theorem invWin_injectH {b : Bool} {N rem : ℕ} (_hrem : 0 < rem) {s s' : St} {q : AD × (ℕ × C)}
    {u : Option (ReceiveResult M)} (hinv : InvWin b maxSkip N rem s.1)
    (h : (u, s') ∈ support ((injectH ae G maxSkip (hp N N false) (DG G) noOps q).run s)) :
    InvWin b maxSkip N (rem - 1) s'.1 := by
  have hinv' := hinv.mono (rem₁ := rem - 1) (by omega)
  unfold injectH at h; simp only [StateT.run_bind, getH_run, pure_bind] at h; split at h
  · exact (mem_support_pure_st h).2 ▸ hinv'
  · rw [StateT.run_bind, MonadAttach.mem_support_bind] at h
    rcases h with ⟨⟨res, _⟩, h₁, h₂⟩; rcases q with ⟨_, i, _⟩
    cases res with
    | none =>
      rcases (mem_support_receiveH_none ae G maxSkip h₁).1 with ⟨_, hks⟩
      rw [(mem_support_pure_st h₂).2, hks]
      exact ⟨hinv'.1, hinv'.2, hinv'.3, hinv'.4, hinv'.5, hinv'.6, hinv'.7⟩
    | some p =>
      rcases p with ⟨i', m'⟩
      have ⟨rfl, _, _, hsk₁, hsk_keep, ⟨_, _, hks⟩, hi_cases, hcomp⟩ :=
        mem_support_receiveH_some ae G maxSkip hinv.skipped_le h₁
      have hc : s.1.isCompromised i' = true := by
        by_contra hnc; simp only [Bool.not_eq_true] at hnc
        have hi_sent : i' ≤ s.1.lastSentIdx := by
          rcases hi_cases with hle | hmain
          · cases hcorr : s.1.senderCorruptedAt with
            | none => have := hinv.rcv_le_sent hcorr; omega
            | some c =>
              have := hinv.corr_le c hcorr
              simp only [HState.isCompromised, hcorr, decide_eq_false_iff_not] at hnc; omega
          · exact hmain rfl hnc
        exact Bool.false_ne_true
          (hnc.symm.trans (hcomp N rfl (by have := hinv.sent_bound; omega) rfl))
      rw [(mem_support_mod_pure h₂).2.1]
      exact invWin_of_accept maxSkip hinv hinv' hks (by simp [hks, hinv.win_false, hc])
        hsk₁ hsk_keep (fun hn => by simp [HState.isCompromised, hn] at hc) rfl

end FinalMainWin

/-! ## Main final hybrid: `b`-independence coupling -/

private inductive RelComp {α₁ α₂ : Type} (R : α₁ → α₂ → Prop) : ProbComp α₁ → ProbComp α₂ → Prop
  | pure {x₁ x₂} (h : R x₁ x₂) : RelComp R (pure x₁) (pure x₂)
  | bind_self {β : Type} (m : ProbComp β) {f₁ : β → ProbComp α₁} {f₂ : β → ProbComp α₂}
      (hf : ∀ b, RelComp R (f₁ b) (f₂ b)) : RelComp R (m >>= f₁) (m >>= f₂)

private theorem RelComp.mono {α₁ α₂ : Type} {R R' : α₁ → α₂ → Prop}
    (himp : ∀ x₁ x₂, R x₁ x₂ → R' x₁ x₂) {m₁ : ProbComp α₁} {m₂ : ProbComp α₂}
    (h : RelComp R m₁ m₂) : RelComp R' m₁ m₂ := by
  induction h with
  | pure hx => exact .pure (himp _ _ hx)
  | bind_self m _ ih => exact .bind_self m ih

private theorem RelComp.bind {α₁ α₂ β₁ β₂ : Type} {R : α₁ → α₂ → Prop} {S : β₁ → β₂ → Prop}
    {m₁ : ProbComp α₁} {m₂ : ProbComp α₂} {f₁ : α₁ → ProbComp β₁} {f₂ : α₂ → ProbComp β₂}
    (hm : RelComp R m₁ m₂) (hf : ∀ x₁ x₂, R x₁ x₂ → RelComp S (f₁ x₁) (f₂ x₂)) :
    RelComp S (m₁ >>= f₁) (m₂ >>= f₂) := by
  induction hm with
  | pure hx => simp only [pure_bind]; exact hf _ _ hx
  | bind_self m _ ih => simp only [bind_assoc]; exact .bind_self m ih

private theorem RelComp.eq {α : Type} {m₁ m₂ : ProbComp α} (h : RelComp Eq m₁ m₂) : m₁ = m₂ := by
  induction h with
  | pure hx => rw [hx]
  | bind_self _ _ ih => congr 1; funext b; exact ih b

private theorem RelComp.state_bind {σ₁ σ₂ α₁ α₂ β₁ β₂ : Type}
    {R : α₁ × σ₁ → α₂ × σ₂ → Prop} {S : β₁ × σ₁ → β₂ × σ₂ → Prop}
    {m₁ : StateT σ₁ ProbComp α₁} {m₂ : StateT σ₂ ProbComp α₂}
    {f₁ : α₁ → StateT σ₁ ProbComp β₁} {f₂ : α₂ → StateT σ₂ ProbComp β₂} {s₁ : σ₁} {s₂ : σ₂}
    (hm : RelComp R (m₁.run s₁) (m₂.run s₂))
    (hf : ∀ a₁ s₁' a₂ s₂', R (a₁, s₁') (a₂, s₂') →
      RelComp S ((f₁ a₁).run s₁') ((f₂ a₂).run s₂')) :
    RelComp S ((m₁ >>= f₁).run s₁) ((m₂ >>= f₂).run s₂) := by
  simp only [StateT.run_bind]; exact hm.bind fun ⟨a₁, s₁'⟩ ⟨a₂, s₂'⟩ => hf a₁ s₁' a₂ s₂'

private theorem relComp_mod_pure {α₁ α₂ : Type} {R : α₁ × St → α₂ × St → Prop}
    {f₁ f₂ : HS → HS} {a₁ : α₁} {a₂ : α₂} {s₁ s₂ : St}
    (h : R (a₁, (f₁ s₁.1, s₁.2)) (a₂, (f₂ s₂.1, s₂.2))) :
    RelComp R (((modifyH f₁ : SP Unit) >>= fun _ => pure a₁).run s₁)
      (((modifyH f₂ : SP Unit) >>= fun _ => pure a₂).run s₂) := by
  simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure]; exact .pure h

private theorem relComp_sampleH {α : Type} (p : ProbComp α) {R : α × St → α × St → Prop}
    {s₁ s₂ : St} (h : ∀ a, R (a, s₁) (a, s₂)) :
    RelComp R ((sampleH p : SP α).run s₁) ((sampleH p : SP α).run s₂) := by
  simp only [sampleH_run, map_eq_bind_pure_comp]; exact .bind_self p fun a => .pure (h a)

private def StateSync (s₁ s₂ : St) : Prop :=
  s₂.1 = { s₁.1 with b := false, inTransit := s₂.1.inTransit } ∧ s₂.2 = s₁.2

theorem hstate_self_keys (s : St) : ({ s.1 with keys := s.1.keys }, s.2) = s := by
  rcases s with ⟨⟨⟩, _⟩; rfl

private theorem StateSync.of_keys {s₁ s₂ : St} (hs : StateSync s₁ s₂)
    (ks : List MK) (sl : Slot CK MK) :
    StateSync ({ s₁.1 with keys := ks }, sl) ({ s₂.1 with keys := ks }, sl) :=
  ⟨by conv_lhs => rw [hs.1], rfl⟩

section RelHelpers

variable [SampleableType MK] [SampleableType CK]
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)

omit [SampleableType CK] in
private theorem relComp_genUpTo {P : Params} {D : ℕ → ProbComp (CK × MK)} {target : ℕ}
    {s₁ s₂ : St} (hs : StateSync s₁ s₂) :
    RelComp (fun (_, s₁') (_, s₂') => ∃ ks sl,
        s₁' = ({ s₁.1 with keys := ks }, sl) ∧ s₂' = ({ s₂.1 with keys := ks }, sl))
      ((genUpTo G P D target : SP Unit).run s₁) ((genUpTo G P D target : SP Unit).run s₂) := by
  let KR : St → St → Unit × St → Unit × St → Prop := fun a b (_, x) (_, y) =>
    ∃ ks sl, x = ({ a.1 with keys := ks }, sl) ∧ y = ({ b.1 with keys := ks }, sl)
  have hstep : ∀ {s₁ s₂ : St}, StateSync s₁ s₂ →
      RelComp (KR s₁ s₂) ((genStep G P D : SP Unit).run s₁) ((genStep G P D : SP Unit).run s₂) := by
    rintro ⟨st₁, sl₁⟩ ⟨st₂, sl₂⟩ ⟨hst, hsl⟩; dsimp at hst hsl; subst hsl
    have hkeys : st₂.keys = st₁.keys := by rw [hst]
    cases sl₂ with
    | seed _ => simp only [genStep, StateT.run_mk, hkeys]; exact .pure ⟨_, _, rfl, rfl⟩
    | mat _ _ =>
      simp only [genStep, StateT.run_mk, hkeys]; split
      · exact .bind_self (liftM ($ᵗ MK : ProbComp MK)) fun _ => .pure ⟨_, _, rfl, rfl⟩
      · exact .pure ⟨_, _, rfl, rfl⟩
    | unknown =>
      simp only [genStep, StateT.run_mk, hkeys]; split
      · exact .bind_self (liftM ($ᵗ MK : ProbComp MK)) fun _ => .pure ⟨_, _, rfl, rfl⟩
      · exact .bind_self (liftM (D st₁.keys.length)) fun _ => .pure ⟨_, _, rfl, rfl⟩
  have hgenN : ∀ (n : ℕ) {s₁ s₂ : St}, StateSync s₁ s₂ →
      RelComp (KR s₁ s₂) ((genN G P D n : SP Unit).run s₁) ((genN G P D n : SP Unit).run s₂) := by
    intro n; induction n with
    | zero =>
      intro s₁ s₂ hs; simp only [genN, StateT.run_pure]
      have hkeys : s₁.1.keys = s₂.1.keys := by rw [hs.1]
      exact .pure ⟨s₁.1.keys, s₁.2, (hstate_self_keys s₁).symm,
        by rw [hkeys, hs.2.symm, hstate_self_keys]⟩
    | succ _ ih =>
      intro s₁ s₂ hs; simp only [genN]
      refine RelComp.state_bind (hstep hs) fun _ s₁' _ s₂' ⟨ks₁, sl₁, hs₁, hs₂⟩ => ?_
      subst hs₁ hs₂
      exact (ih (hs.of_keys ks₁ sl₁)).mono fun ⟨_, _⟩ ⟨_, _⟩ ⟨ks₂, sl₂, h1, h2⟩ => ⟨ks₂, sl₂, h1, h2⟩
  have hlen : s₂.1.keys.length = s₁.1.keys.length := by rw [hs.1]
  simp only [genUpTo, StateT.run_bind, getH_run, pure_bind, hlen]
  exact hgenN (target - s₁.1.keys.length) hs

omit [SampleableType CK] in
private theorem relComp_receiveH_gen {P : Params} {D : ℕ → ProbComp (CK × MK)}
    {hint₁ hint₂ : Option M} {Q : Option (ℕ × M) → Option (ℕ × M) → Prop}
    {a : AD} {c : ℕ × C} {s₁ s₂ : St} (hs : StateSync s₁ s₂) (hQ_none : Q none none)
    (hdec : ∀ {s₁' s₂' : St}, StateSync s₁' s₂' →
      RelComp (fun (r₁, t₁) (r₂, t₂) =>
        (r₁ = none ∧ r₂ = none ∨
          ∃ m₁ m₂, r₁ = some m₁ ∧ r₂ = some m₂ ∧ Q (some (c.1, m₁)) (some (c.1, m₂))) ∧
        t₁ = s₁' ∧ t₂ = s₂')
        ((decIdx ae P noOps hint₁ c.1 a c.2).run s₁')
        ((decIdx ae P noOps hint₂ c.1 a c.2).run s₂')) :
    RelComp (fun (res₁, s₁') (res₂, s₂') =>
        Q res₁ res₂ ∧ ∃ ks sk sl,
          s₁' = ({ s₁.1 with keys := ks, skipped := sk }, sl) ∧
          s₂' = ({ s₂.1 with keys := ks, skipped := sk }, sl))
      ((receiveH ae G maxSkip P D noOps hint₁ a c).run s₁)
      ((receiveH ae G maxSkip P D noOps hint₂ a c).run s₂) := by
  rcases c with ⟨i, e⟩
  have hkeys : s₁.1.keys = s₂.1.keys := by rw [hs.1]
  have hsk : s₂.1.skipped = s₁.1.skipped := by rw [hs.1]
  have hrcv : s₂.1.receiverIdx = s₁.1.receiverIdx := by rw [hs.1]
  have hsent : s₂.1.lastSentIdx = s₁.1.lastSentIdx := by rw [hs.1]
  have hcomp : s₂.1.isCompromised i = s₁.1.isCompromised i := by rw [hs.1]; rfl
  have hsl : s₁.2 = s₂.2 := hs.2.symm
  let R : Option (ℕ × M) × St → Option (ℕ × M) × St → Prop :=
    fun (res₁, s₁') (res₂, s₂') => Q res₁ res₂ ∧ ∃ ks sk sl,
      s₁' = ({ s₁.1 with keys := ks, skipped := sk }, sl) ∧
      s₂' = ({ s₂.1 with keys := ks, skipped := sk }, sl)
  change RelComp R _ _
  have hcont_dec : ∀ {ks sl}
      (h1 : StateSync ({ s₁.1 with keys := ks }, sl) ({ s₂.1 with keys := ks }, sl))
      (f : List ℕ → List ℕ),
      RelComp R
        ((do match ← decIdx ae P none hint₁ i a e with
          | some msg => modifyH fun st' => { st' with skipped := f st'.skipped }; pure (some (i, msg))
          | none => pure none : SP _).run ({ s₁.1 with keys := ks }, sl))
        ((do match ← decIdx ae P none hint₂ i a e with
          | some msg => modifyH fun st' => { st' with skipped := f st'.skipped }; pure (some (i, msg))
          | none => pure none : SP _).run ({ s₂.1 with keys := ks }, sl)) := fun {ks sl} h1 f => by
    refine RelComp.state_bind (hdec h1) fun r₁ t₁ r₂ t₂ ⟨hr, ht₁, ht₂⟩ => ?_
    subst ht₁ ht₂
    rcases hr with ⟨rfl, rfl⟩ | ⟨m₁, m₂, rfl, rfl, hqm⟩
    · simp only [StateT.run_pure]
      exact .pure ⟨hQ_none, ks, s₁.1.skipped, sl,
        by rcases s₁ with ⟨⟨⟩, _⟩; rfl,
        by rcases s₂ with ⟨⟨⟩, _⟩; exact Prod.ext (by dsimp at hsk ⊢; rw [hsk]) rfl⟩
    · simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure]
      exact .pure ⟨hqm, ks, f s₁.1.skipped, sl, rfl, by simp [hsk]⟩
  have hself : s₁ = ({ s₁.1 with keys := s₁.1.keys, skipped := s₁.1.skipped }, s₁.2) ∧
      s₂ = ({ s₂.1 with keys := s₁.1.keys, skipped := s₁.1.skipped }, s₁.2) :=
    ⟨by rcases s₁ with ⟨⟨⟩, _⟩; rfl,
     by rcases s₂ with ⟨⟨⟩, _⟩; exact Prod.ext (by dsimp at hkeys hsk ⊢; rw [hkeys, hsk]) hsl.symm⟩
  have hs₂_eq : ({ s₂.1 with keys := s₁.1.keys }, s₁.2) = s₂ := by
    rcases s₂ with ⟨⟨⟩, _⟩; exact Prod.ext (by dsimp at hkeys ⊢; rw [hkeys]) hsl
  unfold receiveH
  simp only [StateT.run_bind, getH_run, pure_bind, hsk, hrcv, hsent, hcomp]
  split
  · have h := hcont_dec (ks := s₁.1.keys) (sl := s₁.2) (hs.of_keys _ _) (·.filter (· != i))
    rwa [hstate_self_keys, hs₂_eq] at h
  · split
    · simp only [StateT.run_pure]; exact .pure ⟨hQ_none, _, _, _, hself.1, hself.2⟩
    · split
      · simp only [StateT.run_pure]; exact .pure ⟨hQ_none, _, _, _, hself.1, hself.2⟩
      · refine RelComp.state_bind (relComp_genUpTo G hs) fun _ s₁' _ s₂' ⟨ks, sl, hs₁, hs₂⟩ => ?_
        subst hs₁ hs₂
        exact hcont_dec (ks := ks) (sl := sl) (hs.of_keys ks sl) (newSkipped s₁.1.receiverIdx i ++ ·)

omit [SampleableType MK] in
private theorem relComp_senderKey {s₁ s₂ : St} (hs : StateSync s₁ s₂) :
    RelComp (fun (w₁, s₁') (w₂, s₂') => w₁ = w₂ ∧ ∃ sl, s₁' = (s₁.1, sl) ∧ s₂' = (s₂.1, sl))
      ((senderKey G : SP CK).run s₁) ((senderKey G : SP CK).run s₂) := by
  let tr₂ := s₂.1.inTransit
  have hst : s₂.1 = { s₁.1 with b := false, inTransit := tr₂ } := hs.1
  unfold senderKey
  simp only [StateT.run_bind, getH_run, pure_bind,
    show s₂.1.senderCorruptedAt = s₁.1.senderCorruptedAt by simp [hst],
    show s₂.1.corrKey = s₁.1.corrKey by simp [hst],
    show s₂.1.lastSentIdx = s₁.1.lastSentIdx by simp [hst]]
  split
  · simp only [StateT.run_pure]; exact .pure ⟨rfl, s₁.2, by cases s₁; rfl, by rw [hs.2.symm]⟩
  · rcases s₁ with ⟨_, sl₁⟩; rcases s₂ with ⟨_, sl₂⟩; rcases hs with ⟨_, hsl⟩
    dsimp at hsl; subst hsl
    cases sl₂ with
    | seed _ => simp only [reveal, StateT.run_mk]; exact .pure ⟨rfl, _, rfl, rfl⟩
    | _ =>
      simp only [reveal, StateT.run_mk]
      exact .bind_self (liftM ($ᵗ CK : ProbComp CK)) fun _ => .pure ⟨rfl, _, rfl, rfl⟩

end RelHelpers

private structure RelMain (b : Bool) (N rem : ℕ) (s₁ s₂ : St) : Prop where
  sync : StateSync s₁ s₂
  sent_bound : s₁.1.lastSentIdx + rem ≤ N
  inTransit_rel : List.Forall₂
    (fun r₁ r₂ => r₁.idx = r₂.idx ∧ r₁.ad = r₂.ad ∧ r₁.ct = r₂.ct ∧
      (s₁.1.challengesInTransit.contains r₁.idx = false → r₁.msg = r₂.msg))
    s₁.1.inTransit s₂.1.inTransit

private theorem RelMain.mono {b : Bool} {N rem₁ rem₂ : ℕ} {s₁ s₂ : St}
    (h : RelMain b N rem₂ s₁ s₂) (hle : rem₁ ≤ rem₂) : RelMain b N rem₁ s₁ s₂ :=
  ⟨h.sync, le_trans (by omega) h.sent_bound, h.inTransit_rel⟩

private theorem forall₂_filter_idx {ch : List ℕ} {i : ℕ} {l₁ l₂ : List (Record AD M (ℕ × C))}
    (h : List.Forall₂
      (fun r₁ r₂ => r₁.idx = r₂.idx ∧ r₁.ad = r₂.ad ∧ r₁.ct = r₂.ct ∧
        (ch.contains r₁.idx = false → r₁.msg = r₂.msg)) l₁ l₂) :
    List.Forall₂
      (fun r₁ r₂ => r₁.idx = r₂.idx ∧ r₁.ad = r₂.ad ∧ r₁.ct = r₂.ct ∧
        ((ch.filter (· != i)).contains r₁.idx = false → r₁.msg = r₂.msg))
      (l₁.filter (·.idx != i)) (l₂.filter (·.idx != i)) := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    rcases hr with ⟨hidx, had, hct, hmsg⟩
    simp only [List.filter_cons, hidx]; split
    · rename_i hne
      refine .cons ⟨hidx, had, hct, fun hcont => hmsg ?_⟩ ih
      cases hmem : ch.contains _
      · rfl
      · have hfilt : _ ∈ ch.filter (· != i) :=
          List.mem_filter.2 ⟨List.mem_of_elem_eq_true hmem, hidx ▸ hne⟩
        have h2 : (ch.filter (· != i)).contains _ = true := List.contains_iff_mem.2 hfilt
        rw [hcont] at h2; cases h2
    · exact ih

private theorem forall₂_any {α β : Type} {R : α → β → Prop} {p₁ : α → Bool} {p₂ : β → Bool}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (hp : ∀ a b, R a b → p₁ a = p₂ b) :
    l₁.any p₁ = l₂.any p₂ := by
  induction h with
  | nil => rfl
  | cons hr _ ih => simp only [List.any_cons, hp _ _ hr, ih]

section FinalMainRel

variable [SampleableType MK] [SampleableType CK]
  [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  (ideal : ℕ × AD → ProbComp C)
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)

private theorem relMain_simulateQ {b : Bool} {N : ℕ} {α : Type}
    {p : GameDom → Prop} [DecidablePred p] (hp_inl : ∀ t, ¬ p (.inl t)) (hp_inr : ∀ t, p (.inr t))
    (oa : AdvComp α) :
    ∀ {rem : ℕ} {s₁ s₂ : St}, oa.IsQueryBoundP p rem → RelMain b N rem s₁ s₂ →
      RelComp (fun z₁ z₂ => z₁.1 = z₂.1)
        ((simulateQ (implWith ideal ae G maxSkip (hp N N false) (DG G) noOps) oa).run s₁)
        ((simulateQ (implWith ideal ae G maxSkip (hp N N false) (DG G) noOps) oa).run s₂) := by
  have henc_rel : ∀ {i : ℕ} {a : AD} {m₁ m₂ : M} {s₁ s₂ : St}, StateSync s₁ s₂ →
      (kind (hp N N false) noOps s₁.1 i = .real → m₁ = m₂) →
      RelComp (fun (e₁, s₁') (e₂, s₂') => e₁ = e₂ ∧ s₁' = s₁ ∧ s₂' = s₂)
        ((encIdxWith ideal ae (hp N N false) none i a m₁).run s₁)
        ((encIdxWith ideal ae (hp N N false) none i a m₂).run s₂) := fun {i a m₁ m₂ s₁ s₂} hs hm => by
    have hkeys : s₂.1.keys = s₁.1.keys := by rw [hs.1]
    have hkind : kind (hp N N false) noOps s₂.1 i = kind (hp N N false) noOps s₁.1 i := by rw [hs.1]; rfl
    unfold encIdxWith; simp only [StateT.run_bind, getH_run, pure_bind, hkind, hkeys]
    cases hk : kind (hp N N false) noOps s₁.1 i with
    | ideal => exact relComp_sampleH _ fun _ => ⟨rfl, rfl, rfl⟩
    | special => simp [kind] at hk; split_ifs at hk
    | real =>
      have hmeq := hm hk; subst hmeq
      cases s₁.1.keys[i - 1]? with
      | some _ => simp only [StateT.run_pure]; exact .pure ⟨rfl, rfl, rfl⟩
      | none => exact relComp_sampleH _ fun _ => ⟨rfl, rfl, rfl⟩
  have hsend : ∀ {rem} {s₁ s₂ : St} {a : AD} {m₁ m₂ : M} {f₁ f₂ : C → HS → HS},
      0 < rem → RelMain b N rem s₁ s₂ →
      (∀ ks, kind (hp N N false) noOps { s₁.1 with keys := ks } (s₁.1.lastSentIdx + 1) = .real → m₁ = m₂) →
      (∀ e ks sl, RelMain b N (rem - 1)
        (f₁ e { s₁.1 with keys := ks }, sl) (f₂ e { s₂.1 with keys := ks }, sl)) →
      RelComp (fun (u₁, s₁') (u₂, s₂') => u₁ = u₂ ∧ RelMain b N (rem - 1) s₁' s₂')
        ((do genUpTo G (hp N N false) (DG G) (s₁.1.lastSentIdx + 1)
             let e ← encIdxWith ideal ae (hp N N false) none (s₁.1.lastSentIdx + 1) a m₁
             modifyH (f₁ e); pure (some (s₁.1.lastSentIdx + 1, e)) : SP _).run s₁)
        ((do genUpTo G (hp N N false) (DG G) (s₁.1.lastSentIdx + 1)
             let e ← encIdxWith ideal ae (hp N N false) none (s₁.1.lastSentIdx + 1) a m₂
             modifyH (f₂ e); pure (some (s₁.1.lastSentIdx + 1, e)) : SP _).run s₂) :=
    fun _ hrel hm hpost =>
      RelComp.state_bind (relComp_genUpTo G hrel.sync) fun _ s₁' _ s₂' ⟨ks, sl, hs₁, hs₂⟩ => by
        subst hs₁ hs₂
        exact RelComp.state_bind (henc_rel (hrel.sync.of_keys ks sl) (hm ks))
          fun _ t₁ _ t₂ ⟨he, ht₁, ht₂⟩ => by
            subst he ht₁ ht₂; exact relComp_mod_pure ⟨rfl, hpost _ ks sl⟩
  have hstep : ∀ {rem} {s₁ s₂ : St} (t), (p t → 0 < rem) → RelMain b N rem s₁ s₂ →
      RelComp (fun (u₁, s₁') (u₂, s₂') =>
          u₁ = u₂ ∧ RelMain b N (if p t then rem - 1 else rem) s₁' s₂')
        ((implWith ideal ae G maxSkip (hp N N false) (DG G) noOps t).run s₁)
        ((implWith ideal ae G maxSkip (hp N N false) (DG G) noOps t).run s₂) := by
    intro rem s₁ s₂ t hpt hrel
    let tr₂ := s₂.1.inTransit
    have hst : s₂.1 = { s₁.1 with b := false, inTransit := tr₂ } := hrel.sync.1
    have hcomp : ∀ i, s₂.1.isCompromised i = s₁.1.isCompromised i := fun _ => by simp [HState.isCompromised, hst]
    have hsb := hrel.sent_bound
    rcases t with u | (((((q | q) | u) | u) | q) | q)
    · simp only [hp_inl u, ite_false]; exact relComp_sampleH _ fun _ => ⟨rfl, hrel⟩
    all_goals simp only [hp_inr, ite_true]
    · have hrem := hpt (hp_inr _)
      change RelComp _ ((transmitHWith ideal ae G (hp N N false) (DG G) noOps q).run s₁)
        ((transmitHWith ideal ae G (hp N N false) (DG G) noOps q).run s₂)
      unfold transmitHWith
      simp only [StateT.run_bind, getH_run, pure_bind,
        show s₂.1.ended = s₁.1.ended by simp [hst],
        show s₂.1.lastSentIdx = s₁.1.lastSentIdx by simp [hst]]; split
      · simp only [StateT.run_pure]; exact .pure ⟨rfl, hrel.mono (by omega)⟩
      · exact hsend hrem hrel (fun _ _ => rfl) fun _ _ _ =>
          ⟨⟨by conv_lhs => rw [hst], rfl⟩, by dsimp; omega, .cons ⟨rfl, rfl, rfl, fun _ => rfl⟩ hrel.inTransit_rel⟩
    · have hrem := hpt (hp_inr _)
      change RelComp _ ((challengeHWith ideal ae G (hp N N false) (DG G) noOps q).run s₁)
        ((challengeHWith ideal ae G (hp N N false) (DG G) noOps q).run s₂)
      unfold challengeHWith
      simp only [StateT.run_bind, getH_run, pure_bind,
        show s₂.1.ended = s₁.1.ended by simp [hst],
        show s₂.1.senderCorruptedAt = s₁.1.senderCorruptedAt by simp [hst],
        show s₂.1.lastSentIdx = s₁.1.lastSentIdx by simp [hst]]; split
      · simp only [StateT.run_pure]; exact .pure ⟨rfl, hrel.mono (by omega)⟩
      · rename_i hnot
        have hcn : s₁.1.senderCorruptedAt = none := by
          cases hc : s₁.1.senderCorruptedAt with | none => rfl | some _ => simp [hc] at hnot
        exact hsend hrem hrel
          (fun ks hreal => by
            have hid : kind (hp N N false) noOps { s₁.1 with keys := ks } (s₁.1.lastSentIdx + 1) = .ideal := by
              simp [kind, hp, HState.isCompromised, hcn]; omega
            simp [hid] at hreal)
          fun _ _ _ =>
            ⟨⟨by dsimp only; simp only [show s₂.1.b = false by simp [hst]]; conv_lhs => rw [hrel.sync.1], rfl⟩,
              by dsimp; omega, .cons ⟨rfl, rfl, rfl, by simp⟩ (hrel.inTransit_rel.imp fun _ _ hr =>
                ⟨hr.1, hr.2.1, hr.2.2.1, fun hc =>
                  hr.2.2.2 (by simp only [List.contains_cons, Bool.or_eq_false_iff] at hc; exact hc.2)⟩)⟩
    · change RelComp _ ((corruptSenderH G (hp N N false) u : SP _).run s₁)
        ((corruptSenderH G (hp N N false) u : SP _).run s₂)
      unfold corruptSenderH
      simp only [StateT.run_bind, getH_run, pure_bind,
        show s₂.1.ended = s₁.1.ended by simp [hst],
        show s₂.1.senderCorruptedAt = s₁.1.senderCorruptedAt by simp [hst],
        show s₂.1.corrKey = s₁.1.corrKey by simp [hst],
        show s₂.1.lastSentIdx = s₁.1.lastSentIdx by simp [hst],
        hp_la, Bool.false_eq_true, ↓reduceIte]; split
      · simp only [StateT.run_pure]; exact .pure ⟨rfl, hrel.mono (by omega)⟩
      · refine RelComp.state_bind (relComp_senderKey G hrel.sync) fun _ s₁' _ s₂' ⟨rfl, sl, hs₁, hs₂⟩ => ?_
        subst hs₁ hs₂; exact relComp_mod_pure ⟨rfl, ⟨⟨by conv_lhs => rw [hst], rfl⟩, by dsimp; omega, hrel.inTransit_rel⟩⟩
    · have hany := forall₂_any hrel.inTransit_rel (p₁ := fun r => !s₁.1.isCompromised r.idx)
        (p₂ := fun r => !s₂.1.isCompromised r.idx) fun _ _ hr => by simp [hcomp, hr.1]
      change RelComp _ ((corruptReceiverH G (hp N N false) u : SP _).run s₁)
        ((corruptReceiverH G (hp N N false) u : SP _).run s₂)
      unfold corruptReceiverH
      simp only [StateT.run_bind, getH_run, pure_bind,
        show s₂.1.ended = s₁.1.ended by simp [hst],
        show s₂.1.challengesInTransit = s₁.1.challengesInTransit by simp [hst],
        ← hany, hp_la, Bool.false_eq_true, ↓reduceIte]; split
      · simp only [StateT.run_pure]; exact .pure ⟨rfl, hrel.mono (by omega)⟩
      · refine RelComp.state_bind (relComp_senderKey G hrel.sync) fun _ s₁' _ s₂' ⟨rfl, sl, hs₁, hs₂⟩ => ?_
        subst hs₁ hs₂
        have hcomp_fun : s₂.1.isCompromised = s₁.1.isCompromised := funext hcomp
        simp only [StateT.run_bind, getH_run, pure_bind, modifyH_run, StateT.run_pure,
          show s₂.1.senderCorruptedAt = s₁.1.senderCorruptedAt by simp [hst],
          show s₂.1.corrKey = s₁.1.corrKey by simp [hst],
          show s₂.1.lastSentIdx = s₁.1.lastSentIdx by simp [hst],
          show s₂.1.receiverIdx = s₁.1.receiverIdx by simp [hst],
          show s₂.1.skipped = s₁.1.skipped by simp [hst],
          show s₂.1.keys = s₁.1.keys by simp [hst], hcomp_fun]
        exact .pure ⟨rfl, ⟨⟨by conv_lhs => rw [hst], rfl⟩, by dsimp; omega, hrel.inTransit_rel⟩⟩
    · have hfind : (s₁.1.inTransit.find? (fun r => r.ad == q.1 && r.ct == q.2) = none ∧
          s₂.1.inTransit.find? (fun r => r.ad == q.1 && r.ct == q.2) = none) ∨
          ∃ r₁ r₂, s₁.1.inTransit.find? (fun r => r.ad == q.1 && r.ct == q.2) = some r₁ ∧
            s₂.1.inTransit.find? (fun r => r.ad == q.1 && r.ct == q.2) = some r₂ ∧
            r₁.idx = r₂.idx ∧ (s₁.1.challengesInTransit.contains r₁.idx = false → r₁.msg = r₂.msg) := by
        have htr := hrel.inTransit_rel; generalize s₁.1.inTransit = l₁, s₂.1.inTransit = l₂ at htr
        induction htr with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons hr _ ih =>
          simp only [List.find?_cons, hr.2.1, hr.2.2.1]; split
          · exact Or.inr ⟨_, _, rfl, rfl, hr.1, hr.2.2.2⟩
          · exact ih
      change RelComp _ ((deliverH ae G maxSkip (hp N N false) (DG G) noOps q).run s₁)
        ((deliverH ae G maxSkip (hp N N false) (DG G) noOps q).run s₂)
      unfold deliverH
      simp only [StateT.run_bind, getH_run, pure_bind, show s₂.1.ended = s₁.1.ended by simp [hst]]
      split
      · simp only [StateT.run_pure]; exact .pure ⟨rfl, hrel.mono (by omega)⟩
      · rcases hfind with ⟨hf₁, hf₂⟩ | ⟨r₁, r₂, hf₁, hf₂, hidx, hmsg⟩
        · simp only [hf₁, hf₂, StateT.run_pure]; exact .pure ⟨rfl, hrel.mono (by omega)⟩
        · simp only [hf₁, hf₂, ← hidx, hcomp,
            show s₂.1.receiverIdx = s₁.1.receiverIdx by simp [hst],
            show s₂.1.challengesInTransit = s₁.1.challengesInTransit by simp [hst]]
          have hrc := relComp_receiveH_gen ae G maxSkip (P := hp N N false) (D := DG G)
            (hint₁ := some r₁.msg) (hint₂ := some r₂.msg) (a := q.1) (c := q.2)
            (Q := fun a b => a = none ∧ b = none ∨ ∃ i', a = some (i', r₁.msg) ∧ b = some (i', r₂.msg))
            hrel.sync (Or.inl ⟨rfl, rfl⟩) fun _ => by
              simp only [decIdx]
              exact .pure ⟨Or.inr ⟨r₁.msg, r₂.msg, rfl, rfl, Or.inr ⟨q.2.1, rfl, rfl⟩⟩, rfl, rfl⟩
          refine RelComp.state_bind hrc fun res₁ s₁' res₂ s₂' ⟨hres, ks, sk, sl, hs₁, hs₂⟩ => ?_
          subst hs₁ hs₂
          rcases hres with ⟨rfl, rfl⟩ | ⟨i', rfl, rfl⟩
          · exact relComp_mod_pure ⟨rfl, ⟨⟨by conv_lhs => rw [hst], rfl⟩, by dsimp; omega, hrel.inTransit_rel⟩⟩
          · refine relComp_mod_pure ⟨?_, ⟨by simp only [HState.removeFromTransit, bne_self_eq_false]; conv_lhs => rw [hst], rfl⟩,
              by dsimp [HState.removeFromTransit]; omega, forall₂_filter_idx hrel.inTransit_rel⟩
            cases hc : s₁.1.challengesInTransit.contains r₁.idx
            · simp [hmsg hc]
            · simp
    · have hany := forall₂_any hrel.inTransit_rel (p₁ := fun r => r.ad == q.1 && r.ct == q.2)
        (p₂ := fun r => r.ad == q.1 && r.ct == q.2) fun _ _ hr => by simp [hr.2.1, hr.2.2.1]
      change RelComp _ ((injectH ae G maxSkip (hp N N false) (DG G) noOps q).run s₁)
        ((injectH ae G maxSkip (hp N N false) (DG G) noOps q).run s₂)
      unfold injectH
      simp only [StateT.run_bind, getH_run, pure_bind,
        show s₂.1.ended = s₁.1.ended by simp [hst], ← hany]; split
      · simp only [StateT.run_pure]; exact .pure ⟨rfl, hrel.mono (by omega)⟩
      · have hrc := relComp_receiveH_gen ae G maxSkip (P := hp N N false) (D := DG G)
            (hint₁ := none) (hint₂ := none) (a := q.1) (c := q.2) (Q := Eq)
            hrel.sync rfl fun {s₁' s₂'} hs' => by
          have hk : kind (hp N N false) noOps s₂'.1 q.2.1 = kind (hp N N false) noOps s₁'.1 q.2.1 := by rw [hs'.1]; rfl
          have hks : s₂'.1.keys = s₁'.1.keys := by rw [hs'.1]
          unfold decIdx; simp only [StateT.run_bind, getH_run, pure_bind, hk, hks]
          cases hki : kind (hp N N false) noOps s₁'.1 q.2.1 with
          | ideal => simp only [StateT.run_pure]; exact .pure ⟨Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
          | special => simp [kind] at hki; split_ifs at hki
          | real =>
            simp only [StateT.run_pure]
            cases s₁'.1.keys[q.2.1 - 1]?.bind fun K => ae.dec K (q.2.1, q.1) q.2.2 with
            | none => exact .pure ⟨Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
            | some m => exact .pure ⟨Or.inr ⟨m, m, rfl, rfl, rfl⟩, rfl, rfl⟩
        refine RelComp.state_bind hrc fun res₁ s₁' res₂ s₂' ⟨rfl, ks, sk, sl, hs₁, hs₂⟩ => ?_
        subst hs₁ hs₂
        cases res₁ with
        | none =>
          simp only [StateT.run_pure]
          exact .pure ⟨rfl, ⟨⟨by conv_lhs => rw [hst], rfl⟩, by dsimp; omega, hrel.inTransit_rel⟩⟩
        | some _ =>
          exact relComp_mod_pure ⟨rfl, ⟨by simp only [HState.removeFromTransit, hcomp,
              show s₂.1.lastSentIdx = s₁.1.lastSentIdx by simp [hst]]; conv_lhs => rw [hst], rfl⟩,
            by dsimp [HState.removeFromTransit]; omega, forall₂_filter_idx hrel.inTransit_rel⟩
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; simp only [simulateQ_pure, StateT.run_pure]; exact .pure rfl
  | query_bind t _ ih =>
    intro rem s₁ s₂ hq hrel
    rw [isQueryBoundP_query_bind_iff] at hq; simp only [simulateQ_query_bind]
    exact RelComp.state_bind (hstep t (fun h => hq.1.resolve_left (not_not.mpr h)) hrel)
      fun u _ _ _ ⟨rfl, hrel'⟩ => ih u (hq.2 u) hrel'

omit [SampleableType MK] [SampleableType CK]
  [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
theorem evalDist_uniformBool_beq (x : Bool) :
    𝒟[(liftM ($ᵗ Bool : ProbComp Bool) : ProbComp Bool) >>= fun b => pure (b == x)] =
    𝒟[(liftM ($ᵗ Bool : ProbComp Bool) : ProbComp Bool)] := by
  change 𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => pure (b == x)] = 𝒟[($ᵗ Bool : ProbComp Bool)]
  cases x
  · conv_rhs => rw [← bind_pure ($ᵗ Bool : ProbComp Bool)]
    ext s hs
    rw [evalDist_bind_of_discrete, evalDist_bind_of_discrete,
      Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
      Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
      lintegral_fintype, lintegral_fintype, Fintype.sum_bool, Fintype.sum_bool]
    simp [add_comm]
  · simp

theorem final_main_idx (A : RatchetAdversary CK MK AD M C) (q : ℕ) (hq : MakesAtMostQueries A q) :
    𝒟[hybridA ideal ae G maxSkip q false A] {true} = 1 / 2 := by
  rw [MakesAtMostQueries] at hq
  let run := fun b =>
    (simulateQ (implWith ideal ae G maxSkip (hp q q false) (DG G) noOps) A).run (hInit b .unknown)
  have hwin : ∀ b : Bool,
      𝒟[run b >>= fun z => pure (hOut false z)] = 𝒟[run false >>= fun z => pure (b == z.1)] := fun b => by
    have hinv₀ : InvWin b maxSkip q q (hInit (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C) b .unknown).1 :=
      ⟨rfl, rfl, by simp [hInit], by simp [hInit], by simp [hInit], by simp [hInit], by simp [hInit]⟩
    have hrel₀ : RelMain b q q
        (hInit (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C) b .unknown)
        (hInit false .unknown) :=
      ⟨⟨rfl, rfl⟩, by simp [hInit], .nil⟩
    have hsim := relMain_simulateQ ideal ae G maxSkip (b := b) (N := q)
      (fun _ => by simp) (fun _ => by simp) A hq hrel₀
    rw [← RelComp.eq (RelComp.bind hsim (f₁ := fun z => pure (b == z.1))
      (f₂ := fun z => pure (b == z.1)) fun _ _ hz => .pure (by rw [hz]))]
    refine evalDist_bind_congr_of_support (run b) _ _ fun z hz => ?_
    rcases inv_simulateQ ideal ae G maxSkip (I := InvWin b maxSkip q)
        (Q := fun st => st.b = b ∧ st.win = false) (fun _ _ h => ⟨h.b_eq, h.win_false⟩)
        (fun hr hi h => invWin_transmitH ideal ae G maxSkip hr hi h)
        (fun hr hi h => invWin_challengeH ideal ae G maxSkip hr hi h)
        (fun hi h => invWin_corruptSenderH G maxSkip _ hi h)
        (fun hi h => invWin_corruptReceiverH G maxSkip _ hi h)
        (fun hr hi h => invWin_deliverH ae G maxSkip hr hi h)
        (fun hr hi h => invWin_injectH ae G maxSkip hr hi h)
        (fun _ => by simp) (fun _ => by simp) A hq hinv₀ hz with ⟨hb, hw⟩
    simp [hOut, hb, hw]
  unfold hybridA hRunWith; simp only [hp_la]
  rw [evalDist_bind_congr (liftM ($ᵗ Bool : ProbComp Bool)) _
      (fun b => run false >>= fun z => pure (b == z.1)) hwin,
    OracleComp.evalDist_bind_bind_swap (liftM ($ᵗ Bool : ProbComp Bool)) (run false),
    evalDist_bind_congr (run false) _ (fun _ => (liftM ($ᵗ Bool : ProbComp Bool) : ProbComp Bool))
      (fun z => evalDist_uniformBool_beq z.1),
    OracleComp.evalDist_bind_const]
  simp

end FinalMainRel

end CryptoGames.FSAEAD.Thm5.Ends

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.FSAEAD.Lazy -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Reductions -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem12.Stage2Defs -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem12.Lemma13
import Computational.Proofs.CryptoGames.SM.Theorem12.Lemma14
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Stage-2 Switch-Back Lemma 13U (`SM/Theorem12.lean`)

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Proves `branch_redCKAPrivUUniAt_dEq_redCKAPrivU_false` via `Doom13U`, `Sync13U`, and engine step
preservation between `redCKAPrivUUniAt` and `redCKAPrivU`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Construction.PrivL13U

open Engine PrivL14 CryptoGames.Lazy

local macro "supp_step" h:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (have h__ := $h
             simp only [runEM_pure, runEM_abort_pure, runEM_modify_pure, support_pure,
               Set.mem_singleton_iff, $ts,*] at h__
             subst h__))

section GenericDoom13U

variable {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS : Type}
  {Γ T Sig SS RS M E CCoins : Type} {Γv Sv SSv RSv HS : Type}
  [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]

local notation "ESg" => EState (VP Γv T Sv SSv RSv) M (Header T × E) HS
local notation "SMSg" => unifSpec + spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "Hkg" => Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv

def HasLeakAbove {St Msg C : Type} (tL : Option ℕ) (tStar : ℕ) (g : SM.GameState St Msg C) : Prop :=
  ∃ l ∈ g.leaks, ltOpt tL l = true ∧ l < tStar

def Doom13U {VPt M C HS : Type} (tL : Option ℕ) (tStar : ℕ) (es : EState VPt M C HS) : Prop :=
  Doom tL es ∨ HasLeakAbove tL tStar es.g

def evalEng2 (oimpl : QueryImpl tspec (StateT OS ProbComp)) (hk : Hkg)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π_eng π_out : Policy)
    (b : Bool) (oa : OracleComp SMSg Bool) (s : ESg × OS) : ProbComp Bool :=
  runEM oimpl (simulateQ (implE hk Δ qep maxSkip cfg π_eng) oa) s >>=
    fun r => privOutP Δ π_out b r.1 r.2.1

theorem canon_ne_of_hasLeakAbove {St Msg C : Type} {tL : Option ℕ} {tStar : ℕ}
    {g : SM.GameState St Msg C} (h : HasLeakAbove tL tStar g) :
    (canon tStar g == tL) = false := by
  rcases h with ⟨l, hl, hltOpt, hlt⟩
  have hmem : l ∈ g.leaks.filter (fun x => decide (x < tStar)) :=
    List.mem_filter.mpr ⟨hl, decide_eq_true hlt⟩
  rw [beq_eq_false_iff_ne]; unfold canon
  cases tL with
  | none => intro heq; rw [List.max?_eq_none_iff.mp heq] at hmem; contradiction
  | some l₀ =>
    have hl₀ : l₀ < l := by simpa [ltOpt] using hltOpt
    intro heq; rcases PrivL13.list_le_max?_of_mem hmem with ⟨m, hm, hle⟩
    rw [heq] at hm; injection hm with hm; omega

theorem privOutP_of_doom13U {VPt C HS : Type} (Δ : ℕ) (π : Policy)
    (b b' : Bool) (es : EState VPt M C HS) (hd : Doom13U π.tL π.tStar es) :
    privOutP Δ π b b' es = ($ᵗ Bool : ProbComp Bool) :=
  hd.elim (privOutP_of_doom Δ π b b' es) fun hla => by
    simp [privOutP, canon_ne_of_hasLeakAbove hla]

theorem leaks_sub_epMgmt {St Msg C : Type} {Δ qep : ℕ} {P : Party} {bad : Bool}
    {g s₁ : SM.GameState St Msg C} (hep : g.epMgmt Δ qep P bad = some s₁) :
    ∀ l ∈ g.leaks, l ∈ s₁.leaks := by
  intro l hl; unfold SM.GameState.epMgmt at hep; split at hep <;> split at hep
  · contradiction
  · injection hep with hep; subst hep; dsimp only; split <;> [exact List.mem_cons_of_mem _ hl; exact hl]
  · contradiction
  · injection hep with hep; subst hep; exact hl

section ImplMono
variable {oimpl : QueryImpl tspec (StateT OS ProbComp)}
  {hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}
  {Δ qep maxSkip : ℕ} {cfg : Config M} {π_eng π_out : Policy} {b : Bool}

theorem mono_commitE {P : Party} {old new : VP Γv T Sv SSv RSv} {pos : Pos}
    {s : ESg × OS} {r : Option (Ctx Γv T Sv SSv RSv M E) × (ESg × OS)}
    (hr : r ∈ support (runEM oimpl (commitE hk s.1.g P old new pos) s)) :
    (r.1 = none → r.2.1.abort = true) ∧
    (∀ s₁, r.1 = some s₁ → s₁.leaks = s.1.g.leaks ∧ ∀ tL, MissedTL tL s.1.g → MissedTL tL s₁) := by
  unfold commitE at hr; rw [runEM_bind, mem_support_bind_iff] at hr; rcases hr with ⟨r₁, _, hr⟩
  cases hc : r₁.1 with
  | none => supp_step hr [hc]; exact ⟨fun _ => rfl, fun _ h => by contradiction⟩
  | some new' =>
    supp_step hr [hc]
    refine ⟨fun h => by contradiction, fun s₁ hs₁ => by
      cases hs₁; exact ⟨rfl, fun _ hm => by
        rcases hm.accept (P := P) (st' := new) (pos := pos) with ⟨l, h1, h2, h3, h4, h5⟩
        exact ⟨l, h1, h2, h3, h4, h5⟩⟩⟩

theorem mono_sendCore {s₁ : Ctx Γv T Sv SSv RSv M E} {P : Party} {m : M}
    {pair : Option (M × M)} {rcoins : Option CCoins} {isChall : Bool} {s : ESg × OS}
    {r : Option (Header T × E) × (ESg × OS)}
    (hr : r ∈ support (runEM oimpl (sendCore hk Δ s₁ P m pair rcoins isChall) s)) :
    r.2.1.abort = true ∨ (r.2.1.g.leaks = s₁.leaks ∧ ∀ tL, MissedTL tL s₁ → MissedTL tL r.2.1.g) := by
  unfold sendCore at hr; rw [runEM_bind, mem_support_bind_iff] at hr; rcases hr with ⟨r₁, _, hr⟩
  cases hvs : r₁.1 with
  | none => supp_step hr [hvs]; exact Or.inl rfl
  | some stc => rcases stc with ⟨_, _⟩; supp_step hr [hvs]; exact Or.inr ⟨rfl, fun _ hm => hm.record⟩

abbrev StepMono (s : ESg × OS) (r : ESg) : Prop :=
  r.abort = true ∨
    (s.1.abort = false ∧ (∀ l ∈ s.1.g.leaks, l ∈ r.g.leaks) ∧
      ∀ tL, MissedTL tL s.1.g → MissedTL tL r.g)

theorem stepMono_of_g {s : ESg × OS} {r : ESg} (hab : s.1.abort = false) (hg : r.g = s.1.g) :
    StepMono s r :=
  Or.inr ⟨hab, fun _ hl => hg ▸ hl, fun _ hm => hg ▸ hm⟩

theorem stepMono_of_win {s : ESg × OS} {r : ESg} (hab : s.1.abort = false)
    (hg : r.g = { s.1.g with win := true }) : StepMono s r :=
  Or.inr ⟨hab, fun _ hl => hg ▸ hl, fun _ hm => hg ▸ by
    rcases hm with ⟨l, h1, h2, h3, h4, h5⟩; exact ⟨l, h1, h2, h3, h4, h5⟩⟩

theorem mono_runEM_implE (q : (SMSg).Domain) {s : ESg × OS}
    {r : (SMSg).Range q × (ESg × OS)}
    (hr : r ∈ support (runEM oimpl (implE hk Δ qep maxSkip cfg π_eng q) s)) :
    StepMono s r.2.1 := by
  have hret : ∀ {x : (SMSg).Range q}, r ∈ support (runEM oimpl (pure x) s) → StepMono s r.2.1 := fun h => by
    supp_step h []; exact (Bool.eq_false_or_eq_true s.1.abort).elim Or.inl fun hf => stepMono_of_g hf rfl
  rcases q with n | ⟨⟨⟨⟨⟨P, m, rcoins⟩ | ⟨P, m₀, m₁, rcoins⟩⟩ | ⟨P, c⟩⟩ | ⟨P, c⟩⟩ | P⟩
  · change r ∈ support (runEM oimpl (coinsE n) s) at hr
    rw [runEM_coinsE, support_map] at hr; rcases hr with ⟨_, -, rfl⟩
    exact (Bool.eq_false_or_eq_true s.1.abort).elim Or.inl fun hf => stepMono_of_g hf rfl
  · change r ∈ support (runEM oimpl (transmitE hk Δ qep π_eng ⟨P, m, rcoins⟩) s) at hr
    unfold transmitE at hr; rw [runEM_bind, runEM_get, pure_bind] at hr; dsimp only at hr
    split at hr
    · exact hret hr
    · have hab : s.1.abort = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr ‹_›)).1
      cases hep : s.1.g.epMgmt Δ qep P rcoins.isSome with
      | none => rw [hep] at hr; exact hret hr
      | some s₁ =>
        rw [hep] at hr; dsimp only at hr; split at hr
        · supp_step hr []; exact Or.inl rfl
        · exact (mono_sendCore hr).elim Or.inl fun ⟨hlk, hm⟩ =>
            Or.inr ⟨hab, fun l hl => hlk ▸ leaks_sub_epMgmt hep l hl, fun tL hmt => hm tL (hmt.epMgmt hep)⟩
  · change r ∈ support (runEM oimpl (challE hk Δ qep cfg π_eng ⟨P, m₀, m₁, rcoins⟩) s) at hr
    unfold challE at hr; rw [runEM_bind, runEM_get, pure_bind] at hr; dsimp only at hr
    split at hr
    · exact hret hr
    · have hab : s.1.abort = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr ‹_›)).1
      cases hep : s.1.g.epMgmt Δ qep P rcoins.isSome with
      | none => rw [hep] at hr; exact hret hr
      | some s₁ =>
        rw [hep] at hr; dsimp only at hr; split at hr
        · exact hret hr
        · split at hr
          · supp_step hr []; exact Or.inl rfl
          · exact (mono_sendCore hr).elim Or.inl fun ⟨hlk, hm⟩ =>
              Or.inr ⟨hab, fun l hl => hlk ▸ leaks_sub_epMgmt hep l hl, fun tL hmt => hm tL (hmt.epMgmt hep)⟩
  · change r ∈ support (runEM oimpl (deliverE hk maxSkip cfg ⟨P, c⟩) s) at hr
    unfold deliverE at hr; rw [runEM_bind, runEM_get, pure_bind] at hr; dsimp only at hr
    split at hr
    · exact hret hr
    · have hab : s.1.abort = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr ‹_›)).1
      cases hit : s.1.g.inTransit P.other c with
      | none => rw [hit] at hr; exact hret hr
      | some rec =>
        rw [hit] at hr; dsimp only at hr; rw [runEM_bind, mem_support_bind_iff] at hr
        rcases hr with ⟨r₁, hr₁, hr⟩; have ⟨_, hg₁⟩ := runEM_liftH_abort_g oimpl _ s hr₁
        cases hvr : r₁.1 with
        | none => supp_step hr [hvr]; exact Or.inl rfl
        | some vr =>
          rw [hvr] at hr
          cases vr with
          | none =>
            dsimp only at hr; split at hr
            · supp_step hr []; exact stepMono_of_win hab (by simp [hg₁])
            · supp_step hr []; exact stepMono_of_g hab hg₁
          | some res =>
            rcases res with ⟨_, _, _, _⟩; dsimp only at hr; rw [runEM_bind, mem_support_bind_iff] at hr
            rcases hr with ⟨r₂, hr₂, hr⟩; have ⟨hd₂, hl₂⟩ := mono_commitE (hg₁ ▸ hr₂)
            cases hcm : r₂.1 with
            | none => supp_step hr [hcm]; exact Or.inl (hd₂ hcm)
            | some s₁ =>
              rw [hcm] at hr; dsimp only at hr; supp_step hr []; dsimp only
              split <;> exact Or.inr ⟨hab, fun _ hl => (hl₂ s₁ hcm).1.symm ▸ hg₁ ▸ hl,
                fun tL hm => (hl₂ s₁ hcm).2 tL (hg₁ ▸ hm)⟩
  · change r ∈ support (runEM oimpl (injectE hk Δ qep cfg ⟨P, c⟩) s) at hr
    unfold injectE at hr; rw [runEM_bind, runEM_get, pure_bind] at hr; dsimp only at hr
    split at hr
    · exact hret hr
    · have hab : s.1.abort = false :=
        (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr ‹_›)).1).1).1
      rw [runEM_bind, mem_support_bind_iff] at hr; rcases hr with ⟨r₁, hr₁, hr⟩
      have ⟨_, hg₁⟩ := runEM_liftH_abort_g oimpl _ s hr₁
      cases hvr : r₁.1 with
      | none => supp_step hr [hvr]; exact Or.inl rfl
      | some vr =>
        rw [hvr] at hr
        cases vr with
        | none => supp_step hr []; exact stepMono_of_g hab hg₁
        | some res =>
          rcases res with ⟨_, _, _, _⟩; dsimp only at hr; split at hr
          · supp_step hr []; exact stepMono_of_g hab hg₁
          · split at hr
            · rw [runEM_bind, mem_support_bind_iff] at hr; rcases hr with ⟨r₂, hr₂, hr⟩
              have ⟨hd₂, hl₂⟩ := mono_commitE (hg₁ ▸ hr₂)
              cases hcm : r₂.1 with
              | none => supp_step hr [hcm]; exact Or.inl (hd₂ hcm)
              | some s₁ => supp_step hr [hcm]; exact Or.inr ⟨hab, fun _ hl => (hl₂ s₁ hcm).1.symm ▸ hg₁ ▸ hl,
                  fun tL hm => (hl₂ s₁ hcm).2 tL (hg₁ ▸ hm)⟩
            · split at hr
              · supp_step hr []; exact stepMono_of_win hab (by simp [hg₁])
              · supp_step hr []; exact stepMono_of_g hab hg₁
  · change r ∈ support (runEM oimpl (corrE hk π_eng P) s) at hr
    unfold corrE at hr; rw [runEM_bind, runEM_get, pure_bind] at hr; dsimp only at hr
    split at hr
    · exact hret hr
    · have hab : s.1.abort = false := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr ‹_›)).1).1
      split at hr
      · supp_step hr []; exact Or.inl rfl
      · rw [runEM_bind, mem_support_bind_iff] at hr; rcases hr with ⟨r₁, _, hr⟩
        cases hrev : r₁.1 with
        | none => supp_step hr [hrev]; exact Or.inl rfl
        | some _ => supp_step hr [hrev]; exact Or.inr ⟨hab, fun _ hl => List.mem_cons_of_mem _ hl, fun _ hm => hm.afterCorr⟩

theorem Doom13U.runEM_implE {tL : Option ℕ} {tStar : ℕ} (q : (SMSg).Domain) {s : ESg × OS}
    (hd : Doom13U tL tStar s.1) {r : (SMSg).Range q × (ESg × OS)}
    (hr : r ∈ support (runEM oimpl (implE hk Δ qep maxSkip cfg π_eng q) s)) :
    Doom13U tL tStar r.2.1 :=
  (mono_runEM_implE q hr).elim (fun h => Or.inl (Or.inl h)) fun ⟨hab, hsub, hm⟩ =>
    hd.elim (fun h => h.elim (fun ha => absurd ha (by simp [hab])) fun hmt => Or.inl (Or.inr (hm tL hmt)))
      fun ⟨l, hl, h1, h2⟩ => Or.inr ⟨l, hsub l hl, h1, h2⟩

theorem Doom13U.runEM_simulateQ {α : Type} {tL : Option ℕ} {tStar : ℕ}
    (oa : OracleComp SMSg α) {s : ESg × OS} (hd : Doom13U tL tStar s.1)
    {r : α × (ESg × OS)} (hr : r ∈ support (runEM oimpl (simulateQ (implE hk Δ qep maxSkip cfg π_eng) oa) s)) :
    Doom13U tL tStar r.2.1 := by
  induction oa using OracleComp.inductionOn generalizing s r with
  | pure a => simp [runEM_pure] at hr; subst hr; exact hd
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, runEM_bind, mem_support_bind_iff] at hr
    rcases hr with ⟨r₁, hr₁, hr⟩
    exact ih r₁.1 (Doom13U.runEM_implE q hd hr₁) hr

theorem evalEng2_pure {b' : Bool} {s : ESg × OS} :
    evalEng2 oimpl hk Δ qep maxSkip cfg π_eng π_out b (pure b') s = privOutP Δ π_out b b' s.1 := by
  simp [evalEng2, runEM_pure]

theorem evalEng2_query_bind {α : Type} {q : OracleQuery SMSg α}
    {k : α → OracleComp SMSg Bool} {s : ESg × OS} :
    evalEng2 oimpl hk Δ qep maxSkip cfg π_eng π_out b (liftM q >>= k) s =
      runEM oimpl (implE hk Δ qep maxSkip cfg π_eng q.input) s >>=
        fun r => evalEng2 oimpl hk Δ qep maxSkip cfg π_eng π_out b (k (q.cont r.1)) r.2 := by
  simp [evalEng2, simulateQ_bind, simulateQ_query, runEM_bind, bind_assoc]

theorem evalEng2_doom13U {oa : OracleComp SMSg Bool} {s : ESg × OS}
    (hd : Doom13U π_out.tL π_out.tStar s.1) :
    DEq (evalEng2 oimpl hk Δ qep maxSkip cfg π_eng π_out b oa s) ($ᵗ Bool : ProbComp Bool) := by
  unfold evalEng2
  refine (PrivL14.DEq.bind_right_supp _ fun r hr => ?_).trans (DEq.bind_const _ _)
  exact privOutP_of_doom13U Δ π_out b r.1 r.2.1 (Doom13U.runEM_simulateQ oa hd hr) ▸ DEq.refl _

theorem evalEng2_sendCore_of_doom13U {s₁ : Ctx Γv T Sv SSv RSv M E} {P : Party} {m : M}
    {pair : Option (M × M)} {rcoins : Option CCoins} {isChall : Bool}
    {k : Option (Header T × E) → OracleComp SMSg Bool} {s : ESg × OS}
    (hd : MissedTL π_out.tL s₁ ∨ HasLeakAbove π_out.tL π_out.tStar s₁) :
    DEq (runEM oimpl (sendCore hk Δ s₁ P m pair rcoins isChall) s >>=
          fun r => evalEng2 oimpl hk Δ qep maxSkip cfg π_eng π_out b (k r.1) r.2)
        ($ᵗ Bool : ProbComp Bool) := by
  refine (PrivL14.DEq.bind_right_supp _ fun r hr => evalEng2_doom13U ?_).trans (DEq.bind_const _ _)
  rcases hd with hm | ⟨l, hl, h1, h2⟩
  · exact Or.inl (runEM_sendCore_doom oimpl hk Δ s₁ P m pair rcoins isChall s hm hr)
  · exact (mono_sendCore hr).elim (fun h => Or.inl (Or.inl h)) (fun ⟨heq, _⟩ => Or.inr ⟨l, heq ▸ hl, h1, h2⟩)

end ImplMono

theorem leakDoom_polUni_imp {St Msg C : Type} {Δcka : ℕ} {tL : Option ℕ} {tStar : ℕ}
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL tStar = true) (g g' : SM.GameState St Msg C)
    (h : (polUni12 Δcka tStar).leakDoom g g' = true) :
    Policy.leakDoom ⟨false, tL, tStar⟩ g g' = true := by
  unfold polUni12 at h; unfold Policy.leakDoom at h ⊢; dsimp only at h ⊢
  rw [Bool.or_eq_true_iff]
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · left; rw [List.any_eq_true] at h1 ⊢
    rcases h1 with ⟨l, hl, hlt⟩; rcases Bool.and_eq_true_iff.mp hlt with ⟨hopt, hltS⟩
    refine ⟨l, hl, Bool.and_eq_true_iff.mpr ⟨?_, hltS⟩⟩
    by_cases hge : 2 + Δcka ≤ tStar
    · simp only [hge, ↓reduceIte, ltOpt, decide_eq_true_eq] at hopt
      rcases validGuess_healed hvg with rfl | ⟨l₀, rfl, hH, hle⟩
      · rfl
      · rw [hH] at hle; exact decide_eq_true (by omega)
    · rcases validGuess_healed hvg with rfl | ⟨l₀, rfl, hH, hle⟩
      · rfl
      · rw [hH] at hle; omega
  · exact Or.inr h2

theorem hasLeakAbove_of_leakDoom_diff {St Msg C : Type} {Δcka : ℕ} {tL : Option ℕ} {tStar : ℕ}
    (g g' : SM.GameState St Msg C)
    (hL : (polUni12 Δcka tStar).leakDoom g g' = false)
    (hR : Policy.leakDoom ⟨false, tL, tStar⟩ g g' = true) :
    HasLeakAbove tL tStar g' := by
  unfold polUni12 at hL; unfold Policy.leakDoom at hL hR; dsimp only at hL hR
  rcases Bool.or_eq_false_iff.mp hL with ⟨_, h2f⟩
  rw [h2f, Bool.or_false, List.any_eq_true] at hR
  rcases hR with ⟨l, hl, hand⟩; rcases Bool.and_eq_true_iff.mp hand with ⟨hopt, hlt⟩
  exact ⟨l, hl, hopt, decide_eq_true_eq.mp hlt⟩

end GenericDoom13U

section SyncAndProof13U

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

local notation "PS" => PartyState (Option Γ) T Sig SS RS
local notation "ES" => EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAUState T I K)
local notation "GS" => CKA.GameState Γ T
local notation "SMS" => unifSpec + spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "Δ2" => 2 + Δcka
local notation "oI" tH:arg => CKA.oracleImpl cka Δcka tH
local notation "Hk" mo:arg => hooksCKAU cka prng fs Δcka mo
local notation "πU" => polUni12 Δcka

abbrev m13 (tL : Option ℕ) (tStar : ℕ) : Mode := ⟨false, tL, tStar⟩
abbrev p13 (tL : Option ℕ) (tStar : ℕ) : Policy := ⟨false, tL, tStar⟩

set_option quotPrecheck false in
local notation "eL13" tL:arg tS:arg b:arg oa:arg s:arg =>
  evalEng2 (oI 0) (Hk (m13 none tS)) Δ2 qep fs.maxSkip (Config.priv tS) (πU tS) (p13 tL tS) b oa s
set_option quotPrecheck false in
local notation "eR13" tL:arg tS:arg b:arg oa:arg s:arg =>
  evalEng2 (oI (healEpoch tL)) (Hk (m13 tL tS)) Δ2 qep fs.maxSkip (Config.priv tS) (p13 tL tS) (p13 tL tS) b oa s

def PartyRel13U (tL : Option ℕ) (P : Party) (ep : ℕ) (vpL vpR : PS) : Prop :=
  vpL.id = P ∧ vpR.id = P ∧ vpL.tcur = ep ∧ vpR.tcur = ep ∧
  vpL.root = vpR.root ∧ vpL.vS = vpR.vS ∧ vpL.vR = vpR.vR ∧ vpL.curCkaMsg = vpR.curCkaMsg ∧
  ∃ γ : Γ, vpL.γ = some γ ∧
    vpR.γ = (if tL.isNone || decide (healEpoch tL + Δcka ≤ ep) then some γ else none)

def CKARel13U (tL : Option ℕ) (gL : Ctx (Option Γ) T Sig SS RS M E) (csR : GS) : Prop :=
  csR.b = false ∧
  ∀ P, tL.isSome = true → gL.epoch P < healEpoch tL + Δcka →
    (gL.st P).γ = some (csR.st P) ∧ csR.epoch P = gL.epoch P

def PingPong13U (tL : Option ℕ) (esL : ES) (csR : GS) : Prop :=
  (∀ t' > max (esL.g.epoch .A) (esL.g.epoch .B), esL.h.1.cache t' = none) ∧
  (esL.g.epoch .A = esL.g.epoch .B ∨
   ∃ P t0 Tc Ik,
     P.sendsIn (t0 + 1) = true ∧ esL.g.epoch P = t0 + 1 ∧ esL.g.epoch P.other = t0 ∧
     esL.h.1.cache (t0 + 1) = some (Tc, Ik) ∧
     (tL.isSome = true → t0 < healEpoch tL + Δcka →
       csR.epoch P = t0 + 1 ∧ csR.lastMsg = some Tc))

def Sync13U (tL : Option ℕ) (sL sR : ES × GS) : Prop :=
  sL.1.abort = false ∧ sR.1.abort = false ∧ eraseSt sL.1.g = eraseSt sR.1.g ∧
  GameInv sL.1.g ∧ sL.1.h = sR.1.h ∧
  (∀ P, PartyRel13U Δcka tL P (sL.1.g.epoch P) (sL.1.g.st P) (sR.1.g.st P)) ∧
  CKARel13U Δcka tL sL.1.g sR.2 ∧ PingPong13U Δcka tL sL.1 sR.2

def SyncOrDoom13U (tL : Option ℕ) (tStar : ℕ) (sL sR : ES × GS) : Prop :=
  Sync13U Δcka tL sL sR ∨ (Doom13U tL tStar sL.1 ∧ Doom tL sR.1)

def RecvStep13U (tL : Option ℕ) (esL esR : ES) (csR : GS) (P : Party) (t : ℕ) (st'L st'R : PS) : Prop :=
  let ep := esL.g.epoch P
  (t ≤ ep ∧ st'L.tcur = ep ∧ st'L.γ = (esL.g.st P).γ ∧ PartyRel13U Δcka tL P ep st'L st'R) ∨
  (t = ep + 1 ∧ P.sendsIn (ep + 1) = false ∧
    st'L.id = P ∧ st'R.id = P ∧ st'L.tcur = ep + 1 ∧ st'R.tcur = ep + 1 ∧
    st'L.root = st'R.root ∧ st'L.vS = st'R.vS ∧ st'L.vR = st'R.vR ∧
    st'L.curCkaMsg = st'R.curCkaMsg ∧ esL.g.epoch P.other = ep + 1 ∧
    ∃ γ Tc, (esL.g.st P).γ = some γ ∧ st'L.γ = some (cka.receive γ Tc).1 ∧
      st'R.γ = (esR.g.st P).γ.map (fun g => (cka.receive g Tc).1) ∧
      (tL.isSome = true → ep < healEpoch tL + Δcka →
        csR.epoch P.other = ep + 1 ∧ csR.lastMsg = some Tc))

def startSendRes (t tStar : ℕ) (γv : Option Γ) (Tm : T) (Ik : I) (σ : Sig)
    (h : CKAUState T I K) (cs : GS) :
    ProbComp ((Option (Option Γ × T × Sig × SS) × CKAUState T I K) × GS) :=
  let p := prng.up σ Ik
  if t = tStar then
    (fun kU => ((some (γv, Tm, p.1, fs.initSender kU),
      ({ cache := Function.update h.1.cache t (some (Tm, Ik)) }, some kU)), cs)) <$>
      ($ᵗ K : ProbComp K)
  else
    pure ((some (γv, Tm, p.1, fs.initSender p.2),
      ({ cache := Function.update h.1.cache t (some (Tm, Ik)) }, h.2)), cs)

variable {cka} {prng} {fs} {lam} {Δcka} {qep}

theorem PingPong13U.synced_of_sendsIn {tL : Option ℕ} {esL : ES} {csR : GS} {P : Party}
    (hpp : PingPong13U Δcka tL esL csR) (hs : P.sendsIn (esL.g.epoch P + 1) = true) :
    esL.g.epoch .A = esL.g.epoch .B := by
  rcases hpp.2 with hsync | ⟨Q, t0, Tc, Ik, hQ, hepQ, hepQo, -⟩
  · exact hsync
  · exfalso
    rcases (by cases P <;> cases Q <;> decide : P = Q ∨ P = Q.other) with rfl | rfl
    · rw [hepQ, sendsIn_succ, hQ] at hs; contradiction
    · rw [hepQo, sendsIn_other, hQ] at hs; contradiction

theorem PingPong13U.recv_step {tL : Option ℕ} {esL : ES} {csR : GS}
    (hpp : PingPong13U Δcka tL esL csR) (P : Party) :
    let ep := esL.g.epoch P
    esL.h.1.cache (ep + 1) = none ∨
    (P.other.sendsIn (ep + 1) = true ∧ esL.g.epoch P.other = ep + 1 ∧
     ∃ Tc Ik, esL.h.1.cache (ep + 1) = some (Tc, Ik) ∧
       (tL.isSome = true → ep < healEpoch tL + Δcka →
         csR.epoch P.other = ep + 1 ∧ csR.lastMsg = some Tc)) := by
  intro ep
  rcases hpp with ⟨hcache, hAB | ⟨Q, t0, Tc, Ik, hQ, hepQ, hepQo, hcL, hcs⟩⟩
  · left; apply hcache; cases P <;> dsimp [ep] <;> omega
  · rcases (by cases P <;> cases Q <;> decide : P = Q ∨ P = Q.other) with rfl | rfl
    · left; apply hcache; cases P <;> dsimp [ep] at hepQ hepQo ⊢ <;> omega
    · right; rw [Party.other_other]; have hep : ep = t0 := hepQo; rw [hep]
      exact ⟨hQ, hepQ, Tc, Ik, hcL, hcs⟩

theorem runHM_liftCU_corr (tH : ℕ) (P : Party) (h : CKAUState T I K) (cs : GS) :
    runHM (oI tH) (StateT.lift (CKA.corrQuery P)) h cs =
      pure ((if cs.allowCorr tH || cs.finished Δcka tH P then some (cs.st P) else none, h), cs) := by
  simp [runHM, CKA.corrQuery, outerFull, CKA.oracleImpl, CKA.corrImpl,
    StateT.run_lift, simulateQ_query]; split <;> simp

theorem runHM_liftCU_receive (tH : ℕ) (P : Party) (h : CKAUState T I K) (cs : GS) :
    runHM (oI tH) (StateT.lift (CKA.receiveQuery P)) h cs =
      if !(cs.canReceive P) then pure ((none, h), cs)
      else match cs.lastMsg with
        | none => pure ((none, h), cs)
        | some Tc => pure ((some (), h), cs.afterReceive P (cka.receive (cs.st P) Tc).1) := by
  simp [runHM, CKA.receiveQuery, outerFull, CKA.oracleImpl, CKA.receiveImpl,
    StateT.run_lift, simulateQ_query]
  cases cs.canReceive P
  · simp
  · cases cs.lastMsg <;> simp

theorem runHM_liftCU_sendBad (tH : ℕ) (P : Party) (c : CCoins) (h : CKAUState T I K) (cs : GS) :
    runHM (oI tH) (StateT.lift (CKA.sendWithAdversaryCoinsQuery P c)) h cs =
      if !(cs.canSend P) || !decide (cs.epoch P + 1 + 2 ≤ tH) then pure ((none, h), cs)
      else let out := cka.send (cs.st P) c; pure ((some out.2, h), cs.afterSend P out.1 out.2.1) := by
  by_cases h1 : cs.canSend P <;>
    simp [runHM, CKA.sendWithAdversaryCoinsQuery, outerFull, CKA.oracleImpl,
      CKA.sendWithAdversaryCoinsImpl, StateT.run_lift, simulateQ_query, h1]
  split <;> simp

theorem runHM_liftCU_sendOrChall_false (tH : ℕ) (P : Party) (t : ℕ) (h : CKAUState T I K)
    (cs : GS) (hb : cs.b = false) (hcan : cs.canSend P = true) (hep : cs.epoch P + 1 = t) :
    runHM (oI tH) (if t = tH then StateT.lift (CKA.challQuery P) else StateT.lift (CKA.sendQuery P)) h cs =
      (fun r => let out := cka.send (cs.st P) r
        ((some out.2, h), cs.afterSend P out.1 out.2.1)) <$> ($ᵗ CCoins : ProbComp CCoins) := by
  by_cases ht : t = tH
  · subst ht
    simp [runHM, CKA.challQuery, outerFull, CKA.oracleImpl, CKA.challImpl,
      StateT.run_lift, simulateQ_query, hb, hcan, hep, map_eq_bind_pure_comp]
  · have hne : cs.epoch P + 1 ≠ tH := by omega
    simp [ht, runHM, CKA.sendQuery, outerFull, CKA.oracleImpl, CKA.sendImpl,
      StateT.run_lift, simulateQ_query, hcan, hne, map_eq_bind_pure_comp]

section WithTL13
variable {tL : Option ℕ} {tStar : ℕ}

theorem runHM_reveal_13U (P : Party) {esL esR : ES} {csL csR : GS}
    (hs : Sync13U Δcka tL (esL, csL) (esR, csR))
    (hvg : lastLeakGuessAdmissible Δ2 tL tStar = true)
    (hld : Policy.leakDoom (p13 tL tStar) esL.g (esL.g.afterCorr P) = false)
    (hcd : Policy.corrDoom (p13 tL tStar) esL.g P = false) :
    ∃ rp,
      runHM (oI 0) ((Hk (m13 none tStar)).reveal esL.g P (esL.g.st P)) esL.h csL =
        pure ((some rp, esL.h), csL) ∧
      runHM (oI (healEpoch tL)) ((Hk (m13 tL tStar)).reveal esR.g P (esR.g.st P)) esR.h csR =
        pure ((some rp, esR.h), csR) := by
  rcases hs with ⟨_, _, _, _, _, hp, hcka, _⟩; dsimp only at hp hcka
  rcases hp P with ⟨hidL, hidR, htcurL, htcurR, hroot, hvS, hvR, hTcur, γ, hγL, hγR⟩
  have hreal : realParty (esL.g.st P) γ (esL.g.st P).root (esL.g.st P).vS (esL.g.st P).vR =
      realParty (esR.g.st P) γ (esR.g.st P).root (esR.g.st P).vS (esR.g.st P).vR := by
    simp [realParty, hidL, hidR, htcurL, htcurR, hroot, hvS, hvR, hTcur]
  refine ⟨realParty (esL.g.st P) γ (esL.g.st P).root (esL.g.st P).vS (esL.g.st P).vR,
    by dsimp only [hooksCKAU]; simp [hγL, runHM_pure], ?_⟩
  dsimp only [hooksCKAU]
  by_cases hγc : (tL.isNone || decide (healEpoch tL + Δcka ≤ esL.g.epoch P)) = true
  · rw [hγR]; simp [hγc, runHM_pure, hreal]
  · rw [hγR]; simp only [hγc, Bool.false_eq_true, ↓reduceIte]; rw [runHM_bind, runHM_liftCU_corr]
    rcases epochs_of_not_corr_doom hld hcd with hge | ⟨l, htL, hmaxl, _⟩
    · exfalso
      rcases validGuess_healed hvg with rfl | ⟨l, rfl, hH, hle⟩
      · simp at hγc
      · simp [decide_eq_true (by omega : healEpoch (some l) + Δcka ≤ esL.g.epoch P)] at hγc
    · have hlt : ∀ Q, esL.g.epoch Q < healEpoch tL + Δcka := fun Q => by
        rw [htL]; simp only [healEpoch]; cases Q <;> omega
      have hcsA := (hcka.2 .A (by simp [htL]) (hlt .A)).2
      have hcsB := (hcka.2 .B (by simp [htL]) (hlt .B)).2
      have hcsP := (hcka.2 P (by simp [htL]) (hlt P)).1; rw [hγL] at hcsP
      have hallow : csR.allowCorr (healEpoch tL) = true := by
        unfold CKA.GameState.allowCorr; rw [hcsA, hcsB, htL]; simp only [healEpoch]; exact decide_eq_true (by omega)
      simp [hallow, Option.some.inj hcsP.symm, runHM_pure, hreal]

theorem evalEng2_corrE_13U {b : Bool} (P : Party)
    (k : Option (PartyState Γ T Sig SS RS) → OracleComp SMS Bool) {sL sR : ES × GS}
    (hs : Sync13U Δcka tL sL sR) (hvg : lastLeakGuessAdmissible Δ2 tL tStar = true)
    (ih : ∀ ans sL' sR', SyncOrDoom13U Δcka tL tStar sL' sR' →
      DEq (eL13 tL tStar b (k ans) sL') (eR13 tL tStar b (k ans) sR')) :
    DEq (runEM (oI 0) (corrE (Hk (m13 none tStar)) (πU tStar) P) sL >>=
          fun r => eL13 tL tStar b (k r.1) r.2)
        (runEM (oI (healEpoch tL)) (corrE (Hk (m13 tL tStar)) (p13 tL tStar) P) sR >>=
          fun r => eR13 tL tStar b (k r.1) r.2) := by
  rcases sL with ⟨esL, csL⟩; rcases sR with ⟨esR, csR⟩
  have habL : esL.abort = false := hs.1; have habR : esR.abort = false := hs.2.1
  have he : eraseSt esL.g = eraseSt esR.g := hs.2.2.1
  unfold corrE
  rw [runEM_bind, runEM_get, pure_bind, runEM_bind, runEM_get, pure_bind]; dsimp only
  rw [habL, habR, ← eraseSt_win he, ← eraseSt_corrAllowed he P]
  by_cases hguard : (esL.g.win || !esL.g.corrAllowed P) = true
  · simp only [Bool.false_or, hguard, ↓reduceIte, runEM_pure, pure_bind]; exact ih none _ _ (Or.inl hs)
  · simp only [Bool.false_or, hguard, Bool.false_eq_true, ↓reduceIte]
    have he_ac := eraseSt_afterCorr he P
    rw [← eraseSt_leakDoom he he_ac (p13 tL tStar), ← eraseSt_corrDoom he (p13 tL tStar) P]
    change DEq (runEM _ (if ((πU tStar).leakDoom esL.g (esL.g.afterCorr P) ||
        Policy.corrDoom (p13 tL tStar) esL.g P) = true then _ else _) _ >>= _) _
    by_cases hdoomL : ((πU tStar).leakDoom esL.g (esL.g.afterCorr P) ||
        Policy.corrDoom (p13 tL tStar) esL.g P) = true
    · have hdoomR : (Policy.leakDoom (p13 tL tStar) esL.g (esL.g.afterCorr P) ||
          Policy.corrDoom (p13 tL tStar) esL.g P) = true :=
        Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp hdoomL).elim
          (fun h1 => Or.inl (leakDoom_polUni_imp hvg _ _ h1)) Or.inr)
      simp only [hdoomL, hdoomR, ↓reduceIte, runEM_abort_pure, pure_bind]
      exact ih none _ _ (Or.inr ⟨Or.inl (Or.inl rfl), Or.inl rfl⟩)
    · simp only [hdoomL, Bool.false_eq_true, ↓reduceIte]
      rcases Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hdoomL) with ⟨hldL_f, hcd_f⟩
      by_cases hldR : Policy.leakDoom (p13 tL tStar) esL.g (esL.g.afterCorr P) = true
      · simp only [hldR, Bool.true_or, ↓reduceIte, runEM_abort_pure, pure_bind]
        have hhla := hasLeakAbove_of_leakDoom_diff esL.g (esL.g.afterCorr P) hldL_f hldR
        refine ((PrivL14.DEq.bind_right_supp _ fun r hr => ?_).trans (DEq.bind_const _ _)).trans
          (evalEng2_doom13U (Or.inl (Or.inl rfl))).symm
        apply evalEng2_doom13U; rw [runEM_bind, mem_support_bind_iff] at hr; rcases hr with ⟨r₁, _, hr⟩
        cases hrev : r₁.1 with
        | none => supp_step hr [hrev]; exact Or.inl (Or.inl rfl)
        | some st => supp_step hr [hrev]; exact Or.inr hhla
      · have hldR_f : Policy.leakDoom (p13 tL tStar) esL.g (esL.g.afterCorr P) = false := Bool.eq_false_iff.mpr hldR
        simp only [hldR_f, hcd_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        rcases runHM_reveal_13U (cka := cka) (prng := prng) (fs := fs) P hs hvg hldR_f hcd_f with ⟨rp, hrevL, hrevR⟩
        rw [runEM_bind, runEM_liftH, hrevL, map_pure, pure_bind]; dsimp only; rw [runEM_modify_pure, pure_bind]
        rw [runEM_bind, runEM_liftH, hrevR, map_pure, pure_bind]; dsimp only; rw [runEM_modify_pure, pure_bind]
        rcases hs with ⟨_, _, _, hinv, hh, hp, hcka, hpp⟩
        exact ih (some rp) _ _ (Or.inl ⟨habL, habR, he_ac, hinv.afterCorr, hh, hp, hcka, hpp⟩)

theorem runHM_vRecv_13U (P : Party) (c : Header T × E)
    (rec : Option (Record M (Header T × E))) {esL esR : ES} {csL csR : GS}
    (hs : Sync13U Δcka tL (esL, csL) (esR, csR)) :
    (runHM (oI 0) (vRecv (Hk (m13 none tStar)) esL.g P (esL.g.st P) c rec) esL.h csL =
        pure ((some none, esL.h), csL) ∧
      runHM (oI (healEpoch tL)) (vRecv (Hk (m13 tL tStar)) esR.g P (esR.g.st P) c rec) esR.h csR =
        pure ((some none, esR.h), csR)) ∨
    ∃ st'L st'R i m,
      runHM (oI 0) (vRecv (Hk (m13 none tStar)) esL.g P (esL.g.st P) c rec) esL.h csL =
        pure ((some (some (st'L, c.1.1, i, m)), esL.h), csL) ∧
      runHM (oI (healEpoch tL)) (vRecv (Hk (m13 tL tStar)) esR.g P (esR.g.st P) c rec) esR.h csR =
        pure ((some (some (st'R, c.1.1, i, m)), esR.h), csR) ∧
      RecvStep13U cka Δcka tL esL esR csR P c.1.1 st'L st'R := by
  rcases hs with ⟨_, _, _, _, hh, hp, _, hpp⟩; dsimp only at hh hp hpp
  rcases hp P with ⟨hidL, hidR, htcurL, htcurR, hroot, hvS, hvR, hTcur, γ, hγL, hγR⟩
  unfold vRecv; dsimp only; rw [hidL, hidR, htcurL, htcurR]
  by_cases hbad : (P.sendsIn c.1.1 || decide (esL.g.epoch P + 1 < c.1.1)) = true
  · left; simp [hbad, runHM_pure]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    have hbad' : P.sendsIn c.1.1 = false ∧ c.1.1 ≤ esL.g.epoch P + 1 := by
      rcases Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hbad) with ⟨h1, h2⟩
      exact ⟨h1, by have := of_decide_eq_false h2; omega⟩
    by_cases hstep : c.1.1 = esL.g.epoch P + 1
    · simp only [hstep, ↓reduceIte]
      cases hTn : c.1.2 with
      | none => left; simp [runHM_pure]
      | some Tn =>
        have hsends : P.sendsIn (esL.g.epoch P + 1) = false := hstep ▸ hbad'.1
        rcases hpp.recv_step P with hcNone | ⟨_, hepO, Tc, Ik, hcL, hcsO⟩
        · left; dsimp only [hooksCKAU]; simp [runHM_bind, runHM_get, ← hh, hcNone, runHM_pure]
        · by_cases hTc : Tc = Tn
          · subst hTc
            set kEp := if esL.g.epoch P + 1 = tStar then
              esL.h.2.getD (prng.up (esL.g.st P).root Ik).2 else (prng.up (esL.g.st P).root Ik).2
            have hsr : ∀ (mo : Mode) (oimpl : QueryImpl (CKA.spec Γ CCoins T I) (StateT GS ProbComp))
                (ctx : Ctx (Option Γ) T Sig SS RS M E) (st : PS) (cs : GS),
                mo.tStar = tStar → st.root = (esL.g.st P).root →
                runHM oimpl ((Hk mo).startRecv ctx P (esL.g.epoch P + 1) st.γ st.root Tc) esL.h cs =
                  pure ((some (some (st.γ.map fun γ => (cka.receive γ Tc).1,
                    (prng.up (esL.g.st P).root Ik).1, fs.initReceiver kEp)), esL.h), cs) := by
              intro mo oimpl ctx st cs hmo hrt; dsimp only [hooksCKAU]
              rw [runHM_bind, runHM_get, pure_bind]; simp only [hcL, ↓reduceIte, hrt, hmo, runHM_pure]
              cases hk2 : esL.h.2 <;> by_cases ht : esL.g.epoch P + 1 = tStar <;> simp [kEp, hk2, ht]
            rw [← hh]
            simp only [runHM_bind, hsr ⟨false, none, tStar⟩ _ _ _ _ rfl rfl,
              hsr ⟨false, tL, tStar⟩ _ _ _ _ rfl hroot.symm, pure_bind, runHM_pure, Function.update_self]
            dsimp only [hooksCKAU]; simp only [runHM_bind, runHM_pure, pure_bind]
            cases hfs : fs.receive (fs.initReceiver kEp) c.1 c.2 with
            | none => left; simp [runHM_pure]
            | some res =>
              rcases res with ⟨v', i, m⟩; right
              refine ⟨_, _, i, m, by rw [runHM_pure], by rw [runHM_pure], Or.inr ?_⟩
              exact ⟨rfl, hsends, rfl, rfl, rfl, rfl, rfl, hvS, by rw [hvR], hTcur, hepO,
                γ, Tc, hγL, by simp [hγL], rfl, hcsO⟩
          · left; dsimp only [hooksCKAU]; simp [runHM_bind, runHM_get, ← hh, hcL, hTc, runHM_pure]
    · have hle : c.1.1 ≤ esL.g.epoch P := by omega
      simp only [hstep, ↓reduceIte, pure_bind, hvR]
      cases hvRt : (esR.g.st P).vR c.1.1 with
      | none => left; simp [runHM_pure]
      | some v =>
        dsimp only [hooksCKAU]
        rw [runHM_bind, runHM_pure, pure_bind, runHM_bind, runHM_pure, pure_bind]; dsimp only
        cases hfs : fs.receive v c.1 c.2 with
        | none => left; simp [runHM_pure]
        | some res =>
          rcases res with ⟨v', i, m⟩; right
          refine ⟨_, _, i, m, by rw [runHM_pure], by rw [runHM_pure], Or.inl ?_⟩
          exact ⟨hle, htcurL, rfl, hidL, hidR, htcurL, htcurR, hroot, hvS, rfl, hTcur, γ, hγL, hγR⟩

theorem runEM_commitE_13U (P : Party) (pos : Pos)
    (st'L st'R : PS) {esL esR : ES} {csL csR : GS}
    (hs : Sync13U Δcka tL (esL, csL) (esR, csR))
    (hr : RecvStep13U cka Δcka tL esL esR csR P pos.epoch st'L st'R) :
    ∃ s₁L s₁R csR',
      runEM (oI 0) (commitE (Hk (m13 none tStar)) esL.g P (esL.g.st P) st'L pos) (esL, csL) =
        pure (some s₁L, (esL, csL)) ∧
      runEM (oI (healEpoch tL)) (commitE (Hk (m13 tL tStar)) esR.g P (esR.g.st P) st'R pos)
          (esR, csR) = pure (some s₁R, (esR, csR')) ∧
      Sync13U Δcka tL ({ esL with g := s₁L }, csL) ({ esR with g := s₁R }, csR') := by
  rcases hs with ⟨habL, habR, he, hinv, hh, hp, hcka, hpp⟩
  dsimp only at habL habR he hinv hh hp hcka hpp
  rcases hp P with ⟨hidL, hidR, htcurL, htcurR, hroot, hvS, hvR, hTcur, γ, hγL, hγR⟩
  have hcommL : runEM (oI 0) (commitE (Hk ⟨false, none, tStar⟩) esL.g P (esL.g.st P) st'L pos)
      (esL, csL) = pure (some (esL.g.accept P st'L pos), (esL, csL)) := by
    unfold commitE; dsimp only [hooksCKAU]
    simp [runEM_bind, runEM_liftH, hγL, runHM_pure, runEM_pure, accept_update_st]
  rcases hr with ⟨hle, hst_tcur, hst_γ, hp'⟩ |
    ⟨ht_step, hsends, hidL', hidR', htcurL', htcurR', hroot', hvS', hvR', hTcur',
      hepO, γ0, Tc, hγL0, hst_γL, hst_γR, hcsO⟩
  · have hnotlt : ¬((esR.g.st P).tcur < st'R.tcur) := by have := hp'.2.2.2.1; omega
    have hcommR : runEM (oI (healEpoch tL))
        (commitE (Hk ⟨false, tL, tStar⟩) esR.g P (esR.g.st P) st'R pos) (esR, csR) =
        pure (some (esR.g.accept P st'R pos), (esR, csR)) := by
      unfold commitE; dsimp only [hooksCKAU]
      simp [runEM_bind, runEM_liftH, hnotlt, runHM_pure, runEM_pure, accept_update_st]
    have hep_eq : ∀ Q, (esL.g.accept P st'L pos).epoch Q = esL.g.epoch Q := fun Q => by
      by_cases hQP : Q = P <;> simp [SM.GameState.accept, SM.GameState.delete, hQP, Nat.max_eq_left hle]
    refine ⟨_, _, csR, hcommL, hcommR, habL, habR, eraseSt_accept he P st'L st'R pos,
      hinv.accept, hh, ?_, ?_, ?_⟩
    · intro Q; rw [hep_eq Q]
      by_cases hQP : Q = P <;> simp [SM.GameState.accept, SM.GameState.delete, hQP, hp', hp]
    · refine ⟨hcka.1, fun Q htL hlt => ?_⟩; rw [hep_eq Q] at hlt ⊢
      by_cases hQP : Q = P
      · subst Q; simp [SM.GameState.accept, SM.GameState.delete, hst_γ]; exact hcka.2 P htL hlt
      · simp [SM.GameState.accept, SM.GameState.delete, hQP]; exact hcka.2 Q htL hlt
    · refine ⟨fun t' ht' => by rw [hep_eq .A, hep_eq .B] at ht'; exact hpp.1 t' ht', ?_⟩
      rcases hpp.2 with h1 | ⟨Q, t0, Tc0, Ik0, h1, h2, h3, h4, h5⟩
      · left; rw [hep_eq .A, hep_eq .B]; exact h1
      · right; exact ⟨Q, t0, Tc0, Ik0, h1, by rw [hep_eq Q]; exact h2, by rw [hep_eq Q.other]; exact h3, h4, h5⟩
  · set ep := esL.g.epoch P
    have : γ = γ0 := Option.some.inj (hγL.symm.trans hγL0); subst γ0
    have hmax_ep : max (esL.g.epoch P) pos.epoch = ep + 1 := by omega
    have hep_acc : ∀ (stL : PS) (Q : Party),
        (esL.g.accept P stL pos).epoch Q = if Q = P then ep + 1 else esL.g.epoch Q := fun stL Q => by
      by_cases hQP : Q = P <;> simp [SM.GameState.accept, SM.GameState.delete, hQP, hmax_ep]
    have hAB_acc : (esL.g.accept P st'L pos).epoch .A = (esL.g.accept P st'L pos).epoch .B := by
      rw [hep_acc st'L .A, hep_acc st'L .B]; cases P <;> simp [Party.other] at hepO ⊢ <;> omega
    have hmax_acc : max ((esL.g.accept P st'L pos).epoch .A) ((esL.g.accept P st'L pos).epoch .B) =
        max (esL.g.epoch .A) (esL.g.epoch .B) := by
      rw [hep_acc st'L .A, hep_acc st'L .B]; cases P <;> simp [Party.other] at hepO ⊢ <;> omega
    have mkSync : ∀ (stR_fin : PS) (csR' : GS),
        PartyRel13U Δcka tL P (ep + 1) st'L stR_fin → CKARel13U Δcka tL (esL.g.accept P st'L pos) csR' →
        Sync13U Δcka tL ({ esL with g := esL.g.accept P st'L pos }, csL)
          ({ esR with g := esR.g.accept P stR_fin pos }, csR') := fun stR_fin csR' hpP hcka' => by
      refine ⟨habL, habR, eraseSt_accept he P st'L stR_fin pos, hinv.accept, hh, ?_, hcka',
        ⟨fun t' ht' => by rw [hmax_acc] at ht'; exact hpp.1 t' ht', Or.inl hAB_acc⟩⟩
      intro Q; rw [hep_acc st'L Q]
      by_cases hQP : Q = P <;> simp [SM.GameState.accept, SM.GameState.delete, hQP, hpP, hp]
    by_cases hγc : (tL.isNone || decide (healEpoch tL + Δcka ≤ ep)) = true
    · have hγR_some : (esR.g.st P).γ = some γ := by rw [hγR]; simp [hγc]
      have hγc' : (tL.isNone || decide (healEpoch tL + Δcka ≤ ep + 1)) = true := by
        rcases Bool.or_eq_true_iff.mp hγc with h1 | h2
        · simp [h1]
        · have := decide_eq_true_eq.mp h2; exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (by omega)))
      refine ⟨_, _, csR, hcommL, by
        unfold commitE; dsimp only [hooksCKAU]
        simp [runEM_bind, runEM_liftH, hγR_some, runHM_pure, runEM_pure, accept_update_st],
        mkSync st'R csR ⟨hidL', hidR', htcurL', htcurR', hroot', hvS', hvR', hTcur',
          (cka.receive γ Tc).1, hst_γL, by rw [hst_γR, hγR_some, hγc']; rfl⟩ ⟨hcka.1, fun Q htL hlt => ?_⟩⟩
      rw [hep_acc st'L Q] at hlt ⊢
      by_cases hQP : Q = P
      · subst Q; simp only [↓reduceIte] at hlt
        cases tL with
        | none => simp at htL
        | some l => simp [decide_eq_false (by omega : ¬(healEpoch (some l) + Δcka ≤ ep))] at hγc
      · simp only [hQP, ↓reduceIte, SM.GameState.accept, SM.GameState.delete, Function.update_of_ne hQP] at hlt ⊢
        exact hcka.2 Q htL hlt
    · have htL_some : tL.isSome = true ∧ ep < healEpoch tL + Δcka := by
        cases tL with
        | none => simp at hγc
        | some l => simp only [Option.isNone_some, Bool.false_or, decide_eq_true_eq, not_le] at hγc; exact ⟨rfl, hγc⟩
      have hγR_none : (esR.g.st P).γ = none := by rw [hγR]; simp [hγc]
      have hcsP := hcka.2 P htL_some.1 htL_some.2
      have hcsγ : csR.st P = γ := Option.some.inj (hcsP.1.symm.trans hγL)
      rcases hcsO htL_some.1 htL_some.2 with ⟨hcsO_ep, hcs_last⟩
      have hcanR : csR.canReceive P = true := by
        simp only [CKA.GameState.canReceive, beq_iff_eq]; rw [hcsO_ep, hcsP.2]
      have hlt_ep : (esR.g.st P).tcur < ep + 1 := by omega
      set csR' := csR.afterReceive P (cka.receive γ Tc).1
      have hcka_ne : ∀ Q, Q ≠ P → tL.isSome = true → esL.g.epoch Q < healEpoch tL + Δcka →
          (esL.g.st Q).γ = some (csR'.st Q) ∧ csR'.epoch Q = esL.g.epoch Q := fun Q hQP htL hlt => by
        have hQ := hcka.2 Q htL hlt
        simp [csR', CKA.GameState.afterReceive, Function.update_of_ne hQP, hQ.1, hQ.2]
      have hcommR_pre : ∀ (hfin_dec : Bool),
          let stF := if hfin_dec then { st'R with γ := some (cka.receive γ Tc).1 } else st'R
          (hfin_dec = decide (healEpoch tL + Δcka ≤ ep + 1)) →
          runEM (oI (healEpoch tL))
            (commitE (Hk ⟨false, tL, tStar⟩) esR.g P (esR.g.st P) st'R pos) (esR, csR) =
            pure (some (esR.g.accept P stF pos), (esR, csR')) := fun hfin_dec hdec => by
        unfold commitE; dsimp only [hooksCKAU, Mode.tH]; rw [runEM_bind, runEM_liftH]
        simp only [htcurR', hlt_ep, decide_true, hγR_none, Option.isNone_none, Bool.and_self, ↓reduceIte]
        rw [runHM_bind, runHM_liftCU_receive]
        simp only [hcanR, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcs_last, hcsγ, pure_bind]
        cases hfin_dec
        · have hnf : ¬(healEpoch tL + Δcka ≤ ep + 1) := by simpa using hdec.symm
          simp [hnf, runHM_pure, runEM_pure, accept_update_st, csR']
        · have hf : healEpoch tL + Δcka ≤ ep + 1 := by simpa using hdec.symm
          have hfinished : csR'.finished Δcka (healEpoch tL) P = true := by
            unfold CKA.GameState.finished; simp [csR', CKA.GameState.afterReceive, hcsP.2, ep, hf]
          simp only [hf, ↓reduceIte]; rw [runHM_bind, runHM_liftCU_corr]
          dsimp only [csR'] at hfinished
          simp only [hfinished, Bool.or_true, ↓reduceIte, pure_bind]
          simp [csR', CKA.GameState.afterReceive, runHM_pure, map_pure, runEM_pure, accept_update_st]
      have hnone : tL.isNone = false := by cases tL <;> simp at htL_some ⊢
      let stF := if decide (healEpoch tL + Δcka ≤ ep + 1) = true then { st'R with γ := some (cka.receive γ Tc).1 } else st'R
      have hflds : stF.id = st'R.id ∧ stF.tcur = st'R.tcur ∧ stF.root = st'R.root ∧
          stF.vS = st'R.vS ∧ stF.vR = st'R.vR ∧ stF.curCkaMsg = st'R.curCkaMsg := by
        dsimp [stF]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨_, _, csR', hcommL, hcommR_pre (decide (healEpoch tL + Δcka ≤ ep + 1)) rfl,
        mkSync stF csR' ⟨hidL', hflds.1 ▸ hidR', htcurL', hflds.2.1 ▸ htcurR',
          hflds.2.2.1 ▸ hroot', hflds.2.2.2.1 ▸ hvS', hflds.2.2.2.2.1 ▸ hvR', hflds.2.2.2.2.2 ▸ hTcur',
          (cka.receive γ Tc).1, hst_γL, by
            dsimp [stF]; by_cases hfin : healEpoch tL + Δcka ≤ ep + 1 <;>
              simp [hfin, hnone, hst_γR, hγR_none]⟩ ⟨hcka.1, fun Q htL hlt => ?_⟩⟩
      rw [hep_acc st'L Q] at hlt ⊢
      by_cases hQP : Q = P
      · subst Q; simp [GameState.accept, GameState.delete, csR', CKA.GameState.afterReceive, hst_γL, hcsP.2, ep]
      · simp only [hQP, ↓reduceIte, GameState.accept, GameState.delete, Function.update_of_ne hQP] at hlt ⊢
        exact hcka_ne Q hQP htL hlt

theorem runEM_deliverE_13U (q : Party × (Header T × E))
    {esL esR : ES} {csL csR : GS} (hs : Sync13U Δcka tL (esL, csL) (esR, csR)) :
    ∃ out sL' sR',
      runEM (oI 0) (deliverE (Hk (m13 none tStar)) fs.maxSkip (Config.priv tStar) q) (esL, csL) =
        pure (out, sL') ∧
      runEM (oI (healEpoch tL)) (deliverE (Hk (m13 tL tStar)) fs.maxSkip (Config.priv tStar) q)
        (esR, csR) = pure (out, sR') ∧
      Sync13U Δcka tL sL' sR' := by
  rcases q with ⟨P, c⟩
  have habL : esL.abort = false := hs.1; have habR : esR.abort = false := hs.2.1
  have he : eraseSt esL.g = eraseSt esR.g := hs.2.2.1; have hinv : GameInv esL.g := hs.2.2.2.1
  unfold deliverE; dsimp only; rw [runEM_bind, runEM_get, runEM_bind, runEM_get]
  simp only [pure_bind, habL, habR, Bool.false_or, (eraseSt_win he).symm]
  by_cases hw : esL.g.win = true
  · refine ⟨none, (esL, csL), (esR, csR), ?_, ?_, hs⟩ <;> simp [hw, runEM_pure]
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, (eraseSt_inTransit he P.other c).symm]
    cases htr : esL.g.inTransit P.other c with
    | none => refine ⟨none, (esL, csL), (esR, csR), ?_, ?_, hs⟩ <;> simp [runEM_pure]
    | some r =>
      dsimp only; rw [runEM_bind, runEM_liftH, runEM_bind, runEM_liftH]
      rcases runHM_vRecv_13U (cka := cka) (prng := prng) (fs := fs) (tStar := tStar) P c (some r) hs with
        ⟨hL, hR⟩ | ⟨st'L, st'R, i, m, hL, hR, hstep⟩
      · rw [hL, hR]; refine ⟨some .rejected, _, _, ?_, ?_, hs⟩ <;> simp [Config.priv, runEM_pure]
      · rw [hL, hR]; simp only [map_pure, pure_bind]
        rcases runEM_commitE_13U (cka := cka) (prng := prng) (fs := fs) (tStar := tStar)
            P r.pos st'L st'R hs (hinv.inTransit_epoch htr ▸ hstep) with
          ⟨g'L, g'R, csR', hcommL, hcommR, hs'⟩
        rw [runEM_bind, hcommL, runEM_bind, hcommR]
        refine ⟨some (.accepted c.1.1 i (if esL.g.chall.contains r.pos then none else some m)),
          _, _, ?_, ?_, hs'⟩ <;> simp [Config.priv, (eraseSt_chall he).symm, runEM_map_modify]

theorem runEM_injectE_13U (q : Party × (Header T × E))
    {esL esR : ES} {csL csR : GS} (hs : Sync13U Δcka tL (esL, csL) (esR, csR)) :
    ∃ out sL' sR',
      runEM (oI 0) (injectE (Hk (m13 none tStar)) Δ2 qep (Config.priv tStar) q) (esL, csL) =
        pure (out, sL') ∧
      runEM (oI (healEpoch tL)) (injectE (Hk (m13 tL tStar)) Δ2 qep (Config.priv tStar) q)
        (esR, csR) = pure (out, sR') ∧
      Sync13U Δcka tL sL' sR' := by
  rcases q with ⟨P, c⟩
  have habL : esL.abort = false := hs.1; have habR : esR.abort = false := hs.2.1
  have he : eraseSt esL.g = eraseSt esR.g := hs.2.2.1
  unfold injectE; dsimp only; rw [runEM_bind, runEM_get, runEM_bind, runEM_get]
  simp only [pure_bind, habL, habR, Bool.false_or, (eraseSt_win he).symm,
    (eraseSt_inTransit he P.other c).symm, (eraseSt_safeInj he Δ2).symm]
  by_cases hg : ((esL.g.win || (esL.g.inTransit P.other c).isSome) || !esL.g.safeInj Δ2) = true
  · refine ⟨none, (esL, csL), (esR, csR), ?_, ?_, hs⟩ <;> (rw [ite_bool_true hg]; exact runEM_pure _ _ _)
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]; rw [runEM_bind, runEM_liftH, runEM_bind, runEM_liftH]
    rcases runHM_vRecv_13U (cka := cka) (prng := prng) (fs := fs) (tStar := tStar) P c none hs with
      ⟨hL, hR⟩ | ⟨st'L, st'R, i, m, hL, hR, hstep⟩
    · rw [hL, hR]; refine ⟨some .rejected, _, _, ?_, ?_, hs⟩ <;> simp [map_pure, pure_bind, runEM_pure]
    · rw [hL, hR]; simp only [map_pure, pure_bind]
      by_cases hqep : qep + 1 < c.1.1
      · refine ⟨some .rejected, _, _, ?_, ?_, hs⟩ <;> simp [hqep, runEM_pure]
      · simp only [hqep, ↓reduceIte]; set pos : Pos := ⟨P.other, c.1.1, i⟩
        rw [(eraseSt_trivial he Δ2 pos).symm]
        by_cases htriv : esL.g.trivial Δ2 pos = true
        · simp only [htriv, ↓reduceIte]
          rcases runEM_commitE_13U (cka := cka) (prng := prng) (fs := fs) (tStar := tStar)
              P pos st'L st'R hs hstep with ⟨g'L, g'R, csR', hcommL, hcommR, hs'⟩
          rw [runEM_bind, hcommL, runEM_bind, hcommR]
          refine ⟨some (.accepted c.1.1 i (some m)), _, _, ?_, ?_, hs'⟩ <;> simp [pure_bind, runEM_map_modify]
        · refine ⟨some .rejected, _, _, ?_, ?_, hs⟩ <;> simp [htriv, Config.priv, runEM_pure]

theorem sync13U_after_same_send
    (P : Party) (m : M) (c : Header T × E) (rcoins : Option CCoins) (isChall : Bool)
    (st'L st'R : PS) {s₁L s₁R : Ctx (Option Γ) T Sig SS RS M E} {esL esR : ES} {csL csR : GS}
    (hs : Sync13U Δcka tL (esL, csL) (esR, csR))
    (hepL : esL.g.epMgmt Δ2 qep P rcoins.isSome = some s₁L)
    (hepR : esR.g.epMgmt Δ2 qep P rcoins.isSome = some s₁R)
    (hsends : P.sendsIn (esL.g.epoch P + 1) = false) (hc_ep : c.1.1 = esL.g.epoch P)
    (hp' : PartyRel13U Δcka tL P (esL.g.epoch P) st'L st'R) (hγ_eqP : st'L.γ = (esL.g.st P).γ) :
    let recL : Record M (Header T × E) := ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩
    let recR : Record M (Header T × E) := ⟨⟨P, s₁R.epoch P, s₁R.idx P + 1⟩, m, c⟩
    Sync13U Δcka tL ({ esL with g := s₁L.record Δ2 P st'L recL isChall }, csL)
      ({ esR with g := s₁R.record Δ2 P st'R recR isChall }, csR) := by
  intro recL recR
  rcases hs with ⟨habL, habR, he, hinv, hh, hp, hcka, hpp⟩
  dsimp only at habL habR he hinv hh hp hcka hpp
  have he₁ : eraseSt s₁L = eraseSt s₁R := by
    rcases eraseSt_epMgmt_some he hepL with ⟨s₁R', hepR', he₁, -, -⟩
    rw [hepR] at hepR'; injection hepR' with hepR'; exact hepR' ▸ he₁
  have hep_s₁ : ∀ Q, s₁L.epoch Q = esL.g.epoch Q := fun Q => by rw [epMgmt_sendsIn_false hsends hepL]
  have hstL_s₁ := epMgmt_st hepL; have hstR_s₁ := epMgmt_st hepR
  have hrec_eq : recR = recL := by simp [recL, recR, eraseSt_epoch he₁, eraseSt_idx he₁]
  refine ⟨habL, habR, hrec_eq ▸ eraseSt_record he₁ Δ2 P st'L st'R recL isChall,
    (hinv.epMgmt hepL).record (by simp [recL, hc_ep, hep_s₁ P]), hh, ?_, ?_, ?_⟩
  · intro Q; change PartyRel13U Δcka tL Q (s₁L.epoch Q) _ _; rw [hep_s₁ Q]
    by_cases hQP : Q = P <;> simp [SM.GameState.record, hQP, hstL_s₁, hstR_s₁, hp', hp]
  · refine ⟨hcka.1, fun Q htL hlt => ?_⟩
    change s₁L.epoch Q < _ at hlt; rw [hep_s₁ Q] at hlt
    change ((s₁L.record _ _ _ _ _).st Q).γ = _ ∧ csR.epoch Q = s₁L.epoch Q; rw [hep_s₁ Q]
    by_cases hQP : Q = P
    · subst Q; simp [SM.GameState.record, hγ_eqP]; exact hcka.2 P htL hlt
    · simp [SM.GameState.record, hQP, hstL_s₁]; exact hcka.2 Q htL hlt
  · refine ⟨fun t' ht' => by
        change t' > max (s₁L.epoch .A) (s₁L.epoch .B) at ht'
        rw [hep_s₁ .A, hep_s₁ .B] at ht'; exact hpp.1 t' ht', ?_⟩
    rcases hpp.2 with h1 | ⟨Q, t0, Tc0, Ik0, h1, h2, h3, h4, h5⟩
    · left; exact (hep_s₁ .A).trans (h1.trans (hep_s₁ .B).symm)
    · right; exact ⟨Q, t0, Tc0, Ik0, h1, (hep_s₁ Q).trans h2, (hep_s₁ Q.other).trans h3, h4, h5⟩

theorem sync13U_after_new_send
    (P : Party) (m : M) (rcoins : Option CCoins) (isChall : Bool)
    (Tc : T) (Ik : I) (kEpoch : K) (kOpt1 : Option K) (γ' : Γ) (γR' : Option Γ)
    {s₁L s₁R : Ctx (Option Γ) T Sig SS RS M E} {esL esR : ES} {csL csR : GS} (csR' : GS)
    (hs : Sync13U Δcka tL (esL, csL) (esR, csR))
    (hepL : esL.g.epMgmt Δ2 qep P rcoins.isSome = some s₁L)
    (hepR : esR.g.epMgmt Δ2 qep P rcoins.isSome = some s₁R)
    (hsends : P.sendsIn (esL.g.epoch P + 1) = true)
    (hγR' : γR' = if tL.isNone || decide (healEpoch tL + Δcka ≤ esL.g.epoch P + 1) then some γ' else none)
    (hcs_b : csR'.b = false)
    (hcs_P : tL.isSome = true → esL.g.epoch P + 1 < healEpoch tL + Δcka →
      csR'.st P = γ' ∧ csR'.epoch P = esL.g.epoch P + 1)
    (hcs_O : tL.isSome = true → esL.g.epoch P.other < healEpoch tL + Δcka →
      csR'.st P.other = csR.st P.other ∧ csR'.epoch P.other = csR.epoch P.other)
    (hcs_last : tL.isSome = true → esL.g.epoch P < healEpoch tL + Δcka →
      csR'.epoch P = esL.g.epoch P + 1 ∧ csR'.lastMsg = some Tc) :
    let ep := esL.g.epoch P
    let σ' := (prng.up (esL.g.st P).root Ik).1
    let hdr : Header T := (ep + 1, some Tc)
    let fso := fs.send (fs.initSender kEpoch) hdr m
    let st'L : PS := { s₁L.st P with tcur := ep + 1, γ := some γ', curCkaMsg := some Tc, root := σ', vS := some fso.1 }
    let st'R : PS := { s₁R.st P with tcur := ep + 1, γ := γR', curCkaMsg := some Tc, root := σ', vS := some fso.1 }
    let recL : Record M (Header T × E) := ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, (hdr, fso.2)⟩
    let recR : Record M (Header T × E) := ⟨⟨P, s₁R.epoch P, s₁R.idx P + 1⟩, m, (hdr, fso.2)⟩
    let h' : CKAUState T I K := ({ cache := Function.update esL.h.1.cache (ep + 1) (some (Tc, Ik)) }, kOpt1)
    Sync13U Δcka tL ({ esL with g := s₁L.record Δ2 P st'L recL isChall, h := h' }, csL)
      ({ esR with g := s₁R.record Δ2 P st'R recR isChall, h := h' }, csR') := by
  intro ep σ' hdr fso st'L st'R recL recR h'
  rcases hs with ⟨habL, habR, he, hinv, hh, hp, hcka, hpp⟩
  dsimp only at habL habR he hinv hh hp hcka hpp
  have hAB : esL.g.epoch .A = esL.g.epoch .B := hpp.synced_of_sendsIn hsends
  have hepO_eq : esL.g.epoch P.other = ep := by cases P <;> simp [Party.other, ep, hAB]
  have he₁ : eraseSt s₁L = eraseSt s₁R := by
    rcases eraseSt_epMgmt_some he hepL with ⟨s₁R', hepR', he₁, -, -⟩
    rw [hepR] at hepR'; injection hepR' with hepR'; exact hepR' ▸ he₁
  have hstL_s₁ := epMgmt_st hepL; have hstR_s₁ := epMgmt_st hepR
  have hep_s₁ : ∀ Q, s₁L.epoch Q = if Q = P then ep + 1 else esL.g.epoch Q := fun Q => by
    rw [epMgmt_sendsIn_true hsends hepL]; dsimp only
    by_cases hQP : Q = P <;> simp [hQP, ep]
  have hrec_eq : recR = recL := by simp [recL, recR, eraseSt_epoch he₁, eraseSt_idx he₁]
  rcases hp P with ⟨hidL, hidR, _, _, _, _, hvR, _, _⟩
  refine ⟨habL, habR, hrec_eq ▸ eraseSt_record he₁ Δ2 P st'L st'R recL isChall,
    (hinv.epMgmt hepL).record (by simp [recL, hdr, hep_s₁ P]), rfl, ?_, ?_, ?_⟩
  · intro Q; change PartyRel13U Δcka tL Q (s₁L.epoch Q) _ _; rw [hep_s₁ Q]; simp only [SM.GameState.record]
    by_cases hQP : Q = P
    · subst Q; simp only [↓reduceIte, Function.update_self]
      exact ⟨by simp [st'L, hstL_s₁, hidL], by simp [st'R, hstR_s₁, hidR], rfl, rfl, rfl, rfl,
        by simp [st'L, st'R, hstL_s₁, hstR_s₁, hvR], rfl, γ', rfl, hγR'⟩
    · simp [hQP, hstL_s₁, hstR_s₁]; exact hp Q
  · refine ⟨hcs_b, fun Q htL hlt => ?_⟩
    change s₁L.epoch Q < _ at hlt; rw [hep_s₁ Q] at hlt
    change ((s₁L.record _ _ _ _ _).st Q).γ = _ ∧ csR'.epoch Q = s₁L.epoch Q; rw [hep_s₁ Q]
    simp only [SM.GameState.record]
    by_cases hQP : Q = P
    · subst Q; simp only [↓reduceIte, Function.update_self] at hlt ⊢
      rcases hcs_P htL hlt with ⟨h1, h2⟩; exact ⟨by simp [st'L, h1], h2⟩
    · have hQO : Q = P.other := by cases P <;> cases Q <;> simp [Party.other] at hQP ⊢
      subst hQO; simp only [hQP, ↓reduceIte, Function.update_of_ne hQP, hstL_s₁] at hlt ⊢
      rcases hcka.2 P.other htL hlt with ⟨h1, h2⟩; rcases hcs_O htL hlt with ⟨h3, h4⟩
      exact ⟨h3.symm ▸ h1, h4.trans h2⟩
  · refine ⟨fun t' ht' => ?_, Or.inr ⟨P, ep, Tc, Ik, hsends, ?_, ?_, by simp [h'], hcs_last⟩⟩
    · have hmax : max (s₁L.epoch .A) (s₁L.epoch .B) = ep + 1 := by
        rw [hep_s₁ .A, hep_s₁ .B]; cases P <;> simp [ep, hAB]
      change t' > max (s₁L.epoch .A) (s₁L.epoch .B) at ht'; rw [hmax] at ht'
      simp only [h', Function.update_of_ne (show t' ≠ ep + 1 by omega)]
      apply hpp.1; cases P <;> simp [ep, hAB] at ht' ⊢ <;> omega
    · change s₁L.epoch P = _; rw [hep_s₁ P]; simp
    · change s₁L.epoch P.other = _; rw [hep_s₁ P.other]
      have hOP : P.other ≠ P := by cases P <;> decide
      simp [hOP, hepO_eq]

theorem runHM_hooksCKAU_startSend_some (mo : Mode) (ctx : Ctx (Option Γ) T Sig SS RS M E)
    (P : Party) (t : ℕ) (γ : Γ) (σ : Sig) (rcoins : Option CCoins) (h : CKAUState T I K)
    (oimpl : QueryImpl (CKA.spec Γ CCoins T I) (StateT GS ProbComp)) (cs : GS) :
    runHM oimpl ((Hk mo).startSend ctx P t (some γ) σ rcoins) h cs =
      (match rcoins with | some c => pure c | none => ($ᵗ CCoins : ProbComp CCoins)) >>= fun c =>
        startSendRes prng fs t mo.tStar (some (cka.send γ c).1) (cka.send γ c).2.1
          (cka.send γ c).2.2 σ h cs := by
  dsimp only [hooksCKAU, startSendRes]
  cases rcoins with
  | some c =>
    by_cases ht : t = mo.tStar <;>
      simp [ht, cacheCU, runHM_bind, runHM_get, runHM_modify, runHM_sampleT, runHM_pure,
        map_eq_bind_pure_comp, bind_assoc]
  | none =>
    rw [runHM_bind, runHM_get, pure_bind]; dsimp only
    rw [runHM_bind, runHM_sampleT, bind_map_left]; refine bind_congr fun c => ?_; dsimp only
    by_cases ht : t = mo.tStar <;>
      simp [ht, cacheCU, runHM_bind, runHM_modify, runHM_sampleT, runHM_pure,
        map_eq_bind_pure_comp, bind_assoc]

theorem runHM_hooksCKAU_none_tail (mo : Mode) (P : Party) (t : ℕ)
    (T' : T) (Ik : I) (γ' : Γ) (σ : Sig) (h : CKAUState T I K) (cs' : GS)
    (hst : cs'.st P = γ') (hep : cs'.epoch P = t) :
    runHM (oI mo.tH)
      (do
        cacheCU t (T', Ik)
        let p := prng.up σ Ik
        let (kEpoch, kOpt1) ←
          if t = mo.tStar then do let kU ← StateT.lift (sampleT K); pure (kU, some kU)
          else pure (p.2, h.2)
        modify fun s => (s.1, kOpt1)
        if mo.tH + Δcka ≤ t then
          match ← StateT.lift (CKA.corrQuery P) with
          | none => return none
          | some γ => return some (some γ, T', p.1, fs.initSender kEpoch)
        else return some (none, T', p.1, fs.initSender kEpoch)) h cs' =
      startSendRes prng fs t mo.tStar (if decide (mo.tH + Δcka ≤ t) then some γ' else none)
        T' Ik σ h cs' := by
  dsimp only [startSendRes]
  by_cases hfin : mo.tH + Δcka ≤ t
  · have hfinished : cs'.finished Δcka mo.tH P = true := by unfold CKA.GameState.finished; rw [hep]; simp [hfin]
    by_cases ht : t = mo.tStar
    · subst ht; simp [hfin, cacheCU, runHM_bind, runHM_modify, runHM_sampleT, runHM_liftCU_corr,
        hfinished, hst, runHM_pure, map_eq_bind_pure_comp, bind_assoc]
    · simp [ht, hfin, cacheCU, runHM_bind, runHM_modify, runHM_liftCU_corr, hfinished, hst, runHM_pure]
  · by_cases ht : t = mo.tStar
    · subst ht; simp [hfin, cacheCU, runHM_bind, runHM_modify, runHM_sampleT, runHM_pure,
        map_eq_bind_pure_comp, bind_assoc]
    · simp [ht, hfin, cacheCU, runHM_bind, runHM_modify, runHM_pure, map_eq_bind_pure_comp]

theorem evalEng2_sendCore_13U {b : Bool}
    {s₁L s₁R : Ctx (Option Γ) T Sig SS RS M E}
    (P : Party) (m : M) (pair : Option (M × M)) (rcoins : Option CCoins) (isChall : Bool)
    {k : Option (Header T × E) → OracleComp SMS Bool} {esL esR : ES} {csL csR : GS}
    (hs : Sync13U Δcka tL (esL, csL) (esR, csR))
    (hepL : esL.g.epMgmt Δ2 qep P rcoins.isSome = some s₁L)
    (hepR : esR.g.epMgmt Δ2 qep P rcoins.isSome = some s₁R)
    (hldR : Policy.leakDoom (p13 tL tStar) esL.g s₁L = false)
    (hvg : lastLeakGuessAdmissible Δ2 tL tStar = true)
    (ih : ∀ ans sL' sR', SyncOrDoom13U Δcka tL tStar sL' sR' →
      DEq (eL13 tL tStar b (k ans) sL') (eR13 tL tStar b (k ans) sR')) :
    DEq (runEM (oI 0) (sendCore (Hk (m13 none tStar)) Δ2 s₁L P m pair rcoins isChall)
          (esL, csL) >>= fun r => eL13 tL tStar b (k r.1) r.2)
        (runEM (oI (healEpoch tL)) (sendCore (Hk (m13 tL tStar)) Δ2 s₁R P m pair rcoins isChall)
          (esR, csR) >>= fun r => eR13 tL tStar b (k r.1) r.2) := by
  have hinv := hs.2.2.2.1; have hh := hs.2.2.2.2.1; have hp := hs.2.2.2.2.2.1
  have hcka := hs.2.2.2.2.2.2.1; have hpp := hs.2.2.2.2.2.2.2
  dsimp only at hinv hh hp hcka hpp
  have hstL_s₁ := epMgmt_st hepL; have hstR_s₁ := epMgmt_st hepR
  rcases hp P with ⟨hidL, hidR, htcurL, htcurR, hroot, hvS, hvR, hTcur, γ, hγL, hγR⟩
  by_cases hsends : P.sendsIn (esL.g.epoch P + 1) = false
  · rw [runEM_sendCore_sendsIn_false (oI 0) _ fs (fun _ _ _ _ _ _ _ => rfl) Δ2 s₁L P m pair rcoins isChall esL csL
          (by rw [hstL_s₁, hidL, htcurL]; exact hsends),
        runEM_sendCore_sendsIn_false (oI (healEpoch tL)) _ fs (fun _ _ _ _ _ _ _ => rfl) Δ2 s₁R P m pair rcoins isChall esR csR
          (by rw [hstR_s₁, hidR, htcurR]; exact hsends), pure_bind, pure_bind]
    simp only [hstL_s₁, hstR_s₁, htcurL, htcurR, hTcur, hvS]
    cases hvSP : (esR.g.st P).vS <;>
      exact ih _ _ _ (Or.inl (sync13U_after_same_send P m _ rcoins isChall _ _ hs hepL hepR hsends rfl
        ⟨hidL, hidR, by simp [htcurL], by simp [htcurR], hroot, by simp [hvS], hvR, by simp [hTcur], γ, hγL, hγR⟩ rfl))
  · have hsends_t : P.sendsIn (esL.g.epoch P + 1) = true := Bool.eq_true_of_not_eq_false hsends
    set ep := esL.g.epoch P with hep_def
    have hL_sc := runEM_sendCore_sendsIn_true (oI 0) (Hk ⟨false, none, tStar⟩) fs
      (fun _ _ _ _ _ _ _ => rfl) Δ2 s₁L P m pair rcoins isChall esL csL
      (by rw [hstL_s₁, hidL, htcurL]; exact hsends_t)
    rw [hL_sc, runEM_sendCore_sendsIn_true (oI (healEpoch tL)) (Hk ⟨false, tL, tStar⟩) fs
      (fun _ _ _ _ _ _ _ => rfl) Δ2 s₁R P m pair rcoins isChall esR csR
      (by rw [hstR_s₁, hidR, htcurR]; exact hsends_t), bind_assoc, bind_assoc]
    simp only [hstL_s₁, hstR_s₁, htcurL, htcurR, hγL, ← hroot, ← hh]
    have dispatch : ∀ (c : CCoins) (γR' : Option Γ) (csR' : GS)
        (fL fR : (Option (Option Γ × T × Sig × SS) × CKAUState T I K) × GS → ProbComp Bool),
        (∀ (kEp : K) (kOpt1 : Option K),
          let out := cka.send γ c
          let p := prng.up (esL.g.st P).root out.2.2
          let h' : CKAUState T I K := ({ cache := Function.update esL.h.1.cache (ep + 1) (some out.2) }, kOpt1)
          DEq (fL ((some (some out.1, out.2.1, p.1, fs.initSender kEp), h'), csL))
              (fR ((some (γR', out.2.1, p.1, fs.initSender kEp), h'), csR'))) →
        DEq (startSendRes prng fs (ep + 1) tStar (some (cka.send γ c).1) (cka.send γ c).2.1
              (cka.send γ c).2.2 (esL.g.st P).root esL.h csL >>= fL)
            (startSendRes prng fs (ep + 1) tStar γR' (cka.send γ c).2.1
              (cka.send γ c).2.2 (esL.g.st P).root esL.h csR' >>= fR) := fun c γR' csR' fL fR hf => by
      dsimp only [startSendRes]
      by_cases ht : ep + 1 = tStar
      · simp only [ht, ↓reduceIte, bind_map_left]
        exact DEq.bind_right ($ᵗ K) fun kU => by simpa only [ht] using hf kU (some kU)
      · simp only [ht, ↓reduceIte, pure_bind]
        exact hf (prng.up (esL.g.st P).root (cka.send γ c).2.2).2 esL.h.2
    by_cases hγc : (tL.isNone || decide (healEpoch tL + Δcka ≤ ep)) = true
    · have hγR_some : (esR.g.st P).γ = some γ := by rw [hγR]; simp [hγc]
      have hγc' : (tL.isNone || decide (healEpoch tL + Δcka ≤ ep + 1)) = true := by
        rcases Bool.or_eq_true_iff.mp hγc with h1 | h2
        · simp [h1]
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (by have := decide_eq_true_eq.mp h2; omega)))
      rw [hγR_some, runHM_hooksCKAU_startSend_some, runHM_hooksCKAU_startSend_some]
      simp only [bind_assoc, Mode.tStar]
      refine DEq.bind_right _ fun c => dispatch c (some (cka.send γ c).1) csR _ _ fun kEp kOpt1 => ?_
      dsimp only; rw [pure_bind, pure_bind]
      have hsync := sync13U_after_new_send (prng := prng) (fs := fs) (qep := qep) P m rcoins isChall
        (cka.send γ c).2.1 (cka.send γ c).2.2 kEp kOpt1 (cka.send γ c).1 (some (cka.send γ c).1) csR
        hs hepL hepR hsends_t (by rw [← hep_def]; simp [hγc']) hcka.1
        (fun htL hlt => by cases tL with
          | none => simp at htL
          | some l => simp [decide_eq_false (by omega : ¬(healEpoch (some l) + Δcka ≤ ep))] at hγc)
        (fun _ _ => ⟨rfl, rfl⟩)
        (fun htL hlt => by cases tL with
          | none => simp at htL
          | some l => simp [decide_eq_false (by omega : ¬(healEpoch (some l) + Δcka ≤ ep))] at hγc)
      exact ih _ _ _ (Or.inl (by simpa only [hstL_s₁, hstR_s₁] using hsync))
    · rcases (by cases tL with
        | none => simp at hγc
        | some l => simp only [Option.isNone_some, Bool.false_or, decide_eq_true_eq, not_le] at hγc
                    exact ⟨l, rfl, hγc⟩ : ∃ l, tL = some l ∧ ep < healEpoch (some l) + Δcka) with ⟨l, rfl, hunh⟩
      have hγR_none : (esR.g.st P).γ = none := by
        rw [hγR]; simp [decide_eq_false (by omega : ¬(healEpoch (some l) + Δcka ≤ ep))]
      rw [hγR_none]
      have hAB : esL.g.epoch .A = esL.g.epoch .B := hpp.synced_of_sendsIn (hep_def ▸ hsends_t)
      have hepO_eq : esL.g.epoch P.other = ep := by cases P <;> simp [Party.other, hep_def, hAB]
      have hcsP := hcka.2 P rfl (hep_def ▸ hunh); have hcsO := hcka.2 P.other rfl (hepO_eq ▸ hunh)
      have hcsγ : csR.st P = γ := Option.some.inj (hcsP.1.symm.trans hγL)
      have hcanS : csR.canSend P = true := by
        unfold CKA.GameState.canSend; rw [hcsP.2, hcsO.2, hepO_eq, ← hep_def]; simp [hsends_t]
      have hOP : P.other ≠ P := by cases P <;> decide
      have mkS := fun (c : CCoins) (kEp : K) (kOpt1 : Option K) =>
        sync13U_after_new_send (prng := prng) (fs := fs) (qep := qep) P m rcoins isChall
          (cka.send γ c).2.1 (cka.send γ c).2.2 kEp kOpt1 (cka.send γ c).1
          (if decide (healEpoch (some l) + Δcka ≤ ep + 1) then some (cka.send γ c).1 else none)
          (csR.afterSend P (cka.send γ c).1 (cka.send γ c).2.1) hs hepL hepR hsends_t
          (by rw [← hep_def]; simp) hcka.1
          (fun _ _ => by simp [CKA.GameState.afterSend, hcsP.2])
          (fun _ _ => by simp [CKA.GameState.afterSend, Function.update_of_ne hOP])
          (fun _ _ => by simp [CKA.GameState.afterSend, hcsP.2])
      cases rcoins with
      | some c =>
        by_cases hbad_ok : ep + 1 + 2 ≤ healEpoch (some l)
        · rw [runHM_hooksCKAU_startSend_some]; simp only [pure_bind, Mode.tStar]
          have hR_bad : runHM (oI (healEpoch (some l)))
              ((Hk (m13 (some l) tStar)).startSend s₁R P (ep + 1) none (esL.g.st P).root (some c))
              esL.h csR = startSendRes prng fs (ep + 1) tStar
                (if decide (healEpoch (some l) + Δcka ≤ ep + 1) then some (cka.send γ c).1 else none)
                (cka.send γ c).2.1 (cka.send γ c).2.2 (esL.g.st P).root esL.h
                (csR.afterSend P (cka.send γ c).1 (cka.send γ c).2.1) := by
            dsimp only [hooksCKAU]; rw [runHM_bind, runHM_get, pure_bind]; dsimp only
            rw [runHM_bind, runHM_liftCU_sendBad]
            simp only [hcanS, hcsP.2, ← hep_def, decide_eq_true hbad_ok, Bool.not_true, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, hcsγ, pure_bind]
            exact runHM_hooksCKAU_none_tail (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (m13 (some l) tStar) P (ep + 1)
              (cka.send γ c).2.1 (cka.send γ c).2.2 (cka.send γ c).1 (esL.g.st P).root esL.h
              (csR.afterSend P (cka.send γ c).1 (cka.send γ c).2.1)
              (by simp [CKA.GameState.afterSend]) (by simp [CKA.GameState.afterSend, hcsP.2, ← hep_def])
          rw [hR_bad]
          exact dispatch c _ _ _ _ fun kEp kOpt1 => by
            dsimp only; rw [pure_bind, pure_bind]
            exact ih _ _ _ (Or.inl (by simpa only [hstL_s₁, hstR_s₁] using mkS c kEp kOpt1))
        · have hvh : healEpoch (some l) + Δcka ≤ tStar := by
            rcases validGuess_healed hvg with h0 | ⟨l', heq, _, hle⟩
            · contradiction
            · cases heq; exact hle
          have hmL := missedTL_of_bad_send hinv hAB hsends_t hepL hldR hvh hunh (by simp [healEpoch] at hbad_ok; omega)
          have hR_none : runHM (oI (healEpoch (some l)))
              ((Hk (m13 (some l) tStar)).startSend s₁R P (ep + 1) none (esL.g.st P).root (some c))
              esL.h csR = pure ((none, esL.h), csR) := by
            dsimp only [hooksCKAU, m13, Mode.tH]; rw [runHM_bind, runHM_get, pure_bind]; dsimp only
            rw [runHM_bind, runHM_liftCU_sendBad]
            simp [hcanS, hcsP.2, ← hep_def, decide_eq_false hbad_ok, runHM_pure]
          simp only [hstL_s₁, htcurL, hγL] at hL_sc
          rw [← bind_assoc, ← hL_sc, hR_none, pure_bind]; dsimp only; rw [pure_bind]
          exact (evalEng2_sendCore_of_doom13U (Or.inl hmL)).trans (evalEng2_doom13U (Or.inl (Or.inl rfl))).symm
      | none =>
        have hq := runHM_liftCU_sendOrChall_false (cka := cka) (Δcka := Δcka) (healEpoch (some l)) P (ep + 1)
          esL.h csR hcka.1 hcanS (by rw [hcsP.2, ← hep_def])
        have hR_none : runHM (oI (healEpoch (some l)))
            ((Hk (m13 (some l) tStar)).startSend s₁R P (ep + 1) none (esL.g.st P).root none) esL.h csR =
            ($ᵗ CCoins : ProbComp CCoins) >>= fun c =>
              startSendRes prng fs (ep + 1) tStar
                (if decide (healEpoch (some l) + Δcka ≤ ep + 1) then some (cka.send γ c).1 else none)
                (cka.send γ c).2.1 (cka.send γ c).2.2 (esL.g.st P).root esL.h
                (csR.afterSend P (cka.send γ c).1 (cka.send γ c).2.1) := by
          unfold hooksCKAU; rw [runHM_bind, runHM_get, pure_bind]; dsimp only
          have hlift : ∀ {α β : Type} (c : Prop) [Decidable c]
              (a b : Engine.HM (CKA.spec Γ CCoins T I) (CKAUState T I K) α)
              (f : α → Engine.HM (CKA.spec Γ CCoins T I) (CKAUState T I K) β),
              (if c then a >>= f else b >>= f) = (if c then a else b) >>= f := fun _ _ _ _ _ => by split_ifs <;> rfl
          rw [hlift, runHM_bind]
          change runHM (oI (healEpoch (some l)))
            (if ep + 1 = healEpoch (some l) then StateT.lift (CKA.challQuery P) else StateT.lift (CKA.sendQuery P))
            esL.h csR >>= _ = _
          rw [hq, bind_map_left]
          refine bind_congr fun c => ?_; dsimp only; rw [hcsγ]
          exact runHM_hooksCKAU_none_tail (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (m13 (some l) tStar) P (ep + 1)
            (cka.send γ c).2.1 (cka.send γ c).2.2 (cka.send γ c).1 (esL.g.st P).root esL.h
            (csR.afterSend P (cka.send γ c).1 (cka.send γ c).2.1)
            (by simp [CKA.GameState.afterSend]) (by simp [CKA.GameState.afterSend, hcsP.2, ← hep_def])
        rw [runHM_hooksCKAU_startSend_some, hR_none]; simp only [bind_assoc, Mode.tStar]
        exact DEq.bind_right ($ᵗ CCoins) fun c => dispatch c _ _ _ _ fun kEp kOpt1 => by
          dsimp only; rw [pure_bind, pure_bind]
          exact ih _ _ _ (Or.inl (by simpa only [hstL_s₁, hstR_s₁] using mkS c kEp kOpt1))

theorem evalEng2_after_epMgmt_13U {b : Bool}
    {s₁L s₁R : Ctx (Option Γ) T Sig SS RS M E} (P : Party) (m : M)
    (pair : Option (M × M)) (rcoins : Option CCoins) (isChall : Bool)
    {k : Option (Header T × E) → OracleComp SMS Bool} {esL esR : ES} {csL csR : GS}
    (hs : Sync13U Δcka tL (esL, csL) (esR, csR))
    (hepL : esL.g.epMgmt Δ2 qep P rcoins.isSome = some s₁L)
    (hepR : esR.g.epMgmt Δ2 qep P rcoins.isSome = some s₁R)
    (he₁ : eraseSt s₁L = eraseSt s₁R) (hvg : lastLeakGuessAdmissible Δ2 tL tStar = true)
    (ih : ∀ ans sL' sR', SyncOrDoom13U Δcka tL tStar sL' sR' →
      DEq (eL13 tL tStar b (k ans) sL') (eR13 tL tStar b (k ans) sR')) :
    DEq (runEM (oI 0) (if (πU tStar).leakDoom esL.g s₁L then (do abortE; pure none)
            else sendCore (Hk (m13 none tStar)) Δ2 s₁L P m pair rcoins isChall) (esL, csL) >>=
            fun r => eL13 tL tStar b (k r.1) r.2)
        (runEM (oI (healEpoch tL)) (if Policy.leakDoom (p13 tL tStar) esR.g s₁R then (do abortE; pure none)
            else sendCore (Hk (m13 tL tStar)) Δ2 s₁R P m pair rcoins isChall) (esR, csR) >>=
            fun r => eR13 tL tStar b (k r.1) r.2) := by
  rw [← eraseSt_leakDoom hs.2.2.1 he₁ (p13 tL tStar)]
  by_cases hldL : (πU tStar).leakDoom esL.g s₁L = true
  · have hldR := leakDoom_polUni_imp hvg _ _ hldL
    simp only [hldL, hldR, ↓reduceIte, runEM_abort_pure, pure_bind]
    exact ih none _ _ (Or.inr ⟨Or.inl (Or.inl rfl), Or.inl rfl⟩)
  · have hldL_f : (πU tStar).leakDoom esL.g s₁L = false := Bool.eq_false_iff.mpr hldL
    simp only [hldL_f, Bool.false_eq_true, ↓reduceIte]
    by_cases hldR : Policy.leakDoom (p13 tL tStar) esL.g s₁L = true
    · simp only [hldR, ↓reduceIte, runEM_abort_pure, pure_bind]
      exact (evalEng2_sendCore_of_doom13U (Or.inr (hasLeakAbove_of_leakDoom_diff esL.g s₁L hldL_f hldR))).trans
        (evalEng2_doom13U (Or.inl (Or.inl rfl))).symm
    · have hldR_f : Policy.leakDoom (p13 tL tStar) esL.g s₁L = false := Bool.eq_false_iff.mpr hldR
      simp only [hldR_f, Bool.false_eq_true, ↓reduceIte]
      exact evalEng2_sendCore_13U P m pair rcoins isChall hs hepL hepR hldR_f hvg ih

theorem evalEng2_sync13U {b : Bool}
    (oa : OracleComp SMS Bool) {sL sR : ES × GS}
    (hvg : lastLeakGuessAdmissible Δ2 tL tStar = true)
    (hsd : SyncOrDoom13U Δcka tL tStar sL sR) :
    DEq (eL13 tL tStar b oa sL) (eR13 tL tStar b oa sR) := by
  induction oa using OracleComp.inductionOn generalizing sL sR with
  | pure b' =>
    rcases hsd with hs | ⟨hdL, hdR⟩
    · rw [evalEng2_pure, evalEng2_pure]
      simp only [privOutP, hs.1, hs.2.1, eraseSt_canon hs.2.2.1 tStar]; exact DEq.refl _
    · rw [evalEng2_pure, evalEng2_pure,
        privOutP_of_doom13U Δ2 (p13 tL tStar) b b' sL.1 hdL,
        privOutP_of_doom Δ2 (p13 tL tStar) b b' sR.1 hdR]
  | query_bind q k ih =>
    rcases hsd with hs | ⟨hdL, hdR⟩
    · rw [evalEng2_query_bind, evalEng2_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq]
      rcases q with n | ⟨⟨⟨⟨⟨P, m, rcoins⟩ | ⟨P, m₀, m₁, rcoins⟩⟩ | qd⟩ | qi⟩ | P⟩
      · change DEq (runEM (oI 0) (coinsE n) sL >>= _) (runEM (oI (healEpoch tL)) (coinsE n) sR >>= _)
        simp only [runEM_coinsE, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        exact DEq.bind_right _ fun x => ih x (Or.inl hs)
      · rcases sL with ⟨esL, csL⟩; rcases sR with ⟨esR, csR⟩
        have he := hs.2.2.1
        change DEq (runEM (oI 0) (transmitE (Hk (m13 none tStar)) Δ2 qep (πU tStar) ⟨P, m, rcoins⟩) (esL, csL) >>= _)
          (runEM (oI (healEpoch tL)) (transmitE (Hk (m13 tL tStar)) Δ2 qep (p13 tL tStar) ⟨P, m, rcoins⟩) (esR, csR) >>= _)
        unfold transmitE; dsimp only
        rw [runEM_bind, runEM_get, pure_bind, runEM_bind, runEM_get, pure_bind]; dsimp only
        rw [hs.1, hs.2.1, Bool.false_or, Bool.false_or, (eraseSt_win he).symm]
        by_cases hw : esL.g.win = true
        · simp only [hw, ↓reduceIte, runEM_pure, pure_bind]; exact ih none (Or.inl hs)
        · simp only [hw, Bool.false_eq_true, ↓reduceIte]
          cases hepL : esL.g.epMgmt Δ2 qep P rcoins.isSome with
          | none => rw [eraseSt_epMgmt_none he hepL]; simp only [runEM_pure, pure_bind]; exact ih none (Or.inl hs)
          | some s₁L =>
            rcases eraseSt_epMgmt_some he hepL with ⟨s₁R, hepR, he₁, -, -⟩; rw [hepR]; dsimp only
            exact evalEng2_after_epMgmt_13U P m none rcoins false hs hepL hepR he₁ hvg fun a _ _ h => ih a h
      · rcases sL with ⟨esL, csL⟩; rcases sR with ⟨esR, csR⟩
        have he := hs.2.2.1
        change DEq (runEM (oI 0) (challE (Hk (m13 none tStar)) Δ2 qep (Config.priv tStar) (πU tStar) ⟨P, m₀, m₁, rcoins⟩) (esL, csL) >>= _)
          (runEM (oI (healEpoch tL)) (challE (Hk (m13 tL tStar)) Δ2 qep (Config.priv tStar) (p13 tL tStar) ⟨P, m₀, m₁, rcoins⟩) (esR, csR) >>= _)
        unfold challE; dsimp only
        rw [runEM_bind, runEM_get, pure_bind, runEM_bind, runEM_get, pure_bind]; dsimp only
        rw [hs.1, hs.2.1, Bool.false_or, Bool.false_or, (eraseSt_win he).symm]
        by_cases hw : esL.g.win = true
        · simp only [hw, ↓reduceIte, runEM_pure, pure_bind]; exact ih none (Or.inl hs)
        · simp only [hw, Bool.false_eq_true, ↓reduceIte]
          cases hepL : esL.g.epMgmt Δ2 qep P rcoins.isSome with
          | none => rw [eraseSt_epMgmt_none he hepL]; simp only [runEM_pure, pure_bind]; exact ih none (Or.inl hs)
          | some s₁L =>
            rcases eraseSt_epMgmt_some he hepL with ⟨s₁R, hepR, he₁, -, -⟩; rw [hepR]; dsimp only
            have hep_eq : s₁R.epoch P = s₁L.epoch P := (congrFun (eraseSt_epoch he₁) P).symm
            rw [(eraseSt_safeCh he₁ Δ2 P).symm,
              show (Config.priv (Msg := M) tStar).challAllowedIn (s₁R.epoch P) =
                (Config.priv (Msg := M) tStar).challAllowedIn (s₁L.epoch P) from congrArg _ hep_eq,
              show (Config.priv (Msg := M) tStar).challMsg (s₁R.epoch P) =
                (Config.priv (Msg := M) tStar).challMsg (s₁L.epoch P) from congrArg _ hep_eq]
            by_cases hguard : (!(s₁L.safeCh Δ2 P) || !((Config.priv (Msg := M) tStar).challAllowedIn (s₁L.epoch P))) = true
            · simp only [hguard, ↓reduceIte, runEM_pure, pure_bind]; exact ih none (Or.inl hs)
            · simp only [hguard, Bool.false_eq_true, ↓reduceIte]; rw [(eraseSt_b he).symm]
              exact evalEng2_after_epMgmt_13U P
                (((Config.priv (Msg := M) tStar).challMsg (s₁L.epoch P)).getD (if esL.g.b then m₁ else m₀))
                (some (m₀, m₁)) rcoins true hs hepL hepR he₁ hvg fun a _ _ h => ih a h
      · rcases runEM_deliverE_13U (cka := cka) (prng := prng) (fs := fs) (tStar := tStar) qd hs with
          ⟨out, sL', sR', hL, hR, hs'⟩
        change DEq (runEM (oI 0) (deliverE (Hk (m13 none tStar)) fs.maxSkip (Config.priv tStar) qd) sL >>= _)
          (runEM (oI (healEpoch tL)) (deliverE (Hk (m13 tL tStar)) fs.maxSkip (Config.priv tStar) qd) sR >>= _)
        rw [hL, hR, pure_bind, pure_bind]; exact ih out (Or.inl hs')
      · rcases runEM_injectE_13U (cka := cka) (prng := prng) (fs := fs) (qep := qep) (tStar := tStar) qi hs with
          ⟨out, sL', sR', hL, hR, hs'⟩
        change DEq (runEM (oI 0) (injectE (Hk (m13 none tStar)) Δ2 qep (Config.priv tStar) qi) sL >>= _)
          (runEM (oI (healEpoch tL)) (injectE (Hk (m13 tL tStar)) Δ2 qep (Config.priv tStar) qi) sR >>= _)
        rw [hL, hR, pure_bind, pure_bind]; exact ih out (Or.inl hs')
      · exact evalEng2_corrE_13U P k hs hvg ih
    · exact (evalEng2_doom13U hdL).trans (evalEng2_doom13U (Or.inl hdR)).symm

end WithTL13

theorem runHM_initCKAU_none (tH tStar : ℕ) (cs : GS) :
    runHM (oI tH) (initCKAU cka prng fs lam (m13 none tStar)) ({}, none) cs =
      ($ᵗ KR : ProbComp KR) >>= fun kr => ($ᵗ KC : ProbComp KC) >>= fun kc =>
        let out := prng.up (prng.init kr) lam
        pure ((some (mkParties (some (cka.initA kc)) (some (cka.initB kc)) out.1
          (fs.initSender out.2) (fs.initReceiver out.2)), ({}, none)), cs) := by
  unfold runHM initCKAU
  change (simulateQ (outerFull (oI tH))
    ((initCKA cka prng fs lam (m13 none tStar)).run {} >>= fun x => pure (x.1, (x.2, none)))).run cs = _
  simp only [initCKA, m13, StateT.run_bind, StateT.run_lift, StateT.run_pure,
    simulateQ_bind, simulateQ_pure, simulateQ_outerFull_sampleT, bind_map_left, bind_assoc, pure_bind]

theorem runHM_initCKAU_some (tH l tStar : ℕ) (cs : GS) :
    runHM (oI tH) (initCKAU cka prng fs lam (m13 (some l) tStar)) ({}, none) cs =
      ($ᵗ KR : ProbComp KR) >>= fun kr =>
        let out := prng.up (prng.init kr) lam
        pure ((some (mkParties none none out.1 (fs.initSender out.2) (fs.initReceiver out.2)),
          ({}, none)), cs) := by
  unfold runHM initCKAU
  change (simulateQ (outerFull (oI tH))
    ((initCKA cka prng fs lam (m13 (some l) tStar)).run {} >>= fun x => pure (x.1, (x.2, none)))).run cs = _
  simp only [initCKA, m13, StateT.run_bind, StateT.run_lift, StateT.run_pure,
    simulateQ_bind, simulateQ_pure, simulateQ_outerFull_sampleT, bind_map_left, bind_assoc, pure_bind]

theorem branch_engRun_eq (tH : ℕ) (mo : Mode) (π_eng π_out : Policy) (tStar : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    CKA.branch cka Δcka tH false
      (show CKA.Adversary Γ CCoins T I from
        show CKA.AdversaryComp Γ CCoins T I Bool from do
          let b ← sampleT Bool
          match ← Engine.engRun (Hk mo) (2 + Δcka) qep fs.maxSkip
              (Config.priv tStar) π_eng (initCKAU cka prng fs lam mo) ({}, none) b A with
          | none => sampleT Bool
          | some (b', es) => Engine.privOut (2 + Δcka) π_out b b' es) =
      (($ᵗ KC : ProbComp KC) >>= fun kc_game => ($ᵗ Bool : ProbComp Bool) >>= fun b =>
        runHM (oI tH) (initCKAU cka prng fs lam mo) ({}, none) (CKA.initState cka kc_game false) >>= fun x =>
        match x.1.1 with
        | none => ($ᵗ Bool : ProbComp Bool)
        | some (vA, vB) =>
          let g : Ctx (Option Γ) T Sig SS RS M E := { st := fun P => match P with | .A => vA | .B => vB, b }
          evalEng2 (oI tH) (Hk mo) (2 + Δcka) qep fs.maxSkip (Config.priv tStar) π_eng π_out b A
            ({ g, h := x.1.2 }, x.2)) := by
  refine bind_congr fun kc_game => ?_
  change Prod.fst <$> (simulateQ (outerFull (oI tH)) _).run (CKA.initState cka kc_game false) = _
  simp only [engRun, simulateQ_bind, StateT.run_bind, bind_assoc,
    simulateQ_outerFull_sampleT, bind_map_left, map_bind, runHM]
  refine bind_congr fun b => bind_congr fun ⟨⟨vs, h⟩, os₁⟩ => ?_
  cases vs with
  | none => simp [simulateQ_outerFull_sampleT]
  | some p =>
    rcases p with ⟨vA, vB⟩
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, pure_bind, bind_assoc]
    change (do
      let r ← (simulateQ (outerFull (oI tH))
        ((simulateQ (implE (Hk mo) (2 + Δcka) qep fs.maxSkip (Config.priv tStar) π_eng) A).run
          { g := _, h })).run os₁
      Prod.fst <$> (simulateQ (outerFull (oI tH))
        (privOut (2 + Δcka) π_out b r.1.1 r.1.2)).run r.2) = _
    simp only [evalEng2, runEM, bind_map_left]
    exact bind_congr fun r => simulateQ_outerFull_privOut (oI tH) (2 + Δcka) π_out b r.1.1 r.1.2 r.2

theorem init_sync13U (tL : Option ℕ) (b : Bool) (kr : KR) (kcL kc : KC) :
    let out := prng.up (prng.init kr) lam
    let γAR : Option Γ := if tL.isNone then some (cka.initA kc) else none
    let γBR : Option Γ := if tL.isNone then some (cka.initB kc) else none
    let pL := mkParties (T := T) (some (cka.initA kc)) (some (cka.initB kc)) out.1
      (fs.initSender out.2) (fs.initReceiver out.2)
    let pR := mkParties (T := T) γAR γBR out.1 (fs.initSender out.2) (fs.initReceiver out.2)
    let gL : Ctx (Option Γ) T Sig SS RS M E := { st := fun P => match P with | .A => pL.1 | .B => pL.2, b }
    let gR : Ctx (Option Γ) T Sig SS RS M E := { st := fun P => match P with | .A => pR.1 | .B => pR.2, b }
    Sync13U Δcka tL
      ({ g := gL, h := (({} : CKAState T I), (none : Option K)) }, CKA.initState cka kcL false)
      ({ g := gR, h := (({} : CKAState T I), (none : Option K)) }, CKA.initState cka kc false) := by
  intro out γAR γBR pL pR gL gR
  refine ⟨rfl, rfl, rfl, ⟨fun _ h => by contradiction, fun _ h => by contradiction⟩, rfl, ?_,
    ⟨rfl, fun P _ _ => by cases P <;> exact ⟨rfl, rfl⟩⟩, ⟨fun _ _ => rfl, Or.inl rfl⟩⟩
  intro P; cases tL <;> cases P <;>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, ?_⟩ <;>
    · dsimp [gL]; simp [gR, pR, mkParties, γAR, γBR, healEpoch]

end SyncAndProof13U

public section

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

theorem branch_redCKAPrivUUniAt_dEq_redCKAPrivU_false
    (_hc : cka.Correct) (tL : Option ℕ) (t : ℕ) (_ht : 0 < t)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    DEq (CKA.branch cka Δcka 0 false
          (redCKAPrivUUniAt cka prng fs lam Δcka qep tL t A))
        (CKA.branch cka Δcka (healEpoch tL) false
          (redCKAPrivU cka prng fs lam Δcka qep tL t A)) := by
  have hLHS : CKA.branch cka Δcka 0 false (redCKAPrivUUniAt cka prng fs lam Δcka qep tL t A) = _ :=
    branch_engRun_eq 0 ⟨false, none, t⟩ (polUni12 Δcka t) ⟨false, tL, t⟩ t A
  have hRHS : CKA.branch cka Δcka (healEpoch tL) false (redCKAPrivU cka prng fs lam Δcka qep tL t A) = _ :=
    branch_engRun_eq (healEpoch tL) ⟨false, tL, t⟩ ⟨false, tL, t⟩ ⟨false, tL, t⟩ t A
  rw [hLHS, hRHS]
  cases tL with
  | none =>
    refine DEq.bind_right ($ᵗ KC) fun kc_game => DEq.bind_right ($ᵗ Bool) fun b => ?_
    rw [runHM_initCKAU_none, runHM_initCKAU_none]; simp only [bind_assoc, pure_bind]
    refine DEq.bind_right ($ᵗ KR) fun kr => DEq.bind_right ($ᵗ KC) fun kc => ?_
    rcases init_sync13U (cka := cka) (prng := prng) (fs := fs) (lam := lam) (Δcka := Δcka)
      none b kr kc_game kc with ⟨h1, h2, h3, h4, h5, h6, -, h8⟩
    exact evalEng2_sync13U A hvg (Or.inl ⟨h1, h2, h3, h4, h5, h6, ⟨rfl, fun _ ht => by simp at ht⟩, h8⟩)
  | some l =>
    let f : Bool → KR → KC → ProbComp Bool := fun b kr kc =>
      let out := prng.up (prng.init kr) lam
      let pR := mkParties (T := T) (none : Option Γ) none out.1
        (fs.initSender out.2) (fs.initReceiver out.2)
      evalEng2 (CKA.oracleImpl cka Δcka (healEpoch (some l)))
        (hooksCKAU cka prng fs Δcka (m13 (some l) t)) (2 + Δcka) qep fs.maxSkip
        (Config.priv t) (p13 (some l) t) (p13 (some l) t) b A
        ({ g := { st := fun P => match P with | .A => pR.1 | .B => pR.2, b }, h := ({}, none) },
          CKA.initState cka kc false)
    have hswap : DEq (($ᵗ KC : ProbComp KC) >>= fun kc => ($ᵗ Bool : ProbComp Bool) >>= fun b =>
          ($ᵗ KR : ProbComp KR) >>= fun kr => f b kr kc)
        (($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ KR : ProbComp KR) >>= fun kr =>
          ($ᵗ KC : ProbComp KC) >>= fun kc => f b kr kc) :=
      (DEq.swap ($ᵗ KC) ($ᵗ Bool) _).trans (DEq.bind_right ($ᵗ Bool) fun _ => DEq.swap ($ᵗ KC) ($ᵗ KR) _)
    refine (DEq.bind_right ($ᵗ KC) fun kc_dummy => ?_).trans
      ((DEq.bind_const ($ᵗ KC) _).trans (hswap.symm.trans ?_))
    · refine DEq.bind_right ($ᵗ Bool) fun b => ?_
      rw [runHM_initCKAU_none]; simp only [bind_assoc, pure_bind]
      exact DEq.bind_right ($ᵗ KR) fun kr => DEq.bind_right ($ᵗ KC) fun kc =>
        evalEng2_sync13U A hvg (Or.inl (init_sync13U (cka := cka) (prng := prng) (fs := fs)
          (lam := lam) (Δcka := Δcka) (some l) b kr kc_dummy kc))
    · refine DEq.bind_right ($ᵗ KC) fun kc => DEq.bind_right ($ᵗ Bool) fun b => ?_
      rw [runHM_initCKAU_some]; simp only [bind_assoc, pure_bind]; exact DEq.refl _

end

end CryptoGames.SM.Construction.PrivL13U

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt -- proof-setup: allow-public-import

/-!
# Shared Forged-Slot Arithmetic, `CompUnhealed`, `LocEpochInv`, and `LocDeadForged`

Per-session invariant `ActiveSessInv ... true` and `mainParOut` are shared from
`BucketFSAuthBridgeHopHalt`.-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux

public section

open scoped ENNReal
open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.SM (GameState Record Pos healedBy ltOpt maxOpt
  lastLeakGuessAdmissible authLosingConditionsAvoided)
open _root_.CryptoGames.SM.Construction (PartyState SchemeAdversary Header healEpoch)
open _root_.CryptoGames.SM.Engine (Ctx VP EState Hooks vSend vRecv deliverE injectE commitE abortE liftH)
open _root_.CryptoGames.SM.Construction.AuthL11 (lImpl nilSpec)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (postLeak
  LocalBucketAuthState implLocalBucketAuthGen bucketAuthCfg isHonestHdrLocalBucket)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (validGuessBucketParAuth)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (mSessMain
  healedBy_imp_healEpoch_le)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (mainParOut)

/-! ### 1. Forged-Slot Arithmetic & `CompUnhealed` -/

@[expose] def sIdxForged (q : ℕ) (tL : Option ℕ) (t0 idx : ℕ) : ℕ :=
  (q + 1) * (t0 - healEpoch tL) + idx + 1

theorem sIdxForged_lt_mSessMain (q qep : ℕ) (tL : Option ℕ) (par : Bool) {t0 idx : ℕ}
    (ht0 : !(decide (qep + 1 < t0)) = true) (hv : validGuessBucketParAuth 1 tL par t0 = true)
    (hidx : idx < q) : sIdxForged q tL t0 idx < mSessMain q qep tL := by
  have hle : t0 ≤ qep + 1 := by simp at ht0; exact ht0
  have hh : healEpoch tL ≤ t0 := healedBy_imp_healEpoch_le _ _ (by
    simp [validGuessBucketParAuth, lastLeakGuessAdmissible] at hv; exact hv.1)
  unfold sIdxForged mSessMain
  have hmul : (q + 1) * (t0 - healEpoch tL + 1) ≤ (q + 1) * ((qep + 2) - healEpoch tL) :=
    Nat.mul_le_mul_left (q + 1) (by omega)
  have hstep : (q + 1) * (t0 - healEpoch tL) + idx + 1 < (q + 1) * (t0 - healEpoch tL + 1) := by
    rw [Nat.mul_succ]; omega
  exact Nat.lt_of_lt_of_le hstep hmul

theorem sIdxForged_inj {q : ℕ} {tL : Option ℕ} {t1 idx1 t2 idx2 : ℕ}
    (ht1 : healEpoch tL ≤ t1) (ht2 : healEpoch tL ≤ t2) (hi1 : idx1 < q) (hi2 : idx2 < q)
    (heq : sIdxForged q tL t1 idx1 = sIdxForged q tL t2 idx2) : t1 = t2 ∧ idx1 = idx2 := by
  have hpos : 0 < q + 1 := Nat.succ_pos q
  have heq' : (t1 - healEpoch tL) * (q + 1) + (idx1 + 1) =
      (t2 - healEpoch tL) * (q + 1) + (idx2 + 1) := by
    unfold sIdxForged at heq
    rw [Nat.mul_comm (t1 - healEpoch tL), Nat.mul_comm (t2 - healEpoch tL)]; omega
  have hdiv : ∀ a b : ℕ, b < q → ((a * (q + 1) + (b + 1)) / (q + 1)) = a := fun a b hb => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have ht_eq : t1 = t2 := by
    have := (hdiv _ _ hi1).symm.trans ((congrArg (· / (q + 1)) heq').trans (hdiv _ _ hi2)); omega
  subst ht_eq; unfold sIdxForged at heq; exact ⟨rfl, by omega⟩

theorem not_isSome_and_eq_healEpoch_of_validGuess (tL : Option ℕ) (par : Bool) (t0 : ℕ)
    (hv : validGuessBucketParAuth 1 tL par t0 = true) :
    (tL.isSome && decide (t0 = healEpoch tL)) = false ∧
    (tL.isSome && (t0 == healEpoch tL)) = false := by
  cases tL with
  | none => simp
  | some l =>
    simp only [validGuessBucketParAuth, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true,
      decide_eq_true_eq] at hv
    have hne : t0 ≠ healEpoch (some l) := by simp [healEpoch]; omega
    simp [hne, beq_eq_false_iff_ne]

@[expose] def CompUnhealed {St M C : Type} (g : GameState St M C) : Prop :=
  (∀ r ∈ g.trans, r.pos.epoch ≤ g.epoch r.pos.sender) ∧
  (∀ p ∈ g.comp, healedBy g.tL 3 p.epoch = false)

theorem compUnhealed_init {St M C : Type} (st : Party → St) (b : Bool) :
    CompUnhealed ({ st, b } : GameState St M C) :=
  ⟨fun _ hr => by simp at hr, fun _ hp => by simp at hp⟩

private theorem healedBy_false_mono_maxOpt {tL : Option ℕ} {l ep : ℕ}
    (h : healedBy tL 3 ep = false) : healedBy (some (maxOpt tL l)) 3 ep = false := by
  cases tL with
  | none => simp [healedBy] at h
  | some _ => simp only [healedBy, decide_eq_false_iff_not, not_le] at h ⊢; simp only [maxOpt]; omega

theorem compUnhealed_epMgmt {St M C : Type} {g g₁ : GameState St M C} {qep : ℕ} {P : Party}
    {bad : Bool} (hcu : CompUnhealed g) (hep : g.epMgmt 3 qep P bad = some g₁) :
    CompUnhealed g₁ := by
  rcases hcu with ⟨htr, hcp⟩; unfold GameState.epMgmt GameState.leak at hep
  have htr_upd : ∀ r ∈ g.trans,
      r.pos.epoch ≤ Function.update g.epoch P (g.epoch P + 1) r.pos.sender := fun r hr => by
    have hle := htr r hr
    by_cases hP : r.pos.sender = P <;> [ (subst hP; simp; omega); simp [Function.update_of_ne hP, hle] ]
  split at hep <;> (split at hep <;> cases hep)
  · by_cases hbad : (bad && !g.safeCh 3 P) = true
    · simp only [hbad, ↓reduceIte]; exact ⟨htr_upd, fun p hp => healedBy_false_mono_maxOpt (hcp p hp)⟩
    · simp only [hbad]; exact ⟨htr_upd, hcp⟩
  · exact ⟨htr, hcp⟩

theorem compUnhealed_record {St M C : Type} {g₁ : GameState St M C} {P : Party} {st' : St}
    {recE : Record M C} (hcu : CompUnhealed g₁)
    (hep : recE.pos.epoch = g₁.epoch P ∧ recE.pos.sender = P) :
    CompUnhealed (g₁.record 3 P st' recE false) := by
  rcases hcu with ⟨htr, hcp⟩; refine ⟨fun r hr => ?_, fun p hp => ?_⟩
  · simp only [GameState.record, List.mem_cons] at hr ⊢
    rcases hr with rfl | hr <;> [rw [hep.1, hep.2]; exact htr r hr]
  · simp only [GameState.record] at hp ⊢
    split at hp
    · exact hcp p hp
    · rename_i hnsafe; rcases List.mem_cons.mp hp with rfl | hp
      · simp only [GameState.safeCh, Bool.not_eq_true] at hnsafe; rw [hep.1]; exact hnsafe
      · exact hcp p hp

theorem compUnhealed_accept {St M C : Type} [DecidableEq M] [DecidableEq C]
    {g : GameState St M C} {P : Party} {st' : St} {pos : Pos} (hcu : CompUnhealed g) :
    CompUnhealed (g.accept P st' pos) := by
  rcases hcu with ⟨htr, hcp⟩; refine ⟨fun r hr => ?_, fun p hp => ?_⟩
  · simp only [GameState.accept, GameState.delete, List.mem_filter] at hr ⊢
    have hle := htr r hr.1
    by_cases hP : r.pos.sender = P <;> [ (subst hP; simp; omega); simp [Function.update_of_ne hP, hle] ]
  · simp only [GameState.accept, GameState.delete, List.mem_filter] at hp ⊢; exact hcp p hp.1

theorem compUnhealed_afterCorr {St M C : Type} {g : GameState St M C} {P : Party}
    (hcu : CompUnhealed g) : CompUnhealed (g.afterCorr P) := by
  rcases hcu with ⟨htr, hcp⟩; refine ⟨htr, fun p hp => ?_⟩
  simp only [GameState.afterCorr, GameState.leak, List.mem_append, List.mem_map, List.mem_filter] at hp ⊢
  rcases hp with ⟨r, ⟨hr, _⟩, rfl⟩ | hp
  · have hmax : r.pos.epoch ≤ max (g.epoch .A) (g.epoch .B) := le_trans (htr r hr)
      (by cases r.pos.sender <;> [exact le_max_left _ _; exact le_max_right _ _])
    have hopt : max (g.epoch .A) (g.epoch .B) ≤ maxOpt g.tL (max (g.epoch .A) (g.epoch .B)) := by
      cases g.tL <;> simp [maxOpt]
    dsimp only [healedBy]; rw [decide_eq_false_iff_not]; omega
  · exact healedBy_false_mono_maxOpt (hcp p hp)

theorem trivial_eq_false_of_healed {St M C : Type} [DecidableEq C]
    {g : GameState St M C} (hcu : CompUnhealed g) {pos : Pos}
    (hh : healedBy g.tL 3 pos.epoch = true) : g.trivial 3 pos = false := by
  unfold GameState.trivial; rw [hh]; simp only [Bool.not_true, Bool.and_false, Bool.or_false]
  rw [List.contains_eq_mem, decide_eq_false_iff_not]; intro hmem
  have hf := hcu.2 pos hmem; rw [hf] at hh; exact Bool.false_ne_true hh

/-! ### 2. `LocEpochInv` and Dead-Local (`LocDeadForged`) Exit -/

@[expose] def LocEpochInv {Γv T Sv SSv RSv M E : Type} (g : Ctx Γv T Sv SSv RSv M E) : Prop :=
  (∀ P : Party, (g.st P).id = P ∧ (g.st P).tcur = g.epoch P) ∧
  (∀ r ∈ g.trans, r.pos.epoch = r.ct.1.1)

theorem vSend_support_id_tcur {ι : Type} {tspec : OracleSpec ι}
    {Γ T Sig SS RS M E CCoins Γv Sv SSv RSv HS : Type} [Inhabited E]
    (impl : QueryImpl (unifSpec + tspec) ProbComp)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party) (m : M) (r : Option CCoins) (h0 h' : HS)
    (st' : VP Γv T Sv SSv RSv) (ct : Header T × E) (hid : (ctx.st P).id = P)
    (hz : (some (st', ct), h') ∈ support (simulateQ impl ((vSend hk ctx P (ctx.st P) m none r).run h0))) :
    st'.id = P ∧
    st'.tcur = (if P.sendsIn ((ctx.st P).tcur + 1) then (ctx.st P).tcur + 1 else (ctx.st P).tcur) ∧
    ct.1.1 = st'.tcur := by
  unfold vSend at hz; rw [hid] at hz
  by_cases hs : P.sendsIn ((ctx.st P).tcur + 1) = true
  · simp only [hs, ↓reduceIte, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨⟨sr, _⟩, _, hz⟩
    rcases sr with _ | ⟨_, _, _, _⟩
    · simp at hz
    · simp only [pure_bind, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨fr, _⟩, _, hz⟩
      cases fr with
      | none => simp at hz
      | some _ => simp at hz; rcases hz.1 with ⟨rfl, rfl⟩; exact ⟨rfl, by simp [hs], rfl⟩
  · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte, pure_bind] at hz
    cases hvs : (ctx.st P).vS with
    | none => simp [hvs] at hz; rcases hz.1 with ⟨rfl, rfl⟩; exact ⟨hid, by simp [hs], rfl⟩
    | some _ =>
      simp only [hvs, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨fr, _⟩, _, hz⟩
      cases fr with
      | none => simp at hz
      | some _ => simp at hz; rcases hz.1 with ⟨rfl, rfl⟩; exact ⟨hid, by simp [hs], rfl⟩

theorem locEpochInv_send {Γv T Sv SSv RSv M E : Type}
    {g s₁ : Ctx Γv T Sv SSv RSv M E} {Δ qep : ℕ}
    {P : Party} {bad : Bool} {st' : VP Γv T Sv SSv RSv} (m : M) {ct : Header T × E}
    (hinv : LocEpochInv g) (hep : g.epMgmt Δ qep P bad = some s₁) (hid : st'.id = P)
    (htcur : st'.tcur = if P.sendsIn ((s₁.st P).tcur + 1) then (s₁.st P).tcur + 1 else (s₁.st P).tcur)
    (hct : ct.1.1 = st'.tcur) :
    LocEpochInv (s₁.record Δ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ false) := by
  have ⟨hst1, htr1, hep1⟩ : s₁.st = g.st ∧ s₁.trans = g.trans ∧
      s₁.epoch = (if P.sendsIn (g.epoch P + 1) then Function.update g.epoch P (g.epoch P + 1) else g.epoch) := by
    unfold GameState.epMgmt GameState.leak at hep
    split_ifs at hep with hs <;> (injection hep with hs₁; subst hs₁; exact ⟨rfl, rfl, by simp [hs]⟩)
  rw [hst1, (hinv.1 P).2] at htcur
  have hst'_ep : st'.tcur = s₁.epoch P := by rw [htcur, hep1]; split_ifs <;> simp
  refine ⟨fun Q => ?_, fun r hr => ?_⟩
  · simp only [GameState.record]
    by_cases hQ : Q = P
    · subst hQ; simp [hid, hst'_ep]
    · simp only [Function.update_of_ne hQ, hst1]
      exact ⟨(hinv.1 Q).1, by rw [(hinv.1 Q).2, hep1]; split_ifs <;> simp [Function.update_of_ne hQ]⟩
  · simp only [GameState.record, List.mem_cons, htr1] at hr
    rcases hr with rfl | hr <;> [exact hst'_ep.symm.trans hct.symm; exact hinv.2 r hr]

theorem vRecv_support_id_tcur {ι : Type} {tspec : OracleSpec ι}
    {Γ T Sig SS RS M E CCoins Γv Sv SSv RSv HS : Type}
    (impl : QueryImpl (unifSpec + tspec) ProbComp)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party) (c : Header T × E)
    (rec : Option (Record M (Header T × E))) (h0 h' : HS)
    (st' : VP Γv T Sv SSv RSv) (t' i' : ℕ) (m' : M)
    (hz : (some (some (st', t', i', m')), h') ∈ support (simulateQ impl ((vRecv hk ctx P (ctx.st P) c rec).run h0))) :
    t' = c.1.1 ∧ st'.id = (ctx.st P).id ∧ st'.tcur = max (ctx.st P).tcur c.1.1 := by
  unfold vRecv at hz; simp only [pure_bind] at hz
  split_ifs at hz with hbad _
  · simp at hz
  · cases hc2 : c.1.2 with
    | none => simp [hc2] at hz
    | some _ =>
      simp only [hc2, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨sr, _⟩, _, hz⟩
      rcases sr with _ | (_ | ⟨_, _, _⟩) <;> try (simp at hz; done)
      simp only [Function.update_self, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨fr, _⟩, _, hz⟩
      rcases fr with _ | (_ | ⟨_, _, _⟩) <;> simp at hz
      rcases hz.1 with ⟨rfl, rfl, _, _⟩; exact ⟨rfl, rfl, by dsimp only; omega⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
    cases hvr : (ctx.st P).vR c.1.1 with
    | none => simp [hvr] at hz
    | some _ =>
      simp only [hvr, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
      rcases hz with ⟨⟨fr, _⟩, _, hz⟩
      rcases fr with _ | (_ | ⟨_, _, _⟩) <;> simp at hz
      rcases hz.1 with ⟨rfl, rfl, _, _⟩; exact ⟨rfl, rfl, by dsimp only; omega⟩

theorem locEpochInv_accept {Γv T Sv SSv RSv M E : Type} [DecidableEq M] [DecidableEq T] [DecidableEq E]
    {g : Ctx Γv T Sv SSv RSv M E} {P : Party} {st' : VP Γv T Sv SSv RSv} {pos : Pos}
    (hinv : LocEpochInv g) (hid : st'.id = (g.st P).id)
    (htcur : st'.tcur = max (g.st P).tcur pos.epoch) : LocEpochInv (g.accept P st' pos) := by
  refine ⟨fun Q => ?_, fun r hr => ?_⟩
  · simp only [GameState.accept, GameState.delete]
    by_cases hQ : Q = P
    · subst hQ; simp [hid, (hinv.1 Q).1, htcur, (hinv.1 Q).2]
    · simp [Function.update_of_ne hQ, (hinv.1 Q).1, (hinv.1 Q).2]
  · simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact hinv.2 r hr.1

@[expose] def LocDeadForged {Γv T Sv SSv RSv M E HS : Type} (tL : Option ℕ)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (winEp : Option ℕ) : Prop :=
  es.abort = true ∨
    (LocEpochInv es.g ∧
     (∀ tWin, winEp = some tWin → ∃ lk ∈ es.g.leaks, ltOpt tL lk = true ∧ lk < tWin) ∧
     ∃ lk cur, lk ∈ es.g.leaks ∧ ltOpt tL lk = true ∧ es.g.tL = some cur ∧ lk ≤ cur)

theorem locDeadForged_of_postLeak {Γv T Sv SSv RSv M E HS : Type} {tL : Option ℕ}
    {g₀ : Ctx Γv T Sv SSv RSv M E} {es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS}
    (hepoch : LocEpochInv es.g) (hpl₀ : postLeak tL g₀ = false) (hpl₁ : postLeak tL es.g = true)
    (htL : ∀ cur, es.g.tL = some cur → g₀.tL = some cur ∨ (∃ lk ∈ es.g.leaks, cur = lk)) :
    LocDeadForged tL es none := by
  refine Or.inr ⟨hepoch, (fun _ h => by cases h), ?_⟩
  unfold postLeak at hpl₀ hpl₁
  cases hcur : es.g.tL with
  | none => rw [hcur] at hpl₁; cases tL <;> simp at hpl₁
  | some cur =>
    rw [hcur] at hpl₁
    rcases htL cur hcur with hg0 | ⟨_, hmem, rfl⟩
    · rw [hg0] at hpl₀; rw [hpl₀] at hpl₁; cases hpl₁
    · exact ⟨cur, cur, hmem, hpl₁, rfl, le_rfl⟩

private theorem mainParOut_eq_false_of_locDead {Γv T Sv SSv RSv M E HS : Type}
    (Δ : ℕ) (tL : Option ℕ) (par : Bool)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (winEp : Option ℕ)
    (hdead : LocDeadForged tL es winEp) : mainParOut Δ tL par es winEp = false := by
  cases winEp with
  | none => rfl
  | some tWin =>
    rcases hdead with hab | ⟨_, hwin, _⟩
    · simp only [mainParOut, hab, Bool.not_true, Bool.false_and]
    · rcases hwin tWin rfl with ⟨lk, hmem, hgt, hlt⟩
      have hall : (es.g.leaks.all fun x => !(ltOpt tL x && decide (x < tWin))) = false :=
        List.all_eq_false.mpr ⟨lk, hmem, by simp [hgt, hlt]⟩
      simp only [mainParOut, authLosingConditionsAvoided, hall, Bool.and_false, Bool.false_and]

private theorem epMgmt_monotone_leaks_tL {St M C : Type} {g s₁ : GameState St M C} {Δ qep : ℕ}
    {P : Party} {fl : Bool} (hep : g.epMgmt Δ qep P fl = some s₁)
    {lk cur : ℕ} (htL : g.tL = some cur) (hle : lk ≤ cur) :
    (∀ x ∈ g.leaks, x ∈ s₁.leaks) ∧ ∃ cur', s₁.tL = some cur' ∧ lk ≤ cur' := by
  unfold GameState.epMgmt GameState.leak at hep
  split at hep <;> (split at hep <;> cases hep)
  · split
    · exact ⟨fun _ hx => List.mem_cons_of_mem _ hx, maxOpt g.tL (g.epoch P + 1), rfl,
        by rw [htL]; simp [maxOpt]; omega⟩
    · exact ⟨fun _ hx => hx, cur, htL, hle⟩
  · exact ⟨fun _ hx => hx, cur, htL, hle⟩

private theorem liftH_run {ι : Type} {tspec : OracleSpec ι} {Γ T Sig SS RS M E HS α : Type}
    (x : _root_.CryptoGames.SM.Engine.HM tspec HS α) (es : EState (VP Γ T Sig SS RS) M (Header T × E) HS) :
    (liftH x).run es = (x.run es.h >>= fun p => pure (p.1, { es with h := p.2 })) := rfl

private theorem injectE_win_implies_safeInj
    {Γ T Sig SS RS M E CCoins HS : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks nilSpec HS Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (qep : ℕ) (tL : Option ℕ) (P : Party) (c : Header T × E)
    (es0 es' : EState (VP Γ T Sig SS RS) M (Header T × E) HS)
    (out : Option (_root_.CryptoGames.SM.RecvResult M))
    (hz : (out, es') ∈ support (simulateQ lImpl ((injectE hk 3 qep (bucketAuthCfg 1 tL) (P, c)).run es0)))
    (hnw : es0.g.win = false) (hw : es'.g.win = true) :
    es'.abort = es0.abort ∧ es'.g = { es0.g with win := true } ∧ es0.g.safeInj 3 = true := by
  dsimp only [injectE] at hz; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  split_ifs at hz with hguard
  · simp at hz; rcases hz with ⟨_, rfl⟩; rw [hnw] at hw; cases hw
  · have hsafe : es0.g.safeInj 3 = true := by revert hguard; cases es0.g.safeInj 3 <;> simp
    simp only [liftH_run, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
    rcases hz with ⟨⟨v, _⟩, _, hz⟩
    rcases v with _ | (_ | ⟨_, _, _, _⟩)
    · simp [abortE] at hz; rcases hz with ⟨_, rfl⟩; dsimp only at hw; rw [hnw] at hw; cases hw
    · simp at hz; rcases hz with ⟨_, rfl⟩; dsimp only at hw; rw [hnw] at hw; cases hw
    · dsimp only at hz; split_ifs at hz
      · simp at hz; rcases hz with ⟨_, rfl⟩; dsimp only at hw; rw [hnw] at hw; cases hw
      · simp only [commitE, liftH_run, abortE, StateT.run_bind, bind_assoc, pure_bind,
          simulateQ_bind, mem_support_bind_iff] at hz
        rcases hz with ⟨⟨u, _⟩, _, hz⟩
        cases u with
        | none =>
          simp only [StateT.run_modify, StateT.run_bind, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, rfl, hz⟩; simp at hz; rcases hz with ⟨_, rfl⟩
          dsimp only at hw; rw [hnw] at hw; cases hw
        | some _ =>
          simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, rfl, hz⟩; simp at hz; rcases hz with ⟨_, rfl⟩
          dsimp only [GameState.accept, GameState.delete] at hw; rw [hnw] at hw; cases hw
      · simp at hz; rcases hz with ⟨_, rfl⟩; exact ⟨rfl, rfl, hsafe⟩
      · simp at hz; rcases hz with ⟨_, rfl⟩; dsimp only at hw; rw [hnw] at hw; cases hw

private theorem stepLocForged_preserves_locDead
    {Γ T Sig SS RS M E CCoins K I : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks nilSpec (LocalBucketAuthState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (hcommit : ∀ ctx P old new, hk.commit ctx P old new = pure (some new))
    (qep maxSkip : ℕ) (tL : Option ℕ)
    (qry : (unifSpec + _root_.CryptoGames.SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketAuthState T Sig K I))
    (winEp : Option ℕ) (hdead : LocDeadForged tL es winEp) :
    ∀ z ∈ support (simulateQ lImpl ((implLocalBucketAuthGen hk 1 qep maxSkip tL true qry).run (es, winEp))),
      LocDeadForged tL z.2.1 z.2.2 := by
  intro ⟨out, es1, we1⟩ hz; dsimp only
  rcases hdead with hab | ⟨hepoch, hwin, lk, cur, hmem, hgt, htL, hle⟩
  · rcases qry with n | ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _)
    · dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inl] at hz
      simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, hp⟩; rcases Prod.mk.inj (Prod.mk.inj hp).2 with ⟨rfl, rfl⟩; exact Or.inl hab
    all_goals
      simp [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        deliverE, injectE, hab] at hz
      rcases hz with ⟨_, rfl, rfl⟩; exact Or.inl hab
  · have hsame : LocDeadForged tL es winEp := Or.inr ⟨hepoch, hwin, lk, cur, hmem, hgt, htL, hle⟩
    have hSameH : ∀ (h' : LocalBucketAuthState T Sig K I) (ab' : Bool),
        LocDeadForged tL { g := es.g, h := h', abort := ab' } winEp :=
      fun _ _ => Or.inr ⟨hepoch, hwin, lk, cur, hmem, hgt, htL, hle⟩
    have hAcc : ∀ (P : Party) (st' : VP Γ T Sig SS RS) (pos : Pos) (g' : Ctx Γ T Sig SS RS M E)
        (h' : LocalBucketAuthState T Sig K I) (ab' : Bool),
        g' = es.g.accept P st' pos ∨ g' = { es.g.accept P st' pos with win := true } →
        st'.id = (es.g.st P).id → st'.tcur = max (es.g.st P).tcur pos.epoch →
        LocDeadForged tL { g := g', h := h', abort := ab' } winEp := by
      rintro P st' pos g' _ _ (rfl | rfl) hid htcur <;>
        exact Or.inr ⟨locEpochInv_accept hepoch hid htcur,
          fun tWin hwe => by simpa [GameState.accept, GameState.delete] using hwin tWin hwe,
          lk, cur, by simpa [GameState.accept, GameState.delete] using hmem,
          hgt, by simpa [GameState.accept, GameState.delete] using htL, hle⟩
    rcases qry with n | ((((⟨P, m, r⟩ | ⟨_, _, _, _⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inl] at hz
      simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, hp⟩; rcases Prod.mk.inj (Prod.mk.inj hp).2 with ⟨rfl, rfl⟩; exact hsame
    · dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hg : es.abort || es.g.win
      · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hz
        cases hep : es.g.epMgmt 3 qep P r.isSome with
        | none => simp [hep] at hz; rcases hz with ⟨_, rfl, rfl⟩; exact hsame
        | some s₁ =>
          rcases epMgmt_monotone_leaks_tL hep htL hle with ⟨hleaks, cur', htL₁, hle₁⟩
          simp only [hep, StateT.run_lift, StateT.run_bind, bind_assoc, pure_bind,
            simulateQ_bind, mem_support_bind_iff] at hz
          rcases hz with ⟨⟨res, h'⟩, hvsend, hz2⟩
          cases res with
          | none => simp at hz2; rcases hz2 with ⟨_, rfl, rfl⟩; exact Or.inl rfl
          | some pair =>
            have hs₁_st : s₁.st = es.g.st := by
              unfold GameState.epMgmt GameState.leak at hep
              split_ifs at hep <;> (injection hep with h1; subst h1; try split_ifs) <;> rfl
            rcases vSend_support_id_tcur _ hk s₁ P m r es.h h' pair.1 pair.2
              (by rw [hs₁_st]; exact (hepoch.1 P).1) hvsend with ⟨hid', htcur', hct'⟩
            simp at hz2; rcases hz2 with ⟨_, rfl, rfl⟩
            refine Or.inr ⟨locEpochInv_send m hepoch hep hid' htcur' hct',
              fun tWin hwe => by
                rcases hwin tWin hwe with ⟨lk0, hm0, hg0, hl0⟩
                exact ⟨lk0, by simpa [GameState.record] using hleaks lk0 hm0, hg0, hl0⟩,
              lk, cur', by simpa [GameState.record] using hleaks lk hmem, hgt,
              by simpa [GameState.record] using htL₁, hle₁⟩
      · simp [hg] at hz; rcases hz with ⟨_, rfl, rfl⟩; exact hsame
    · simp [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      rcases hz with ⟨_, rfl, rfl⟩; exact hsame
    · dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      simp only [StateT.run_lift, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨⟨_, _⟩, hdel, hp⟩; rcases Prod.mk.inj (Prod.mk.inj hp).2 with ⟨rfl, rfl⟩
      dsimp only [deliverE] at hdel; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hdel
      split at hdel
      · simp at hdel; rcases hdel with ⟨_, rfl⟩; exact hsame
      · cases hinT : es.g.inTransit P.other c with
        | none => simp [hinT] at hdel; rcases hdel with ⟨_, rfl⟩; exact hsame
        | some r =>
          simp only [hinT, liftH_run, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind,
            mem_support_bind_iff] at hdel
          rcases hdel with ⟨⟨vout, h_v⟩, hvrecv, hdel2⟩
          rcases vout with _ | (_ | ⟨st', t', i', m'⟩)
          · simp [abortE] at hdel2; rcases hdel2 with ⟨_, rfl⟩; exact Or.inl rfl
          · dsimp only at hdel2; split at hdel2 <;> (simp at hdel2; rcases hdel2 with ⟨_, rfl⟩; exact hSameH _ _)
          · have hr_pred := List.find?_some hinT
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_pred
            have hr_ep : r.pos.epoch = c.1.1 :=
              (hepoch.2 r (List.mem_of_find?_eq_some hinT)).trans (by rw [hr_pred.2])
            rcases vRecv_support_id_tcur _ hk es.g P c (some r) es.h h_v st' t' i' m' hvrecv with
              ⟨_, hid', htcur'⟩
            simp [commitE, hcommit] at hdel2; rcases hdel2 with ⟨_, rfl⟩
            split_ifs <;> exact hAcc P st' r.pos _ _ _ (by simp) hid' (by rw [hr_ep]; exact htcur')
    · dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hz
      simp only [StateT.run_lift, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
        bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨⟨iout, _⟩, hes', hp⟩; rcases Prod.mk.inj (Prod.mk.inj hp).2 with ⟨rfl, rfl⟩
      simp only [Bool.not_true, Bool.false_or]
      by_cases hnew : (!es.g.win && es1.g.win &&
          (decide (c.1.1 = (es.g.st P).tcur + 1) && !isHonestHdrLocalBucket es.h c.1)) = true
      · simp only [hnew, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hnew
        rcases injectE_win_implies_safeInj hk qep tL P c es es1 iout hes' hnew.1.1 hnew.1.2 with
          ⟨_, hg_eq, hsafe⟩
        have hmin_le : min (es.g.epoch .A) (es.g.epoch .B) ≤ es.g.epoch P := by
          cases P <;> [exact min_le_left _ _; exact min_le_right _ _]
        have hlt_win : lk < c.1.1 := by
          unfold GameState.safeInj at hsafe; rw [htL] at hsafe
          simp only [healedBy, decide_eq_true_eq] at hsafe
          have htcur_eq := (hepoch.1 P).2; omega
        unfold LocDeadForged; rw [hg_eq]
        refine Or.inr ⟨hepoch, fun tWin hwe => ?_, lk, cur, hmem, hgt, htL, hle⟩
        injection hwe with htWin; subst htWin; exact ⟨lk, hmem, hgt, hlt_win⟩
      · simp only [Bool.eq_false_iff.mpr hnew, Bool.false_eq_true, ↓reduceIte]
        dsimp only [injectE] at hes'; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hes'
        split at hes'
        · simp at hes'; rcases hes' with ⟨_, rfl⟩; exact hsame
        · simp only [liftH_run, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind,
            mem_support_bind_iff] at hes'
          rcases hes' with ⟨⟨vout, h_v⟩, hvrecv, hes2⟩
          rcases vout with _ | (_ | ⟨st', t', i', m'⟩)
          · simp [abortE] at hes2; rcases hes2 with ⟨_, rfl⟩; exact Or.inl rfl
          · simp at hes2; rcases hes2 with ⟨_, rfl⟩; exact hSameH _ _
          · rcases vRecv_support_id_tcur _ hk es.g P c none es.h h_v st' t' i' m' hvrecv with
              ⟨ht'_eq, hid', htcur'⟩
            dsimp only at hes2; split_ifs at hes2
            · simp at hes2; rcases hes2 with ⟨_, rfl⟩; exact hSameH _ _
            · simp [commitE, hcommit] at hes2; rcases hes2 with ⟨_, rfl⟩
              exact hAcc P st' ⟨P.other, t', i'⟩ _ _ _ (Or.inl rfl) hid' (by dsimp only; rw [ht'_eq]; exact htcur')
            · simp at hes2; rcases hes2 with ⟨_, rfl⟩; exact hSameH _ _
            · simp at hes2; rcases hes2 with ⟨_, rfl⟩; exact hSameH _ _
    · dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inr] at hz
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hz
      cases hg : es.abort || es.g.win || !(es.g.corrAllowed P)
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, StateT.run_lift, StateT.run_bind,
          bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
        rcases hz with ⟨⟨res, _⟩, _, hz2⟩
        cases res with
        | none => simp at hz2; rcases hz2 with ⟨_, rfl, rfl⟩; exact Or.inl rfl
        | some _ =>
          simp at hz2; rcases hz2 with ⟨_, rfl, rfl⟩
          refine Or.inr ⟨hepoch, fun tWin hwe => ?_, lk, maxOpt es.g.tL _,
            by simp [GameState.afterCorr, GameState.leak, hmem], hgt, rfl,
            by rw [htL]; simp [maxOpt]; omega⟩
          rcases hwin tWin hwe with ⟨lk0, hm0, hg0, hl0⟩
          exact ⟨lk0, by simp [GameState.afterCorr, GameState.leak, hm0], hg0, hl0⟩
      · simp [hg] at hz; rcases hz with ⟨_, rfl, rfl⟩; exact hsame

theorem evalDist_locForged_eq_zero_of_dead
    {Γ T Sig SS RS M E CCoins K I : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks nilSpec (LocalBucketAuthState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (hcommit : ∀ ctx P old new, hk.commit ctx P old new = pure (some new))
    (qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool)
    (oa : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (es : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketAuthState T Sig K I))
    (winEp : Option ℕ) (hdead : LocDeadForged tL es winEp) :
    𝒟[simulateQ lImpl do
        let (_, es', we') ← (simulateQ (implLocalBucketAuthGen hk 1 qep maxSkip tL true) oa).run
          (es, winEp)
        return mainParOut 3 tL par es' we'] {true} = 0 := by
  suffices hgen : ∀ (oa' : SchemeAdversary Γ T Sig SS RS M CCoins E)
      (es0 : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketAuthState T Sig K I))
      (we0 : Option ℕ), LocDeadForged tL es0 we0 →
      true ∉ support (simulateQ lImpl do
        let (_, es', we') ← (simulateQ (implLocalBucketAuthGen hk 1 qep maxSkip tL true) oa').run
          (es0, we0)
        return mainParOut 3 tL par es' we') by
    rw [← bind_pure (simulateQ _ _)]
    exact _root_.CryptoGames.SM.Construction.AuthL11.evalDist_bind_eq_zero _ pure fun b hb => by
      cases b <;> [simp; exact False.elim (hgen oa es winEp hdead hb)]
  intro oa'; induction oa' using OracleComp.inductionOn with
  | pure _ =>
    intro es0 we0 hdead0 hsup
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff,
      mainParOut_eq_false_of_locDead 3 tL par es0 we0 hdead0] at hsup
    exact Bool.false_ne_true hsup.symm
  | query_bind qry _ ih =>
    intro es0 we0 hdead0 hsup
    rw [simulateQ_query_bind] at hsup
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift] at hsup
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, mem_support_bind_iff] at hsup
    rcases hsup with ⟨⟨out, es1, we1⟩, hstep, hu⟩
    exact ih out es1 we1
      (stepLocForged_preserves_locDead hk hcommit qep maxSkip tL qry es0 we0 hdead0 _ hstep) hu

end

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux

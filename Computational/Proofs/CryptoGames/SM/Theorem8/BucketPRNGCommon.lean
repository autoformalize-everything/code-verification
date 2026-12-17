/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
public import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma10 -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux -- proof-setup: allow-public-import
import VCVio.OracleComp.EvalDist.Measure

/-!
# Shared Helpers for Bucket PRNG Hybrid Proofs

Common `GameState`, `postLeak`, `epMgmt`, `twoLayer`, `LeComp`, and `PRNGBucketAuth`
stepping lemmas reused across `BucketPRNGAuth*` and `DeliverForge*BucketPRNG*`.
-/

namespace Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped ENNReal
open OracleComp OracleSpec
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.SM
  (Config GameState Pos Record RecvResult
   authLosingConditionsAvoided healedBy lastLeakGuessAdmissible ltOpt maxOpt spec)
open _root_.CryptoGames.SM.Engine (VP Ctx HM EState EM Hooks commitE abortE liftH vSend vRecv)
open _root_.CryptoGames.SM.Construction
  (Header PartyState healEpoch realParty mkParties sampleT SchemeAdversary Mode)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (postLeak PRNGBucketAuthState resolveCorrRoot liftPBucketAuth lookupPRNGBucketAuthF
   rootPRNGBucketAuthHybrid hooksPRNGBucketAuthHybrid initPRNGBucketAuthHybrid
   PRNGBucketAuthEState implPRNGBucketAuthGen implPRNGBucketAuth runPRNGAuthBucketHybrid)

/-! ### Generic two-layer oracle induction & `LeComp` / `evalDist` helpers -/

theorem twoLayer_dead_eq_false
    {ι1 ι2 : Type} {S1 : OracleSpec ι1} {S2 : OracleSpec ι2} {EsL GsL α : Type}
    (outerL : QueryImpl S2 (StateT GsL ProbComp))
    (innerL : QueryImpl S1 (StateT EsL (OracleComp S2)))
    (DeadL : EsL → GsL → Prop)
    (hDeadStep : ∀ (q : ι1) (esL : EsL) (gsL : GsL),
      DeadL esL gsL →
      ∀ r ∈ support ((simulateQ outerL ((innerL q).run esL)).run gsL),
        DeadL r.1.2 r.2)
    (oa : OracleComp S1 α)
    (postL : α → EsL → GsL → ProbComp Bool)
    (hPost : ∀ a esL' gsL', DeadL esL' gsL' → 𝒟[postL a esL' gsL'] = 𝒟[(pure false : ProbComp Bool)])
    {esL : EsL} {gsL : GsL} (hD : DeadL esL gsL) :
    𝒟[(simulateQ outerL ((simulateQ innerL oa).run esL)).run gsL >>=
        fun r => postL r.1.1 r.1.2 r.2] = 𝒟[(pure false : ProbComp Bool)] := by
  induction oa using OracleComp.inductionOn generalizing esL gsL with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hPost a esL gsL hD
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    exact _root_.CryptoGames.SM.Construction.AuthL10.evalDist_bind_false_of_support _ _ fun r hr =>
      ih r.1.1 (hDeadStep q esL gsL hD r hr)

theorem twoLayer_sync_le
    {ι1 ι2L ι2R : Type}
    {S1 : OracleSpec ι1} {S2L : OracleSpec ι2L} {S2R : OracleSpec ι2R}
    {EsL GsL EsR GsR α : Type}
    (outerL : QueryImpl S2L (StateT GsL ProbComp))
    (innerL : QueryImpl S1 (StateT EsL (OracleComp S2L)))
    (outerR : QueryImpl S2R (StateT GsR ProbComp))
    (innerR : QueryImpl S1 (StateT EsR (OracleComp S2R)))
    (DeadL : EsL → GsL → Prop)
    (SyncR : EsL → GsL → EsR → GsR → Prop)
    (hDeadStep : ∀ (q : ι1) (esL : EsL) (gsL : GsL),
      DeadL esL gsL →
      ∀ r ∈ support ((simulateQ outerL ((innerL q).run esL)).run gsL),
        DeadL r.1.2 r.2)
    (hStep : ∀ (q : ι1) (esL : EsL) (gsL : GsL) (esR : EsR) (gsR : GsR)
        (contL : S1.Range q → EsL → GsL → ProbComp Bool)
        (contR : S1.Range q → EsR → GsR → ProbComp Bool),
      SyncR esL gsL esR gsR →
      (∀ u esL' gsL', DeadL esL' gsL' → 𝒟[contL u esL' gsL'] = 𝒟[(pure false : ProbComp Bool)]) →
      (∀ u esL' gsL' esR' gsR', SyncR esL' gsL' esR' gsR' →
        𝒟[contL u esL' gsL'] {true} ≤ 𝒟[contR u esR' gsR'] {true}) →
      𝒟[(simulateQ outerL ((innerL q).run esL)).run gsL >>=
          fun r => contL r.1.1 r.1.2 r.2] {true} ≤
        𝒟[(simulateQ outerR ((innerR q).run esR)).run gsR >>=
          fun r => contR r.1.1 r.1.2 r.2] {true})
    (oa : OracleComp S1 α)
    (postL : α → EsL → GsL → ProbComp Bool)
    (postR : α → EsR → GsR → ProbComp Bool)
    (hPostDead : ∀ a esL' gsL', DeadL esL' gsL' →
      𝒟[postL a esL' gsL'] = 𝒟[(pure false : ProbComp Bool)])
    (hPostSync : ∀ a esL' gsL' esR' gsR', SyncR esL' gsL' esR' gsR' →
      𝒟[postL a esL' gsL'] {true} ≤ 𝒟[postR a esR' gsR'] {true})
    {esL : EsL} {gsL : GsL} {esR : EsR} {gsR : GsR}
    (hS : SyncR esL gsL esR gsR) :
    𝒟[(simulateQ outerL ((simulateQ innerL oa).run esL)).run gsL >>=
        fun r => postL r.1.1 r.1.2 r.2] {true} ≤
      𝒟[(simulateQ outerR ((simulateQ innerR oa).run esR)).run gsR >>=
        fun r => postR r.1.1 r.1.2 r.2] {true} := by
  induction oa using OracleComp.inductionOn generalizing esL gsL esR gsR with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hPostSync a esL gsL esR gsR hS
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    exact hStep q esL gsL esR gsR
      (fun u esL' gsL' =>
        (simulateQ outerL ((simulateQ innerL (cont u)).run esL')).run gsL' >>=
          fun r => postL r.1.1 r.1.2 r.2)
      (fun u esR' gsR' =>
        (simulateQ outerR ((simulateQ innerR (cont u)).run esR')).run gsR' >>=
          fun r => postR r.1.1 r.1.2 r.2)
      hS
      (fun u _ _ hD => twoLayer_dead_eq_false outerL innerL DeadL hDeadStep (cont u) postL hPostDead hD)
      (fun u _ _ _ _ hS' => ih u hS')

theorem evalDist_bind_le_add_of_support {α : Type} (p : ProbComp α)
    (F G₁ G₂ : α → ProbComp Bool)
    (h : ∀ a ∈ support p, 𝒟[F a] {true} ≤ 𝒟[G₁ a] {true} + 𝒟[G₂ a] {true}) :
    𝒟[p >>= F] {true} ≤ 𝒟[p >>= G₁] {true} + 𝒟[p >>= G₂] {true} := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a (by simp)
  | query_bind t r ih =>
    simp only [bind_assoc, evalDist_bind_of_discrete,
      MeasureTheory.Measure.bind_apply (MeasurableSet.singleton true)
        Measurable.of_discrete.aemeasurable]
    calc ∫⁻ u, 𝒟[r u >>= F] {true} ∂𝒟[query t]
        ≤ ∫⁻ u, (𝒟[r u >>= G₁] {true} + 𝒟[r u >>= G₂] {true}) ∂𝒟[query t] :=
          MeasureTheory.lintegral_mono fun u =>
            ih u fun a ha => h a (by simp only [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)
      _ = (∫⁻ u, 𝒟[r u >>= G₁] {true} ∂𝒟[query t]) +
          (∫⁻ u, 𝒟[r u >>= G₂] {true} ∂𝒟[query t]) :=
          MeasureTheory.lintegral_add_left Measurable.of_discrete _

theorem leComp_of_support_left {α β : Type} {R : α → β → Prop}
    (x : ProbComp α) (y : ProbComp β) (hx : ∀ a ∈ support x, ∀ b ∈ support y, R a b) :
    _root_.CryptoGames.SM.Construction.AuthL11.LeComp R x y := by
  induction x using OracleComp.inductionOn with
  | pure a =>
    exact _root_.CryptoGames.SM.Construction.AuthL11.LeComp.pure_left a y (hx a (by simp))
  | query_bind t r ih =>
    intro F₁ F₂ hF
    rw [bind_assoc, ← OracleComp.evalDist_bind_const (query t) (y >>= F₂)]
    refine _root_.CryptoGames.SM.Construction.AuthL11.evalDist_bind_mono
      (query t) _ _ fun u _ => ih u (fun a ha => hx a ?_) F₁ F₂ hF
    rw [MonadAttach.mem_support_bind]
    exact ⟨u, by simp, ha⟩

/-! ### `GameState`, `postLeak`, `ltOpt`, `healedBy`, and `epMgmt` helpers -/

theorem healEpoch_none_eq : healEpoch none = 0 := rfl
theorem healEpoch_some_eq (l : ℕ) : healEpoch (some l) = l + 2 := rfl
theorem ltOpt_none_eq (t : ℕ) : ltOpt none t = true := rfl
theorem ltOpt_some_eq (l t : ℕ) : ltOpt (some l) t = decide (l < t) := rfl
theorem leak_tL_eq {St Msg C : Type} (g : GameState St Msg C) (e : ℕ) :
    (g.leak e).tL = some (maxOpt g.tL e) := rfl
theorem maxOpt_none_eq (e : ℕ) : maxOpt none e = e := rfl
theorem maxOpt_some_eq (cur e : ℕ) : maxOpt (some cur) e = max cur e := rfl
theorem afterCorr_epoch_eq {St Msg C : Type} (g : GameState St Msg C) (P Q : Party) :
    (g.afterCorr P).epoch Q = g.epoch Q := rfl

theorem ltOpt_mono_right {tL : Option ℕ} {a b : ℕ} (hab : a ≤ b)
    (h : ltOpt tL a = true) : ltOpt tL b = true := by
  cases tL with
  | none => rfl
  | some l => simp only [ltOpt, decide_eq_true_eq] at h ⊢; omega

theorem healedBy_some_le {tL : Option ℕ} {Δ t : ℕ}
    (h : healedBy tL Δ t = true) :
    ∀ l, tL = some l → l + Δ ≤ t := by
  intro l hl; subst hl
  simp only [healedBy, decide_eq_true_eq] at h; exact h

theorem admissible_ge_healEpoch (Δcka : ℕ) (tL : Option ℕ) (t0 : ℕ)
    (hadm : lastLeakGuessAdmissible (2 + Δcka) tL t0 = true) :
    healEpoch tL ≤ t0 := by
  cases tL with
  | none => simp [healEpoch]
  | some l => simp [lastLeakGuessAdmissible, healedBy, healEpoch] at hadm ⊢; omega

theorem sendsIn_succ_true_of_false (P : Party) (t : ℕ) (h : P.sendsIn t = false) :
    P.sendsIn (t + 1) = true := by
  cases P <;> simp [Party.sendsIn] at h ⊢ <;> omega

theorem postLeak_record {St Msg C : Type} (tL : Option ℕ)
    (s : GameState St Msg C) (Δ : ℕ) (P : Party) (st' : St) (r : Record Msg C) (ic : Bool) :
    postLeak tL (s.record Δ P st' r ic) = postLeak tL s := rfl

theorem postLeak_accept {St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (tL : Option ℕ) (s : GameState St Msg C) (P : Party) (st' : St) (pos : Pos) :
    postLeak tL (s.accept P st' pos) = postLeak tL s := rfl

theorem postLeak_eraseSt {St₁ St₂ Msg C : Type}
    {g₁ : GameState St₁ Msg C} {g₂ : GameState St₂ Msg C}
    (h : _root_.CryptoGames.SM.Construction.AuthL11.eraseSt g₁ =
         _root_.CryptoGames.SM.Construction.AuthL11.eraseSt g₂) (tL : Option ℕ) :
    postLeak tL g₁ = postLeak tL g₂ := by
  have htL : g₁.tL = g₂.tL := congrArg GameState.tL h
  simp [postLeak, htL]

theorem postLeak_leak_false_of_lt_tH {St Msg C : Type} {tL : Option ℕ}
    {s : GameState St Msg C} {e : ℕ}
    (hpl : postLeak tL s = false) (he : e + 1 < healEpoch tL) :
    postLeak tL (s.leak e) = false := by
  cases tL with
  | none => simp [healEpoch] at he
  | some l =>
    have he_le : e ≤ l := by simp [healEpoch] at he; omega
    cases htL : s.tL with
    | none =>
      simp only [postLeak, GameState.leak, htL, maxOpt, ltOpt, decide_eq_false_iff_not]
      omega
    | some cur =>
      simp only [postLeak, htL, ltOpt, decide_eq_false_iff_not] at hpl
      simp only [postLeak, GameState.leak, htL, maxOpt, ltOpt, decide_eq_false_iff_not]
      omega

theorem postLeak_afterCorr_false_of_lt_tH {St Msg C : Type} {tL : Option ℕ}
    {s : GameState St Msg C} (P : Party)
    (hpl : postLeak tL s = false) (he : max (s.epoch .A) (s.epoch .B) + 1 < healEpoch tL) :
    postLeak tL (s.afterCorr P) = false :=
  postLeak_leak_false_of_lt_tH hpl he

theorem postLeak_leak_of_true {St Msg C : Type} {tL : Option ℕ}
    {s : GameState St Msg C} (l : ℕ) (h : postLeak tL s = true) :
    postLeak tL (s.leak l) = true := by
  cases htL : s.tL with
  | none => simp [postLeak, htL] at h
  | some cur =>
    simp only [postLeak, htL] at h
    simp only [postLeak, GameState.leak, htL, maxOpt]
    exact ltOpt_mono_right (Nat.le_max_left cur l) h

theorem postLeak_afterCorr_of_true {St Msg C : Type} {tL : Option ℕ}
    {s : GameState St Msg C} (P : Party) (h : postLeak tL s = true) :
    postLeak tL (s.afterCorr P) = true := postLeak_leak_of_true _ h

theorem postLeak_epMgmt_of_true {St Msg C : Type} {tL : Option ℕ}
    {s s₁ : GameState St Msg C} {Δ qep : ℕ} {P : Party} {bad : Bool}
    (h : postLeak tL s = true) (hep : s.epMgmt Δ qep P bad = some s₁) :
    postLeak tL s₁ = true := by
  unfold GameState.epMgmt at hep
  split_ifs at hep <;> (injection hep with hep; subst hep)
  · exact postLeak_leak_of_true _ h
  · exact h
  · exact h

theorem postLeak_epMgmtNew_false {St Msg C : Type} {tL : Option ℕ}
    {g : GameState St Msg C} (Δ : ℕ) (P : Party) (bad : Bool)
    (hpl : postLeak tL g = false)
    (hbad : bad = false ∨ g.epoch P + 1 + 2 ≤ healEpoch tL) :
    postLeak tL (_root_.CryptoGames.SM.Construction.AuthL10.epMgmtNew g Δ P bad) = false := by
  rcases hbad with rfl | hle
  · simpa [_root_.CryptoGames.SM.Construction.AuthL10.epMgmtNew, postLeak] using hpl
  · dsimp only [_root_.CryptoGames.SM.Construction.AuthL10.epMgmtNew]; split_ifs
    · exact postLeak_leak_false_of_lt_tH hpl (by omega)
    · exact hpl

theorem epoch_accept_le_qep {St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    {g : GameState St Msg C} {qep : ℕ} (hle : ∀ Q, g.epoch Q ≤ qep)
    (P : Party) (st' : St) (pos : Pos) (hpos : pos.epoch ≤ qep) :
    ∀ Q, (g.accept P st' pos).epoch Q ≤ qep := fun Q => by
  by_cases hQP : Q = P
  · subst hQP
    simp only [GameState.accept, GameState.delete, Function.update_self, Nat.max_le]
    exact ⟨hle Q, hpos⟩
  · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQP]
    exact hle Q

theorem max_epoch_le_accept {St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (g : GameState St Msg C) (P : Party) (st' : St) (pos : Pos) :
    max (g.epoch .A) (g.epoch .B) ≤
      max ((g.accept P st' pos).epoch .A) ((g.accept P st' pos).epoch .B) := by
  cases P <;> simp [GameState.accept, GameState.delete] <;> omega

theorem epMgmt_some_cases {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hep : g.epMgmt Δ qep P bad = some s₁) :
    (P.sendsIn (g.epoch P + 1) = true ∧ g.epoch P + 1 ≤ qep ∧
      (s₁ = { g with epoch := Function.update g.epoch P (g.epoch P + 1), idx := Function.update g.idx P 0 } ∨
       s₁ = ({ g with epoch := Function.update g.epoch P (g.epoch P + 1), idx := Function.update g.idx P 0 }).leak (g.epoch P + 1))) ∨
    (P.sendsIn (g.epoch P + 1) = false ∧ s₁ = g) := by
  unfold GameState.epMgmt at hep
  by_cases hs : P.sendsIn (g.epoch P + 1) = true
  · simp only [hs, ↓reduceIte] at hep
    by_cases hq : qep < g.epoch P + 1
    · simp [hq] at hep
    · simp only [hq, ↓reduceIte, Option.some.injEq] at hep; subst hep
      refine Or.inl ⟨hs, by omega, ?_⟩
      split
      · exact Or.inr (by simp [GameState.leak])
      · exact Or.inl rfl
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hep
    by_cases hq : qep < g.epoch P
    · simp [hq] at hep
    · simp only [hq, ↓reduceIte, Option.some.injEq] at hep; subst hep
      exact Or.inr ⟨Bool.eq_false_iff.mpr hs, rfl⟩

theorem epMgmt_le_qep {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hle : ∀ Q, g.epoch Q ≤ qep) (hep : g.epMgmt Δ qep P bad = some s₁) :
    (∀ Q, s₁.epoch Q ≤ qep) ∧ (P.sendsIn (g.epoch P + 1) = true → g.epoch P + 1 ≤ qep) := by
  rcases epMgmt_some_cases hep with ⟨_, he1, rfl | rfl⟩ | ⟨hns, rfl⟩
  · exact ⟨fun Q => by by_cases hQ : Q = P <;> simp [hQ, he1, hle Q], fun _ => he1⟩
  · exact ⟨fun Q => by by_cases hQ : Q = P <;> simp [GameState.leak, hQ, he1, hle Q], fun _ => he1⟩
  · exact ⟨hle, fun h => by rw [hns] at h; cases h⟩

theorem epMgmt_win_st_trans_epoch {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool} (hep : g.epMgmt Δ qep P bad = some s₁) :
    s₁.win = g.win ∧ s₁.st = g.st ∧ s₁.trans = g.trans ∧
      s₁.epoch = Function.update g.epoch P
        (if P.sendsIn (g.epoch P + 1) then g.epoch P + 1 else g.epoch P) := by
  rcases epMgmt_some_cases hep with ⟨hs, _, rfl | rfl⟩ | ⟨hns, rfl⟩
  · simp [hs]
  · simp [GameState.leak, hs]
  · simp [hns, Function.update_eq_self]

theorem epMgmt_eq_of_sendsIn_false {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hns : P.sendsIn (g.epoch P + 1) = false) (hep : g.epMgmt Δ qep P bad = some s₁) :
    s₁ = g := by
  rcases epMgmt_some_cases hep with ⟨hs, _, _⟩ | ⟨_, rfl⟩
  · rw [hns] at hs; cases hs
  · rfl

theorem epMgmt_fields_of_sendsIn_true {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hs : P.sendsIn (g.epoch P + 1) = true) (hep : g.epMgmt Δ qep P bad = some s₁) :
    g.epoch P + 1 ≤ qep ∧ s₁.epoch P = g.epoch P + 1 ∧
      (∀ Q, Q ≠ P → s₁.epoch Q = g.epoch Q) ∧ s₁.st = g.st ∧ s₁.trans = g.trans ∧
      s₁.win = g.win ∧ s₁.idx P = 0 := by
  rcases epMgmt_some_cases hep with ⟨_, hq, rfl | rfl⟩ | ⟨hns, _⟩
  · exact ⟨hq, by simp, fun Q hQ => by simp [hQ], rfl, rfl, rfl, by simp⟩
  · exact ⟨hq, by simp [GameState.leak], fun Q hQ => by simp [GameState.leak, hQ], rfl, rfl, rfl,
      by simp [GameState.leak]⟩
  · rw [hs] at hns; cases hns

/-! ### Generic core invariants for `accept` and `record` -/

theorem accept_core_invs_gen {Γ T σ SS RS M E K : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {qep : ℕ} {gL : GameState (VP Γ T σ SS RS) M (Header T × E)}
    {cache cache1 : ℕ → Option (T × σ × K)}
    {P : Party} {c : Header T × E} {vpL' : VP Γ T σ SS RS} {pos : Pos}
    (hpos_ep : pos.epoch = c.1.1) (htle : c.1.1 ≤ gL.epoch P + 1) (hns : P.sendsIn c.1.1 = false)
    (hc1 : cache1 = cache)
    (heq_qep : ∀ Q, gL.epoch Q ≤ qep)
    (htr_ep : ∀ r ∈ gL.trans, r.pos.epoch ≤ gL.epoch r.pos.sender ∧ r.ct.1.1 = r.pos.epoch)
    (hcurCka : ∀ Q, Q.sendsIn (gL.epoch Q + 1) = false → 0 < gL.epoch Q →
      ∀ Tc, (gL.st Q).curCkaMsg = some Tc → ∃ σc k, cache (gL.epoch Q) = some (Tc, σc, k))
    (htr_cache : ∀ r ∈ gL.trans, 0 < r.pos.epoch →
      ∀ Tc, r.ct.1.2 = some Tc → ∃ σc k, cache r.pos.epoch = some (Tc, σc, k))
    (hep_le : ∀ Q, gL.epoch Q ≤ gL.epoch Q.other + 1)
    (hep_sends : ∀ Q, gL.epoch Q.other < gL.epoch Q → Q.sendsIn (gL.epoch Q) = true)
    (hcur_le : c.1.1 ≤ gL.epoch P → vpL'.curCkaMsg = (gL.st P).curCkaMsg)
    (hnew_le_other : c.1.1 = gL.epoch P + 1 → c.1.1 ≤ gL.epoch P.other) :
    (∀ Q, (gL.accept P vpL' pos).epoch Q ≤ qep) ∧
    (∀ r ∈ (gL.accept P vpL' pos).trans,
      r.pos.epoch ≤ (gL.accept P vpL' pos).epoch r.pos.sender ∧ r.ct.1.1 = r.pos.epoch) ∧
    (∀ Q, Q.sendsIn ((gL.accept P vpL' pos).epoch Q + 1) = false → 0 < (gL.accept P vpL' pos).epoch Q →
      ∀ Tc, ((gL.accept P vpL' pos).st Q).curCkaMsg = some Tc →
        ∃ σc k, cache1 ((gL.accept P vpL' pos).epoch Q) = some (Tc, σc, k)) ∧
    (∀ r ∈ (gL.accept P vpL' pos).trans, 0 < r.pos.epoch →
      ∀ Tc, r.ct.1.2 = some Tc → ∃ σc k, cache1 r.pos.epoch = some (Tc, σc, k)) ∧
    (∀ Q, (gL.accept P vpL' pos).epoch Q ≤ (gL.accept P vpL' pos).epoch Q.other + 1) ∧
    (∀ Q, (gL.accept P vpL' pos).epoch Q.other < (gL.accept P vpL' pos).epoch Q →
      Q.sendsIn ((gL.accept P vpL' pos).epoch Q) = true) := by
  have hacc_ep : (gL.accept P vpL' pos).epoch = Function.update gL.epoch P (max (gL.epoch P) c.1.1) := by
    dsimp only [GameState.accept, GameState.delete]; rw [hpos_ep]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q; rw [hacc_ep]
    by_cases hQ : Q = P
    · subst Q; simp only [Function.update_self]
      by_cases hnew : c.1.1 = gL.epoch P + 1
      · have := hnew_le_other hnew; have := heq_qep P.other; omega
      · have := heq_qep P; omega
    · simp only [Function.update_of_ne hQ]; exact heq_qep Q
  · intro r' hr'; rw [hacc_ep]
    simp only [GameState.accept, GameState.delete, List.mem_filter] at hr'
    obtain ⟨h1, h2⟩ := htr_ep r' hr'.1; refine ⟨?_, h2⟩
    by_cases hQ : r'.pos.sender = P
    · rw [hQ, Function.update_self]; rw [hQ] at h1; omega
    · rw [Function.update_of_ne hQ]; exact h1
  · intro Q hns_Q hpos_Q Tc hTc; rw [hacc_ep] at hns_Q hpos_Q ⊢; rw [hc1]
    dsimp only [GameState.accept, GameState.delete] at hTc
    by_cases hQ : Q = P
    · subst Q; simp only [Function.update_self] at hns_Q hpos_Q hTc ⊢
      by_cases hnew : c.1.1 = gL.epoch P + 1
      · have hm : max (gL.epoch P) c.1.1 = gL.epoch P + 1 := by omega
        rw [hm, ← hnew, sendsIn_succ_true_of_false P c.1.1 hns] at hns_Q; cases hns_Q
      · have htle_e : c.1.1 ≤ gL.epoch P := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
        have hm : max (gL.epoch P) c.1.1 = gL.epoch P := Nat.max_eq_left htle_e
        rw [hm] at hns_Q hpos_Q ⊢; rw [hcur_le htle_e] at hTc; exact hcurCka P hns_Q hpos_Q Tc hTc
    · simp only [Function.update_of_ne hQ] at hns_Q hpos_Q hTc ⊢; exact hcurCka Q hns_Q hpos_Q Tc hTc
  · intro r' hr' hpos_r Tc hTc; rw [hc1]
    simp only [GameState.accept, GameState.delete, List.mem_filter] at hr'
    exact htr_cache r' hr'.1 hpos_r Tc hTc
  · intro Q; rw [hacc_ep]
    by_cases hnew : c.1.1 = gL.epoch P + 1
    · have hc_le := hnew_le_other hnew; have hle_o := hep_le P.other
      cases Q <;> cases P <;> simp [Party.other, hnew] at hc_le hle_o ⊢ <;> omega
    · have htle_e : c.1.1 ≤ gL.epoch P := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
      rw [Nat.max_eq_left htle_e, Function.update_eq_self]; exact hep_le Q
  · intro Q hlt_Q; rw [hacc_ep] at hlt_Q ⊢
    by_cases hnew : c.1.1 = gL.epoch P + 1
    · have hc_le := hnew_le_other hnew
      have heq_other : gL.epoch P.other = gL.epoch P + 1 := by
        have := hep_le P.other; rw [Party.other_other] at this; omega
      cases Q <;> cases P <;> simp [Party.other, hnew] at heq_other hlt_Q <;> omega
    · have htle_e : c.1.1 ≤ gL.epoch P := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
      rw [Nat.max_eq_left htle_e, Function.update_eq_self] at hlt_Q ⊢; exact hep_sends Q hlt_Q

theorem record_send_core_invs_gen {Γ T σ SS RS M E K : Type}
    {Δ : ℕ} {gL s₁L : GameState (VP Γ T σ SS RS) M (Header T × E)}
    {cache cache1 : ℕ → Option (T × σ × K)}
    {P : Party} {m : M} {vpL' : VP Γ T σ SS RS} {c : Header T × E}
    (hs₁_trans : s₁L.trans = gL.trans)
    (hs₁L_st : s₁L.st = gL.st)
    (hs₁_ep_fn : s₁L.epoch =
      if P.sendsIn (gL.epoch P + 1) then Function.update gL.epoch P (gL.epoch P + 1) else gL.epoch)
    (hc_hdr : c.1 = (if P.sendsIn (gL.epoch P + 1) then gL.epoch P + 1 else gL.epoch P, vpL'.curCkaMsg))
    (htr_ep : ∀ r ∈ gL.trans, r.pos.epoch ≤ gL.epoch r.pos.sender ∧ r.ct.1.1 = r.pos.epoch)
    (hcurCka : ∀ Q, Q.sendsIn (gL.epoch Q + 1) = false → 0 < gL.epoch Q →
      ∀ Tc, (gL.st Q).curCkaMsg = some Tc → ∃ σc k, cache (gL.epoch Q) = some (Tc, σc, k))
    (htr_cache : ∀ r ∈ gL.trans, 0 < r.pos.epoch →
      ∀ Tc, r.ct.1.2 = some Tc → ∃ σc k, cache r.pos.epoch = some (Tc, σc, k))
    (hep_le : ∀ Q, gL.epoch Q ≤ gL.epoch Q.other + 1)
    (hep_sends : ∀ Q, gL.epoch Q.other < gL.epoch Q → Q.sendsIn (gL.epoch Q) = true)
    (hsends_cache : P.sendsIn (gL.epoch P + 1) = true →
      (∃ T' k, vpL'.curCkaMsg = some T' ∧ cache1 (gL.epoch P + 1) = some (T', vpL'.root, k)) ∧
      (∀ t', t' ≠ gL.epoch P + 1 → cache1 t' = cache t'))
    (hns_cache : P.sendsIn (gL.epoch P + 1) = false →
      cache1 = cache ∧ vpL'.curCkaMsg = (gL.st P).curCkaMsg) :
    let g' := s₁L.record Δ P vpL' ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩ false
    (∀ r ∈ g'.trans, r.pos.epoch ≤ g'.epoch r.pos.sender ∧ r.ct.1.1 = r.pos.epoch) ∧
    (∀ Q, Q.sendsIn (g'.epoch Q + 1) = false → 0 < g'.epoch Q →
      ∀ Tc, (g'.st Q).curCkaMsg = some Tc → ∃ σc k, cache1 (g'.epoch Q) = some (Tc, σc, k)) ∧
    (∀ r ∈ g'.trans, 0 < r.pos.epoch →
      ∀ Tc, r.ct.1.2 = some Tc → ∃ σc k, cache1 r.pos.epoch = some (Tc, σc, k)) ∧
    (∀ Q, g'.epoch Q ≤ g'.epoch Q.other + 1) ∧
    (∀ Q, g'.epoch Q.other < g'.epoch Q → Q.sendsIn (g'.epoch Q) = true) := by
  have hs₁_ep : s₁L.epoch P = if P.sendsIn (gL.epoch P + 1) then gL.epoch P + 1 else gL.epoch P := by
    rw [hs₁_ep_fn]; split <;> simp
  have hs₁_ep_other : ∀ Q, Q ≠ P → s₁L.epoch Q = gL.epoch Q := by
    intro Q hQ; rw [hs₁_ep_fn]; split <;> simp [Function.update_of_ne hQ]
  have hheq : P.sendsIn (gL.epoch P + 1) = true → gL.epoch P = gL.epoch P.other :=
    _root_.CryptoGames.SM.Construction.AuthL11.epoch_eq_other_of_sendsIn_succ hep_le hep_sends
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; dsimp only [GameState.record] at hr ⊢
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact ⟨le_rfl, by dsimp only; rw [hc_hdr, hs₁_ep]⟩
    · obtain ⟨h_le, h_eq⟩ := htr_ep r (hs₁_trans ▸ hr'); refine ⟨?_, h_eq⟩
      by_cases hQ : r.pos.sender = P
      · rw [hQ, hs₁_ep]; rw [hQ] at h_le; split <;> omega
      · rw [hs₁_ep_other _ hQ]; exact h_le
  · intro Q hns_Q hpos_Q Tc hTc; dsimp only [GameState.record] at hns_Q hpos_Q hTc ⊢
    by_cases hsends : P.sendsIn (gL.epoch P + 1) = true
    · obtain ⟨⟨T', k, hT', hcL_self⟩, hc_other⟩ := hsends_cache hsends
      have heq_other := hheq hsends
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, hs₁_ep, hsends, ↓reduceIte] at hTc ⊢
        rw [hT'] at hTc; cases hTc; exact ⟨vpL'.root, k, hcL_self⟩
      · simp only [Function.update_of_ne hQ, hs₁_ep_other Q hQ, hs₁L_st] at hns_Q hpos_Q hTc ⊢
        have hne : gL.epoch Q ≠ gL.epoch P + 1 := by
          cases Q <;> cases P <;> simp [Party.other] at hQ heq_other ⊢ <;> omega
        rw [hc_other _ hne]; exact hcurCka Q hns_Q hpos_Q Tc hTc
    · have hns : P.sendsIn (gL.epoch P + 1) = false := Bool.eq_false_iff.mpr hsends
      obtain ⟨hhL1, hcur_eq⟩ := hns_cache hns; subst hhL1
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, hs₁_ep, hns, Bool.false_eq_true, ↓reduceIte] at hpos_Q hTc ⊢
        rw [hcur_eq] at hTc; exact hcurCka P hns hpos_Q Tc hTc
      · simp only [Function.update_of_ne hQ, hs₁_ep_other Q hQ, hs₁L_st] at hns_Q hpos_Q hTc ⊢
        exact hcurCka Q hns_Q hpos_Q Tc hTc
  · intro r hr hpos_r Tc hTc; dsimp only [GameState.record] at hr ⊢
    rcases List.mem_cons.mp hr with rfl | hr'
    · dsimp only at hpos_r hTc ⊢; rw [hc_hdr] at hTc; dsimp only at hTc
      by_cases hsends : P.sendsIn (gL.epoch P + 1) = true
      · obtain ⟨⟨T', k, hT', hcL_self⟩, _⟩ := hsends_cache hsends
        rw [hs₁_ep, hsends]; simp only [↓reduceIte]; rw [hT'] at hTc; cases hTc; exact ⟨vpL'.root, k, hcL_self⟩
      · have hns : P.sendsIn (gL.epoch P + 1) = false := Bool.eq_false_iff.mpr hsends
        obtain ⟨hhL1, hcur_eq⟩ := hns_cache hns; subst hhL1
        rw [hs₁_ep] at hpos_r ⊢; simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpos_r ⊢
        rw [hcur_eq] at hTc; exact hcurCka P hns hpos_r Tc hTc
    · have hr_mem : r ∈ gL.trans := hs₁_trans ▸ hr'
      by_cases hsends : P.sendsIn (gL.epoch P + 1) = true
      · obtain ⟨_, hc_other⟩ := hsends_cache hsends
        have heq_other := hheq hsends; have hr_le := (htr_ep r hr_mem).1
        have hne : r.pos.epoch ≠ gL.epoch P + 1 := by
          cases hS : r.pos.sender <;> cases P <;> simp [Party.other, hS] at heq_other hr_le ⊢ <;> omega
        rw [hc_other _ hne]; exact htr_cache r hr_mem hpos_r Tc hTc
      · have hns : P.sendsIn (gL.epoch P + 1) = false := Bool.eq_false_iff.mpr hsends
        obtain ⟨hhL1, _⟩ := hns_cache hns; subst hhL1; exact htr_cache r hr_mem hpos_r Tc hTc
  · intro Q; dsimp only [GameState.record]; rw [hs₁_ep_fn]
    by_cases hsends : P.sendsIn (gL.epoch P + 1) = true
    · have heq_other := hheq hsends; simp only [hsends, ↓reduceIte]
      cases Q <;> cases P <;> simp [Party.other] at heq_other ⊢ <;> omega
    · simp only [hsends, Bool.false_eq_true, ↓reduceIte]; exact hep_le Q
  · intro Q hlt_Q; dsimp only [GameState.record] at hlt_Q ⊢; rw [hs₁_ep_fn] at hlt_Q ⊢
    by_cases hsends : P.sendsIn (gL.epoch P + 1) = true
    · have heq_other := hheq hsends; simp only [hsends, ↓reduceIte] at hlt_Q ⊢
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self]; exact hsends
      · cases Q <;> cases P <;> simp [Party.other] at hQ heq_other hlt_Q <;> omega
    · simp only [hsends, Bool.false_eq_true, ↓reduceIte] at hlt_Q ⊢; exact hep_sends Q hlt_Q

/-! ### `PRNGBucketAuth` shared stepping & initialization lemmas -/

section BucketAuthCommon

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}

@[local simp] theorem simulateQ_pImpl_liftPBucketAuth [DecidableEq I]
    [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) {α : Type} (q : PRFPRNG.AdversaryComp Sig I K α)
    (s : PRNGBucketAuthState T Sig K I) :
    simulateQ (_root_.CryptoGames.SM.Construction.AuthL11.pImpl prng)
        ((liftPBucketAuth (T := T) q).run s) =
      (simulateQ (_root_.CryptoGames.SM.Construction.AuthL11.pImpl prng) q >>=
        fun a => pure (a, s)) := by
  change simulateQ (_root_.CryptoGames.SM.Construction.AuthL11.pImpl prng)
    (q >>= fun a => pure (a, s)) = _
  simp

theorem resolveCorrRoot_of_none {h : PRNGBucketAuthState T Sig K I} (hcr : h.corrRoot = none)
    (ep : ℕ) (σv : Option Sig) :
    resolveCorrRoot h ep σv = σv := by
  cases σv <;> simp [resolveCorrRoot, hcr]

theorem resolveCorrRoot_eq_of_corrRoot_eq {h1 h2 : PRNGBucketAuthState T Sig K I}
    (hcr : h1.corrRoot = h2.corrRoot) (ep : ℕ) (σv : Option Sig) :
    resolveCorrRoot h1 ep σv = resolveCorrRoot h2 ep σv := by
  simp [resolveCorrRoot, hcr]

theorem resolveCorrRoot_some (h : PRNGBucketAuthState T Sig K I) (ep : ℕ) (σ : Sig) :
    resolveCorrRoot h ep (some σ) = some σ := rfl

theorem resolveCorrRoot_idem (h : PRNGBucketAuthState T Sig K I) (ep : ℕ) (σv : Option Sig) :
    resolveCorrRoot h ep (resolveCorrRoot h ep σv) = resolveCorrRoot h ep σv := by
  cases σv with
  | some σ => rfl
  | none =>
    cases hcr : h.corrRoot with
    | none => simp [resolveCorrRoot, hcr]
    | some p => by_cases he : ep = p.1 <;> simp [resolveCorrRoot, hcr, he]

theorem hooksPRNGBucketAuthHybrid_fsSend [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (ctx P t0 ss h m r) :
    (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t).fsSend ctx P t0 ss h m r =
      pure (some (fs.send ss h m)) := rfl

theorem hooksPRNGBucketAuthHybrid_fsRecv [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (ctx P t0 rs h e r) :
    (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t).fsRecv ctx P t0 rs h e r =
      pure (some (fs.receive rs h e)) := rfl

theorem hooksPRNGBucketAuthHybrid_commit [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (ctx P old new) :
    (hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t).commit ctx P old new =
      pure (some new) := rfl

@[expose] def unsplitRedPRNGAuthBucketHybrid [DecidableEq T] [DecidableEq I] [DecidableEq M]
    [DecidableEq E] [Inhabited E] [SampleableType KC] [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (t : ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    PRFPRNG.Adversary Sig I K :=
  show PRFPRNG.AdversaryComp Sig I K Bool from do
    match ← runPRNGAuthBucketHybrid cka prng fs lam Δcka qep tL t A with
    | none => return false
    | some (_, es, winEp) =>
      match winEp with
      | none => return false
      | some tWin =>
        return (!es.abort && es.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin es.g)

@[expose] def initES_PBucket
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (σv : Option Sig) (kr : KR) (kc : KC) :
    EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketAuthState T Sig K I) :=
  let out := prng.up (prng.init kr) lam
  let vp := mkParties (T := T) (cka.initA kc) (cka.initB kc) σv
    (fs.initSender out.2) (fs.initReceiver out.2)
  { g := { st := fun P => match P with | .A => vp.1 | .B => vp.2, b := false }, h := {} }

@[expose] def postSendBucketP
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ)
    (P : Party) (m_msg : M) (bad : Bool)
    (esP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketAuthState T Sig K I))
    (winEp : Option ℕ)
    (res : Option (Γ × T × Option Sig × SS) × PRNGBucketAuthState T Sig K I) :
    Option (Header T × E) × PRNGBucketAuthEState Γ T Sig SS RS M E K I :=
  match res.1 with
  | none => (none, ({ esP with h := res.2, abort := true }, winEp))
  | some (γ', Tm, σ', ss) =>
    let m := esP.g.epoch P + 1
    let h : Header T := (m, some Tm)
    let fe := fs.send ss h m_msg
    let stP' : VP Γ T (Option Sig) SS RS :=
      { esP.g.st P with tcur := m, γ := γ', curCkaMsg := some Tm, root := σ', vS := some fe.1 }
    let gP₁ := _root_.CryptoGames.SM.Construction.AuthL10.epMgmtNew esP.g (2 + Δcka) P bad
    let rcd : Record M (Header T × E) := ⟨⟨P, m, 1⟩, m_msg, (h, fe.2)⟩
    (some (h, fe.2), ({ esP with g := gP₁.record (2 + Δcka) P stP' rcd false, h := res.2 }, winEp))

theorem stepP_bucket_transmit_new
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ)
    (P : Party) (m_msg : M) (r : Option CCoins)
    (esP : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketAuthState T Sig K I))
    (winEp : Option ℕ) (sp : PRFPRNG.GameState Sig I K)
    (hab : esP.abort = false) (hwin : esP.g.win = false)
    (hid : (esP.g.st P).id = P) (htcur : (esP.g.st P).tcur = esP.g.epoch P)
    (hsend : P.sendsIn (esP.g.epoch P + 1) = true)
    (hqep : ¬ qep < esP.g.epoch P + 1) :
    (simulateQ (_root_.CryptoGames.SM.Construction.AuthL10.pImpl prng)
      (((implPRNGBucketAuth cka prng fs Δcka qep tL (healEpoch tL))
        (.inr (.inl (.inl (.inl (.inl (P, m_msg, r))))))).run (esP, winEp))).run sp =
      (simulateQ (_root_.CryptoGames.SM.Construction.AuthL10.pImpl prng)
        (((hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL (healEpoch tL)).startSend
          (_root_.CryptoGames.SM.Construction.AuthL10.epMgmtNew esP.g (2 + Δcka) P r.isSome)
          P (esP.g.epoch P + 1) (esP.g.st P).γ (esP.g.st P).root r).run esP.h)).run sp >>=
        fun out => pure (postSendBucketP fs Δcka P m_msg r.isSome esP winEp out.1, out.2) := by
  have hep := _root_.CryptoGames.SM.Construction.AuthL10.epMgmt_eq_epMgmtNew
    esP.g (2 + Δcka) qep P r.isSome hsend hqep
  simp only [implPRNGBucketAuth, implPRNGBucketAuthGen, QueryImpl.add_apply, hab, hwin,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, hep, vSend, hooksPRNGBucketAuthHybrid_fsSend,
    _root_.CryptoGames.SM.Construction.AuthL10.epMgmtNew_st, hid, htcur, hsend,
    StateT.run_lift, StateT.run_bind, StateT.run_get,
    pure_bind, bind_assoc, simulateQ_bind]
  congr 1; funext ⟨⟨ans, h'⟩, sp'⟩
  rcases ans with _ | ⟨γ', Tm, σ', ss⟩
  · simp [postSendBucketP, StateT.run_set, StateT.run_pure, simulateQ_pure]
  · simp [postSendBucketP, hid, hab, StateT.run_set, StateT.run_pure, simulateQ_pure]

@[expose] def startSendPBucket_body [DecidableEq I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (tL : Option ℕ) (t m : ℕ) (pl : Bool) (γ : Γ) (σv : Option Sig) (coins : CCoins) :
    HM (PRFPRNG.spec Sig I K) (PRNGBucketAuthState T Sig K I)
      (Option (Γ × T × Option Sig × SS)) := do
  let c := cka.send γ coins
  match ← rootPRNGBucketAuthHybrid prng tL t m pl c.2.2 σv with
  | none => return none
  | some (σ', kVal) =>
    modify fun s => { s with cache := Function.update s.cache m (some (c.2.1, σ', kVal)) }
    return some (c.1, c.2.1, σ', fs.initSender kVal)

theorem startSendPBucket_some_eq [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (ctx : Ctx Γ T (Option Sig) SS RS M E) (P : Party) (m : ℕ) (γ : Γ) (σv : Option Sig)
    (coins : CCoins) (h : PRNGBucketAuthState T Sig K I) :
    (((hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t).startSend ctx P m γ σv (some coins)).run h) =
      (startSendPBucket_body cka prng fs tL t m (postLeak tL ctx) γ σv coins).run h := rfl

theorem startSendPBucket_none_eq [DecidableEq T] [DecidableEq I]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (ctx : Ctx Γ T (Option Sig) SS RS M E) (P : Party) (m : ℕ) (γ : Γ) (σv : Option Sig)
    (h : PRNGBucketAuthState T Sig K I) (sp : PRFPRNG.GameState Sig I K) :
    (simulateQ (_root_.CryptoGames.SM.Construction.AuthL10.pImpl prng)
      (((hooksPRNGBucketAuthHybrid cka prng fs Δcka qep tL t).startSend ctx P m γ σv none).run h)).run sp =
      ($ᵗ CCoins : ProbComp CCoins) >>= fun coins =>
        (simulateQ (_root_.CryptoGames.SM.Construction.AuthL10.pImpl prng)
          ((startSendPBucket_body cka prng fs tL t m (postLeak tL ctx) γ σv coins).run h)).run sp := by
  change (simulateQ (_root_.CryptoGames.SM.Construction.AuthL10.pImpl prng)
    ((StateT.lift (sampleT CCoins) >>= fun coins =>
      startSendPBucket_body cka prng fs tL t m (postLeak tL ctx) γ σv coins).run h)).run sp = _
  simp [StateT.run_lift, StateT.run_bind, simulateQ_bind,
    _root_.CryptoGames.SM.Construction.AuthL10.simulateQ_sampleT_pImpl,
    map_eq_bind_pure_comp, bind_assoc]

theorem initPRNGBucket_run_none_zero
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (kr : KR) :
    (simulateQ (_root_.CryptoGames.SM.Construction.AuthL10.pImpl prng)
      ((initPRNGBucketAuthHybrid cka prng fs lam none 0).run {})).run
      { σ := prng.init kr, b := false } =
    (($ᵗ KC : ProbComp KC) >>= fun kc =>
      let out := prng.up (prng.init kr) lam
      pure ((some (mkParties (cka.initA kc) (cka.initB kc) (some out.1)
        (fs.initSender out.2) (fs.initReceiver out.2)), {}),
        _root_.CryptoGames.SM.Construction.AuthL10.initSP_zero prng kr)) := by
  unfold initPRNGBucketAuthHybrid
  simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind,
    _root_.CryptoGames.SM.Construction.AuthL10.simulateQ_sampleT_pImpl,
    bind_assoc, pure_bind]
  congr 1

theorem initPRNGBucket_run_some
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (l : ℕ) (kr : KR) :
    (simulateQ (_root_.CryptoGames.SM.Construction.AuthL10.pImpl prng)
      ((initPRNGBucketAuthHybrid cka prng fs lam (some l) (l + 2)).run {})).run
      { σ := prng.init kr, b := false } =
    (($ᵗ KC : ProbComp KC) >>= fun kc =>
      let out := prng.up (prng.init kr) lam
      pure ((some (mkParties (cka.initA kc) (cka.initB kc) (some out.1)
        (fs.initSender out.2) (fs.initReceiver out.2)), {}),
        _root_.CryptoGames.SM.Construction.AuthL10.initSP prng lam (some l) kr)) := by
  unfold initPRNGBucketAuthHybrid
  simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind,
    _root_.CryptoGames.SM.Construction.AuthL10.simulateQ_sampleT_pImpl,
    bind_assoc, pure_bind]
  congr 1

end BucketAuthCommon

end

end Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon

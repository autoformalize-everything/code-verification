/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Reductions -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.FSAEAD.Lazy -- proof-setup: allow-public-import
import VCVio.OracleComp.EvalDist.Measure

/-!
# Proof of Lemma 14

**Checked by Lean.** Proves `PrivL14.branch_redCKAPriv_dEq_redPRNGPriv` (ACD19 §5.3.3, Lemma 14):
in the ideal CKA world (`b = true`), `redCKAPriv` is distributionally equal to the real PRF-PRNG
world (`b = false`) of `redPRNGPriv` (`DEV-SM24`).
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory CryptoGames.Lazy
open Function (update update_self update_of_ne)
namespace CryptoGames.SM.Construction.PrivL14

open SM.GameState (accept delete record leak epMgmt afterCorr safeCh inTransit safeInj corrAllowed trivial)
open SM (GameState healedBy maxOpt ltOpt canon lastLeakGuessAdmissible)
open StateT (run_pure run_bind run_get run_set run_modify run_lift)
open CKA.GameState (afterSend afterReceive finished allowCorr canSend canReceive)

open Engine

local notation "uB" => ($ᵗ Bool : ProbComp Bool)

private theorem mem_pure_eq {α : Type} {a b : α} (h : a ∈ support (pure b : ProbComp α)) : a = b := by
  simpa using h

theorem DEq.bind_right_supp {α β : Type} (x : ProbComp α) {f g : α → ProbComp β}
    (h : ∀ a ∈ support x, DEq (f a) (g a)) : DEq (x >>= f) (x >>= g) := fun F => by
  simp only [bind_assoc]
  exact evalDist_bind_congr_of_support x _ _ fun a ha => h a ha F

section GenericEngine

variable {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS : Type}
  {Γ T Sig SS RS M E CCoins : Type} {Γv Sv SSv RSv HS : Type}

local notation "ESg" => EState (VP Γv T Sv SSv RSv) M (Header T × E) HS
local notation "JSg" => EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × OS
local notation "EMg" => EM tspec Γv T Sv SSv RSv M E HS
local notation "SMS" => unifSpec + spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "OImpl" => QueryImpl tspec (StateT OS ProbComp)
local notation "Hkg" => Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv
local notation "VPg" => VP Γv T Sv SSv RSv
local notation "Ctxg" => Ctx Γv T Sv SSv RSv M E

@[expose] def outerFull (oimpl : OImpl) :
    QueryImpl (unifSpec + tspec) (StateT OS ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT OS ProbComp) + oimpl

@[expose] def runHM (oimpl : OImpl) {α : Type}
    (x : HM tspec HS α) (h : HS) (os : OS) : ProbComp ((α × HS) × OS) :=
  (simulateQ (outerFull oimpl) (x.run h)).run os

@[expose] def runEM (oimpl : OImpl) {α : Type}
    (x : EMg α) (s : JSg) : ProbComp (α × JSg) :=
  (fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ (outerFull oimpl) (x.run s.1)).run s.2

@[expose] def privOutP [DecidableEq M] {VPt C HS : Type} (Δ : ℕ) (π : Policy) (b b' : Bool)
    (es : EState VPt M C HS) : ProbComp Bool :=
  if !es.abort && lastLeakGuessAdmissible Δ π.tL π.tStar && canon π.tStar es.g == π.tL then pure (b == b')
  else uB

@[expose] def evalEng [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    (oimpl : OImpl)
    (hk : Hkg)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) (b : Bool)
    (oa : OracleComp SMS Bool) (s : JSg) : ProbComp Bool :=
  runEM oimpl (simulateQ (implE hk Δ qep maxSkip cfg π) oa) s >>=
    fun r => privOutP Δ π b r.1 r.2.1

theorem runEM_pure (oimpl : OImpl) {α : Type} (a : α) (s : JSg) :
    runEM oimpl (pure a : EMg α) s = pure (a, s) := by simp [runEM]

theorem runEM_bind (oimpl : OImpl) {α β : Type}
    (x : EMg α) (f : α → EMg β) (s : JSg) :
    runEM oimpl (x >>= f) s = runEM oimpl x s >>= fun r => runEM oimpl (f r.1) r.2 := by
  simp [runEM, run_bind, simulateQ_bind, map_bind, bind_map_left]

theorem runEM_get (oimpl : OImpl) (s : JSg) :
    runEM oimpl (get : EMg _) s = pure (s.1, s) := by simp [runEM]

theorem ite_bool_true {α : Type} {b : Bool} (hb : b = true) (x y : α) :
    (if b = true then x else y) = x := by rw [hb]; rfl

theorem runEM_abort_pure (oimpl : OImpl) {α : Type} (a : α) (s : JSg) :
    runEM oimpl (do abortE; pure a) s = pure (a, ({ s.1 with abort := true }, s.2)) := by
  simp [runEM, abortE]

theorem runEM_modify_pure (oimpl : OImpl) {α : Type}
    (f : ESg → ESg) (a : α) (s : JSg) :
    runEM oimpl (do modify f; pure a) s = pure (a, (f s.1, s.2)) := by
  simp [runEM]

theorem runEM_liftH (oimpl : OImpl) {α : Type}
    (x : HM tspec HS α) (s : JSg) :
    runEM oimpl (liftH x : EMg α) s =
      (fun r => (r.1.1, ({ s.1 with h := r.1.2 }, r.2))) <$> runHM oimpl x s.1.h s.2 := by
  change (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ (outerFull oimpl) (liftH x s.1)).run s.2 = _
  simp [runHM, liftH]

theorem runEM_coinsE (oimpl : OImpl) (n : ℕ) (s : JSg) :
    runEM oimpl (coinsE n : EMg _) s =
      (fun x => (x, s)) <$> (query (spec := unifSpec) n : ProbComp _) := by
  simp [runEM, coinsE, outerFull, run_lift, simulateQ_query]

theorem simulateQ_outerFull_sampleT (oimpl : OImpl)
    (α : Type) [SampleableType α] (os : OS) :
    (simulateQ (outerFull oimpl) (sampleT (tspec := tspec) α)).run os =
      (·, os) <$> ($ᵗ α : ProbComp α) := by
  simp [sampleT, outerFull, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]

theorem simulateQ_outerFull_privOut [DecidableEq M] {VPt C HS : Type}
    (oimpl : OImpl) (Δ : ℕ) (π : Policy) (b b' : Bool)
    (es : EState VPt M C HS) (os : OS) :
    Prod.fst <$> (simulateQ (outerFull oimpl) (privOut Δ π b b' es)).run os =
      privOutP Δ π b b' es := by
  unfold privOut privOutP
  split <;> simp [outerFull, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]

/-! ### Doomed states -/

@[expose] def MissedTL {St Msg C : Type} (tL : Option ℕ) (g : GameState St Msg C) : Prop :=
  ∃ l, tL = some l ∧ l ≤ g.epoch .A ∧ l ≤ g.epoch .B ∧ l < max (g.epoch .A) (g.epoch .B) ∧
    l ∉ g.leaks

@[expose] def Doom {VPt M C HS : Type} (tL : Option ℕ) (es : EState VPt M C HS) : Prop :=
  es.abort = true ∨ MissedTL tL es.g

theorem privOutP_of_doom [DecidableEq M] {VPt C HS : Type} (Δ : ℕ) (π : Policy) (b b' : Bool)
    (es : EState VPt M C HS) (hd : Doom π.tL es) :
    privOutP Δ π b b' es = uB := by
  rcases hd with hab | ⟨l, htL, -, -, -, hnl⟩
  · simp [privOutP, hab]
  · have hne : (canon π.tStar es.g == some l) = false :=
      beq_eq_false_iff_ne.mpr fun h => hnl (List.mem_filter.mp (List.max?_mem h)).1
    simp [privOutP, htL, hne]

section MissedTLSection
variable {St Msg C : Type} {tL : Option ℕ}

theorem MissedTL.leak {g : GameState St Msg C} {l' : ℕ}
    (hm : MissedTL tL g) (hl' : ∀ l, tL = some l → l < l') : MissedTL tL (g.leak l') := by
  rcases hm with ⟨l, htL, hA, hB, hmax, hnl⟩
  refine ⟨l, htL, hA, hB, hmax, ?_⟩
  simp only [SM.GameState.leak, List.mem_cons, not_or]
  have hlt := hl' l htL
  exact ⟨by cases g.tL <;> simp [maxOpt] <;> omega, hnl⟩

theorem MissedTL.epMgmt {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hm : MissedTL tL g) (he : g.epMgmt Δ qep P bad = some s₁) : MissedTL tL s₁ := by
  unfold SM.GameState.epMgmt at he
  split at he
  · split at he
    · contradiction
    · injection he with he; subst he
      have hm₁ : MissedTL tL (if bad && !g.safeCh Δ P then g.leak (g.epoch P + 1) else g) := by
        split
        · exact hm.leak fun l htL => by
            rcases hm with ⟨l₀, htL₀, hA, hB, -, -⟩
            rw [htL] at htL₀; injection htL₀ with rfl; cases P <;> omega
        · exact hm
      rcases hm₁ with ⟨l, htL, hA, hB, hmax, hnl⟩
      exact ⟨l, htL, by cases P <;> simp only [update, reduceCtorEq, ↓reduceDIte] <;> omega,
        by cases P <;> simp only [update, reduceCtorEq, ↓reduceDIte] <;> omega,
        by cases P <;> simp only [update, reduceCtorEq, ↓reduceDIte] <;> omega, hnl⟩
  · split at he
    · contradiction
    · injection he with he; subst he; exact hm

theorem MissedTL.record {s₁ : GameState St Msg C}
    {Δ : ℕ} {P : Party} {st' : St} {r : Record Msg C} {isChall : Bool}
    (hm : MissedTL tL s₁) : MissedTL tL (s₁.record Δ P st' r isChall) := by
  rcases hm with ⟨l, htL, hA, hB, hmax, hnl⟩; exact ⟨l, htL, hA, hB, hmax, hnl⟩

theorem MissedTL.accept {s : GameState St Msg C}
    {P : Party} {st' : St} {pos : Pos} (hm : MissedTL tL s) : MissedTL tL (s.accept P st' pos) := by
  rcases hm with ⟨l, htL, hA, hB, hmax, hnl⟩
  exact ⟨l, htL, by cases P <;> simp [SM.GameState.accept, delete, update] <;> omega,
    by cases P <;> simp [SM.GameState.accept, delete, update] <;> omega,
    by cases P <;> simp [SM.GameState.accept, delete, update] <;> omega, hnl⟩

theorem MissedTL.afterCorr {s : GameState St Msg C}
    {P : Party} (hm : MissedTL tL s) : MissedTL tL (s.afterCorr P) := by
  rcases hm with ⟨l, htL, hA, hB, hmax, hnl⟩
  unfold SM.GameState.afterCorr
  set s₁ : GameState St Msg C :=
    { s with comp := (s.trans.filter fun r : Record Msg C => r.pos.sender == P.other).map (fun r => r.pos) ++ s.comp }
  have hm₁ : MissedTL tL s₁ := ⟨l, htL, hA, hB, hmax, hnl⟩
  exact hm₁.leak fun l₀ htL₀ => by rw [htL] at htL₀; injection htL₀ with h0; subst h0; exact hmax

end MissedTLSection

theorem runEM_liftH_abort_g (oimpl : OImpl) {α : Type}
    (x : HM tspec HS α) (s : JSg) {r : α × JSg}
    (hr : r ∈ support (runEM oimpl (liftH x) s)) : r.2.1.abort = s.1.abort ∧ r.2.1.g = s.1.g := by
  rw [runEM_liftH, support_map] at hr; rcases hr with ⟨⟨⟨_, _⟩, _⟩, -, rfl⟩; exact ⟨rfl, rfl⟩

private theorem runEM_commitE_missed [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    (oimpl : OImpl)
    (hk : Hkg)
    {tL : Option ℕ} (P : Party) (old new : VPg) (pos : Pos)
    (s : JSg) (hm : MissedTL tL s.1.g)
    {r : Option (Ctxg) × JSg}
    (hr : r ∈ support (runEM oimpl (commitE hk s.1.g P old new pos) s)) :
    Doom tL r.2.1 ∧ ∀ s₁, r.1 = some s₁ → MissedTL tL s₁ := by
  unfold commitE at hr; rw [runEM_bind, mem_support_bind_iff] at hr
  rcases hr with ⟨r₁, hr₁, hr⟩
  have ⟨_, hg₁⟩ := runEM_liftH_abort_g oimpl _ s hr₁
  cases hres : r₁.1 with
  | none =>
    simp only [hres, runEM_abort_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact ⟨Or.inl rfl, fun _ h => by contradiction⟩
  | some new' =>
    simp only [hres, runEM_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; refine ⟨Or.inr (hg₁ ▸ hm), fun s₁ hs₁ => ?_⟩
    injection hs₁ with hs₁; subst hs₁
    rcases hm.accept (P := P) (st' := new) (pos := pos) with ⟨l, htL, hA, hB, hmax, hnl⟩
    exact ⟨l, htL, hA, hB, hmax, hnl⟩

theorem Doom.runEM_implE [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    (oimpl : OImpl)
    (hk : Hkg)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (q : (SMS).Domain) (s : JSg) (hd : Doom π.tL s.1)
    {r : (SMS).Range q × JSg}
    (hr : r ∈ support (runEM oimpl (implE hk Δ qep maxSkip cfg π q) s)) : Doom π.tL r.2.1 := by
  have hm_win : ∀ {g : Ctxg}, MissedTL π.tL g → MissedTL π.tL { g with win := true } :=
    fun ⟨l, h⟩ => ⟨l, h⟩
  have hsend : ∀ {s₁ : Ctxg} {P m isChall} {x : EMg (Option (VPg × (Header T × E)))}
      {f : Option (VPg × (Header T × E)) → EMg (Option (Header T × E))}
      {r : Option (Header T × E) × JSg}, MissedTL π.tL s₁ →
      f none = (do abortE; pure none) →
      (∀ st' ct, f (some (st', ct)) = (do
        modify fun es => { es with g := s₁.record Δ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ isChall }
        pure (some ct))) →
      r ∈ support (runEM oimpl (x >>= f) s) → Doom π.tL r.2.1 := fun hm₁ hfn hfs hr => by
    rw [runEM_bind, mem_support_bind_iff] at hr; rcases hr with ⟨r₁, _, hr⟩
    rcases hvs : r₁.1 with _ | ⟨st', ct⟩
    · rw [hvs, hfn, runEM_abort_pure] at hr; have := mem_pure_eq hr; subst this; exact Or.inl rfl
    · rw [hvs, hfs, runEM_modify_pure] at hr; have := mem_pure_eq hr; subst this; exact Or.inr hm₁.record
  have hab_ret : ∀ {α : Type} {a : α} {r : α × JSg}, s.1.abort = true → r ∈ support (runEM oimpl (pure a) s) → Doom π.tL r.2.1 :=
    fun hab hr => by simp [runEM_pure] at hr; subst hr; exact Or.inl hab
  have hret_m : ∀ {α : Type} {a : α} {r : α × JSg}, MissedTL π.tL s.1.g → r ∈ support (runEM oimpl (pure a) s) → Doom π.tL r.2.1 :=
    fun hm hr => by simp [runEM_pure] at hr; subst hr; exact Or.inr hm
  have hcomm_res : ∀ {β : Type} {P st' pos} {s₁ : JSg} {f : Option Ctxg → EMg β}
      {r : β × JSg}, MissedTL π.tL s₁.1.g →
      (∀ r₂ : Option Ctxg × JSg, r₂.1 = none → r ∈ support (runEM oimpl (f none) r₂.2) → Doom π.tL r₂.2.1 → Doom π.tL r.2.1) →
      (∀ g₁ s₂, MissedTL π.tL g₁ → r ∈ support (runEM oimpl (f (some g₁)) s₂) → Doom π.tL r.2.1) →
      r ∈ support (runEM oimpl (commitE hk s₁.1.g P (s₁.1.g.st P) st' pos >>= f) s₁) → Doom π.tL r.2.1 :=
    fun {β P st' pos s₁ f r} hm₁ hfn hfs hr => by
      rw [runEM_bind, mem_support_bind_iff] at hr; rcases hr with ⟨r₂, hr₂, hr⟩
      have ⟨hd₂, hacc₂⟩ := runEM_commitE_missed oimpl hk P (s₁.1.g.st P) st' pos s₁ hm₁ hr₂
      cases hcm : r₂.1 with
      | none => exact hfn r₂ hcm (hcm ▸ hr) hd₂
      | some g₁ => exact hfs g₁ r₂.2 (hacc₂ g₁ hcm) (hcm ▸ hr)
  rcases q with n | ⟨⟨⟨⟨⟨P, m, rcoins⟩ | ⟨P, m₀, m₁, rcoins⟩⟩ | ⟨P, c⟩⟩ | ⟨P, c⟩⟩ | P⟩
  · change r ∈ support (runEM oimpl (coinsE n) s) at hr
    rw [runEM_coinsE, support_map] at hr; rcases hr with ⟨_, -, rfl⟩; exact hd
  · change r ∈ support (runEM oimpl (transmitE hk Δ qep π ⟨P, m, rcoins⟩) s) at hr
    unfold transmitE at hr; rw [runEM_bind, runEM_get, pure_bind] at hr; dsimp only at hr
    rcases hd with hab | hm
    · simp only [hab, Bool.true_or, ↓reduceIte] at hr; exact hab_ret hab hr
    · split at hr
      · exact hret_m hm hr
      · cases hep : s.1.g.epMgmt Δ qep P rcoins.isSome with
        | none => simp only [hep] at hr; exact hret_m hm hr
        | some s₁ =>
          simp only [hep] at hr; split at hr
          · rw [runEM_abort_pure] at hr; have := mem_pure_eq hr; subst this; exact Or.inl rfl
          · exact hsend (hm.epMgmt hep) rfl (fun _ _ => rfl) hr
  · change r ∈ support (runEM oimpl (challE hk Δ qep cfg π ⟨P, m₀, m₁, rcoins⟩) s) at hr
    unfold challE at hr; rw [runEM_bind, runEM_get, pure_bind] at hr; dsimp only at hr
    rcases hd with hab | hm
    · simp only [hab, Bool.true_or, ↓reduceIte] at hr; exact hab_ret hab hr
    · split at hr
      · exact hret_m hm hr
      · cases hep : s.1.g.epMgmt Δ qep P rcoins.isSome with
        | none => simp only [hep] at hr; exact hret_m hm hr
        | some s₁ =>
          simp only [hep] at hr; split at hr
          · exact hret_m hm hr
          · split at hr
            · rw [runEM_abort_pure] at hr; have := mem_pure_eq hr; subst this; exact Or.inl rfl
            · exact hsend (hm.epMgmt hep) rfl (fun _ _ => rfl) hr
  · change r ∈ support (runEM oimpl (deliverE hk maxSkip cfg ⟨P, c⟩) s) at hr
    unfold deliverE at hr; rw [runEM_bind, runEM_get, pure_bind] at hr; dsimp only at hr
    rcases hd with hab | hm
    · simp only [hab, Bool.true_or, ↓reduceIte] at hr; exact hab_ret hab hr
    · split at hr
      · exact hret_m hm hr
      · cases hit : s.1.g.inTransit P.other c with
        | none => simp only [hit] at hr; exact hret_m hm hr
        | some rec =>
          simp only [hit, runEM_bind, mem_support_bind_iff] at hr; rcases hr with ⟨r₁, hr₁, hr⟩
          have ⟨_, hg₁⟩ := runEM_liftH_abort_g oimpl _ s hr₁
          rcases hvr : r₁.1 with _ | _ | ⟨st', t', i', m'⟩
          · rw [hvr, runEM_abort_pure] at hr; have := mem_pure_eq hr; subst this; exact Or.inl rfl
          · simp only [hvr] at hr; split at hr
            · rw [runEM_modify_pure] at hr; have := mem_pure_eq hr; subst this; exact Or.inr (hm_win (hg₁ ▸ hm))
            · simp [runEM_pure] at hr; subst hr; exact Or.inr (hg₁ ▸ hm)
          · simp only [hvr] at hr
            exact hcomm_res (hg₁ ▸ hm)
              (fun _ _ hr hd₂ => by simp [runEM_pure] at hr; subst hr; exact hd₂)
              (fun g₁ _ hg₁m hr => by
                rw [runEM_modify_pure] at hr; have := mem_pure_eq hr; subst this; dsimp only
                split <;> [exact Or.inr (hm_win hg₁m); exact Or.inr hg₁m])
              (hg₁ ▸ hr)
  · change r ∈ support (runEM oimpl (injectE hk Δ qep cfg ⟨P, c⟩) s) at hr
    unfold injectE at hr; rw [runEM_bind, runEM_get, pure_bind] at hr; dsimp only at hr
    rcases hd with hab | hm
    · simp only [hab, Bool.true_or, ↓reduceIte] at hr; exact hab_ret hab hr
    · split at hr
      · exact hret_m hm hr
      · rw [runEM_bind, mem_support_bind_iff] at hr; rcases hr with ⟨r₁, hr₁, hr⟩
        have ⟨_, hg₁⟩ := runEM_liftH_abort_g oimpl _ s hr₁
        rcases hvr : r₁.1 with _ | _ | ⟨st', t', i', m'⟩
        · rw [hvr, runEM_abort_pure] at hr; have := mem_pure_eq hr; subst this; exact Or.inl rfl
        · simp [hvr, runEM_pure] at hr; subst hr; exact Or.inr (hg₁ ▸ hm)
        · simp only [hvr] at hr; split at hr
          · simp [runEM_pure] at hr; subst hr; exact Or.inr (hg₁ ▸ hm)
          · split at hr
            · exact hcomm_res (hg₁ ▸ hm)
                (fun _ _ hr hd₂ => by simp [runEM_pure] at hr; subst hr; exact hd₂)
                (fun _ _ hg₁m hr => by rw [runEM_modify_pure] at hr; have := mem_pure_eq hr; subst this; exact Or.inr hg₁m)
                (hg₁ ▸ hr)
            · split at hr
              · rw [runEM_modify_pure] at hr; have := mem_pure_eq hr; subst this; exact Or.inr (hm_win (hg₁ ▸ hm))
              · simp [runEM_pure] at hr; subst hr; exact Or.inr (hg₁ ▸ hm)
  · change r ∈ support (runEM oimpl (corrE hk π P) s) at hr
    unfold corrE at hr; rw [runEM_bind, runEM_get, pure_bind] at hr; dsimp only at hr
    rcases hd with hab | hm
    · simp only [hab, Bool.true_or, ↓reduceIte] at hr; exact hab_ret hab hr
    · split at hr
      · exact hret_m hm hr
      · split at hr
        · rw [runEM_abort_pure] at hr; have := mem_pure_eq hr; subst this; exact Or.inl rfl
        · rw [runEM_bind, mem_support_bind_iff] at hr; rcases hr with ⟨r₁, _, hr⟩
          cases hrev : r₁.1 with
          | none => rw [hrev, runEM_abort_pure] at hr; have := mem_pure_eq hr; subst this; exact Or.inl rfl
          | some st => rw [hrev, runEM_modify_pure] at hr; have := mem_pure_eq hr; subst this; exact Or.inr hm.afterCorr

theorem Doom.runEM_simulateQ [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    {α : Type} (oimpl : OImpl)
    (hk : Hkg)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (oa : OracleComp SMS α) (s : JSg) (hd : Doom π.tL s.1)
    {r : α × JSg} (hr : r ∈ support (runEM oimpl (simulateQ (implE hk Δ qep maxSkip cfg π) oa) s)) :
    Doom π.tL r.2.1 := by
  induction oa using OracleComp.inductionOn generalizing s r with
  | pure a => simp [runEM_pure] at hr; subst hr; exact hd
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, runEM_bind, mem_support_bind_iff] at hr
    rcases hr with ⟨r₁, hr₁, hr⟩
    exact ih r₁.1 r₁.2 (Doom.runEM_implE oimpl hk Δ qep maxSkip cfg π q s hd hr₁) hr

private theorem evalEng_doom [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    (oimpl : OImpl)
    (hk : Hkg)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) (b : Bool)
    (oa : OracleComp SMS Bool) (s : JSg) (hd : Doom π.tL s.1) :
    DEq (evalEng oimpl hk Δ qep maxSkip cfg π b oa s) uB := by
  unfold evalEng
  refine (DEq.bind_right_supp _ fun r hr => ?_).trans (DEq.bind_const _ _)
  exact privOutP_of_doom Δ π b r.1 r.2.1
    (Doom.runEM_simulateQ oimpl hk Δ qep maxSkip cfg π oa s hd hr) ▸ DEq.refl _

end GenericEngine

/-! ### Lockstep invariant `Sync` -/

section SyncInvariant

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}

local notation "VPL" => PartyState (Option Γ) T Sig SS RS
local notation "VPR" => PartyState Γ T (Option Sig) SS RS
local notation "CT" => Header T × E
local notation "CtxL" => Ctx (Option Γ) T Sig SS RS M E
local notation "CtxR" => Ctx Γ T (Option Sig) SS RS M E
local notation "ESL" => EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)
local notation "ESR" => EState (PartyState Γ T (Option Sig) SS RS) M (Header T × E) (PRNGState T Sig K)
local notation "JSL" => EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I) × CKA.GameState Γ T
local notation "JSR" => EState (PartyState Γ T (Option Sig) SS RS) M (Header T × E) (PRNGState T Sig K) × PRFPRNG.GameState Sig I K
local notation "SMS" => unifSpec + spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "cGS" => CKA.GameState Γ T
local notation "pGS" => PRFPRNG.GameState Sig I K
local notation "CKAS" => CKAScheme KC Γ CCoins T I
local notation "PRNGS" => PRFPRNG KR Sig I K
local notation "FSS" => FSAEADScheme K SS RS (Header T) M E
local notation "HKS" => Hooks (CKA.spec Γ CCoins T I)
local notation "pCfg(" s ")" => Config.priv s
local notation "moP(" l "," s ")" => Mode.mk false l s
local notation "poP(" l "," s ")" => Policy.mk false l s
local notation "cO(" c "," d "," l ")" => CKA.oracleImpl c d (healEpoch l)
local notation "pO(" p ")" => PRFPRNG.oracleImpl p
local notation "hkC(" c "," p "," f "," d "," l "," s ")" => hooksCKA c p f d (Mode.mk false l s)
local notation "hkP(" c "," p "," f "," l "," s ")" => hooksPRNG c p f (Mode.mk false l s)

@[expose] def eraseSt {St Msg C : Type} (g : GameState St Msg C) : GameState Unit Msg C :=
  { st := fun _ => (), epoch := g.epoch, idx := g.idx, tL := g.tL, trans := g.trans,
    chall := g.chall, comp := g.comp, maxAcc := g.maxAcc, b := g.b, win := g.win,
    leaks := g.leaks, corrs := g.corrs }

section EraseSt
variable {StL StR Msg C : Type} {gL : GameState StL Msg C} {gR : GameState StR Msg C}

theorem eraseSt_epoch (he : eraseSt gL = eraseSt gR) : gL.epoch = gR.epoch :=
  congrArg SM.GameState.epoch he

theorem eraseSt_idx (he : eraseSt gL = eraseSt gR) : gL.idx = gR.idx :=
  congrArg SM.GameState.idx he

theorem eraseSt_chall (he : eraseSt gL = eraseSt gR) : gL.chall = gR.chall :=
  congrArg SM.GameState.chall he

theorem eraseSt_b (he : eraseSt gL = eraseSt gR) : gL.b = gR.b :=
  congrArg SM.GameState.b he

theorem eraseSt_win (he : eraseSt gL = eraseSt gR) : gL.win = gR.win :=
  congrArg SM.GameState.win he

theorem eraseSt_safeCh (he : eraseSt gL = eraseSt gR) (Δ : ℕ) (P : Party) :
    gL.safeCh Δ P = gR.safeCh Δ P := by
  change (eraseSt gL).safeCh Δ P = (eraseSt gR).safeCh Δ P; rw [he]

theorem eraseSt_safeInj (he : eraseSt gL = eraseSt gR) (Δ : ℕ) :
    gL.safeInj Δ = gR.safeInj Δ := by
  change (eraseSt gL).safeInj Δ = (eraseSt gR).safeInj Δ; rw [he]

theorem eraseSt_inTransit [DecidableEq C] (he : eraseSt gL = eraseSt gR) (Q : Party) (c : C) :
    gL.inTransit Q c = gR.inTransit Q c := by
  change (eraseSt gL).inTransit Q c = (eraseSt gR).inTransit Q c; rw [he]

theorem eraseSt_trivial (he : eraseSt gL = eraseSt gR) (Δ : ℕ) (pos : Pos) :
    gL.trivial Δ pos = gR.trivial Δ pos := by
  change (eraseSt gL).trivial Δ pos = (eraseSt gR).trivial Δ pos; rw [he]

theorem eraseSt_corrAllowed (he : eraseSt gL = eraseSt gR) (P : Party) :
    gL.corrAllowed P = gR.corrAllowed P := by
  change (eraseSt gL).corrAllowed P = (eraseSt gR).corrAllowed P; rw [he]

theorem eraseSt_canon (he : eraseSt gL = eraseSt gR) (tStar : ℕ) :
    canon tStar gL = canon tStar gR := by
  change canon tStar (eraseSt gL) = canon tStar (eraseSt gR); rw [he]

theorem eraseSt_leakDoom {s₁L : GameState StL Msg C} {s₁R : GameState StR Msg C} (he : eraseSt gL = eraseSt gR)
    (he₁ : eraseSt s₁L = eraseSt s₁R) (π : Policy) :
    π.leakDoom gL s₁L = π.leakDoom gR s₁R := by
  change π.leakDoom (eraseSt gL) (eraseSt s₁L) = π.leakDoom (eraseSt gR) (eraseSt s₁R); rw [he, he₁]

theorem eraseSt_corrDoom (he : eraseSt gL = eraseSt gR) (π : Policy) (P : Party) :
    π.corrDoom gL P = π.corrDoom gR P := by
  change π.corrDoom (eraseSt gL) P = π.corrDoom (eraseSt gR) P; rw [he]

theorem eraseSt_record (he : eraseSt gL = eraseSt gR) (Δ : ℕ) (P : Party)
    (stL : StL) (stR : StR) (r : Record Msg C) (isChall : Bool) :
    eraseSt (gL.record Δ P stL r isChall) = eraseSt (gR.record Δ P stR r isChall) := by
  have h : ∀ {S : Type} (g : GameState S Msg C) (st : S),
      eraseSt (g.record Δ P st r isChall) = (eraseSt g).record Δ P () r isChall := fun g st => by
    simp only [eraseSt, record, safeCh]; congr 1
  rw [h, h, he]

theorem eraseSt_accept (he : eraseSt gL = eraseSt gR) (P : Party)
    (stL : StL) (stR : StR) (pos : Pos) :
    eraseSt (gL.accept P stL pos) = eraseSt (gR.accept P stR pos) := by
  change (eraseSt gL).accept P () pos = (eraseSt gR).accept P () pos; rw [he]

theorem eraseSt_afterCorr (he : eraseSt gL = eraseSt gR) (P : Party) :
    eraseSt (gL.afterCorr P) = eraseSt (gR.afterCorr P) := by
  change (eraseSt gL).afterCorr P = (eraseSt gR).afterCorr P; rw [he]

private theorem epMgmt_map_eraseSt {St Msg C : Type} (g : GameState St Msg C)
    (Δ qep : ℕ) (P : Party) (bad : Bool) :
    (g.epMgmt Δ qep P bad).map eraseSt = (eraseSt g).epMgmt Δ qep P bad := by
  unfold epMgmt safeCh leak eraseSt; dsimp only
  split <;> [split <;> [rfl; split <;> rfl]; split <;> rfl]

theorem epMgmt_st {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool} (h : g.epMgmt Δ qep P bad = some s₁) : s₁.st = g.st := by
  unfold epMgmt at h
  split at h <;> split at h <;> first | contradiction | (injection h with h; subst h; first | rfl | split <;> rfl)

theorem eraseSt_epMgmt_none (he : eraseSt gL = eraseSt gR) {Δ qep : ℕ} {P : Party}
    {bad : Bool} (hL : gL.epMgmt Δ qep P bad = none) : gR.epMgmt Δ qep P bad = none := by
  have hmap := epMgmt_map_eraseSt gR Δ qep P bad
  rw [← he, ← epMgmt_map_eraseSt gL Δ qep P bad, hL, Option.map_none] at hmap
  exact Option.map_eq_none_iff.mp hmap

theorem eraseSt_epMgmt_some {s₁L : GameState StL Msg C} (he : eraseSt gL = eraseSt gR) {Δ qep : ℕ} {P : Party}
    {bad : Bool} (hL : gL.epMgmt Δ qep P bad = some s₁L) :
    ∃ s₁R, gR.epMgmt Δ qep P bad = some s₁R ∧ eraseSt s₁L = eraseSt s₁R ∧
      s₁L.st = gL.st ∧ s₁R.st = gR.st := by
  have hmap := epMgmt_map_eraseSt gR Δ qep P bad
  rw [← he, ← epMgmt_map_eraseSt gL Δ qep P bad, hL, Option.map_some] at hmap
  rcases Option.map_eq_some_iff.mp hmap with ⟨s₁R, hR, he₁⟩
  exact ⟨s₁R, hR, he₁.symm, epMgmt_st hL, epMgmt_st hR⟩

end EraseSt

@[expose] def GameInv {St Msg T E : Type} (g : GameState St Msg (Header T × E)) : Prop :=
  (∀ r ∈ g.trans, r.ct.1.1 = r.pos.epoch) ∧ (∀ x ∈ g.leaks, ∃ m, g.tL = some m ∧ x ≤ m)

section GameInvSection
variable {St Msg T E : Type}

theorem GameInv.leak {g : GameState St Msg (Header T × E)} {l : ℕ}
    (h : GameInv g) : GameInv (g.leak l) := by
  refine ⟨h.1, fun x hx => ⟨maxOpt g.tL l, rfl, ?_⟩⟩
  simp only [SM.GameState.leak, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact le_rfl
  · rcases h.2 x hx with ⟨m, hm, hxm⟩; rw [hm]; simp [maxOpt]; omega

theorem GameInv.epMgmt {g s₁ : GameState St Msg (Header T × E)}
    {Δ qep : ℕ} {P : Party} {bad : Bool} (h : GameInv g)
    (he : g.epMgmt Δ qep P bad = some s₁) : GameInv s₁ := by
  unfold SM.GameState.epMgmt at he
  split at he <;> split at he
  · contradiction
  · injection he with he; subst he
    have h₁ : GameInv (if bad && !g.safeCh Δ P then g.leak (g.epoch P + 1) else g) := by
      split <;> [exact h.leak; exact h]
    exact ⟨h₁.1, h₁.2⟩
  · contradiction
  · injection he with he; subst he; exact h

theorem GameInv.record {s₁ : GameState St Msg (Header T × E)}
    {Δ : ℕ} {P : Party} {st' : St} {r : Record Msg (Header T × E)} {isChall : Bool}
    (h : GameInv s₁) (hr : r.ct.1.1 = r.pos.epoch) : GameInv (s₁.record Δ P st' r isChall) :=
  ⟨fun r' hr' => by
    rcases List.mem_cons.mp hr' with rfl | ho
    · exact hr
    · exact h.1 r' ho, h.2⟩

theorem GameInv.accept {s : GameState St Msg (Header T × E)}
    {P : Party} {st' : St} {pos : Pos} (h : GameInv s) : GameInv (s.accept P st' pos) :=
  ⟨fun r hr => h.1 r (List.mem_filter.mp hr).1, h.2⟩

theorem GameInv.afterCorr {s : GameState St Msg (Header T × E)}
    {P : Party} (h : GameInv s) : GameInv (s.afterCorr P) := by
  unfold SM.GameState.afterCorr
  set s₁ : GameState St Msg (Header T × E) :=
    { s with comp := (s.trans.filter fun r : Record Msg (Header T × E) => r.pos.sender == P.other).map (fun r => r.pos) ++ s.comp }
  have h₁ : GameInv s₁ := ⟨h.1, h.2⟩
  exact h₁.leak (l := max (s.epoch .A) (s.epoch .B))

theorem GameInv.inTransit_epoch [DecidableEq T] [DecidableEq E]
    {s : GameState St Msg (Header T × E)} {Q : Party} {c : Header T × E}
    {r : Record Msg (Header T × E)} (h : GameInv s) (hit : s.inTransit Q c = some r) :
    r.pos.epoch = c.1.1 := by
  have hp := List.find?_some hit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  rw [← h.1 r (List.mem_of_find?_eq_some hit), hp.2]

end GameInvSection

@[expose] def PartyRel (Δcka : ℕ) (tL : Option ℕ) (tStar : ℕ) (P : Party) (ep : ℕ)
    (vpL : VPL) (vpR : VPR) : Prop :=
  vpL.id = P ∧ vpR.id = P ∧ vpL.tcur = ep ∧ vpR.tcur = ep ∧
  vpL.vS = vpR.vS ∧ vpL.vR = vpR.vR ∧ vpL.curCkaMsg = vpR.curCkaMsg ∧
  vpL.γ = (if tL.isNone || decide (healEpoch tL + Δcka ≤ ep) then some vpR.γ else none) ∧
  vpR.root = (if decide (tStar ≤ ep) || (tL.isSome && decide (ep < healEpoch tL))
    then some vpL.root else none)

@[expose] def CKARel (Δcka : ℕ) (tL : Option ℕ)
    (gL : CtxL) (gR : CtxR)
    (cs : cGS) : Prop :=
  cs.b = true ∧
  ∀ P, tL.isSome = true → gL.epoch P < healEpoch tL + Δcka →
    cs.st P = (gR.st P).γ ∧ cs.epoch P = gL.epoch P

@[expose] def PingPongRel (prng : PRNGS) (Δcka : ℕ) (tL : Option ℕ) (tStar : ℕ)
    (esL : ESL) (esR : ESR) (cs : cGS) : Prop :=
  (∀ t' > max (esL.g.epoch .A) (esL.g.epoch .B), esL.h.cache t' = none ∧ esR.h.cache t' = none) ∧
  ((esL.g.epoch .A = esL.g.epoch .B ∧ (esL.g.st .A).root = (esL.g.st .B).root) ∨
   ∃ P t0 Tc Ik,
     P.sendsIn (t0 + 1) = true ∧ esL.g.epoch P = t0 + 1 ∧ esL.g.epoch P.other = t0 ∧
     esL.h.cache (t0 + 1) = some (Tc, Ik) ∧
     (let p := prng.up (esL.g.st P.other).root Ik
      esR.h.cache (t0 + 1) = some (Tc,
        (if decide (tStar ≤ t0 + 1) || (tL.isSome && decide (t0 + 1 < healEpoch tL))
         then some p.1 else none), p.2) ∧
      (esL.g.st P).root = p.1) ∧
     (tL.isSome = true → t0 < healEpoch tL + Δcka → cs.epoch P = t0 + 1 ∧ cs.lastMsg = some Tc))

@[expose] def PRNGRel (tL : Option ℕ) (tStar : ℕ)
    (gL : CtxL) (ps : pGS) : Prop :=
  let tmax := max (gL.epoch .A) (gL.epoch .B)
  tmax < tStar →
    ps.b = false ∧ ps.prf = false ∧ ps.prng = false ∧
    ps.corr = (tL.isSome && decide (tmax < healEpoch tL)) ∧
    ps.σ = (gL.st (Party.senderOf tmax)).root

/-- Full lockstep invariant between Left (`redCKA`) and Right (`redPRNG`) joint states. -/
@[expose] def Sync (prng : PRNGS) (Δcka : ℕ) (tL : Option ℕ) (tStar : ℕ)
    (sL : JSL) (sR : JSR) : Prop :=
  sL.1.abort = false ∧ sR.1.abort = false ∧ eraseSt sL.1.g = eraseSt sR.1.g ∧
  GameInv sL.1.g ∧
  (∀ P, PartyRel Δcka tL tStar P (sL.1.g.epoch P) (sL.1.g.st P) (sR.1.g.st P)) ∧
  CKARel Δcka tL sL.1.g sR.1.g sL.2 ∧
  PingPongRel prng Δcka tL tStar sL.1 sR.1 sL.2 ∧
  PRNGRel tL tStar sL.1.g sR.2

theorem Sync.privOutP_eq [DecidableEq M] (prng : PRNGS) (Δcka : ℕ) (tL : Option ℕ)
    (tStar : ℕ) (b b' : Bool) {sL : JSL} {sR : JSR} (hs : Sync prng Δcka tL tStar sL sR) :
    privOutP (2 + Δcka) poP(tL,tStar) b b' sL.1 =
      privOutP (2 + Δcka) poP(tL,tStar) b b' sR.1 := by
  rcases hs with ⟨habL, habR, he, -⟩
  simp only [privOutP, habL, habR, eraseSt_canon he tStar]

theorem sendsIn_other (P : Party) (t : ℕ) : P.other.sendsIn t = !(P.sendsIn t) := by
  rw [Bool.eq_iff_iff]; cases P <;> simp [Party.other, Party.sendsIn]

theorem sendsIn_succ (P : Party) (t : ℕ) : P.sendsIn (t + 1) = !(P.sendsIn t) := by
  rw [Bool.eq_iff_iff]; cases P <;> simp [Party.sendsIn] <;> omega

theorem senderOf_eq_of_sendsIn {P : Party} {t : ℕ} (h : P.sendsIn t = true) :
    Party.senderOf t = P := by
  cases P <;> simp [Party.sendsIn, Party.senderOf] at h ⊢ <;> omega

theorem PingPongRel.synced_of_sendsIn {prng : PRNGS} {Δcka : ℕ} {tL : Option ℕ}
    {tStar : ℕ} {esL : ESL} {esR : ESR} {cs : cGS} {P : Party}
    (hpp : PingPongRel prng Δcka tL tStar esL esR cs)
    (hs : P.sendsIn (esL.g.epoch P + 1) = true) :
    esL.g.epoch .A = esL.g.epoch .B ∧ (esL.g.st .A).root = (esL.g.st .B).root := by
  rcases hpp.2 with hsync | ⟨Q, t0, _, _, hQ, hepQ, hepQo, -⟩
  · exact hsync
  · rcases (by cases P <;> cases Q <;> decide : P = Q ∨ P = Q.other) with rfl | rfl
    · rw [hepQ, sendsIn_succ, hQ] at hs; contradiction
    · rw [hepQo, sendsIn_other, hQ] at hs; contradiction

theorem PingPongRel.recv_step {prng : PRNGS} {Δcka : ℕ} {tL : Option ℕ}
    {tStar : ℕ} {esL : ESL} {esR : ESR} {cs : cGS}
    (hpp : PingPongRel prng Δcka tL tStar esL esR cs) (P : Party) :
    let ep := esL.g.epoch P
    (esL.h.cache (ep + 1) = none ∧ esR.h.cache (ep + 1) = none) ∨
    (P.other.sendsIn (ep + 1) = true ∧ esL.g.epoch P.other = ep + 1 ∧
     ∃ Tc Ik, esL.h.cache (ep + 1) = some (Tc, Ik) ∧
       (let p := prng.up (esL.g.st P).root Ik
        esR.h.cache (ep + 1) = some (Tc,
          (if decide (tStar ≤ ep + 1) || (tL.isSome && decide (ep + 1 < healEpoch tL))
           then some p.1 else none), p.2) ∧
        (esL.g.st P.other).root = p.1) ∧
       (tL.isSome = true → ep < healEpoch tL + Δcka → cs.epoch P.other = ep + 1 ∧ cs.lastMsg = some Tc)) := by
  intro ep
  rcases hpp with ⟨hcache, ⟨hAB, _⟩ | ⟨Q, t0, Tc, Ik, hQ, hepQ, hepQo, hcL, hcR, hcs⟩⟩
  · exact Or.inl (hcache _ (by cases P <;> dsimp [ep] <;> omega))
  · rcases (by cases P <;> cases Q <;> decide : P = Q ∨ P = Q.other) with rfl | rfl
    · exact Or.inl (hcache _ (by cases P <;> dsimp [ep] at hepQ hepQo ⊢ <;> omega))
    · right; rw [Party.other_other]; have hep : ep = t0 := hepQo; rw [hep]
      exact ⟨hQ, hepQ, Tc, Ik, hcL, hcR, hcs⟩

section RunHMLemmas

variable {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS HS : Type}

theorem runHM_pure (oimpl : QueryImpl tspec (StateT OS ProbComp)) {α : Type} (a : α) (h : HS) (os : OS) :
    runHM oimpl (pure a : HM tspec HS α) h os = pure ((a, h), os) := by simp [runHM]

theorem runHM_bind (oimpl : QueryImpl tspec (StateT OS ProbComp)) {α β : Type}
    (x : HM tspec HS α) (f : α → HM tspec HS β) (h : HS) (os : OS) :
    runHM oimpl (x >>= f) h os = runHM oimpl x h os >>= fun r => runHM oimpl (f r.1.1) r.1.2 r.2 := by
  simp [runHM, run_bind, simulateQ_bind]

theorem runHM_get (oimpl : QueryImpl tspec (StateT OS ProbComp)) (h : HS) (os : OS) :
    runHM oimpl (get : HM tspec HS HS) h os = pure ((h, h), os) := by simp [runHM]

theorem runHM_modify (oimpl : QueryImpl tspec (StateT OS ProbComp)) (f : HS → HS) (h : HS) (os : OS) :
    runHM oimpl (modify f : HM tspec HS Unit) h os = pure (((), f h), os) := by simp [runHM]

theorem runHM_sampleT (oimpl : QueryImpl tspec (StateT OS ProbComp))
    (α : Type) [SampleableType α] (h : HS) (os : OS) :
    runHM oimpl (StateT.lift (sampleT α) : HM tspec HS α) h os =
      (fun x => ((x, h), os)) <$> ($ᵗ α : ProbComp α) := by
  simp [runHM, run_lift, simulateQ_outerFull_sampleT, map_eq_bind_pure_comp]

end RunHMLemmas

section RunHMCKA

variable [SampleableType CCoins] [SampleableType I]
  (cka : CKAScheme KC Γ CCoins T I) (Δcka tH : ℕ)

theorem runHM_liftC_corr (P : Party) (h : CKAState T I) (cs : cGS) :
    runHM (CKA.oracleImpl cka Δcka tH) (liftC (CKA.corrQuery P)) h cs =
      pure ((if cs.allowCorr tH || cs.finished Δcka tH P then some (cs.st P) else none, h), cs) := by
  simp [runHM, liftC, CKA.corrQuery, outerFull, CKA.oracleImpl, CKA.corrImpl, run_lift, simulateQ_query]
  split <;> simp

theorem runHM_liftC_receive (P : Party) (h : CKAState T I) (cs : cGS) :
    runHM (CKA.oracleImpl cka Δcka tH) (liftC (CKA.receiveQuery P)) h cs =
      if !(cs.canReceive P) then pure ((none, h), cs)
      else match cs.lastMsg with
        | none => pure ((none, h), cs)
        | some Tc => pure ((some (), h), cs.afterReceive P (cka.receive (cs.st P) Tc).1) := by
  simp [runHM, liftC, CKA.receiveQuery, outerFull, CKA.oracleImpl, CKA.receiveImpl, run_lift, simulateQ_query]
  cases cs.canReceive P
  · simp
  · cases cs.lastMsg <;> simp

theorem runHM_liftC_sendBad (P : Party) (c : CCoins) (h : CKAState T I) (cs : cGS) :
    runHM (CKA.oracleImpl cka Δcka tH) (liftC (CKA.sendWithAdversaryCoinsQuery P c)) h cs =
      if !(cs.canSend P) || !decide (cs.epoch P + 1 + 2 ≤ tH) then pure ((none, h), cs)
      else let out := cka.send (cs.st P) c; pure ((some out.2, h), cs.afterSend P out.1 out.2.1) := by
  by_cases h1 : cs.canSend P <;>
    simp [runHM, liftC, CKA.sendWithAdversaryCoinsQuery, outerFull, CKA.oracleImpl,
      CKA.sendWithAdversaryCoinsImpl, run_lift, simulateQ_query, h1]
  split <;> simp

theorem runHM_liftC_send (P : Party) (h : CKAState T I) (cs : cGS) :
    runHM (CKA.oracleImpl cka Δcka tH) (liftC (CKA.sendQuery P)) h cs =
      if !(cs.canSend P) || cs.epoch P + 1 == tH then pure ((none, h), cs)
      else (fun r => let out := cka.send (cs.st P) r
        ((some out.2, h), cs.afterSend P out.1 out.2.1)) <$> ($ᵗ CCoins : ProbComp CCoins) := by
  by_cases h1 : cs.canSend P <;> by_cases h2 : cs.epoch P + 1 = tH <;>
    simp [runHM, liftC, CKA.sendQuery, outerFull, CKA.oracleImpl, CKA.sendImpl,
      run_lift, simulateQ_query, h1, h2, map_eq_bind_pure_comp]

theorem runHM_liftC_chall (P : Party) (h : CKAState T I) (cs : cGS) (hb : cs.b = true) :
    runHM (CKA.oracleImpl cka Δcka tH) (liftC (CKA.challQuery P)) h cs =
      if !(cs.canSend P) || cs.epoch P + 1 != tH then pure ((none, h), cs)
      else (do
        let r ← ($ᵗ CCoins : ProbComp CCoins)
        let out := cka.send (cs.st P) r
        let I' ← ($ᵗ I : ProbComp I)
        pure ((some (out.2.1, I'), h), cs.afterSend P out.1 out.2.1)) := by
  by_cases h1 : cs.canSend P <;> by_cases h2 : cs.epoch P + 1 = tH <;>
    simp [runHM, liftC, CKA.challQuery, outerFull, CKA.oracleImpl, CKA.challImpl,
      run_lift, simulateQ_query, hb, afterSend, h1, h2]

end RunHMCKA

section RunHMPRNG

variable [SampleableType I] [SampleableType K] [DecidableEq I] (prng : PRFPRNG KR Sig I K)

theorem runHM_liftP_process_some (Ik : I) (h : PRNGState T Sig K)
    (ps : pGS) (hprf : ps.prf = false) :
    runHM pO(prng) (liftP (PRFPRNG.processQuery (some Ik))) h ps =
      let p := prng.up ps.σ Ik; pure ((some p.2, h), { ps with σ := p.1, corr := ps.corr }) := by
  simp [runHM, liftP, PRFPRNG.processQuery, outerFull, PRFPRNG.oracleImpl,
    PRFPRNG.processImpl, PRFPRNG.samIfNec, run_lift, simulateQ_query, hprf]

theorem runHM_liftP_process_none (h : PRNGState T Sig K)
    (ps : pGS) (hprf : ps.prf = false) :
    runHM pO(prng) (liftP (PRFPRNG.processQuery none)) h ps =
      (fun Ik => let p := prng.up ps.σ Ik
        ((some p.2, h), { ps with σ := p.1, corr := false })) <$> ($ᵗ I : ProbComp I) := by
  simp [runHM, liftP, PRFPRNG.processQuery, outerFull, PRFPRNG.oracleImpl,
    PRFPRNG.processImpl, PRFPRNG.samIfNec, run_lift, simulateQ_query, hprf, map_eq_bind_pure_comp]

theorem runHM_liftP_corr (h : PRNGState T Sig K)
    (ps : pGS) (hprf : ps.prf = false) :
    runHM pO(prng)
      (liftP (PRFPRNG.corrQuery (State := Sig) (Input := I) (Output := K))) h ps =
      pure ((some ps.σ, h), { ps with corr := true }) := by
  simp [runHM, liftP, PRFPRNG.corrQuery, outerFull, PRFPRNG.oracleImpl,
    PRFPRNG.corrImpl, run_lift, simulateQ_query, hprf]

theorem runHM_processCorr_some (Ik : I) (h : PRNGState T Sig K)
    (ps : pGS) (hprf : ps.prf = false) :
    runHM pO(prng) (processCorr (some Ik)) h ps =
      let p := prng.up ps.σ Ik; pure ((some (some p.1, p.2), h), { ps with σ := p.1, corr := true }) := by
  unfold processCorr
  rw [runHM_bind, runHM_liftP_process_some prng Ik h ps hprf, pure_bind]
  dsimp only
  rw [runHM_bind, runHM_liftP_corr prng h { ps with σ := (prng.up ps.σ Ik).1, corr := ps.corr } hprf]
  simp [runHM_pure]

theorem validGuess_healed {Δcka : ℕ} {tL : Option ℕ} {tStar : ℕ}
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL tStar = true) :
    tL = none ∨ ∃ l, tL = some l ∧ healEpoch tL = l + 2 ∧ healEpoch tL + Δcka ≤ tStar := by
  cases tL with
  | none => exact Or.inl rfl
  | some l => simp [lastLeakGuessAdmissible, healedBy] at hvg; exact Or.inr ⟨l, rfl, rfl, by dsimp [healEpoch]; omega⟩

private theorem runHM_rootPRNG_known {Δcka : ℕ} {tL : Option ℕ} {tStar t : ℕ} {Ik : I} {σ : Sig}
    {σv : Option Sig} (h : PRNGState T Sig K) (ps : pGS)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL tStar = true)
    (hσv : tStar < t → σv = (if decide (tStar ≤ t - 1) || (tL.isSome && decide (t - 1 < healEpoch tL)) then some σ else none))
    (ht0 : 0 < t → (t - 1 < tStar → ps.b = false ∧ ps.prf = false ∧ ps.prng = false ∧
      ps.corr = (tL.isSome && decide (t - 1 < healEpoch tL)) ∧ ps.σ = σ))
    (hz : t = 0 → ps.b = false ∧ ps.prf = false ∧ ps.prng = false ∧ ps.corr = false ∧ ps.σ = σ)
    (hnotH : ¬(tL.isSome = true ∧ t = healEpoch tL)) :
    ∃ ps',
      runHM pO(prng) (rootPRNG prng moP(tL,tStar) t Ik σv) h ps =
        pure ((some (if decide (tStar ≤ t) || (tL.isSome && decide (t < healEpoch tL))
                     then some (prng.up σ Ik).1 else none, (prng.up σ Ik).2), h), ps') ∧
      (t < tStar → ps'.b = false ∧ ps'.prf = false ∧ ps'.prng = false ∧
        ps'.corr = (tL.isSome && decide (t < healEpoch tL)) ∧ ps'.σ = (prng.up σ Ik).1) := by
  unfold rootPRNG
  by_cases hgt : tStar < t
  · have hle1 : decide (tStar ≤ t - 1) = true := decide_eq_true (by omega)
    have hle2 : decide (tStar ≤ t) = true := decide_eq_true (by omega)
    simp only [hgt, ↓reduceIte, hσv hgt, hle1, Bool.true_or, hle2, runHM_pure]
    exact ⟨ps, rfl, fun hlt => absurd hlt (by omega)⟩
  · have hcond : ((moP(tL,tStar) : Mode).tL.isSome && decide (t = (moP(tL,tStar) : Mode).tH)) = false :=
      Bool.and_eq_false_imp.mpr fun h1 => decide_eq_false fun h2 => hnotH ⟨h1, h2⟩
    have hps_base : t ≤ tStar → ps.b = false ∧ ps.prf = false ∧ ps.prng = false ∧ ps.σ = σ ∧
        (ps.corr = if 0 < t then (tL.isSome && decide (t - 1 < healEpoch tL)) else false) := fun _ => by
      by_cases hpos : 0 < t
      · rcases ht0 hpos (by omega) with ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h5, by simp [hpos, h4]⟩
      · rcases hz (by omega) with ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h5, by simp [hpos, h4]⟩
    rcases hps_base (by omega) with ⟨hb, hprf, hprng, hσ, hcorr_eq⟩
    simp only [hgt, ↓reduceIte]
    by_cases heq : t = tStar
    · subst heq; simp only [↓reduceIte, hcond, Bool.false_eq_true]
      have hcorr : ps.corr = false := by
        rw [hcorr_eq]; split
        · rcases validGuess_healed hvg with rfl | ⟨l, rfl, hH, hle⟩
          · rfl
          · have hne : t ≠ healEpoch (some l) := fun h => hnotH ⟨rfl, h⟩
            simp [decide_eq_false (by omega : ¬(t - 1 < healEpoch (some l)))]
        · rfl
      have hchall : runHM pO(prng) (liftP (PRFPRNG.challPrfQuery Ik)) h ps =
          pure ((some (prng.up ps.σ Ik), h), { ps with prf := true }) := by
        simp [runHM, liftP, PRFPRNG.challPrfQuery, outerFull, PRFPRNG.oracleImpl,
          PRFPRNG.challPrfImpl, run_lift, simulateQ_query, hb, hcorr, hprng]
      rw [runHM_bind, hchall, pure_bind]; dsimp only; rw [runHM_pure]
      exact ⟨{ ps with prf := true }, by simp [hσ], fun hlt => absurd hlt (by omega)⟩
    · have hlt : t < tStar := by omega
      have hnotle : decide (tStar ≤ t) = false := decide_eq_false (by omega)
      simp only [heq, ↓reduceIte, hcond, Bool.false_eq_true]
      by_cases hltH : tL.isSome = true ∧ t < healEpoch tL
      · have hcond2 : ((moP(tL,tStar) : Mode).tL.isSome && decide (t < (moP(tL,tStar) : Mode).tH)) = true := by
          simp [Mode.tH, hltH.1, hltH.2]
        simp only [hcond2, ↓reduceIte]
        rw [runHM_processCorr_some prng Ik h ps hprf, hσ]
        exact ⟨{ ps with σ := (prng.up σ Ik).1, corr := true }, by simp [hnotle, hltH.1, hltH.2],
          fun _ => ⟨hb, hprf, hprng, by simp [hltH.1, hltH.2], rfl⟩⟩
      · have hfalse : (tL.isSome && decide (t < healEpoch tL)) = false :=
          Bool.and_eq_false_imp.mpr fun h1 => decide_eq_false fun h2 => hltH ⟨h1, h2⟩
        have hcond2 : ((moP(tL,tStar) : Mode).tL.isSome && decide (t < (moP(tL,tStar) : Mode).tH)) = false := hfalse
        simp only [hcond2, Bool.false_eq_true, ↓reduceIte]
        rw [runHM_bind, runHM_liftP_process_some prng Ik h ps hprf, pure_bind]; dsimp only; rw [hσ, runHM_pure]
        refine ⟨{ ps with σ := (prng.up σ Ik).1, corr := ps.corr }, by simp [hnotle, hfalse], fun _ => ⟨hb, hprf, hprng, ?_, rfl⟩⟩
        rw [hfalse, hcorr_eq]; split
        · exact Bool.and_eq_false_imp.mpr fun h1 => decide_eq_false (by
            have hne : t ≠ healEpoch tL := fun h => hnotH ⟨h1, h⟩
            have hnl : ¬(t < healEpoch tL) := fun h => hltH ⟨h1, h⟩; omega)
        · rfl

private theorem runHM_rootPRNG_heal {Δcka : ℕ} {tL : Option ℕ} {tStar t : ℕ} {Ik : I} {σ : Sig}
    {σv : Option Sig} (h : PRNGState T Sig K) (ps : pGS)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL tStar = true)
    (htL : tL.isSome = true) (htH : t = healEpoch tL)
    (hps : ps.b = false ∧ ps.prf = false ∧ ps.prng = false ∧ ps.σ = σ) :
    ∃ ps' : I → pGS,
      runHM pO(prng) (rootPRNG prng moP(tL,tStar) t Ik σv) h ps =
        (fun Ir => let p := prng.up σ Ir
          ((some (if decide (tStar ≤ t) || (tL.isSome && decide (t < healEpoch tL))
                  then some p.1 else none, p.2), h), ps' Ir)) <$> ($ᵗ I : ProbComp I) ∧
      (∀ Ir, t < tStar → (ps' Ir).b = false ∧ (ps' Ir).prf = false ∧ (ps' Ir).prng = false ∧
        (ps' Ir).corr = (tL.isSome && decide (t < healEpoch tL)) ∧ (ps' Ir).σ = (prng.up σ Ir).1) := by
  have hng : ¬(tStar < t) := by
    rcases validGuess_healed hvg with rfl | ⟨l, _, _, _⟩
    · simp at htL
    · omega
  rcases hps with ⟨hb, hprf, hprng, hσ⟩
  have hcond : ((moP(tL,tStar) : Mode).tL.isSome && decide (t = (moP(tL,tStar) : Mode).tH)) = true := by
    simp [Mode.tH, htL, htH]
  unfold rootPRNG; simp only [hng, ↓reduceIte]
  by_cases heq : t = tStar
  · subst heq; simp only [↓reduceIte, hcond]
    have hch : runHM pO(prng) (liftP (PRFPRNG.challPrngQuery none)) h ps =
        (fun Ir => let p := prng.up ps.σ Ir
          ((some p.2, h), { ps with σ := p.1, corr := false, prng := true })) <$> ($ᵗ I : ProbComp I) := by
      simp [runHM, liftP, PRFPRNG.challPrngQuery, outerFull, PRFPRNG.oracleImpl, PRFPRNG.challPrngImpl,
        PRFPRNG.samIfNec, run_lift, simulateQ_query, hb, hprf, map_eq_bind_pure_comp]
    rw [runHM_bind, hch]
    refine ⟨fun Ir => { ps with σ := (prng.up σ Ir).1, corr := true, prng := true }, ?_, fun _ hlt => absurd hlt (by omega)⟩
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
    refine bind_congr fun Ir => ?_
    rw [runHM_bind, runHM_liftP_corr prng h { ps with σ := (prng.up ps.σ Ir).1, corr := false, prng := true } hprf]
    simp [runHM_pure, hσ]
  · simp only [heq, ↓reduceIte, hcond]; rw [runHM_bind, runHM_liftP_process_none prng h ps hprf]
    have hnotle : decide (tStar ≤ t) = false := decide_eq_false (by omega)
    have hnotltH : decide (t < healEpoch tL) = false := decide_eq_false (by omega)
    refine ⟨fun Ir => { ps with σ := (prng.up σ Ir).1, corr := false }, ?_, fun Ir _ => by simp [hb, hprf, hprng, hnotltH]⟩
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
    exact bind_congr fun Ir => by simp [runHM_pure, hσ, hnotle, hnotltH]

end RunHMPRNG

/-! ### Receive and corruption step lemmas -/

theorem epochs_of_not_corr_doom {St Msg C : Type} {tL : Option ℕ} {tStar : ℕ}
    {g : GameState St Msg C} {P : Party}
    (hld : Policy.leakDoom poP(tL,tStar) g (g.afterCorr P) = false)
    (hcd : Policy.corrDoom poP(tL,tStar) g P = false) :
    tStar ≤ g.epoch P ∨
      ∃ l, tL = some l ∧ max (g.epoch .A) (g.epoch .B) ≤ l ∧ g.epoch P ≤ l := by
  set tmax := max (g.epoch .A) (g.epoch .B); set L := maxOpt g.tL tmax
  have hPmax : g.epoch P ≤ tmax := by cases P <;> simp [tmax]
  have htmaxL : tmax ≤ L := by dsimp [L]; cases g.tL <;> simp [maxOpt]
  have hmem : L ∈ (g.afterCorr P).leaks := by simp [afterCorr, leak, L, tmax]
  unfold Policy.leakDoom at hld; dsimp only at hld
  rcases Bool.or_eq_false_iff.mp hld with ⟨hld1, hld2⟩
  rw [List.any_eq_false] at hld1
  by_cases hlt : L < tStar
  · have h1 := hld1 L hmem; simp only [hlt, decide_true, Bool.and_true] at h1
    cases tL with
    | none => simp [ltOpt] at h1
    | some l =>
      simp only [ltOpt, decide_eq_true_eq, not_lt] at h1
      exact Or.inr ⟨l, rfl, htmaxL.trans h1, hPmax.trans (htmaxL.trans h1)⟩
  · left
    have hany : ((g.afterCorr P).leaks.any fun l => decide (tStar ≤ l)) = true :=
      List.any_eq_true.mpr ⟨L, hmem, decide_eq_true (by omega)⟩
    rw [hany, Bool.true_and, decide_eq_false_iff_not, not_lt] at hld2
    have hgetmax : tStar ≤ tmax := hld2.trans (by cases Party.senderOf tStar <;> simp [tmax])
    by_cases hPs : P = Party.senderOf tStar
    · subst hPs; exact hld2
    · have hPr : P = Party.receiverOf tStar := by
        unfold Party.receiverOf; cases P <;> cases hS' : Party.senderOf tStar <;> simp_all [Party.other]
      subst hPr; unfold Policy.corrDoom at hcd; dsimp only at hcd
      have hgt : decide (tStar ≤ max (g.epoch .A) (g.epoch .B)) = true := decide_eq_true hgetmax
      simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hgt, Bool.and_true, Bool.true_and,
        decide_eq_false_iff_not, not_lt] at hcd
      exact hcd

theorem runHM_reveal_sync [DecidableEq T] [SampleableType CCoins] [SampleableType I]
    [SampleableType K] [DecidableEq I]
    (cka : CKAS) (prng : PRNGS)
    (fs : FSS) (Δcka : ℕ) (tL : Option ℕ) (tStar : ℕ)
    (P : Party) (esL : ESL) (cs : cGS) (esR : ESR) (ps : pGS)
    (hs : Sync prng Δcka tL tStar (esL, cs) (esR, ps))
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL tStar = true)
    (hld : Policy.leakDoom poP(tL,tStar) esL.g (esL.g.afterCorr P) = false)
    (hcd : Policy.corrDoom poP(tL,tStar) esL.g P = false) :
    let rp := realParty (esR.g.st P) (esR.g.st P).γ (esL.g.st P).root (esL.g.st P).vS (esL.g.st P).vR
    runHM cO(cka,Δcka,tL)
      ((hkC(cka,prng,fs,Δcka,tL,tStar)).reveal esL.g P (esL.g.st P)) esL.h cs =
      pure ((some rp, esL.h), cs) ∧
    runHM pO(prng)
      ((hkP(cka,prng,fs,tL,tStar)).reveal esR.g P (esR.g.st P)) esR.h ps =
      pure ((some rp, esR.h), ps) := by
  rcases hs with ⟨_, _, _, _, hp, hcka, _, _⟩; dsimp only at hp hcka
  rcases hp P with ⟨hidL, hidR, htcurL, htcurR, hvS, hvR, hTcur, hγ, hroot⟩
  have hreal : realParty (esL.g.st P) (esR.g.st P).γ (esL.g.st P).root (esL.g.st P).vS (esL.g.st P).vR =
      realParty (esR.g.st P) (esR.g.st P).γ (esL.g.st P).root (esL.g.st P).vS (esL.g.st P).vR := by
    simp [realParty, hidL, hidR, htcurL, htcurR, hTcur]
  have hep := epochs_of_not_corr_doom hld hcd
  have hroot_some : (esR.g.st P).root = some (esL.g.st P).root := by
    rw [hroot]; rcases hep with hge | ⟨l, htL, _, hPl⟩
    · simp [hge]
    · simp [htL, show esL.g.epoch P < healEpoch (some l) by dsimp [healEpoch]; omega]
  constructor
  · unfold hooksCKA; dsimp only; rw [hγ]
    by_cases hγc : (tL.isNone || decide (healEpoch tL + Δcka ≤ esL.g.epoch P)) = true
    · simp [hγc, runHM_pure, hreal]
    · simp only [hγc, Bool.false_eq_true, ↓reduceIte]; rw [runHM_bind, runHM_liftC_corr]
      rcases hep with hge | ⟨l, htL, hmaxl, _⟩
      · exfalso; rcases validGuess_healed hvg with rfl | ⟨l, rfl, _, _⟩
        · simp at hγc
        · simp [decide_eq_true (by omega : healEpoch (some l) + Δcka ≤ esL.g.epoch P)] at hγc
      · have hlt : ∀ Q, esL.g.epoch Q < healEpoch tL + Δcka := fun Q => by
          rw [htL]; dsimp [healEpoch]; cases Q <;> omega
        have hallow : cs.allowCorr (healEpoch tL) = true := by
          unfold allowCorr
          rw [(hcka.2 .A (by simp [htL]) (hlt .A)).2, (hcka.2 .B (by simp [htL]) (hlt .B)).2, htL]
          dsimp [healEpoch]; exact decide_eq_true (by omega)
        simp [hallow, (hcka.2 P (by simp [htL]) (hlt P)).1, runHM_pure, hreal]
  · unfold hooksPRNG; dsimp only; rw [hroot_some, runHM_pure]; simp [realParty, hvS, hvR]

@[expose] def RecvStep (cka : CKAS)
    (Δcka : ℕ) (tL : Option ℕ) (tStar : ℕ) (esL : ESL) (esR : ESR)
    (cs : cGS) (P : Party) (t : ℕ) (st'L : VPL) (st'R : VPR) : Prop :=
  let ep := esL.g.epoch P
  (t ≤ ep ∧ st'L.tcur = ep ∧ st'L.root = (esL.g.st P).root ∧ st'R.γ = (esR.g.st P).γ ∧
    PartyRel Δcka tL tStar P ep st'L st'R) ∨
  (t = ep + 1 ∧ P.sendsIn (ep + 1) = false ∧
    st'L.id = P ∧ st'R.id = P ∧ st'L.tcur = ep + 1 ∧ st'R.tcur = ep + 1 ∧
    st'L.vS = st'R.vS ∧ st'L.vR = st'R.vR ∧ st'L.curCkaMsg = st'R.curCkaMsg ∧
    st'L.γ = (esL.g.st P).γ.map (fun _ => st'R.γ) ∧
    st'R.root = (if decide (tStar ≤ ep + 1) || (tL.isSome && decide (ep + 1 < healEpoch tL))
                 then some st'L.root else none) ∧
    esL.g.epoch P.other = ep + 1 ∧ (esL.g.st P.other).root = st'L.root ∧
    ∃ Tc, st'R.γ = (cka.receive (esR.g.st P).γ Tc).1 ∧
      (tL.isSome = true → ep < healEpoch tL + Δcka → cs.epoch P.other = ep + 1 ∧ cs.lastMsg = some Tc))

theorem accept_update_st {St Msg C : Type} (s : GameState St Msg C) (P : Party)
    (st₁ st₂ : St) (pos : Pos) :
    { s.accept P st₁ pos with st := update (s.accept P st₁ pos).st P st₂ } = s.accept P st₂ pos := by
  simp [accept]

theorem runEM_commitE_sync [DecidableEq M] [DecidableEq T] [DecidableEq E] [DecidableEq I]
    [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS)
    (fs : FSS) (Δcka : ℕ) (tL : Option ℕ) (tStar : ℕ)
    (P : Party) (pos : Pos) (st'L : VPL) (st'R : VPR)
    (esL : ESL) (cs : cGS) (esR : ESR) (ps : pGS)
    (hs : Sync prng Δcka tL tStar (esL, cs) (esR, ps))
    (hr : RecvStep cka Δcka tL tStar esL esR cs P pos.epoch st'L st'R) :
    ∃ s₁L s₁R cs',
      runEM cO(cka,Δcka,tL)
        (commitE hkC(cka,prng,fs,Δcka,tL,tStar) esL.g P (esL.g.st P) st'L pos)
        (esL, cs) = pure (some s₁L, (esL, cs')) ∧
      runEM pO(prng)
        (commitE hkP(cka,prng,fs,tL,tStar) esR.g P (esR.g.st P) st'R pos)
        (esR, ps) = pure (some s₁R, (esR, ps)) ∧
      Sync prng Δcka tL tStar ({ esL with g := s₁L }, cs') ({ esR with g := s₁R }, ps) := by
  rcases hs with ⟨habL, habR, he, hinv, hp, hcka, hpp, hprng⟩
  dsimp only at habL habR he hinv hp hcka hpp hprng
  rcases hp P with ⟨hidL, hidR, htcurL, htcurR, hvS, hvR, hTcur, hγ, hroot⟩
  have hcommR : runEM pO(prng)
      (commitE hkP(cka,prng,fs,tL,tStar) esR.g P (esR.g.st P) st'R pos) (esR, ps) =
      pure (some (esR.g.accept P st'R pos), (esR, ps)) := by
    unfold commitE hooksPRNG; simp [runEM_bind, runEM_liftH, runHM_pure, runEM_pure, accept_update_st]
  rcases hr with ⟨hle, hst_tcur, hst_root, hst_γ, hp'⟩ |
    ⟨ht_step, hsends, hidL', hidR', htcurL', htcurR', hvS', hvR', hTcur', hγ', hroot', hepO, hrootO, Tc, hγR', hcsO⟩
  · have hnotlt : ¬((esL.g.st P).tcur < st'L.tcur) := by omega
    have hcommL : runEM cO(cka,Δcka,tL)
        (commitE hkC(cka,prng,fs,Δcka,tL,tStar) esL.g P (esL.g.st P) st'L pos) (esL, cs) =
        pure (some (esL.g.accept P st'L pos), (esL, cs)) := by
      unfold commitE hooksCKA; simp [runEM_bind, runEM_liftH, hnotlt, runHM_pure, runEM_pure, accept_update_st]
    have hep_eq : ∀ Q, (esL.g.accept P st'L pos).epoch Q = esL.g.epoch Q := fun Q => by
      rcases eq_or_ne Q P with rfl | hQP <;> simp [accept, delete, *]
    have hroot_eq : ∀ Q, ((esL.g.accept P st'L pos).st Q).root = (esL.g.st Q).root := fun Q => by
      rcases eq_or_ne Q P with rfl | hQP <;> simp [accept, delete, *]
    have hγ_eq : ∀ Q, ((esR.g.accept P st'R pos).st Q).γ = (esR.g.st Q).γ := fun Q => by
      rcases eq_or_ne Q P with rfl | hQP <;> simp [accept, delete, *]
    refine ⟨esL.g.accept P st'L pos, esR.g.accept P st'R pos, cs, hcommL, hcommR,
      habL, habR, eraseSt_accept he P st'L st'R pos, hinv.accept, ?_, ?_, ?_, ?_⟩
    · intro Q; rw [hep_eq Q]
      rcases eq_or_ne Q P with rfl | hQP <;> simp [accept, delete, *]
    · exact ⟨hcka.1, fun Q htL hlt => by rw [hep_eq Q] at hlt ⊢; rw [hγ_eq Q]; exact hcka.2 Q htL hlt⟩
    · refine ⟨fun t' ht' => by rw [hep_eq .A, hep_eq .B] at ht'; exact hpp.1 t' ht', ?_⟩
      rcases hpp.2 with ⟨h1, h2⟩ | ⟨Q, t0, Tc0, Ik0, h1, h2, h3, h4, h5, h6⟩
      · exact Or.inl (by rw [hep_eq .A, hep_eq .B, hroot_eq .A, hroot_eq .B]; exact ⟨h1, h2⟩)
      · exact Or.inr ⟨Q, t0, Tc0, Ik0, h1, by rw [hep_eq Q]; exact h2, by rw [hep_eq Q.other]; exact h3,
          h4, by rw [hroot_eq Q.other, hroot_eq Q]; exact h5, h6⟩
    · unfold PRNGRel at hprng ⊢; dsimp only at hprng ⊢; rw [hep_eq .A, hep_eq .B, hroot_eq]; exact hprng
  · set ep := esL.g.epoch P
    have hlt_tcur : (esL.g.st P).tcur < st'L.tcur := by omega
    have hmax_ep : max (esL.g.epoch P) pos.epoch = ep + 1 := by omega
    have hep_acc : ∀ (stL : VPL) (Q : Party), (esL.g.accept P stL pos).epoch Q = ep + 1 := fun stL Q => by
      simp only [accept, delete]
      by_cases hQP : Q = P
      · subst hQP; simp [update_self, hmax_ep]
      · have hQo : Q = P.other := by cases P <;> cases Q <;> simp_all [Party.other]
        subst hQo; simp [update_of_ne hQP, hepO]
    have hmax_old : max (esL.g.epoch .A) (esL.g.epoch .B) = ep + 1 := by
      cases P <;> simp [Party.other] at hepO <;> simp [ep, hepO]
    have hSO : Party.senderOf (ep + 1) = P.other := senderOf_eq_of_sendsIn (by rw [sendsIn_other, hsends]; rfl)
    have hneO : P.other ≠ P := by cases P <;> decide
    have mkSync : ∀ (st''L : VPL) (cs' : cGS),
        st''L.root = st'L.root → PartyRel Δcka tL tStar P (ep + 1) st''L st'R →
        CKARel Δcka tL (esL.g.accept P st''L pos) (esR.g.accept P st'R pos) cs' →
        Sync prng Δcka tL tStar ({ esL with g := esL.g.accept P st''L pos }, cs')
          ({ esR with g := esR.g.accept P st'R pos }, ps) := fun st''L cs' hrt hpP hck' => by
      refine ⟨habL, habR, eraseSt_accept he P st''L st'R pos, hinv.accept, ?_, hck', ?_, ?_⟩
      · intro Q; simp only [accept, delete]
        by_cases hQP : Q = P
        · subst hQP; simp only [update_self, hmax_ep]; exact hpP
        · have hQo : Q = P.other := by cases P <;> cases Q <;> simp_all [Party.other]
          subst hQo; simp only [update_of_ne hQP]; exact hp P.other
      · refine ⟨fun t' ht' => by rw [hep_acc st''L .A, hep_acc st''L .B, Nat.max_self, ← hmax_old] at ht'; exact hpp.1 t' ht',
          Or.inl ⟨by rw [hep_acc st''L .A, hep_acc st''L .B], by
            simp only [accept, delete]
            cases P <;> simp [Party.other] at hrootO <;> simp [hrt, hrootO]⟩⟩
      · unfold PRNGRel at hprng ⊢; dsimp only at hprng ⊢
        rw [hep_acc st''L .A, hep_acc st''L .B, Nat.max_self]; rw [hmax_old] at hprng
        intro hlt; rcases hprng hlt with ⟨hb, hprf, hprng', hcorr, hσ⟩
        exact ⟨hb, hprf, hprng', hcorr, by rw [hσ, hSO]; simp [accept, delete, update_of_ne hneO]⟩
    by_cases hγc : (tL.isNone || decide (healEpoch tL + Δcka ≤ ep)) = true
    · have hγ_some : (esL.g.st P).γ = some (esR.g.st P).γ := by rw [hγ]; simp [hγc]
      have hisNone : (esL.g.st P).γ.isNone = false := by simp [hγ_some]
      have hcommL : runEM cO(cka,Δcka,tL)
          (commitE hkC(cka,prng,fs,Δcka,tL,tStar) esL.g P (esL.g.st P) st'L pos) (esL, cs) =
          pure (some (esL.g.accept P st'L pos), (esL, cs)) := by
        unfold commitE hooksCKA; simp [runEM_bind, runEM_liftH, hisNone, runHM_pure, runEM_pure, accept_update_st]
      have hγc' : (tL.isNone || decide (healEpoch tL + Δcka ≤ ep + 1)) = true := by
        rcases Bool.or_eq_true_iff.mp hγc with h1 | h2
        · simp [h1]
        · have := of_decide_eq_true h2; simp [decide_eq_true (by omega : healEpoch tL + Δcka ≤ ep + 1)]
      refine ⟨esL.g.accept P st'L pos, esR.g.accept P st'R pos, cs, hcommL, hcommR,
        mkSync st'L cs rfl ⟨hidL', hidR', htcurL', htcurR', hvS', hvR', hTcur', by rw [hγ', hγ_some]; simp [hγc'], hroot'⟩
          ⟨hcka.1, fun Q htL hlt => by
            rw [hep_acc st'L Q] at hlt; exfalso
            have h1 : tL.isNone = false := by cases tL <;> simp_all
            have h2 : decide (healEpoch tL + Δcka ≤ ep) = false := decide_eq_false (by omega)
            rw [h1, h2] at hγc; contradiction⟩⟩
    · rcases Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hγc) with ⟨htL_none, hlt_heal⟩
      have htL_some : tL.isSome = true := by cases tL <;> simp_all
      have hep_lt : ep < healEpoch tL + Δcka := by have := of_decide_eq_false hlt_heal; omega
      have hγ_none : (esL.g.st P).γ = none := by rw [hγ]; simp [hγc]
      rcases hcka.2 P htL_some hep_lt with ⟨hcs_stP, hcs_epP⟩
      rcases hcsO htL_some hep_lt with ⟨hcs_epO, hcs_last⟩
      have hcanR : cs.canReceive P = true := by unfold canReceive; simp [hcs_epO, hcs_epP, ep]
      set cs' := cs.afterReceive P st'R.γ
      have hcond_comm : (decide ((esL.g.st P).tcur < st'L.tcur) && (esL.g.st P).γ.isNone) = true := by
        simp [hlt_tcur, hγ_none]
      have mkCommL : ∀ (st''L : VPL),
          runHM cO(cka,Δcka,tL) ((hkC(cka,prng,fs,Δcka,tL,tStar)).commit (esL.g.accept P st'L pos) P (esL.g.st P) st'L)
            esL.h cs = pure ((some st''L, esL.h), cs') →
          runEM cO(cka,Δcka,tL) (commitE hkC(cka,prng,fs,Δcka,tL,tStar) esL.g P (esL.g.st P) st'L pos) (esL, cs) =
            pure (some (esL.g.accept P st''L pos), (esL, cs')) := fun st''L hhmL => by
        unfold commitE; rw [runEM_bind, runEM_liftH, hhmL]; simp [runEM_pure, accept_update_st]
      have hhm_step : runHM cO(cka,Δcka,tL)
            ((hkC(cka,prng,fs,Δcka,tL,tStar)).commit (esL.g.accept P st'L pos) P (esL.g.st P) st'L) esL.h cs =
          runHM cO(cka,Δcka,tL)
            (if (moP(tL,tStar)).tH + Δcka ≤ ep + 1 then
               liftC (CKA.corrQuery P) >>= fun r => match r with | none => pure none | some γ => pure (some { st'L with γ := some γ })
             else pure (some st'L)) esL.h cs' := by
        unfold hooksCKA; dsimp only; simp only [hcond_comm, ↓reduceIte]
        rw [runHM_bind, runHM_liftC_receive]
        simp only [hcanR, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcs_last, hcs_stP, ← hγR', pure_bind]
        change runHM cO(cka,Δcka,tL) _ esL.h cs' = _; simp only [htcurL']
        split <;> [congr 2; rfl]
      by_cases hfin : healEpoch tL + Δcka ≤ ep + 1
      · set new'L := { st'L with γ := some st'R.γ }
        have hfin_cs' : cs'.finished Δcka (healEpoch tL) P = true := by
          unfold finished; simp [cs', afterReceive, update_self, hcs_epP, ep, hfin]
        have hfin_mo : (moP(tL,tStar)).tH + Δcka ≤ ep + 1 := hfin
        have hhmL : runHM cO(cka,Δcka,tL) ((hkC(cka,prng,fs,Δcka,tL,tStar)).commit (esL.g.accept P st'L pos) P (esL.g.st P) st'L)
            esL.h cs = pure ((some new'L, esL.h), cs') := by
          rw [hhm_step]; simp only [hfin_mo, ↓reduceIte]; rw [runHM_bind, runHM_liftC_corr]
          have hst_cs' : cs'.st P = st'R.γ := by simp [cs', afterReceive, update_self]
          simp only [hfin_cs', Bool.or_true, ↓reduceIte, hst_cs', pure_bind, runHM_pure]; rfl
        refine ⟨esL.g.accept P new'L pos, esR.g.accept P st'R pos, cs', mkCommL new'L hhmL, hcommR,
          mkSync new'L cs' rfl ⟨hidL', hidR', htcurL', htcurR', hvS', hvR', hTcur',
            by simp [new'L, decide_eq_true hfin], hroot'⟩
            ⟨hcka.1, fun Q _ hlt => by rw [hep_acc new'L Q] at hlt; omega⟩⟩
      · have hfin_mo : ¬((moP(tL,tStar)).tH + Δcka ≤ ep + 1) := hfin
        have hhmL : runHM cO(cka,Δcka,tL) ((hkC(cka,prng,fs,Δcka,tL,tStar)).commit (esL.g.accept P st'L pos) P (esL.g.st P) st'L)
            esL.h cs = pure ((some st'L, esL.h), cs') := by
          rw [hhm_step]; simp only [hfin_mo, ↓reduceIte, runHM_pure]
        refine ⟨esL.g.accept P st'L pos, esR.g.accept P st'R pos, cs', mkCommL st'L hhmL, hcommR,
          mkSync st'L cs' rfl ⟨hidL', hidR', htcurL', htcurR', hvS', hvR', hTcur',
            by rw [hγ', hγ_none]; simp [htL_none, decide_eq_false hfin], hroot'⟩
            ⟨hcka.1, fun Q htL hlt => by
              rw [hep_acc st'L Q] at hlt ⊢
              simp only [cs', afterReceive, accept, delete]
              by_cases hQP : Q = P
              · subst hQP; simp [update_self, hcs_epP, ep]
              · have hQo : Q = P.other := by cases P <;> cases Q <;> simp_all [Party.other]
                subst hQo; simp only [update_of_ne hQP]; rw [← hepO] at hlt ⊢; exact hcka.2 P.other htL hlt⟩⟩

theorem Sync.set_win {prng : PRNGS} {Δcka : ℕ} {tL : Option ℕ} {tStar : ℕ}
    {esL : ESL} {cs : cGS} {esR : ESR} {ps : pGS}
    (hs : Sync prng Δcka tL tStar (esL, cs) (esR, ps)) :
    Sync prng Δcka tL tStar
      ({ esL with g := { esL.g with win := true } }, cs)
      ({ esR with g := { esR.g with win := true } }, ps) := by
  rcases hs with ⟨habL, habR, he, hinv, hp, hcka, hpp, hprng⟩
  exact ⟨habL, habR, by change { eraseSt esL.g with win := true } = { eraseSt esR.g with win := true }; rw [he],
    ⟨hinv.1, hinv.2⟩, hp, hcka, hpp, hprng⟩

theorem runEM_map_modify {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS HS Γv Sv SSv RSv : Type}
    (oimpl : QueryImpl tspec (StateT OS ProbComp)) {α : Type}
    (f : EState (VP Γv T Sv SSv RSv) M CT HS →
      EState (VP Γv T Sv SSv RSv) M CT HS) (a : α)
    (s : EState (VP Γv T Sv SSv RSv) M CT HS × OS) :
    runEM oimpl ((fun _ => a) <$> modify f) s = pure (a, (f s.1, s.2)) := by simp [runEM]

theorem runEM_deliverE_gen [DecidableEq M] [DecidableEq T] [DecidableEq E] [DecidableEq I]
    [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {HS_L : Type} {RStep : EState VPL M CT HS_L → ESR → cGS →
      Party → ℕ → VPL → VPR → Prop}
    {SyncRel : (EState VPL M CT HS_L × cGS) → JSR → Prop}
    (cka : CKAS) (prng : PRNGS)
    (fs : FSS) (Δcka maxSkip : ℕ) (cfg : Config M)
    (tL : Option ℕ) (tStar : ℕ)
    (hkL : HKS HS_L Γ T Sig SS RS M E CCoins (Option Γ) Sig SS RS)
    (hBasic : ∀ esL cs esR ps, SyncRel (esL, cs) (esR, ps) →
      esL.abort = false ∧ esR.abort = false ∧ eraseSt esL.g = eraseSt esR.g ∧ GameInv esL.g)
    (hSetWin : ∀ esL cs esR ps, SyncRel (esL, cs) (esR, ps) →
      SyncRel ({ esL with g := { esL.g with win := true } }, cs) ({ esR with g := { esR.g with win := true } }, ps))
    (hVRecv : ∀ P c rec esL cs esR ps, SyncRel (esL, cs) (esR, ps) →
      (runHM cO(cka,Δcka,tL) (vRecv hkL esL.g P (esL.g.st P) c rec) esL.h cs =
          pure ((some none, esL.h), cs) ∧
        runHM pO(prng) (vRecv hkP(cka,prng,fs,tL,tStar) esR.g P (esR.g.st P) c rec)
          esR.h ps = pure ((some none, esR.h), ps)) ∨
      ∃ st'L st'R i m,
        runHM cO(cka,Δcka,tL) (vRecv hkL esL.g P (esL.g.st P) c rec) esL.h cs =
          pure ((some (some (st'L, c.1.1, i, m)), esL.h), cs) ∧
        runHM pO(prng) (vRecv hkP(cka,prng,fs,tL,tStar) esR.g P (esR.g.st P) c rec)
          esR.h ps = pure ((some (some (st'R, c.1.1, i, m)), esR.h), ps) ∧
        RStep esL esR cs P c.1.1 st'L st'R)
    (hCommit : ∀ P pos st'L st'R esL cs esR ps, SyncRel (esL, cs) (esR, ps) →
      RStep esL esR cs P pos.epoch st'L st'R →
      ∃ s₁L s₁R cs',
        runEM cO(cka,Δcka,tL) (commitE hkL esL.g P (esL.g.st P) st'L pos) (esL, cs) =
          pure (some s₁L, (esL, cs')) ∧
        runEM pO(prng) (commitE hkP(cka,prng,fs,tL,tStar) esR.g P (esR.g.st P) st'R pos)
          (esR, ps) = pure (some s₁R, (esR, ps)) ∧
        SyncRel ({ esL with g := s₁L }, cs') ({ esR with g := s₁R }, ps))
    (q : Party × CT)
    (esL : EState VPL M CT HS_L) (cs : cGS) (esR : ESR) (ps : pGS)
    (hs : SyncRel (esL, cs) (esR, ps)) :
    ∃ out sL' sR',
      runEM cO(cka,Δcka,tL) (deliverE hkL maxSkip cfg q) (esL, cs) = pure (out, sL') ∧
      runEM pO(prng) (deliverE hkP(cka,prng,fs,tL,tStar) maxSkip cfg q) (esR, ps) =
        pure (out, sR') ∧
      SyncRel sL' sR' := by
  rcases q with ⟨P, c⟩
  obtain ⟨habL, habR, he, hinv⟩ := hBasic esL cs esR ps hs
  unfold deliverE; dsimp only
  rw [runEM_bind, runEM_get, runEM_bind, runEM_get]; simp only [pure_bind]
  rw [habL, habR, (eraseSt_win he).symm]
  by_cases hw : (false || esL.g.win) = true
  · refine ⟨none, (esL, cs), (esR, ps), ?_, ?_, hs⟩ <;> simp [hw, runEM_pure]
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]; rw [(eraseSt_inTransit he P.other c).symm]
    cases htr : esL.g.inTransit P.other c with
    | none => refine ⟨none, (esL, cs), (esR, ps), ?_, ?_, hs⟩ <;> simp [runEM_pure]
    | some r =>
      dsimp only
      have hmust_eq : esR.g.mustBeCorrect maxSkip P r = esL.g.mustBeCorrect maxSkip P r := by
        change (eraseSt esR.g).mustBeCorrect maxSkip P r = (eraseSt esL.g).mustBeCorrect maxSkip P r; rw [he]
      rw [runEM_bind, runEM_liftH, runEM_bind, runEM_liftH]
      rcases hVRecv P c (some r) esL cs esR ps hs with ⟨hL, hR⟩ | ⟨st'L, st'R, i, m, hL, hR, hstep⟩
      · rw [hL, hR]; simp only [map_pure, pure_bind]; rw [hmust_eq]
        by_cases hmust : (cfg.deliverWin && esL.g.mustBeCorrect maxSkip P r) = true
        · refine ⟨some .rejected, ({ esL with g := { esL.g with win := true } }, cs),
            ({ esR with g := { esR.g with win := true } }, ps), ?_, ?_, hSetWin _ _ _ _ hs⟩ <;>
            simp [hmust, runEM_map_modify]
        · refine ⟨some .rejected, (esL, cs), (esR, ps), ?_, ?_, hs⟩ <;> simp [hmust, runEM_pure]
      · rw [hL, hR]; simp only [map_pure, pure_bind]
        rcases hCommit P r.pos st'L st'R esL cs esR ps hs (hinv.inTransit_epoch htr ▸ hstep) with ⟨g'L, g'R, cs', hcommL, hcommR, hs'⟩
        rw [runEM_bind, hcommL, runEM_bind, hcommR]; simp only [pure_bind]; rw [hmust_eq, (eraseSt_chall he).symm]
        set bad := (cfg.deliverWin && esL.g.mustBeCorrect maxSkip P r) &&
          !(decide ((c.1.1, i, m) = (r.pos.epoch, r.pos.idx, r.msg)))
        by_cases hbad : bad = true
        · refine ⟨some (.accepted c.1.1 i (if esL.g.chall.contains r.pos then none else some m)),
            ({ esL with g := { g'L with win := true } }, cs'),
            ({ esR with g := { g'R with win := true } }, ps), ?_, ?_, hSetWin _ _ _ _ hs'⟩ <;>
            simp [bad, hbad, runEM_map_modify]
        · refine ⟨some (.accepted c.1.1 i (if esL.g.chall.contains r.pos then none else some m)),
            ({ esL with g := g'L }, cs'), ({ esR with g := g'R }, ps), ?_, ?_, hs'⟩ <;>
            simp [bad, hbad, runEM_map_modify]

theorem runEM_injectE_gen [DecidableEq M] [DecidableEq T] [DecidableEq E] [DecidableEq I]
    [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {HS_L : Type} {RStep : EState VPL M CT HS_L → ESR → cGS →
      Party → ℕ → VPL → VPR → Prop}
    {SyncRel : (EState VPL M CT HS_L × cGS) → JSR → Prop}
    (cka : CKAS) (prng : PRNGS)
    (fs : FSS) (Δcka qep : ℕ) (cfg : Config M)
    (tL : Option ℕ) (tStar : ℕ)
    (hkL : HKS HS_L Γ T Sig SS RS M E CCoins (Option Γ) Sig SS RS)
    (hBasic : ∀ esL cs esR ps, SyncRel (esL, cs) (esR, ps) →
      esL.abort = false ∧ esR.abort = false ∧ eraseSt esL.g = eraseSt esR.g)
    (hSetWin : ∀ esL cs esR ps, SyncRel (esL, cs) (esR, ps) →
      SyncRel ({ esL with g := { esL.g with win := true } }, cs) ({ esR with g := { esR.g with win := true } }, ps))
    (hVRecv : ∀ P c esL cs esR ps, SyncRel (esL, cs) (esR, ps) →
      (runHM cO(cka,Δcka,tL) (vRecv hkL esL.g P (esL.g.st P) c none) esL.h cs =
          pure ((some none, esL.h), cs) ∧
        runHM pO(prng) (vRecv hkP(cka,prng,fs,tL,tStar) esR.g P (esR.g.st P) c none)
          esR.h ps = pure ((some none, esR.h), ps)) ∨
      ∃ st'L st'R i m,
        runHM cO(cka,Δcka,tL) (vRecv hkL esL.g P (esL.g.st P) c none) esL.h cs =
          pure ((some (some (st'L, c.1.1, i, m)), esL.h), cs) ∧
        runHM pO(prng) (vRecv hkP(cka,prng,fs,tL,tStar) esR.g P (esR.g.st P) c none)
          esR.h ps = pure ((some (some (st'R, c.1.1, i, m)), esR.h), ps) ∧
        RStep esL esR cs P c.1.1 st'L st'R)
    (hCommit : ∀ P pos st'L st'R esL cs esR ps, SyncRel (esL, cs) (esR, ps) →
      RStep esL esR cs P pos.epoch st'L st'R →
      ∃ s₁L s₁R cs',
        runEM cO(cka,Δcka,tL) (commitE hkL esL.g P (esL.g.st P) st'L pos) (esL, cs) =
          pure (some s₁L, (esL, cs')) ∧
        runEM pO(prng) (commitE hkP(cka,prng,fs,tL,tStar) esR.g P (esR.g.st P) st'R pos)
          (esR, ps) = pure (some s₁R, (esR, ps)) ∧
        SyncRel ({ esL with g := s₁L }, cs') ({ esR with g := s₁R }, ps))
    (q : Party × CT)
    (esL : EState VPL M CT HS_L) (cs : cGS) (esR : ESR) (ps : pGS)
    (hs : SyncRel (esL, cs) (esR, ps)) :
    ∃ out sL' sR',
      runEM cO(cka,Δcka,tL) (injectE hkL (2 + Δcka) qep cfg q) (esL, cs) = pure (out, sL') ∧
      runEM pO(prng) (injectE hkP(cka,prng,fs,tL,tStar) (2 + Δcka) qep cfg q) (esR, ps) =
        pure (out, sR') ∧
      SyncRel sL' sR' := by
  rcases q with ⟨P, c⟩
  obtain ⟨habL, habR, he⟩ := hBasic esL cs esR ps hs
  unfold injectE; dsimp only
  rw [runEM_bind, runEM_get, runEM_bind, runEM_get]; simp only [pure_bind]
  rw [habL, habR, (eraseSt_win he).symm, (eraseSt_inTransit he P.other c).symm, (eraseSt_safeInj he (2 + Δcka)).symm]
  by_cases hg : ((false || esL.g.win || (esL.g.inTransit P.other c).isSome) || !esL.g.safeInj (2 + Δcka)) = true
  · refine ⟨none, (esL, cs), (esR, ps), ?_, ?_, hs⟩ <;> (rw [ite_bool_true hg]; exact runEM_pure _ _ _)
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]; rw [runEM_bind, runEM_liftH, runEM_bind, runEM_liftH]
    rcases hVRecv P c esL cs esR ps hs with ⟨hL, hR⟩ | ⟨st'L, st'R, i, m, hL, hR, hstep⟩
    · rw [hL, hR]; refine ⟨some .rejected, (esL, cs), (esR, ps), ?_, ?_, hs⟩ <;> simp [map_pure, pure_bind, runEM_pure]
    · rw [hL, hR]; simp only [map_pure, pure_bind]
      by_cases hqep : qep + 1 < c.1.1
      · refine ⟨some .rejected, (esL, cs), (esR, ps), ?_, ?_, hs⟩ <;> simp [hqep, runEM_pure]
      · simp only [hqep, ↓reduceIte]; set pos : Pos := ⟨P.other, c.1.1, i⟩
        rw [(eraseSt_trivial he (2 + Δcka) pos).symm]
        by_cases htriv : esL.g.trivial (2 + Δcka) pos = true
        · simp only [htriv, ↓reduceIte]
          rcases hCommit P pos st'L st'R esL cs esR ps hs hstep with ⟨g'L, g'R, cs', hcommL, hcommR, hs'⟩
          rw [runEM_bind, hcommL, runEM_bind, hcommR]
          refine ⟨some (.accepted c.1.1 i (some m)), ({ esL with g := g'L }, cs'), ({ esR with g := g'R }, ps),
            ?_, ?_, hs'⟩ <;> simp [pure_bind, runEM_map_modify]
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
          by_cases hfull : cfg.injectFull c.1.1 = true
          · refine ⟨some .rejected, ({ esL with g := { esL.g with win := true } }, cs),
              ({ esR with g := { esR.g with win := true } }, ps), ?_, ?_, hSetWin _ _ _ _ hs⟩ <;>
              simp [hfull, runEM_map_modify]
          · refine ⟨some .rejected, (esL, cs), (esR, ps), ?_, ?_, hs⟩ <;> simp [hfull, runEM_pure]

/-! ### Send step and adversary coupling -/

section GenericSync
variable {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS Γv Sv SSv RSv HS : Type}
local notation "OImpl" => QueryImpl tspec (StateT OS ProbComp)
local notation "Hkg" => Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv
local notation "VPg" => VP Γv T Sv SSv RSv
local notation "Ctxg" => Ctx Γv T Sv SSv RSv M E
local notation "EMg" => EM tspec Γv T Sv SSv RSv M E HS

@[expose] def sendCore [Inhabited E]
    (hk : Hkg)
    (Δ : ℕ) (s₁ : Ctxg) (P : Party) (m : M)
    (pair : Option (M × M)) (r : Option CCoins) (isChall : Bool) :
    EMg (Option CT) := do
  match ← liftH (vSend hk s₁ P (s₁.st P) m pair r) with
  | none => abortE; return none
  | some (st', c) =>
    modify fun es => { es with g := s₁.record Δ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ isChall }
    return some c

theorem runEM_sendCore_doom [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    (oimpl : OImpl)
    (hk : Hkg)
    {tL : Option ℕ} (Δ : ℕ) (s₁ : Ctxg) (P : Party) (m : M)
    (pair : Option (M × M)) (r : Option CCoins) (isChall : Bool)
    (s : EState (VPg) M CT HS × OS) (hm : MissedTL tL s₁)
    {res : Option CT × (EState (VPg) M CT HS × OS)}
    (hres : res ∈ support (runEM oimpl (sendCore hk Δ s₁ P m pair r isChall) s)) : Doom tL res.2.1 := by
  unfold sendCore at hres; rw [runEM_bind, mem_support_bind_iff] at hres; rcases hres with ⟨r₁, _, hres⟩
  cases hvs : r₁.1 with
  | none => rw [hvs, runEM_abort_pure] at hres; have := mem_pure_eq hres; subst this; exact Or.inl rfl
  | some stc => rcases stc with ⟨st', c⟩; rw [hvs, runEM_modify_pure] at hres; have := mem_pure_eq hres; subst this; exact Or.inr hm.record

theorem evalEng_sendCore_of_missedTL [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    (oimpl : OImpl)
    (hk : Hkg)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) (b : Bool)
    (s₁ : Ctxg) (P : Party) (m : M)
    (pair : Option (M × M)) (rcoins : Option CCoins) (isChall : Bool)
    (k : Option CT → OracleComp SMS Bool)
    (s : EState (VPg) M CT HS × OS) (hm : MissedTL π.tL s₁) :
    DEq (runEM oimpl (sendCore hk Δ s₁ P m pair rcoins isChall) s >>=
          fun r => evalEng oimpl hk Δ qep maxSkip cfg π b (k r.1) r.2)
        uB :=
  (DEq.bind_right_supp _ fun r hr => evalEng_doom oimpl hk Δ qep maxSkip cfg π b (k r.1) r.2
    (runEM_sendCore_doom oimpl hk Δ s₁ P m pair rcoins isChall s hm hr)).trans (DEq.bind_const _ _)

theorem eraseSt_missedTL {StL StR Msg C : Type} {gL : GameState StL Msg C}
    {gR : GameState StR Msg C} (he : eraseSt gL = eraseSt gR) {tL : Option ℕ}
    (hm : MissedTL tL gL) : MissedTL tL gR := by
  rcases hm with ⟨l, htL, hA, hB, hmax, hnl⟩
  rw [eraseSt_epoch he] at hA hB hmax
  rw [show gL.leaks = gR.leaks from congrArg SM.GameState.leaks he] at hnl
  exact ⟨l, htL, hA, hB, hmax, hnl⟩

theorem epMgmt_sendsIn_true {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hsends : P.sendsIn (g.epoch P + 1) = true) (he : g.epMgmt Δ qep P bad = some s₁) :
    let g₁ := if bad && !g.safeCh Δ P then g.leak (g.epoch P + 1) else g
    s₁ = { g₁ with epoch := update g.epoch P (g.epoch P + 1), idx := update g.idx P 0 } := by
  unfold epMgmt at he; simp only [hsends, ↓reduceIte] at he
  split at he
  · contradiction
  · injection he with he; rw [← he]; split <;> rfl

theorem epMgmt_sendsIn_false {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hsends : P.sendsIn (g.epoch P + 1) = false) (he : g.epMgmt Δ qep P bad = some s₁) : s₁ = g := by
  unfold epMgmt at he; simp only [hsends, Bool.false_eq_true, ↓reduceIte] at he
  split at he
  · contradiction
  · exact Option.some.inj he.symm

theorem missedTL_of_bad_send {St Msg T E : Type} {g s₁ : GameState St Msg (Header T × E)}
    {Δcka qep l tStar : ℕ} {P : Party} (hinv : GameInv g) (hAB : g.epoch .A = g.epoch .B)
    (hsends : P.sendsIn (g.epoch P + 1) = true) (hep : g.epMgmt (2 + Δcka) qep P true = some s₁)
    (hld : Policy.leakDoom ⟨false, some l, tStar⟩ g s₁ = false)
    (hvh : healEpoch (some l) + Δcka ≤ tStar) (hunh : g.epoch P < healEpoch (some l) + Δcka)
    (hlt : l < g.epoch P + 1) : MissedTL (some l) s₁ := by
  have hs₁ := epMgmt_sendsIn_true hsends hep; dsimp only [Bool.true_and] at hs₁
  have hepA : g.epoch .A = g.epoch P := by cases P <;> simp [hAB]
  have hepB : g.epoch .B = g.epoch P := by cases P <;> simp [hAB]
  refine ⟨l, rfl, by rw [hs₁]; cases P <;> simp [update, hepA] <;> omega,
    by rw [hs₁]; cases P <;> simp [update, hepB] <;> omega,
    by rw [hs₁]; cases P <;> simp [update, hepA, hepB] <;> omega, ?_⟩
  have of_not_mem : l ∉ g.leaks → (∀ m, g.tL = some m → m < l) → l ∉ s₁.leaks := fun hnl hm => by
    rw [hs₁]; dsimp only; split
    · cases htL : g.tL with
      | none => simp only [leak, htL, maxOpt, List.mem_cons, not_or]; exact ⟨by omega, hnl⟩
      | some m =>
        have := hm m htL
        simp only [leak, htL, maxOpt, List.mem_cons, not_or]; exact ⟨by omega, hnl⟩
    · exact hnl
  cases htL : g.tL with
  | none => exact of_not_mem (fun hl => by rcases hinv.2 l hl with ⟨m, hm, _⟩; rw [htL] at hm; contradiction) (fun _ h => by rw [htL] at h; contradiction)
  | some m =>
    by_cases hml : m < l
    · exact of_not_mem (fun hl => by rcases hinv.2 l hl with ⟨m', hm', _⟩; rw [htL] at hm'; injection hm' with hm'; subst hm'; omega)
        (fun m' h => by rw [htL] at h; injection h with h; subst h; exact hml)
    · exfalso
      have hsc : (!g.safeCh (2 + Δcka) P) = true := by
        simp only [safeCh, htL, healedBy, Bool.not_eq_true', decide_eq_false_iff_not, not_le]
        dsimp [healEpoch] at hunh; omega
      set L := max m (g.epoch P + 1)
      have hmem : L ∈ s₁.leaks := by rw [hs₁]; simp [hsc, leak, htL, maxOpt, L]
      unfold Policy.leakDoom at hld; dsimp only at hld
      rcases Bool.or_eq_false_iff.mp hld with ⟨hld1, hld2⟩
      rw [List.any_eq_false] at hld1
      have h1 := hld1 L hmem
      have hltOpt : ltOpt (some l) L = true := decide_eq_true (by dsimp [L]; omega)
      simp only [hltOpt, Bool.true_and, decide_eq_true_eq, not_lt] at h1
      have hany : (s₁.leaks.any fun x => decide (tStar ≤ x)) = true :=
        List.any_eq_true.mpr ⟨L, hmem, decide_eq_true h1⟩
      simp only [hany, Bool.true_and, decide_eq_false_iff_not, not_lt] at hld2
      have hsend_ep : g.epoch (Party.senderOf tStar) = g.epoch P := by cases Party.senderOf tStar <;> simp [hepA, hepB]
      dsimp [healEpoch] at hunh hvh; omega

theorem runEM_sendCore_sendsIn_true [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    (oimpl : OImpl)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SS RS)
    (fs : FSS)
    (hfs : ∀ ctx P t ss h m pair, hk.fsSend ctx P t ss h m pair = pure (some (fs.send ss h m)))
    (Δ : ℕ) (s₁ : Ctx Γv T Sv SS RS M E) (P : Party) (m : M)
    (pair : Option (M × M)) (r : Option CCoins) (isChall : Bool)
    (es : EState (VP Γv T Sv SS RS) M CT HS) (os : OS)
    (hsends : (s₁.st P).id.sendsIn ((s₁.st P).tcur + 1) = true) :
    runEM oimpl (sendCore hk Δ s₁ P m pair r isChall) (es, os) =
      runHM oimpl (hk.startSend s₁ P ((s₁.st P).tcur + 1) (s₁.st P).γ (s₁.st P).root r) es.h os >>=
        fun res => match res.1.1 with
          | none => pure (none, ({ es with h := res.1.2, abort := true }, res.2))
          | some (γ', T', σ', ss) =>
            let h : Header T := ((s₁.st P).tcur + 1, some T')
            let fsOut := fs.send ss h m
            let st' := { s₁.st P with tcur := (s₁.st P).tcur + 1, γ := γ', curCkaMsg := some T',
                                      root := σ', vS := some fsOut.1 }
            let c := (h, fsOut.2)
            pure (some c, ({ es with g := s₁.record Δ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ isChall, h := res.1.2 }, res.2)) := by
  have hvS : vSend hk s₁ P (s₁.st P) m pair r = (hk.startSend s₁ P ((s₁.st P).tcur + 1) (s₁.st P).γ (s₁.st P).root r >>= fun res =>
      match res with
      | none => pure none
      | some (γ', T', σ', ss) =>
        let h : Header T := ((s₁.st P).tcur + 1, some T'); let fsOut := fs.send ss h m
        pure (some ({ s₁.st P with tcur := (s₁.st P).tcur + 1, γ := γ', curCkaMsg := some T', root := σ', vS := some fsOut.1 }, (h, fsOut.2)))) := by
    unfold vSend; simp only [hsends, ↓reduceIte]
    exact bind_congr fun x => by rcases x with _ | ⟨_, _, _, _⟩ <;> simp [hfs]
  unfold sendCore; rw [runEM_bind, runEM_liftH, hvS, runHM_bind, bind_map_left, bind_assoc]
  exact bind_congr fun res => by rcases res.1.1 with _ | ⟨_, _, _, _⟩ <;> simp [runHM_pure, runEM, abortE]

theorem runEM_sendCore_sendsIn_false [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    (oimpl : OImpl)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SS RS)
    (fs : FSS)
    (hfs : ∀ ctx P t ss h m pair, hk.fsSend ctx P t ss h m pair = pure (some (fs.send ss h m)))
    (Δ : ℕ) (s₁ : Ctx Γv T Sv SS RS M E) (P : Party) (m : M)
    (pair : Option (M × M)) (r : Option CCoins) (isChall : Bool)
    (es : EState (VP Γv T Sv SS RS) M CT HS) (os : OS)
    (hsends : (s₁.st P).id.sendsIn ((s₁.st P).tcur + 1) = false) :
    runEM oimpl (sendCore hk Δ s₁ P m pair r isChall) (es, os) =
      let h : Header T := ((s₁.st P).tcur, (s₁.st P).curCkaMsg)
      let stc : VP Γv T Sv SS RS × CT := match (s₁.st P).vS with
        | none => (s₁.st P, (h, default))
        | some v => let fsOut := fs.send v h m; ({ s₁.st P with vS := some fsOut.1 }, (h, fsOut.2))
      pure (some stc.2, ({ es with g := s₁.record Δ P stc.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, stc.2⟩ isChall }, os)) := by
  have hvS : vSend hk s₁ P (s₁.st P) m pair r =
      let h : Header T := ((s₁.st P).tcur, (s₁.st P).curCkaMsg)
      match (s₁.st P).vS with
      | none => pure (some (s₁.st P, (h, default)))
      | some v => let fsOut := fs.send v h m; pure (some ({ s₁.st P with vS := some fsOut.1 }, (h, fsOut.2))) := by
    unfold vSend; simp only [hsends, Bool.false_eq_true, ↓reduceIte, pure_bind]
    cases (s₁.st P).vS <;> simp [hfs]
  unfold sendCore; rw [runEM_bind, runEM_liftH, hvS]
  cases (s₁.st P).vS <;> simp [runHM_pure, runEM]

theorem sync_after_same_send [Inhabited E]
    (prng : PRNGS) (fs : FSS)
    (Δcka : ℕ) (tL : Option ℕ) (tStar : ℕ) (P : Party) (m : M) (isChall : Bool)
    (esL : ESL) (cs : cGS) (esR : ESR) (ps : pGS)
    (hs : Sync prng Δcka tL tStar (esL, cs) (esR, ps)) :
    let h : Header T := (esL.g.epoch P, (esL.g.st P).curCkaMsg)
    let stcL : VPL × CT := match (esL.g.st P).vS with
      | none => (esL.g.st P, (h, default))
      | some v => let fsOut := fs.send v h m; ({ esL.g.st P with vS := some fsOut.1 }, (h, fsOut.2))
    let stcR : VPR × CT := match (esL.g.st P).vS with
      | none => (esR.g.st P, (h, default))
      | some v => let fsOut := fs.send v h m; ({ esR.g.st P with vS := some fsOut.1 }, (h, fsOut.2))
    let recL : Record M CT := ⟨⟨P, esL.g.epoch P, esL.g.idx P + 1⟩, m, stcL.2⟩
    Sync prng Δcka tL tStar
      ({ esL with g := esL.g.record (2 + Δcka) P stcL.1 recL isChall }, cs)
      ({ esR with g := esR.g.record (2 + Δcka) P stcR.1 recL isChall }, ps) := by
  intro h stcL stcR recL
  rcases hs with ⟨habL, habR, he, hinv, hp, hcka, hpp, hprng⟩
  dsimp only at habL habR he hinv hp hcka hpp hprng
  have hrec : recL.ct.1.1 = recL.pos.epoch := by dsimp [recL, stcL, h]; cases (esL.g.st P).vS <;> rfl
  have hrootL : stcL.1.root = (esL.g.st P).root := by dsimp [stcL]; cases (esL.g.st P).vS <;> rfl
  have hγR : stcR.1.γ = (esR.g.st P).γ := by dsimp [stcR]; cases (esL.g.st P).vS <;> rfl
  have hstL_root : ∀ Q, ((esL.g.record (2 + Δcka) P stcL.1 recL isChall).st Q).root = (esL.g.st Q).root := fun Q => by
    rcases eq_or_ne Q P with rfl | hQP <;> simp [record, *]
  have hstR_γ : ∀ Q, ((esR.g.record (2 + Δcka) P stcR.1 recL isChall).st Q).γ = (esR.g.st Q).γ := fun Q => by
    rcases eq_or_ne Q P with rfl | hQP <;> simp [record, *]
  refine ⟨habL, habR, eraseSt_record he (2 + Δcka) P stcL.1 stcR.1 recL isChall, hinv.record hrec, ?_,
    ⟨hcka.1, fun Q htL hlt => by rw [hstR_γ Q]; exact hcka.2 Q htL hlt⟩, ?_, ?_⟩
  · intro Q
    by_cases hQP : Q = P
    · subst hQP; simp only [record, update_self]
      rcases hp Q with ⟨hidL, hidR, htcurL, htcurR, hvS, hvR, hTcur, hγ, hroot⟩
      dsimp [stcL, stcR]
      cases (esL.g.st Q).vS with
      | none => exact ⟨hidL, hidR, htcurL, htcurR, hvS, hvR, hTcur, hγ, hroot⟩
      | some _ => exact ⟨hidL, hidR, htcurL, htcurR, rfl, hvR, hTcur, hγ, hroot⟩
    · simp only [record, update_of_ne hQP]; exact hp Q
  · refine ⟨hpp.1, ?_⟩
    rcases hpp.2 with ⟨hAB, hrootAB⟩ | ⟨Q, t0, Tc, Ik, hQ, hepQ, hepQo, hcL, hcR, hcs⟩
    · exact Or.inl ⟨hAB, by rw [hstL_root .A, hstL_root .B, hrootAB]⟩
    · exact Or.inr ⟨Q, t0, Tc, Ik, hQ, hepQ, hepQo, hcL, by rw [hstL_root Q.other, hstL_root Q]; exact hcR, hcs⟩
  · intro hlt; rcases hprng hlt with ⟨hb, hprf, hprng1, hcorr, hσ⟩
    exact ⟨hb, hprf, hprng1, hcorr, by rw [hstL_root]; exact hσ⟩

private theorem evalEng_pure [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    (oimpl : OImpl)
    (hk : Hkg)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) (b b' : Bool)
    (s : EState (VPg) M CT HS × OS) :
    evalEng oimpl hk Δ qep maxSkip cfg π b (pure b') s = privOutP Δ π b b' s.1 := by
  simp [evalEng, runEM_pure]

private theorem evalEng_query_bind [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    {α : Type}
    (oimpl : OImpl)
    (hk : Hkg)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) (b : Bool)
    (q : OracleQuery SMS α) (k : α → OracleComp SMS Bool)
    (s : EState (VPg) M CT HS × OS) :
    evalEng oimpl hk Δ qep maxSkip cfg π b (liftM q >>= k) s =
      runEM oimpl (implE hk Δ qep maxSkip cfg π q.input) s >>=
        fun r => evalEng oimpl hk Δ qep maxSkip cfg π b (k (q.cont r.1)) r.2 := by
  simp [evalEng, simulateQ_bind, simulateQ_query, runEM_bind, bind_assoc]

private theorem runEM_coinsE_bind {α : Type}
    (oimpl : OImpl) (n : ℕ)
    (s : EState (VPg) M CT HS × OS)
    (f : Fin (n + 1) × (EState (VPg) M CT HS × OS) → ProbComp α) :
    runEM oimpl (coinsE n : EMg _) s >>= f =
      (query (spec := unifSpec) n : ProbComp _) >>= fun x => f (x, s) := by
  simp [runEM, coinsE, outerFull, run_lift, simulateQ_query]

end GenericSync

theorem prng_pre_of_sync_sendsIn {prng : PRNGS} {Δcka : ℕ} {tL : Option ℕ} {tStar : ℕ}
    {esL : ESL} {cs : cGS} {esR : ESR} {ps : pGS} {P : Party}
    (hs : Sync prng Δcka tL tStar (esL, cs) (esR, ps)) (hsends : P.sendsIn (esL.g.epoch P + 1) = true) :
    let ep := esL.g.epoch P
    (esR.g.st P).root =
      (if decide (tStar ≤ ep) || (tL.isSome && decide (ep < healEpoch tL)) then some (esL.g.st P).root else none) ∧
    (ep < tStar → ps.b = false ∧ ps.prf = false ∧ ps.prng = false ∧
      ps.corr = (tL.isSome && decide (ep < healEpoch tL)) ∧ ps.σ = (esL.g.st P).root) := by
  intro ep; rcases hs with ⟨_, _, _, _, hp, _, hpp, hprng⟩; dsimp only at hp hpp hprng
  refine ⟨(hp P).2.2.2.2.2.2.2.2, fun hlt => ?_⟩
  rcases hpp.synced_of_sendsIn hsends with ⟨hAB, hrootAB⟩
  have hmax : max (esL.g.epoch .A) (esL.g.epoch .B) = ep := by cases P <;> simp [hAB, ep]
  dsimp [PRNGRel] at hprng; rw [hmax] at hprng
  rcases hprng hlt with ⟨hb, hprf, hprng1, hcorr, hσ⟩
  exact ⟨hb, hprf, hprng1, hcorr, hσ.trans (by cases Party.senderOf ep <;> cases P <;> simp [hrootAB])⟩

theorem evalEng_sync_gen [DecidableEq M] [DecidableEq T] [DecidableEq E] [DecidableEq I]
    [Inhabited E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {HS_L : Type}
    {SyncRel : (EState VPL M CT HS_L × cGS) → JSR → Prop}
    (cka : CKAS) (prng : PRNGS)
    (fs : FSS) (Δcka qep : ℕ) (tL : Option ℕ) (tStar : ℕ) (b : Bool)
    (hkL : HKS HS_L Γ T Sig SS RS M E CCoins (Option Γ) Sig SS RS)
    (hPrivOut : ∀ b' sL sR, SyncRel sL sR →
      privOutP (2 + Δcka) poP(tL,tStar) b b' sL.1 = privOutP (2 + Δcka) poP(tL,tStar) b b' sR.1)
    (hBasic : ∀ esL cs esR ps, SyncRel (esL, cs) (esR, ps) →
      esL.abort = false ∧ esR.abort = false ∧ eraseSt esL.g = eraseSt esR.g)
    (hSendCore : ∀ P m pair rcoins isChall s₁L s₁R esL cs esR ps
      (k : Option CT → OracleComp SMS Bool),
      SyncRel (esL, cs) (esR, ps) →
      esL.g.epMgmt (2 + Δcka) qep P rcoins.isSome = some s₁L →
      esR.g.epMgmt (2 + Δcka) qep P rcoins.isSome = some s₁R →
      Policy.leakDoom poP(tL,tStar) esL.g s₁L = false →
      (∀ r sL' sR', SyncRel sL' sR' →
        DEq (evalEng cO(cka,Δcka,tL) hkL
              (2 + Δcka) qep fs.maxSkip pCfg(tStar) poP(tL,tStar) b (k r) sL')
            (evalEng pO(prng) hkP(cka,prng,fs,tL,tStar)
              (2 + Δcka) qep fs.maxSkip pCfg(tStar) poP(tL,tStar) b (k r) sR')) →
      DEq (runEM cO(cka,Δcka,tL)
            (sendCore hkL (2 + Δcka) s₁L P m pair rcoins isChall) (esL, cs) >>=
            fun r => evalEng cO(cka,Δcka,tL) hkL
              (2 + Δcka) qep fs.maxSkip pCfg(tStar) poP(tL,tStar) b (k r.1) r.2)
          (runEM pO(prng)
            (sendCore hkP(cka,prng,fs,tL,tStar) (2 + Δcka) s₁R P m pair rcoins isChall) (esR, ps) >>=
            fun r => evalEng pO(prng) hkP(cka,prng,fs,tL,tStar)
              (2 + Δcka) qep fs.maxSkip pCfg(tStar) poP(tL,tStar) b (k r.1) r.2))
    (hDeliver : ∀ q esL cs esR ps, SyncRel (esL, cs) (esR, ps) →
      ∃ out sL' sR',
        runEM cO(cka,Δcka,tL) (deliverE hkL fs.maxSkip pCfg(tStar) q) (esL, cs) = pure (out, sL') ∧
        runEM pO(prng)
          (deliverE hkP(cka,prng,fs,tL,tStar) fs.maxSkip pCfg(tStar) q) (esR, ps) = pure (out, sR') ∧
        SyncRel sL' sR')
    (hInject : ∀ q esL cs esR ps, SyncRel (esL, cs) (esR, ps) →
      ∃ out sL' sR',
        runEM cO(cka,Δcka,tL) (injectE hkL (2 + Δcka) qep pCfg(tStar) q) (esL, cs) = pure (out, sL') ∧
        runEM pO(prng)
          (injectE hkP(cka,prng,fs,tL,tStar) (2 + Δcka) qep pCfg(tStar) q) (esR, ps) = pure (out, sR') ∧
        SyncRel sL' sR')
    (hCorr : ∀ P sL sR, SyncRel sL sR →
      ∃ out sL' sR',
        runEM cO(cka,Δcka,tL) (corrE hkL poP(tL,tStar) P) sL = pure (out, sL') ∧
        runEM pO(prng) (corrE hkP(cka,prng,fs,tL,tStar) poP(tL,tStar) P) sR = pure (out, sR') ∧
        (SyncRel sL' sR' ∨ (Doom tL sL'.1 ∧ Doom tL sR'.1)))
    (oa : OracleComp SMS Bool) (sL : EState VPL M CT HS_L × cGS) (sR : JSR)
    (hs : SyncRel sL sR) :
    DEq (evalEng cO(cka,Δcka,tL) hkL
          (2 + Δcka) qep fs.maxSkip pCfg(tStar) poP(tL,tStar) b oa sL)
        (evalEng pO(prng) hkP(cka,prng,fs,tL,tStar)
          (2 + Δcka) qep fs.maxSkip pCfg(tStar) poP(tL,tStar) b oa sR) := by
  induction oa using OracleComp.inductionOn generalizing sL sR with
  | pure b' => rw [evalEng_pure, evalEng_pure, hPrivOut b' sL sR hs]
  | query_bind q k ih =>
    rw [evalEng_query_bind, evalEng_query_bind]; simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    rcases sL with ⟨esL, cs⟩; rcases sR with ⟨esR, ps⟩
    rcases q with n | ⟨⟨⟨⟨⟨P, m, rcoins⟩ | ⟨P, m₀, m₁, rcoins⟩⟩ | ⟨P, c⟩⟩ | ⟨P, c⟩⟩ | P⟩
    · change DEq (runEM _ (coinsE n) (esL, cs) >>= _) (runEM _ (coinsE n) (esR, ps) >>= _)
      rw [runEM_coinsE_bind, runEM_coinsE_bind]; exact DEq.bind_right _ fun x => ih x (esL, cs) (esR, ps) hs
    · obtain ⟨habL, habR, he⟩ := hBasic esL cs esR ps hs
      change DEq (runEM _ (transmitE _ _ _ _ ⟨P, m, rcoins⟩) (esL, cs) >>= _)
        (runEM _ (transmitE _ _ _ _ ⟨P, m, rcoins⟩) (esR, ps) >>= _)
      unfold transmitE; dsimp only
      rw [runEM_bind, runEM_get, pure_bind, runEM_bind, runEM_get, pure_bind]; dsimp only
      rw [habL, habR, (eraseSt_win he).symm]
      by_cases hg : (false || esL.g.win) = true
      · simp only [hg, ↓reduceIte, runEM_pure, pure_bind]; exact ih none (esL, cs) (esR, ps) hs
      · simp only [hg, Bool.false_eq_true, ↓reduceIte]
        cases hepL : esL.g.epMgmt (2 + Δcka) qep P rcoins.isSome with
        | none => rw [eraseSt_epMgmt_none he hepL, runEM_pure, runEM_pure, pure_bind, pure_bind]; exact ih none (esL, cs) (esR, ps) hs
        | some s₁L =>
          rcases eraseSt_epMgmt_some he hepL with ⟨s₁R, hepR, he₁, _, _⟩
          rw [hepR]; dsimp only; rw [(eraseSt_leakDoom he he₁ poP(tL,tStar)).symm]
          cases hld : Policy.leakDoom poP(tL,tStar) esL.g s₁L
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hSendCore P m none rcoins false s₁L s₁R esL cs esR ps k hs hepL hepR hld ih
          · simp only [↓reduceIte, runEM_abort_pure, pure_bind]
            exact (evalEng_doom _ _ _ _ _ _ _ _ _ _ (Or.inl rfl)).trans (evalEng_doom _ _ _ _ _ _ _ _ _ _ (Or.inl rfl)).symm
    · obtain ⟨habL, habR, he⟩ := hBasic esL cs esR ps hs
      change DEq (runEM _ (challE _ _ _ _ _ ⟨P, m₀, m₁, rcoins⟩) (esL, cs) >>= _)
        (runEM _ (challE _ _ _ _ _ ⟨P, m₀, m₁, rcoins⟩) (esR, ps) >>= _)
      unfold challE; dsimp only
      rw [runEM_bind, runEM_get, pure_bind, runEM_bind, runEM_get, pure_bind]; dsimp only
      rw [habL, habR, (eraseSt_win he).symm]
      by_cases hg : (false || esL.g.win) = true
      · simp only [hg, ↓reduceIte, runEM_pure, pure_bind]; exact ih none (esL, cs) (esR, ps) hs
      · simp only [hg, Bool.false_eq_true, ↓reduceIte]
        cases hepL : esL.g.epMgmt (2 + Δcka) qep P rcoins.isSome with
        | none => rw [eraseSt_epMgmt_none he hepL, runEM_pure, runEM_pure, pure_bind, pure_bind]; exact ih none (esL, cs) (esR, ps) hs
        | some s₁L =>
          rcases eraseSt_epMgmt_some he hepL with ⟨s₁R, hepR, he₁, _, _⟩
          rw [hepR]; dsimp only
          have hep₁_eq : s₁R.epoch P = s₁L.epoch P := (congrFun (eraseSt_epoch he₁) P).symm
          have hsc_eq : (!s₁R.safeCh (2 + Δcka) P || !(Config.priv (Msg := M) tStar).challAllowedIn (s₁R.epoch P)) =
              (!s₁L.safeCh (2 + Δcka) P || !(Config.priv (Msg := M) tStar).challAllowedIn (s₁L.epoch P)) := by
            rw [(eraseSt_safeCh he₁ (2 + Δcka) P).symm, hep₁_eq]
          rw [hsc_eq]
          by_cases hsc : (!s₁L.safeCh (2 + Δcka) P || !(Config.priv (Msg := M) tStar).challAllowedIn (s₁L.epoch P)) = true
          · simp only [hsc, ↓reduceIte, runEM_pure, pure_bind]; exact ih none (esL, cs) (esR, ps) hs
          · simp only [hsc, Bool.false_eq_true, ↓reduceIte, (eraseSt_leakDoom he he₁ poP(tL,tStar)).symm]
            cases hld : Policy.leakDoom poP(tL,tStar) esL.g s₁L
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hm_eq : ((pCfg(tStar)).challMsg (s₁R.epoch P)).getD (if esR.g.b = true then m₁ else m₀) =
                  ((pCfg(tStar)).challMsg (s₁L.epoch P)).getD (if esL.g.b = true then m₁ else m₀) := by
                rw [hep₁_eq, (eraseSt_b he).symm]
              rw [hm_eq]
              exact hSendCore P _ (some (m₀, m₁)) rcoins true s₁L s₁R esL cs esR ps k hs hepL hepR hld ih
            · simp only [↓reduceIte, runEM_abort_pure, pure_bind]
              exact (evalEng_doom _ _ _ _ _ _ _ _ _ _ (Or.inl rfl)).trans (evalEng_doom _ _ _ _ _ _ _ _ _ _ (Or.inl rfl)).symm
    · rcases hDeliver ⟨P, c⟩ esL cs esR ps hs with ⟨out, sL', sR', hL, hR, hs'⟩
      change DEq (runEM _ (deliverE _ _ _ ⟨P, c⟩) (esL, cs) >>= _) (runEM _ (deliverE _ _ _ ⟨P, c⟩) (esR, ps) >>= _)
      rw [hL, hR, pure_bind, pure_bind]; exact ih out sL' sR' hs'
    · rcases hInject ⟨P, c⟩ esL cs esR ps hs with ⟨out, sL', sR', hL, hR, hs'⟩
      change DEq (runEM _ (injectE _ _ _ _ ⟨P, c⟩) (esL, cs) >>= _) (runEM _ (injectE _ _ _ _ ⟨P, c⟩) (esR, ps) >>= _)
      rw [hL, hR, pure_bind, pure_bind]; exact ih out sL' sR' hs'
    · rcases hCorr P (esL, cs) (esR, ps) hs with ⟨out, sL', sR', hL, hR, hsd⟩
      change DEq (runEM _ (corrE _ _ P) (esL, cs) >>= _) (runEM _ (corrE _ _ P) (esR, ps) >>= _)
      rw [hL, hR, pure_bind, pure_bind]
      rcases hsd with hs' | ⟨hdL, hdR⟩
      · exact ih out sL' sR' hs'
      · exact (evalEng_doom _ _ _ _ _ _ _ _ _ sL' hdL).trans (evalEng_doom _ _ _ _ _ _ _ _ _ sR' hdR).symm

/-! ### Initial state coupling and main proof -/

theorem init_sync
    (cka : CKAS) (prng : PRNGS)
    (fs : FSS) (lam : I) (Δcka : ℕ)
    (tL : Option ℕ) (tStar : ℕ) (b : Bool) (kr : KR) (kc_game kc : KC)
    (ps₁ : pGS) (hkc : tL.isSome = true → kc_game = kc)
    (hps₁ : 0 < tStar → ps₁.b = false ∧ ps₁.prf = false ∧ ps₁.prng = false ∧
      ps₁.corr = (tL.isSome && decide (0 < healEpoch tL)) ∧ ps₁.σ = (prng.up (prng.init kr) lam).1) :
    let out := prng.up (prng.init kr) lam
    let γAL : Option Γ := if tL.isNone then some (cka.initA kc) else none
    let γBL : Option Γ := if tL.isNone then some (cka.initB kc) else none
    let σR : Option Sig := if decide (tStar ≤ 0) || (tL.isSome && decide (0 < healEpoch tL)) then some out.1 else none
    let pL := mkParties (T := T) γAL γBL out.1 (fs.initSender out.2) (fs.initReceiver out.2)
    let pR := mkParties (T := T) (cka.initA kc) (cka.initB kc) σR (fs.initSender out.2) (fs.initReceiver out.2)
    let gL : CtxL := { st := fun P => match P with | .A => pL.1 | .B => pL.2, b }
    let gR : CtxR := { st := fun P => match P with | .A => pR.1 | .B => pR.2, b }
    Sync prng Δcka tL tStar ({ g := gL, h := {} }, CKA.initState cka kc_game true) ({ g := gR, h := {} }, ps₁) := by
  intro out γAL γBL σR pL pR gL gR
  refine ⟨rfl, rfl, rfl, ⟨fun _ h => by contradiction, fun _ h => by contradiction⟩, ?_,
    ⟨rfl, fun P htL _ => by rw [hkc htL]; cases P <;> exact ⟨rfl, rfl⟩⟩,
    ⟨fun _ _ => ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩, fun hlt => hps₁ hlt⟩
  intro P; cases tL <;> cases P <;>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩ <;> simp [gL, gR, pL, pR, mkParties, γAL, γBL, healEpoch]

theorem runHM_initCKA_none [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    (cka : CKAS) (prng : PRNGS)
    (fs : FSS) (lam : I) (Δcka tStar : ℕ)
    (h : CKAState T I) (cs : cGS) :
    runHM (CKA.oracleImpl cka Δcka (healEpoch none)) (initCKA cka prng fs lam ⟨false, none, tStar⟩) h cs =
      ($ᵗ KR : ProbComp KR) >>= fun kr => ($ᵗ KC : ProbComp KC) >>= fun kc =>
        let out := prng.up (prng.init kr) lam
        pure ((some (mkParties (some (cka.initA kc)) (some (cka.initB kc)) out.1
          (fs.initSender out.2) (fs.initReceiver out.2)), h), cs) := by
  unfold initCKA; dsimp only; rw [runHM_bind, runHM_sampleT, bind_map_left]
  refine bind_congr fun kr => ?_; dsimp only; rw [runHM_bind, runHM_sampleT, bind_map_left]
  refine bind_congr fun kc => ?_; dsimp only; rw [runHM_bind, runHM_pure, pure_bind]; dsimp only; rw [runHM_pure]

theorem runHM_initCKA_some [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
    (cka : CKAS) (prng : PRNGS)
    (fs : FSS) (lam : I) (Δcka l tStar : ℕ)
    (h : CKAState T I) (cs : cGS) :
    runHM (CKA.oracleImpl cka Δcka (healEpoch (some l))) (initCKA cka prng fs lam ⟨false, some l, tStar⟩) h cs =
      ($ᵗ KR : ProbComp KR) >>= fun kr =>
        let out := prng.up (prng.init kr) lam
        pure ((some (mkParties none none out.1 (fs.initSender out.2) (fs.initReceiver out.2)), h), cs) := by
  unfold initCKA; dsimp only; rw [runHM_bind, runHM_sampleT, bind_map_left]
  refine bind_congr fun kr => ?_; dsimp only; rw [runHM_bind, runHM_pure, pure_bind]; dsimp only; rw [runHM_pure]

@[expose] def privBranchRun {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS HS Γv Sv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (oimpl : QueryImpl tspec (StateT OS ProbComp))
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SS RS)
    (init : HM tspec HS (Option (VP Γv T Sv SS RS × VP Γv T Sv SS RS))) (h₀ : HS)
    (Δ qep maxSkip : ℕ) (tL : Option ℕ) (tStar : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) (os : OS) : ProbComp Bool :=
  uB >>= fun b =>
    runHM oimpl init h₀ os >>= fun x =>
    match x.1.1 with
    | none => uB
    | some (vA, vB) =>
      let g : Ctx Γv T Sv SS RS M E := { st := fun P => Party.casesOn P vA vB, b }
      evalEng oimpl hk Δ qep maxSkip pCfg(tStar) poP(tL,tStar) b A ({ g, h := x.1.2 }, x.2)

theorem engRun_priv_branch_eq {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS HS Γv Sv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (oimpl : QueryImpl tspec (StateT OS ProbComp))
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SS RS)
    (init : HM tspec HS (Option (VP Γv T Sv SS RS × VP Γv T Sv SS RS))) (h₀ : HS)
    (Δ qep maxSkip : ℕ) (tL : Option ℕ) (tStar : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) (comp : TComp tspec Bool)
    (hcomp : comp = (sampleT Bool >>= fun b =>
      engRun hk Δ qep maxSkip pCfg(tStar) poP(tL,tStar) init h₀ b A >>= fun res =>
      match res with | none => sampleT Bool | some (b', es) => privOut Δ poP(tL,tStar) b b' es))
    (os : OS) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT OS ProbComp) + oimpl) comp).run' os =
    privBranchRun oimpl hk init h₀ Δ qep maxSkip tL tStar A os := by
  unfold privBranchRun
  rw [hcomp, StateT.run'_eq]; change Prod.fst <$> (simulateQ (outerFull oimpl) _).run os = _
  simp only [engRun, simulateQ_bind, run_bind, bind_assoc,
    simulateQ_outerFull_sampleT, bind_map_left, map_bind, runHM]
  refine bind_congr fun b => bind_congr fun ⟨⟨vs, h⟩, os₁⟩ => ?_
  rcases vs with _ | ⟨vA, vB⟩
  · simp [simulateQ_outerFull_sampleT]
  · simp only [evalEng, runEM, simulateQ_bind, run_bind, bind_assoc, simulateQ_pure,
      run_pure, pure_bind, bind_map_left, simulateQ_outerFull_privOut]
    congr 6; funext P; cases P <;> rfl

theorem branch_redCKAPriv_valid_gen
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {HS_L : Type}
    (cka : CKAS) (prng : PRNGS)
    (fs : FSS) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (tStar : ℕ) (bPrng : Bool)
    (hkL : HKS HS_L Γ T Sig SS RS M E CCoins (Option Γ) Sig SS RS)
    (initL : HM (CKA.spec Γ CCoins T I) HS_L (Option (VP (Option Γ) T Sig SS RS × VP (Option Γ) T Sig SS RS)))
    (h₀L : HS_L) (A : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (hInitNone : ∀ cs, tL = none →
      runHM (CKA.oracleImpl cka Δcka (healEpoch none)) initL h₀L cs =
        (($ᵗ KR : ProbComp KR) >>= fun kr => ($ᵗ KC : ProbComp KC) >>= fun kc =>
          let out := prng.up (prng.init kr) lam
          pure ((some (mkParties (some (cka.initA kc)) (some (cka.initB kc)) out.1
                  (fs.initSender out.2) (fs.initReceiver out.2)), h₀L), cs)))
    (hInitSome : ∀ l cs, tL = some l →
      runHM (CKA.oracleImpl cka Δcka (healEpoch (some l))) initL h₀L cs =
        (($ᵗ KR : ProbComp KR) >>= fun kr =>
          let out := prng.up (prng.init kr) lam
          pure ((some (mkParties none none out.1 (fs.initSender out.2) (fs.initReceiver out.2)), h₀L), cs)))
    (hRootInit : ∀ kr, ∃ ps₁,
      runHM pO(prng) (rootPRNG (T := T) prng moP(tL,tStar) 0 lam none)
        {} { σ := prng.init kr, b := bPrng } =
        pure ((some (let out := prng.up (prng.init kr) lam
          (if decide (tStar ≤ 0) || (tL.isSome && decide (0 < healEpoch tL)) then some out.1 else none,
           out.2)), ({} : PRNGState T Sig K)), ps₁) ∧
      ∀ b kc_game kc, (tL.isSome = true → kc_game = kc) →
        let out := prng.up (prng.init kr) lam
        let γAL : Option Γ := if tL.isNone then some (cka.initA kc) else none
        let γBL : Option Γ := if tL.isNone then some (cka.initB kc) else none
        let σR : Option Sig := if decide (tStar ≤ 0) || (tL.isSome && decide (0 < healEpoch tL)) then some out.1 else none
        let pL := mkParties (T := T) γAL γBL out.1 (fs.initSender out.2) (fs.initReceiver out.2)
        let pR := mkParties (T := T) (cka.initA kc) (cka.initB kc) σR (fs.initSender out.2) (fs.initReceiver out.2)
        let gL : CtxL := { st := fun P => Party.casesOn P pL.1 pL.2, b }
        let gR : CtxR := { st := fun P => Party.casesOn P pR.1 pR.2, b }
        DEq (evalEng cO(cka,Δcka,tL) hkL
              (2 + Δcka) qep fs.maxSkip pCfg(tStar) poP(tL,tStar) b A ({ g := gL, h := h₀L }, CKA.initState cka kc_game true))
            (evalEng pO(prng) hkP(cka,prng,fs,tL,tStar)
              (2 + Δcka) qep fs.maxSkip pCfg(tStar) poP(tL,tStar) b A ({ g := gR, h := {} }, ps₁))) :
    DEq (($ᵗ KC : ProbComp KC) >>= fun kc =>
          privBranchRun cO(cka,Δcka,tL) hkL initL h₀L
            (2 + Δcka) qep fs.maxSkip tL tStar A (CKA.initState cka kc true))
        (($ᵗ KR : ProbComp KR) >>= fun kr =>
          privBranchRun pO(prng) hkP(cka,prng,fs,tL,tStar)
            (initPRNG cka prng fs lam moP(tL,tStar)) {}
            (2 + Δcka) qep fs.maxSkip tL tStar A { σ := prng.init kr, b := bPrng }) := by
  have hPRNG :
      DEq (($ᵗ KR : ProbComp KR) >>= fun kr =>
            privBranchRun pO(prng) hkP(cka,prng,fs,tL,tStar)
              (initPRNG cka prng fs lam moP(tL,tStar)) {}
              (2 + Δcka) qep fs.maxSkip tL tStar A { σ := prng.init kr, b := bPrng })
          (uB >>= fun b => ($ᵗ KR : ProbComp KR) >>= fun kr => ($ᵗ KC : ProbComp KC) >>= fun kc =>
            evalEng cO(cka,Δcka,tL) hkL
              (2 + Δcka) qep fs.maxSkip pCfg(tStar) poP(tL,tStar) b A
              (let out := prng.up (prng.init kr) lam
               let γAL : Option Γ := if tL.isNone then some (cka.initA kc) else none
               let γBL : Option Γ := if tL.isNone then some (cka.initB kc) else none
               let pL := mkParties (T := T) γAL γBL out.1 (fs.initSender out.2) (fs.initReceiver out.2)
               ({ g := { st := fun P => Party.casesOn P pL.1 pL.2, b }, h := h₀L }, CKA.initState cka kc true))) := by
    unfold privBranchRun
    refine (DEq.swap ($ᵗ KR) ($ᵗ Bool) _).trans (DEq.bind_right ($ᵗ Bool) fun b => DEq.bind_right ($ᵗ KR) fun kr => ?_)
    unfold initPRNG; rw [runHM_bind, runHM_sampleT, bind_map_left, bind_assoc]
    refine DEq.bind_right ($ᵗ KC) fun kc => ?_
    dsimp only; obtain ⟨ps₁, hroot0, hEq⟩ := hRootInit kr
    rw [runHM_bind, hroot0, pure_bind]; dsimp only; rw [runHM_pure, pure_bind]; dsimp only
    exact (hEq b kc kc fun _ => rfl).symm
  refine DEq.trans ?_ hPRNG.symm; unfold privBranchRun
  cases tL with
  | none =>
    refine (DEq.bind_right ($ᵗ KC) fun kc_game => DEq.bind_right ($ᵗ Bool) fun b => ?_).trans (DEq.bind_const ($ᵗ KC) _)
    rw [hInitNone _ rfl, bind_assoc]; refine DEq.bind_right ($ᵗ KR) fun kr => ?_
    rw [bind_assoc]; refine DEq.bind_right ($ᵗ KC) fun kc => ?_; rw [pure_bind]; dsimp only
    obtain ⟨_, _, hEq⟩ := hRootInit kr
    exact (hEq b kc_game kc fun h => by contradiction).trans (hEq b kc kc fun _ => rfl).symm
  | some l =>
    refine (DEq.bind_right ($ᵗ KC) fun kc => DEq.bind_right ($ᵗ Bool) fun b => ?_).trans
      ((DEq.swap ($ᵗ KC) ($ᵗ Bool) _).trans (DEq.bind_right ($ᵗ Bool) fun _ => DEq.swap ($ᵗ KC) ($ᵗ KR) _))
    rw [hInitSome l _ rfl, bind_assoc]; refine DEq.bind_right ($ᵗ KR) fun kr => ?_; rw [pure_bind]; exact DEq.refl _

section PrivateSync

set_option linter.unusedSectionVars false

variable [DecidableEq M] [DecidableEq T] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType CCoins] [SampleableType I] [SampleableType K]
  {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
  {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ} {tStar : ℕ}

local notation "Δ2" => (2 + Δcka)
local notation "pC" => Config.priv tStar
local notation "mP" => Mode.mk false tL tStar
local notation "pP" => Policy.mk false tL tStar
local notation "cI" => CKA.oracleImpl cka Δcka (healEpoch tL)
local notation "pI" => PRFPRNG.oracleImpl prng
local notation "hC" => hooksCKA cka prng fs Δcka mP
local notation "hP" => hooksPRNG cka prng fs mP
local notation "SyncS" => Sync prng Δcka tL tStar

private theorem runEM_corrE_sync (P : Party) (sL : JSL) (sR : JSR)
    (hs : SyncS sL sR) (hvg : lastLeakGuessAdmissible Δ2 tL tStar = true) :
    ∃ ans sL' sR',
      runEM cI
        (corrE hC pP P) sL = pure (ans, sL') ∧
      runEM pI
        (corrE hP pP P) sR = pure (ans, sR') ∧
      (SyncS sL' sR' ∨ (Doom tL sL'.1 ∧ Doom tL sR'.1)) := by
  rcases sL with ⟨esL, cs⟩; rcases sR with ⟨esR, ps⟩
  have habL := hs.1; have habR := hs.2.1; have he := hs.2.2.1
  unfold corrE; rw [runEM_bind, runEM_get, pure_bind, runEM_bind, runEM_get, pure_bind]; dsimp only
  rw [habL, habR, ← eraseSt_win he, ← eraseSt_corrAllowed he P]
  by_cases hguard : (esL.g.win || !esL.g.corrAllowed P) = true
  · simp only [Bool.false_or, hguard, ↓reduceIte, runEM_pure]; exact ⟨none, (esL, cs), (esR, ps), rfl, rfl, Or.inl hs⟩
  · simp only [Bool.false_or, hguard, Bool.false_eq_true, ↓reduceIte]
    have he_ac := eraseSt_afterCorr he P
    rw [← eraseSt_leakDoom he he_ac pP, ← eraseSt_corrDoom he pP P]
    by_cases hdoom : (Policy.leakDoom pP esL.g (esL.g.afterCorr P) ||
        Policy.corrDoom pP esL.g P) = true
    · simp only [hdoom, ↓reduceIte, runEM_abort_pure]
      exact ⟨none, ({ esL with abort := true }, cs), ({ esR with abort := true }, ps), rfl, rfl, Or.inr ⟨Or.inl rfl, Or.inl rfl⟩⟩
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte]
      have hdoom' := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hdoom)
      rcases runHM_reveal_sync cka prng fs Δcka tL tStar P esL cs esR ps hs hvg hdoom'.1 hdoom'.2 with ⟨hrevL, hrevR⟩
      rw [runEM_bind, runEM_liftH, hrevL, map_pure, pure_bind]; dsimp only; rw [runEM_modify_pure]
      rw [runEM_bind, runEM_liftH, hrevR, map_pure, pure_bind]; dsimp only; rw [runEM_modify_pure]
      rcases hs with ⟨_, _, _, hinv, hp, hcka, hpp, hprng⟩
      exact ⟨_, _, _, rfl, rfl, Or.inl ⟨habL, habR, he_ac, hinv.afterCorr, hp, hcka, hpp, hprng⟩⟩

private theorem runHM_vRecv_sync (P : Party) (c : CT) (rec : Option (Record M CT))
    (esL : ESL) (cs : cGS) (esR : ESR) (ps : pGS)
    (hs : SyncS (esL, cs) (esR, ps)) :
    (runHM cI
        (vRecv hC esL.g P (esL.g.st P) c rec) esL.h cs =
        pure ((some none, esL.h), cs) ∧
      runHM pI
        (vRecv hP esR.g P (esR.g.st P) c rec) esR.h ps =
        pure ((some none, esR.h), ps)) ∨
    ∃ st'L st'R i m,
      runHM cI
        (vRecv hC esL.g P (esL.g.st P) c rec) esL.h cs =
        pure ((some (some (st'L, c.1.1, i, m)), esL.h), cs) ∧
      runHM pI
        (vRecv hP esR.g P (esR.g.st P) c rec) esR.h ps =
        pure ((some (some (st'R, c.1.1, i, m)), esR.h), ps) ∧
      RecvStep cka Δcka tL tStar esL esR cs P c.1.1 st'L st'R := by
  rcases hs with ⟨_, _, _, _, hp, _, hpp, _⟩; dsimp only at hp hpp
  rcases hp P with ⟨hidL, hidR, htcurL, htcurR, hvS, hvR, hTcur, hγ, hroot⟩
  unfold vRecv; dsimp only; rw [hidL, hidR, htcurL, htcurR]
  by_cases hbad : (P.sendsIn c.1.1 || decide (esL.g.epoch P + 1 < c.1.1)) = true
  · left; simp [hbad, runHM_pure]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    have hbad' := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hbad)
    have hle1 : c.1.1 ≤ esL.g.epoch P + 1 := by have := of_decide_eq_false hbad'.2; omega
    by_cases hstep : c.1.1 = esL.g.epoch P + 1
    · simp only [hstep, ↓reduceIte]
      cases hTn : c.1.2 with
      | none => left; simp [runHM_pure]
      | some Tn =>
        have hsends : P.sendsIn (esL.g.epoch P + 1) = false := hstep ▸ hbad'.1
        rcases hpp.recv_step P with ⟨hcL, hcR⟩ | ⟨_, hepO, Tc, Ik, hcL, ⟨hcR, hrootO⟩, hcsO⟩
        · left; unfold hooksCKA hooksPRNG; simp [runHM_bind, runHM_get, hcL, hcR, runHM_pure]
        · by_cases hTc : Tc = Tn
          · subst hTc; unfold hooksCKA hooksPRNG
            simp only [runHM_bind, runHM_get, pure_bind, hcL, hcR, ↓reduceIte, runHM_pure, update_self]
            cases hfs : fs.receive (fs.initReceiver (prng.up (esL.g.st P).root Ik).2) c.1 c.2 with
            | none => left; simp [runHM_pure]
            | some res =>
              rcases res with ⟨v', i, m⟩
              right
              refine ⟨_, _, i, m, runHM_pure _ _ _ _, runHM_pure _ _ _ _, Or.inr
                ⟨rfl, hsends, rfl, rfl, rfl, rfl, hvS, by rw [hvR], hTcur, ?_, rfl, hepO, hrootO, Tc, rfl, hcsO⟩⟩
              cases hγ' : (esL.g.st P).γ with
              | none => rfl
              | some γ0 =>
                rw [hγ] at hγ'; split at hγ'
                · simp [Option.some.inj hγ'.symm]
                · contradiction
          · left; unfold hooksCKA hooksPRNG; simp [runHM_bind, runHM_get, hcL, hcR, hTc, runHM_pure]
    · simp only [hstep, ↓reduceIte, pure_bind]; rw [hvR]
      cases hvRt : (esR.g.st P).vR c.1.1 with
      | none => left; simp [runHM_pure]
      | some v =>
        unfold hooksCKA hooksPRNG; dsimp only
        rw [runHM_bind, runHM_pure, pure_bind, runHM_bind, runHM_pure, pure_bind]; dsimp only
        cases hfs : fs.receive v c.1 c.2 with
        | none => left; simp [runHM_pure]
        | some res =>
          rcases res with ⟨v', i, m⟩
          right
          exact ⟨_, _, i, m, runHM_pure _ _ _ _, runHM_pure _ _ _ _, Or.inl
            ⟨by omega, htcurL, rfl, rfl, hidL, hidR, htcurL, htcurR, hvS, rfl, hTcur, hγ, hroot⟩⟩

private theorem sync_after_new_send (P : Party) (m : M) (bad isChall : Bool)
    (coins : CCoins) (Ik : I)
    (s₁L : CtxL) (s₁R : CtxR)
    (esL : ESL) (cs : cGS) (esR : ESR) (ps ps' : pGS)
    (hs : SyncS (esL, cs) (esR, ps))
    (hsends : P.sendsIn (esL.g.epoch P + 1) = true)
    (hepL : esL.g.epMgmt Δ2 qep P bad = some s₁L)
    (hepR : esR.g.epMgmt Δ2 qep P bad = some s₁R)
    (hps' : esL.g.epoch P + 1 < tStar →
      ps'.b = false ∧ ps'.prf = false ∧ ps'.prng = false ∧
      ps'.corr = (tL.isSome && decide (esL.g.epoch P + 1 < healEpoch tL)) ∧
      ps'.σ = (prng.up (esL.g.st P).root Ik).1) :
    let ep := esL.g.epoch P; let c_cka := cka.send (esR.g.st P).γ coins; let p := prng.up (esL.g.st P).root Ik
    let γ'L : Option Γ := if tL.isNone || decide (healEpoch tL + Δcka ≤ ep + 1) then some c_cka.1 else none
    let σ'R : Option Sig := if decide (tStar ≤ ep + 1) || (tL.isSome && decide (ep + 1 < healEpoch tL)) then some p.1 else none
    let h : Header T := (ep + 1, some c_cka.2.1); let fsOut := fs.send (fs.initSender p.2) h m
    let st'L : VPL := { s₁L.st P with tcur := ep + 1, γ := γ'L, curCkaMsg := some c_cka.2.1, root := p.1, vS := some fsOut.1 }
    let st'R : VPR := { s₁R.st P with tcur := ep + 1, γ := c_cka.1, curCkaMsg := some c_cka.2.1, root := σ'R, vS := some fsOut.1 }
    let c := (h, fsOut.2)
    let recL : Record M CT := ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩
    let recR : Record M CT := ⟨⟨P, s₁R.epoch P, s₁R.idx P + 1⟩, m, c⟩
    let h'L : CKAState T I := { cache := update esL.h.cache (ep + 1) (some (c_cka.2.1, Ik)) }
    let h'R : PRNGState T Sig K := { cache := update esR.h.cache (ep + 1) (some (c_cka.2.1, σ'R, p.2)) }
    let cs' : cGS := if tL.isNone || decide (healEpoch tL + Δcka ≤ ep) then cs else cs.afterSend P c_cka.1 c_cka.2.1
    SyncS
      ({ esL with g := s₁L.record Δ2 P st'L recL isChall, h := h'L }, cs')
      ({ esR with g := s₁R.record Δ2 P st'R recR isChall, h := h'R }, ps') := by
  intro ep c_cka p γ'L σ'R h fsOut st'L st'R c recL recR h'L h'R cs'
  rcases hs with ⟨habL, habR, he, hinv, hp, hcka, hpp, hprng⟩
  dsimp only at habL habR he hinv hp hcka hpp hprng
  rcases eraseSt_epMgmt_some he hepL with ⟨s₁R', hepR', he₁, hst₁L, hst₁R⟩
  rw [hepR] at hepR'; injection hepR' with hepR'; subst hepR'
  have hep₁L : s₁L.epoch = update esL.g.epoch P (ep + 1) := by rw [epMgmt_sendsIn_true hsends hepL]
  have hrec_eq : recR = recL := by dsimp [recL, recR]; rw [eraseSt_epoch he₁, eraseSt_idx he₁]
  have hrec_ep : recL.ct.1.1 = recL.pos.epoch := by dsimp [recL, c, h]; rw [hep₁L, update_self]
  rcases hpp.synced_of_sendsIn hsends with ⟨hAB, hrootAB⟩
  have hep_other : esL.g.epoch P.other = ep := by cases P <;> dsimp [ep] <;> omega
  have hroot_other : (esL.g.st P.other).root = (esL.g.st P).root := by cases P <;> simp [Party.other, hrootAB]
  have hmax_new : max ((s₁L.record Δ2 P st'L recL isChall).epoch .A)
      ((s₁L.record Δ2 P st'L recL isChall).epoch .B) = ep + 1 := by
    simp only [record, hep₁L]; cases P <;> simp [update, hAB, ep]
  have hcs'_of : tL.isSome = true → ep < healEpoch tL + Δcka → cs' = cs.afterSend P c_cka.1 c_cka.2.1 := fun htL hunh => by
    dsimp [cs']; cases tL with
    | none => simp at htL
    | some l => simp [decide_eq_false (by omega : ¬(healEpoch (some l) + Δcka ≤ ep))]
  refine ⟨habL, habR, hrec_eq ▸ eraseSt_record he₁ Δ2 P st'L st'R recL isChall,
    (hinv.epMgmt hepL).record hrec_ep, ?_, ?_, ?_, ?_⟩
  · intro Q
    by_cases hQP : Q = P
    · subst hQP; simp only [record, hep₁L, update_self]
      rcases hp Q with ⟨hidL, hidR, _, _, _, hvR, _, _, _⟩
      dsimp [st'L, st'R]; rw [hst₁L, hst₁R]; exact ⟨hidL, hidR, rfl, rfl, rfl, hvR, rfl, rfl, rfl⟩
    · simp only [record, hep₁L, update_of_ne hQP, hst₁L, hst₁R]; exact hp Q
  · refine ⟨by dsimp [cs']; split <;> exact hcka.1, fun Q htL hQlt => ?_⟩
    simp only [record, hep₁L] at hQlt ⊢
    have hunh : ep < healEpoch tL + Δcka := by
      by_cases hQP : Q = P
      · subst hQP; simp only [update_self] at hQlt; omega
      · simp only [update_of_ne hQP] at hQlt
        have : esL.g.epoch Q = ep := by cases P <;> cases Q <;> dsimp [ep] <;> omega
        omega
    rw [hcs'_of htL hunh]
    by_cases hQP : Q = P
    · subst hQP; simp only [afterSend, update_self]; exact ⟨rfl, by rw [(hcka.2 Q htL hunh).2]⟩
    · simp only [afterSend, update_of_ne hQP, hst₁R] at hQlt ⊢; exact hcka.2 Q htL hQlt
  · refine ⟨fun t' ht' => ?_, Or.inr ⟨P, ep, c_cka.2.1, Ik, hsends,
      by simp [record, hep₁L], by simp [record, hep₁L, Party.other_ne, hep_other],
      by dsimp [h'L]; rw [update_self],
      by simp only [record, hst₁L, update_of_ne (Party.other_ne P), update_self, hroot_other]
         dsimp [h'R, st'L, p]; rw [update_self]; exact ⟨rfl, rfl⟩,
      fun htL hunh => by rw [hcs'_of htL hunh]; simp [afterSend, (hcka.2 P htL hunh).2, ep]⟩⟩
    rw [hmax_new] at ht'; have hne : t' ≠ ep + 1 := by omega
    dsimp [h'L, h'R]; rw [update_of_ne hne, update_of_ne hne]
    exact hpp.1 t' (by cases P <;> simp [hAB, ep] at ht' ⊢ <;> omega)
  · intro hlt; rw [hmax_new] at hlt ⊢; rw [senderOf_eq_of_sendsIn hsends]
    simp only [record, update_self]; exact hps' hlt

private theorem runHM_hooksCKA_startSend_tail (P : Party) (ep : ℕ) (γ : Γ) (σ : Sig) (coins : CCoins) (Ik : I)
    (h : CKAState T I) (cs : cGS) (htL : tL.isNone = false) (hcsep : cs.epoch P = ep)
    (f : Option Γ → HM (CKA.spec Γ CCoins T I) (CKAState T I) (Option (Option Γ × T × Sig × SS)))
    (hfs : ∀ γ', f (some γ') = pure (some (some γ', (cka.send γ coins).2.1,
      (prng.up σ Ik).1, fs.initSender (prng.up σ Ik).2))) :
    let c := cka.send γ coins; let cs' := cs.afterSend P c.1 c.2.1
    (runHM cI (cacheC (ep + 1) (c.2.1, Ik)) h cs' >>= fun r =>
      runHM cI
        (if (mP).tH + Δcka ≤ ep + 1 then liftC (CKA.corrQuery P) >>= f
         else pure (some (none, c.2.1, (prng.up σ Ik).1, fs.initSender (prng.up σ Ik).2))) r.1.2 r.2) =
    pure ((some (if tL.isNone || decide (healEpoch tL + Δcka ≤ ep + 1) then some c.1 else none,
      c.2.1, (prng.up σ Ik).1, fs.initSender (prng.up σ Ik).2),
      { cache := update h.cache (ep + 1) (some (c.2.1, Ik)) }), cs') := by
  intro c cs'; simp only [cacheC, runHM_modify, pure_bind]
  by_cases hfin : healEpoch tL + Δcka ≤ ep + 1
  · have hfin' : (mP).tH + Δcka ≤ ep + 1 := hfin
    simp only [hfin', ↓reduceIte]; rw [runHM_bind, runHM_liftC_corr, pure_bind]
    have hfin_cs : cs'.finished Δcka (healEpoch tL) P = true := by
      simp [cs', finished, afterSend, hcsep, hfin]
    have hst_cs : cs'.st P = c.1 := by simp [cs', afterSend]
    simp only [hfin_cs, Bool.or_true, ↓reduceIte, hst_cs, hfs, runHM_pure, hfin, decide_true, Bool.or_true]; rfl
  · have hfin' : ¬((mP).tH + Δcka ≤ ep + 1) := hfin
    simp [hfin', htL, hfin, runHM_pure]

private theorem evalEng_sendCore_sync (b : Bool) (P : Party) (m : M) (pair : Option (M × M)) (rcoins : Option CCoins) (isChall : Bool)
    (s₁L : CtxL) (s₁R : CtxR)
    (esL : ESL) (cs : cGS) (esR : ESR) (ps : pGS)
    (k : Option CT → OracleComp SMS Bool)
    (hvg : lastLeakGuessAdmissible Δ2 tL tStar = true)
    (hs : SyncS (esL, cs) (esR, ps))
    (hepL : esL.g.epMgmt Δ2 qep P rcoins.isSome = some s₁L)
    (hepR : esR.g.epMgmt Δ2 qep P rcoins.isSome = some s₁R)
    (hld : Policy.leakDoom pP esL.g s₁L = false)
    (ih : ∀ r sL' sR', SyncS sL' sR' →
      DEq (evalEng cI hC
            Δ2 qep fs.maxSkip pC pP b (k r) sL')
          (evalEng pI hP
            Δ2 qep fs.maxSkip pC pP b (k r) sR')) :
    DEq (runEM cI
          (sendCore hC Δ2 s₁L P m pair rcoins isChall) (esL, cs) >>=
          fun r => evalEng cI hC
            Δ2 qep fs.maxSkip pC pP b (k r.1) r.2)
        (runEM pI
          (sendCore hP Δ2 s₁R P m pair rcoins isChall) (esR, ps) >>=
          fun r => evalEng pI hP
            Δ2 qep fs.maxSkip pC pP b (k r.1) r.2) := by
  rcases hs with ⟨habL, habR, he, hinv, hp, hcka, hpp, hprng⟩
  have hs : SyncS (esL, cs) (esR, ps) := ⟨habL, habR, he, hinv, hp, hcka, hpp, hprng⟩
  dsimp only at habL habR he hinv hp hcka hpp hprng
  rcases eraseSt_epMgmt_some he hepL with ⟨s₁R', hepR', he₁, hst₁L, hst₁R⟩
  rw [hepR] at hepR'; injection hepR' with hepR'; subst hepR'
  by_cases hmL : MissedTL tL s₁L
  · exact (evalEng_sendCore_of_missedTL _ _ Δ2 qep fs.maxSkip pC
      pP b s₁L P m pair rcoins isChall k (esL, cs) hmL).trans
      (evalEng_sendCore_of_missedTL _ _ Δ2 qep fs.maxSkip pC
        pP b s₁R P m pair rcoins isChall k (esR, ps) (eraseSt_missedTL he₁ hmL)).symm
  · rcases hp P with ⟨hidL, hidR, htcurL, htcurR, hvS, hvR, hTcur, hγ, hroot⟩
    set ep := esL.g.epoch P
    have hfsL : ∀ ctx P t ss h m pair, (hC).fsSend ctx P t ss h m pair =
        pure (some (fs.send ss h m)) := fun _ _ _ _ _ _ _ => rfl
    have hfsR : ∀ ctx P t ss h m pair, (hP).fsSend ctx P t ss h m pair =
        pure (some (fs.send ss h m)) := fun _ _ _ _ _ _ _ => rfl
    by_cases hsends : P.sendsIn (ep + 1) = true
    · have hsendsL : (s₁L.st P).id.sendsIn ((s₁L.st P).tcur + 1) = true := by rw [hst₁L, hidL, htcurL]; exact hsends
      have hsendsR : (s₁R.st P).id.sendsIn ((s₁R.st P).tcur + 1) = true := by rw [hst₁R, hidR, htcurR]; exact hsends
      rw [runEM_sendCore_sendsIn_true _ _ fs hfsL _ s₁L P m pair rcoins isChall esL cs hsendsL,
          runEM_sendCore_sendsIn_true _ _ fs hfsR _ s₁R P m pair rcoins isChall esR ps hsendsR]
      simp only [hst₁L, hst₁R, htcurL, htcurR]
      rcases prng_pre_of_sync_sendsIn hs hsends with ⟨hroot_pre, hps_pre⟩
      rcases hpp.synced_of_sendsIn hsends with ⟨hAB, _⟩
      by_cases hloc : (tL.isNone || decide (healEpoch tL + Δcka ≤ ep)) = true
      · have hγ_some : (esL.g.st P).γ = some (esR.g.st P).γ := by rw [hγ, hloc]; rfl
        have hloc_next : (tL.isNone || decide (healEpoch tL + Δcka ≤ ep + 1)) = true := by
          rcases Bool.or_eq_true_iff.mp hloc with h1 | h2
          · simp [h1]
          · simp only [decide_eq_true_eq] at h2; simp [decide_eq_true (by omega : healEpoch tL + Δcka ≤ ep + 1)]
        have hnotH : ¬(tL.isSome = true ∧ ep + 1 = healEpoch tL) := fun ⟨htL, heqH⟩ => by
          rcases Bool.or_eq_true_iff.mp hloc with h1 | h2
          · cases tL <;> simp at h1 htL
          · simp only [decide_eq_true_eq] at h2; omega
        rw [hγ_some]
        cases rcoins with
        | some coins =>
          rcases runHM_rootPRNG_known prng esR.h ps hvg (fun _ => hroot_pre) (fun _ => hps_pre) (by omega) hnotH
            (Ik := (cka.send (esR.g.st P).γ coins).2.2) with ⟨ps', hroot_run, hps'⟩
          unfold hooksCKA hooksPRNG; dsimp only
          rw [runHM_bind, runHM_pure, pure_bind]; dsimp only
          rw [runHM_bind]; simp only [cacheC, runHM_modify, pure_bind, runHM_pure]
          rw [runHM_bind, hroot_run]; simp only [pure_bind, runHM_bind, runHM_modify, runHM_pure]
          have hsync' := sync_after_new_send (cka := cka) (fs := fs) P m true isChall
            coins (cka.send (esR.g.st P).γ coins).2.2 s₁L s₁R esL cs esR ps ps' hs hsends hepL hepR hps'
          dsimp only [ep] at hloc hloc_next ⊢; simp only [hst₁L, hst₁R, hloc_next, hloc, ↓reduceIte] at hsync'
          exact ih _ _ _ hsync'
        | none =>
          unfold hooksCKA hooksPRNG; dsimp only
          rw [runHM_bind, runHM_sampleT, bind_map_left, runHM_bind, runHM_sampleT, bind_map_left]
          simp only [bind_assoc]
          refine DEq.bind_right ($ᵗ CCoins) fun coins => ?_
          rcases runHM_rootPRNG_known prng esR.h ps hvg (fun _ => hroot_pre) (fun _ => hps_pre) (by omega) hnotH
            (Ik := (cka.send (esR.g.st P).γ coins).2.2) with ⟨ps', hroot_run, hps'⟩
          rw [runHM_bind]; simp only [cacheC, runHM_modify, pure_bind, runHM_pure]
          rw [runHM_bind, hroot_run]; simp only [pure_bind, runHM_bind, runHM_modify, runHM_pure]
          have hsync' := sync_after_new_send (cka := cka) (fs := fs) P m false isChall
            coins (cka.send (esR.g.st P).γ coins).2.2 s₁L s₁R esL cs esR ps ps' hs hsends hepL hepR hps'
          dsimp only [ep] at hloc hloc_next ⊢; simp only [hst₁L, hst₁R, hloc_next, hloc, ↓reduceIte] at hsync'
          exact ih _ _ _ hsync'
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hloc
        rcases hloc with ⟨htL_not_none, hunh⟩
        have htL_some : tL.isSome = true := by cases tL <;> simp at htL_not_none ⊢
        have htL_none_false : tL.isNone = false := by cases tL <;> simp at htL_not_none ⊢
        have hloc_false : (tL.isNone || decide (healEpoch tL + Δcka ≤ ep)) = false := by
          simp [htL_none_false, decide_eq_false (by omega : ¬(healEpoch tL + Δcka ≤ ep))]
        have hγ_none : (esL.g.st P).γ = none := by rw [hγ, hloc_false]; rfl
        rw [hγ_none]
        have hPO : esL.g.epoch P.other = ep := by cases P <;> dsimp [ep, Party.other] <;> omega
        rcases hcka.2 P htL_some hunh with ⟨hcs_stP, hcs_epP⟩
        rcases hcka.2 P.other htL_some (by rw [hPO]; exact hunh) with ⟨_, hcs_epO⟩
        have hcanSend : cs.canSend P = true := by unfold canSend; rw [hcs_epP, hcs_epO]; simp [hPO, ep, hsends]
        cases rcoins with
        | some coins =>
          rcases Option.isSome_iff_exists.mp htL_some with ⟨l, htL_eq⟩
          by_cases hle_l : ep + 1 ≤ l
          · have hallow : decide (cs.epoch P + 1 + 2 ≤ healEpoch tL) = true := by
              rw [hcs_epP, htL_eq]; dsimp [healEpoch, ep]; exact decide_eq_true (by omega)
            have hnotH : ¬(tL.isSome = true ∧ ep + 1 = healEpoch tL) := by rw [htL_eq]; dsimp [healEpoch]; omega
            rcases runHM_rootPRNG_known prng esR.h ps hvg (fun _ => hroot_pre) (fun _ => hps_pre) (by omega) hnotH
              (Ik := (cka.send (esR.g.st P).γ coins).2.2) with ⟨ps', hroot_run, hps'⟩
            unfold hooksCKA hooksPRNG; dsimp only
            rw [runHM_bind, runHM_liftC_sendBad]
            simp only [hcanSend, Bool.not_true, hallow, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hcs_stP, pure_bind]
            rw [runHM_bind, runHM_hooksCKA_startSend_tail P ep (esR.g.st P).γ (esL.g.st P).root
              coins (cka.send (esR.g.st P).γ coins).2.2 esL.h cs htL_none_false hcs_epP _ (fun _ => rfl)]
            simp only [pure_bind]
            rw [runHM_bind, hroot_run]; simp only [pure_bind, runHM_bind, runHM_modify, runHM_pure]
            have hsync' := sync_after_new_send (cka := cka) (fs := fs) P m true isChall
              coins (cka.send (esR.g.st P).γ coins).2.2 s₁L s₁R esL cs esR ps ps' hs hsends hepL hepR hps'
            dsimp only [ep] at hloc_false ⊢; simp only [hst₁L, hst₁R, hloc_false, Bool.false_eq_true, ↓reduceIte] at hsync'
            exact ih _ _ _ hsync'
          · exfalso; apply hmL; subst htL_eq
            have hvh : healEpoch (some l) + Δcka ≤ tStar := by
              rcases validGuess_healed hvg with h | ⟨_, _, _, hvh'⟩
              · cases h
              · exact hvh'
            exact missedTL_of_bad_send hinv hAB hsends hepL hld hvh hunh (by omega)
        | none =>
          by_cases heqH : ep + 1 = healEpoch tL
          · have hep_lt_tStar : ep < tStar := by
              rcases validGuess_healed hvg with h | ⟨_, _, _, _⟩
              · rw [h] at htL_some; contradiction
              · omega
            rcases hps_pre hep_lt_tStar with ⟨hps_b, hps_prf, hps_prng, _, hps_σ⟩
            have hcs_eqH : (cs.epoch P + 1 != healEpoch tL) = false := by rw [hcs_epP, heqH]; simp
            unfold hooksCKA hooksPRNG; dsimp only
            split
            · rw [runHM_bind, runHM_liftC_chall cka Δcka (healEpoch tL) P esL.h cs hcka.1]
              simp only [hcanSend, Bool.not_true, hcs_eqH, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hcs_stP, bind_assoc, pure_bind]
              rw [runHM_bind, runHM_sampleT, bind_map_left]; simp only [bind_assoc]
              refine DEq.bind_right ($ᵗ CCoins) fun coins => ?_
              rcases runHM_rootPRNG_heal (prng := prng) esR.h ps hvg htL_some heqH ⟨hps_b, hps_prf, hps_prng, hps_σ⟩
                (Ik := (cka.send (esR.g.st P).γ coins).2.2) (σv := (esR.g.st P).root) with ⟨ps', hroot_heal, hps'⟩
              rw [runHM_bind, hroot_heal, bind_map_left]; simp only [bind_assoc]
              refine DEq.bind_right ($ᵗ I) fun Ir => ?_
              rw [runHM_bind, runHM_hooksCKA_startSend_tail P ep (esR.g.st P).γ (esL.g.st P).root
                coins Ir esL.h cs htL_none_false hcs_epP _ (fun _ => rfl)]
              simp only [pure_bind, runHM_bind, runHM_modify, runHM_pure]
              have hsync' := sync_after_new_send (cka := cka) (fs := fs) P m false isChall
                coins Ir s₁L s₁R esL cs esR ps (ps' Ir) hs hsends hepL hepR (hps' Ir)
              dsimp only [ep] at hloc_false ⊢; simp only [hst₁L, hst₁R, hloc_false, Bool.false_eq_true, ↓reduceIte] at hsync'
              exact ih _ _ _ hsync'
            · exact absurd heqH ‹_›
          · have hnotH : ¬(tL.isSome = true ∧ ep + 1 = healEpoch tL) := fun h => heqH h.2
            have hcs_neH : (cs.epoch P + 1 == healEpoch tL) = false := by rw [hcs_epP]; exact beq_eq_false_iff_ne.mpr heqH
            unfold hooksCKA hooksPRNG; dsimp only
            split
            · exact absurd ‹_› heqH
            · rw [runHM_bind, runHM_liftC_send cka Δcka (healEpoch tL) P esL.h cs]
              simp only [hcanSend, Bool.not_true, hcs_neH, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hcs_stP, bind_map_left, bind_assoc]
              rw [runHM_bind, runHM_sampleT, bind_map_left]; simp only [bind_assoc]
              refine DEq.bind_right ($ᵗ CCoins) fun coins => ?_
              rcases runHM_rootPRNG_known prng esR.h ps hvg (fun _ => hroot_pre) (fun _ => hps_pre) (by omega) hnotH
                (Ik := (cka.send (esR.g.st P).γ coins).2.2) with ⟨ps', hroot_run, hps'⟩
              rw [runHM_bind, runHM_hooksCKA_startSend_tail P ep (esR.g.st P).γ (esL.g.st P).root
                coins (cka.send (esR.g.st P).γ coins).2.2 esL.h cs htL_none_false hcs_epP _ (fun _ => rfl)]
              simp only [pure_bind]
              rw [runHM_bind, hroot_run]; simp only [pure_bind, runHM_bind, runHM_modify, runHM_pure]
              have hsync' := sync_after_new_send (cka := cka) (fs := fs) P m false isChall
                coins (cka.send (esR.g.st P).γ coins).2.2 s₁L s₁R esL cs esR ps ps' hs hsends hepL hepR hps'
              dsimp only [ep] at hloc_false ⊢; simp only [hst₁L, hst₁R, hloc_false, Bool.false_eq_true, ↓reduceIte] at hsync'
              exact ih _ _ _ hsync'
    · have hsendsF : P.sendsIn (ep + 1) = false := Bool.eq_false_iff.mpr hsends
      have hs₁L_eq := epMgmt_sendsIn_false hsendsF hepL
      have hs₁R_eq := epMgmt_sendsIn_false (eraseSt_epoch he ▸ hsendsF) hepR
      subst hs₁L_eq; subst hs₁R_eq
      rw [runEM_sendCore_sendsIn_false _ _ fs hfsL _ esL.g P m pair rcoins isChall esL cs (by rw [hidL, htcurL]; exact hsendsF),
          runEM_sendCore_sendsIn_false _ _ fs hfsR _ esR.g P m pair rcoins isChall esR ps (by rw [hidR, htcurR]; exact hsendsF)]
      simp only [htcurL, htcurR, ← hTcur, ← hvS, pure_bind]
      have hsync' := sync_after_same_send prng fs Δcka tL tStar P m isChall esL cs esR ps hs
      dsimp only [ep] at htcurL htcurR hsync' ⊢
      rw [(congrFun (eraseSt_epoch he) P).symm, (congrFun (eraseSt_idx he) P).symm]
      cases hvs : (esL.g.st P).vS <;> (simp only [hvs, htcurL, htcurR, ← hTcur] at hsync' ⊢; exact ih _ _ _ hsync')

end PrivateSync

theorem branch_redCKAPriv_dEq_redPRNGPriv
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAS) (prng : PRNGS)
    (fs : FSS) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (tStar : ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    DEq (CKA.branch cka Δcka (healEpoch tL) true (redCKAPriv cka prng fs lam Δcka qep tL tStar A))
        (PRFPRNG.branch prng false (redPRNGPriv cka prng fs lam Δcka qep tL tStar A)) := by
  have hLHS := congrArg (Bind.bind ($ᵗ KC : ProbComp KC)) (funext fun kc =>
    engRun_priv_branch_eq cO(cka,Δcka,tL)
      hkC(cka,prng,fs,Δcka,tL,tStar) (initCKA cka prng fs lam moP(tL,tStar)) {}
      (2 + Δcka) qep fs.maxSkip tL tStar A (redCKAPriv cka prng fs lam Δcka qep tL tStar A)
      (by unfold redCKAPriv runCKA; simp only [Mode.cfg, Mode.policy, Bool.false_eq_true, ↓reduceIte]; congr 1; funext b; congr 1; funext res; cases res <;> rfl)
      (CKA.initState cka kc true))
  have hRHS := congrArg (Bind.bind ($ᵗ KR : ProbComp KR)) (funext fun kr =>
    engRun_priv_branch_eq pO(prng)
      hkP(cka,prng,fs,tL,tStar) (initPRNG cka prng fs lam moP(tL,tStar)) {}
      (2 + Δcka) qep fs.maxSkip tL tStar A (redPRNGPriv cka prng fs lam Δcka qep tL tStar A)
      (by unfold redPRNGPriv runPRNG; simp only [Mode.cfg, Mode.policy, Bool.false_eq_true, ↓reduceIte]; congr 1; funext b; congr 1; funext res; cases res <;> rfl)
      { σ := prng.init kr, b := false })
  unfold CKA.branch PRFPRNG.branch; rw [hLHS, hRHS]
  by_cases hvg : lastLeakGuessAdmissible (2 + Δcka) tL tStar = true
  · have hnotH0 : ¬(tL.isSome = true ∧ 0 = healEpoch tL) := fun ⟨htL, h0⟩ => by
      cases tL with | none => simp at htL | some l => simp [healEpoch] at h0
    exact branch_redCKAPriv_valid_gen cka prng fs lam Δcka qep tL tStar false
      hkC(cka,prng,fs,Δcka,tL,tStar) (initCKA cka prng fs lam moP(tL,tStar)) {} A
      (fun cs h => h ▸ runHM_initCKA_none cka prng fs lam Δcka tStar {} cs)
      (fun l cs h => h ▸ runHM_initCKA_some cka prng fs lam Δcka l tStar {} cs)
      (fun kr => by
        obtain ⟨ps₁, hroot0, hps₁⟩ := runHM_rootPRNG_known prng ({} : PRNGState T Sig K)
          { σ := prng.init kr, b := false } hvg (fun h => absurd h (by omega))
          (fun h => absurd h (by omega)) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) hnotH0 (Ik := lam) (σv := none)
        exact ⟨ps₁, hroot0, fun b kc_game kc hkc => by
          dsimp only
          have hComm := fun P pos st'L st'R esL cs esR ps h hr =>
            runEM_commitE_sync cka prng fs Δcka tL tStar P pos st'L st'R esL cs esR ps h hr
          convert evalEng_sync_gen (SyncRel := Sync prng Δcka tL tStar) cka prng fs Δcka qep tL tStar b
            hkC(cka,prng,fs,Δcka,tL,tStar)
            (fun b' _ _ h => h.privOutP_eq prng Δcka tL tStar b b')
            (fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
            (fun P m pair rcoins isChall s₁L s₁R esL cs esR ps k h hepL hepR hld ih =>
              evalEng_sendCore_sync b P m pair rcoins isChall s₁L s₁R esL cs esR ps k hvg h hepL hepR hld ih)
            (fun q esL cs esR ps h => runEM_deliverE_gen (RStep := RecvStep cka Δcka tL tStar) (SyncRel := Sync prng Δcka tL tStar)
              cka prng fs Δcka fs.maxSkip pCfg(tStar) tL tStar hkC(cka,prng,fs,Δcka,tL,tStar)
              (fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (fun _ _ _ _ h => h.set_win)
              (fun P c rec esL cs esR ps h => runHM_vRecv_sync P c rec esL cs esR ps h) hComm q esL cs esR ps h)
            (fun q esL cs esR ps h => runEM_injectE_gen (RStep := RecvStep cka Δcka tL tStar) (SyncRel := Sync prng Δcka tL tStar)
              cka prng fs Δcka qep pCfg(tStar) tL tStar hkC(cka,prng,fs,Δcka,tL,tStar)
              (fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) (fun _ _ _ _ h => h.set_win)
              (fun P c esL cs esR ps h => runHM_vRecv_sync P c none esL cs esR ps h) hComm q esL cs esR ps h)
            (fun P sL sR h => runEM_corrE_sync P sL sR h hvg)
            A _ _ (init_sync cka prng fs lam Δcka tL tStar b kr kc_game kc ps₁ hkc hps₁) using 2
          · congr 3; funext P; cases P <;> rfl
          · congr 3; funext P; cases P <;> rfl⟩)
  · have hvgF : lastLeakGuessAdmissible (2 + Δcka) tL tStar = false := Bool.eq_false_iff.mpr hvg
    have hInv : ∀ {ι : Type} {tspec : OracleSpec.{0, 0} ι} {OS HS Γv Sv : Type} {α : Type} [SampleableType α]
        (oimpl : QueryImpl tspec (StateT OS ProbComp))
        (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SS RS)
        (init : HM tspec HS (Option (VP Γv T Sv SS RS × VP Γv T Sv SS RS))) (h₀ : HS) (mkOS : α → OS),
        DEq (($ᵗ α : ProbComp α) >>= fun a =>
              privBranchRun oimpl hk init h₀ (2 + Δcka) qep fs.maxSkip tL tStar A (mkOS a))
            uB := fun oimpl hk init h₀ mkOS =>
      (DEq.bind_right _ fun _ => (DEq.bind_right _ fun b => (DEq.bind_right _ fun x =>
        match x with
        | ((none, _), _) => DEq.refl _
        | ((some (vA, vB), _), _) =>
          (DEq.bind_right _ fun r => by simp [privOutP, hvgF]; exact DEq.refl _).trans (DEq.bind_const _ _)).trans
        (DEq.bind_const _ _)).trans (DEq.bind_const _ _)).trans (DEq.bind_const _ _)
    exact (hInv _ _ _ _ _).trans (hInv _ _ _ _ _).symm

end SyncInvariant

end CryptoGames.SM.Construction.PrivL14

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma9

/-!
# Shifted-Paper Hop 1 Engine and `Δ = 2 + 1` Bound

Provides the shared shifted-paper Lemma 9 step engine (used by both `Δ = 2 + 1` here and `Δ = 2`
in `DeliverForgePaperDir2`) and proves `lemma9_df_shifted_paper`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory OracleComp OracleSpec

namespace CryptoGames.SM.Construction.DeliverForge

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Construction
open CryptoGames.SM.Construction.AuthL9 CryptoGames.SM.Construction.DeliverForge.AuthL9DF

section AuthL9ShiftedPaper

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

local notation "ASpecDF" =>
  unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "GSS" => GameState (PartyState Γ T Sig SS RS) M (Header T × E)
local notation "GSOpt" => GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E)
local notation "ESS" => EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I)
local notation "AdvDFS" => AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

abbrev ckaOraclesShifted (cka : CKAScheme KC Γ CCoins T I) (l : ℕ) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
    CKA.oracleImpl cka 1 (l + 1)

/-- Generic `inject` base impl parameterized by `triv`. Matches `injectImpl` and `injectImplB1` by `rfl`. -/
@[expose] def injectImplGen {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) (cfg : Config Msg)
    (triv : GameState St Msg C → Pos → Bool) :
    QueryImpl ((Party × C) →ₒ Option (RecvResult Msg)) (StateT (GameState St Msg C) ProbComp) :=
  fun ⟨P, c⟩ => do
    let s ← get
    if s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) then return none
    match sm.receive (s.st P) c with
    | none => return some .rejected
    | some (st', t', i', m') =>
      if qep + 1 < t' then return some .rejected
      let pos : Pos := ⟨P.other, t', i'⟩
      if triv s pos then
        set (s.accept P st' pos)
        return some (.accepted t' i' (some m'))
      else
        if cfg.injectFull t' then set { s with win := true }
        return some .rejected

/-- Generic `inject` engine impl parameterized by `triv`. Matches `injectE` and `injectEB1` by `rfl`. -/
@[expose] def injectEGen {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) (Δ qep : ℕ) (cfg : Config M)
    (triv : GameState (VP Γv T Sv SSv RSv) M (Header T × E) → Pos → Bool) :
    QueryImpl ((Party × (Header T × E)) →ₒ Option (RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  fun ⟨P, c⟩ => do
    let es ← get; let s := es.g
    if es.abort || s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) then return none
    match ← liftH (vRecv hk s P (s.st P) c none) with
    | none => abortE; return none
    | some none => return some .rejected
    | some (some (st', t', i', m')) =>
      if qep + 1 < t' then return some .rejected
      let pos : Pos := ⟨P.other, t', i'⟩
      if triv s pos then
        match ← commitE hk s P (s.st P) st' pos with
        | none => return none
        | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
      else
        if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
        return some .rejected

/-- Generic `deliverForge` base impl parameterized by `triv`. Matches `deliverForgeBaseImpl` and `deliverForgeBaseImplB1` by `rfl`. -/
@[expose] def deliverForgeBaseImplGen {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMScheme Key St Msg Coins C) (qep : ℕ) (sameHdr : C → C → Bool) (cfg : Config Msg)
    (triv : GameState St Msg C → Pos → Bool) :
    QueryImpl ((Party × C × C) →ₒ Option (RecvResult Msg)) (StateT (GameState St Msg C) ProbComp) :=
  fun ⟨P, c, c'⟩ => do
    let s ← get
    if s.win then return none
    match s.inTransit P.other c with
    | none => return none
    | some r =>
      if (s.inTransit P.other c').isSome || s.comp.contains r.pos || !(sameHdr c c') then return none
      match sm.receive (s.st P) c' with
      | none => return some .rejected
      | some (st', t', i', m') =>
        if qep + 1 < t' || t' != r.pos.epoch then return some .rejected
        let pos : Pos := ⟨P.other, t', i'⟩
        if triv s pos then
          set (s.accept P st' pos)
          return some (.accepted t' i' (some m'))
        else
          if cfg.injectFull t' then set { s with win := true }
          return some .rejected

/-- Generic `deliverForge` engine impl parameterized by `triv`. Matches `deliverForgeE` and `deliverForgeEB1` by `rfl`. -/
@[expose] def deliverForgeEGen {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) (qep : ℕ) (cfg : Config M)
    (triv : GameState (VP Γv T Sv SSv RSv) M (Header T × E) → Pos → Bool) :
    QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  fun ⟨P, c, c'⟩ => do
    let es ← get; let s := es.g
    if es.abort || s.win then return none
    match s.inTransit P.other c with
    | none => return none
    | some r =>
      if (s.inTransit P.other c').isSome || s.comp.contains r.pos || c.1 != c'.1 then return none
      match ← liftH (vRecv hk s P (s.st P) c' none) with
      | none => abortE; return none
      | some none => return some .rejected
      | some (some (st', t', i', m')) =>
        if qep + 1 < t' || t' != r.pos.epoch then return some .rejected
        let pos : Pos := ⟨P.other, t', i'⟩
        if triv s pos then
          match ← commitE hk s P (s.st P) st' pos with
          | none => return none
          | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
        else
          if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
          return some .rejected

@[expose] def fullImplBaseDFShiftedGen
    (sm : SMScheme (KR × KC) (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
    (Δ l qep tStar : ℕ) (trivL : GSS → Pos → Bool) :
    QueryImpl ASpecDF (StateT GSS ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT GSS ProbComp) +
    ((transmitImpl sm Δ qep + challImpl sm Δ qep (Config.auth tStar) +
      deliverImpl sm (Config.auth tStar) + injectImplGen sm Δ qep (Config.auth tStar) trivL +
      corrImplShiftedPaper (St := PartyState Γ T Sig SS RS) (Msg := M) (C := Header T × E) l) +
      deliverForgeBaseImplGen sm qep sameHdrScheme (Config.auth tStar) trivL)

@[expose] def implEDFShiftedGen
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δ l qep tStar tStarHk : ℕ)
    (trivR : GSOpt → Pos → Bool) :
    QueryImpl ASpecDF (StateT ESS (OracleComp (unifSpec + CKA.spec Γ CCoins T I))) :=
  let hk := hooksCKAShifted cka prng fs l tStarHk
  let cfg : Config M := Config.auth tStar
  let π : Policy := ⟨true, some (l - 1), tStar⟩
  let i₀ : QueryImpl unifSpec
      (EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAStateShifted Γ T I)) := coinsE
  HAdd.hAdd i₀
    (HAdd.hAdd
      (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (transmitE hk Δ qep π) (challE hk Δ qep cfg π))
        (deliverE hk fs.maxSkip cfg)) (injectEGen hk Δ qep cfg trivR)) (corrEShiftedPaper l hk π))
      (deliverForgeEGen hk qep cfg trivR))

theorem fullImplBaseDFShiftedPaper_eq_gen
    (sm : SMScheme (KR × KC) (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) (Δ l qep tStar : ℕ) :
    fullImplBaseDFShiftedPaper sm Δ l qep sameHdrScheme (Config.auth tStar) =
      fullImplBaseDFShiftedGen sm Δ l qep tStar (fun s => s.trivial Δ) := by
  funext t; rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩) <;> rfl

theorem fullImplBaseDFShiftedDir2Paper_eq_gen
    (sm : SMScheme (KR × KC) (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) (l qep tStar : ℕ) :
    fullImplBaseDFShiftedDir2Paper sm l qep tStar sameHdrScheme (Config.auth tStar) =
      fullImplBaseDFShiftedGen sm 2 l qep tStar (trivB1 tStar) := by
  funext t; rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩) <;> rfl

theorem implEDFShiftedPaper_eq_gen (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δ l qep tStar tStarHk : ℕ) :
    implEDFShiftedPaper l (hooksCKAShifted cka prng fs l tStarHk) Δ qep fs.maxSkip (Config.auth tStar)
        ⟨true, some (l - 1), tStar⟩ =
      implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk (fun s => s.trivial Δ) := by
  funext t; rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩) <;> rfl

theorem implEDFShiftedDir2Paper_eq_gen (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (l qep tStar tStarHk : ℕ) :
    implEDFShiftedDir2Paper l (hooksCKAShifted cka prng fs l tStarHk) qep fs.maxSkip tStar (Config.auth tStar)
        ⟨true, some (l - 1), tStar⟩ =
      implEDFShiftedGen cka prng fs 2 l qep tStar tStarHk (trivB1 tStar) := by
  funext t; rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩) <;> rfl

@[expose] def runLDFShiftedGen (implL : QueryImpl ASpecDF (StateT GSS ProbComp))
    (outL : GSS → Bool) {α : Type} (oa : AdvDFS α) (s : GSS) : ProbComp Bool :=
  ((simulateQ implL oa).run s) >>= fun res => pure (outL res.2)

@[expose] def runRDFShiftedGen (cka : CKAScheme KC Γ CCoins T I) (l : ℕ)
    (implR : QueryImpl ASpecDF (StateT ESS (OracleComp (unifSpec + CKA.spec Γ CCoins T I))))
    (outR : ESS → Bool) {α : Type} (oa : AdvDFS α) (es : ESS) (sc : CKA.GameState Γ T) :
    ProbComp Bool :=
  ((simulateQ (ckaOraclesShifted cka l) ((simulateQ implR oa).run es)).run sc) >>=
    fun res => pure (outR res.1.2)

/-! ### Unified Doomed-State Preservation for Shifted Paper Engines -/

private theorem mem_support_pure_snd {S α : Type} {a b : α} {s s' : S}
    (h : (a, s') ∈ support ((pure b : StateT S ProbComp α).run s)) : s' = s := by
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h; exact h.2

private theorem doomed_recv_accept_or_win_gen {St Msg C : Type}
    {P : GameState St Msg C → Prop} {s s' : GameState St Msg C} {Q : Party}
    {u : Option (RecvResult Msg)} {st' : St} {t' i' : ℕ} {m' : Msg}
    {qepSkip : Prop} [Decidable qepSkip] {triv full : Bool}
    (hAcc : P s → P (s.accept Q st' ⟨Q.other, t', i'⟩))
    (hWin : triv = false → full = true → P s → P { s with win := true })
    (hd : P s)
    (hmem : (u, s') ∈ support ((
      if qepSkip then (pure (some .rejected) : StateT (GameState St Msg C) ProbComp (Option (RecvResult Msg)))
      else if triv then do set (s.accept Q st' ⟨Q.other, t', i'⟩); pure (some (.accepted t' i' (some m')))
      else if full then do set { s with win := true }; pure (some .rejected)
      else pure (some .rejected)).run s)) : P s' := by
  split_ifs at hmem with hq htr hf
  · exact mem_support_pure_snd hmem ▸ hd
  · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hmem
    exact mem_support_pure_snd hmem ▸ hAcc hd
  · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hmem
    exact mem_support_pure_snd hmem ▸ hWin (Bool.eq_false_iff.mpr htr) hf hd
  · exact mem_support_pure_snd hmem ▸ hd

/-- Unified support preservation of `Doomed1 ∨ Doomed2 ∨ Doomed3 ∨ Extra` under
`fullImplBaseDFShiftedGen` (shared by both `Δ = 2 + 1` and `Δ = 2`). -/
theorem doomed123_or_simulateQ_DFShiftedGen
    (sm : SMScheme (KR × KC) (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
    (Δ l qep tStar : ℕ) (hΔ : 1 ≤ Δ) (triv : GSS → Pos → Bool) (Extra : GSS → Prop)
    (hTriv2 : ∀ s pos, Doomed2 tStar s → pos.epoch = tStar → triv s pos = true)
    (hEp : ∀ {s s₁ P bad}, s.win = false → Extra s → s.epMgmt Δ qep P bad = some s₁ → Extra s₁)
    (hRec : ∀ {s P st' r}, Extra s → Extra (s.record Δ P st' r false))
    (hAcc : ∀ {s P st' pos}, Extra s → Extra (s.accept P st' pos))
    (hCorr : ∀ {s P}, s.win = false → Extra s → Extra (afterCorrShifted l s P))
    (hWin : ∀ {s}, Extra s → Extra { s with win := true })
    {α : Type} (oa : AdvDFS α) :
    let P := fun s => Doomed1 (some (l - 1)) tStar s ∨ Doomed2 tStar s ∨
      Doomed3 (some (l - 1)) tStar s ∨ Extra s
    ∀ {s s' : GSS} {a : α},
      P s → (a, s') ∈ support ((simulateQ (fullImplBaseDFShiftedGen sm Δ l qep tStar triv) oa).run s) →
      P s' := by
  intro P
  have hPAcc : ∀ {s} {Q : Party} {st' pos}, P s → P (s.accept Q st' pos) := fun hd => by
    rcases hd with h1 | ⟨hw, ⟨m, hm, htm⟩, htr⟩ | h3 | he
    · exact Or.inl h1
    · refine Or.inr (Or.inl ⟨hw, ⟨m, hm, htm⟩, fun r hr heq => ?_⟩)
      simp only [GameState.accept, GameState.delete, List.mem_filter] at hr ⊢; exact ⟨htr r hr.1 heq, hr.2⟩
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (hAcc he)))
  have hPWin : ∀ {s} {Q : Party} {t' i' : ℕ}, triv s ⟨Q.other, t', i'⟩ = false →
      (Config.auth (Msg := M) tStar).injectFull t' = true → P s → P { s with win := true } :=
    fun htr hfull hd => by
      simp only [Config.auth, beq_iff_eq] at hfull
      rcases hd with h1 | h2 | h3 | he
      · exact Or.inl h1
      · exact False.elim (by rw [hTriv2 _ _ h2 hfull] at htr; cases htr)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (hWin he)))
  have hStep : ∀ (t : (ASpecDF).Domain) {s s' u},
      P s → (u, s') ∈ support (((fullImplBaseDFShiftedGen sm Δ l qep tStar triv) t).run s) → P s' := by
    intro t s s' u hd hmem
    have hps : ∀ {b}, (u, s') ∈ support ((pure b : StateT _ ProbComp _).run s) → P s' :=
      fun h => mem_support_pure_snd h ▸ hd
    simp only [fullImplBaseDFShiftedGen, QueryImpl.add_apply] at hmem
    rcases t with n | (((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | Q) | ⟨Q, c, c'⟩)
    · simp only [QueryImpl.liftTarget] at hmem; exact (mem_support_liftProb hmem).2 ▸ hd
    · dsimp only [transmitImpl] at hmem; rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem with hw
      · exact hps hmem
      · rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
        rcases hmem with ⟨⟨⟨coins, bad⟩, s₀⟩, h₀, hmem⟩
        rw [(mem_support_liftProb h₀).2] at hmem; dsimp only at hmem
        cases hep : s.epMgmt Δ qep Q bad with
        | none => rw [hep] at hmem; exact hps hmem
        | some s₁ =>
          simp only [hep, StateT.run_bind, StateT.run_set, pure_bind] at hmem
          rw [mem_support_pure_snd hmem]
          have hP1 : P s₁ := by
            have hwf := Bool.eq_false_iff.mpr hw
            have hep0 := hep
            unfold GameState.epMgmt at hep
            split_ifs at hep
            · injection hep with hep; subst hep
              rcases hd with h1 | ⟨hw2, ⟨m', hm', htm⟩, htr⟩ | h3 | he
              · exact Or.inl (doomed1_of_leaks_sub h1 fun x hx => by simp [GameState.leak, List.mem_cons, hx])
              · exact Or.inr (Or.inl ⟨hw2, ⟨maxOpt s.tL (s.epoch Q + 1), rfl, le_trans htm (le_maxOpt_left hm' _)⟩, htr⟩)
              · exact Or.inr (Or.inr (Or.inl h3))
              · exact Or.inr (Or.inr (Or.inr (hEp hwf he hep0)))
            · injection hep with hep; subst hep
              rcases hd with h1 | h2 | h3 | he
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inl h3))
              · exact Or.inr (Or.inr (Or.inr (hEp hwf he hep0)))
            · injection hep with hep; subst hep; exact hd
          rcases hP1 with h1 | ⟨hw2, ⟨m', hm', htm⟩, htr⟩ | h3 | he
          · exact Or.inl h1
          · refine Or.inr (Or.inl ⟨hw2, ⟨m', hm', htm⟩, fun r' hr' heq => ?_⟩)
            simp only [GameState.record, List.mem_cons] at hr' ⊢
            rcases hr' with rfl | hr'
            · have hsafe : s₁.safeCh Δ Q = false := by
                dsimp only at heq
                simp only [GameState.safeCh, healedBy, hm', decide_eq_false_iff_not]; omega
              simp [hsafe]
            · have hmem' := htr r' hr' heq; split_ifs <;> simp [hmem']
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr (hRec he)))
    · dsimp only [challImpl, Config.auth] at hmem; rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      by_cases hw : s.win = true
      · simp only [hw, ↓reduceIte] at hmem; exact hps hmem
      · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hmem
        rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
        rcases hmem with ⟨⟨⟨coins, bad⟩, s₀⟩, h₀, hmem⟩
        rw [(mem_support_liftProb h₀).2] at hmem; dsimp only at hmem
        cases hep : s.epMgmt Δ qep Q bad <;>
          simp only [hep, Bool.not_false, Bool.or_true, ↓reduceIte] at hmem <;> exact hps hmem
    · dsimp only [deliverImpl, Config.auth] at hmem; rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem with hw
      · exact hps hmem
      · cases hin : s.inTransit Q.other c with
        | none => rw [hin] at hmem; exact hps hmem
        | some r =>
          rw [hin] at hmem
          cases hrcv : sm.receive (s.st Q) c with
          | none => simp only [hrcv, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hmem; exact hps hmem
          | some res =>
            rcases res with ⟨st', t', i', m'⟩
            simp only [hrcv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind] at hmem
            exact mem_support_pure_snd hmem ▸ hPAcc hd
    · dsimp only [injectImplGen] at hmem; rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem with hcond
      · exact hps hmem
      · cases hrcv : sm.receive (s.st Q) c with
        | none => rw [hrcv] at hmem; exact hps hmem
        | some res =>
          rcases res with ⟨st', t', i', m'⟩; rw [hrcv] at hmem; dsimp only at hmem
          exact doomed_recv_accept_or_win_gen hPAcc hPWin hd hmem
    · dsimp only [corrImplShiftedPaper] at hmem; rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem with hcond
      · exact hps hmem
      · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hmem
        have hwf : s.win = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hcond; exact hcond.1
        rw [mem_support_pure_snd hmem]
        rcases hd with h1 | ⟨hw2, ⟨m', hm', htm⟩, htr⟩ | h3 | he
        · exact Or.inl (doomed1_of_leaks_sub h1 fun x hx => by simp [afterCorrShifted, GameState.leak, List.mem_cons, hx])
        · refine Or.inr (Or.inl ⟨hw2, ⟨_, rfl, le_trans htm (le_maxOpt_left hm' _)⟩, fun r hr heq => ?_⟩)
          simp only [afterCorrShifted, GameState.leak, List.mem_append] at hr ⊢; exact Or.inr (htr r hr heq)
        · exact Or.inr (Or.inr (Or.inl (doomed3_of_corrs_sub h3 fun x hx => by simp [afterCorrShifted, List.mem_cons, hx])))
        · exact Or.inr (Or.inr (Or.inr (hCorr hwf he)))
    · dsimp only [deliverForgeBaseImplGen] at hmem; rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
      split_ifs at hmem with hw
      · exact hps hmem
      · cases hin : s.inTransit Q.other c with
        | none => rw [hin] at hmem; exact hps hmem
        | some r =>
          rw [hin] at hmem; dsimp only at hmem
          split_ifs at hmem with hguard
          · exact hps hmem
          · cases hrcv : sm.receive (s.st Q) c' with
            | none => rw [hrcv] at hmem; exact hps hmem
            | some res =>
              rcases res with ⟨st', t', i', m'⟩; rw [hrcv] at hmem; dsimp only at hmem
              exact doomed_recv_accept_or_win_gen hPAcc hPWin hd hmem
  induction oa using OracleComp.inductionOn with
  | pure a => intro s s' a' hd hmem; rw [simulateQ_pure] at hmem; exact mem_support_pure_snd hmem ▸ hd
  | query_bind t k ih =>
    intro s s' a' hd hmem
    rw [simulateQ_query_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
    rcases hmem with ⟨⟨u, s₁⟩, h₁, h₂⟩; exact ih u (hStep t hd h₁) h₂

omit [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K] in
private theorem no_trans_at_tStar_of_epoch_lt {tStar : ℕ} {g0 : GSOpt}
    (htrans : ∀ r' ∈ g0.trans, r'.pos.sender.sendsIn r'.pos.epoch = true ∧
      r'.pos.epoch ≤ g0.epoch r'.pos.sender)
    (hlt : g0.epoch (Party.senderOf tStar) < tStar)
    {r' : Record M (Header T × E)} (hr' : r' ∈ g0.trans) (hrt : r'.pos.epoch = tStar) : False := by
  obtain ⟨hsnd_s, hle⟩ := htrans r' hr'
  have hsnd : r'.pos.sender = Party.senderOf tStar :=
    AuthL9.eq_senderOf_of_sendsIn (by rw [← hrt]; exact hsnd_s)
  rw [hrt, hsnd] at hle; omega

omit [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K] in
private theorem doomed12_of_leakDoom_epMgmt_core {Δ l tStar : ℕ} (hΔ : 1 ≤ Δ)
    {s₁ g0 : GSOpt} {sc : CKA.GameState Γ T} {P : Party}
    (hwin1 : s₁.win = false) (htr1 : s₁.trans = g0.trans)
    (htL1 : s₁.tL = none → s₁.leaks = [])
    (htL2 : ∀ m', s₁.tL = some m' → m' ∈ s₁.leaks ∧ ∀ x ∈ s₁.leaks, x ≤ m')
    (htrans : ∀ r' ∈ g0.trans, r'.pos.sender.sendsIn r'.pos.epoch = true ∧
      r'.pos.epoch ≤ g0.epoch r'.pos.sender)
    (hld : (Policy.mk true (some (l - 1)) tStar).leakDoom g0 s₁ = true)
    (st' : PartyState Γ T Sig SS RS) (m : M) (c : Header T × E) (isChall : Bool) :
    let sOut := (AuthL9.realGS sc s₁).record Δ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ isChall
    Doomed1 (some (l - 1)) tStar sOut ∨ Doomed2 tStar sOut := by
  unfold Policy.leakDoom at hld; rw [Bool.or_eq_true] at hld
  rcases hld with h1 | h2
  · left; simpa [AuthL9.Doomed1, GameState.record, AuthL9.realGS] using h1
  · right
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h2
    rcases h2 with ⟨⟨x, hx, htle⟩, hlt⟩
    cases hstL : s₁.tL with
    | none => rw [htL1 hstL] at hx; nomatch hx
    | some m' =>
      have hxm : x ≤ m' := (htL2 m' hstL).2 x hx
      refine ⟨by simp [GameState.record, AuthL9.realGS, hwin1],
        ⟨m', by simp [GameState.record, AuthL9.realGS, hstL], le_trans htle hxm⟩,
        fun r' hr' hrt => ?_⟩
      simp only [GameState.record, List.mem_cons] at hr'
      rcases hr' with rfl | hr'
      · have hsafe : (AuthL9.realGS sc s₁).safeCh Δ P = false := by
          dsimp only at hrt
          simp only [GameState.safeCh, AuthL9.realGS, hstL, healedBy, decide_eq_false_iff_not]; omega
        simp [GameState.record, hsafe]
      · exact False.elim (no_trans_at_tStar_of_epoch_lt htrans hlt (by simpa [AuthL9.realGS, htr1] using hr') hrt)

omit [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K] in
private theorem doomed123_of_corr_doom_core {l tStar : ℕ} {s : GSS} {g0 : GSOpt} {sc : CKA.GameState Γ T}
    (hs_eq : s = AuthL9.realGS sc g0) (hwin : g0.win = false)
    (htL_none : g0.tL = none → g0.leaks = [])
    (htL_some : ∀ m₀, g0.tL = some m₀ → m₀ ∈ g0.leaks ∧ ∀ x ∈ g0.leaks, x ≤ m₀)
    (htrans : ∀ r' ∈ g0.trans, r'.pos.sender.sendsIn r'.pos.epoch = true ∧
      r'.pos.epoch ≤ g0.epoch r'.pos.sender)
    {P : Party}
    (hd : ((Policy.mk true (some (l - 1)) tStar).leakDoom g0 (afterCorrShifted l g0 P) ||
      (Policy.mk true (some (l - 1)) tStar).corrDoom g0 P) = true) :
    Doomed1 (some (l - 1)) tStar (afterCorrShifted l s P) ∨
      Doomed2 tStar (afterCorrShifted l s P) ∨
      Doomed3 (some (l - 1)) tStar (afterCorrShifted l s P) := by
  rw [Bool.or_eq_true] at hd
  rcases hd with hld | hcd
  · unfold Policy.leakDoom at hld; rw [Bool.or_eq_true] at hld
    rcases hld with h1 | h2
    · left; rw [hs_eq]
      simpa [AuthL9.Doomed1, afterCorrShifted, GameState.leak, AuthL9.realGS] using h1
    · right; left
      simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h2
      rcases h2 with ⟨⟨x, hx, htle⟩, hlt⟩; rw [hs_eq]
      let e_leak := if max (g0.epoch .A) (g0.epoch .B) = l ∧ g0.epoch P + 1 ≤ l
        then l - 1 else max (g0.epoch .A) (g0.epoch .B)
      have hm' : tStar ≤ maxOpt g0.tL e_leak := by
        simp only [afterCorrShifted, GameState.leak, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact htle
        · cases hstL : g0.tL with
          | none => rw [htL_none hstL] at hx; nomatch hx
          | some m₀ => have hle := (htL_some m₀ hstL).2 x hx; simp only [maxOpt]; omega
      exact ⟨by simp [afterCorrShifted, GameState.leak, AuthL9.realGS, hwin],
        ⟨maxOpt g0.tL e_leak, by simp [afterCorrShifted, GameState.leak, AuthL9.realGS, e_leak], hm'⟩,
        fun r' hr' hrt => False.elim
          (no_trans_at_tStar_of_epoch_lt htrans hlt (by simpa [afterCorrShifted, GameState.leak, AuthL9.realGS] using hr') hrt)⟩
  · right; right; rw [hs_eq]; unfold AuthL9.Doomed3
    simp only [afterCorrShifted, GameState.leak, AuthL9.realGS, List.any_cons, Bool.or_eq_true]
    left; simpa [Policy.corrDoom] using hcd

private def Doomed4ShiftedStrong {St Msg C : Type} (l tStar : ℕ) (s : GameState St Msg C) : Prop :=
  1 ≤ l ∧ l < tStar ∧ l - 1 ∉ s.leaks ∧
    l ≤ min (s.epoch .A) (s.epoch .B) ∧ l < max (s.epoch .A) (s.epoch .B)

private abbrev DoomedAuthShiftedK4Free {St Msg C : Type} (l tStar : ℕ) (s : GameState St Msg C) : Prop :=
  Doomed1 (some (l - 1)) tStar s ∨ Doomed2 tStar s ∨
    Doomed3 (some (l - 1)) tStar s ∨ Doomed4ShiftedStrong l tStar s

private theorem evalDist_runLDFShiftedPaper_true_eq_zero_of_doomed
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l tStar : ℕ)
    {α : Type} (oa : AdvDFS α) (s : GSS) (hdoom : DoomedAuthShiftedK4Free l tStar s) :
    𝒟[runLDFShiftedGen
        (fullImplBaseDFShiftedGen (scheme cka prng fs lam) (2 + 1) l qep tStar (fun s => s.trivial (2 + 1)))
        (fun s => s.win && authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar s) oa s] {true} = 0 := by
  apply AuthL9.evalDist_true_eq_zero_of_support
  rintro ⟨a, s'⟩ hmem
  refine doomedAuthShifted_not_win (2 + 1) l tStar s'
    ((doomed123_or_simulateQ_DFShiftedGen (scheme cka prng fs lam) (2 + 1) l qep tStar (by omega)
      (fun s => s.trivial (2 + 1)) (Doomed4ShiftedStrong l tStar)
      (fun _ _ h2 h => doomed2_trivial_tStar (by omega) h2 _ h)
      (fun {s s₁ Q bad} _ ⟨hl1, hlt, hnl, hmin, hmax⟩ hep => by
        unfold GameState.epMgmt at hep
        have hA := update_epoch_ge s.epoch Q .A (s.epoch Q + 1) (by omega)
        have hB := update_epoch_ge s.epoch Q .B (s.epoch Q + 1) (by omega)
        split_ifs at hep <;> (injection hep with hep; subst hep)
        · refine ⟨hl1, hlt, ?_, by dsimp only [GameState.leak]; omega, by dsimp only [GameState.leak]; omega⟩
          simp only [GameState.leak, List.mem_cons, not_or]
          have hQ : l ≤ s.epoch Q := by cases Q <;> omega
          have := le_maxOpt_right s.tL (s.epoch Q + 1); exact ⟨by omega, hnl⟩
        · exact ⟨hl1, hlt, hnl, by dsimp only; omega, by dsimp only; omega⟩
        · exact ⟨hl1, hlt, hnl, hmin, hmax⟩)
      (fun he => he)
      (fun {s Q _ pos} ⟨hl1, hlt, hnl, hmin, hmax⟩ => by
        have hA := update_epoch_ge s.epoch Q .A (max (s.epoch Q) pos.epoch) (Nat.le_max_left _ _)
        have hB := update_epoch_ge s.epoch Q .B (max (s.epoch Q) pos.epoch) (Nat.le_max_left _ _)
        exact ⟨hl1, hlt, hnl, by dsimp only [GameState.accept, GameState.delete]; omega,
          by dsimp only [GameState.accept, GameState.delete]; omega⟩)
      (fun {s Q} _ ⟨hl1, hlt, hnl, hmin, hmax⟩ => by
        rw [afterCorrShifted_eq_afterCorr_of_not l s Q (by omega)]
        refine ⟨hl1, hlt, fun hm => ?_, hmin, hmax⟩
        simp only [GameState.afterCorr, GameState.leak, List.mem_cons] at hm
        rcases hm with heq | hm
        · have := AuthL9.le_maxOpt_right s.tL (max (s.epoch .A) (s.epoch .B)); omega
        · exact hnl hm)
      (fun he => he) oa hdoom hmem).imp_right
      (Or.imp_right (Or.imp_right fun ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨h1, h2, h3, by omega, by omega, fun _ => by omega⟩)))

/-! ### Shared Generic Step Engine (used by both `Δ = 2 + 1` and `Δ = 2`) -/

abbrev runLShifted (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δ l qep tStar : ℕ)
    (triv : ∀ {St}, GameState St M (Header T × E) → Pos → Bool) (outL : GSS → Bool) {α : Type} :=
  runLDFShiftedGen (fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar triv) outL (α := α)

abbrev runRShifted (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δ l qep tStar tStarHk : ℕ)
    (triv : ∀ {St}, GameState St M (Header T × E) → Pos → Bool) (outR : ESS → Bool) {α : Type} :=
  runRDFShiftedGen cka l (implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk triv) outR (α := α)

/-- Bundled invariant and step obligations for `runLDFShiftedGen_le_runRDFShiftedGen`. -/
structure ShiftedStepSpec {α : Type}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (Δ l qep tStar tStarHk tStarSync : ℕ)
    (triv : ∀ {St}, GameState St M (Header T × E) → Pos → Bool)
    (outL : GSS → Bool) (outR : ESS → Bool)
    (Sync : GSS → ESS → CKA.GameState Γ T → Prop) : Prop where
  toBase : ∀ {s es sc}, Sync s es sc → Sync9Shifted cka l tStarSync s es sc
  pureOut : ∀ {s es sc}, Sync s es sc → outL s = true → outR es = true
  trivEq : ∀ {s es sc}, Sync s es sc → ∀ pos, triv s pos = triv es.g pos
  trivNew : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (i' : ℕ),
    es.g.safeInj Δ = true → triv es.g ⟨P.other, es.g.epoch P + 1, i'⟩ = false
  win : ∀ {s es sc}, Sync s es sc →
    Sync { s with win := true } { es with g := { es.g with win := true } } sc
  accSame : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (vR' : ℕ → Option RS) (pos : Pos),
    pos.epoch ≤ es.g.epoch P →
    Sync (s.accept P { s.st P with vR := vR' } pos)
      { es with g := es.g.accept P { es.g.st P with vR := vR' } pos } sc
  accNew : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (σ' : Sig) (vR' : ℕ → Option RS)
    (pos : Pos), pos.epoch = es.g.epoch P + 1 → es.g.epoch P + 1 = es.g.epoch P.other →
    P.sendsIn pos.epoch = false → ∀ (T_t : T),
    (∀ rs, cka.AgreesFrom (cka.receive (s.st P).γ T_t).1 (s.st P.other).γ rs) →
    let γ_r' := (cka.receive (s.st P).γ T_t).1
    let γ_v' : Option Γ := if AuthL9.isLocal (some (l - 1)) 1 pos.epoch then some γ_r' else none
    let h' : CKAStateShifted Γ T I :=
      if pos.epoch + 1 ≤ l then { es.h with γPre := Function.update es.h.γPre P (some γ_r') } else es.h
    let sc' : CKA.GameState Γ T :=
      if AuthL9.isLocal (some (l - 1)) 1 (es.g.epoch P) then sc else sc.afterReceive P γ_r'
    Sync (s.accept P { s.st P with tcur := pos.epoch, γ := γ_r', root := σ', vR := vR' } pos)
      { es with g := es.g.accept P { es.g.st P with tcur := pos.epoch, γ := γ_v', root := σ', vR := vR' } pos, h := h' } sc'
  trRun : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (m : M), es.g.win = false →
    ((transmitImpl (scheme cka prng fs lam) Δ qep (P, m, none)).run s) =
      ($ᵗ CCoins >>= fun coins =>
        match es.g.epMgmt Δ qep P false with
        | none => pure (none, s)
        | some s₁ =>
          let out := send cka prng fs (s.st P) m coins
          pure (some out.2,
            (AuthL9.realGS sc s₁).record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false))
  hΔ : 1 ≤ Δ
  doom123 : ∀ (oa' : AdvDFS α) s',
    (Doomed1 (some (l - 1)) tStar s' ∨ Doomed2 tStar s' ∨ Doomed3 (some (l - 1)) tStar s') →
    𝒟[runLShifted cka prng fs lam Δ l qep tStar triv outL oa' s'] {true} = 0
  sendSame : ∀ {s es sc}, Sync s es sc → ∀ (P : Party),
    P.sendsIn (es.g.epoch P + 1) = false → ∀ (vS' : Option SS) (m : M) (e : E),
    let rec_P : Record M (Header T × E) := ⟨⟨P, es.g.epoch P, es.g.idx P + 1⟩, m, ((es.g.epoch P, (es.g.st P).curCkaMsg), e)⟩
    Sync (s.record Δ P { s.st P with vS := vS' } rec_P false)
      { es with g := es.g.record Δ P { es.g.st P with vS := vS' } rec_P false } sc
  sendNew : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (s₁),
    P.sendsIn (es.g.epoch P + 1) = true → es.g.epMgmt Δ qep P false = some s₁ →
    ∀ (coins : CCoins) (m : M),
    let t := es.g.epoch P + 1
    let c_cka := cka.send (s.st P).γ coins
    let p := prng.up (es.g.st P).root c_cka.2.2
    let out_fs := fs.send (fs.initSender p.2) (t, some c_cka.2.1) m
    let γv' : Option Γ := if AuthL9.isLocal (some (l - 1)) 1 t then some c_cka.1 else none
    let rec_P : Record M (Header T × E) := ⟨⟨P, t, 1⟩, m, ((t, some c_cka.2.1), out_fs.2)⟩
    let h' : CKAStateShifted Γ T I :=
      { base := { cache := Function.update es.h.base.cache t (some (c_cka.2.1, c_cka.2.2)) }
        γPre := if t + 1 ≤ l then Function.update es.h.γPre P (some c_cka.1) else es.h.γPre }
    let sc' : CKA.GameState Γ T :=
      if AuthL9.isLocal (some (l - 1)) 1 (es.g.epoch P) then sc else sc.afterSend P c_cka.1 c_cka.2.1
    Sync ((AuthL9.realGS sc s₁).record Δ P { s.st P with tcur := t, γ := c_cka.1, curCkaMsg := some c_cka.2.1, root := p.1, vS := some out_fs.1 } rec_P false)
      { es with g := s₁.record Δ P { es.g.st P with tcur := t, γ := γv', curCkaMsg := some c_cka.2.1, root := p.1, vS := some out_fs.1 } rec_P false, h := h' } sc'
  corrSync : ∀ {s es sc}, Sync s es sc → ∀ P : Party,
    Sync (afterCorrShifted l s P) { es with g := afterCorrShifted l es.g P } sc
  corrNonLoc : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (oa' : AdvDFS α),
    es.g.win = false →
    (Policy.mk true (some (l - 1)) tStar).leakDoom es.g (afterCorrShifted l es.g P) = false →
    (Policy.mk true (some (l - 1)) tStar).corrDoom es.g P = false →
    AuthL9.isLocal (some (l - 1)) 1 (es.g.epoch P) = false →
    es.g.epoch P + 1 ≤ l ∨
      𝒟[runLShifted cka prng fs lam Δ l qep tStar triv outL oa' (afterCorrShifted l s P)] {true} = 0
  injDishonest : ∀ {s es sc}, Sync s es sc → ∀ (P : Party) (c : Header T × E) (Tn : T)
    (k : Option (RecvResult M) → AdvDFS α),
    es.g.win = false → es.g.safeInj Δ = true →
    P.sendsIn c.1.1 = false → c.1.1 = es.g.epoch P + 1 → c.1.2 = some Tn →
    (∀ Tc Ik, es.h.base.cache c.1.1 = some (Tc, Ik) → Tc ≠ Tn) →
    (∀ i', triv es.g ⟨P.other, c.1.1, i'⟩ = false) →
    (∀ u {s' es' sc'}, Sync s' es' sc' →
      𝒟[runLShifted cka prng fs lam Δ l qep tStar triv outL (k u) s'] {true} ≤
        𝒟[runRShifted cka prng fs Δ l qep tStar tStarHk triv outR (k u) es' sc'] {true}) →
    𝒟[((match receive cka prng fs (s.st P) c with
        | none => pure (some .rejected, s)
        | some (st', t', i', m') =>
          if qep + 1 < t' then pure (some .rejected, s)
          else if triv s ⟨P.other, t', i'⟩ then pure (some (.accepted t' i' (some m')), s.accept P st' ⟨P.other, t', i'⟩)
          else if (t' == tStar) then pure (some .rejected, { s with win := true })
          else pure (some .rejected, s)) : ProbComp _) >>= fun res =>
        runLShifted cka prng fs lam Δ l qep tStar triv outL (k res.1) res.2] {true} ≤
    𝒟[(((simulateQ (ckaOraclesShifted cka l)
          ((show EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAStateShifted Γ T I) (Option (RecvResult M)) from do
            match ← liftH (vRecv (hooksCKAShifted cka prng fs l tStarHk) es.g P (es.g.st P) c none) with
            | none => abortE; return none
            | some none => return some .rejected
            | some (some (st', t', i', m')) =>
              if qep + 1 < t' then return some .rejected
              else if triv es.g ⟨P.other, t', i'⟩ then
                match ← commitE (hooksCKAShifted cka prng fs l tStarHk) es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ with
                | none => return none
                | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
              else if (t' == tStar) then do modify fun es => { es with g := { es.g with win := true } }; return some .rejected
              else return some .rejected).run es)).run sc) >>= fun res =>
        runRShifted cka prng fs Δ l qep tStar tStarHk triv outR (k res.1.1) res.1.2 res.2)] {true}

private theorem step_recv_tail_shiftedGen {α : Type}
    {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
    {fs : FSAEADScheme K SS RS (Header T) M E} {lam : I}
    {Δ l qep tStar tStarHk tStarSync : ℕ} {triv outL outR Sync}
    (ctx : ShiftedStepSpec (α := α) cka prng fs lam Δ l qep tStar tStarHk tStarSync triv outL outR Sync)
    {P : Party} {stL' : PartyState Γ T Sig SS RS} {stR' : VP (Option Γ) T Sig SS RS}
    {t' i' : ℕ} {m' : M} {skip : Prop} [Decidable skip] {k : Option (RecvResult M) → AdvDFS α}
    {s es sc} (hs : Sync s es sc)
    (kCom : Option GSOpt →
      EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAStateShifted Γ T I) (Option (RecvResult M)))
    (hkCom : ∀ s₁, kCom (some s₁) = (do modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))))
    (ih : ∀ u {s' es' sc'}, Sync s' es' sc' →
      𝒟[runLShifted cka prng fs lam Δ l qep tStar triv outL (k u) s'] {true} ≤
        𝒟[runRShifted cka prng fs Δ l qep tStar tStarHk triv outR (k u) es' sc'] {true})
    (hAcc : ¬skip → triv es.g ⟨P.other, t', i'⟩ = true →
      ∃ s₁ es' sc',
        ((simulateQ (ckaOraclesShifted cka l)
          ((commitE (hooksCKAShifted cka prng fs l tStarHk) es.g P (es.g.st P) stR' ⟨P.other, t', i'⟩).run es)).run sc) =
          pure ((some s₁, es'), sc') ∧
        Sync (s.accept P stL' ⟨P.other, t', i'⟩) { es' with g := s₁ } sc') :
    𝒟[((if skip then (pure (some .rejected) : StateT _ ProbComp _)
        else if triv s ⟨P.other, t', i'⟩ then do
          set (s.accept P stL' ⟨P.other, t', i'⟩); return some (.accepted t' i' (some m'))
        else do
          if (t' == tStar) then set { s with win := true }
          return some .rejected).run s) >>= fun res =>
        runLShifted cka prng fs lam Δ l qep tStar triv outL (k res.1) res.2] {true} ≤
      𝒟[(((simulateQ (ckaOraclesShifted cka l)
          ((if skip then (pure (some .rejected) : EM _ _ _ _ _ _ _ _ _ _)
            else if triv es.g ⟨P.other, t', i'⟩ then
              commitE (hooksCKAShifted cka prng fs l tStarHk) es.g P (es.g.st P) stR' ⟨P.other, t', i'⟩ >>= kCom
            else do
              if (t' == tStar) then modify fun es => { es with g := { es.g with win := true } }
              return some .rejected).run es)).run sc) >>= fun res =>
        runRShifted cka prng fs Δ l qep tStar tStarHk triv outR (k res.1.1) res.1.2 res.2)] {true} := by
  by_cases hq : skip
  · simp [hq, ih (some .rejected) hs]
  · simp only [hq, ↓reduceIte, ctx.trivEq hs]
    by_cases htriv : triv es.g ⟨P.other, t', i'⟩ = true
    · obtain ⟨s₁, es', sc', hcom, hsync⟩ := hAcc hq htriv
      simp only [htriv, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind,
        StateT.run_pure, simulateQ_bind, hcom, hkCom, StateT.run_modify, simulateQ_pure]
      exact ih _ hsync
    · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
      by_cases hfull : (t' == tStar) = true
      · simp only [hfull, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure]
        exact ih (some .rejected) (ctx.win hs)
      · simp [hfull, ih (some .rejected) hs]

private theorem inTransit_hdr_facts {cka : CKAScheme KC Γ CCoins T I} {l tStarSync : ℕ}
    {s : GSS} {es : ESS} {sc : CKA.GameState Γ T} {P : Party} {c c' : Header T × E}
    {r : Record M (Header T × E)} (hsb : Sync9Shifted cka l tStarSync s es sc)
    (hin : es.g.inTransit P.other c = some r) (hhdr : c'.1 = c.1) :
    r ∈ es.g.trans ∧ r.pos.sender = P.other ∧ r.ct = c ∧ r.pos.epoch = c'.1.1 ∧
      P.sendsIn c'.1.1 = false ∧ c'.1.1 ≤ es.g.epoch P.other ∧ c'.1.1 ≤ es.g.epoch P + 1 := by
  obtain ⟨hmem, hsnd, hct⟩ := AuthL9.mem_trans_of_inTransit hin
  obtain ⟨ht_ep, hsnd_sends, hle_snd, _⟩ := hsb.baseSync.trans_inv r hmem
  dsimp only at ht_ep hsnd_sends hle_snd
  have hpos_c : r.pos.epoch = c'.1.1 := by rw [hhdr, ← hct, ht_ep]
  have hnsend : P.sendsIn c'.1.1 = false := by
    have h1 : P.other.sendsIn c'.1.1 = true := by rw [← hpos_c, ← hsnd]; exact hsnd_sends
    rw [AuthL9.sendsIn_other, Bool.not_eq_true'] at h1; exact h1
  have hle_other : c'.1.1 ≤ es.g.epoch P.other := by rw [← hpos_c, ← hsnd]; exact hle_snd
  have hle_P1 : c'.1.1 ≤ es.g.epoch P + 1 := by
    have hle2 := hsb.baseSync.epoch_le P.other; dsimp only at hle2; rw [Party.other_other] at hle2; omega
  exact ⟨hmem, hsnd, hct, hpos_c, hnsend, hle_other, hle_P1⟩

private theorem inTransit_new_honest_step {cka : CKAScheme KC Γ CCoins T I} {l tStarSync : ℕ}
    {s : GSS} {es : ESS} {sc : CKA.GameState Γ T} {P : Party} {c c' : Header T × E}
    {r : Record M (Header T × E)} (hsb : Sync9Shifted cka l tStarSync s es sc)
    (hin : es.g.inTransit P.other c = some r) (hhdr : c'.1 = c.1)
    (hstep : c'.1.1 = es.g.epoch P + 1) :
    ∃ T_t I_t, es.g.epoch P + 1 = es.g.epoch P.other ∧ c'.1.2 = some T_t ∧
      es.h.base.cache c'.1.1 = some (T_t, I_t) ∧
      (es.g.epoch P.other ≤ l - 1 + 2 + 1 → sc.lastMsg = some T_t) ∧
      (cka.receive (s.st P).γ T_t).2 = I_t ∧
      (∀ rs, cka.AgreesFrom (cka.receive (s.st P).γ T_t).1 (s.st P.other).γ rs) := by
  obtain ⟨hmem, hsnd, hct, _, _, hle_other, _⟩ := inTransit_hdr_facts hsb hin hhdr
  have hTcur := (hsb.baseSync.trans_inv r hmem).2.2.2; dsimp only at hTcur
  have heq_other := hsb.baseSync.epoch_eq_of_deliver_step hmem hsnd (by rw [hct, ← hhdr]; exact hstep)
  obtain ⟨T_t, I_t, hcache, hT_other, hlast, hI, hagr⟩ := hsb.baseSync.cka_step P heq_other
  dsimp only at heq_other hcache hT_other hlast hI hagr
  exact ⟨T_t, I_t, heq_other, by rw [hhdr, ← hct, hTcur (by rw [hsnd]; omega), hsnd, hT_other],
    by rwa [hstep, heq_other], hlast (l - 1) rfl, hI, hagr⟩

theorem runLDFShiftedGen_le_runRDFShiftedGen {α : Type}
    {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
    {fs : FSAEADScheme K SS RS (Header T) M E} {lam : I}
    {Δ l qep tStar tStarHk tStarSync : ℕ} {triv outL outR Sync}
    (ctx : ShiftedStepSpec (α := α) cka prng fs lam Δ l qep tStar tStarHk tStarSync triv outL outR Sync)
    {oa : AdvDFS α} (hnbc : AuthL9DFDir2.NoBadCoinsDF oa) {s es sc} (hs : Sync s es sc) :
    𝒟[runLShifted cka prng fs lam Δ l qep tStar triv outL oa s] {true} ≤
      𝒟[runRShifted cka prng fs Δ l qep tStar tStarHk triv outR oa es sc] {true} := by
  let implL := fullImplBaseDFShiftedGen (scheme cka prng fs lam) Δ l qep tStar triv
  let implR := implEDFShiftedGen cka prng fs Δ l qep tStar tStarHk triv
  let runL := fun {β} => runLDFShiftedGen implL outL (α := β)
  let runR := fun {β} => runRDFShiftedGen cka l implR outR (α := β)
  change 𝒟[runL oa s] {true} ≤ 𝒟[runR oa es sc] {true}
  have hvSend_eq : vSend (hooksCKAShifted cka prng fs l tStarHk) = vSend (hooksCKAShifted cka prng fs l tStarSync) := rfl
  have hcommitE_eq : commitE (hooksCKAShifted cka prng fs l tStarHk) = commitE (hooksCKAShifted cka prng fs l tStarSync) := rfl
  have hsm_rcv : (scheme cka prng fs lam).receive = receive cka prng fs := rfl
  induction hnbc generalizing s es sc with
  | pure a =>
    simp only [runL, runR, runLDFShiftedGen, runRDFShiftedGen, simulateQ_pure, StateT.run_pure,
      pure_bind, evalDist_pure, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
    cases ho : outL s <;> simp [ctx.pureOut hs, ho]
  | query_bind t k hno_bad _ ih =>
    have hqL : runL (query (spec := ASpecDF) t >>= k) s = ((implL t).run s >>= fun res => runL (k res.1) res.2) := by
      simp [runL, runLDFShiftedGen, StateT.run_bind]
    have hqR : runR (query (spec := ASpecDF) t >>= k) es sc =
        (((simulateQ (ckaOraclesShifted cka l) ((implR t).run es)).run sc) >>=
          fun res => runR (k res.1.1) res.1.2 res.2) := by
      simp [runR, runRDFShiftedGen, StateT.run_bind]
    rw [hqL, hqR]
    have hsb := ctx.toBase hs
    have habort : es.abort = false := hsb.baseSync.no_abort
    have hwin : s.win = es.g.win := by rw [hsb.baseSync.s_eq]; rfl
    rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · dsimp only [implL, implR, fullImplBaseDFShiftedGen, implEDFShiftedGen]
      simp only [QueryImpl.add_apply, coinsE, ckaOraclesShifted, StateT.run_lift, simulateQ_bind,
        AuthL9.simulateQ_query_eq, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
      rw [AuthL9.liftTarget_ofLift_unifSpec_run, AuthL9.liftTarget_ofLift_unifSpec_run]
      simp only [bind_assoc, pure_bind]
      exact OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun u _ => ih u hs
    · have hr : r = none := hno_bad P m r rfl; subst hr
      dsimp only [implL, implR, fullImplBaseDFShiftedGen, implEDFShiftedGen, QueryImpl.add_apply]
      by_cases hw : es.g.win = true
      · dsimp only [transmitImpl, transmitE]; simp [habort, hw, hwin, ih none hs]
      · have hw_f := Bool.eq_false_iff.mpr hw
        rw [ctx.trRun hs P m hw_f]; dsimp only [transmitE]
        simp only [habort, hw_f, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_get, pure_bind, bind_assoc, Option.isSome_none]
        cases hep : es.g.epMgmt Δ qep P false with
        | none =>
          simp only [pure_bind, StateT.run_pure, simulateQ_pure, OracleComp.evalDist_bind_const]
          exact ih none hs
        | some s₁ =>
          have hs₁_st : s₁.st = es.g.st := by
            unfold GameState.epMgmt at hep
            split_ifs at hep <;> (injection hep with hep; subst hep; simp [GameState.leak])
          dsimp only
          by_cases hld : (Policy.mk true (some (l - 1)) tStar).leakDoom es.g s₁ = true
          · simp only [hld, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify, pure_bind,
              StateT.run_pure, simulateQ_pure]
            have hL0 : 𝒟[$ᵗ CCoins >>= fun coins =>
                runL (k (some (send cka prng fs (s.st P) m coins).2))
                  ((AuthL9.realGS sc s₁).record Δ P (send cka prng fs (s.st P) m coins).1
                    ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, (send cka prng fs (s.st P) m coins).2⟩ false)] {true} ≤
                𝒟[$ᵗ CCoins >>= fun _ => (pure false : ProbComp Bool)] {true} :=
              OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun coins _ => by
                have ⟨hwin1, htr1, htL1, htL2⟩ : s₁.win = false ∧ s₁.trans = es.g.trans ∧
                    (s₁.tL = none → s₁.leaks = []) ∧
                    (∀ m', s₁.tL = some m' → m' ∈ s₁.leaks ∧ ∀ x ∈ s₁.leaks, x ≤ m') := by
                  unfold GameState.epMgmt at hep
                  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hep
                  split_ifs at hep <;> (injection hep with hep; subst hep) <;>
                    exact ⟨hw_f, rfl, hsb.baseSync.tL_none, hsb.baseSync.tL_some⟩
                rw [ctx.doom123 _ _ ((doomed12_of_leakDoom_epMgmt_core (Δ := Δ) (P := P) ctx.hΔ hwin1 htr1 htL1 htL2
                  (fun r' hr' => ⟨(hsb.baseSync.trans_inv r' hr').2.1, (hsb.baseSync.trans_inv r' hr').2.2.1⟩)
                  hld _ m _ false).imp_right Or.inl)]
                exact zero_le
            simp only [OracleComp.evalDist_bind_const, evalDist_pure,
              Measure.dirac_apply' _ (MeasurableSet.singleton true),
              Set.indicator_of_notMem (show (false : Bool) ∉ ({true} : Set Bool) by simp)] at hL0
            exact hL0.trans zero_le
          · simp only [hld, Bool.false_eq_true, ↓reduceIte, hs₁_st, hvSend_eq]
            by_cases hsend : P.sendsIn (es.g.epoch P + 1) = true
            · have hq : ¬qep < es.g.epoch P + 1 := fun hq => by simp [GameState.epMgmt, hsend, hq] at hep
              have hs₁_ep : s₁.epoch P = es.g.epoch P + 1 := by
                unfold GameState.epMgmt at hep; simp only [hsend, hq, ↓reduceIte] at hep
                split_ifs at hep <;> (injection hep with hep; subst hep; simp [GameState.leak])
              have hs₁_idx : s₁.idx P = 0 := by
                unfold GameState.epMgmt at hep; simp only [hsend, hq, ↓reduceIte] at hep
                split_ifs at hep <;> (injection hep with hep; subst hep; simp [GameState.leak])
              have hsend_eq := fun coins =>
                AuthL9.send_new_eq cka prng fs 1 (some (l - 1)) tStarSync (m := m) (coins := coins)
                  hsb.baseSync hsend
              dsimp only at hsend_eq
              by_cases hloc : AuthL9.isLocal (some (l - 1)) 1 (es.g.epoch P) = true
              · have hvR := vSend_new_local_shifted cka prng fs (m := m) (r := none) (s₁ := s₁) hsb hsend hloc
                rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hvR]
                simp only [bind_assoc, pure_bind, hs₁_ep, hs₁_idx]
                refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun coins _ => ?_
                rw [hsend_eq coins]; exact ih _ (ctx.sendNew hs P s₁ hsend hep coins m)
              · have hvR := vSend_new_nonlocal_none_shifted cka prng fs (m := m) (s₁ := s₁) hsb hsend (Bool.eq_false_iff.mpr hloc)
                rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hvR]
                simp only [bind_assoc, pure_bind, hs₁_ep, hs₁_idx]
                refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun coins _ => ?_
                rw [hsend_eq coins]; exact ih _ (ctx.sendNew hs P s₁ hsend hep coins m)
            · have hnsend := Bool.eq_false_iff.mpr hsend
              have hs₁_eq : s₁ = es.g := by
                unfold GameState.epMgmt at hep; simp only [hnsend, Bool.false_eq_true, ↓reduceIte] at hep
                split_ifs at hep; injection hep with hep; exact hep.symm
              subst hs₁_eq
              obtain ⟨hsendL, hsendR⟩ := vSend_same_epoch_shifted cka prng fs (m := m) (r := none) hsb hnsend
              rw [StateT.run_bind, hsendR]
              simp only [hsendL, hsb.baseSync.s_eq.symm, pure_bind, OracleComp.evalDist_bind_const]
              exact ih _ (ctx.sendSame hs P hnsend _ m _)
    · dsimp only [implL, implR, fullImplBaseDFShiftedGen, implEDFShiftedGen,
        QueryImpl.add_apply, challImpl, challE, Config.auth]
      simp only [habort, Bool.false_or, hwin, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hw : es.g.win = true
      · simp [hw, ih none hs]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
        cases r with
        | none =>
          simp only [samIfNec, Option.isSome, StateT.run_monadLift, monadLift_self, StateT.run_bind, bind_assoc, pure_bind]
          cases s.epMgmt Δ qep P false <;> cases es.g.epMgmt Δ qep P false <;>
            simp [OracleComp.evalDist_bind_const, ih none hs]
        | some c =>
          simp only [samIfNec, Option.isSome, StateT.run_monadLift, monadLift_self, StateT.run_bind, pure_bind]
          cases s.epMgmt Δ qep P true <;> cases es.g.epMgmt Δ qep P true <;> simp [ih none hs]
    · dsimp only [implL, implR, fullImplBaseDFShiftedGen, implEDFShiftedGen,
        QueryImpl.add_apply, deliverImpl, deliverE, Config.auth]
      have hin_eq : s.inTransit P.other c = es.g.inTransit P.other c := by rw [hsb.baseSync.s_eq]; rfl
      have hch_eq : s.chall = es.g.chall := by rw [hsb.baseSync.s_eq]; rfl
      simp only [habort, Bool.false_or, hwin, hin_eq, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hw : es.g.win = true
      · simp [hw, ih none hs]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        cases hin : es.g.inTransit P.other c with
        | none => simp [ih none hs]
        | some r =>
          dsimp only
          obtain ⟨_, _, _, hpos_c, hnsend, _, hle_P1⟩ := inTransit_hdr_facts hsb hin rfl
          by_cases hstep : c.1.1 = es.g.epoch P + 1
          · obtain ⟨T_t, I_t, heq_other, hcT, hcache', hl_msg, hI, hagr⟩ :=
              inTransit_new_honest_step hsb hin rfl hstep
            obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_new_honest cka prng fs 1 (some (l - 1)) tStarHk
              (rec := some r) hsb.baseSync hnsend hstep hcT hcache' hI
            dsimp only at hrcvL hrcvR
            rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
            cases hfs : fs.receive (fs.initReceiver (prng.up (es.g.st P).root I_t).2) c.1 c.2 with
            | none => simp [ih (some .rejected) hs]
            | some val =>
              rcases val with ⟨v', i', m'⟩
              have hpos_ep : r.pos.epoch = es.g.epoch P + 1 := by omega
              have hnsend_pos : P.sendsIn r.pos.epoch = false := by rwa [hpos_c]
              rw [hcommitE_eq]
              have hcom := commitE_new_shifted cka prng fs (pos := r.pos)
                (prng.up (es.g.st P).root I_t).1 (Function.update (es.g.st P).vR c.1.1 (some v'))
                hsb hpos_ep heq_other T_t hl_msg
              have hsync := ctx.accNew hs P (prng.up (es.g.st P).root I_t).1
                (Function.update (es.g.st P).vR c.1.1 (some v')) r.pos hpos_ep heq_other hnsend_pos T_t hagr
              dsimp only at hcom hsync; rw [hpos_c] at hcom hsync
              simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
                simulateQ_bind, hcom, StateT.run_modify, simulateQ_pure, hch_eq]
              exact ih _ hsync
          · have hle_P : c.1.1 ≤ es.g.epoch P := by omega
            obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_same_epoch cka prng fs 1 (some (l - 1)) tStarHk
              (rec := some r) hsb.baseSync hnsend hle_P
            dsimp only at hrcvL hrcvR
            rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
            cases hv : (es.g.st P).vR c.1.1 with
            | none => simp [ih (some .rejected) hs]
            | some v =>
              dsimp only
              cases hfs : fs.receive v c.1 c.2 with
              | none => simp [ih (some .rejected) hs]
              | some val =>
                rcases val with ⟨v', i', m'⟩
                have hcom := commitE_same_shifted cka prng fs l tStarHk (P := P)
                  (new := { es.g.st P with vR := Function.update (es.g.st P).vR c.1.1 (some v') })
                  (pos := r.pos) (es := es) (sc := sc) rfl
                have hsync := ctx.accSame hs P (Function.update (es.g.st P).vR c.1.1 (some v')) r.pos (by omega)
                simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
                  simulateQ_bind, hcom, StateT.run_modify, simulateQ_pure, hch_eq]
                exact ih _ hsync
    · dsimp only [implL, implR, fullImplBaseDFShiftedGen, implEDFShiftedGen,
        QueryImpl.add_apply, injectImplGen, injectEGen, Config.auth]
      have hin_eq : s.inTransit P.other c = es.g.inTransit P.other c := by rw [hsb.baseSync.s_eq]; rfl
      have hsafe_eq : s.safeInj Δ = es.g.safeInj Δ := by rw [hsb.baseSync.s_eq]; rfl
      simp only [habort, Bool.false_or, hwin, hin_eq, hsafe_eq, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hcond : (es.g.win || (es.g.inTransit P.other c).isSome || !es.g.safeInj Δ) = true
      · simp [hcond, ih none hs]
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hw_f : es.g.win = false := by cases h : es.g.win <;> simp [h] at hcond ⊢
        have hsafe : es.g.safeInj Δ = true := by cases h : es.g.safeInj Δ <;> simp [h] at hcond ⊢
        by_cases hguard : (P.sendsIn c.1.1 || decide (es.g.epoch P + 1 < c.1.1)) = true
        · obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_guard_true cka prng fs 1 (some (l - 1)) tStarHk
            (rec := none) hsb.baseSync hguard
          dsimp only at hrcvL hrcvR
          rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp [ih (some .rejected) hs]
        · have hnsend : P.sendsIn c.1.1 = false := by cases h : P.sendsIn c.1.1 <;> simp [h] at hguard ⊢
          have hle_P1 : c.1.1 ≤ es.g.epoch P + 1 := by simp [hnsend] at hguard; omega
          by_cases hstep : c.1.1 = es.g.epoch P + 1
          · have htriv_f : ∀ i', triv es.g ⟨P.other, c.1.1, i'⟩ = false := fun i' => by
              rw [hstep]; exact ctx.trivNew hs P i' hsafe
            cases hc2 : c.1.2 with
            | none =>
              obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_new_none cka prng fs 1 (some (l - 1)) tStarHk
                (rec := none) hsb.baseSync hnsend hstep hc2
              dsimp only at hrcvL hrcvR
              rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp [ih (some .rejected) hs]
            | some Tn =>
              by_cases hhon_ex : ∃ I_t, es.h.base.cache c.1.1 = some (Tn, I_t)
              · rcases hhon_ex with ⟨I_t, hcache'⟩
                have hle_max : c.1.1 ≤ max (es.g.epoch .A) (es.g.epoch .B) := by
                  by_contra hgt; have hnone := hsb.baseSync.cache_gt c.1.1 (by dsimp; omega)
                  dsimp only at hnone; rw [hnone] at hcache'; nomatch hcache'
                have heq_other : es.g.epoch P + 1 = es.g.epoch P.other := by
                  have hle2 := hsb.baseSync.epoch_le P.other; dsimp only at hle2; rw [Party.other_other] at hle2
                  cases P <;> simp [Party.other] at hle_max hstep hle2 ⊢ <;> omega
                obtain ⟨T_t, I_t', hcache_step, _, _, hI, _⟩ := hsb.baseSync.cka_step P heq_other
                dsimp only at hcache_step hI; rw [← heq_other, ← hstep, hcache'] at hcache_step
                injection hcache_step with hpair; injection hpair with hT_eq hI_eq; subst hT_eq hI_eq
                obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_new_honest cka prng fs 1 (some (l - 1)) tStarHk
                  (rec := none) hsb.baseSync hnsend hstep hc2 hcache' hI
                dsimp only at hrcvL hrcvR
                rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
                cases hfs : fs.receive (fs.initReceiver (prng.up (es.g.st P).root I_t).2) c.1 c.2 with
                | none => simp [ih (some .rejected) hs]
                | some val =>
                  rcases val with ⟨v', i', m'⟩
                  exact step_recv_tail_shiftedGen ctx hs _ (fun _ => rfl) @ih fun _ ht => absurd ht (by simp [htriv_f])
              · have hhon : ∀ Tc Ik, es.h.base.cache c.1.1 = some (Tc, Ik) → Tc ≠ Tn :=
                  fun Tc Ik hc heq => hhon_ex ⟨Ik, heq ▸ hc⟩
                refine (le_of_eq (congrArg (fun (m : ProbComp (Option (RecvResult M) × GSS)) =>
                    𝒟[m >>= fun res => runL (k res.1) res.2] {true}) ?_)).trans
                  ((ctx.injDishonest hs P c Tn k hw_f hsafe hnsend hstep hc2 hhon htriv_f @ih).trans
                    (le_of_eq (congrArg (fun (m : StateT ESS (OracleComp (unifSpec + CKA.spec Γ CCoins T I)) (Option (RecvResult M))) =>
                      𝒟[(StateT.run (simulateQ (ckaOraclesShifted cka l)
                        (StateT.run m es)) sc) >>= fun res => runR (k res.1.1) res.1.2 res.2] {true}) ?_)))
                · rw [hsm_rcv]; cases receive cka prng fs (s.st P) c with
                  | none => rfl
                  | some val => rcases val with ⟨st', t', i', m'⟩; dsimp only; split_ifs <;> simp [StateT.run_set, StateT.run_pure]
                · refine congrArg (Bind.bind _) (funext fun res => ?_)
                  rcases res with _ | _ | ⟨st', t', i', m'⟩
                  · rfl
                  · rfl
                  · dsimp only
                    split_ifs <;> first | rfl | exact congrArg (Bind.bind _) (funext fun o => by cases o <;> rfl)
          · have hle_P : c.1.1 ≤ es.g.epoch P := by omega
            obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_same_epoch cka prng fs 1 (some (l - 1)) tStarHk
              (rec := none) hsb.baseSync hnsend hle_P
            dsimp only at hrcvL hrcvR
            rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
            cases hv : (es.g.st P).vR c.1.1 with
            | none => simp [ih (some .rejected) hs]
            | some v =>
              dsimp only
              cases hfs : fs.receive v c.1 c.2 with
              | none => simp [ih (some .rejected) hs]
              | some val =>
                rcases val with ⟨v', i', m'⟩
                exact step_recv_tail_shiftedGen ctx hs _ (fun _ => rfl) @ih fun _ _ =>
                  ⟨_, _, _, commitE_same_shifted cka prng fs l tStarHk (P := P)
                      (new := { es.g.st P with vR := Function.update (es.g.st P).vR c.1.1 (some v') })
                      (pos := ⟨P.other, c.1.1, i'⟩) (es := es) (sc := sc) rfl,
                    ctx.accSame hs P (Function.update (es.g.st P).vR c.1.1 (some v')) ⟨P.other, c.1.1, i'⟩ hle_P⟩
    · dsimp only [implL, implR, fullImplBaseDFShiftedGen, implEDFShiftedGen,
        QueryImpl.add_apply, corrImplShiftedPaper, corrEShiftedPaper]
      have hca : s.corrAllowedPaper P = es.g.corrAllowedPaper P := by rw [hsb.baseSync.s_eq]; rfl
      simp only [habort, Bool.false_or, hwin, hca, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hguard : (es.g.win || !es.g.corrAllowedPaper P) = true
      · simp [hguard, ih none hs]
      · simp only [hguard, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        have hwin_f : es.g.win = false := by cases hw : es.g.win <;> simp [hw] at hguard ⊢
        by_cases hd : ((Policy.mk true (some (l - 1)) tStar).leakDoom es.g (afterCorrShifted l es.g P) ||
            (Policy.mk true (some (l - 1)) tStar).corrDoom es.g P) = true
        · rw [ctx.doom123 _ _ (doomed123_of_corr_doom_core hsb.baseSync.s_eq hwin_f hsb.baseSync.tL_none
            hsb.baseSync.tL_some
            (fun r' hr' => ⟨(hsb.baseSync.trans_inv r' hr').2.1, (hsb.baseSync.trans_inv r' hr').2.2.1⟩) hd)]
          exact zero_le
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
          have hld : (Policy.mk true (some (l - 1)) tStar).leakDoom es.g (afterCorrShifted l es.g P) = false := by
            cases h : (Policy.mk true (some (l - 1)) tStar).leakDoom es.g (afterCorrShifted l es.g P) <;> simp [h] at hd ⊢
          have hcd : (Policy.mk true (some (l - 1)) tStar).corrDoom es.g P = false := by
            cases h : (Policy.mk true (some (l - 1)) tStar).corrDoom es.g P <;> simp [h] at hd ⊢
          have hγ := hsb.baseSync.γ_eq P; dsimp only at hγ
          have hst_eq : realParty (es.g.st P) (s.st P).γ (es.g.st P).root (es.g.st P).vS (es.g.st P).vR = s.st P := by
            rw [hsb.baseSync.s_eq]; rfl
          by_cases hloc : AuthL9.isLocal (some (l - 1)) 1 (es.g.epoch P) = true
          · simp only [hloc, ↓reduceIte] at hγ
            simp only [hooksCKAShifted, hγ, pure_bind, hst_eq, liftH_run, StateT.run_bind,
              StateT.run_modify, StateT.run_pure, simulateQ_pure]
            exact ih (some (s.st P)) (ctx.corrSync hs P)
          · simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hγ
            rcases ctx.corrNonLoc hs P (k (some (s.st P))) hwin_f hld hcd (Bool.eq_false_iff.mpr hloc) with hle_ep | hzero
            · have htcur := hsb.baseSync.st_tcur P; dsimp only at htcur
              have hle_tcur : (es.g.st P).tcur + 1 ≤ l := by rw [htcur]; exact hle_ep
              have hpre := hsb.γPre_eq P hle_ep
              simp only [hooksCKAShifted, hγ, hle_tcur, ↓reduceIte, hpre, liftH_run,
                StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hst_eq,
                StateT.run_modify, simulateQ_pure]
              exact ih (some (s.st P)) (ctx.corrSync hs P)
            · rw [hzero]; exact zero_le
    · dsimp only [implL, implR, fullImplBaseDFShiftedGen, implEDFShiftedGen,
        QueryImpl.add_apply, deliverForgeBaseImplGen, deliverForgeEGen, sameHdrScheme, Config.auth]
      have hin_eq : s.inTransit P.other c = es.g.inTransit P.other c := by rw [hsb.baseSync.s_eq]; rfl
      have hin'_eq : s.inTransit P.other c' = es.g.inTransit P.other c' := by rw [hsb.baseSync.s_eq]; rfl
      have hcomp_eq : ∀ pos, s.comp.contains pos = es.g.comp.contains pos := fun pos => by rw [hsb.baseSync.s_eq]; rfl
      have hbne : (!(c.1 == c'.1)) = (c.1 != c'.1) := rfl
      simp only [habort, Bool.false_or, hwin, hin_eq, hin'_eq, hcomp_eq, hbne,
        StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hw : es.g.win = true
      · simp [hw, ih none hs]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        cases hin : es.g.inTransit P.other c with
        | none => simp [ih none hs]
        | some r =>
          dsimp only
          by_cases hguard : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || (c.1 != c'.1)) = true
          · simp only [hguard, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]; exact ih none hs
          · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
            have hhdr : c'.1 = c.1 :=
              (bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hguard)).2).symm
            obtain ⟨_, _, _, hpos_c, hnsend, _, hle_P1⟩ := inTransit_hdr_facts hsb hin hhdr
            have hne_ep : (c'.1.1 != r.pos.epoch) = false := by rw [bne_eq_false_iff_eq, hpos_c]
            by_cases hstep : c'.1.1 = es.g.epoch P + 1
            · obtain ⟨T_t, I_t, heq_other, hcT, hcache', hl_msg, hI, hagr⟩ :=
                inTransit_new_honest_step hsb hin hhdr hstep
              obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_new_honest cka prng fs 1 (some (l - 1)) tStarHk
                (rec := none) hsb.baseSync hnsend hstep hcT hcache' hI
              dsimp only at hrcvL hrcvR
              rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
              cases hfs : fs.receive (fs.initReceiver (prng.up (es.g.st P).root I_t).2) c'.1 c'.2 with
              | none => simp [ih (some .rejected) hs]
              | some val =>
                rcases val with ⟨v', i', m'⟩; simp only [hne_ep, Bool.or_false]
                exact step_recv_tail_shiftedGen ctx hs _ (fun _ => rfl) @ih fun _ _ =>
                  ⟨_, _, _, hcommitE_eq ▸ commitE_new_shifted cka prng fs (pos := ⟨P.other, c'.1.1, i'⟩)
                      (prng.up (es.g.st P).root I_t).1 (Function.update (es.g.st P).vR c'.1.1 (some v'))
                      hsb hstep heq_other T_t hl_msg,
                    ctx.accNew hs P (prng.up (es.g.st P).root I_t).1
                      (Function.update (es.g.st P).vR c'.1.1 (some v')) ⟨P.other, c'.1.1, i'⟩
                      hstep heq_other hnsend T_t hagr⟩
            · have hle_P : c'.1.1 ≤ es.g.epoch P := by omega
              obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_same_epoch cka prng fs 1 (some (l - 1)) tStarHk
                (rec := none) hsb.baseSync hnsend hle_P
              dsimp only at hrcvL hrcvR
              rw [hsm_rcv, hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
              cases hv : (es.g.st P).vR c'.1.1 with
              | none => simp [ih (some .rejected) hs]
              | some v =>
                dsimp only
                cases hfs : fs.receive v c'.1 c'.2 with
                | none => simp [ih (some .rejected) hs]
                | some val =>
                  rcases val with ⟨v', i', m'⟩; simp only [hne_ep, Bool.or_false]
                  exact step_recv_tail_shiftedGen ctx hs _ (fun _ => rfl) @ih fun _ _ =>
                    ⟨_, _, _, commitE_same_shifted cka prng fs l tStarHk (P := P)
                        (new := { es.g.st P with vR := Function.update (es.g.st P).vR c'.1.1 (some v') })
                        (pos := ⟨P.other, c'.1.1, i'⟩) (es := es) (sc := sc) rfl,
                      ctx.accSame hs P (Function.update (es.g.st P).vR c'.1.1 (some v')) ⟨P.other, c'.1.1, i'⟩ hle_P⟩

theorem lemma9_df_shifted_init_core (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (l : ℕ) (hl : 1 ≤ l)
    (implL : QueryImpl ASpecDF (StateT GSS ProbComp)) (outL : GSS → Bool)
    (implR : QueryImpl ASpecDF (StateT ESS (OracleComp (unifSpec + CKA.spec Γ CCoins T I))))
    (outR : ESS → Bool) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hstep : ∀ kr kc,
      let out := prng.up (prng.init kr) lam
      let vp := mkParties (T := T) none none out.1 (fs.initSender out.2) (fs.initReceiver out.2)
      let g₀ : Ctx (Option Γ) T Sig SS RS M E :=
        { st := fun P => match P with | .A => vp.1 | .B => vp.2, b := false }
      let h₀ : CKAStateShifted Γ T I :=
        { base := {}
          γPre := fun P => match P with | .A => some (cka.initA kc) | .B => some (cka.initB kc) }
      𝒟[runLDFShiftedGen implL outL A (initState (scheme cka prng fs lam) (kr, kc) false)] {true} ≤
        𝒟[runRDFShiftedGen cka l implR outR A { g := g₀, h := h₀ } (CKA.initState cka kc false)] {true}) :
    𝒟[do
        let k ← ($ᵗ (KR × KC) : ProbComp (KR × KC))
        let (_, s) ← (simulateQ implL A).run (initState (scheme cka prng fs lam) k false)
        return outL s] {true} ≤
      𝒟[CKA.branch cka 1 (l + 1) false (show CKA.AdversaryComp Γ CCoins T I Bool from do
        let r ← (do
          let (vpOpt, h₁) ← (initCKAShifted cka prng fs lam l).run {}
          match vpOpt with
          | none => return none
          | some (vpA, vpB) =>
            let g₀ : GameState (VP (Option Γ) T Sig SS RS) M (Header T × E) :=
              { st := fun | .A => vpA | .B => vpB, b := false }
            let res ← (simulateQ implR A).run { g := g₀, h := h₁, abort := false }
            return some res)
        return match r with | none => false | some (_, es) => outR es)] {true} := by
  have hL : (do
      let k ← ($ᵗ (KR × KC) : ProbComp (KR × KC))
      let (_, s) ← (simulateQ implL A).run (initState (scheme cka prng fs lam) k false)
      return outL s) =
      ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
        runLDFShiftedGen implL outL A (initState (scheme cka prng fs lam) (kr, kc) false)) := by
    unfold runLDFShiftedGen
    simp only [uniformSample, SampleableType.selectElem, seq_eq_bind_map, map_eq_bind_pure_comp,
      Function.comp_apply, pure_bind, bind_assoc]
  rw [hL]; unfold CKA.branch initCKAShifted
  simp only [hl, ↓reduceIte, liftCShifted, setγPreShifted, StateT.run'_eq, StateT.run_bind,
    StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc,
    simulateQ_bind, simulateQ_pure, AuthL9.simulateQ_sampleT_run, map_bind]
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ KR) ($ᵗ KC)]
  refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun kc _ => ?_
  refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun kr _ => ?_
  have hall : (CKA.initState cka kc false).allowCorr (l + 1) = true :=
    allowCorr_initState_of_one_le cka kc false hl
  have hstA : (CKA.initState cka kc false).st .A = cka.initA kc := rfl
  have hstB : (CKA.initState cka kc false).st .B = cka.initB kc := rfl
  have hγPre_init :
      Function.update (Function.update (fun _ : Party => (none : Option Γ)) .A (some (cka.initA kc)))
        .B (some (cka.initB kc)) =
      (fun P => match P with | .A => some (cka.initA kc) | .B => some (cka.initB kc)) := by
    funext P; cases P <;> rfl
  simp only [CKA.corrQuery, AuthL9.simulateQ_query_eq, QueryImpl.add_apply, CKA.oracleImpl,
    CKA.corrImpl, hall, Bool.true_or, ↓reduceIte, StateT.run_bind, StateT.run_get,
    StateT.run_pure, pure_bind, hstA, hstB, hγPre_init]
  refine (hstep kr kc).trans ?_
  simp only [runRDFShiftedGen, ckaOraclesShifted, bind_pure_comp, map_pure]; exact le_rfl

/-- Shifted-paper Lemma 9 for `DeliverForge` at `t_CKA = l + 1` and `Δcka = 1`. -/
theorem lemma9_df_shifted_paper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l tStar : ℕ)
    (hc : cka.Correct) (hl : 1 ≤ l)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hnbc : AuthL9DFDir2.NoBadCoinsDF A) :
    forgeGuessedAdvantageShiftedPaper (scheme cka prng fs lam) (2 + 1) qep sameHdrScheme l tStar A ≤
      𝒟[CKA.branch cka 1 (l + 1) false
        (redCKAAuthDFShiftedPaper cka prng fs lam 1 qep l tStar A)] {true} := by
  by_cases hvg : lastLeakGuessAdmissible 2 (some l) tStar = true
  · unfold forgeGuessedAdvantageShiftedPaper forgeGameGuessedShiftedPaper runBaseDFShiftedPaper
      redCKAAuthDFShiftedPaper authSimDFShiftedPaper engRunDFShiftedPaper
    dsimp only
    rw [fullImplBaseDFShiftedPaper_eq_gen, implEDFShiftedPaper_eq_gen]
    refine le_trans (le_of_eq (congrArg (fun p => 𝒟[p] {true}) ?_))
      (le_trans (lemma9_df_shifted_init_core cka prng fs lam l hl
        (fullImplBaseDFShiftedGen (scheme cka prng fs lam) (2 + 1) l qep tStar (fun s => s.trivial (2 + 1)))
        (fun s => s.win && authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar s)
        (implEDFShiftedGen cka prng fs (2 + 1) l qep tStar tStar (fun s => s.trivial (2 + 1)))
        (authOut (2 + 1) ⟨true, some (l - 1), tStar⟩) A fun kr kc => ?_)
        (le_of_eq (congrArg (fun adv => 𝒟[CKA.branch cka 1 (l + 1) false adv] {true}) ?_)))
    · simp only [bind_assoc]
    swap
    · simp only [bind_assoc]; congr 1; funext ⟨vpOpt, h₁⟩
      rcases vpOpt with _ | ⟨vpA, vpB⟩
      · simp
      · simp only [pure_bind, bind_assoc]; rfl
    refine runLDFShiftedGen_le_runRDFShiftedGen
      (Δ := 2 + 1) (tStar := tStar) (tStarHk := tStar) (tStarSync := tStar)
      (triv := fun s => s.trivial (2 + 1))
      (outL := fun s => s.win && authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar s)
      (outR := authOut (2 + 1) ⟨true, some (l - 1), tStar⟩)
      (Sync := Sync9Shifted cka l tStar)
      ⟨fun hs => hs,
       fun {s es sc} hs ho => by
         have hab : es.abort = false := hs.baseSync.no_abort
         have hwin : s.win = es.g.win := by rw [hs.baseSync.s_eq]; rfl
         have hok : authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar s =
             authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar es.g := by rw [hs.baseSync.s_eq]; rfl
         simp only [authOut, hab, Bool.not_false, Bool.true_and, ← hwin, ← hok]; exact ho,
       fun hs pos => by rw [hs.baseSync.s_eq]; rfl,
       fun hs P i' hsafe => hs.baseSync.trivial_false_of_safeInj (P := P) hsafe (by dsimp; omega),
       fun hs => sync9Shifted_win hs true,
       fun hs P vR' pos hpos => sync9Shifted_accept_same hs (P := P) vR' (pos := pos) hpos,
       fun hs P σ' vR' pos ht heq hns T_t hagr =>
         sync9Shifted_accept_new hs (P := P) σ' vR' (pos := pos) ht heq hns T_t hagr,
       fun hs P m hw =>
         AuthL9.transmitImpl_run_eq cka prng fs lam 1 qep (some (l - 1)) tStar (P := P) (m := m) (r := none) hs.baseSync hw,
       by omega,
       fun oa' s' h123 => evalDist_runLDFShiftedPaper_true_eq_zero_of_doomed cka prng fs lam qep l tStar oa' s'
         (h123.imp_right (Or.imp_right Or.inl)),
       fun hs P hns vS' m e => sync9Shifted_send_same hs (P := P) hns vS' m e false,
       fun hs P s₁ hsend hep coins m => sync9Shifted_send_new prng fs hs (P := P) hsend (s₁ := s₁) hep coins m false,
       fun hs P => sync9Shifted_corr hs P,
       fun {s es sc} hs P _ _ hld hcd hloc => Or.inl (by
         by_contra hnot
         have hhl := hs.hl
         have hloc' : es.g.epoch P < (l - 1) + 2 + 1 := by simpa [AuthL9.isLocal] using hloc
         rw [afterCorrShifted_eq_afterCorr_of_not l es.g P (fun ⟨_, h⟩ => hnot h)] at hld
         have hall := hs.baseSync.allowCorr_of_corr rfl hloc' hld hcd
         have hscP := hs.baseSync.sc_epoch (l - 1) rfl P; dsimp only at hscP
         unfold CKA.GameState.allowCorr at hall; simp only [decide_eq_true_eq] at hall
         have hsc_le : sc.epoch P ≤ max (sc.epoch .A) (sc.epoch .B) := by cases P <;> simp
         omega),
       fun {s es sc} hs P c Tn k _ hsafe hnsend hstep hc2 hhon htriv_f ih => by
         have htriv_eq : ∀ pos, s.trivial (2 + 1) pos = es.g.trivial (2 + 1) pos := fun pos => by rw [hs.baseSync.s_eq]; rfl
         by_cases htStar : c.1.1 = tStar
         · by_cases hloc : AuthL9.isLocal (some (l - 1)) 1 (es.g.epoch P) = true
           · obtain ⟨hrcvL, hrcvR⟩ := AuthL9.vRecv_new_dishonest_tStar_local cka prng fs 1 (some (l - 1)) tStar
               (rec := none) hs.baseSync hnsend hstep hc2 hhon htStar hloc
             dsimp only at hrcvL hrcvR
             rw [hrcvL, StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]; simp only [pure_bind]
             cases fs.receive (fs.initReceiver (prng.up (es.g.st P).root (cka.receive (s.st P).γ Tn).2).2) c.1 c.2 with
             | none => simp [ih (some .rejected) hs]
             | some val =>
               rcases val with ⟨v', i', m'⟩
               simp only [htriv_eq, htriv_f, Bool.false_eq_true, ↓reduceIte]
               by_cases hqep : qep + 1 < c.1.1
               · simp [hqep, ih (some .rejected) hs]
               · simp only [hqep, ↓reduceIte, beq_iff_eq.mpr htStar, StateT.run_bind, StateT.run_modify,
                   pure_bind, StateT.run_pure, simulateQ_pure]
                 exact ih (some .rejected) (sync9Shifted_win hs true)
           · have hd4 : Doomed4ShiftedStrong l tStar s := by
               rcases hs.baseSync.doomed4_or_local_of_safeInj_tStar hsafe (P := P) (by dsimp only; omega) with
                 h | ⟨l', hl', hnl, _, _⟩
               · exact False.elim (hloc h)
               · injection hl' with hl'; subst hl'
                 have hvg' := hs.baseSync.valid; simp only [lastLeakGuessAdmissible, healedBy, decide_eq_true_eq] at hvg'
                 have hle1 := hs.baseSync.epoch_le P; dsimp only at hle1; have hhl := hs.hl
                 refine ⟨hs.hl, by omega, hnl, ?_, ?_⟩ <;>
                   (rw [hs.baseSync.s_eq]; cases P <;> simp [AuthL9.realGS, Party.other] at hle1 hstep htStar ⊢ <;> omega)
             have hzero : ∀ (oa' : AdvDFS Bool) (s' : GameState (PartyState Γ T Sig SS RS) M (Header T × E)),
                 Doomed4ShiftedStrong l tStar s' →
                 𝒟[runLDFShiftedGen
                   (fullImplBaseDFShiftedGen (scheme cka prng fs lam) (2 + 1) l qep tStar (fun s => s.trivial (2 + 1)))
                   (fun s => s.win && authLosingConditionsAvoided (2 + 1) (some (l - 1)) tStar s) oa' s'] {true} = 0 :=
               fun oa' s' h => evalDist_runLDFShiftedPaper_true_eq_zero_of_doomed cka prng fs lam qep l tStar oa' s'
                 (Or.inr (Or.inr (Or.inr h)))
             cases hrcvL : receive cka prng fs (s.st P) c with
             | none => simp only [pure_bind]; rw [hzero _ s hd4]; exact zero_le
             | some val =>
               rcases val with ⟨st', t', i', m'⟩; dsimp only
               have ht' : t' = c.1.1 := AuthL9.receive_t_eq cka prng fs hrcvL; subst ht'
               simp only [htriv_eq, htriv_f, Bool.false_eq_true, ↓reduceIte]
               by_cases hqep : qep + 1 < c.1.1
               · simp only [hqep, ↓reduceIte, pure_bind]; rw [hzero _ s hd4]; exact zero_le
               · simp only [hqep, ↓reduceIte, beq_iff_eq.mpr htStar, pure_bind]
                 rw [hzero _ { s with win := true } hd4]; exact zero_le
         · have hrcvR := AuthL9.vRecv_new_dishonest_ne cka prng fs 1 (some (l - 1)) tStar
             (rec := none) hs.baseSync hnsend hstep hc2 hhon htStar
           dsimp only at hrcvR; rw [StateT.run_bind, vRecv_hooksCKAShifted_run, hrcvR]
           simp only [pure_bind, StateT.run_pure, simulateQ_pure]
           cases hrcvL : receive cka prng fs (s.st P) c with
           | none => simp [ih (some .rejected) hs]
           | some res =>
             rcases res with ⟨st', t', i', m'⟩
             have ht' : t' = c.1.1 := AuthL9.receive_t_eq cka prng fs hrcvL; subst ht'
             simp only [htriv_eq, htriv_f, beq_false_of_ne htStar, Bool.false_eq_true, ↓reduceIte]
             by_cases hqep : qep + 1 < c.1.1 <;> simp [hqep, ih (some .rejected) hs]⟩
      hnbc (sync9Shifted_init cka prng fs lam hc hl hvg kr kc)
  · have hvg_f : lastLeakGuessAdmissible (2 + 1) (some (l - 1)) tStar = false := by
      rw [validGuess_three_sub_one_eq_validGuess_two hl]; exact Bool.eq_false_iff.mpr hvg
    have hzero : forgeGuessedAdvantageShiftedPaper (scheme cka prng fs lam) (2 + 1) qep sameHdrScheme l tStar A = 0 := by
      unfold forgeGuessedAdvantageShiftedPaper forgeGameGuessedShiftedPaper; simp only []
      refine AuthL9.evalDist_true_eq_zero_of_support _ _ fun res _ => by simp [authLosingConditionsAvoided, hvg_f]
    rw [hzero]; exact zero_le

end AuthL9ShiftedPaper

end CryptoGames.SM.Construction.DeliverForge

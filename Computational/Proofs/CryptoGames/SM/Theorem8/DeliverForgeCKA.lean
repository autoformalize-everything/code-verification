/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForge -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma9Aux -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma9
import Computational.Proofs.GameHop.StateSim
import VCVio.OracleComp.EvalDist.Measure

/-!
# Lemma 9 for `DeliverForge` (Hop H0 → H1)

**Checked by Lean.** Lifts ACD19 Lemma 9 to `specDF` (`lemma9_df`), bounding
`forgeGuessedAdvantage` at `(tL, t)` by the real-world CKA game on `redCKAAuthDF`, and defines
and proves the Stage-2 `(tL, par)` bucket authenticity game (`lemma9_df_bucket_gen`).
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Construction.DeliverForge

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Construction.AuthL9

@[expose] def sameHdrScheme {T E : Type} [DecidableEq T] (c c' : Header T × E) : Bool :=
  c.1 == c'.1

namespace AuthL9DF

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
  (tL : Option ℕ) (tStar : ℕ)

local notation "ASpecDF" =>
  unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

@[expose] def corrImplG {St Msg C : Type}
    (corrG : GameState St Msg C → Party → Bool) :
    QueryImpl (Party →ₒ Option St) (StateT (GameState St Msg C) ProbComp) := fun P => do
  let s ← get
  if s.win || !(corrG s P) then return none
  set (s.afterCorr P)
  return some (s.st P)

@[expose] def oracleImplG {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) [SampleableType Coins] (cfg : Config Msg)
    (corrG : GameState St Msg C → Party → Bool) :
    QueryImpl (spec St Msg Coins C) (StateT (GameState St Msg C) ProbComp) :=
  transmitImpl sm Δ qep + challImpl sm Δ qep cfg + deliverImpl sm cfg +
    injectImpl sm Δ qep cfg +
    (corrImplG corrG : QueryImpl _ (StateT (GameState St Msg C) ProbComp))

@[expose] def oracleImplBaseDFG {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) [SampleableType Coins]
    (sameHdr : C → C → Bool) (cfg : Config Msg)
    (corrG : GameState St Msg C → Party → Bool) :
    QueryImpl (specDF St Msg Coins C) (StateT (GameState St Msg C) ProbComp) :=
  oracleImplG sm Δ qep cfg corrG + deliverForgeBaseImpl sm Δ qep sameHdr cfg

@[expose] def fullImplBaseDFG {Key St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMScheme Key St Msg Coins C) (Δ qep : ℕ) [SampleableType Coins]
    (sameHdr : C → C → Bool) (cfg : Config Msg)
    (corrG : GameState St Msg C → Party → Bool) :
    QueryImpl (unifSpec + specDF St Msg Coins C) (StateT (GameState St Msg C) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (GameState St Msg C) ProbComp) + oracleImplBaseDFG sm Δ qep sameHdr cfg corrG

@[expose] def corrEG {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) (π : Policy)
    (corrG : GameState (VP Γv T Sv SSv RSv) M (Header T × E) → Party → Bool) :
    QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun P => do
  let es ← get
  if es.abort || es.g.win || !(corrG es.g P) then return none
  let s₁ := es.g.afterCorr P
  if π.leakDoom es.g s₁ || π.corrDoom es.g P then
    abortE
    return none
  match ← liftH (hk.reveal es.g P (es.g.st P)) with
  | none => abortE; return none
  | some st => modify fun es => { es with g := s₁ }; return some st

@[expose] def implEDFG {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (corrG : GameState (VP Γv T Sv SSv RSv) M (Header T × E) → Party → Bool) :
    QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  let i₀ : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS) := coinsE
  HAdd.hAdd i₀
    (HAdd.hAdd
      (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (transmitE hk Δ qep π) (challE hk Δ qep cfg π))
        (deliverE hk maxSkip cfg)) (injectE hk Δ qep cfg)) (corrEG hk π corrG))
      (deliverForgeE hk Δ qep cfg))

@[expose] def runLDFG {α : Type}
    (corrG : GameState (PartyState Γ T Sig SS RS) M (Header T × E) → Party → Bool)
    (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)) : ProbComp Bool :=
  ((simulateQ
    (fullImplBaseDFG (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme (Config.auth tStar) corrG)
    oa).run s) >>= fun res => pure (res.2.win && authLosingConditionsAvoided (2 + Δcka) tL tStar res.2)

@[expose] def runRDFG {α : Type}
    (corrG : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) → Party → Bool)
    (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I))
    (sc : CKA.GameState Γ T) : ProbComp Bool :=
  ((simulateQ
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
      CKA.oracleImpl cka Δcka (healEpoch tL))
    ((simulateQ
      (implEDFG (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩)
        (2 + Δcka) qep fs.maxSkip (Config.auth tStar) ⟨true, tL, tStar⟩ corrG)
      oa).run es)).run sc) >>= fun res => pure (authOut (2 + Δcka) ⟨true, tL, tStar⟩ res.1.2)

/-! ### Shared `Sync9` oracle-step proofs (reused by single-target and bucket games) -/

section UnifiedSteps

set_option linter.unusedSectionVars false

abbrev ckaOracles (cka : CKAScheme KC Γ CCoins T I) (Δcka : ℕ) (tL : Option ℕ) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp) +
    CKA.oracleImpl cka Δcka (healEpoch tL)

local notation "GS" => GameState (PartyState Γ T Sig SS RS) M (Header T × E)
local notation "ESR" => EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)
local notation "AdvDF" => AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

private theorem mem_support_pure_snd {S α : Type} {a b : α} {s s' : S}
    (h : (a, s') ∈ support ((pure b : StateT S ProbComp α).run s)) : s' = s := by
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h; exact h.2

theorem bind_sample_prod {α : Type} (f : KR × KC → ProbComp α) :
    (($ᵗ (KR × KC) : ProbComp (KR × KC)) >>= f) =
      ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc => f (kr, kc)) := by
  simp only [uniformSample, SampleableType.selectElem, seq_eq_bind_map, map_eq_bind_pure_comp,
    Function.comp_apply, pure_bind, bind_assoc]

private theorem doomedAuth_deliverForgeBaseImpl {Key St Msg Coins : Type} [DecidableEq Msg]
    (sm : SMScheme Key St Msg Coins (Header T × E)) {Δ : ℕ} (hΔ : 0 < Δ)
    (q : Party × (Header T × E) × (Header T × E))
    {s s' : GameState St Msg (Header T × E)} {u : Option (RecvResult Msg)}
    (hd : DoomedAuth tL tStar s)
    (hmem : (u, s') ∈ support
      ((deliverForgeBaseImpl sm Δ qep sameHdrScheme (Config.auth tStar) q).run s)) :
    DoomedAuth tL tStar s' := by
  rcases q with ⟨P, c, c'⟩
  dsimp only [deliverForgeBaseImpl] at hmem; rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  split_ifs at hmem with hw
  · exact mem_support_pure_snd hmem ▸ hd
  · cases hin : s.inTransit P.other c with
    | none => rw [hin] at hmem; exact mem_support_pure_snd hmem ▸ hd
    | some r =>
      rw [hin] at hmem; dsimp only at hmem
      split_ifs at hmem with hguard
      · exact mem_support_pure_snd hmem ▸ hd
      · cases hrcv : sm.receive (s.st P) c' with
        | none => rw [hrcv] at hmem; exact mem_support_pure_snd hmem ▸ hd
        | some res =>
          rcases res with ⟨st', t', i', m'⟩; rw [hrcv] at hmem; dsimp only at hmem
          split_ifs at hmem with hqep htriv hfull
          · exact mem_support_pure_snd hmem ▸ hd
          · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hmem
            exact mem_support_pure_snd hmem ▸ doomedAuth_accept P st' ⟨P.other, t', i'⟩ hd
          · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hmem
            rw [mem_support_pure_snd hmem]; simp only [Config.auth, beq_iff_eq] at hfull
            rcases hd with h1 | h2 | h3 | h4
            · exact Or.inl h1
            · exact False.elim (htriv (doomed2_trivial_tStar hΔ h2 ⟨P.other, t', i'⟩ hfull))
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr h4))
          · exact mem_support_pure_snd hmem ▸ hd

private theorem doomedAuth_simulateQ_DFG {Key St Msg Coins : Type} [DecidableEq Msg] [SampleableType Coins]
    (sm : SMScheme Key St Msg Coins (Header T × E)) {Δ : ℕ} (hΔ : 0 < Δ)
    (corrG : GameState St Msg (Header T × E) → Party → Bool)
    {α : Type} (oa : AdversaryCompDF St Msg Coins (Header T × E) α) :
    ∀ {s s' : GameState St Msg (Header T × E)} {a : α},
      DoomedAuth tL tStar s →
      (a, s') ∈ support
        ((simulateQ (fullImplBaseDFG sm Δ qep sameHdrScheme (Config.auth tStar) corrG) oa).run s) →
      DoomedAuth tL tStar s' := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s s' a' hd hmem; rw [simulateQ_pure] at hmem; exact mem_support_pure_snd hmem ▸ hd
  | query_bind t k ih =>
    intro s s' a' hd hmem
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
    rcases hmem with ⟨⟨u, s₁⟩, h₁, h₂⟩
    rcases t with n | ((q14 | P) | qdf)
    · exact ih u (doomedAuth_oracleImpl (qep := qep) sm hΔ tL tStar (.inl n) hd h₁) h₂
    · exact ih u (doomedAuth_oracleImpl (qep := qep) sm hΔ tL tStar (.inr (.inl q14)) hd h₁) h₂
    · dsimp only [QueryImpl.add_apply, fullImplBaseDFG, oracleImplBaseDFG, oracleImplG, corrImplG] at h₁
      rw [StateT.run_bind, StateT.run_get, pure_bind] at h₁
      split_ifs at h₁ with hcond
      · exact ih u (mem_support_pure_snd h₁ ▸ hd) h₂
      · simp only [StateT.run_bind, StateT.run_set, pure_bind] at h₁
        exact ih u (mem_support_pure_snd h₁ ▸ doomedAuth_afterCorr P hd) h₂
    · exact ih u (doomedAuth_deliverForgeBaseImpl qep tL tStar sm hΔ qdf hd h₁) h₂

private theorem evalDist_runLDFG_eq_pure_false_of_doomed
    {α : Type} (corrG : GS → Party → Bool) (oa : AdvDF α) (s : GS)
    (hdoom : DoomedAuth tL tStar s) :
    𝒟[runLDFG cka prng fs lam Δcka qep tL tStar corrG oa s] = 𝒟[(pure false : ProbComp Bool)] := by
  apply evalDist_bind_eq_pure_false
  rintro ⟨a, s'⟩ hmem
  rw [doomedAuth_not_win (2 + Δcka) tL tStar s'
    (doomedAuth_simulateQ_DFG qep tL tStar (scheme cka prng fs lam) (by omega) corrG oa hdoom hmem)]

theorem abort_step_DF_of_raw {ι : Type} {tspec : OracleSpec.{0, 0} ι} {SR S : Type}
    (isAbort : SR → Bool)
    (impl : QueryImpl ASpecDF (StateT SR (OracleComp (unifSpec + tspec))))
    (tImpl : QueryImpl tspec (StateT S ProbComp))
    (hstep : ∀ t {es es' : SR} {sc sc' : S} {u}, isAbort es = true →
      ((u, es'), sc') ∈ support ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S ProbComp) + tImpl)
        ((impl t).run es)).run sc) → isAbort es' = true)
    {α : Type} (oa : AdvDF α) :
    ∀ {es es' : SR} {sc sc' : S} {a : α}, isAbort es = true →
      ((a, es'), sc') ∈ support ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S ProbComp) + tImpl)
        ((simulateQ impl oa).run es)).run sc) →
      isAbort es' = true := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro es es' sc sc' a' hab hmem
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
    exact hmem.1.2 ▸ hab
  | query_bind t k ih =>
    intro es es' sc sc' a' hab hmem
    rw [simulateQ_query_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
    rcases hmem with ⟨⟨⟨u, es₁⟩, sc₁⟩, h₁, h₂⟩
    exact ih u (hstep t hab h₁) h₂

private theorem evalDist_runRDFG_eq_pure_false_of_abort
    {α : Type} (corrG : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) → Party → Bool)
    (oa : AdvDF α) (es : ESR) (sc : CKA.GameState Γ T) (hab : es.abort = true) :
    𝒟[runRDFG cka prng fs Δcka qep tL tStar corrG oa es sc] = 𝒟[(pure false : ProbComp Bool)] := by
  apply evalDist_bind_eq_pure_false
  rintro ⟨⟨a, es'⟩, sc'⟩ hmem
  have hab' : es'.abort = true :=
    abort_step_DF_of_raw (fun es : ESR => es.abort)
      (implEDFG (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩) (2 + Δcka) qep fs.maxSkip
        (Config.auth tStar) ⟨true, tL, tStar⟩ corrG)
      (CKA.oracleImpl cka Δcka (healEpoch tL))
      (fun t {es es' sc sc' u} hab h₁ => by
        rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
        · dsimp only [implEDFG, coinsE, HAdd.hAdd, Add.add, QueryImpl.add] at h₁
          simp only [StateT.run_lift, simulateQ_bind, QueryImpl.liftTarget, simulateQ_pure,
            StateT.run_bind, StateT.run_pure, MonadAttach.mem_support_bind, support_pure,
            Set.mem_singleton_iff, Prod.ext_iff] at h₁
          rcases h₁ with ⟨_, _, ⟨_, rfl⟩, rfl⟩; exact hab
        all_goals
          dsimp only [implEDFG, transmitE, challE, deliverE, injectE, corrEG, deliverForgeE,
            HAdd.hAdd, Add.add, QueryImpl.add] at h₁
          simp only [hab, Bool.true_or, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind,
            StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h₁
          exact h₁.1.2 ▸ hab) oa hab hmem
  simp [authOut, hab']

/-- Shared LHS `challImpl` evaluation when `cfg.challAllowedIn _ = false`. -/
theorem evalDist_challImpl_bind {cfg : Config M} (hch : ∀ t, cfg.challAllowedIn t = false)
    (P : Party) (m₀ m₁ : M) (r : Option CCoins) (s : GS)
    (contL : Option (Header T × E) × GS → ProbComp Bool) :
    𝒟[((challImpl (scheme cka prng fs lam) (2 + Δcka) qep cfg (P, m₀, m₁, r)).run s) >>= contL] =
      𝒟[contL (none, s)] := by
  dsimp only [challImpl]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hw : s.win = true
  · simp [hw]
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    cases r with
    | none =>
      simp only [samIfNec, StateT.run_monadLift, monadLift_self, StateT.run_bind, bind_assoc, pure_bind]
      cases s.epMgmt (2 + Δcka) qep P false <;> simp [hch, OracleComp.evalDist_bind_const]
    | some c =>
      simp only [samIfNec, StateT.run_monadLift, monadLift_self, StateT.run_bind, pure_bind]
      cases s.epMgmt (2 + Δcka) qep P true <;> simp [hch]

/-- Shared post-`epMgmt` `vSend` coupling for both `transmitE` and `transmitEBucket`. -/
theorem step_transmit_vSend_sync9 (P : Party) (m : M) (r : Option CCoins)
    {s es sc s₁} (hs : Sync9 cka Δcka tL tStar s es sc)
    (hep : es.g.epMgmt (2 + Δcka) qep P r.isSome = some s₁)
    (contL : Option (Header T × E) × GS → ProbComp Bool)
    (contR : (Option (Header T × E) × ESR) × CKA.GameState Γ T → ProbComp Bool)
    (ih' : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' →
      𝒟[contL (u, s')] = 𝒟[contR ((u, es'), sc')])
    (hbad : ∀ l, tL = some l → ∀ coins, r = some coins → es.g.epoch P < l + 2 + Δcka →
      P.sendsIn (es.g.epoch P + 1) = true → l < es.g.epoch P + 1 →
      𝒟[contL (some (send cka prng fs (s.st P) m coins).2,
          (realGS sc s₁).record (2 + Δcka) P (send cka prng fs (s.st P) m coins).1
            ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, (send cka prng fs (s.st P) m coins).2⟩ false)] =
        𝒟[contR ((none, { es with abort := true }), sc)]) :
    𝒟[(match (generalizing := false) r with | none => ($ᵗ CCoins : ProbComp CCoins) | some c => pure c) >>= fun coins =>
        contL (some (send cka prng fs (s.st P) m coins).2,
          (realGS sc s₁).record (2 + Δcka) P (send cka prng fs (s.st P) m coins).1
            ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, (send cka prng fs (s.st P) m coins).2⟩ false)] =
      𝒟[((simulateQ (ckaOracles cka Δcka tL)
        ((do match ← liftH (vSend (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩) s₁ P (es.g.st P) m none r) with
          | none => abortE; return none
          | some (st', c) =>
            modify fun es' =>
              { es' with g := s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ false }
            return some c : EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAState T I)
              (Option (Header T × E))).run es)).run sc) >>= contR] := by
  by_cases hsend : P.sendsIn (es.g.epoch P + 1) = true
  · have hq : ¬qep < es.g.epoch P + 1 := fun hq => by simp [GameState.epMgmt, hsend, hq] at hep
    have hs₁_ep : s₁.epoch P = es.g.epoch P + 1 := by
      unfold GameState.epMgmt at hep; simp only [hsend, hq, ↓reduceIte] at hep
      split_ifs at hep <;> (injection hep with hep; subst hep; simp [GameState.leak])
    have hs₁_idx : s₁.idx P = 0 := by
      unfold GameState.epMgmt at hep; simp only [hsend, hq, ↓reduceIte] at hep
      split_ifs at hep <;> (injection hep with hep; subst hep; simp [GameState.leak])
    have hsend_eq := fun coins => send_new_eq cka prng fs Δcka tL tStar (m := m) (coins := coins) hs hsend
    dsimp only at hsend_eq
    by_cases hloc : isLocal tL Δcka (es.g.epoch P) = true
    · have hvR := vSend_new_local cka prng fs Δcka tL tStar (m := m) (r := r) (s₁ := s₁) hs hsend hloc
      rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hvR]
      simp only [bind_assoc, pure_bind, hs₁_ep, hs₁_idx]
      cases r with
      | none =>
        refine evalDist_bind_congr ($ᵗ CCoins : ProbComp CCoins) _ _ fun coins => ?_
        rw [hsend_eq coins]; exact ih' _ (hs.sync9_send_new prng fs hsend hep coins m false)
      | some coins =>
        simp only [pure_bind]; rw [hsend_eq coins]
        exact ih' _ (hs.sync9_send_new prng fs hsend hep coins m false)
    · have hloc_f := Bool.eq_false_iff.mpr hloc
      obtain ⟨l, htL⟩ : ∃ l, tL = some l := by cases h : tL <;> simp [isLocal, h] at hloc_f ⊢
      have hloc' : es.g.epoch P < l + 2 + Δcka := by simpa [isLocal, htL] using hloc_f
      cases r with
      | none =>
        have hvR := vSend_new_nonlocal_none cka prng fs Δcka tL tStar (m := m) (s₁ := s₁) hs hsend hloc_f
        rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hvR]
        simp only [bind_assoc, pure_bind, hs₁_ep, hs₁_idx]
        refine evalDist_bind_congr _ _ _ fun coins => ?_
        rw [hsend_eq coins]; exact ih' _ (hs.sync9_send_new prng fs hsend hep coins m false)
      | some coins =>
        by_cases hle : es.g.epoch P + 1 ≤ l
        · have hvR := vSend_new_nonlocal_some_le cka prng fs Δcka tL tStar
            (m := m) (coins := coins) (s₁ := s₁) hs htL hsend hle
          rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hvR]
          simp only [pure_bind, hs₁_ep, hs₁_idx]
          rw [hsend_eq coins]; exact ih' _ (hs.sync9_send_new prng fs hsend hep coins m false)
        · have hvR := vSend_new_nonlocal_some_gt cka prng fs Δcka tL tStar
            (m := m) (coins := coins) (s₁ := s₁) hs htL hsend hloc_f (by omega)
          rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hvR]
          simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
          exact hbad l htL coins rfl hloc' hsend (by omega)
  · have hnsend := Bool.eq_false_iff.mpr hsend
    have hs₁_eq : s₁ = es.g := by
      unfold GameState.epMgmt at hep; simp only [hnsend, Bool.false_eq_true, ↓reduceIte] at hep
      split_ifs at hep; injection hep with hep; exact hep.symm
    subst hs₁_eq
    obtain ⟨hsendL, hsendR⟩ := vSend_same_epoch cka prng fs Δcka tL tStar (m := m) (r := r) hs hnsend
    rw [StateT.run_bind, hsendR]
    simp only [hsendL, hs.s_eq.symm, pure_bind, StateT.run_bind, StateT.run_modify,
      StateT.run_pure, simulateQ_pure, OracleComp.evalDist_bind_const]
    exact ih' _ (hs.sync9_send_same hnsend _ m _ false)

/-- Shared post-guard `reveal` coupling for both `corrEG` and `corrEBucketG`. -/
theorem step_corr_reveal_sync9 (P : Party) {s es sc} (hs : Sync9 cka Δcka tL tStar s es sc)
    (contL : Option (PartyState Γ T Sig SS RS) × GS → ProbComp Bool)
    (contR : (Option (PartyState Γ T Sig SS RS) × ESR) × CKA.GameState Γ T → ProbComp Bool)
    (ih' : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' →
      𝒟[contL (u, s')] = 𝒟[contR ((u, es'), sc')])
    (hnall : ∀ l, tL = some l → es.g.epoch P < l + 2 + Δcka →
      sc.allowCorr (healEpoch (some l)) = false →
      𝒟[contL (some (s.st P), s.afterCorr P)] = 𝒟[contR ((none, { es with abort := true }), sc)]) :
    𝒟[contL (some (s.st P), s.afterCorr P)] =
      𝒟[((simulateQ (ckaOracles cka Δcka tL)
        ((liftH ((hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩).reveal es.g P (es.g.st P))).run es >>=
          fun p => (match p.1 with
            | none => do abortE; return none
            | some st => do
              modify fun es' => { es' with g := es.g.afterCorr P }; return some st :
            EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAState T I)
              (Option (PartyState Γ T Sig SS RS))).run p.2)).run sc) >>= contR] := by
  have hγ := hs.γ_eq P
  have hst_eq : realParty (es.g.st P) (s.st P).γ (es.g.st P).root (es.g.st P).vS (es.g.st P).vR = s.st P := by
    rw [hs.s_eq]; rfl
  by_cases hloc : isLocal tL Δcka (es.g.epoch P) = true
  · simp only [hloc, ↓reduceIte] at hγ
    simp only [hooksCKA, hγ, liftH_run, StateT.run_bind, StateT.run_pure, pure_bind, hst_eq,
      StateT.run_modify, simulateQ_pure]
    exact ih' (some (s.st P)) (hs.sync9_corr P)
  · have hloc_f := Bool.eq_false_iff.mpr hloc
    simp only [hloc_f, Bool.false_eq_true, ↓reduceIte] at hγ
    obtain ⟨l, htL⟩ : ∃ l, tL = some l := by cases h : tL <;> simp [isLocal, h] at hloc_f ⊢
    have hloc' : es.g.epoch P < l + 2 + Δcka := by simpa [isLocal, htL] using hloc_f
    have hst_sc : realParty (es.g.st P) (sc.st P) (es.g.st P).root (es.g.st P).vS (es.g.st P).vR = s.st P := by
      rw [hs.s_eq]; simp [realGS, realVP, realParty, hγ]
    by_cases hall : sc.allowCorr (healEpoch (some l)) = true
    · simp only [hooksCKA, hγ, liftH_run, liftC, CKA.corrQuery, ckaOracles, htL, StateT.run_bind,
        StateT.run_lift, simulateQ_bind, simulateQ_query_eq, QueryImpl.add_apply,
        CKA.oracleImpl, CKA.corrImpl, hall, Bool.true_or, ↓reduceIte, StateT.run_get,
        pure_bind, StateT.run_pure, simulateQ_pure, hst_sc, StateT.run_modify, bind_assoc]
      exact ih' (some (s.st P)) (hs.sync9_corr P)
    · have hall_f := Bool.eq_false_iff.mpr hall
      have hfin_f : sc.finished Δcka (healEpoch (some l)) P = false := by
        unfold CKA.GameState.finished
        rw [decide_eq_false_iff_not, hs.sc_epoch l htL P]; simp only [healEpoch]; omega
      simp only [hooksCKA, hγ, liftH_run, liftC, CKA.corrQuery, ckaOracles, htL, StateT.run_bind,
        StateT.run_lift, simulateQ_bind, simulateQ_query_eq, QueryImpl.add_apply,
        CKA.oracleImpl, CKA.corrImpl, hall_f, hfin_f, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, StateT.run_get, pure_bind, StateT.run_pure, simulateQ_pure,
        abortE, StateT.run_modify, bind_assoc]
      exact hnall l htL hloc' hall_f

private theorem inTransit_sync9_facts {s : GS} {es : ESR} {sc : CKA.GameState Γ T}
    {P : Party} {c c' : Header T × E} {rec : Record M (Header T × E)}
    (hs : Sync9 cka Δcka tL tStar s es sc)
    (hin : es.g.inTransit P.other c = some rec) (hhdr : c'.1 = c.1) :
    rec ∈ es.g.trans ∧ rec.pos.sender = P.other ∧ rec.ct = c ∧ rec.pos.epoch = c'.1.1 ∧
      P.sendsIn c'.1.1 = false ∧ c'.1.1 ≤ es.g.epoch P + 1 := by
  obtain ⟨hmem, hsnd, hct⟩ := mem_trans_of_inTransit hin
  obtain ⟨ht_ep, hsnd_sends, hle_snd, _⟩ := hs.trans_inv rec hmem
  have hpos_c : rec.pos.epoch = c'.1.1 := by rw [hhdr, ← hct, ht_ep]
  have hnsend : P.sendsIn c'.1.1 = false := by
    have h1 : P.other.sendsIn c'.1.1 = true := by rw [← hpos_c, ← hsnd]; exact hsnd_sends
    rw [sendsIn_other, Bool.not_eq_true'] at h1; exact h1
  have hle_P1 : c'.1.1 ≤ es.g.epoch P + 1 := by
    have hle_o : c'.1.1 ≤ es.g.epoch P.other := by rw [← hpos_c, ← hsnd]; exact hle_snd
    have hle2 := hs.epoch_le P.other; rw [Party.other_other] at hle2; omega
  exact ⟨hmem, hsnd, hct, hpos_c, hnsend, hle_P1⟩

private theorem step_recv_tail_sync9 (cfg : Config M) {P : Party}
    {stL' : PartyState Γ T Sig SS RS} {stR' : VP (Option Γ) T Sig SS RS}
    {t' i' : ℕ} {m' : M} {skip : Prop} [Decidable skip]
    {s es sc} (hs : Sync9 cka Δcka tL tStar s es sc)
    (contL : Option (RecvResult M) × GS → ProbComp Bool)
    (contR : (Option (RecvResult M) × ESR) × CKA.GameState Γ T → ProbComp Bool)
    (kCom : Option (GameState (VP (Option Γ) T Sig SS RS) M (Header T × E)) →
      EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAState T I) (Option (RecvResult M)))
    (hkCom : ∀ s₁, kCom (some s₁) = (do modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))))
    (ih' : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' → 𝒟[contL (u, s')] = 𝒟[contR ((u, es'), sc')])
    (hAcc : ¬skip → es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ = true →
      ∃ s₁ es' sc',
        ((simulateQ (ckaOracles cka Δcka tL)
          ((commitE (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩) es.g P (es.g.st P) stR' ⟨P.other, t', i'⟩).run es)).run sc) =
          pure ((some s₁, es'), sc') ∧
        Sync9 cka Δcka tL tStar (s.accept P stL' ⟨P.other, t', i'⟩) { es' with g := s₁ } sc') :
    𝒟[((if skip then (pure (some .rejected) : StateT _ ProbComp _)
        else if s.trivial (2 + Δcka) ⟨P.other, t', i'⟩ then do
          set (s.accept P stL' ⟨P.other, t', i'⟩); return some (.accepted t' i' (some m'))
        else do
          if cfg.injectFull t' then set { s with win := true }
          return some .rejected).run s) >>= contL] =
      𝒟[((simulateQ (ckaOracles cka Δcka tL)
        ((if skip then (pure (some .rejected) : EM _ _ _ _ _ _ _ _ _ _)
          else if es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ then
            commitE (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩) es.g P (es.g.st P) stR' ⟨P.other, t', i'⟩ >>= kCom
          else do
            if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
            return some .rejected).run es)).run sc) >>= contR] := by
  have htriv_eq : s.trivial (2 + Δcka) ⟨P.other, t', i'⟩ = es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ := by
    rw [hs.s_eq]; rfl
  by_cases hq : skip
  · simp [hq, ih' (some .rejected) hs]
  · simp only [hq, ↓reduceIte, htriv_eq]
    by_cases htriv : es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ = true
    · obtain ⟨s₁, es', sc', hcom, hsync⟩ := hAcc hq htriv
      simp only [htriv, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind,
        StateT.run_pure, simulateQ_bind, hcom, hkCom, StateT.run_modify, simulateQ_pure]
      exact ih' _ hsync
    · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
      by_cases hfull : cfg.injectFull t' = true
      · simp only [hfull, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure]
        exact ih' (some .rejected) (hs.sync9_win true)
      · simp [hfull, ih' (some .rejected) hs]

/-- Shared `deliver` coupling for both single-target and bucket games. -/
theorem step_deliver_sync9 (cfg : Config M) (hcfg_dw : cfg.deliverWin = false)
    (hk : Hooks (CKA.spec Γ CCoins T I) (CKAState T I) Γ T Sig SS RS M E CCoins (Option Γ) Sig SS RS)
    (tEff : ℕ → ℕ)
    (hcom_eq : commitE hk = commitE (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩))
    (hvRecv_eq : ∀ ctx P vp c rec,
      vRecv hk ctx P vp c rec = vRecv (hooksCKA cka prng fs Δcka ⟨true, tL, tEff c.1.1⟩) ctx P vp c rec)
    (P : Party) (c : Header T × E) {s es sc} (hs : Sync9 cka Δcka tL tStar s es sc)
    (contL : Option (RecvResult M) × GS → ProbComp Bool)
    (contR : (Option (RecvResult M) × ESR) × CKA.GameState Γ T → ProbComp Bool)
    (ih' : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' →
      𝒟[contL (u, s')] = 𝒟[contR ((u, es'), sc')]) :
    𝒟[((deliverImpl (scheme cka prng fs lam) cfg (P, c)).run s) >>= contL] =
      𝒟[(((simulateQ (ckaOracles cka Δcka tL)
        ((deliverE hk fs.maxSkip cfg (P, c)).run es)).run sc) >>= contR)] := by
  dsimp only [deliverImpl, deliverE]
  have hwin : s.win = es.g.win := by rw [hs.s_eq]; rfl
  have hin_eq : s.inTransit P.other c = es.g.inTransit P.other c := by rw [hs.s_eq]; rfl
  have hch_eq : s.chall = es.g.chall := by rw [hs.s_eq]; rfl
  simp only [hs.no_abort, Bool.false_or, hwin, hin_eq, hcfg_dw, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hvRecv_eq, hcom_eq, StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hw : es.g.win = true
  · simp [hw, ih' none hs]
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    cases hin : es.g.inTransit P.other c with
    | none => simp [ih' none hs]
    | some rec =>
      dsimp only
      obtain ⟨hmem, hsnd, hct, hpos_c, hnsend, hle_P1⟩ := inTransit_sync9_facts cka Δcka tL tStar hs hin rfl
      have hTcur := (hs.trans_inv rec hmem).2.2.2
      by_cases hstep : c.1.1 = es.g.epoch P + 1
      · have heq_other : es.g.epoch P + 1 = es.g.epoch P.other :=
          hs.epoch_eq_of_deliver_step hmem hsnd (by rw [hct]; exact hstep)
        obtain ⟨T_t, I_t, hcache, hT_other, hl_msg, hI, hagr⟩ := hs.cka_step P heq_other
        have hcT : c.1.2 = some T_t := by rw [← hct, hTcur (by rw [hsnd]; omega), hsnd, hT_other]
        have hcache' : es.h.cache c.1.1 = some (T_t, I_t) := by rwa [hstep, heq_other]
        obtain ⟨hrcvL, hrcvR⟩ := vRecv_new_honest cka prng fs Δcka tL (tEff c.1.1)
          (rec := some rec) hs hnsend hstep hcT hcache' hI
        dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; simp only [pure_bind]
        cases hfs : fs.receive (fs.initReceiver (prng.up (es.g.st P).root I_t).2) c.1 c.2 with
        | none => simp [ih' (some .rejected) hs]
        | some val =>
          rcases val with ⟨v', i', m'⟩
          have hpos_ep : rec.pos.epoch = es.g.epoch P + 1 := by omega
          have hnsend_pos : P.sendsIn rec.pos.epoch = false := by rwa [hpos_c]
          have hcom := commitE_new cka prng fs Δcka tL tStar
            (prng.up (es.g.st P).root I_t).1 (Function.update (es.g.st P).vR c.1.1 (some v'))
            hs hpos_ep heq_other T_t hl_msg
          have hsync := hs.sync9_accept_new
            (prng.up (es.g.st P).root I_t).1 (Function.update (es.g.st P).vR c.1.1 (some v'))
            hpos_ep heq_other hnsend_pos T_t hagr
          dsimp only at hcom hsync; rw [hpos_c] at hcom hsync
          simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
            simulateQ_bind, hcom, StateT.run_modify, simulateQ_pure, hch_eq]
          exact ih' _ hsync
      · have hle_P : c.1.1 ≤ es.g.epoch P := by omega
        obtain ⟨hrcvL, hrcvR⟩ := vRecv_same_epoch cka prng fs Δcka tL (tEff c.1.1)
          (rec := some rec) hs hnsend hle_P
        dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; simp only [pure_bind]
        cases hv : (es.g.st P).vR c.1.1 with
        | none => simp [ih' (some .rejected) hs]
        | some v =>
          dsimp only
          cases hfs : fs.receive v c.1 c.2 with
          | none => simp [ih' (some .rejected) hs]
          | some val =>
            rcases val with ⟨v', i', m'⟩
            have hcom := commitE_same cka prng fs Δcka tL tStar (P := P)
              (new := { es.g.st P with vR := Function.update (es.g.st P).vR c.1.1 (some v') })
              (pos := rec.pos) (es := es) (sc := sc) rfl
            have hsync := hs.sync9_accept_same (P := P) (pos := rec.pos)
              (Function.update (es.g.st P).vR c.1.1 (some v')) (by omega)
            simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
              simulateQ_bind, hcom, StateT.run_modify, simulateQ_pure, hch_eq]
            exact ih' _ hsync

abbrev InjectDishonestEq (cfg : Config M) (tEff : ℕ → ℕ) (P : Party) (c : Header T × E)
    (s : GS) (es : ESR) (sc : CKA.GameState Γ T)
    (contL : Option (RecvResult M) × GS → ProbComp Bool)
    (contR : (Option (RecvResult M) × ESR) × CKA.GameState Γ T → ProbComp Bool) : Prop :=
  𝒟[((match receive cka prng fs (s.st P) c with
      | none => pure (some .rejected)
      | some (st', t', i', m') =>
        if qep + 1 < t' then pure (some .rejected)
        else if s.trivial (2 + Δcka) ⟨P.other, t', i'⟩ then do
          set (s.accept P st' ⟨P.other, t', i'⟩); pure (some (.accepted t' i' (some m')))
        else if cfg.injectFull t' then do set { s with win := true }; pure (some .rejected)
        else pure (some .rejected) : StateT _ ProbComp _).run s) >>= contL] =
  𝒟[((simulateQ (ckaOracles cka Δcka tL)
    ((do match ← liftH (vRecv (hooksCKA cka prng fs Δcka ⟨true, tL, tEff c.1.1⟩) es.g P (es.g.st P) c none) with
      | none => abortE; return none
      | some none => return some .rejected
      | some (some (st', t', i', m')) =>
        if qep + 1 < t' then return some .rejected
        else if es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ then
          match ← commitE (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩) es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ with
          | none => return none
          | some s₁ => modify fun es' => { es' with g := s₁ }; return some (.accepted t' i' (some m'))
        else if cfg.injectFull t' then do
          modify fun es' => { es' with g := { es'.g with win := true } }; return some .rejected
        else return some .rejected : EM (CKA.spec Γ CCoins T I) (Option Γ) T Sig SS RS M E (CKAState T I)
          (Option (RecvResult M))).run es)).run sc) >>= contR]

/-- Shared `inject` coupling for both single-target and bucket games. -/
theorem step_inject_sync9 (cfg : Config M)
    (hk : Hooks (CKA.spec Γ CCoins T I) (CKAState T I) Γ T Sig SS RS M E CCoins (Option Γ) Sig SS RS)
    (tEff : ℕ → ℕ)
    (hcom_eq : commitE hk = commitE (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩))
    (hvRecv_eq : ∀ ctx P vp c rec,
      vRecv hk ctx P vp c rec = vRecv (hooksCKA cka prng fs Δcka ⟨true, tL, tEff c.1.1⟩) ctx P vp c rec)
    (P : Party) (c : Header T × E) {s es sc} (hs : Sync9 cka Δcka tL tStar s es sc)
    (contL : Option (RecvResult M) × GS → ProbComp Bool)
    (contR : (Option (RecvResult M) × ESR) × CKA.GameState Γ T → ProbComp Bool)
    (ih' : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' →
      𝒟[contL (u, s')] = 𝒟[contR ((u, es'), sc')])
    (hdishon : ∀ (Tn : T),
      (es.g.win || (es.g.inTransit P.other c).isSome || !es.g.safeInj (2 + Δcka)) = false →
      es.g.safeInj (2 + Δcka) = true → P.sendsIn c.1.1 = false → c.1.1 = es.g.epoch P + 1 →
      c.1.2 = some Tn → (∀ Tc Ik, es.h.cache c.1.1 = some (Tc, Ik) → Tc ≠ Tn) →
      (∀ i', es.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = false) →
      InjectDishonestEq cka prng fs Δcka qep tL tStar cfg tEff P c s es sc contL contR) :
    𝒟[((injectImpl (scheme cka prng fs lam) (2 + Δcka) qep cfg (P, c)).run s) >>= contL] =
      𝒟[(((simulateQ (ckaOracles cka Δcka tL)
        ((injectE hk (2 + Δcka) qep cfg (P, c)).run es)).run sc) >>= contR)] := by
  dsimp only [injectImpl, injectE]
  have hwin : s.win = es.g.win := by rw [hs.s_eq]; rfl
  have hin_eq : s.inTransit P.other c = es.g.inTransit P.other c := by rw [hs.s_eq]; rfl
  have hsafe_eq : s.safeInj (2 + Δcka) = es.g.safeInj (2 + Δcka) := by rw [hs.s_eq]; rfl
  simp only [hs.no_abort, Bool.false_or, hwin, hin_eq, hsafe_eq, hvRecv_eq, hcom_eq,
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hcond : (es.g.win || (es.g.inTransit P.other c).isSome || !es.g.safeInj (2 + Δcka)) = true
  · simp [hcond, ih' none hs]
  · have hcond_f := Bool.eq_false_iff.mpr hcond
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    have hsafe : es.g.safeInj (2 + Δcka) = true := by
      cases h : es.g.safeInj (2 + Δcka) <;> simp [h] at hcond_f ⊢
    by_cases hguard : (P.sendsIn c.1.1 || decide (es.g.epoch P + 1 < c.1.1)) = true
    · obtain ⟨hrcvL, hrcvR⟩ := vRecv_guard_true cka prng fs Δcka tL (tEff c.1.1) (rec := none) hs hguard
      dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; simp [ih' (some .rejected) hs]
    · have hnsend : P.sendsIn c.1.1 = false := by cases h : P.sendsIn c.1.1 <;> simp [h] at hguard ⊢
      have hle_P1 : c.1.1 ≤ es.g.epoch P + 1 := by simp [hnsend] at hguard; omega
      by_cases hstep : c.1.1 = es.g.epoch P + 1
      · have htriv_f : ∀ i', es.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = false :=
          fun i' => hs.trivial_false_of_safeInj (P := P) hsafe (by dsimp; omega)
        cases hc2 : c.1.2 with
        | none =>
          obtain ⟨hrcvL, hrcvR⟩ := vRecv_new_none cka prng fs Δcka tL (tEff c.1.1) (rec := none) hs hnsend hstep hc2
          dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; simp [ih' (some .rejected) hs]
        | some Tn =>
          by_cases hhon_ex : ∃ I_t, es.h.cache c.1.1 = some (Tn, I_t)
          · rcases hhon_ex with ⟨I_t, hcache'⟩
            have hle_max : c.1.1 ≤ max (es.g.epoch .A) (es.g.epoch .B) := by
              by_contra hgt; rw [hs.cache_gt c.1.1 (by omega)] at hcache'; nomatch hcache'
            have heq_other : es.g.epoch P + 1 = es.g.epoch P.other := by
              have hle2 := hs.epoch_le P.other; rw [Party.other_other] at hle2
              cases P <;> simp [Party.other] at hle_max hstep hle2 ⊢ <;> omega
            obtain ⟨T_t, I_t', hcache_step, _, _, hI, _⟩ := hs.cka_step P heq_other
            rw [← heq_other, ← hstep, hcache'] at hcache_step
            injection hcache_step with hpair; injection hpair with hT_eq hI_eq; subst hT_eq hI_eq
            obtain ⟨hrcvL, hrcvR⟩ :=
              vRecv_new_honest cka prng fs Δcka tL (tEff c.1.1) (rec := none) hs hnsend hstep hc2 hcache' hI
            dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; simp only [pure_bind]
            cases hfs : fs.receive (fs.initReceiver (prng.up (es.g.st P).root I_t).2) c.1 c.2 with
            | none => simp [ih' (some .rejected) hs]
            | some val =>
              rcases val with ⟨v', i', m'⟩
              exact step_recv_tail_sync9 cka prng fs Δcka tL tStar cfg hs contL contR _ (fun _ => rfl) ih'
                fun _ ht => absurd ht (by simp [htriv_f])
          · have hd := hdishon Tn hcond_f hsafe hnsend hstep hc2
              (fun Tc Ik hc heq => hhon_ex ⟨Ik, heq ▸ hc⟩) htriv_f
            dsimp only [scheme]; dsimp only [InjectDishonestEq] at hd
            refine (congrArg (fun m => 𝒟[(StateT.run m s) >>= contL]) ?_).trans
              (hd.trans (congrArg (fun m =>
                𝒟[((simulateQ (ckaOracles cka Δcka tL) (StateT.run m es)).run sc) >>= contR]) ?_))
            · cases receive cka prng fs (s.st P) c with
              | none => rfl
              | some val => rcases val with ⟨st', t', i', m'⟩; rfl
            · refine congrArg (Bind.bind _) (funext fun x => ?_)
              rcases x with _ | _ | ⟨st', t', i', m'⟩
              · rfl
              · rfl
              · dsimp only
                split_ifs <;> first | rfl | exact congrArg (Bind.bind _) (funext fun o => by cases o <;> rfl)
      · have hle_P : c.1.1 ≤ es.g.epoch P := by omega
        obtain ⟨hrcvL, hrcvR⟩ :=
          vRecv_same_epoch cka prng fs Δcka tL (tEff c.1.1) (rec := none) hs hnsend hle_P
        dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; simp only [pure_bind]
        cases hv : (es.g.st P).vR c.1.1 with
        | none => simp [ih' (some .rejected) hs]
        | some v =>
          dsimp only
          cases hfs : fs.receive v c.1 c.2 with
          | none => simp [ih' (some .rejected) hs]
          | some val =>
            rcases val with ⟨v', i', m'⟩
            exact step_recv_tail_sync9 cka prng fs Δcka tL tStar cfg hs contL contR _ (fun _ => rfl) ih' fun _ _ =>
              ⟨_, _, _, commitE_same cka prng fs Δcka tL tStar (P := P)
                  (new := { es.g.st P with vR := Function.update (es.g.st P).vR c.1.1 (some v') })
                  (pos := ⟨P.other, c.1.1, i'⟩) (es := es) (sc := sc) rfl,
                hs.sync9_accept_same (Function.update (es.g.st P).vR c.1.1 (some v'))
                  (pos := ⟨P.other, c.1.1, i'⟩) hle_P⟩

/-- Shared dishonest-local and dishonest-`ne` branches of `step_inject_sync9`. -/
theorem step_inject_dishonest_local_or_ne_sync9 (cfg : Config M) (tEff : ℕ → ℕ)
    (P : Party) (c : Header T × E) (Tn : T)
    {s es sc} (hs : Sync9 cka Δcka tL tStar s es sc)
    (hnsend : P.sendsIn c.1.1 = false) (hstep : c.1.1 = es.g.epoch P + 1)
    (hc2 : c.1.2 = some Tn) (hhon : ∀ Tc Ik, es.h.cache c.1.1 = some (Tc, Ik) → Tc ≠ Tn)
    (htriv_f : ∀ i', es.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = false)
    (contL : Option (RecvResult M) × GS → ProbComp Bool)
    (contR : (Option (RecvResult M) × ESR) × CKA.GameState Γ T → ProbComp Bool)
    (ih' : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' → 𝒟[contL (u, s')] = 𝒟[contR ((u, es'), sc')])
    (hcase : (cfg.injectFull c.1.1 = true ∧ tEff c.1.1 = c.1.1 ∧
        lastLeakGuessAdmissible (2 + Δcka) tL c.1.1 = true ∧ isLocal tL Δcka (es.g.epoch P) = true) ∨
      (cfg.injectFull c.1.1 = false ∧ c.1.1 ≠ tEff c.1.1)) :
    InjectDishonestEq cka prng fs Δcka qep tL tStar cfg tEff P c s es sc contL contR := by
  unfold InjectDishonestEq
  have htriv_eq : ∀ pos, s.trivial (2 + Δcka) pos = es.g.trivial (2 + Δcka) pos :=
    fun pos => by rw [hs.s_eq]; rfl
  rcases hcase with ⟨hfull, hteff, hvg_c, hloc⟩ | ⟨hfull_f, hne⟩
  · have hs_c : Sync9 cka Δcka tL c.1.1 s es sc := { hs with valid := hvg_c }
    obtain ⟨hrcvL, hrcvR⟩ := vRecv_new_dishonest_tStar_local cka prng fs Δcka tL c.1.1
      (rec := none) hs_c hnsend hstep hc2 hhon rfl hloc
    rw [hteff, hrcvL, StateT.run_bind, hrcvR]; simp only [pure_bind]
    cases fs.receive (fs.initReceiver (prng.up (es.g.st P).root (cka.receive (s.st P).γ Tn).2).2) c.1 c.2 with
    | none => simp [ih' (some .rejected) hs]
    | some val =>
      rcases val with ⟨v', i', m'⟩
      simp only [htriv_eq, htriv_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hqep : qep + 1 < c.1.1
      · simp [hqep, ih' (some .rejected) hs]
      · simp only [hqep, ↓reduceIte, hfull, StateT.run_bind, StateT.run_set, StateT.run_modify,
          pure_bind, StateT.run_pure, simulateQ_pure]
        exact ih' (some .rejected) (hs.sync9_win true)
  · have hrcvR := vRecv_new_dishonest_ne cka prng fs Δcka tL (tEff c.1.1)
      (rec := none) hs hnsend hstep hc2 hhon hne
    rw [StateT.run_bind, hrcvR]; simp only [pure_bind, StateT.run_pure, simulateQ_pure]
    cases hrcvL : receive cka prng fs (s.st P) c with
    | none => simp [ih' (some .rejected) hs]
    | some res =>
      rcases res with ⟨st', t', i', m'⟩
      have ht' := receive_t_eq cka prng fs hrcvL; subst ht'
      simp only [htriv_eq, htriv_f, hfull_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hqep : qep + 1 < c.1.1 <;> simp [hqep, ih' (some .rejected) hs]

/-- Shared `deliverForge` coupling for both single-target and bucket games. -/
theorem step_deliverForge_sync9 (cfg : Config M)
    (hk : Hooks (CKA.spec Γ CCoins T I) (CKAState T I) Γ T Sig SS RS M E CCoins (Option Γ) Sig SS RS)
    (tEff : ℕ → ℕ)
    (hcom_eq : commitE hk = commitE (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩))
    (hvRecv_eq : ∀ ctx P vp c rec,
      vRecv hk ctx P vp c rec = vRecv (hooksCKA cka prng fs Δcka ⟨true, tL, tEff c.1.1⟩) ctx P vp c rec)
    (P : Party) (c c' : Header T × E) {s es sc} (hs : Sync9 cka Δcka tL tStar s es sc)
    (contL : Option (RecvResult M) × GS → ProbComp Bool)
    (contR : (Option (RecvResult M) × ESR) × CKA.GameState Γ T → ProbComp Bool)
    (ih' : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' →
      𝒟[contL (u, s')] = 𝒟[contR ((u, es'), sc')]) :
    𝒟[((deliverForgeBaseImpl (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme cfg
        (P, c, c')).run s) >>= contL] =
      𝒟[(((simulateQ (ckaOracles cka Δcka tL)
        ((deliverForgeE hk (2 + Δcka) qep cfg (P, c, c')).run es)).run sc) >>= contR)] := by
  dsimp only [deliverForgeBaseImpl, deliverForgeE, sameHdrScheme]
  have hwin : s.win = es.g.win := by rw [hs.s_eq]; rfl
  have hin_eq : s.inTransit P.other c = es.g.inTransit P.other c := by rw [hs.s_eq]; rfl
  have hin'_eq : s.inTransit P.other c' = es.g.inTransit P.other c' := by rw [hs.s_eq]; rfl
  have hcomp_eq : ∀ pos, s.comp.contains pos = es.g.comp.contains pos := fun pos => by rw [hs.s_eq]; rfl
  have hbne : (!(c.1 == c'.1)) = (c.1 != c'.1) := rfl
  simp only [hs.no_abort, Bool.false_or, hwin, hin_eq, hin'_eq, hcomp_eq, hbne, hvRecv_eq, hcom_eq,
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hw : es.g.win = true
  · simp [hw, ih' none hs]
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    cases hin : es.g.inTransit P.other c with
    | none => simp [ih' none hs]
    | some rec =>
      dsimp only
      by_cases hguard :
          ((es.g.inTransit P.other c').isSome || es.g.comp.contains rec.pos || (c.1 != c'.1)) = true
      · simp only [hguard, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]; exact ih' none hs
      · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
        have hhdr : c'.1 = c.1 :=
          (bne_eq_false_iff_eq.mp (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hguard)).2).symm
        obtain ⟨hmem, hsnd, hct, hpos_c, hnsend, hle_P1⟩ := inTransit_sync9_facts cka Δcka tL tStar hs hin hhdr
        have hTcur := (hs.trans_inv rec hmem).2.2.2
        have hne_ep : (c'.1.1 != rec.pos.epoch) = false := by rw [bne_eq_false_iff_eq, hpos_c]
        by_cases hstep : c'.1.1 = es.g.epoch P + 1
        · have heq_other : es.g.epoch P + 1 = es.g.epoch P.other :=
            hs.epoch_eq_of_deliver_step hmem hsnd (by rw [hct, ← hhdr]; exact hstep)
          obtain ⟨T_t, I_t, hcache, hT_other, hl_msg, hI, hagr⟩ := hs.cka_step P heq_other
          have hcT : c'.1.2 = some T_t := by rw [hhdr, ← hct, hTcur (by rw [hsnd]; omega), hsnd, hT_other]
          have hcache' : es.h.cache c'.1.1 = some (T_t, I_t) := by rwa [hstep, heq_other]
          obtain ⟨hrcvL, hrcvR⟩ :=
            vRecv_new_honest cka prng fs Δcka tL (tEff c'.1.1) (rec := none) hs hnsend hstep hcT hcache' hI
          dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; simp only [pure_bind]
          cases hfs : fs.receive (fs.initReceiver (prng.up (es.g.st P).root I_t).2) c'.1 c'.2 with
          | none => simp [ih' (some .rejected) hs]
          | some val =>
            rcases val with ⟨v', i', m'⟩; simp only [hne_ep, Bool.or_false]
            exact step_recv_tail_sync9 cka prng fs Δcka tL tStar cfg hs contL contR _ (fun _ => rfl) ih' fun _ _ =>
              ⟨_, _, _, commitE_new cka prng fs Δcka tL tStar (pos := ⟨P.other, c'.1.1, i'⟩)
                  (prng.up (es.g.st P).root I_t).1 (Function.update (es.g.st P).vR c'.1.1 (some v'))
                  hs hstep heq_other T_t hl_msg,
                hs.sync9_accept_new (pos := ⟨P.other, c'.1.1, i'⟩)
                  (prng.up (es.g.st P).root I_t).1 (Function.update (es.g.st P).vR c'.1.1 (some v'))
                  hstep heq_other hnsend T_t hagr⟩
        · have hle_P : c'.1.1 ≤ es.g.epoch P := by omega
          obtain ⟨hrcvL, hrcvR⟩ :=
            vRecv_same_epoch cka prng fs Δcka tL (tEff c'.1.1) (rec := none) hs hnsend hle_P
          dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; simp only [pure_bind]
          cases hv : (es.g.st P).vR c'.1.1 with
          | none => simp [ih' (some .rejected) hs]
          | some v =>
            dsimp only
            cases hfs : fs.receive v c'.1 c'.2 with
            | none => simp [ih' (some .rejected) hs]
            | some val =>
              rcases val with ⟨v', i', m'⟩; simp only [hne_ep, Bool.or_false]
              exact step_recv_tail_sync9 cka prng fs Δcka tL tStar cfg hs contL contR _ (fun _ => rfl) ih' fun _ _ =>
                ⟨_, _, _, commitE_same cka prng fs Δcka tL tStar (P := P)
                    (new := { es.g.st P with vR := Function.update (es.g.st P).vR c'.1.1 (some v') })
                    (pos := ⟨P.other, c'.1.1, i'⟩) (es := es) (sc := sc) rfl,
                  hs.sync9_accept_same (Function.update (es.g.st P).vR c'.1.1 (some v'))
                    (pos := ⟨P.other, c'.1.1, i'⟩) hle_P⟩

private theorem runLDFG_eq_runRDFG_of_sync {α : Type}
    (corrG : ∀ {St : Type}, GameState St M (Header T × E) → Party → Bool)
    (hcorrG : ∀ (sc : CKA.GameState Γ T)
      (g : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E)) (P : Party),
      corrG (realGS sc g) P = corrG g P)
    (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    {s es sc} (hs : Sync9 cka Δcka tL tStar s es sc) :
    𝒟[runLDFG cka prng fs lam Δcka qep tL tStar corrG oa s] =
      𝒟[runRDFG cka prng fs Δcka qep tL tStar corrG oa es sc] := by
  induction oa using OracleComp.inductionOn generalizing s es sc with
  | pure a =>
    simp only [runLDFG, runRDFG, simulateQ_pure, StateT.run_pure, pure_bind]
    have hwin : s.win = es.g.win := by rw [hs.s_eq]; rfl
    have hok : authLosingConditionsAvoided (2 + Δcka) tL tStar s =
        authLosingConditionsAvoided (2 + Δcka) tL tStar es.g := by rw [hs.s_eq]; rfl
    simp [authOut, hs.no_abort, hwin, hok]
  | query_bind t k ih =>
    have hqL : runLDFG cka prng fs lam Δcka qep tL tStar corrG (query (spec := ASpecDF) t >>= k) s =
        (((fullImplBaseDFG (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme
          (Config.auth tStar) corrG t).run s) >>=
          fun res => runLDFG cka prng fs lam Δcka qep tL tStar corrG (k res.1) res.2) := by
      simp [runLDFG, StateT.run_bind]
    have hqR : runRDFG cka prng fs Δcka qep tL tStar corrG (query (spec := ASpecDF) t >>= k) es sc =
        (((simulateQ (ckaOracles cka Δcka tL)
          ((implEDFG (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩)
            (2 + Δcka) qep fs.maxSkip (Config.auth tStar) ⟨true, tL, tStar⟩ corrG t).run es)).run sc) >>=
          fun res => runRDFG cka prng fs Δcka qep tL tStar corrG (k res.1.1) res.1.2 res.2) := by
      simp [runRDFG, ckaOracles, StateT.run_bind]
    change 𝒟[runLDFG cka prng fs lam Δcka qep tL tStar corrG (query (spec := ASpecDF) t >>= k) s] =
      𝒟[runRDFG cka prng fs Δcka qep tL tStar corrG (query (spec := ASpecDF) t >>= k) es sc]
    rw [hqL, hqR]
    have ih' : ∀ u {s' es' sc'}, Sync9 cka Δcka tL tStar s' es' sc' →
        𝒟[runLDFG cka prng fs lam Δcka qep tL tStar corrG (k u) s'] =
          𝒟[runRDFG cka prng fs Δcka qep tL tStar corrG (k u) es' sc'] := fun u {_ _ _} hs' => ih u hs'
    rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · exact step_coins cka n (fun u => ih' u hs)
    · dsimp only [QueryImpl.add_apply, fullImplBaseDFG, oracleImplBaseDFG, oracleImplG, implEDFG]
      by_cases hw : es.g.win = true
      · have hwin : s.win = true := by rw [hs.s_eq]; exact hw
        dsimp only [transmitImpl, transmitE]; simp [hs.no_abort, hw, hwin, ih' none hs]
      · have hw_f := Bool.eq_false_iff.mpr hw
        rw [transmitImpl_run_eq cka prng fs lam Δcka qep tL tStar hs hw_f]; dsimp only [transmitE]
        simp only [hs.no_abort, hw_f, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
        cases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with
        | none =>
          simp only [pure_bind, StateT.run_pure, simulateQ_pure, OracleComp.evalDist_bind_const]
          exact ih' none hs
        | some s₁ =>
          have hs₁_st : s₁.st = es.g.st := by
            unfold GameState.epMgmt at hep
            split_ifs at hep <;> (injection hep with hep; subst hep; simp [GameState.leak])
          dsimp only
          by_cases hld : (Policy.mk true tL tStar).leakDoom es.g s₁ = true
          · simp only [hld, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify, pure_bind,
              StateT.run_pure, simulateQ_pure]
            rw [evalDist_runRDFG_eq_pure_false_of_abort cka prng fs Δcka qep tL tStar corrG
              (k none) { es with abort := true } sc rfl]
            refine evalDist_bind_eq_pure_false _ _ fun coins _ =>
              evalDist_runLDFG_eq_pure_false_of_doomed cka prng fs lam Δcka qep tL tStar corrG _ _
                (hs.doomed_of_leakDoom_epMgmt hw_f hep hld _ m _ false)
          · simp only [hld, Bool.false_eq_true, ↓reduceIte, hs₁_st, pure_bind]
            refine (step_transmit_vSend_sync9 cka prng fs Δcka qep tL tStar P m r hs hep
              (fun res => runLDFG cka prng fs lam Δcka qep tL tStar corrG (k res.1) res.2)
              (fun res => runRDFG cka prng fs Δcka qep tL tStar corrG (k res.1.1) res.1.2 res.2)
              ih' fun l htL coins hr hloc' hsend hgt =>
                (evalDist_runLDFG_eq_pure_false_of_doomed cka prng fs lam Δcka qep tL tStar corrG _ _
                  (hs.doomed4_of_sendBad_gt htL hloc' hsend (hr ▸ hep) (Bool.eq_false_iff.mpr hld) hgt
                    _ m _ false)).trans
                  (evalDist_runRDFG_eq_pure_false_of_abort cka prng fs Δcka qep tL tStar corrG
                    (k none) { es with abort := true } sc rfl).symm).trans ?_
            refine congrArg (fun m => 𝒟[(StateT.run (simulateQ _ (StateT.run m es)) sc) >>= _]) ?_
            refine congrArg (Bind.bind _) (funext fun x => ?_); rcases x with _ | ⟨st', c'⟩ <;> rfl
    · dsimp only [QueryImpl.add_apply, fullImplBaseDFG, oracleImplBaseDFG, oracleImplG, implEDFG]
      rw [evalDist_challImpl_bind cka prng fs lam Δcka qep (fun _ => rfl) P m₀ m₁ r s]
      dsimp only [challE, Config.auth]
      simp only [hs.no_abort, Bool.false_or, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hw : es.g.win = true
      · simp [hw, ih' none hs]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
        cases es.g.epMgmt (2 + Δcka) qep P r.isSome <;> simp [ih' none hs]
    · exact step_deliver_sync9 cka prng fs lam Δcka tL tStar (Config.auth tStar) rfl
        (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩) (fun _ => tStar) rfl (fun _ _ _ _ _ => rfl)
        P c hs _ _ ih'
    · exact step_inject_sync9 cka prng fs lam Δcka qep tL tStar (Config.auth tStar)
        (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩) (fun _ => tStar) rfl (fun _ _ _ _ _ => rfl)
        P c hs _ _ ih' fun Tn hcond_f hsafe hnsend hstep hc2 hhon htriv_f => by
          by_cases htStar : c.1.1 = tStar
          · by_cases hloc : isLocal tL Δcka (es.g.epoch P) = true
            · exact step_inject_dishonest_local_or_ne_sync9 cka prng fs Δcka qep tL tStar
                (Config.auth tStar) (fun _ => tStar) P c Tn hs hnsend hstep hc2 hhon htriv_f _ _ ih'
                (Or.inl ⟨by simp [Config.auth, htStar], htStar.symm, htStar ▸ hs.valid, hloc⟩)
            · unfold InjectDishonestEq
              have hd4 : Doomed4 tL s :=
                (hs.doomed4_or_local_of_safeInj_tStar (P := P) hsafe (by omega)).resolve_left hloc
              have hrcvR := vRecv_new_dishonest_tStar_nonlocal cka prng fs Δcka tL tStar
                (rec := none) hs hnsend hstep hc2 hhon htStar (Bool.eq_false_iff.mpr hloc)
              rw [StateT.run_bind, hrcvR]
              simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
              have hR := evalDist_runRDFG_eq_pure_false_of_abort cka prng fs Δcka qep tL tStar corrG
                (k none) { es with abort := true } sc rfl
              have hrun := evalDist_runLDFG_eq_pure_false_of_doomed cka prng fs lam Δcka qep tL tStar
                corrG (query (spec := ASpecDF) (Sum.inr (Sum.inl (Sum.inl (Sum.inr (P, c))))) >>= k)
                s (Or.inr (Or.inr (Or.inr hd4)))
              have hwin : s.win = es.g.win := by rw [hs.s_eq]; rfl
              have hin_eq : s.inTransit P.other c = es.g.inTransit P.other c := by rw [hs.s_eq]; rfl
              have hsafe_eq : s.safeInj (2 + Δcka) = es.g.safeInj (2 + Δcka) := by rw [hs.s_eq]; rfl
              rw [hqL] at hrun
              dsimp only [QueryImpl.add_apply, fullImplBaseDFG, oracleImplBaseDFG, oracleImplG,
                injectImpl, scheme] at hrun
              simp only [hwin, hin_eq, hsafe_eq, StateT.run_bind, StateT.run_get, pure_bind,
                hcond_f, Bool.false_eq_true, ↓reduceIte] at hrun
              refine (congrArg (fun m => 𝒟[(StateT.run m s) >>= _]) ?_).trans (hrun.trans hR.symm)
              cases receive cka prng fs (s.st P) c with
              | none => rfl | some val => rcases val with ⟨st', t', i', m'⟩; rfl
          · exact step_inject_dishonest_local_or_ne_sync9 cka prng fs Δcka qep tL tStar
              (Config.auth tStar) (fun _ => tStar) P c Tn hs hnsend hstep hc2 hhon htriv_f _ _ ih'
              (Or.inr ⟨by simp [Config.auth, beq_false_of_ne htStar], htStar⟩)
    · dsimp only [QueryImpl.add_apply, fullImplBaseDFG, oracleImplBaseDFG, oracleImplG, implEDFG,
        corrImplG, corrEG]
      have hwin : s.win = es.g.win := by rw [hs.s_eq]; rfl
      have hca : corrG s P = corrG es.g P := by rw [hs.s_eq]; exact hcorrG sc es.g P
      simp only [hs.no_abort, Bool.false_or, hwin, hca, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hguard : (es.g.win || !corrG es.g P) = true
      · simp [hguard, ih' none hs]
      · simp only [hguard, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind]
        have hwin_f : es.g.win = false := by cases hw : es.g.win <;> simp [hw] at hguard ⊢
        by_cases hd : ((Policy.mk true tL tStar).leakDoom es.g (es.g.afterCorr P) ||
            (Policy.mk true tL tStar).corrDoom es.g P) = true
        · simp only [hd, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify, pure_bind,
            StateT.run_pure, simulateQ_pure]
          exact (evalDist_runLDFG_eq_pure_false_of_doomed cka prng fs lam Δcka qep tL tStar corrG _ _
            (hs.doomed_of_corr_doom hwin_f hd)).trans
            (evalDist_runRDFG_eq_pure_false_of_abort cka prng fs Δcka qep tL tStar corrG
              (k none) { es with abort := true } sc rfl).symm
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
          have hld : (Policy.mk true tL tStar).leakDoom es.g (es.g.afterCorr P) = false := by
            cases h : (Policy.mk true tL tStar).leakDoom es.g (es.g.afterCorr P) <;> simp [h] at hd ⊢
          have hcd : (Policy.mk true tL tStar).corrDoom es.g P = false := by
            cases h : (Policy.mk true tL tStar).corrDoom es.g P <;> simp [h] at hd ⊢
          exact step_corr_reveal_sync9 cka prng fs Δcka tL tStar P hs
            (fun res => runLDFG cka prng fs lam Δcka qep tL tStar corrG (k res.1) res.2)
            (fun res => runRDFG cka prng fs Δcka qep tL tStar corrG (k res.1.1) res.1.2 res.2)
            ih' fun l htL hloc' hall_f =>
              False.elim (by simp only [healEpoch] at hall_f; rw [hs.allowCorr_of_corr htL hloc' hld hcd] at hall_f; cases hall_f)
    · exact step_deliverForge_sync9 cka prng fs lam Δcka qep tL tStar (Config.auth tStar)
        (hooksCKA cka prng fs Δcka ⟨true, tL, tStar⟩) (fun _ => tStar) rfl (fun _ _ _ _ _ => rfl)
        P c c' hs _ _ ih'

/-- Shared CKA-init coupling for `lemma9_df`, `lemma9_df_paper`, and `lemma9_df_bucket_gen`. -/
theorem lemma9_df_init_core {SR : Type} (hc : cka.Correct)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL tStar = true)
    (lhs : KR → KC → ProbComp Bool)
    (mkR : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I) → SR)
    (implR : QueryImpl ASpecDF (StateT SR (OracleComp (unifSpec + CKA.spec Γ CCoins T I))))
    (outR : SR → Bool) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hstep : ∀ kr kc (sc : CKA.GameState Γ T)
      (es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)),
      Sync9 cka Δcka tL tStar (initState (scheme cka prng fs lam) (kr, kc) false) es sc →
      𝒟[lhs kr kc] =
        𝒟[((simulateQ (ckaOracles cka Δcka tL) ((simulateQ implR A).run (mkR es))).run sc) >>=
          fun res => pure (outR res.1.2)]) :
    𝒟[$ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc => lhs kr kc] =
      𝒟[CKA.branch cka Δcka (healEpoch tL) false (show CKA.AdversaryComp Γ CCoins T I Bool from do
        let (vs, h) ← (initCKA cka prng fs lam ⟨true, tL, tStar⟩).run {}
        match vs with
        | none => return false
        | some (vA, vB) =>
          let g : Ctx (Option Γ) T Sig SS RS M E :=
            { st := fun P => match P with | .A => vA | .B => vB, b := false }
          let res ← (simulateQ implR A).run (mkR { g := g, h := h })
          return outR res.2)] := by
  cases htL : tL with
  | none =>
    subst htL; unfold CKA.branch initCKA
    simp only [StateT.run'_eq, StateT.run_bind, StateT.run_lift, StateT.run_pure,
      pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, simulateQ_sampleT_run, map_bind]
    symm
    refine (evalDist_bind_congr ($ᵗ KC) _ (fun _ => $ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc => lhs kr kc) ?_).trans
      (OracleComp.evalDist_bind_const ($ᵗ KC) _)
    intro kc_ext
    refine evalDist_bind_congr _ _ _ fun kr => evalDist_bind_congr _ _ _ fun kc => ?_
    symm
    refine (hstep kr kc _ _ (sync9_init_none cka prng fs lam Δcka tStar hc hvg kr kc kc_ext)).trans ?_
    simp only [ckaOracles, bind_pure_comp, map_pure]; rfl
  | some l =>
    subst htL; unfold CKA.branch initCKA
    simp only [StateT.run'_eq, StateT.run_bind, StateT.run_lift, StateT.run_pure,
      pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, simulateQ_sampleT_run, map_bind]
    rw [OracleComp.evalDist_bind_bind_swap ($ᵗ KR) ($ᵗ KC)]
    refine evalDist_bind_congr _ _ _ fun kc => evalDist_bind_congr _ _ _ fun kr => ?_
    refine (hstep kr kc _ _ (Sync9.sync9_init prng fs lam hc hvg kr kc)).trans ?_
    simp only [ckaOracles, bind_pure_comp, map_pure]; rfl

theorem lemma9_dfG (hc : cka.Correct) (tL : Option ℕ) (t : ℕ)
    (corrG : ∀ {St : Type}, GameState St M (Header T × E) → Party → Bool)
    (hcorrG : ∀ (sc : CKA.GameState Γ T)
      (g : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E)) (P : Party),
      corrG (realGS sc g) P = corrG g P)
    (implR : QueryImpl ASpecDF (StateT ESR (OracleComp (unifSpec + CKA.spec Γ CCoins T I))))
    (himpl : implEDFG (hooksCKA cka prng fs Δcka ⟨true, tL, t⟩) (2 + Δcka) qep fs.maxSkip
      (Config.auth t) ⟨true, tL, t⟩ corrG = implR)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[do
        let k ← ($ᵗ (KR × KC) : ProbComp (KR × KC))
        let (_, s) ←
          (simulateQ (fullImplBaseDFG (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme
            (Config.auth t) corrG) A).run (initState (scheme cka prng fs lam) k false)
        return s.win && authLosingConditionsAvoided (2 + Δcka) tL t s] {true} ≤
      𝒟[CKA.branch cka Δcka (healEpoch tL) false ((do
        let (vs, h) ← (initCKA cka prng fs lam ⟨true, tL, t⟩).run {}
        match vs with
        | none => return false
        | some (vA, vB) =>
          let g : Ctx (Option Γ) T Sig SS RS M E :=
            { st := fun P => match P with | .A => vA | .B => vB, b := false }
          let res ← (simulateQ implR A).run { g := g, h := h }
          return authOut (2 + Δcka) ⟨true, tL, t⟩ res.2) :
          CKA.AdversaryComp Γ CCoins T I Bool)] {true} := by
  subst himpl
  by_cases hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true
  · apply le_of_eq; congr 1
    rw [bind_sample_prod]
    exact lemma9_df_init_core cka prng fs lam Δcka tL t hc hvg _ id _ _ A fun kr kc sc es hs =>
      runLDFG_eq_runRDFG_of_sync cka prng fs lam Δcka qep tL t corrG hcorrG A hs
  · have hvg_f := Bool.eq_false_iff.mpr hvg
    have hzero : 𝒟[do
        let k ← ($ᵗ (KR × KC) : ProbComp (KR × KC))
        let (_, s) ←
          (simulateQ (fullImplBaseDFG (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme
            (Config.auth t) corrG) A).run (initState (scheme cka prng fs lam) k false)
        return s.win && authLosingConditionsAvoided (2 + Δcka) tL t s] {true} = 0 := by
      simp only [← bind_assoc]
      exact evalDist_true_eq_zero_of_support _ _ fun _ _ => by simp [authLosingConditionsAvoided, hvg_f]
    rw [hzero]; exact zero_le

end UnifiedSteps

/-- Bounds `forgeGuessedAdvantage` at `(tL, t)` by the real-world CKA branch of `redCKAAuthDF`. -/
theorem lemma9_df (hc : cka.Correct) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    forgeGuessedAdvantage (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme tL t A ≤
      𝒟[CKA.branch cka Δcka (healEpoch tL) false
        (redCKAAuthDF cka prng fs lam Δcka qep tL t A)] {true} := by
  have hfull : fullImplBaseDF (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme (Config.auth t) =
      fullImplBaseDFG (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme (Config.auth t)
        (fun s P => s.corrAllowed P) := by
    funext q; rcases q with _ | (((((_ | _) | _) | _) | _) | _) <;> rfl
  have himpl : implEDFG (hooksCKA cka prng fs Δcka ⟨true, tL, t⟩) (2 + Δcka) qep fs.maxSkip
      (Config.auth t) ⟨true, tL, t⟩ (fun s P => s.corrAllowed P) =
      implEDF (hooksCKA cka prng fs Δcka ⟨true, tL, t⟩) (2 + Δcka) qep fs.maxSkip
        (Config.auth t) ⟨true, tL, t⟩ := by
    funext q; rcases q with _ | (((((_ | _) | _) | _) | _) | _) <;> rfl
  have h := lemma9_dfG cka prng fs lam Δcka qep hc tL t (fun s P => s.corrAllowed P) (fun _ _ _ => rfl)
    _ himpl A
  refine le_trans (le_of_eq (congrArg (fun p => 𝒟[p] {true}) ?_))
    (le_trans h (le_of_eq (congrArg (fun adv => 𝒟[CKA.branch cka Δcka (healEpoch tL) false adv] {true}) ?_)))
  · unfold forgeGameGuessed runBaseDF; rw [hfull]; simp only [bind_assoc]
  · unfold redCKAAuthDF authSimDF engRunDF
    simp only [bind_assoc]; congr 1; funext ⟨vs, h⟩
    rcases vs with _ | ⟨vA, vB⟩
    · simp
    · simp only [pure_bind, bind_assoc]; rfl

end AuthL9DF

/-! ## Stage-2 bucket game -/

@[expose] def partyPar : Party → Bool
  | .A => false
  | .B => true

@[simp] theorem partyPar_A : partyPar .A = false := rfl
@[simp] theorem partyPar_B : partyPar .B = true := rfl

/-- Membership of epoch `t` in the Stage-2 `(tL, par)` bucket (`3 + Δcka` healing gap and sender
parity `par`). -/
@[expose] def inStage2Bucket (Δcka : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) : Bool :=
  lastLeakGuessAdmissible (3 + Δcka) tL t && (partyPar (Party.senderOf t) == par)

@[expose] def bucketAuthCfg {Msg : Type} (Δcka : ℕ) (tL : Option ℕ) (par : Bool) : Config Msg where
  deliverWin := false
  injectFull t' := inStage2Bucket Δcka tL par t'
  challAllowedIn _ := false
  challMsg _ := none

@[expose] def dfQueryTargetEpoch {St Msg Coins C : Type} (ctEpoch : C → ℕ) :
    (unifSpec + specDF St Msg Coins C).Domain → Option ℕ
  | .inr (.inl (.inl (.inr (_, c)))) => some (ctEpoch c)
  | .inr (.inr (_, _, c')) => some (ctEpoch c')
  | _ => none

@[expose] def withWinEpDF {M : Type → Type} [Monad M] {St Msg Coins C S : Type}
    (ctEpoch : C → ℕ) (hasWin : S → Bool)
    (impl : QueryImpl (unifSpec + specDF St Msg Coins C) (StateT S M)) :
    QueryImpl (unifSpec + specDF St Msg Coins C) (StateT (S × Option ℕ) M) :=
  fun q => StateT.mk fun ⟨s, winEp⟩ => do
    let (r, s') ← (impl q).run s
    let winEp' := if !hasWin s && hasWin s' then dfQueryTargetEpoch ctEpoch q else winEp
    pure (r, (s', winEp'))

section BucketGame

variable {Key St Msg Coins : Type} {T E : Type} [DecidableEq Msg] [DecidableEq T] [DecidableEq E]

@[expose] def fullImplBaseDFBucketG (sm : SMScheme Key St Msg Coins (Header T × E)) (Δcka qep : ℕ)
    [SampleableType Coins] (sameHdr : (Header T × E) → (Header T × E) → Bool)
    (tL : Option ℕ) (par : Bool)
    (corrG : GameState St Msg (Header T × E) → Party → Bool) :
    QueryImpl (unifSpec + specDF St Msg Coins (Header T × E))
      (StateT (GameState St Msg (Header T × E) × Option ℕ) ProbComp) :=
  withWinEpDF (fun c => c.1.1) GameState.win
    (AuthL9DF.fullImplBaseDFG sm (2 + Δcka) qep sameHdr (bucketAuthCfg Δcka tL par) corrG)

def fullImplBaseDFBucket (sm : SMScheme Key St Msg Coins (Header T × E)) (Δcka qep : ℕ)
    [SampleableType Coins] (sameHdr : (Header T × E) → (Header T × E) → Bool)
    (tL : Option ℕ) (par : Bool) :
    QueryImpl (unifSpec + specDF St Msg Coins (Header T × E))
      (StateT (GameState St Msg (Header T × E) × Option ℕ) ProbComp) :=
  withWinEpDF (fun c => c.1.1) GameState.win
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (GameState St Msg (Header T × E)) ProbComp) +
      (oracleImpl sm (2 + Δcka) qep (bucketAuthCfg Δcka tL par) +
        deliverForgeBaseImpl sm (2 + Δcka) qep sameHdr (bucketAuthCfg Δcka tL par)))

/-- Single-win Stage-2 `(tL, par)` bucket authenticity game. -/
def forgeGameBucket (sm : SMScheme Key St Msg Coins (Header T × E)) (Δcka qep : ℕ)
    [SampleableType Key] [SampleableType Coins]
    (sameHdr : (Header T × E) → (Header T × E) → Bool) (tL : Option ℕ) (par : Bool)
    (B : AdversaryDF St Msg Coins (Header T × E)) : ProbComp Bool := do
  let k ← $ᵗ Key
  let (_, (s, winEp)) ←
    (simulateQ (fullImplBaseDFBucket sm Δcka qep sameHdr tL par) B).run (initState sm k false, none)
  return match winEp with
    | none => false
    | some tWin => s.win && authLosingConditionsAvoided (2 + Δcka) tL tWin s

noncomputable def forgeBucketAdvantage (sm : SMScheme Key St Msg Coins (Header T × E))
    (Δcka qep : ℕ) [SampleableType Key] [SampleableType Coins]
    (sameHdr : (Header T × E) → (Header T × E) → Bool) (tL : Option ℕ) (par : Bool)
    (B : AdversaryDF St Msg Coins (Header T × E)) : ℝ≥0∞ :=
  𝒟[forgeGameBucket sm Δcka qep sameHdr tL par B] {true}

end BucketGame

section BucketEngine

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]

/-- CKA hooks for the Stage-2 `(tL, par)` bucket: identical to `hooksCKA ... ⟨true, tL, 0⟩`
except `startRecv` tests forged headers at every epoch `t` in `inStage2Bucket Δcka tL par`. -/
@[expose] def hooksCKABucket (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (tL : Option ℕ) (par : Bool) :
    Hooks (CKA.spec Γ CCoins T I) (CKAState T I) Γ T Sig SS RS M E CCoins
      (Option Γ) Sig SS RS where
  startSend := (hooksCKA cka prng fs Δcka ⟨true, tL, 0⟩).startSend
  startRecv _ _ t γv σ Tn := do
    let honest := match (← get).cache t with
      | some (Tc, Ik) => if Tc = Tn then some Ik else none
      | none => none
    match honest with
    | some Ik =>
      let p := prng.up σ Ik
      return some (some (γv.map fun γ => (cka.receive γ Tn).1, p.1, fs.initReceiver p.2))
    | none =>
      if inStage2Bucket Δcka tL par t then
        match γv with
        | some γ =>
          let k := cka.receive γ Tn
          let p := prng.up σ k.2
          return some (some (some k.1, p.1, fs.initReceiver p.2))
        | none => return none
      else return some none
  fsSend := (hooksCKA cka prng fs Δcka ⟨true, tL, 0⟩).fsSend
  fsRecv := (hooksCKA cka prng fs Δcka ⟨true, tL, 0⟩).fsRecv
  commit := (hooksCKA cka prng fs Δcka ⟨true, tL, 0⟩).commit
  reveal := (hooksCKA cka prng fs Δcka ⟨true, tL, 0⟩).reveal

/-- Bucket engine `transmit` oracle (no target-specific `leakDoom` check). -/
@[expose] def transmitEBucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) (Δ qep : ℕ) :
    QueryImpl ((Party × M × Option CCoins) →ₒ Option (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  fun ⟨P, m, r⟩ => do
    let es ← get
    if es.abort || es.g.win then return none
    match es.g.epMgmt Δ qep P r.isSome with
    | none => return none
    | some s₁ =>
      match ← liftH (vSend hk s₁ P (s₁.st P) m none r) with
      | none => abortE; return none
      | some (st', c) =>
        modify fun es =>
          { es with g := s₁.record Δ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ false }
        return some c

/-- Bucket engine `chall` oracle (always returns `none` in authenticity games). -/
@[expose] def challEBucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type} :
    QueryImpl ((Party × M × M × Option CCoins) →ₒ Option (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  fun _ => pure none

@[expose] def corrEBucketG {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (corrG : GameState (VP Γv T Sv SSv RSv) M (Header T × E) → Party → Bool) :
    QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun P => do
  let es ← get
  if es.abort || es.g.win || !(corrG es.g P) then return none
  let s₁ := es.g.afterCorr P
  match ← liftH (hk.reveal es.g P (es.g.st P)) with
  | none => abortE; return none
  | some st => modify fun es => { es with g := s₁ }; return some st

@[expose] def implEDFBucketRawG {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M)
    (corrG : GameState (VP Γv T Sv SSv RSv) M (Header T × E) → Party → Bool) :
    QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  let i₀ : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS) := coinsE
  let i₂ : QueryImpl ((Party × M × M × Option CCoins) →ₒ Option (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) := challEBucket
  HAdd.hAdd i₀
    (HAdd.hAdd
      (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (transmitEBucket hk Δ qep) i₂)
        (deliverE hk maxSkip cfg)) (injectE hk Δ qep cfg)) (corrEBucketG hk corrG))
      (deliverForgeE hk Δ qep cfg))

@[expose] def implEDFBucketG {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M)
    (corrG : GameState (VP Γv T Sv SSv RSv) M (Header T × E) → Party → Bool) :
    QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (StateT (EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × Option ℕ) (TComp tspec)) :=
  withWinEpDF (fun c => c.1.1) (fun es => es.g.win) (implEDFBucketRawG hk Δ qep maxSkip cfg corrG)

/-- Bucket engine `corr` oracle under standard `corrAllowed`. -/
@[expose] def corrEBucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) :
    QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun P => do
  let es ← get
  if es.abort || es.g.win || !(es.g.corrAllowed P) then return none
  let s₁ := es.g.afterCorr P
  match ← liftH (hk.reveal es.g P (es.g.st P)) with
  | none =>
    abortE
    return none
  | some st =>
    modify fun es => { es with g := s₁ }
    return some st

/-- Underlying 6-oracle `DeliverForge` bucket engine implementation on `EState`. -/
@[expose] def implEDFBucketRaw {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) :
    QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  let i₀ : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS) := coinsE
  let i₁ : QueryImpl ((Party × M × Option CCoins) →ₒ Option (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) := transmitEBucket hk Δ qep
  let i₂ : QueryImpl ((Party × M × M × Option CCoins) →ₒ Option (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) := challEBucket
  let i₃ : QueryImpl ((Party × (Header T × E)) →ₒ Option (RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := deliverE hk maxSkip cfg
  let i₄ : QueryImpl ((Party × (Header T × E)) →ₒ Option (RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := injectE hk Δ qep cfg
  let i₅ : QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS))
      (EM tspec Γv T Sv SSv RSv M E HS) := corrEBucket hk
  let iSpec : QueryImpl (spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
    HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd i₁ i₂) i₃) i₄) i₅
  let iDf : QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
    deliverForgeE hk Δ qep cfg
  HAdd.hAdd i₀ (HAdd.hAdd iSpec iDf)

/-- Extended 6-oracle `DeliverForge` bucket engine implementation on `EState × Option ℕ`. -/
@[expose] def implEDFBucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) :
    QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (StateT (EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × Option ℕ) (TComp tspec)) :=
  withWinEpDF (fun c => c.1.1) (fun es => es.g.win) (implEDFBucketRaw hk Δ qep maxSkip cfg)

/-- Run an extended `AdversaryDF` in the bucket engine (`implEDFBucket`). -/
@[expose] def engRunDFBucket {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS)
    (b : Bool) (A : AdversaryDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) :
    TComp tspec (Option (Bool × (EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × Option ℕ))) := do
  let (vs, h) ← init.run h₀
  match vs with
  | none => return none
  | some (vA, vB) =>
    let g : Ctx Γv T Sv SSv RSv M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := b }
    let res ← (simulateQ (implEDFBucket hk Δ qep maxSkip cfg) A).run ({ g := g, h := h }, none)
    return some res

/-- Bucket authenticity outcome at the recorded winning epoch `winEp`. -/
@[expose] def authOutBucket {VPt M C HS : Type} [DecidableEq M] (Δ : ℕ) (tL : Option ℕ)
    (st : EState VPt M C HS × Option ℕ) : Bool :=
  match st.2 with
  | none => false
  | some tWin => authOut Δ ⟨true, tL, tWin⟩ st.1

/-- Stage-2 `(tL, par)` bucket CKA authenticity reduction `B_cka_u` (non-paper `corrAllowed`). -/
@[expose] def redCKAAuthDFBucket (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    CKA.Adversary Γ CCoins T I :=
  show CKA.AdversaryComp Γ CCoins T I Bool from do
  let r ← engRunDFBucket (hooksCKABucket cka prng fs Δcka tL par)
    (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
    (initCKA cka prng fs lam ⟨true, tL, 0⟩) {} false A
  return match r with
    | none => false
    | some (_, st) => authOutBucket (2 + Δcka) tL st

section BucketProof

set_option linter.unusedSectionVars false

open CryptoGames.SM.Construction.AuthL9

local notation "ASpecDFB" =>
  unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "GSB" => GameState (PartyState Γ T Sig SS RS) M (Header T × E)
local notation "ESB" => EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)
local notation "AdvDFB" => AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

private def bucketTStar (Δcka : ℕ) (tL : Option ℕ) : ℕ :=
  match tL with | none => 0 | some l => l + 3 + Δcka

private theorem bucketTStar_admissible (Δcka : ℕ) (tL : Option ℕ) :
    lastLeakGuessAdmissible (2 + Δcka) tL (bucketTStar Δcka tL) = true := by
  cases tL with
  | none => rfl
  | some l => dsimp only [bucketTStar]; simp only [lastLeakGuessAdmissible, healedBy, decide_eq_true_eq]; omega

private theorem inStage2Bucket_admissible {Δcka : ℕ} {tL : Option ℕ} {par : Bool} {t : ℕ}
    (hb : inStage2Bucket Δcka tL par t = true) : lastLeakGuessAdmissible (2 + Δcka) tL t = true := by
  unfold inStage2Bucket at hb; rw [Bool.and_eq_true] at hb
  cases tL with
  | none => rfl
  | some l => simp only [lastLeakGuessAdmissible, healedBy, decide_eq_true_eq] at hb ⊢; omega

private theorem inStage2Bucket_isLocal {Δcka : ℕ} {tL : Option ℕ} {par : Bool} {ep : ℕ}
    (hb : inStage2Bucket Δcka tL par (ep + 1) = true) : isLocal tL Δcka ep = true := by
  unfold inStage2Bucket at hb; rw [Bool.and_eq_true] at hb
  cases tL with
  | none => rfl
  | some l => simp only [lastLeakGuessAdmissible, healedBy, isLocal, decide_eq_true_eq] at hb ⊢; omega

private theorem vRecv_hooksCKABucket_eq (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka : ℕ) (tL : Option ℕ) (par : Bool)
    (ctx : Ctx (Option Γ) T Sig SS RS M E) (P : Party)
    (vp : PartyState (Option Γ) T Sig SS RS) (c : Header T × E)
    (rec : Option (Record M (Header T × E))) :
    vRecv (hooksCKABucket cka prng fs Δcka tL par) ctx P vp c rec =
      vRecv (hooksCKA cka prng fs Δcka
        ⟨true, tL, if inStage2Bucket Δcka tL par c.1.1 then c.1.1 else c.1.1 + 1⟩)
        ctx P vp c rec := by
  unfold vRecv
  by_cases h1 : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c.1.1 = vp.tcur + 1
    · simp only [h2, ↓reduceIte]
      have hsr : ∀ γv σ Tn,
          (hooksCKABucket cka prng fs Δcka tL par).startRecv ctx P (vp.tcur + 1) γv σ Tn =
          (hooksCKA cka prng fs Δcka
            ⟨true, tL, if inStage2Bucket Δcka tL par (vp.tcur + 1) then vp.tcur + 1 else vp.tcur + 1 + 1⟩).startRecv
            ctx P (vp.tcur + 1) γv σ Tn := fun γv σ Tn => by
        ext h; simp only [hooksCKABucket, hooksCKA, StateT.run_bind, StateT.run_get, pure_bind]
        cases h.cache (vp.tcur + 1) with
        | none =>
          cases inStage2Bucket Δcka tL par (vp.tcur + 1) with
          | false => simp
          | true => simp; rfl
        | some pair =>
          by_cases hTc : pair.1 = Tn
          · simp [hTc]
          · cases inStage2Bucket Δcka tL par (vp.tcur + 1) with
            | false => simp [hTc]
            | true => simp [hTc]; rfl
      simp only [hsr]; rfl
    · simp only [h2, ↓reduceIte]; rfl

private def Doomed14 {St : Type} (Δcka : ℕ) (tL : Option ℕ) (par : Bool)
    (s : GameState St M (Header T × E)) : Prop :=
  ∀ tWin, inStage2Bucket Δcka tL par tWin = true → Doomed1 tL tWin s ∨ Doomed4 tL s

private def DoomedBucket {St : Type} (Δcka : ℕ) (tL : Option ℕ) (par : Bool)
    (sw : GameState St M (Header T × E) × Option ℕ) : Prop :=
  Doomed14 Δcka tL par sw.1 ∧
    (sw.1.win = true → ∃ tWin, sw.2 = some tWin ∧ inStage2Bucket Δcka tL par tWin = true)

private theorem doomed14_mono {St : Type} {Δcka : ℕ} {tL : Option ℕ} {par : Bool}
    {s s' : GameState St M (Header T × E)} (hd : Doomed14 Δcka tL par s)
    (hep : ∀ P, s.epoch P ≤ s'.epoch P) (hsub : ∀ x ∈ s.leaks, x ∈ s'.leaks)
    (hnew : ∀ x ∈ s'.leaks, x ∈ s.leaks ∨ min (s.epoch .A) (s.epoch .B) < x ∨
      max (s.epoch .A) (s.epoch .B) ≤ x) :
    Doomed14 Δcka tL par s' := by
  intro tWin hb
  rcases hd tWin hb with h1 | ⟨l, htL, hnl, hmin, hmax⟩
  · exact Or.inl (@doomed1_of_leaks_sub St M (Header T × E) _ _ tL tWin s s' h1 hsub)
  · have hA := hep .A; have hB := hep .B
    refine Or.inr ⟨l, htL, fun hmem => ?_, by omega, by omega⟩
    rcases hnew l hmem with hmem0 | hgt | hge <;> first | exact hnl hmem0 | omega

private theorem doomed14_accept {St : Type} {Δcka : ℕ} {tL : Option ℕ} {par : Bool}
    {s : GameState St M (Header T × E)} (P : Party) (st' : St) (pos : Pos)
    (hd : Doomed14 Δcka tL par s) :
    Doomed14 Δcka tL par (s.accept P st' pos) :=
  doomed14_mono hd (fun Q => update_epoch_ge s.epoch P Q (max (s.epoch P) pos.epoch)
    (Nat.le_max_left _ _)) (fun _ hx => hx) (fun _ hx => Or.inl hx)

private theorem doomedBucket_not_win {St : Type} (Δcka : ℕ) (tL : Option ℕ) (par : Bool)
    (sw : GameState St M (Header T × E) × Option ℕ) (hd : DoomedBucket Δcka tL par sw) :
    (match sw.2 with
      | none => false
      | some tWin => sw.1.win && authLosingConditionsAvoided (2 + Δcka) tL tWin sw.1) = false := by
  cases hw : sw.1.win
  · cases sw.2 <;> simp
  · obtain ⟨tWin, hsw2, hb⟩ := hd.2 hw; rw [hsw2]
    have hda : DoomedAuth tL tWin sw.1 := (hd.1 tWin hb).elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inr)
    simpa [hw] using @doomedAuth_not_win St M (Header T × E) _ inferInstance (2 + Δcka) tL tWin sw.1 hda

private theorem doomedBucket_recv_tail {Δcka : ℕ} {tL : Option ℕ} {par : Bool}
    {s s' : GameState (PartyState Γ T Sig SS RS) M (Header T × E)} {winEp : Option ℕ}
    {P : Party} {st' : PartyState Γ T Sig SS RS} {t' i' : ℕ} {m' : M}
    {u : Option (RecvResult M)} {qepSkip : Prop} [Decidable qepSkip] {triv : Bool}
    {t : (ASpecDFB).Domain}
    (htgt : dfQueryTargetEpoch (fun c : Header T × E => c.1.1) t = some t')
    (hw_f : s.win = false) (hd : DoomedBucket Δcka tL par (s, winEp))
    (hmem : (u, s') ∈ support ((
      if qepSkip then (pure (some .rejected) : StateT _ ProbComp _)
      else if triv then do set (s.accept P st' ⟨P.other, t', i'⟩); pure (some (.accepted t' i' (some m')))
      else if inStage2Bucket Δcka tL par t' then do set { s with win := true }; pure (some .rejected)
      else pure (some .rejected)).run s)) :
    DoomedBucket Δcka tL par
      (s', if (!s.win && s'.win) = true then dfQueryTargetEpoch (fun c => c.1.1) t else winEp) := by
  have unchanged : s' = s → DoomedBucket Δcka tL par
      (s', if (!s.win && s'.win) = true then dfQueryTargetEpoch (fun c => c.1.1) t else winEp) := by
    intro h; subst h; simpa [hw_f] using hd
  split_ifs at hmem with hq htr hfull
  · exact unchanged (AuthL9DF.mem_support_pure_snd hmem)
  · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hmem
    rw [AuthL9DF.mem_support_pure_snd hmem]
    exact ⟨doomed14_accept P st' ⟨P.other, t', i'⟩ hd.1, fun h => absurd h (by simp [GameState.accept, GameState.delete, hw_f])⟩
  · simp only [StateT.run_bind, StateT.run_set, pure_bind] at hmem
    rw [AuthL9DF.mem_support_pure_snd hmem]
    exact ⟨doomed14_mono hd.1 (fun _ => le_rfl) (fun _ hx => hx) (fun _ hx => Or.inl hx),
      fun _ => ⟨t', by simp [hw_f, htgt], hfull⟩⟩
  · exact unchanged (AuthL9DF.mem_support_pure_snd hmem)

private theorem doomedBucket_step_DF [DecidableEq I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (corrG : GameState (PartyState Γ T Sig SS RS) M (Header T × E) → Party → Bool)
    (t : (ASpecDFB).Domain) {sw sw' u}
    (hd : DoomedBucket Δcka tL par sw)
    (hmem : (u, sw') ∈ support
      ((fullImplBaseDFBucketG (scheme cka prng fs lam) Δcka qep sameHdrScheme tL par corrG t).run sw)) :
    DoomedBucket Δcka tL par sw' := by
  rcases sw with ⟨s, winEp⟩
  dsimp only [fullImplBaseDFBucketG, withWinEpDF] at hmem
  simp only [StateT.run_mk, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hmem
  rcases hmem with ⟨⟨u₀, s'⟩, h₁, h₂⟩; injection h₂ with hu hsw'; subst hu hsw'
  have unchanged : s' = s → DoomedBucket Δcka tL par
      (s', if (!s.win && s'.win) = true then dfQueryTargetEpoch (fun c => c.1.1) t else winEp) := by
    intro hs'; rw [hs']; have hwf : (!s.win && s.win) = false := by cases s.win <;> rfl
    simpa [hwf] using hd
  have hps : ∀ {b : (ASpecDFB).Range t}, (u, s') ∈ support ((pure b : StateT _ ProbComp _).run s) → _ :=
    fun h => unchanged (AuthL9DF.mem_support_pure_snd h)
  dsimp only [QueryImpl.add_apply, AuthL9DF.fullImplBaseDFG, AuthL9DF.oracleImplBaseDFG,
    AuthL9DF.oracleImplG] at h₁
  rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · exact unchanged (mem_support_liftProb h₁).2
  · dsimp only [transmitImpl] at h₁; rw [StateT.run_bind, StateT.run_get, pure_bind] at h₁; dsimp only at h₁
    split_ifs at h₁ with hw
    · exact hps h₁
    · rw [StateT.run_bind, MonadAttach.mem_support_bind] at h₁
      rcases h₁ with ⟨⟨⟨coins, bad⟩, s₀⟩, h₀, h₁⟩; rw [(mem_support_liftProb h₀).2] at h₁; dsimp only at h₁
      cases hep : s.epMgmt (2 + Δcka) qep P bad with
      | none => rw [hep] at h₁; exact hps h₁
      | some s₁ =>
        simp only [hep, StateT.run_bind, StateT.run_set, pure_bind] at h₁
        rw [AuthL9DF.mem_support_pure_snd h₁]
        have ⟨hd1, hw1⟩ : Doomed14 Δcka tL par s₁ ∧ s₁.win = s.win := by
          unfold GameState.epMgmt at hep
          split_ifs at hep <;> (injection hep with hep; subst hep)
          · refine ⟨doomed14_mono hd.1 (fun Q => update_epoch_ge s.epoch P Q (s.epoch P + 1) (by omega))
              (fun x hx => by simp [GameState.leak, hx]) fun x hx => ?_, rfl⟩
            simp only [GameState.leak, List.mem_cons] at hx
            rcases hx with rfl | hx
            · right; left; have := le_maxOpt_right s.tL (s.epoch P + 1); cases P <;> simp <;> omega
            · exact Or.inl hx
          · exact ⟨doomed14_mono hd.1 (fun Q => update_epoch_ge s.epoch P Q (s.epoch P + 1) (by omega))
              (fun _ hx => hx) (fun _ hx => Or.inl hx), rfl⟩
          · exact ⟨hd.1, rfl⟩
        exact ⟨doomed14_mono hd1 (fun _ => le_rfl) (fun _ hx => hx) (fun _ hx => Or.inl hx),
          fun h => absurd h (by simp [GameState.record, hw1, Bool.eq_false_iff.mpr hw])⟩
  · dsimp only [challImpl, bucketAuthCfg] at h₁; rw [StateT.run_bind, StateT.run_get, pure_bind] at h₁; dsimp only at h₁
    by_cases hw : s.win = true
    · simp only [hw, ↓reduceIte] at h₁; exact hps h₁
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, MonadAttach.mem_support_bind] at h₁
      rcases h₁ with ⟨⟨⟨coins, bad⟩, s₀⟩, h₀, h₁⟩; rw [(mem_support_liftProb h₀).2] at h₁; dsimp only at h₁
      cases hep : s.epMgmt (2 + Δcka) qep P bad <;>
        simp only [hep, Bool.not_false, Bool.or_true, ↓reduceIte] at h₁ <;> exact hps h₁
  · dsimp only [deliverImpl, bucketAuthCfg] at h₁; rw [StateT.run_bind, StateT.run_get, pure_bind] at h₁; dsimp only at h₁
    split_ifs at h₁ with hw
    · exact hps h₁
    · cases hin : s.inTransit P.other c with
      | none => rw [hin] at h₁; exact hps h₁
      | some rec =>
        rw [hin] at h₁
        cases hrcv : (scheme cka prng fs lam).receive (s.st P) c with
        | none => simp only [hrcv, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h₁; exact hps h₁
        | some res =>
          rcases res with ⟨st', t', i', m'⟩
          simp only [hrcv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind] at h₁
          rw [AuthL9DF.mem_support_pure_snd h₁]
          exact ⟨doomed14_accept P st' rec.pos hd.1,
            fun h => absurd h (by simp [GameState.accept, GameState.delete, Bool.eq_false_iff.mpr hw])⟩
  · dsimp only [injectImpl, bucketAuthCfg] at h₁; rw [StateT.run_bind, StateT.run_get, pure_bind] at h₁
    split_ifs at h₁ with hcond
    · exact hps h₁
    · have hw_f : s.win = false := by cases h : s.win <;> simp [h] at hcond ⊢
      cases hrcv : (scheme cka prng fs lam).receive (s.st P) c with
      | none => rw [hrcv] at h₁; exact hps h₁
      | some res =>
        rcases res with ⟨st', t', i', m'⟩
        have ht' := receive_t_eq cka prng fs hrcv; subst ht'
        rw [hrcv] at h₁; dsimp only at h₁; exact doomedBucket_recv_tail rfl hw_f hd h₁
  · dsimp only [AuthL9DF.corrImplG] at h₁; rw [StateT.run_bind, StateT.run_get, pure_bind] at h₁
    split_ifs at h₁ with hcond
    · exact hps h₁
    · have hw_f : s.win = false := by cases h : s.win <;> simp [h] at hcond ⊢
      simp only [StateT.run_bind, StateT.run_set, pure_bind] at h₁
      rw [AuthL9DF.mem_support_pure_snd h₁]
      refine ⟨doomed14_mono hd.1 (fun _ => le_rfl)
        (fun x hx => by simp [GameState.afterCorr, GameState.leak, hx]) fun x hx => ?_,
        fun h => absurd h (by simp [GameState.afterCorr, GameState.leak, hw_f])⟩
      simp only [GameState.afterCorr, GameState.leak, List.mem_cons] at hx
      exact hx.elim (fun h => h ▸ Or.inr (Or.inr (le_maxOpt_right s.tL _))) Or.inl
  · dsimp only [deliverForgeBaseImpl, bucketAuthCfg] at h₁; rw [StateT.run_bind, StateT.run_get, pure_bind] at h₁
    split_ifs at h₁ with hw
    · exact hps h₁
    · cases hin : s.inTransit P.other c with
      | none => rw [hin] at h₁; exact hps h₁
      | some rec =>
        rw [hin] at h₁; dsimp only at h₁
        split_ifs at h₁ with hguard
        · exact hps h₁
        · cases hrcv : (scheme cka prng fs lam).receive (s.st P) c' with
          | none => rw [hrcv] at h₁; exact hps h₁
          | some res =>
            rcases res with ⟨st', t', i', m'⟩
            have ht' := receive_t_eq cka prng fs hrcv; subst ht'
            rw [hrcv] at h₁; dsimp only at h₁
            exact doomedBucket_recv_tail rfl (Bool.eq_false_iff.mpr hw) hd h₁

private theorem doomed14_of_corr_nonlocal_gt [DecidableEq I]
    {cka : CKAScheme KC Γ CCoins T I} {Δcka : ℕ} {tL : Option ℕ} {par : Bool} {l : ℕ}
    {s : GameState (PartyState Γ T Sig SS RS) M (Header T × E)}
    {es : EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)}
    {sc : CKA.GameState Γ T} (hs : Sync9 cka Δcka tL (bucketTStar Δcka tL) s es sc)
    (htL : tL = some l) {P : Party} (hloc : es.g.epoch P < l + 2 + Δcka)
    (hnall : sc.allowCorr (healEpoch (some l)) = false) :
    Doomed14 Δcka tL par (s.afterCorr P) := by
  have hgt : l < max (es.g.epoch .A) (es.g.epoch .B) := by
    unfold CKA.GameState.allowCorr at hnall; rw [decide_eq_false_iff_not] at hnall
    have hA := hs.sc_epoch l htL .A; have hB := hs.sc_epoch l htL .B; simp only [healEpoch] at hnall; omega
  have hm_eq : maxOpt es.g.tL (max (es.g.epoch .A) (es.g.epoch .B)) = max (es.g.epoch .A) (es.g.epoch .B) := by
    cases hstL : es.g.tL with
    | none => simp [maxOpt]
    | some m₀ => have := hs.leaks_ub m₀ (hs.tL_some m₀ hstL).1; simp [maxOpt]; omega
  have hmax_le : max (es.g.epoch .A) (es.g.epoch .B) ≤ l + 2 + Δcka := by
    have hle_o := hs.epoch_le P.other; rw [Party.other_other] at hle_o
    cases P <;> simp [Party.other] at hle_o hloc ⊢ <;> omega
  intro tWin hb; left; unfold inStage2Bucket at hb; rw [Bool.and_eq_true] at hb
  have htWin : l + (3 + Δcka) ≤ tWin := by simpa [lastLeakGuessAdmissible, healedBy, htL] using hb.1
  rw [hs.s_eq]; unfold Doomed1; rw [List.any_eq_true]
  exact ⟨max (es.g.epoch .A) (es.g.epoch .B),
    by simp [GameState.afterCorr, GameState.leak, realGS, hm_eq], by simp [htL, ltOpt, hgt]; omega⟩

private theorem doomed14_of_sendBad_gt [DecidableEq I]
    {cka : CKAScheme KC Γ CCoins T I} {Δcka qep : ℕ} {tL : Option ℕ} {par : Bool} {l : ℕ}
    {s es sc s₁} (hs : Sync9 cka Δcka tL (bucketTStar Δcka tL) s es sc)
    (htL : tL = some l) {P : Party} (hloc : es.g.epoch P < l + 2 + Δcka)
    (hsend : P.sendsIn (es.g.epoch P + 1) = true)
    (hep : es.g.epMgmt (2 + Δcka) qep P true = some s₁) (hgt : l < es.g.epoch P + 1)
    (st' : PartyState Γ T Sig SS RS) (m : M) (c : Header T × E) :
    Doomed14 Δcka tL par
      ((realGS sc s₁).record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ false) := by
  have heq := hs.epoch_eq_of_sendsIn_succ hsend
  have hq : ¬qep < es.g.epoch P + 1 := fun hq => by simp [GameState.epMgmt, hsend, hq] at hep
  by_cases hsafe : es.g.safeCh (2 + Δcka) P = true
  · have hnl : l ∉ es.g.leaks := fun hmem => by
      cases hstL : es.g.tL with
      | none => rw [hs.tL_none hstL] at hmem; nomatch hmem
      | some m₀ =>
        have hle := (hs.tL_some m₀ hstL).2 l hmem
        simp only [GameState.safeCh, hstL, healedBy, decide_eq_true_eq] at hsafe; omega
    simp only [GameState.epMgmt, hsend, hq, hsafe, Bool.not_true, Bool.and_false, ↓reduceIte, Option.some.injEq] at hep
    subst hep; intro _ _; right
    refine ⟨l, htL, hnl, ?_, ?_⟩ <;> cases P <;> simp [GameState.record, realGS, Party.other] at heq ⊢ <;> omega
  · simp only [Bool.not_eq_true] at hsafe
    simp only [GameState.epMgmt, hsend, hq, hsafe, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq] at hep
    subst hep
    have hm_eq : maxOpt es.g.tL (es.g.epoch P + 1) = es.g.epoch P + 1 := by
      cases hstL : es.g.tL with
      | none => simp [maxOpt]
      | some m₀ =>
        have hm₀ := hs.leaks_ub m₀ (hs.tL_some m₀ hstL).1
        cases P <;> simp [maxOpt, Party.other] at heq hm₀ ⊢ <;> omega
    intro tWin hb; left; unfold inStage2Bucket at hb; rw [Bool.and_eq_true] at hb
    have htWin : l + (3 + Δcka) ≤ tWin := by simpa [lastLeakGuessAdmissible, healedBy, htL] using hb.1
    unfold Doomed1; rw [List.any_eq_true]
    exact ⟨es.g.epoch P + 1, by simp [GameState.record, GameState.leak, realGS, hm_eq], by simp [htL, ltOpt, hgt]; omega⟩

private def runLBucket (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool) (corrG : GSB → Party → Bool) {α : Type}
    (oa : AdvDFB α) (sw : GSB × Option ℕ) : ProbComp Bool :=
  ((simulateQ (fullImplBaseDFBucketG (scheme cka prng fs lam) Δcka qep sameHdrScheme tL par corrG)
    oa).run sw) >>= fun res => pure (match res.2.2 with
      | none => false
      | some tWin => res.2.1.win && authLosingConditionsAvoided (2 + Δcka) tL tWin res.2.1)

private def runRBucket (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    (corrG : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) → Party → Bool)
    {α : Type} (oa : AdvDFB α) (ew : ESB × Option ℕ) (sc : CKA.GameState Γ T) : ProbComp Bool :=
  ((simulateQ (AuthL9DF.ckaOracles cka Δcka tL)
    ((simulateQ (implEDFBucketG (hooksCKABucket cka prng fs Δcka tL par)
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) corrG)
      oa).run ew)).run sc) >>= fun res => pure (authOutBucket (2 + Δcka) tL res.1.2)

private theorem evalDist_runLBucket_eq_pure_false_of_doomed14 [DecidableEq I]
    [SampleableType K] (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool) (corrG : GSB → Party → Bool) {α : Type}
    (oa : AdvDFB α) (s : GSB) (winEp : Option ℕ)
    (hd : Doomed14 Δcka tL par s) (hw : s.win = false) :
    𝒟[runLBucket cka prng fs lam Δcka qep tL par corrG oa (s, winEp)] = 𝒟[(pure false : ProbComp Bool)] := by
  have hsim : ∀ {sw sw' : GSB × Option ℕ} {a : α}, DoomedBucket Δcka tL par sw →
      (a, sw') ∈ support ((simulateQ (fullImplBaseDFBucketG (scheme cka prng fs lam) Δcka qep sameHdrScheme
        tL par corrG) oa).run sw) → DoomedBucket Δcka tL par sw' := by
    induction oa using OracleComp.inductionOn with
    | pure a => intro sw sw' a' hd hmem; rw [simulateQ_pure] at hmem; exact AuthL9DF.mem_support_pure_snd hmem ▸ hd
    | query_bind t k ih =>
      intro sw sw' a' hd hmem
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
      rcases hmem with ⟨⟨u, sw₁⟩, h₁, h₂⟩
      exact ih u (doomedBucket_step_DF cka prng fs lam Δcka qep tL par corrG t hd h₁) h₂
  apply evalDist_bind_eq_pure_false
  rintro ⟨a, sw'⟩ hmem
  rw [doomedBucket_not_win Δcka tL par sw' (hsim ⟨hd, fun h => absurd h (by simp [hw])⟩ hmem)]

private theorem evalDist_runRBucket_eq_pure_false_of_abort
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    (corrG : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) → Party → Bool)
    {α : Type} (oa : AdvDFB α) (es : ESB) (winEp : Option ℕ) (sc : CKA.GameState Γ T)
    (hab : es.abort = true) :
    𝒟[runRBucket cka prng fs Δcka qep tL par corrG oa (es, winEp) sc] = 𝒟[(pure false : ProbComp Bool)] := by
  apply evalDist_bind_eq_pure_false
  rintro ⟨⟨a, ⟨es', winEp'⟩⟩, sc'⟩ hmem
  have hab' : es'.abort = true :=
    AuthL9DF.abort_step_DF_of_raw (fun ew : ESB × Option ℕ => ew.1.abort)
      (implEDFBucketG (hooksCKABucket cka prng fs Δcka tL par) (2 + Δcka) qep fs.maxSkip
        (bucketAuthCfg Δcka tL par) corrG)
      (CKA.oracleImpl cka Δcka (healEpoch tL))
      (fun t {ew ew' sc sc' u} hab h₁ => by
        rcases ew with ⟨es, w⟩; dsimp only at hab
        dsimp only [implEDFBucketG, withWinEpDF] at h₁
        simp only [StateT.run_mk, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind,
          simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h₁
        rcases h₁ with ⟨⟨⟨u₀, es₁⟩, sc₀⟩, hraw, h_eq⟩
        injection h_eq with h_pair hsc; injection h_pair with hu hew; subst hsc hu hew
        rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
        · dsimp only [implEDFBucketRawG, coinsE, HAdd.hAdd, Add.add, QueryImpl.add] at hraw
          simp only [StateT.run_lift, simulateQ_bind, QueryImpl.liftTarget, simulateQ_pure,
            StateT.run_bind, StateT.run_pure, MonadAttach.mem_support_bind,
            support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hraw
          rcases hraw with ⟨_, _, ⟨_, rfl⟩, _⟩; exact hab
        · dsimp only [implEDFBucketRawG, transmitEBucket, HAdd.hAdd, Add.add, QueryImpl.add] at hraw
          simp only [hab, Bool.true_or, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind,
            StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hraw
          exact hraw.1.2 ▸ hab
        · dsimp only [implEDFBucketRawG, challEBucket, HAdd.hAdd, Add.add, QueryImpl.add] at hraw
          simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hraw
          exact hraw.1.2 ▸ hab
        all_goals
          dsimp only [implEDFBucketRawG, deliverE, injectE, corrEBucketG, deliverForgeE,
            HAdd.hAdd, Add.add, QueryImpl.add] at hraw
          simp only [hab, Bool.true_or, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind,
            StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hraw
          exact hraw.1.2 ▸ hab) oa hab hmem
  cases winEp' <;> simp [authOutBucket, authOut, hab']

private theorem runLBucket_eq_runRBucket_of_sync [DecidableEq I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (corrG : ∀ {St : Type}, GameState St M (Header T × E) → Party → Bool)
    (hcorrG : ∀ (sc : CKA.GameState Γ T)
      (g : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E)) (P : Party),
      corrG (AuthL9.realGS sc g) P = corrG g P) {α : Type}
    (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    {s es sc} (hs : Sync9 cka Δcka tL (bucketTStar Δcka tL) s es sc) (winEp : Option ℕ) :
    𝒟[runLBucket cka prng fs lam Δcka qep tL par corrG oa (s, winEp)] =
      𝒟[runRBucket cka prng fs Δcka qep tL par corrG oa (es, winEp) sc] := by
  induction oa using OracleComp.inductionOn generalizing s es sc winEp with
  | pure a =>
    simp only [runLBucket, runRBucket, simulateQ_pure, StateT.run_pure, pure_bind]
    cases winEp with
    | none => rfl
    | some tWin =>
      have hwin : s.win = es.g.win := by rw [hs.s_eq]; rfl
      have hok : authLosingConditionsAvoided (2 + Δcka) tL tWin s =
          authLosingConditionsAvoided (2 + Δcka) tL tWin es.g := by rw [hs.s_eq]; rfl
      simp [authOutBucket, authOut, hs.no_abort, hwin, hok]
  | query_bind t k ih =>
    let contL : (ASpecDFB).Range t × GameState (PartyState Γ T Sig SS RS) M (Header T × E) → ProbComp Bool :=
      fun res => runLBucket cka prng fs lam Δcka qep tL par corrG (k res.1)
        (res.2, if !s.win && res.2.win then dfQueryTargetEpoch (fun c => c.1.1) t else winEp)
    let contR : ((ASpecDFB).Range t ×
        EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)) ×
        CKA.GameState Γ T → ProbComp Bool :=
      fun res => runRBucket cka prng fs Δcka qep tL par corrG (k res.1.1)
        (res.1.2, if !es.g.win && res.1.2.g.win then dfQueryTargetEpoch (fun c => c.1.1) t else winEp) res.2
    have hqL : runLBucket cka prng fs lam Δcka qep tL par corrG (query (spec := ASpecDFB) t >>= k) (s, winEp) =
        (((AuthL9DF.fullImplBaseDFG (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme
          (bucketAuthCfg Δcka tL par) corrG t).run s) >>= contL) := by
      simp [runLBucket, fullImplBaseDFBucketG, withWinEpDF, contL, StateT.run_mk, StateT.run_bind]
    have hqR : runRBucket cka prng fs Δcka qep tL par corrG (query (spec := ASpecDFB) t >>= k) (es, winEp) sc =
        (((simulateQ (AuthL9DF.ckaOracles cka Δcka tL)
          ((implEDFBucketRawG (hooksCKABucket cka prng fs Δcka tL par)
            (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) corrG t).run es)).run sc) >>= contR) := by
      simp [runRBucket, implEDFBucketG, withWinEpDF, contR, AuthL9DF.ckaOracles,
        StateT.run_mk, StateT.run_bind, simulateQ_bind]
    change 𝒟[runLBucket cka prng fs lam Δcka qep tL par corrG (query (spec := ASpecDFB) t >>= k) (s, winEp)] =
      𝒟[runRBucket cka prng fs Δcka qep tL par corrG (query (spec := ASpecDFB) t >>= k) (es, winEp) sc]
    rw [hqL, hqR]
    have ih' : ∀ u {s' es' sc'}, Sync9 cka Δcka tL (bucketTStar Δcka tL) s' es' sc' →
        𝒟[contL (u, s')] = 𝒟[contR ((u, es'), sc')] := by
      intro u s' es' sc' hs'; dsimp only [contL, contR]
      have hw0 : s.win = es.g.win := by rw [hs.s_eq]; rfl
      have hw1 : s'.win = es'.g.win := by rw [hs'.s_eq]; rfl
      rw [hw0, hw1]; exact ih u hs' _
    let tS := bucketTStar Δcka tL
    let tEff : ℕ → ℕ := fun ep => if inStage2Bucket Δcka tL par ep then ep else ep + 1
    rcases t with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · exact step_coins cka n (fun u => ih' u hs)
    · dsimp only [QueryImpl.add_apply, AuthL9DF.fullImplBaseDFG, AuthL9DF.oracleImplBaseDFG,
        AuthL9DF.oracleImplG, implEDFBucketRawG]
      by_cases hw : es.g.win = true
      · have hwin : s.win = true := by rw [hs.s_eq]; exact hw
        dsimp only [transmitImpl, transmitEBucket]; simp [hs.no_abort, hw, hwin, ih' none hs]
      · have hw_f := Bool.eq_false_iff.mpr hw
        rw [transmitImpl_run_eq cka prng fs lam Δcka qep tL tS hs hw_f]; dsimp only [transmitEBucket]
        have hvS : vSend (hooksCKABucket cka prng fs Δcka tL par) =
            vSend (hooksCKA cka prng fs Δcka ⟨true, tL, tS⟩) := rfl
        rw [hvS]
        simp only [hs.no_abort, hw_f, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
        cases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with
        | none =>
          simp only [pure_bind, StateT.run_pure, simulateQ_pure, OracleComp.evalDist_bind_const]
          exact ih' none hs
        | some s₁ =>
          have hs₁_st : s₁.st = es.g.st := by
            unfold GameState.epMgmt at hep
            split_ifs at hep <;> (injection hep with hep; subst hep; simp [GameState.leak])
          have hs₁_win : s₁.win = false := by rw [(hs.epMgmt_tL_inv hep).1, hw_f]
          simp only [hs₁_st, pure_bind]
          refine (AuthL9DF.step_transmit_vSend_sync9 cka prng fs Δcka qep tL tS P m r hs hep
            contL contR ih' fun l htL coins hr hloc' hsend hgt =>
              (evalDist_runLBucket_eq_pure_false_of_doomed14 cka prng fs lam Δcka qep tL par corrG _ _ _
                (doomed14_of_sendBad_gt (par := par) hs htL hloc' hsend (hr ▸ hep) hgt _ m _)
                (by simp [GameState.record, realGS, hs₁_win])).trans
                (evalDist_runRBucket_eq_pure_false_of_abort cka prng fs Δcka qep tL par corrG
                  (k none) _ _ _ rfl).symm).trans ?_
          refine congrArg (fun m => 𝒟[(StateT.run (simulateQ _ (StateT.run m es)) sc) >>= _]) ?_
          refine congrArg (Bind.bind _) (funext fun x => ?_); rcases x with _ | ⟨st', c'⟩ <;> rfl
    · dsimp only [QueryImpl.add_apply, AuthL9DF.fullImplBaseDFG, AuthL9DF.oracleImplBaseDFG,
        AuthL9DF.oracleImplG, implEDFBucketRawG, challEBucket]
      rw [AuthL9DF.evalDist_challImpl_bind cka prng fs lam Δcka qep (fun _ => rfl) P m₀ m₁ r s]
      simp [ih' none hs]
    · exact AuthL9DF.step_deliver_sync9 cka prng fs lam Δcka tL tS (bucketAuthCfg Δcka tL par)
        rfl (hooksCKABucket cka prng fs Δcka tL par) tEff rfl
        (vRecv_hooksCKABucket_eq cka prng fs Δcka tL par) P c hs contL contR ih'
    · exact AuthL9DF.step_inject_sync9 cka prng fs lam Δcka qep tL tS (bucketAuthCfg Δcka tL par)
        (hooksCKABucket cka prng fs Δcka tL par) tEff rfl
        (vRecv_hooksCKABucket_eq cka prng fs Δcka tL par) P c hs contL contR ih'
        fun Tn _ _ hnsend hstep hc2 hhon htriv_f =>
          AuthL9DF.step_inject_dishonest_local_or_ne_sync9 cka prng fs Δcka qep tL tS
            (bucketAuthCfg Δcka tL par) tEff P c Tn hs hnsend hstep hc2 hhon htriv_f contL contR ih'
            (by
              by_cases hb : inStage2Bucket Δcka tL par c.1.1 = true
              · exact Or.inl ⟨hb, by simp [tEff, hb], inStage2Bucket_admissible hb,
                  inStage2Bucket_isLocal (by rwa [← hstep])⟩
              · have hb_f := Bool.eq_false_iff.mpr hb
                exact Or.inr ⟨hb_f, by simp [tEff, hb_f]⟩)
    · dsimp only [QueryImpl.add_apply, AuthL9DF.fullImplBaseDFG, AuthL9DF.oracleImplBaseDFG,
        AuthL9DF.oracleImplG, implEDFBucketRawG, AuthL9DF.corrImplG, corrEBucketG]
      have hwin : s.win = es.g.win := by rw [hs.s_eq]; rfl
      have hca : corrG s P = corrG es.g P := by rw [hs.s_eq]; exact hcorrG sc es.g P
      simp only [hs.no_abort, Bool.false_or, hwin, hca, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hguard : (es.g.win || !corrG es.g P) = true
      · simp [hguard, ih' none hs]
      · simp only [hguard, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
          StateT.run_pure, pure_bind]
        have hwin_f : es.g.win = false := by cases hw : es.g.win <;> simp [hw] at hguard ⊢
        have hrev : (hooksCKABucket cka prng fs Δcka tL par).reveal =
            (hooksCKA cka prng fs Δcka ⟨true, tL, tS⟩).reveal := rfl
        rw [hrev]
        exact AuthL9DF.step_corr_reveal_sync9 cka prng fs Δcka tL tS P hs contL contR ih'
          fun l htL hloc' hall_f =>
            (evalDist_runLBucket_eq_pure_false_of_doomed14 cka prng fs lam Δcka qep tL par corrG _ _ _
              (doomed14_of_corr_nonlocal_gt (par := par) hs htL hloc' hall_f)
              (by rw [hs.s_eq]; simp [GameState.afterCorr, GameState.leak, realGS, hwin_f])).trans
              (evalDist_runRBucket_eq_pure_false_of_abort cka prng fs Δcka qep tL par corrG
                (k none) _ _ _ rfl).symm
    · exact AuthL9DF.step_deliverForge_sync9 cka prng fs lam Δcka qep tL tS
        (bucketAuthCfg Δcka tL par) (hooksCKABucket cka prng fs Δcka tL par) tEff rfl
        (vRecv_hooksCKABucket_eq cka prng fs Δcka tL par) P c c' hs contL contR ih'

theorem lemma9_df_bucket_gen [DecidableEq I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (hc : cka.Correct) (hΔ : 0 < Δcka) (tL : Option ℕ) (par : Bool)
    (corrG : ∀ {St : Type}, GameState St M (Header T × E) → Party → Bool)
    (hcorrG : ∀ (sc : CKA.GameState Γ T)
      (g : GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E)) (P : Party),
      corrG (AuthL9.realGS sc g) P = corrG g P)
    (implR : QueryImpl ASpecDFB (StateT (ESB × Option ℕ) (OracleComp (unifSpec + CKA.spec Γ CCoins T I))))
    (himpl : implEDFBucketG (hooksCKABucket cka prng fs Δcka tL par)
      (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) corrG = implR)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[do
        let k ← ($ᵗ (KR × KC) : ProbComp (KR × KC))
        let (_, (s, winEp)) ←
          (simulateQ (fullImplBaseDFBucketG (scheme cka prng fs lam) Δcka qep sameHdrScheme tL par corrG) A).run
            (initState (scheme cka prng fs lam) k false, none)
        return match winEp with
          | none => false
          | some tWin => s.win && authLosingConditionsAvoided (2 + Δcka) tL tWin s] {true} ≤
      𝒟[CKA.branch cka Δcka (healEpoch tL) false ((do
        let (vs, h) ← (initCKA cka prng fs lam ⟨true, tL, 0⟩).run {}
        match vs with
        | none => return false
        | some (vA, vB) =>
          let g : Ctx (Option Γ) T Sig SS RS M E :=
            { st := fun P => match P with | .A => vA | .B => vB, b := false }
          let res ← (simulateQ implR A).run ({ g := g, h := h }, none)
          return authOutBucket (2 + Δcka) tL res.2) : CKA.AdversaryComp Γ CCoins T I Bool)] {true} := by
  let _ := hΔ; subst himpl; apply le_of_eq; congr 1
  have hinit : initCKA cka prng fs lam ⟨true, tL, 0⟩ =
      initCKA cka prng fs lam ⟨true, tL, bucketTStar Δcka tL⟩ := rfl
  rw [AuthL9DF.bind_sample_prod, hinit]
  exact AuthL9DF.lemma9_df_init_core cka prng fs lam Δcka tL (bucketTStar Δcka tL) hc
    (bucketTStar_admissible Δcka tL) _ (fun es => (es, none)) _ _ A fun kr kc sc es hs =>
    runLBucket_eq_runRBucket_of_sync cka prng fs lam Δcka qep tL par corrG hcorrG A hs none

end BucketProof

/-- Hop 1 (`Lemma 9`) for the Stage-2 `(tL, par)` bucket `DeliverForge` game. -/
theorem lemma9_df_bucket [DecidableEq I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (hc : cka.Correct) (hΔ : 0 < Δcka) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    forgeBucketAdvantage (scheme cka prng fs lam) Δcka qep sameHdrScheme tL par A ≤
      𝒟[CKA.branch cka Δcka (healEpoch tL) false
        (redCKAAuthDFBucket cka prng fs lam Δcka qep tL par A)] {true} := by
  have hfull : fullImplBaseDFBucket (scheme cka prng fs lam) Δcka qep sameHdrScheme tL par =
      fullImplBaseDFBucketG (scheme cka prng fs lam) Δcka qep sameHdrScheme tL par
        (fun s P => s.corrAllowed P) := by
    funext q; rcases q with _ | (((((_ | _) | _) | _) | _) | _) <;> rfl
  have himpl : implEDFBucketG (hooksCKABucket cka prng fs Δcka tL par)
      (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) (fun s P => s.corrAllowed P) =
      implEDFBucket (hooksCKABucket cka prng fs Δcka tL par)
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) := by
    funext q; rcases q with _ | (((((_ | _) | _) | _) | _) | _) <;> rfl
  have h := lemma9_df_bucket_gen cka prng fs lam Δcka qep hc hΔ tL par
    (fun s P => s.corrAllowed P) (fun _ _ _ => rfl) _ himpl A
  refine le_trans (le_of_eq (congrArg (fun p => 𝒟[p] {true}) ?_))
    (le_trans h (le_of_eq (congrArg (fun adv => 𝒟[CKA.branch cka Δcka (healEpoch tL) false adv] {true}) ?_)))
  · unfold forgeGameBucket; rw [hfull]; congr 1
  · unfold redCKAAuthDFBucket engRunDFBucket
    simp only [bind_assoc]; congr 1; funext ⟨vs, h⟩
    rcases vs with _ | ⟨vA, vB⟩
    · simp
    · simp only [pure_bind, bind_assoc]

end BucketEngine

end CryptoGames.SM.Construction.DeliverForge

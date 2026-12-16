/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Session.StatementSession
public import ToMathlib.MeasureTheory.Measure.Bool
import Mathlib.Tactic.Ring
import ProofLib.Solvers
import VCVio.OracleComp.SimSemantics.SimulateQ
import VCVio.EvalDist.Monad.Basic
import VCVio.EvalDist.ProbabilityBounds
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.OracleComp.EvalDist.Measure

public section

set_option autoImplicit false

/-!
# Faithfulness and state-coupling lemmas for `gameRCoinLogged`

**Checked by Lean.**

Proves `GameRCoinLoggedFaithful` (forgetting the `WriterT` send-coin log of `gameRCoinLogged`
equals `SM.gameR`), embeds `gameRCoinLogged` into `StateT (List Coins) ProbComp`, and provides
shared state-projection, invariant-guarded identical-until-bad (`AgreeInv`), and
`boolDist`/`boolBias` transfer lemmas reused by `KemFailTrackBridge` and `HonestCoinsKemFailBound`.
-/

namespace Computational.Proofs.SpecLemmas.Session.GameRCoinLogged

open MeasureTheory (Measure IsProbabilityMeasure lintegral_congr lintegral_indicator)
open OracleComp OracleSpec
open scoped ENNReal
open CryptoGames (Party SMSchemeR)
open CryptoGames.SM (Adversary ConfigR GameState challImpl challR corrR deliverR gameR initState
  injectR oracleImplR runR samIfNec spec transmitImpl transmitR)
open CryptoVerification.E2E (GameRCoinLoggedFaithful SMSchemeRM challRM deliverRM gameRCoinLogged
  injectRM liftStateT oracleImplRM smSchemeCoinLogged transmitRM)

local instance instLawfulMonadWriterTListCoin {Coins : Type} {M : Type → Type}
    [Monad M] [LawfulMonad M] : LawfulMonad (WriterT (List Coins) M) :=
  LawfulMonad.mk'
    (id_map := fun _ => by ext; simp) (pure_bind := fun _ _ => by ext; simp)
    (bind_assoc := fun _ _ _ => by ext; simp) (bind_pure_comp := fun _ _ => by ext; simp)

theorem liftM_state_run {τ α : Type} (c : ProbComp α) (t : τ) :
    (liftM c : StateT τ ProbComp α).run t = (c >>= fun a => pure (a, t)) := rfl

theorem liftStateT_run_state {σ τ α : Type} (x : StateT σ ProbComp α) (s : σ) (t : τ) :
    ((liftStateT (n := StateT τ ProbComp) x).run s).run t = (x.run s >>= fun a => pure (a, t)) := rfl

theorem stateT_run_modify {σ : Type} (f : σ → σ) (s : σ) :
    (modify f : StateT σ ProbComp PUnit).run s = pure ((), f s) := rfl

attribute [local supp_simp]
  mem_support_bind_iff support_pure Set.mem_singleton_iff
  StateT.run_pure StateT.run_bind StateT.run_get StateT.run_set StateT.run_lift
  StateT.run_monadLift monadLift_self liftM_state_run liftStateT_run_state stateT_run_modify

/-! ## Generic `StateT` monad-morphism lifting over `oracleImplRM` -/

private structure MonadHom (m n : Type → Type) [Monad m] [Monad n]
    [MonadLiftT ProbComp m] [MonadLiftT ProbComp n] where
  toFun : ∀ {α}, m α → n α
  map_pure : ∀ {α} (a : α), toFun (pure a) = pure a
  map_bind : ∀ {α β} (x : m α) (k : α → m β), toFun (x >>= k) = toFun x >>= fun a => toFun (k a)
  map_liftM : ∀ {α} (c : ProbComp α), toFun (liftM c) = liftM c

section MonadHomLemmas

variable {m n : Type → Type} [Monad m] [Monad n]
  [MonadLiftT ProbComp m] [MonadLiftT ProbComp n]

private def MonadHom.liftS (φ : MonadHom m n) {σ α : Type} (x : StateT σ m α) : StateT σ n α :=
  fun s => φ.toFun (x.run s)

private theorem MonadHom.liftS_pure (φ : MonadHom m n) {σ α : Type} (a : α) :
    φ.liftS (pure a : StateT σ m α) = pure a := by ext s; exact φ.map_pure (a, s)

private theorem MonadHom.liftS_bind (φ : MonadHom m n) {σ α β : Type}
    (x : StateT σ m α) (k : α → StateT σ m β) :
    φ.liftS (x >>= k) = φ.liftS x >>= fun a => φ.liftS (k a) := by
  ext s; exact φ.map_bind (x.run s) fun p => (k p.1).run p.2

private theorem MonadHom.liftS_get (φ : MonadHom m n) {σ : Type} :
    φ.liftS (get : StateT σ m σ) = get := by ext s; exact φ.map_pure (s, s)

private theorem MonadHom.liftS_set (φ : MonadHom m n) {σ : Type} (s' : σ) :
    φ.liftS (set s' : StateT σ m PUnit) = set s' := by ext s; exact φ.map_pure ((), s')

private theorem MonadHom.liftS_lift (φ : MonadHom m n) {σ α : Type} (c : m α) :
    φ.liftS (StateT.lift c : StateT σ m α) = StateT.lift (φ.toFun c) := by
  ext s
  change φ.toFun (c >>= fun a => pure (a, s)) = φ.toFun c >>= fun a => pure (a, s)
  rw [φ.map_bind]; congr 1; funext a; exact φ.map_pure (a, s)

private theorem MonadHom.liftS_liftStateT (φ : MonadHom m n) {σ α : Type} (x : StateT σ ProbComp α) :
    φ.liftS (liftStateT (n := m) x) = liftStateT (n := n) x := by ext s; exact φ.map_liftM (x s)

variable [LawfulMonad m] [LawfulMonad n]

private theorem MonadHom.liftS_map (φ : MonadHom m n) {σ α β : Type} (f : α → β) (x : StateT σ m α) :
    φ.liftS (f <$> x) = f <$> φ.liftS x := by
  rw [map_eq_bind_pure_comp, φ.liftS_bind, map_eq_bind_pure_comp]
  exact congrArg (φ.liftS x >>= ·) (funext fun a => φ.liftS_pure (f a))

private theorem MonadHom.liftS_simulateQ (φ : MonadHom m n) {ι σ : Type} {ospec : OracleSpec ι}
    (impl₁ : QueryImpl ospec (StateT σ m)) (impl₂ : QueryImpl ospec (StateT σ n))
    (himpl : ∀ t, φ.liftS (impl₁ t) = impl₂ t) {α : Type} (oa : OracleComp ospec α) :
    φ.liftS (simulateQ impl₁ oa) = simulateQ impl₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [φ.liftS_pure]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, φ.liftS_bind, himpl t,
      simulateQ_bind, simulateQ_spec_query]
    exact congrArg (impl₂ t >>= ·) (funext ih)

private theorem MonadHom.liftS_oracleImplRM (φ : MonadHom m n) {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm₁ : SMSchemeRM m Key St Msg Coins RCoins C) (sm₂ : SMSchemeRM n Key St Msg Coins RCoins C)
    (hsend : ∀ s msg r, φ.toFun (sm₁.send s msg r) = sm₂.send s msg r)
    (hrecv : ∀ s c rc, φ.toFun (sm₁.receive s c rc) = sm₂.receive s c rc)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : (spec St Msg Coins C).Domain) :
    φ.liftS (oracleImplRM sm₁ Δ qep cfg q) = oracleImplRM sm₂ Δ qep cfg q := by
  have hTail : ∀ (P : Party) (s₁ : GameState St Msg C) (msg : Msg) (coins : Coins) (isChal : Bool),
      φ.liftS (do let out ← StateT.lift (sm₁.send (s₁.st P) msg coins)
                  set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ isChal)
                  return some out.2) =
      (do let out ← StateT.lift (sm₂.send (s₁.st P) msg coins)
          set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, out.2⟩ isChal)
          return some out.2) := fun P s₁ msg coins isChal => by
    rw [φ.liftS_bind, φ.liftS_lift, hsend]; congr 1; funext out
    rw [φ.liftS_bind, φ.liftS_set]; congr 1; funext _; exact φ.liftS_pure _
  rcases q with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change φ.liftS (transmitRM sm₁ Δ qep cfg (P, msg, r)) = transmitRM sm₂ Δ qep cfg (P, msg, r)
    unfold transmitRM; rw [φ.liftS_bind, φ.liftS_get]; congr 1; funext s
    cases cfg.sendOK s P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · exact φ.liftS_pure _
    · cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, φ.liftS_pure]
      rw [φ.liftS_bind, φ.liftS_lift, φ.map_liftM]; congr 1; funext ⟨coins, bad⟩
      cases s.epMgmt Δ qep P bad with
      | none => exact φ.liftS_pure _
      | some s₁ => exact hTail P s₁ msg coins false
  · change φ.liftS (challRM sm₁ Δ qep cfg (P, m₀, m₁, r)) = challRM sm₂ Δ qep cfg (P, m₀, m₁, r)
    unfold challRM; rw [φ.liftS_bind, φ.liftS_get]; congr 1; funext s
    cases cfg.sendOK s P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · exact φ.liftS_pure _
    · cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, φ.liftS_pure]
      rw [φ.liftS_bind, φ.liftS_lift, φ.map_liftM]; congr 1; funext ⟨coins, bad⟩
      cases s.epMgmt Δ qep P bad with
      | none => exact φ.liftS_pure _
      | some s₁ =>
        dsimp only
        cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P))) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, φ.liftS_pure]
        exact hTail P s₁ _ coins true
  · change φ.liftS (deliverRM sm₁ cfg (P, c)) = deliverRM sm₂ cfg (P, c)
    unfold deliverRM; rw [φ.liftS_bind, φ.liftS_get]; congr 1; funext s
    cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, φ.liftS_pure]
    cases s.inTransit P.other c with
    | none => exact φ.liftS_pure _
    | some r =>
      dsimp only; rw [φ.liftS_bind, φ.liftS_lift, φ.map_liftM]; congr 1; funext rc
      rw [φ.liftS_bind, φ.liftS_lift, hrecv]; congr 1; funext out
      cases out with
      | none => split_ifs <;> simp [φ.liftS_map, φ.liftS_set, φ.liftS_pure]
      | some x => rcases x with ⟨st', t', i', m'⟩; dsimp only; split_ifs <;> simp [φ.liftS_map, φ.liftS_set]
  · change φ.liftS (injectRM sm₁ Δ qep cfg (P, c)) = injectRM sm₂ Δ qep cfg (P, c)
    unfold injectRM; rw [φ.liftS_bind, φ.liftS_get]; congr 1; funext s
    cases (s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c)) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, φ.liftS_pure]
    rw [φ.liftS_bind, φ.liftS_lift, φ.map_liftM]; congr 1; funext rc
    rw [φ.liftS_bind, φ.liftS_lift, hrecv]; congr 1; funext out
    cases out with
    | none => exact φ.liftS_pure _
    | some x =>
      rcases x with ⟨st', t', i', m'⟩; dsimp only
      split_ifs <;> simp [φ.liftS_map, φ.liftS_set, φ.liftS_pure]
  · exact φ.liftS_liftStateT _

private theorem MonadHom.map_gameRCoinLogged {Coins : Type}
    (φ : MonadHom (WriterT (List Coins) ProbComp) n) {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (sm₂ : SMSchemeRM n Key St Msg Coins RCoins C)
    (hsend : ∀ s msg r, φ.toFun ((smSchemeCoinLogged sm).send s msg r) = sm₂.send s msg r)
    (hrecv : ∀ s c rc, φ.toFun ((smSchemeCoinLogged sm).receive s c rc) = sm₂.receive s c rc)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : Adversary St Msg Coins C) :
    φ.toFun (do
      let b ← liftM ($ᵗ Bool : ProbComp Bool); let k ← liftM ($ᵗ Key : ProbComp Key)
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (GameState St Msg C) (WriterT (List Coins) ProbComp)) +
        oracleImplRM (smSchemeCoinLogged sm) Δ qep cfg
      let (b', s) ← (simulateQ impl A).run ((smSchemeCoinLogged sm).initState k b)
      return (b == b' || s.win)) =
    (do
      let b ← liftM ($ᵗ Bool : ProbComp Bool); let k ← liftM ($ᵗ Key : ProbComp Key)
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GameState St Msg C) n) +
        oracleImplRM sm₂ Δ qep cfg
      let (b', s) ← (simulateQ impl A).run (initState sm.sendPart k b)
      return (b == b' || s.win)) := by
  simp only [φ.map_bind, φ.map_liftM, φ.map_pure]
  congr 1; funext b; congr 1; funext k
  have himpl : ∀ t, φ.liftS
      (((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (GameState St Msg C) (WriterT (List Coins) ProbComp)) +
        oracleImplRM (smSchemeCoinLogged sm) Δ qep cfg) t) =
      (((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GameState St Msg C) n) +
        oracleImplRM sm₂ Δ qep cfg) t) := by
    rintro (u | q)
    · change φ.liftS (StateT.lift (liftM (QueryImpl.ofLift unifSpec ProbComp u))) =
        StateT.lift (liftM (QueryImpl.ofLift unifSpec ProbComp u))
      rw [φ.liftS_lift, φ.map_liftM]
    · exact φ.liftS_oracleImplRM (smSchemeCoinLogged sm) sm₂ hsend hrecv Δ qep cfg q
  have hsim := congrFun (congrArg StateT.run (φ.liftS_simulateQ _ _ himpl A)) (initState sm.sendPart k b)
  exact congrArg (· >>= fun x => pure (b == x.1 || x.2.win)) hsim

end MonadHomLemmas

/-! ## Forgetful homomorphism (`GameRCoinLoggedFaithful`) and `StateT` embedding -/

private def forgetCoinHom (Coins : Type) : MonadHom (WriterT (List Coins) ProbComp) ProbComp where
  toFun m := Prod.fst <$> m.run
  map_pure _ := by simp
  map_bind _ _ := by simp [map_eq_bind_pure_comp, bind_assoc]
  map_liftM c := by
    dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
    simp [Functor.map_map]

private def embedCoinHom (Coins : Type) :
    MonadHom (WriterT (List Coins) ProbComp) (StateT (List Coins) ProbComp) where
  toFun m := fun pre => (fun zw => (zw.1, pre ++ zw.2)) <$> m.run
  map_pure _ := by ext pre; dsimp [StateT.run]; simp
  map_bind _ _ := by
    ext pre; dsimp [StateT.run]
    simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind, List.append_assoc]
    rfl
  map_liftM c := by
    ext pre
    change (fun zw => (zw.1, pre ++ zw.2)) <$> (liftM c : WriterT (List Coins) ProbComp _).run =
      (StateT.lift c).run pre
    dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
    simp [map_eq_bind_pure_comp]

@[expose] def pureCoinSchemeRM {Key St Msg Coins RCoins C : Type}
    (sm : SMSchemeR Key St Msg Coins RCoins C) :
    SMSchemeRM ProbComp Key St Msg Coins RCoins C where
  initA := sm.initA
  initB := sm.initB
  send st m r := pure (sm.send st m r)
  receive st c rc := pure (sm.receive st c rc)

@[expose] def smSchemeCoinState {Key St Msg Coins RCoins C : Type}
    (sm : SMSchemeR Key St Msg Coins RCoins C) :
    SMSchemeRM (StateT (List Coins) ProbComp) Key St Msg Coins RCoins C where
  initA := sm.initA
  initB := sm.initB
  send st m r := fun log => pure (sm.send st m r, log ++ [r])
  receive st c rc := pure (sm.receive st c rc)

theorem oracleImplRM_pure_eq {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (q : (spec St Msg Coins C).Domain) :
    oracleImplRM (pureCoinSchemeRM sm) Δ qep cfg q = oracleImplR sm Δ qep cfg q := by
  rcases q with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · change transmitRM (pureCoinSchemeRM sm) Δ qep cfg (P, m, r) = transmitR sm Δ qep cfg (P, m, r)
    ext gs; unfold transmitRM transmitR transmitImpl SMSchemeR.sendPart pureCoinSchemeRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    cases gs.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
      StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
    congr 1
  · change challRM (pureCoinSchemeRM sm) Δ qep cfg (P, m₀, m₁, r) = challR sm Δ qep cfg (P, m₀, m₁, r)
    ext gs; unfold challRM challR challImpl SMSchemeR.sendPart pureCoinSchemeRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    cases gs.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
      StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
    congr 1
  · change deliverRM (pureCoinSchemeRM sm) cfg (P, c) = deliverR sm cfg (P, c)
    ext gs; unfold deliverRM deliverR pureCoinSchemeRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases gs.win <;> simp only [Bool.false_eq_true, ↓reduceIte]
    cases gs.inTransit P.other c <;> simp only [StateT.run_bind, StateT.run_lift,
      StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
    congr 1
  · change injectRM (pureCoinSchemeRM sm) Δ qep cfg (P, c) = injectR sm Δ qep cfg (P, c)
    ext gs; unfold injectRM injectR pureCoinSchemeRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases (gs.win || (gs.inTransit P.other c).isSome || !(gs.safeInj Δ) || !(cfg.injOK c)) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
        StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc]
    congr 1
  · rfl

/-- Forgetting the send-coin log of `gameRCoinLogged` equals `SM.gameR`. -/
theorem fst_gameRCoinLogged {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (A : Adversary St Msg Coins C) :
    Prod.fst <$> gameRCoinLogged sm Δ qep cfg A = gameR sm Δ qep cfg A := by
  have h := (forgetCoinHom Coins).map_gameRCoinLogged sm (pureCoinSchemeRM sm)
    (fun s m r => by simp [forgetCoinHom, smSchemeCoinLogged, pureCoinSchemeRM, MonadWriter.tell])
    (fun s c rc => by simp [forgetCoinHom, smSchemeCoinLogged, pureCoinSchemeRM]) Δ qep cfg A
  have himpl : oracleImplRM (pureCoinSchemeRM sm) Δ qep cfg = oracleImplR sm Δ qep cfg :=
    funext (oracleImplRM_pure_eq sm Δ qep cfg)
  rw [himpl] at h
  change (forgetCoinHom Coins).toFun _ = _
  simpa [gameR, runR, monadLift_self, bind_assoc] using h

theorem evalDist_fst_gameRCoinLogged {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (A : Adversary St Msg Coins C) :
    𝒟[Prod.fst <$> gameRCoinLogged sm Δ qep cfg A] = 𝒟[gameR sm Δ qep cfg A] :=
  congrArg evalDist (fst_gameRCoinLogged sm Δ qep cfg A)

/-- Forgetting the send-coin log of `gameRCoinLogged` preserves `evalDist` (`GameRCoinLoggedFaithful`). -/
theorem gameRCoinLogged_faithful : GameRCoinLoggedFaithful :=
  fun sm Δ qep cfg A => evalDist_fst_gameRCoinLogged sm Δ qep cfg A

theorem gameRCoinLogged_eq_state {Key St Msg Coins RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType Coins]
    [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (A : Adversary St Msg Coins C) :
    gameRCoinLogged sm Δ qep cfg A =
      (StateT.run · []) do
        let b ← liftM ($ᵗ Bool : ProbComp Bool); let k ← liftM ($ᵗ Key : ProbComp Key)
        let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (GameState St Msg C) (StateT (List Coins) ProbComp)) +
          oracleImplRM (smSchemeCoinState sm) Δ qep cfg
        let (b', s) ← (simulateQ impl A).run (initState sm.sendPart k b)
        return (b == b' || s.win) := by
  have h := (embedCoinHom Coins).map_gameRCoinLogged sm (smSchemeCoinState sm)
    (fun s m r => by ext pre; dsimp [embedCoinHom, smSchemeCoinLogged, smSchemeCoinState, StateT.run]; simp)
    (fun s c rc => by ext pre; dsimp [embedCoinHom, smSchemeCoinLogged, smSchemeCoinState, StateT.run]; simp)
    Δ qep cfg A
  have hnil : ∀ m : WriterT (List Coins) ProbComp Bool, m.run = ((embedCoinHom Coins).toFun m).run [] :=
    fun m => by dsimp [embedCoinHom, StateT.run]; simp
  unfold gameRCoinLogged; rw [hnil]; exact congrArg (StateT.run · []) h

/-! ## Shared state-projection and invariant-guarded coupling -/

section StateCoupling

variable {σ τ ρ α β : Type}

@[expose] def ProjStateEq (π : σ → τ) (m₁ : StateT σ ProbComp α) (m₂ : StateT τ ProbComp α) : Prop :=
  ∀ s : σ, (fun z : α × σ => (z.1, π z.2)) <$> m₁.run s = m₂.run (π s)

@[expose] def ProjStateEqS1 (π : σ → τ)
    (m₁ : StateT ρ (StateT σ ProbComp) α) (m₂ : StateT ρ (StateT τ ProbComp) α) : Prop :=
  ∀ r, ProjStateEq π (m₁.run r) (m₂.run r)

theorem ProjStateEq.pure (π : σ → τ) (a : α) : ProjStateEq π (pure a) (pure a) := fun _ => by simp

theorem ProjStateEq.liftM (π : σ → τ) (c : ProbComp α) : ProjStateEq π (liftM c) (liftM c) :=
  fun _ => by simp [map_eq_bind_pure_comp, bind_assoc]

theorem ProjStateEq.bind {π : σ → τ} {m₁ : StateT σ ProbComp α} {m₂ : StateT τ ProbComp α}
    {k₁ : α → StateT σ ProbComp β} {k₂ : α → StateT τ ProbComp β}
    (hm : ProjStateEq π m₁ m₂) (hk : ∀ a, ProjStateEq π (k₁ a) (k₂ a)) :
    ProjStateEq π (m₁ >>= k₁) (m₂ >>= k₂) := fun s => by
  simp only [StateT.run_bind]; rw [← hm s]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  exact congrArg (m₁.run s >>= ·) (funext fun x => by simpa [map_eq_bind_pure_comp] using hk x.1 x.2)

theorem ProjStateEqS1.pure (π : σ → τ) (a : α) : ProjStateEqS1 (ρ := ρ) π (pure a) (pure a) :=
  fun r => ProjStateEq.pure π (a, r)

theorem ProjStateEqS1.get (π : σ → τ) : ProjStateEqS1 (ρ := ρ) π get get :=
  fun r => ProjStateEq.pure π (r, r)

theorem ProjStateEqS1.set (π : σ → τ) (r' : ρ) : ProjStateEqS1 (ρ := ρ) π (set r') (set r') :=
  fun _ => ProjStateEq.pure π ((), r')

theorem ProjStateEqS1.lift {π : σ → τ} {m₁ : StateT σ ProbComp α} {m₂ : StateT τ ProbComp α}
    (hm : ProjStateEq π m₁ m₂) : ProjStateEqS1 (ρ := ρ) π (StateT.lift m₁) (StateT.lift m₂) :=
  fun r => by simp only [StateT.run_lift]; exact ProjStateEq.bind hm fun a => ProjStateEq.pure π (a, r)

theorem ProjStateEqS1.liftStateT (π : σ → τ) (x : StateT ρ ProbComp α) :
    ProjStateEqS1 π (liftStateT x) (liftStateT x) := fun r => ProjStateEq.liftM π (x r)

theorem ProjStateEqS1.bind {π : σ → τ}
    {m₁ : StateT ρ (StateT σ ProbComp) α} {m₂ : StateT ρ (StateT τ ProbComp) α}
    {k₁ : α → StateT ρ (StateT σ ProbComp) β} {k₂ : α → StateT ρ (StateT τ ProbComp) β}
    (hm : ProjStateEqS1 π m₁ m₂) (hk : ∀ a, ProjStateEqS1 π (k₁ a) (k₂ a)) :
    ProjStateEqS1 π (m₁ >>= k₁) (m₂ >>= k₂) := fun r => by
  simp only [StateT.run_bind]; exact ProjStateEq.bind (hm r) fun x => hk x.1 x.2

theorem ProjStateEqS1.simulateQ {ι : Type} {ospec : OracleSpec ι} (π : σ → τ)
    (impl₁ : QueryImpl ospec (StateT ρ (StateT σ ProbComp)))
    (impl₂ : QueryImpl ospec (StateT ρ (StateT τ ProbComp)))
    (himpl : ∀ t, ProjStateEqS1 π (impl₁ t) (impl₂ t)) (oa : OracleComp ospec α) :
    ProjStateEqS1 π (simulateQ impl₁ oa) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ProjStateEqS1.pure π a
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    exact ProjStateEqS1.bind (himpl t) ih

theorem ProjStateEqS1.sendGuard {St Msg Coins C : Type} [SampleableType Coins] (π : σ → τ)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (P : Party) (r : Option Coins)
    (k₁ : GameState St Msg C → GameState St Msg C → Coins × Bool →
      StateT (GameState St Msg C) (StateT σ ProbComp) (Option C))
    (k₂ : GameState St Msg C → GameState St Msg C → Coins × Bool →
      StateT (GameState St Msg C) (StateT τ ProbComp) (Option C))
    (hk : ∀ s s₁ cb, ProjStateEqS1 π (k₁ s s₁ cb) (k₂ s s₁ cb)) :
    ProjStateEqS1 π
      (do
        let s ← MonadState.get
        if !(cfg.sendOK s P) then return none
        if s.win then return none
        let cb ← StateT.lift (liftM (samIfNec r : ProbComp (Coins × Bool)))
        match s.epMgmt Δ qep P cb.2 with
        | none => return none
        | some s₁ => k₁ s s₁ cb)
      (do
        let s ← MonadState.get
        if !(cfg.sendOK s P) then return none
        if s.win then return none
        let cb ← StateT.lift (liftM (samIfNec r : ProbComp (Coins × Bool)))
        match s.epMgmt Δ qep P cb.2 with
        | none => return none
        | some s₁ => k₂ s s₁ cb) := by
  refine ProjStateEqS1.bind (ProjStateEqS1.get π) fun s => ?_
  cases cfg.sendOK s P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · exact ProjStateEqS1.pure π _
  · cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · refine ProjStateEqS1.bind (ProjStateEqS1.lift (ProjStateEq.liftM π _)) fun cb => ?_
      cases s.epMgmt Δ qep P cb.2 with
      | none => exact ProjStateEqS1.pure π _
      | some s₁ => exact hk s s₁ cb
    · exact ProjStateEqS1.pure π _

structure AgreeInv (inv good : σ → Prop) (m₁ m₂ : StateT σ ProbComp α) : Prop where
  inv₁ : ∀ s, inv s → ∀ z ∈ support (m₁.run s), inv z.2
  inv₂ : ∀ s, inv s → ∀ z ∈ support (m₂.run s), inv z.2
  pres₁ : ∀ s, inv s → ¬ good s → ∀ z ∈ support (m₁.run s), ¬ good z.2
  pres₂ : ∀ s, inv s → ¬ good s → ∀ z ∈ support (m₂.run s), ¬ good z.2
  agree : ∀ s, inv s → good s → ∀ p : α × σ → Prop,
    Pr{let z ← m₁.run s}[p z ∧ good z.2] = Pr{let z ← m₂.run s}[p z ∧ good z.2]

@[expose] def AgreeInvS1 (inv good : σ → Prop)
    (m₁ m₂ : StateT τ (StateT σ ProbComp) α) : Prop :=
  ∀ t, AgreeInv inv good (m₁.run t) (m₂.run t)

theorem AgreeInv.refl {inv good : σ → Prop} {m : StateT σ ProbComp α}
    (hinv : ∀ s, inv s → ∀ z ∈ support (m.run s), inv z.2)
    (hpres : ∀ s, inv s → ¬ good s → ∀ z ∈ support (m.run s), ¬ good z.2) :
    AgreeInv inv good m m := ⟨hinv, hinv, hpres, hpres, fun _ _ _ _ => rfl⟩

theorem AgreeInv.pure (inv good : σ → Prop) (a : α) :
    AgreeInv inv good (pure a : StateT σ ProbComp α) (pure a) :=
  AgreeInv.refl (fun _ _ _ _ => by supp_solve) (fun _ _ _ _ _ => by supp_solve)

theorem AgreeInv.get (inv good : σ → Prop) : AgreeInv inv good (get : StateT σ ProbComp σ) get :=
  AgreeInv.refl (fun _ _ _ _ => by supp_solve) (fun _ _ _ _ _ => by supp_solve)

theorem AgreeInv.liftM (inv good : σ → Prop) (c : ProbComp α) :
    AgreeInv inv good (liftM c : StateT σ ProbComp α) (liftM c) :=
  AgreeInv.refl (fun _ _ _ _ => by supp_solve) (fun _ _ _ _ _ => by supp_solve)

theorem AgreeInv.modify {inv good : σ → Prop} (f : σ → σ)
    (hinv : ∀ s, inv s → inv (f s)) (hpres : ∀ s, inv s → ¬ good s → ¬ good (f s)) :
    AgreeInv inv good (modify f : StateT σ ProbComp PUnit) (modify f) :=
  AgreeInv.refl
    (fun s hs _ _ => by have := hinv s hs; supp_solve)
    (fun s hs hb _ _ => by have := hpres s hs hb; supp_solve)

private theorem ae_indicator_of_pres [MeasurableSpace (α × σ)] [DiscreteMeasurableSpace (α × σ)]
    {inv good : σ → Prop} (c : ProbComp (α × σ)) (k : α → StateT σ ProbComp β)
    (p : β × σ → Prop) (hinv : ∀ x ∈ support c, inv x.2)
    (hpres : ∀ x : α × σ, inv x.2 → ¬ good x.2 → ∀ z ∈ support ((k x.1).run x.2), ¬ good z.2) :
    ∀ᵐ x ∂𝒟[c], Pr{let z ← (k x.1).run x.2}[p z ∧ good z.2] =
      {x : α × σ | inv x.2 ∧ good x.2}.indicator
        (fun x => Pr{let z ← (k x.1).run x.2}[p z ∧ good z.2]) x := by
  let G : Set (α × σ) := {x | inv x.2 ∧ good x.2}
  let F (x : α × σ) : ℝ≥0∞ := Pr{let z ← (k x.1).run x.2}[p z ∧ good z.2]
  change ∀ᵐ x ∂𝒟[c], F x = G.indicator F x; rw [MeasureTheory.ae_iff]
  have hsub : {x : α × σ | ¬ F x = G.indicator F x} ⊆ (support c)ᶜ := by
    intro x hne hsupp; have hix := hinv x hsupp
    by_cases hgx : good x.2
    · exact hne (Set.indicator_of_mem (s := G) ⟨hix, hgx⟩ F).symm
    · have hind : G.indicator F x = 0 := Set.indicator_of_notMem (fun h : x ∈ G => hgx h.2) F
      change ¬ F x = G.indicator F x at hne; rw [hind] at hne
      exact hne (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz ⟨_, hgz⟩ =>
        hpres x hix hgx z hz hgz)
  have hnull : (𝒟[c]) (support c)ᶜ = 0 := by
    change (𝒟[c]) {x | x ∉ support c} = 0
    rw [← prEvent_eq_evalDist_of_discrete]
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun _ hx hnot => hnot hx
  exact MeasureTheory.measure_mono_null hsub hnull

theorem AgreeInv.bind {inv good : σ → Prop}
    {m₁ m₂ : StateT σ ProbComp α} {k₁ k₂ : α → StateT σ ProbComp β}
    (hm : AgreeInv inv good m₁ m₂) (hk : ∀ a, AgreeInv inv good (k₁ a) (k₂ a)) :
    AgreeInv inv good (m₁ >>= k₁) (m₂ >>= k₂) where
  inv₁ s hs z hz := by supp_norm; exact (hk _).inv₁ _ (hm.inv₁ s hs _ ‹_›) _ ‹_›
  inv₂ s hs z hz := by supp_norm; exact (hk _).inv₂ _ (hm.inv₂ s hs _ ‹_›) _ ‹_›
  pres₁ s hs hb z hz := by
    supp_norm; exact (hk _).pres₁ _ (hm.inv₁ s hs _ ‹_›) (hm.pres₁ s hs hb _ ‹_›) _ ‹_›
  pres₂ s hs hb z hz := by
    supp_norm; exact (hk _).pres₂ _ (hm.inv₂ s hs _ ‹_›) (hm.pres₂ s hs hb _ ‹_›) _ ‹_›
  agree s hs hg p := by
    simp only [StateT.run_bind]
    let : MeasurableSpace (α × σ) := ⊤
    let G : Set (α × σ) := {x | inv x.2 ∧ good x.2}
    let F (k : α → StateT σ ProbComp β) (x : α × σ) : ℝ≥0∞ :=
      Pr{let z ← (k x.1).run x.2}[p z ∧ good z.2]
    have hFG : G.indicator (F k₁) = G.indicator (F k₂) := funext fun x => by
      by_cases hx : x ∈ G
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; exact (hk x.1).agree x.2 hx.1 hx.2 p
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    have hae₁ := ae_indicator_of_pres (m₁.run s) k₁ p (hm.inv₁ s hs) (fun x => (hk x.1).pres₁ x.2)
    have hae₂ := ae_indicator_of_pres (m₂.run s) k₂ p (hm.inv₂ s hs) (fun x => (hk x.1).pres₂ x.2)
    have hrestrict : (𝒟[m₁.run s]).restrict G = (𝒟[m₂.run s]).restrict G :=
      Measure.ext fun A hA => by
        have hAG : A ∩ G = {z | (z ∈ A ∧ inv z.2) ∧ good z.2} :=
          Set.ext fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
        rw [Measure.restrict_apply hA, Measure.restrict_apply hA, hAG,
          ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
        exact hm.agree s hs hg (fun z => z ∈ A ∧ inv z.2)
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    change ∫⁻ x, F k₁ x ∂𝒟[m₁.run s] = ∫⁻ x, F k₂ x ∂𝒟[m₂.run s]
    calc ∫⁻ x, F k₁ x ∂𝒟[m₁.run s]
        = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₁.run s] := by
            rw [← hFG]; exact MeasureTheory.lintegral_congr_ae hae₁
      _ = ∫⁻ x, F k₂ x ∂((𝒟[m₁.run s]).restrict G) := lintegral_indicator MeasurableSet.of_discrete _
      _ = ∫⁻ x, F k₂ x ∂((𝒟[m₂.run s]).restrict G) := by rw [hrestrict]
      _ = ∫⁻ x, G.indicator (F k₂) x ∂𝒟[m₂.run s] :=
            (lintegral_indicator MeasurableSet.of_discrete _).symm
      _ = ∫⁻ x, F k₂ x ∂𝒟[m₂.run s] := (MeasureTheory.lintegral_congr_ae hae₂).symm

theorem AgreeInvS1.pure (inv good : σ → Prop) (a : α) :
    AgreeInvS1 inv good (pure a : StateT τ (StateT σ ProbComp) α) (pure a) :=
  fun t => AgreeInv.pure inv good (a, t)

theorem AgreeInvS1.get (inv good : σ → Prop) :
    AgreeInvS1 inv good (get : StateT τ (StateT σ ProbComp) τ) get :=
  fun t => AgreeInv.pure inv good (t, t)

theorem AgreeInvS1.set (inv good : σ → Prop) (t' : τ) :
    AgreeInvS1 inv good (set t' : StateT τ (StateT σ ProbComp) PUnit) (set t') :=
  fun _ => AgreeInv.pure inv good ((), t')

theorem AgreeInvS1.lift {inv good : σ → Prop} {m₁ m₂ : StateT σ ProbComp α}
    (hm : AgreeInv inv good m₁ m₂) :
    AgreeInvS1 inv good (StateT.lift m₁ : StateT τ (StateT σ ProbComp) α) (StateT.lift m₂) :=
  fun t => by simp only [StateT.run_lift]; exact AgreeInv.bind hm fun a => AgreeInv.pure inv good (a, t)

theorem AgreeInvS1.liftStateT (inv good : σ → Prop) (x : StateT τ ProbComp α) :
    AgreeInvS1 inv good (liftStateT x : StateT τ (StateT σ ProbComp) α) (liftStateT x) :=
  fun t => AgreeInv.liftM inv good (x t)

theorem AgreeInvS1.bind {inv good : σ → Prop}
    {m₁ m₂ : StateT τ (StateT σ ProbComp) α} {k₁ k₂ : α → StateT τ (StateT σ ProbComp) β}
    (hm : AgreeInvS1 inv good m₁ m₂) (hk : ∀ a, AgreeInvS1 inv good (k₁ a) (k₂ a)) :
    AgreeInvS1 inv good (m₁ >>= k₁) (m₂ >>= k₂) :=
  fun t => by simp only [StateT.run_bind]; exact AgreeInv.bind (hm t) fun x => hk x.1 x.2

theorem AgreeInvS1.simulateQ {ι : Type} {ospec : OracleSpec ι} {inv good : σ → Prop}
    (impl₁ impl₂ : QueryImpl ospec (StateT τ (StateT σ ProbComp)))
    (himpl : ∀ q, AgreeInvS1 inv good (impl₁ q) (impl₂ q)) (oa : OracleComp ospec α) :
    AgreeInvS1 inv good (simulateQ impl₁ oa) (simulateQ impl₂ oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact AgreeInvS1.pure inv good a
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query]
    exact AgreeInvS1.bind (himpl q) ih

theorem AgreeInvS1.sendGuard {St Msg Coins C : Type} [SampleableType Coins] (inv good : σ → Prop)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (P : Party) (r : Option Coins)
    (k₁ k₂ : GameState St Msg C → GameState St Msg C → Coins × Bool →
      StateT (GameState St Msg C) (StateT σ ProbComp) (Option C))
    (hk : ∀ s s₁ cb, AgreeInvS1 inv good (k₁ s s₁ cb) (k₂ s s₁ cb)) :
    AgreeInvS1 inv good
      (do
        let s ← MonadState.get
        if !(cfg.sendOK s P) then return none
        if s.win then return none
        let cb ← StateT.lift (liftM (samIfNec r : ProbComp (Coins × Bool)))
        match s.epMgmt Δ qep P cb.2 with
        | none => return none
        | some s₁ => k₁ s s₁ cb)
      (do
        let s ← MonadState.get
        if !(cfg.sendOK s P) then return none
        if s.win then return none
        let cb ← StateT.lift (liftM (samIfNec r : ProbComp (Coins × Bool)))
        match s.epMgmt Δ qep P cb.2 with
        | none => return none
        | some s₁ => k₂ s s₁ cb) := by
  refine AgreeInvS1.bind (AgreeInvS1.get inv good) fun s => ?_
  cases cfg.sendOK s P <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · exact AgreeInvS1.pure inv good _
  · cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · refine AgreeInvS1.bind (AgreeInvS1.lift (AgreeInv.liftM inv good _)) fun cb => ?_
      cases s.epMgmt Δ qep P cb.2 with
      | none => exact AgreeInvS1.pure inv good _
      | some s₁ => exact hk s s₁ cb
    · exact AgreeInvS1.pure inv good _

end StateCoupling

/-! ## Boolean distance and bias transfer -/

theorem prEvent_le_of_support_imp {α : Type} (m : ProbComp α) (p q : α → Prop)
    (h : ∀ x ∈ support m, p x → q x) :
    Pr{let x ← m}[p x] ≤ Pr{let x ← m}[q x] := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  have hzero : Pr{let x ← m}[p x ∧ ¬ q x] = 0 :=
    prEvent_eq_zero_of_forall_mem_support m _ fun x hx ⟨hp, hnq⟩ => hnq (h x hx hp)
  rw [prEvent_eq_evalDist_of_discrete] at hzero
  have hsub : {x : α | p x} ⊆ {x | q x} ∪ {x | p x ∧ ¬ q x} :=
    fun x hp => by by_cases hq : q x <;> [exact Or.inl hq; exact Or.inr ⟨hp, hq⟩]
  calc (𝒟[m]) {x | p x} ≤ (𝒟[m]) ({x | q x} ∪ {x | p x ∧ ¬ q x}) := MeasureTheory.measure_mono hsub
    _ ≤ (𝒟[m]) {x | q x} + (𝒟[m]) {x | p x ∧ ¬ q x} := MeasureTheory.measure_union_le _ _
    _ = (𝒟[m]) {x | q x} := by rw [hzero, add_zero]

theorem boolDist_fst_le_prEvent_of_good_le {β : Type}
    (exp : ProbComp (Bool × β)) (exp₀ : ProbComp Bool) (badEv : Bool × β → Prop)
    (hgood : ∀ b : Bool, Pr{let z ← exp}[z.1 = b ∧ ¬ badEv z] ≤ Pr{let b' ← exp₀}[b' = b]) :
    (𝒟[Prod.fst <$> exp]).boolDist (𝒟[exp₀]) ≤ Pr{let z ← exp}[badEv z] := by
  let : MeasurableSpace (Bool × β) := ⊤
  refine Measure.boolDist_le_of_apply_le _ _ fun b => ?_
  have hsing : ({b} : Set Bool) = {x | x = b} := Set.ext fun _ => Set.mem_singleton_iff
  have hfst : (𝒟[Prod.fst <$> exp]) {b} = (𝒟[exp]) {z | z.1 = b} := by
    rw [hsing, ← prEvent_eq_evalDist_of_discrete, prEvent_map, prEvent_eq_evalDist_of_discrete]
  have hrhs : (𝒟[exp₀]) {b} = Pr{let b' ← exp₀}[b' = b] := by
    rw [hsing, ← prEvent_eq_evalDist_of_discrete]
  rw [hfst, hrhs]
  have hsub : {z : Bool × β | z.1 = b} ⊆ {z | z.1 = b ∧ ¬ badEv z} ∪ {z | badEv z} :=
    fun z hz => by by_cases hb : badEv z <;> [exact Or.inr hb; exact Or.inl ⟨hz, hb⟩]
  calc (𝒟[exp]) {z | z.1 = b}
      ≤ (𝒟[exp]) ({z | z.1 = b ∧ ¬ badEv z} ∪ {z | badEv z}) := MeasureTheory.measure_mono hsub
    _ ≤ (𝒟[exp]) {z | z.1 = b ∧ ¬ badEv z} + (𝒟[exp]) {z | badEv z} :=
        MeasureTheory.measure_union_le _ _
    _ = Pr{let z ← exp}[z.1 = b ∧ ¬ badEv z] + Pr{let z ← exp}[badEv z] := by
        rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
    _ ≤ Pr{let b' ← exp₀}[b' = b] + Pr{let z ← exp}[badEv z] := by gcongr; exact hgood b

theorem boolBias_le_add_two_mul_of_boolDist_le (μ ν : Measure Bool)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε : ℝ≥0∞) (h : μ.boolDist ν ≤ ε) :
    μ.boolBias ≤ ν.boolBias + 2 * ε := by
  have hbd : μ.boolDist ν = ENNReal.absDiff (μ {true}) (ν {true}) := Measure.boolDist.eq_1 μ ν
  calc μ.boolBias = 2 * ENNReal.absDiff (μ {true}) (1 / 2) :=
        Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure μ
    _ ≤ 2 * (ENNReal.absDiff (μ {true}) (ν {true}) + ENNReal.absDiff (ν {true}) (1 / 2)) := by
        gcongr; exact ENNReal.absDiff_triangle _ _ _
    _ = 2 * ENNReal.absDiff (ν {true}) (1 / 2) + 2 * μ.boolDist ν := by rw [← hbd]; ring
    _ = ν.boolBias + 2 * μ.boolDist ν := by
        rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure ν]
    _ ≤ ν.boolBias + 2 * ε := by gcongr

end Computational.Proofs.SpecLemmas.Session.GameRCoinLogged

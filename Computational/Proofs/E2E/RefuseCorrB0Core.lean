/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SpkHop1A -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.UniformStartHop -- proof-setup: allow-public-import

/-!
# Generic `Adversary.refuseCorrB0` SM game wrapper

**Checked by Lean.** Defines the `Adversary.refuseCorrB0` wrapper enforcing `noBobCorrInEpoch0`
(`DEV-LS33`) and `noBobCorrWhileAliceBelowEpoch10` (`DEV-LS34`) locally, and proves query-bound
preservation (`refuseCorrB0_queries`) and exact R-game equivalence (`gameR_withNoCorrB0_eq`).
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.RefuseCorrB0

open CryptoGames CryptoGames.SM CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalSession CBC
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E CryptoVerification.E2E.Relabel CryptoVerification.E2E.Relabel.GameEq
  CryptoVerification.E2E.HeadlineU CryptoVerification.E2E.SpkHop1

/-- Add `noBobCorrInEpoch0` (`DEV-LS33`) and `noBobCorrWhileAliceBelowEpoch10` (`DEV-LS34`) to `cfg.corrOK`. -/
@[expose] def withNoCorrB0 {St Msg C : Type} (cfg : ConfigR St Msg C) : ConfigR St Msg C :=
  { cfg with corrOK := fun s P => cfg.corrOK s P && noBobCorrInEpoch0 s P && noBobCorrWhileAliceBelowEpoch10 s P }

/-- Observable game-state shadow tracked by the `refuseCorrB0` wrapper: party epochs,
within-epoch indices, and in-transit `(pos, ct)` pairs. -/
structure RefuseState (C : Type) where
  epoch : Party → ℕ := fun _ => 0
  idx : Party → ℕ := fun _ => 0
  trans : List (SM.Pos × C) := []

namespace RefuseState

variable {C : Type}

@[expose] def onSend (rs : RefuseState C) (P : Party) (c : C) : RefuseState C :=
  let ep' :=
    if P.sendsIn (rs.epoch P + 1) then Function.update rs.epoch P (rs.epoch P + 1) else rs.epoch
  let idx₀ := if P.sendsIn (rs.epoch P + 1) then Function.update rs.idx P 0 else rs.idx
  let pos : SM.Pos := ⟨P, ep' P, idx₀ P + 1⟩
  { epoch := ep'
    idx := Function.update idx₀ P (idx₀ P + 1)
    trans := (pos, c) :: rs.trans }

@[expose] def onAccept (rs : RefuseState C) (P : Party) (pos : SM.Pos) : RefuseState C :=
  { rs with
    epoch := Function.update rs.epoch P (max (rs.epoch P) pos.epoch)
    trans := rs.trans.filter (fun pc => pc.1 != pos) }

@[expose] def onDeliver [DecidableEq C] (rs : RefuseState C) (P : Party) (c : C) : RefuseState C :=
  match rs.trans.find? (fun pc => pc.1.sender == P.other && decide (pc.2 = c)) with
  | some (pos, _) => rs.onAccept P pos
  | none => rs

@[expose] def ofGameState {St Msg : Type} (s : GameState St Msg C) : RefuseState C :=
  { epoch := s.epoch
    idx := s.idx
    trans := s.trans.map (fun r => (r.pos, r.ct)) }

end RefuseState

abbrev RefuseM (St Msg Coins C : Type) := StateT (RefuseState C) (AdversaryComp St Msg Coins C)

@[expose] def refuseTransmit {St Msg Coins C : Type} :
    QueryImpl ((Party × Msg × Option Coins) →ₒ Option C) (RefuseM St Msg Coins C) :=
  fun ⟨P, m, r⟩ => do
    let res ← StateT.lift (transmitQuery (St := St) P m r)
    match res with
    | some c => let rs ← get; set (rs.onSend P c)
    | none => pure ()
    return res

@[expose] def refuseChall {St Msg Coins C : Type} :
    QueryImpl ((Party × Msg × Msg × Option Coins) →ₒ Option C) (RefuseM St Msg Coins C) :=
  fun ⟨P, m₀, m₁, r⟩ => do
    let res ← StateT.lift (challQuery (St := St) P m₀ m₁ r)
    match res with
    | some c => let rs ← get; set (rs.onSend P c)
    | none => pure ()
    return res

@[expose] def refuseDeliver {St Msg Coins C : Type} [DecidableEq C] :
    QueryImpl ((Party × C) →ₒ Option (RecvResult Msg)) (RefuseM St Msg Coins C) :=
  fun ⟨P, c⟩ => do
    let res ← StateT.lift (deliverQuery (St := St) (Coins := Coins) P c)
    match res with
    | some (.accepted _ _ _) => let rs ← get; set (rs.onDeliver P c)
    | _ => pure ()
    return res

@[expose] def refuseInject {St Msg Coins C : Type} :
    QueryImpl ((Party × C) →ₒ Option (RecvResult Msg)) (RefuseM St Msg Coins C) :=
  fun ⟨P, c⟩ => do
    let res ← StateT.lift (injectQuery (St := St) (Coins := Coins) P c)
    match res with
    | some (.accepted t' i' _) => let rs ← get; set (rs.onAccept P ⟨P.other, t', i'⟩)
    | _ => pure ()
    return res

@[expose] def refuseCorr {St Msg Coins C : Type} :
    QueryImpl (Party →ₒ Option St) (RefuseM St Msg Coins C) :=
  fun P => do
    let rs ← get
    if (P == .B && (rs.epoch .B == 0)) || (P == .B && decide (rs.epoch .A < 10)) then
      return none
    else
      StateT.lift (corrQuery (Msg := Msg) (Coins := Coins) (C := C) P)

@[expose] def refuseCorrB0Impl {St Msg Coins C : Type} [DecidableEq C] :
    QueryImpl (unifSpec + spec St Msg Coins C) (RefuseM St Msg Coins C) :=
  HAdd.hAdd
    (fun n => StateT.lift (query (spec := unifSpec + spec St Msg Coins C) (.inl n)) :
      QueryImpl unifSpec (RefuseM St Msg Coins C))
    (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd
      (refuseTransmit (St := St) (Msg := Msg) (Coins := Coins) (C := C))
      (refuseChall (St := St) (Msg := Msg) (Coins := Coins) (C := C)))
      (refuseDeliver (St := St) (Msg := Msg) (Coins := Coins) (C := C)))
      (refuseInject (St := St) (Msg := Msg) (Coins := Coins) (C := C)))
      (refuseCorr (St := St) (Msg := Msg) (Coins := Coins) (C := C)))

/-- Wrap `A` to refuse `corr-B` locally in epoch 0 (`DEV-LS33`) and while `epoch A < 10`
(`DEV-LS34`). -/
@[expose] def _root_.CryptoGames.SM.Adversary.refuseCorrB0 {St Msg Coins C : Type} [DecidableEq C]
    (A : Adversary St Msg Coins C) : Adversary St Msg Coins C :=
  (simulateQ refuseCorrB0Impl A).run' {}

section Queries

variable {St Msg Coins C : Type} [DecidableEq C]

omit [DecidableEq C] in
private lemma query_eq_liftM (t : (unifSpec + spec St Msg Coins C).Domain) :
    (query (spec := unifSpec + spec St Msg Coins C) t : AdversaryComp St Msg Coins C _) =
      liftM ((unifSpec + spec St Msg Coins C).query t) := rfl

private lemma stateT_lift_run {m : Type → Type} [Monad m] {σ α : Type} (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

omit [DecidableEq C] in
private lemma isQueryBoundP_lift_inr_bind {β : Type} (q : (spec St Msg Coins C).Domain)
    (k : (spec St Msg Coins C).Range q → RefuseM St Msg Coins C β) (rs : RefuseState C)
    (hk : ∀ a, IsQueryBoundP ((k a).run rs) (· matches Sum.inr _) 0) :
    IsQueryBoundP
      ((StateT.lift (query (spec := unifSpec + spec St Msg Coins C) (.inr q)) >>= k).run rs)
      (· matches Sum.inr _) 1 := by
  simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
  rw [query_eq_liftM, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr Nat.zero_lt_one, hk⟩

/-- Query bounds carry over to `A.refuseCorrB0`. -/
theorem refuseCorrB0_queries (A : Adversary St Msg Coins C) (q : ℕ)
    (hq : MakesAtMostQueries A q) :
    MakesAtMostQueries A.refuseCorrB0 q := by
  unfold MakesAtMostQueries Adversary.refuseCorrB0
  rw [StateT.run'_eq, isQueryBoundP_map_iff]
  refine IsQueryBoundP.simulateQ_run_of_step hq ?_ ?_ ({} : RefuseState C)
  · rintro (n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)) hp rs
    · cases hp
    · change IsQueryBoundP ((refuseTransmit (St := St) (Msg := Msg) (Coins := Coins) (C := C) (P, m, r)).run rs) _ 1
      unfold refuseTransmit transmitQuery
      exact isQueryBoundP_lift_inr_bind _ _ rs fun res => by cases res <;> simp
    · change IsQueryBoundP ((refuseChall (St := St) (Msg := Msg) (Coins := Coins) (C := C) (P, m₀, m₁, r)).run rs) _ 1
      unfold refuseChall challQuery
      exact isQueryBoundP_lift_inr_bind _ _ rs fun res => by cases res <;> simp
    · change IsQueryBoundP ((refuseDeliver (St := St) (Msg := Msg) (Coins := Coins) (C := C) (P, c)).run rs) _ 1
      unfold refuseDeliver deliverQuery
      exact isQueryBoundP_lift_inr_bind _ _ rs fun res => by
        cases res with | none => simp | some rr => cases rr <;> simp
    · change IsQueryBoundP ((refuseInject (St := St) (Msg := Msg) (Coins := Coins) (C := C) (P, c)).run rs) _ 1
      unfold refuseInject injectQuery
      exact isQueryBoundP_lift_inr_bind _ _ rs fun res => by
        cases res with | none => simp | some rr => cases rr <;> simp
    · change IsQueryBoundP ((refuseCorr (St := St) (Msg := Msg) (Coins := Coins) (C := C) P).run rs) _ 1
      unfold refuseCorr corrQuery; simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · exact isQueryBoundP_pure _ _ 1
      · simp only [stateT_lift_run]; rw [query_eq_liftM, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr Nat.zero_lt_one, fun _ => by simp⟩
  · rintro (n | o) hnp rs
    · change IsQueryBoundP
        ((StateT.lift (query (spec := unifSpec + spec St Msg Coins C) (.inl n)) :
          RefuseM St Msg Coins C _).run rs) _ 0
      simp only [stateT_lift_run]; rw [query_eq_liftM, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by rintro ⟨⟩), fun _ => by simp⟩
    · exact absurd rfl hnp

end Queries

section Coupling

variable {Key St Msg Coins RCoins C : Type}
variable [DecidableEq Msg] [DecidableEq C] [SampleableType Coins] [SampleableType RCoins]

private abbrev fullImplG (sm : SMSchemeR Key St Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl (unifSpec + spec St Msg Coins C) (StateT (GameState St Msg C) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GameState St Msg C) ProbComp) +
    oracleImplR sm Δ qep cfg

omit [DecidableEq Msg] [DecidableEq C] in
theorem ofGameState_record_epMgmt {s s₁ : GameState St Msg C} {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hep : s.epMgmt Δ qep P bad = some s₁) (st' : St) (m : Msg) (c : C) (isChall : Bool) :
    RefuseState.ofGameState (s₁.record Δ P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩ isChall) =
      (RefuseState.ofGameState s).onSend P c := by
  unfold GameState.epMgmt at hep
  cases hsends : P.sendsIn (s.epoch P + 1) <;>
    simp only [hsends, ↓reduceIte, Bool.false_eq_true] at hep <;>
    split at hep
  · contradiction
  · injection hep with hep; subst hep
    simp [RefuseState.ofGameState, RefuseState.onSend, GameState.record, hsends]
  · contradiction
  · injection hep with hep; subst hep
    split <;> simp [RefuseState.ofGameState, RefuseState.onSend, GameState.record,
      GameState.leak, hsends]

omit [DecidableEq Msg] [DecidableEq C] in
theorem ofGameState_accept (s : GameState St Msg C) (P : Party) (st' : St) (pos : SM.Pos) :
    RefuseState.ofGameState (s.accept P st' pos) = (RefuseState.ofGameState s).onAccept P pos := by
  simp only [RefuseState.ofGameState, RefuseState.onAccept, GameState.accept, GameState.delete]
  rw [List.filter_map]; rfl

omit [DecidableEq Msg] in
theorem onDeliver_ofGameState_of_inTransit {s : GameState St Msg C}
    {P : Party} {c : C} {r : Record Msg C} (htr : s.inTransit P.other c = some r) (st' : St) :
    (RefuseState.ofGameState s).onDeliver P c =
      RefuseState.ofGameState (s.accept P st' r.pos) := by
  have hfind : (s.trans.map (fun r => (r.pos, r.ct))).find?
      (fun pc => pc.1.sender == P.other && decide (pc.2 = c)) = some (r.pos, r.ct) := by
    unfold GameState.inTransit at htr; rw [List.find?_map]
    change Option.map (fun r => (r.pos, r.ct))
      (s.trans.find? (fun r => r.pos.sender == P.other && decide (r.ct = c))) = some (r.pos, r.ct)
    rw [htr]; rfl
  unfold RefuseState.onDeliver
  change (match (s.trans.map (fun r => (r.pos, r.ct))).find?
      (fun pc => pc.1.sender == P.other && decide (pc.2 = c)) with
    | some (pos, _) => (RefuseState.ofGameState s).onAccept P pos
    | none => RefuseState.ofGameState s) = RefuseState.ofGameState (s.accept P st' r.pos)
  rw [hfind, ofGameState_accept]

omit [DecidableEq Msg] [DecidableEq C] in
@[simp] theorem ofGameState_afterCorr (s : GameState St Msg C) (P : Party) :
    RefuseState.ofGameState (s.afterCorr P) = RefuseState.ofGameState s := rfl

omit [DecidableEq Msg] [DecidableEq C] in
@[simp] theorem ofGameState_with_win (s : GameState St Msg C) (w : Bool) :
    RefuseState.ofGameState { s with win := w } = RefuseState.ofGameState s := rfl

private theorem refuseSend_step_eq
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (P : Party) (r : Option Coins) (checkCh : GameState St Msg C → Bool)
    (mkMsg : GameState St Msg C → GameState St Msg C → Msg) (isCh : Bool)
    (s : GameState St Msg C) :
    let body (c : ConfigR St Msg C) : StateT (GameState St Msg C) ProbComp (Option C) :=
      if !c.sendOK s P then pure none
      else do
        let s ← get
        if s.win then return none
        let (coins, bad) ← liftM (samIfNec r)
        match s.epMgmt Δ qep P bad with
        | none => return none
        | some s₁ =>
          if checkCh s₁ then return none
          let m := mkMsg s s₁
          let out := sm.sendPart.send (s₁.st P) m coins
          set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isCh)
          return some out.2
    ((body cfg).run s >>= fun p =>
      (simulateQ (fullImplG sm Δ qep cfg)
        ((match p.1 with
          | some c => (do let rs ← get; set (rs.onSend P c); pure p.1 : RefuseM St Msg Coins C (Option C))
          | none => pure p.1).run (RefuseState.ofGameState s))).run p.2) =
      (fun p => ((p.1, RefuseState.ofGameState p.2), p.2)) <$>
        ((body (withNoCorrB0 cfg)).run s) := by
  intro body; dsimp only [body]; unfold withNoCorrB0; simp only [map_eq_bind_pure_comp]
  by_cases hok : cfg.sendOK s P = true
  · by_cases hwin : s.win = true
    · simp [hok, hwin]
    · simp only [hok, hwin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        StateT.run_get, StateT.run_monadLift, bind_assoc, pure_bind]
      refine bind_congr fun cb => ?_
      cases hep : s.epMgmt Δ qep P cb.2 with
      | none => simp
      | some s₁ =>
        dsimp only []
        by_cases hch : checkCh s₁ = true
        · simp [hch]
        · simp [hch, ofGameState_record_epMgmt hep _ (mkMsg s s₁) _ isCh]
  · simp [hok]

private theorem refuseCorrB0_step_eq
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (t : (unifSpec + spec St Msg Coins C).Domain) (s : GameState St Msg C) :
    (simulateQ (fullImplG sm Δ qep cfg)
      ((refuseCorrB0Impl t).run (RefuseState.ofGameState s))).run s =
      (fun p => ((p.1, RefuseState.ofGameState p.2), p.2)) <$>
        (fullImplG sm Δ qep (withNoCorrB0 cfg) t).run s := by
  rcases t with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · simp only [refuseCorrB0Impl, QueryImpl.add_apply, stateT_lift_run, simulateQ_bind,
      simulateQ_pure, simulateQ_oracleSpec_query, fullImplG]
    change ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>=
        fun u => pure ((u, RefuseState.ofGameState s), s)) =
      (fun p => ((p.1, RefuseState.ofGameState p.2), p.2)) <$>
        ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun u => pure (u, s))
    simp [map_eq_bind_pure_comp, bind_assoc]
  · simp only [refuseCorrB0Impl, QueryImpl.add_apply, fullImplG, oracleImplR, refuseTransmit,
      StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, simulateQ_bind, transmitQuery,
      simulateQ_oracleSpec_query, transmitR, transmitImpl, StateT.run_get]
    exact refuseSend_step_eq sm Δ qep cfg P r (fun _ => false) (fun _ _ => m) false s
  · simp only [refuseCorrB0Impl, QueryImpl.add_apply, fullImplG, oracleImplR, refuseChall,
      StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, simulateQ_bind, challQuery,
      simulateQ_oracleSpec_query, challR, challImpl, StateT.run_get]
    exact refuseSend_step_eq sm Δ qep cfg P r
      (fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
      (fun s s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)) true s
  · simp only [refuseCorrB0Impl, QueryImpl.add_apply, fullImplG, oracleImplR, refuseDeliver,
      StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, simulateQ_bind, deliverQuery,
      simulateQ_oracleSpec_query, map_eq_bind_pure_comp, deliverR, withNoCorrB0, StateT.run_get]
    cases hwin : s.win
    · cases htr : s.inTransit P.other c with
      | none => simp
      | some r =>
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          bind_assoc, pure_bind]
        refine bind_congr fun rc => ?_
        cases sm.receive (s.st P) c rc with
        | none => dsimp only []; split_ifs <;> simp
        | some v => rcases v with ⟨st', t', i', m'⟩; dsimp only []; split_ifs <;> simp [onDeliver_ofGameState_of_inTransit htr st']
    · simp
  · simp only [refuseCorrB0Impl, QueryImpl.add_apply, fullImplG, oracleImplR, refuseInject,
      StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, simulateQ_bind, injectQuery,
      simulateQ_oracleSpec_query, map_eq_bind_pure_comp, injectR, withNoCorrB0, StateT.run_get]
    by_cases hcond : (s.win || (s.inTransit P.other c).isSome || !s.safeInj Δ || !cfg.injOK c) = true
    · simp [hcond]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        bind_assoc, pure_bind]
      refine bind_congr fun rc => ?_
      cases sm.receive (s.st P) c rc with
      | none => simp
      | some v => rcases v with ⟨st', t', i', m'⟩; dsimp only []; split_ifs <;> simp [ofGameState_accept]
  · simp only [refuseCorrB0Impl, QueryImpl.add_apply, fullImplG, oracleImplR, refuseCorr,
      corrR, withNoCorrB0, noBobCorrInEpoch0, noBobCorrWhileAliceBelowEpoch10,
      StateT.run_bind, StateT.run_get, pure_bind]
    have hepB : (RefuseState.ofGameState s).epoch .B = s.epoch .B := rfl
    have hepA : (RefuseState.ofGameState s).epoch .A = s.epoch .A := rfl
    rw [hepB, hepA]
    cases hB0 : (P == .B && (s.epoch .B == 0)) <;> cases hBW : (P == .B && decide (s.epoch .A < 10))
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true,
        stateT_lift_run, simulateQ_bind, simulateQ_pure, corrQuery, simulateQ_oracleSpec_query,
        QueryImpl.add_apply, corrR, StateT.run_bind, StateT.run_get, pure_bind,
        map_eq_bind_pure_comp]
      split_ifs <;> simp
    · simp
    · simp
    · simp

private theorem simulateQ_refuseCorrB0_run_eq
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    {α : Type} (oa : AdversaryComp St Msg Coins C α) (s : GameState St Msg C) :
    Prod.map Prod.fst id <$>
      (simulateQ (fullImplG sm Δ qep cfg)
        ((simulateQ refuseCorrB0Impl oa).run (RefuseState.ofGameState s))).run s =
      (simulateQ (fullImplG sm Δ qep (withNoCorrB0 cfg)) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rw [refuseCorrB0_step_eq sm Δ qep cfg t s, bind_map_left, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr_of_support _ _ _ fun z _ => ?_
    dsimp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [← ih z.1 z.2, map_eq_bind_pure_comp]

/-- Running `A` in `withNoCorrB0 cfg` produces the same R-game distribution as running
`A.refuseCorrB0` in `cfg`. -/
theorem gameR_withNoCorrB0_eq [SampleableType Key]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (_hsendOK : cfg.sendOK = noBobSendInEpoch0 := by rfl)
    (A : Adversary St Msg Coins C) :
    gameR sm Δ qep (withNoCorrB0 cfg) A =
      gameR sm Δ qep cfg A.refuseCorrB0 := by
  unfold gameR runR Adversary.refuseCorrB0
  simp only [bind_assoc]
  refine bind_congr fun b => bind_congr fun k => ?_
  have hinit : RefuseState.ofGameState (initState sm.sendPart k b) = {} := rfl
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, ← hinit]
  exact congrArg (fun m => m >>= fun x => pure (b == x.1 || x.2.win))
    (simulateQ_refuseCorrB0_run_eq sm Δ qep cfg A (initState sm.sendPart k b)).symm

end Coupling

@[simp] theorem sessionSchemeU_eq_libSessionU (P : Params Bytes Unit) (ℓ : ℕ) :
    sessionSchemeU P ℓ = libSessionU P ℓ := rfl

@[simp] theorem configSpkS_eq_configR1OnCurveSpk {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) {St Msg : Type} :
    (configRefuseEarlyBobCorr decT encT : SM.ConfigR St Msg Bytes) =
      configR1OnCurveSpk (ratchetKeyAdmissible protoSignalCodec decT encT) := rfl

end CryptoVerification.E2E.RefuseCorrB0

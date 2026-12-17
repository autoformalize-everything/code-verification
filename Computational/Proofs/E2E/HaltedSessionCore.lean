/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.UniformStartHop -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.RefuseCorrB0Core -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SignedAdv -- proof-setup: allow-public-import
public import Computational.Specifications.Game.StatementPqOomFlag
public import Computational.Specifications.Session.StatementIdsModel
public import LibsignalBinary.UntrustedSpecs.SpqrV1.Encaps1TotalDefs
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.Theorem8And12Statements

/-!
# Parametric `HaltedTracker` session core

Defines parametric online-halted SM R-game combinators (`HaltedTracker`, `gameRGenHalted`), proves
`Adversary.refuseCorrB0` commutation, and proves the halted uniform-start PRG hop
(`boolBias_mixUGenHaltedWithSpqr_le`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.HaltedSessionCore

open scoped ENNReal
open MeasureTheory (Measure)
open OracleComp OracleSpec

open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.Ratchet (RootKey rootKdf)
open CryptoGames.Ratchet.LibsignalInst
  (configR1OnCurve ratchetKeyAdmissible libsignalSessionScheme libsignalSessionSchemeFromEpoch0Keys)
open CryptoGames.Ratchet.LibsignalSim (rootKdfAsPrg configEpoch0Distinguisher)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey IdentityKey Params Spqr)
open CryptoGames.LibsignalSM (LibAdv)
open CryptoGames.SM
  (ConfigR GameState Adversary AdversaryComp RecvResult spec initState samIfNec
   noBobSendInEpoch0 inWindow
   deliverR injectR corrR transmitQuery challQuery deliverQuery injectQuery corrQuery)
open CryptoGames.SM.Construction (boolBias_le_add_two_mul_boolDist)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E
  (Bytes liftStateT paramsIdsWithSpqr sessionSchemeU configRefuseEarlyBobCorr
   noBobCorrInEpoch0 noBobCorrWhileAliceBelowEpoch10)
open CryptoVerification.E2E.HeadlineU (libSessionU sample_prod_bindU)
open CryptoVerification.E2E.Relabel.GameEq (simulateQ_oracleSpec_query bind_congr_of_support)
open CryptoVerification.E2E.RefuseCorrB0
  (withNoCorrB0 RefuseState RefuseM refuseTransmit refuseChall refuseDeliver refuseInject refuseCorr
   refuseCorrB0Impl ofGameState_record_epMgmt ofGameState_accept onDeliver_ofGameState_of_inTransit)
open CryptoVerification.E2E.Signed (prgAvg prgReal_avg prgIdeal_avg)

/-! ## Shallow online-halted definitions -/

abbrev paramsV1 (Z : Crypto) (K : MlKem) (idA idB : IdentityKey) : Params Bytes (BitVec 512) :=
  paramsIdsWithSpqr Z (spqrV1SessionUniformCoins Z.F K) idA idB

/-- Two-layer state monad threading `GameState St Msg C` over a per-session tracker `Tr`. -/
abbrev GenHaltedM (Tr St Msg C : Type) : Type → Type :=
  StateT (GameState St Msg C) (StateT Tr ProbComp)

@[simp] theorem liftStateT_run_state {σ τ α : Type}
    (x : StateT σ ProbComp α) (s : σ) (t : τ) :
    ((liftStateT (n := StateT τ ProbComp) x).run s).run t = (x.run s >>= fun a => pure (a, t)) := by
  change (StateT.lift (x.run s)).run t = _
  simp [StateT.run_lift, map_eq_bind_pure_comp]

@[simp] theorem stateT_lift_get_run {σ τ : Type} (s : σ) (t : τ) :
    ((StateT.lift get : StateT σ (StateT τ ProbComp) τ).run s).run t = pure ((t, s), t) := by
  simp [StateT.run_lift, StateT.run_get]

@[simp] theorem stateT_lift_set_run {σ τ : Type} (t' : τ) (s : σ) (t : τ) :
    ((StateT.lift (set t') : StateT σ (StateT τ ProbComp) PUnit).run s).run t =
      pure (((), s), t') := by
  simp [StateT.run_lift, StateT.run_set]

/-- Parametric per-session online halt tracker (`checkHalt`, `onSend`, `onAccept`). -/
structure HaltedTracker (Tr Coins C : Type) where
  checkHalt : Tr → Party → Coins → Option Tr
  onSend : Tr → Party → Coins → C → Tr
  onAccept : Tr → Party → C → Tr

@[expose] def sendStepGenHalted {Tr Key St Msg Coins RCoins C : Type} [SampleableType Coins]
    (ht : HaltedTracker Tr Coins C) (sm : SMSchemeR Key St Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (P : Party) (r : Option Coins)
    (checkCh : GameState St Msg C → Bool) (mkMsg : GameState St Msg C → GameState St Msg C → Msg)
    (isCh : Bool) : GenHaltedM Tr St Msg C (Option C) := do
  let s ← get
  if !(cfg.sendOK s P) then return none
  if s.win then return none
  let (coins, bad) ← (liftM (samIfNec r) : GenHaltedM Tr St Msg C (Coins × Bool))
  match s.epMgmt Δ qep P bad with
  | none => return none
  | some s₁ =>
    if checkCh s₁ then return none
    let tr ← StateT.lift get
    match ht.checkHalt tr P coins with
    | some tr_h => StateT.lift (set tr_h); return none
    | none =>
      let m := mkMsg s s₁
      let out := sm.send (s₁.st P) m coins
      set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isCh)
      StateT.lift (set (ht.onSend tr P coins out.2))
      return some out.2

@[expose] def transmitRGenHalted {Tr Key St Msg Coins RCoins C : Type}
    [SampleableType Coins] (ht : HaltedTracker Tr Coins C)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Option Coins) →ₒ Option C) (GenHaltedM Tr St Msg C) :=
  fun ⟨P, m, r⟩ => sendStepGenHalted ht sm Δ qep cfg P r (fun _ => false) (fun _ _ => m) false

@[expose] def challRGenHalted {Tr Key St Msg Coins RCoins C : Type}
    [SampleableType Coins] (ht : HaltedTracker Tr Coins C)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Msg × Option Coins) →ₒ Option C) (GenHaltedM Tr St Msg C) :=
  fun ⟨P, m₀, m₁, r⟩ =>
    sendStepGenHalted ht sm Δ qep cfg P r
      (fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
      (fun s s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)) true

@[expose] def deliverRGenHalted {Tr Key St Msg Coins RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins] (ht : HaltedTracker Tr Coins C)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × C) →ₒ Option (RecvResult Msg)) (GenHaltedM Tr St Msg C) :=
  fun ⟨Q, w⟩ => do
    let res ← liftStateT (deliverR sm cfg ⟨Q, w⟩)
    match res with
    | some (.accepted _ _ _) => StateT.lift (modify fun tr => ht.onAccept tr Q w)
    | _ => pure ()
    return res

@[expose] def oracleImplRGenHalted {Tr Key St Msg Coins RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Coins] [SampleableType RCoins] (ht : HaltedTracker Tr Coins C)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl (spec St Msg Coins C) (GenHaltedM Tr St Msg C) :=
  transmitRGenHalted ht sm Δ qep cfg + challRGenHalted ht sm Δ qep cfg +
    deliverRGenHalted ht sm cfg +
    ((fun q => liftStateT (injectR sm Δ qep cfg q)) :
      QueryImpl ((Party × C) →ₒ Option (RecvResult Msg)) (GenHaltedM Tr St Msg C)) +
    ((fun P => liftStateT (corrR cfg P)) : QueryImpl (Party →ₒ Option St) (GenHaltedM Tr St Msg C))

@[expose] def runRGenHalted {Tr Key St Msg Coins RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Key] [SampleableType Coins] [SampleableType RCoins]
    (initTr : Key → Tr) (ht : HaltedTracker Tr Coins C)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (b : Bool) (A : Adversary St Msg Coins C) :
    ProbComp ((Bool × GameState St Msg C) × Tr) := do
  let k ← ($ᵗ Key : ProbComp Key)
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (GenHaltedM Tr St Msg C) +
    oracleImplRGenHalted ht sm Δ qep cfg
  ((simulateQ impl A).run (initState sm.sendPart k b)).run (initTr k)

/-- Tracker-halted SM R-game returning `((b == b' || s.win), tr)`. -/
@[expose] def gameRGenHalted {Tr Key St Msg Coins RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType Key] [SampleableType Coins] [SampleableType RCoins]
    (initTr : Key → Tr) (ht : HaltedTracker Tr Coins C)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (A : Adversary St Msg Coins C) : ProbComp (Bool × Tr) := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let ((b', s), tr) ← runRGenHalted initTr ht sm Δ qep cfg b A
  return ((b == b' || s.win), tr)

/-- Online tracker-halted uniform-start PRG distinguisher on `(rk0, ck0)`. -/
@[expose] def uniformStartDistinguisherGenHalted {Tr PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    (initTrRest : (BitVec 256 × BitVec 256 × BitVec 256) → Tr)
    (ht : HaltedTracker Tr PQC (List (BitVec 8))) (P : Params PQ PQC) (ℓ : ℕ)
    (cfg : ConfigR (GhostState PQ) (Plain ℓ) (List (BitVec 8))) (qep : ℕ)
    (A : Adversary (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))) :
    PRGScheme.PRGAdversary (RootKey × BitVec 256) := fun rc => do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let ((b', s), _) ←
    runRGenHalted (fun k => initTrRest k.2) ht
      (libsignalSessionSchemeFromEpoch0Keys P ℓ rc.1 rc.2) 3 qep cfg b A
  return (b == b' || s.win)

/-- Online tracker-halted `eps0Event` in `libsignalSessionScheme`. -/
@[expose] def eps0EventGenHalted {Tr PQ PQC Pt : Type} [Inhabited PQ] [SampleableType PQC]
    (initTr : (RootKey × BitVec 256 × BitVec 256 × BitVec 256) → Tr)
    (ht : HaltedTracker Tr PQC (List (BitVec 8))) (P : Params PQ PQC) (ℓ : ℕ)
    (encPt : Pt → List (BitVec 8)) (lam : Pt) (onImage : List (BitVec 8) → Bool) (qep : ℕ)
    (A : LibAdv PQ PQC ℓ) : ProbComp Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let ((_, s), _) ← runRGenHalted initTr ht (libsignalSessionScheme P ℓ encPt lam) 3 qep
    (configEpoch0Distinguisher onImage) b A
  return (decide (0 < s.maxAcc .A 0) || s.win) && !(s.corrs.contains (.B, 0))

/-- Online tracker-halted `epoch0Distinguisher` on `(rk0, ck0)`. -/
@[expose] def epoch0DistinguisherGenHalted {Tr PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
    (initTrRest : (BitVec 256 × BitVec 256 × BitVec 256) → Tr)
    (ht : HaltedTracker Tr PQC (List (BitVec 8))) (P : Params PQ PQC) (ℓ : ℕ)
    (onImage : List (BitVec 8) → Bool) (qep : ℕ)
    (A : Adversary (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))) :
    PRGScheme.PRGAdversary (RootKey × BitVec 256) := fun rc => do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let ((_, s), _) ←
    runRGenHalted (fun k => initTrRest k.2) ht
      (libsignalSessionSchemeFromEpoch0Keys P ℓ rc.1 rc.2) 3 qep
      (configEpoch0Distinguisher onImage) b A
  return (decide (0 < s.maxAcc .A 0) || s.win) && !(s.corrs.contains (.B, 0))

/-- Build a `HaltedTracker (T0 × List (C × Party)) (BitVec 512) C` from a per-send step `stepSend`,
halt predicate `candSome`, sticky latch `candLatch`, and chronological delivery step `stepDeliver`
(indexing `honestWires.reverse.findIdx?`). -/
@[expose] def mkStepDeliverTracker {T0 C : Type} [DecidableEq C]
    (stepSend : T0 → Party → BitVec 512 → T0) (candSome : T0 → Bool)
    (candLatch : T0 → T0 → T0) (stepDeliver : T0 → Party → ℕ → T0) :
    HaltedTracker (T0 × List (C × Party)) (BitVec 512) C where
  checkHalt := fun ⟨tr, hw⟩ P coins =>
    let tr' := stepSend tr P coins
    if candSome tr' then some (candLatch tr tr', hw) else none
  onSend := fun ⟨tr, hw⟩ P coins w => (stepSend tr P coins, (w, P) :: hw)
  onAccept := fun ⟨tr, hw⟩ Q w =>
    match hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) with
    | some j => (stepDeliver tr Q j, hw)
    | none => (tr, hw)

/-! ## `Adversary.refuseCorrB0` commutation on `gameRGenHalted` -/

section RefuseCoupling

variable {Tr Key St Msg Coins RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
  [SampleableType Coins] [SampleableType RCoins]

private abbrev fullImplGGenHalted (ht : HaltedTracker Tr Coins C)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl (unifSpec + spec St Msg Coins C) (GenHaltedM Tr St Msg C) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (GenHaltedM Tr St Msg C) +
    oracleImplRGenHalted ht sm Δ qep cfg

private theorem stateT_lift_run {m : Type → Type} [Monad m] {σ α : Type} (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

private theorem sendStepGenHalted_refuse_eq
    (ht : HaltedTracker Tr Coins C) (sm : SMSchemeR Key St Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (P : Party) (r : Option Coins)
    (checkCh : GameState St Msg C → Bool) (mkMsg : GameState St Msg C → GameState St Msg C → Msg)
    (isCh : Bool) (s : GameState St Msg C) (tr : Tr) :
    ((((sendStepGenHalted ht sm Δ qep cfg P r checkCh mkMsg isCh).run s).run tr) >>= fun p =>
      ((simulateQ (fullImplGGenHalted ht sm Δ qep cfg)
        ((match p.1.1 with
          | some c => (do let rs ← get; set (rs.onSend P c); pure p.1.1 : RefuseM St Msg Coins C (Option C))
          | none => pure p.1.1).run (RefuseState.ofGameState s))).run p.1.2).run p.2) =
      (fun z => (((z.1.1, RefuseState.ofGameState z.1.2), z.1.2), z.2)) <$>
        (((sendStepGenHalted ht sm Δ qep (withNoCorrB0 cfg) P r checkCh mkMsg isCh).run s).run tr) := by
  unfold sendStepGenHalted withNoCorrB0
  simp only [StateT.run_bind, StateT.run_get, pure_bind, map_eq_bind_pure_comp]
  by_cases hok : cfg.sendOK s P = true
  · by_cases hwin : s.win = true
    · simp [hok, hwin]
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwin,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
      refine bind_congr fun cb => ?_
      cases hep : s.epMgmt Δ qep P cb.2 with
      | none => simp
      | some s₁ =>
        dsimp only []
        by_cases hch : checkCh s₁ = true
        · simp [hch]
        · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_get_run, pure_bind]
          cases ht.checkHalt tr P cb.1 with
          | some _ => simp
          | none => simp [ofGameState_record_epMgmt hep _ (mkMsg s s₁) _ isCh]
  · simp [hok]

private theorem refuseCorrB0_genHalted_step_eq
    (ht : HaltedTracker Tr Coins C) (sm : SMSchemeR Key St Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (t : (unifSpec + spec St Msg Coins C).Domain) (s : GameState St Msg C) (tr : Tr) :
    (((simulateQ (fullImplGGenHalted ht sm Δ qep cfg)
        ((refuseCorrB0Impl t).run (RefuseState.ofGameState s))).run s).run tr) =
      (fun z => (((z.1.1, RefuseState.ofGameState z.1.2), z.1.2), z.2)) <$>
        (((fullImplGGenHalted ht sm Δ qep (withNoCorrB0 cfg) t).run s).run tr) := by
  rcases t with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · simp only [refuseCorrB0Impl, QueryImpl.add_apply, stateT_lift_run, simulateQ_bind,
      simulateQ_pure, simulateQ_oracleSpec_query, fullImplGGenHalted]
    change ((((StateT.lift (liftM (OracleSpec.query (spec := unifSpec) n)) :
          GenHaltedM Tr St Msg C _) >>= fun u => pure (u, RefuseState.ofGameState s)).run s).run tr) =
      (fun z => (((z.1.1, RefuseState.ofGameState z.1.2), z.1.2), z.2)) <$>
        (((StateT.lift (liftM (OracleSpec.query (spec := unifSpec) n)) :
          GenHaltedM Tr St Msg C _).run s).run tr)
    simp [StateT.run_lift, StateT.run_monadLift, map_eq_bind_pure_comp, bind_assoc]
  · simp only [refuseCorrB0Impl, QueryImpl.add_apply, fullImplGGenHalted, oracleImplRGenHalted,
      refuseTransmit, StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, simulateQ_bind,
      transmitQuery, simulateQ_oracleSpec_query, transmitRGenHalted]
    exact sendStepGenHalted_refuse_eq ht sm Δ qep cfg P r (fun _ => false) (fun _ _ => m) false s tr
  · simp only [refuseCorrB0Impl, QueryImpl.add_apply, fullImplGGenHalted, oracleImplRGenHalted,
      refuseChall, StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, simulateQ_bind,
      challQuery, simulateQ_oracleSpec_query, challRGenHalted]
    exact sendStepGenHalted_refuse_eq ht sm Δ qep cfg P r
      (fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
      (fun s s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)) true s tr
  · simp only [refuseCorrB0Impl, QueryImpl.add_apply, fullImplGGenHalted, oracleImplRGenHalted,
      refuseDeliver, StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, simulateQ_bind,
      deliverQuery, simulateQ_oracleSpec_query, map_eq_bind_pure_comp, deliverRGenHalted,
      deliverR, withNoCorrB0, liftStateT_run_state, StateT.run_get]
    cases hwin : s.win
    · cases htr : s.inTransit P.other c with
      | none => simp
      | some r =>
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, bind_assoc, pure_bind]
        refine bind_congr fun rc => ?_
        cases sm.receive (s.st P) c rc with
        | none => dsimp only []; split_ifs <;> simp [simulateQ_pure]
        | some v =>
          rcases v with ⟨st', t', i', m'⟩; dsimp only []
          split_ifs <;> simp [onDeliver_ofGameState_of_inTransit htr st', simulateQ_pure, StateT.run_lift, StateT.run_modify]
    · simp
  · simp only [refuseCorrB0Impl, QueryImpl.add_apply, fullImplGGenHalted, oracleImplRGenHalted,
      refuseInject, StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, simulateQ_bind,
      injectQuery, simulateQ_oracleSpec_query, map_eq_bind_pure_comp, injectR, withNoCorrB0,
      liftStateT_run_state, StateT.run_get]
    by_cases hcond : (s.win || (s.inTransit P.other c).isSome || !s.safeInj Δ || !cfg.injOK c) = true
    · simp [hcond]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, bind_assoc, pure_bind]
      refine bind_congr fun rc => ?_
      cases sm.receive (s.st P) c rc with
      | none => simp [simulateQ_pure]
      | some v => rcases v with ⟨st', t', i', m'⟩; dsimp only []; split_ifs <;> simp [*, ofGameState_accept, simulateQ_pure]
  · simp only [refuseCorrB0Impl, QueryImpl.add_apply, fullImplGGenHalted, oracleImplRGenHalted,
      refuseCorr, corrR, withNoCorrB0, noBobCorrInEpoch0, noBobCorrWhileAliceBelowEpoch10,
      liftStateT_run_state, StateT.run_bind, StateT.run_get, pure_bind]
    have hepB : (RefuseState.ofGameState s).epoch .B = s.epoch .B := rfl
    have hepA : (RefuseState.ofGameState s).epoch .A = s.epoch .A := rfl
    rw [hepB, hepA]
    by_cases hB0 : (P == .B && (s.epoch .B == 0)) = true <;>
      by_cases hBW : (P == .B && decide (s.epoch .A < 10)) = true
    · simp [hB0, hBW]
    · simp [hB0, hBW]
    · simp [hB0, hBW]
    · simp only [hB0, hBW, Bool.false_eq_true, Bool.or_self, ↓reduceIte, Bool.not_false, Bool.and_true,
        stateT_lift_run, simulateQ_bind, simulateQ_pure, corrQuery, simulateQ_oracleSpec_query,
        QueryImpl.add_apply, liftStateT_run_state, StateT.run_bind, StateT.run_get,
        pure_bind, map_eq_bind_pure_comp]
      split_ifs <;> simp

private theorem simulateQ_refuseCorrB0_genHalted_run_eq
    (ht : HaltedTracker Tr Coins C) (sm : SMSchemeR Key St Msg Coins RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    {α : Type} (oa : AdversaryComp St Msg Coins C α) (s : GameState St Msg C) (tr : Tr) :
    Prod.map (Prod.map Prod.fst id) id <$>
      (((simulateQ (fullImplGGenHalted ht sm Δ qep cfg)
        ((simulateQ refuseCorrB0Impl oa).run (RefuseState.ofGameState s))).run s).run tr) =
      (((simulateQ (fullImplGGenHalted ht sm Δ qep (withNoCorrB0 cfg)) oa).run s).run tr) := by
  induction oa using OracleComp.inductionOn generalizing s tr with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rw [refuseCorrB0_genHalted_step_eq ht sm Δ qep cfg t s tr, bind_map_left,
      map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr_of_support _ _ _ fun z _ => ?_
    dsimp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [← ih z.1.1 z.1.2 z.2, map_eq_bind_pure_comp]

/-- Running `A` in `withNoCorrB0 cfg` under `gameRGenHalted` equals running `A.refuseCorrB0` in
`cfg`. -/
theorem gameRGenHalted_withNoCorrB0_eq [SampleableType Key]
    (initTr : Key → Tr) (ht : HaltedTracker Tr Coins C)
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (_hsendOK : cfg.sendOK = noBobSendInEpoch0 := by rfl)
    (A : Adversary St Msg Coins C) :
    gameRGenHalted initTr ht sm Δ qep (withNoCorrB0 cfg) A =
      gameRGenHalted initTr ht sm Δ qep cfg A.refuseCorrB0 := by
  unfold gameRGenHalted runRGenHalted Adversary.refuseCorrB0
  simp only [bind_assoc]
  refine bind_congr fun b => bind_congr fun k => ?_
  have hinit : RefuseState.ofGameState (initState sm.sendPart k b) = {} := rfl
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, StateT.run_map, ← hinit]
  exact congrArg (fun m => m >>= fun z => pure ((b == z.1.1 || z.1.2.win), z.2))
    (simulateQ_refuseCorrB0_genHalted_run_eq ht sm Δ qep cfg A
      (initState sm.sendPart k b) (initTr k)).symm

end RefuseCoupling

/-! ## Halted uniform-start PRG hop -/

section UniformStartGenHalted

theorem evalDist_runRGenHalted_eq_bind_fromEpoch0 {Tr PQ PQC Key₁ : Type}
    [Inhabited PQ] [SampleableType PQC] [SampleableType Key₁]
    (initTrRest : (BitVec 256 × BitVec 256 × BitVec 256) → Tr)
    (ht : HaltedTracker Tr PQC (List (BitVec 8))) (P : Params PQ PQC) (ℓ : ℕ)
    (cfg : ConfigR (GhostState PQ) (Plain ℓ) (List (BitVec 8))) (qep : ℕ)
    (sm : SMSchemeR (Key₁ × BitVec 256 × BitVec 256 × BitVec 256)
      (GhostState PQ) (Plain ℓ) PQC (BitVec 256) (List (BitVec 8)))
    (f : Key₁ → RootKey × BitVec 256)
    (horacle : ∀ rk0 ck0,
      oracleImplRGenHalted ht (libsignalSessionSchemeFromEpoch0Keys P ℓ rk0 ck0) 3 qep cfg =
        oracleImplRGenHalted ht sm 3 qep cfg)
    (hinit : ∀ (k₁ : Key₁) (rk' : RootKey) (rest : BitVec 256 × BitVec 256 × BitVec 256) (b : Bool),
      initState (libsignalSessionSchemeFromEpoch0Keys P ℓ (f k₁).1 (f k₁).2).sendPart (rk', rest) b =
        initState sm.sendPart (k₁, rest) b)
    (obs : Bool → ((Bool × GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))) × Tr) → Bool)
    (A : Adversary (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
        runRGenHalted (fun k => initTrRest k.2) ht sm 3 qep cfg b A >>= fun z => pure (obs b z)] =
      𝒟[($ᵗ Key₁ : ProbComp Key₁) >>= fun k₁ => ($ᵗ Bool : ProbComp Bool) >>= fun b =>
        runRGenHalted (fun k => initTrRest k.2) ht
          (libsignalSessionSchemeFromEpoch0Keys P ℓ (f k₁).1 (f k₁).2) 3 qep cfg b A >>=
          fun z => pure (obs b z)] := by
  unfold runRGenHalted
  simp only [bind_assoc, horacle]
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ Key₁) ($ᵗ Bool)]
  refine evalDist_bind_congr ($ᵗ Bool) _ _ fun b => ?_
  rw [sample_prod_bindU]
  refine evalDist_bind_congr ($ᵗ Key₁) _ _ fun k₁ => ?_
  symm
  rw [sample_prod_bindU]
  simp only [hinit k₁]
  exact OracleComp.evalDist_bind_const ($ᵗ RootKey) _

/-- Halted U-mixture hop (`paramsIdsWithSpqr`): rewrites `configRefuseEarlyBobCorr` via
`Adversary.refuseCorrB0` and transitions from uniform start to KDF start via
`uniformStartDistinguisherGenHalted`. -/
theorem boolBias_mixUGenHaltedWithSpqr_le {Tr Pt α : Type}
    (initTrRest : (BitVec 256 × BitVec 256 × BitVec 256) → Tr)
    (ht : HaltedTracker Tr (BitVec 512) Bytes)
    (Z : Crypto) (spqr : Spqr Bytes (BitVec 512)) {ℓ : ℕ}
    (encPt : Pt → Bytes) (lam : Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep : ℕ) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    (𝒟[oa >>= fun o =>
        Prod.fst <$> gameRGenHalted (fun k => initTrRest k.2) ht
          (sessionSchemeU (paramsIdsWithSpqr Z spqr (ida o) (idb o)) ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT) (A o)]).boolBias ≤
      (𝒟[oa >>= fun o =>
          Prod.fst <$> gameRGenHalted (fun k => initTrRest k.2) ht
            (libsignalSessionScheme (paramsIdsWithSpqr Z spqr (ida o) (idb o)) ℓ encPt lam) 3 qep
            (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT))
            (A o).refuseCorrB0]).boolBias
        + 2 * (rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
          (prgAvg oa fun o => uniformStartDistinguisherGenHalted initTrRest ht
            (paramsIdsWithSpqr Z spqr (ida o) (idb o)) ℓ
            (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)) qep
            (A o).refuseCorrB0) := by
  let P := fun o => paramsIdsWithSpqr Z spqr (ida o) (idb o)
  let cfg := configR1OnCurve (St := GhostState Bytes) (Msg := Plain ℓ)
    (ratchetKeyAdmissible protoSignalCodec decT encT)
  have hfst : ∀ {Key : Type} [SampleableType Key] (initTr : Key → Tr)
      (sm : SMSchemeR Key (GhostState Bytes) (Plain ℓ) (BitVec 512) (BitVec 256) Bytes)
      (c : ConfigR (GhostState Bytes) (Plain ℓ) Bytes) (B : LibAdv Bytes (BitVec 512) ℓ),
      Prod.fst <$> gameRGenHalted initTr ht sm 3 qep c B =
        (($ᵗ Bool : ProbComp Bool) >>= fun b =>
          runRGenHalted initTr ht sm 3 qep c b B >>= fun z => pure (b == z.1.1 || z.1.2.win)) := by
    intro Key _ initTr sm c B; unfold gameRGenHalted; simp [map_bind]
  have hU_gen : ∀ (P0 : Params Bytes (BitVec 512)) (B : LibAdv Bytes (BitVec 512) ℓ),
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
          runRGenHalted (fun k => initTrRest k.2) ht (libSessionU P0 ℓ) 3 qep cfg b B >>=
            fun z => pure (b == z.1.1 || z.1.2.win)] =
        𝒟[($ᵗ (RootKey × BitVec 256) : ProbComp (RootKey × BitVec 256)) >>= fun k₁ =>
            ($ᵗ Bool : ProbComp Bool) >>= fun b =>
            runRGenHalted (fun k => initTrRest k.2) ht
              (libsignalSessionSchemeFromEpoch0Keys P0 ℓ k₁.1 k₁.2) 3 qep cfg b B >>=
              fun z => pure (b == z.1.1 || z.1.2.win)] := fun P0 B =>
    evalDist_runRGenHalted_eq_bind_fromEpoch0 initTrRest ht P0 ℓ cfg qep (libSessionU P0 ℓ) id
      (by intro _ _; unfold oracleImplRGenHalted transmitRGenHalted challRGenHalted sendStepGenHalted
            deliverRGenHalted deliverR injectR corrR libsignalSessionSchemeFromEpoch0Keys libSessionU; rfl)
      (by intro _ _ _ _; unfold initState SMSchemeR.sendPart libsignalSessionSchemeFromEpoch0Keys libSessionU; rfl)
      (fun b z => b == z.1.1 || z.1.2.win) B
  have hR_gen : ∀ (P0 : Params Bytes (BitVec 512)) (B : LibAdv Bytes (BitVec 512) ℓ),
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
          runRGenHalted (fun k => initTrRest k.2) ht (libsignalSessionScheme P0 ℓ encPt lam) 3 qep cfg b B >>=
            fun z => pure (b == z.1.1 || z.1.2.win)] =
        𝒟[($ᵗ RootKey : ProbComp RootKey) >>= fun rk =>
            ($ᵗ Bool : ProbComp Bool) >>= fun b =>
            runRGenHalted (fun k => initTrRest k.2) ht
              (libsignalSessionSchemeFromEpoch0Keys P0 ℓ (rootKdf P0.C.F rk (encPt lam)).1
                (rootKdf P0.C.F rk (encPt lam)).2) 3 qep cfg b B >>=
              fun z => pure (b == z.1.1 || z.1.2.win)] := fun P0 B =>
    evalDist_runRGenHalted_eq_bind_fromEpoch0 initTrRest ht P0 ℓ cfg qep
      (libsignalSessionScheme P0 ℓ encPt lam) (fun rk => rootKdf P0.C.F rk (encPt lam))
      (by intro _ _; unfold oracleImplRGenHalted transmitRGenHalted challRGenHalted sendStepGenHalted
            deliverRGenHalted deliverR injectR corrR libsignalSessionSchemeFromEpoch0Keys libsignalSessionScheme; rfl)
      (by intro _ _ _ _; unfold initState SMSchemeR.sendPart libsignalSessionSchemeFromEpoch0Keys libsignalSessionScheme; rfl)
      (fun b z => b == z.1.1 || z.1.2.win) B
  have hU : 𝒟[oa >>= fun o => Prod.fst <$> gameRGenHalted (fun k => initTrRest k.2) ht
        (sessionSchemeU (P o) ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) (A o)] =
      𝒟[PRGScheme.prgIdealExperiment (prgAvg oa fun o =>
        uniformStartDistinguisherGenHalted initTrRest ht (P o) ℓ cfg qep (A o).refuseCorrB0)] := by
    rw [prgIdeal_avg]
    refine evalDist_bind_congr _ _ _ fun o => ?_
    rw [show sessionSchemeU (P o) ℓ = libSessionU (P o) ℓ from rfl,
      show (configRefuseEarlyBobCorr decT encT : ConfigR (GhostState Bytes) (Plain ℓ) Bytes) =
        withNoCorrB0 cfg from rfl,
      gameRGenHalted_withNoCorrB0_eq _ ht _ 3 qep _ rfl (A o), hfst]
    exact hU_gen (P o) (A o).refuseCorrB0
  have hR : 𝒟[oa >>= fun o => Prod.fst <$> gameRGenHalted (fun k => initTrRest k.2) ht
        (libsignalSessionScheme (P o) ℓ encPt lam) 3 qep cfg (A o).refuseCorrB0] =
      𝒟[(rootKdfAsPrg Z.F (encPt lam)).prgRealExperiment (prgAvg oa fun o =>
        uniformStartDistinguisherGenHalted initTrRest ht (P o) ℓ cfg qep (A o).refuseCorrB0)] := by
    rw [prgReal_avg]
    refine evalDist_bind_congr _ _ _ fun o => ?_
    rw [hfst]
    exact hR_gen (P o) (A o).refuseCorrB0
  unfold PRGScheme.prgAdvantage
  rw [hU, hR, Measure.boolDist_comm 𝒟[(rootKdfAsPrg Z.F (encPt lam)).prgRealExperiment _]]
  exact boolBias_le_add_two_mul_boolDist _ _

end UniformStartGenHalted

end Computational.Proofs.E2E.HaltedSessionCore

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.CoinLoggedSemantics -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedDefs -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.GenericGameModel
import Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound
import Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import VCVio.EvalDist.MeasureTVDist.Event
import VCVio.EvalDist.Monad.Basic
import VCVio.EvalDist.ProbabilityBounds
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Per-Session Coin-Log Coupling for Legacy `ModelKemFailProb`

**Checked by Lean.** Establishes the genuine per-session coupling between the unhalted model
experiment `bhE2EExpWithKi` (`ComposedAdvantage (modelIface ...)`), the per-session tagged
coin-logged experiment `modelExpCoinLogged` (`ModelKemFailProb`), and the `kemFailCoreTracker`-
halted multi-session experiment `bhE2EExpWithKiSessionTracked`:

`ComposedAdvantage (modelIface ...) A ≤ 𝒟[bhE2EExpWithKiSessionTracked ...].boolBias + 2 * ModelKemFailProb ... A`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.PerSessionCoinLogCoupling

open OracleComp OracleSpec
open scoped ENNReal BigOperators
open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey ShaCompress)
open CryptoGames.SM (ConfigR GameState RecvResult corrR deliverR injectR samIfNec spec)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes spqrV1SessionUniformCoins)
open CryptoVerification.E2E (BHModelInst BHE2EDrvState BHE2ESmResp Bytes ComposedAdvantage
  SampledSessionKey allTestedSessionsFresh bhDecodePreKeyMsgE bhDrvKiQueryOk bhE2EDrvInstClean
  bhE2EDrvWon bhE2EFinishStartSpk bhE2EGuard bhE2EInstIkACorr bhE2EMirror bhExpectedPreKeyMsg
  bhHdrOfPreKeyMsg bhInitRegId bhIsBobAcceptSMResp bhIsBobRecvSMQuery bhKiRefusedByInstMeta
  bhPackSmResp bhTargetGameSpec bhUnpackSmResp composedExp_modelIface composedSpec
  compositionLocalStart configRefuseEarlyBobCorr deliverRM injectRM liftStateT modelAdvRun
  modelIface oracleImplRM paramsIdsWithSpqr sessionSchemeFixedSpk shortCiphertext wirePrekey)
open CryptoVerification.E2E.Abstract (CoinLogM ModelKemFailProb bhE2EDrvImplWithCoinLogged
  bhE2EStepLocalSmCoinLogged modelCoinLogBad modelExpCoinLogged perSessionCoinLog
  smSchemeTaggedCoinLogged)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (bhE2EDrvImplWithSessionTracked
  bhE2EExpWithKiSessionTracked bhE2ELocalStartSessionTracked bhE2EStepLocalSmSessionTracked
  challRSessionTracked deliverRSessionTracked oracleImplRSessionTracked smSchemeTrackState
  transmitRSessionTracked)
open Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound
  (bhE2EExpWithKiGhostTrackFull bhE2EExpWithKiSessionTrackedFull
   bhE2EExpWithKiSessionTrackedFull_good_eq_ghost fst_bhE2EExpWithKiGhostTrackFull
   fst_bhE2EExpWithKiSessionTrackedFull kemFailGhostTracker)
open Computational.Proofs.SpecLemmas.Session.HonestCoinsKemFailBound
  (boolBias_le_add_two_mul_of_boolDist_le boolDist_fst_le_prEvent_of_good_le)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (KemFailSessionTrack
  KemTrackLoggedInv cand_eq_none_of_kemTrackLoggedInv initKemFailSessionTrack initKemFailTrack
  kemTrackLoggedInv_init kemTrackLoggedInv_stepKemFailDeliver kemTrackLoggedInv_stepKemFailSend
  stepKemFailDeliver stepKemFailSend)

/-! ## 1. Per-session coin-log and `CoinLogM` monad helpers -/

private local instance instLawfulMonadCoinLogM : LawfulMonad CoinLogM :=
  LawfulMonad.mk' (id_map := fun {_} _ => by ext; simp) (pure_bind := fun {_ _} _ _ => by ext; simp)
    (bind_assoc := fun {_ _ _} _ _ _ => by ext; simp) (bind_pure_comp := fun {_ _} _ _ => by ext; simp)

private theorem writer_run_pure {α : Type} (a : α) : (pure a : CoinLogM α).run = pure (a, []) := rfl
private theorem writer_run_tell (w : List (ℕ × BitVec 512)) : (MonadWriter.tell w : CoinLogM PUnit).run = pure ((),
    w) := rfl
private theorem writer_run_bind {α β : Type} (m : CoinLogM α) (f : α → CoinLogM β) :
    (m >>= f).run = (m.run >>= fun p => (f p.1).run >>= fun q => pure (q.1, p.2 ++ q.2)) := by
  simp [WriterT.run_bind, map_eq_bind_pure_comp]
private theorem liftM_coinLogM_run {α : Type} (m : ProbComp α) :
    (liftM m : CoinLogM α).run = (m >>= fun a => pure (a, [])) := by
  dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell, WriterT.run]
  simp [map_eq_bind_pure_comp]
private theorem liftStateT_coinLogM_run {σ α : Type} (m : StateT σ ProbComp α) (s : σ) :
    ((liftStateT m : StateT σ CoinLogM α).run s).run = (m.run s >>= fun x => pure (x, [])) := by
  unfold liftStateT
  dsimp [StateT.run, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell, WriterT.run]
  simp [map_eq_bind_pure_comp]
private theorem liftWC_run {σ₁ σ₂ α : Type} (m : CoinLogM α) (s : σ₁) (tr : σ₂) :
    (((StateT.lift (StateT.lift m) : StateT σ₁ (StateT σ₂ CoinLogM) α).run s).run tr).run =
      (m.run >>= fun p => pure (((p.1, s), tr), p.2)) := by simp [StateT.run_lift]
private theorem modW_run {σ₁ σ₂ : Type} (f : σ₂ → σ₂) (s : σ₁) (tr : σ₂) :
    (((StateT.lift (modify f) : StateT σ₁ (StateT σ₂ CoinLogM) PUnit).run s).run tr).run = pure ((((), s),
      f tr), []) := rfl
private theorem liftST_run {σ₁ σ₂ α : Type} (m : StateT σ₁ ProbComp α) (s : σ₁) (tr : σ₂) :
    (((liftStateT m : StateT σ₁ (StateT σ₂ CoinLogM) α).run s).run tr).run = (m.run s >>= fun x => pure ((x,
      tr), [])) := by
  unfold liftStateT
  dsimp [StateT.run, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift, WriterT.liftTell,
    WriterT.run]
  simp [map_eq_bind_pure_comp, bind_assoc]
private theorem liftUnif_coinLogM_run {σ : Type} (n : ℕ) (s : σ) :
    ((liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) : StateT σ CoinLogM _).run s).run =
      ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun v => pure ((v, s), [])) := by
  dsimp [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift, StateT.run, WriterT.liftTell,
    WriterT.run]
  simp [map_eq_bind_pure_comp, bind_assoc]

private theorem perSessionCoinLog_append_singleton (j i : ℕ) (r : BitVec 512) (log : List (ℕ × BitVec 512)) :
    perSessionCoinLog j (log ++ [(i,
      r)]) = if i == j then perSessionCoinLog j log ++ [r] else perSessionCoinLog j log := by
  unfold perSessionCoinLog
  rw [List.filter_append, List.map_append]
  cases h : (i == j) <;> simp [h]

private theorem mem_map_fst_of_perSessionCoinLog_ne_nil (i : ℕ) (log : List (ℕ ×
    BitVec 512)) (h : perSessionCoinLog i log ≠ []) :
    i ∈ log.map Prod.fst := by
  by_contra hnot
  apply h
  unfold perSessionCoinLog
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact fun p hp heq => hnot (List.mem_map.mpr ⟨p, hp, beq_iff_eq.mp heq⟩)

/-! ## 2. Monad run helpers for `deliverRM` / `injectRM` -/

private theorem deliverRM_smSchemeTrackState_run' {Key St Msg Coins RCoins C τ : Type} [DecidableEq Msg]
    [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (cfg : ConfigR St Msg C) (q : Party ×
      C) (s : GameState St Msg C) (tr : τ) :
    ((deliverRM (smSchemeTrackState (τ := τ) sm) cfg q).run s).run tr = ((deliverR sm cfg q).run s >>= fun x => pure (x,
      tr)) := by
  rcases q with ⟨P, c⟩
  unfold deliverRM deliverR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
  cases s.inTransit P.other c with
  | none => simp only [StateT.run_pure, pure_bind]
  | some r =>
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, bind_assoc, pure_bind]
    congr 1
    funext rc
    cases sm.receive (s.st P) c rc with
    | none =>
      dsimp only
      split <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
    | some _ =>
      dsimp only
      split <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]

private theorem injectRM_smSchemeTrackState_run' {Key St Msg Coins RCoins C τ : Type} [DecidableEq Msg]
    [DecidableEq C] [SampleableType RCoins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : Party ×
      C) (s : GameState St Msg C) (tr : τ) :
    ((injectRM (smSchemeTrackState (τ := τ) sm) Δ qep cfg q).run s).run tr =
      ((injectR sm Δ qep cfg q).run s >>= fun x => pure (x, tr)) := by
  rcases q with ⟨P, c⟩
  unfold injectRM injectR smSchemeTrackState
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !s.safeInj Δ || !cfg.injOK c) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, bind_assoc, pure_bind]
  congr 1
  funext rc
  cases sm.receive (s.st P) c rc with
  | none => simp only [StateT.run_pure, pure_bind]
  | some _ =>
    dsimp only
    split <;> [simp only [StateT.run_pure, pure_bind]; (split <;> [simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; (split <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind])])]

private theorem deliverRM_taggedCoinLogged_run {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins]
    (i : ℕ) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (cfg : ConfigR St Msg C) (q : Party ×
      C) (s : GameState St Msg C) :
    ((deliverRM (smSchemeTaggedCoinLogged i sm) cfg q).run s).run = ((deliverR sm cfg q).run s >>= fun x => pure (x,
      [])) := by
  rcases q with ⟨P, c⟩
  unfold deliverRM deliverR smSchemeTaggedCoinLogged
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.win <;> simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, writer_run_pure, pure_bind]
  cases s.inTransit P.other c with
  | none => simp only [StateT.run_pure, writer_run_pure, pure_bind]
  | some r =>
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, writer_run_bind, liftM_coinLogM_run,
      bind_assoc, pure_bind, List.nil_append]
    congr 1
    funext rc
    cases sm.receive (s.st P) c rc with
    | none =>
      dsimp only
      split <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, writer_run_pure, pure_bind]
    | some _ =>
      dsimp only
      split <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, writer_run_pure, pure_bind]

private theorem injectRM_taggedCoinLogged_run {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins]
    (i : ℕ) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : Party ×
      C) (s : GameState St Msg C) :
    ((injectRM (smSchemeTaggedCoinLogged i sm) Δ qep cfg q).run s).run =
      ((injectR sm Δ qep cfg q).run s >>= fun x => pure (x, [])) := by
  rcases q with ⟨P, c⟩
  unfold injectRM injectR smSchemeTaggedCoinLogged
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (s.win || (s.inTransit P.other c).isSome || !s.safeInj Δ || !cfg.injOK c) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, writer_run_pure, pure_bind]
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, writer_run_bind, liftM_coinLogM_run,
    bind_assoc, pure_bind, List.nil_append]
  congr 1
  funext rc
  cases sm.receive (s.st P) c rc with
  | none => simp only [StateT.run_pure, writer_run_pure, pure_bind]
  | some _ =>
    dsimp only
    split <;> [simp only [StateT.run_pure, writer_run_pure, pure_bind]; (split <;> [simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, writer_run_pure, pure_bind]; (split <;> simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, writer_run_pure, pure_bind])])]

/-! ## 3. Joint unhalted per-session tracker + tagged coin logger -/

private def transmitRJoint {Key St Msg RCoins C : Type} [DecidableEq C] (i : ℕ) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg ×
      Option (BitVec 512)) →ₒ Option C) (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) CoinLogM)) :=
  fun ⟨P, m, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (StateT.lift (liftM (samIfNec r : ProbComp (BitVec 512 × Bool))))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      let out := sm.send (s₁.st P) m coins
      StateT.lift (StateT.lift (MonadWriter.tell [(i, coins)] : CoinLogM PUnit))
      StateT.lift (modify fun st => (stepKemFailSend F K st.1 P coins, (out.2, P) :: st.2))
      set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false)
      return some out.2

private def challRJoint {Key St Msg RCoins C : Type} [DecidableEq C] (i : ℕ) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party × Msg × Msg ×
      Option (BitVec 512)) →ₒ Option C) (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) CoinLogM)) :=
  fun ⟨P, m₀, m₁, r⟩ => do
    let s ← get
    if !(cfg.sendOK s P) then return none
    if s.win then return none
    let (coins, bad) ← StateT.lift (StateT.lift (liftM (samIfNec r : ProbComp (BitVec 512 × Bool))))
    match s.epMgmt Δ qep P bad with
    | none => return none
    | some s₁ =>
      if !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)) then return none
      let m := (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)
      let out := sm.send (s₁.st P) m coins
      StateT.lift (StateT.lift (MonadWriter.tell [(i, coins)] : CoinLogM PUnit))
      StateT.lift (modify fun st => (stepKemFailSend F K st.1 P coins, (out.2, P) :: st.2))
      set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ true)
      return some out.2

private def deliverRJoint {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (cfg : ConfigR St Msg C) :
    QueryImpl ((Party ×
      C) →ₒ Option (RecvResult Msg)) (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) CoinLogM)) :=
  fun ⟨P, c⟩ => do
    let s₀ ← get
    let res ← liftStateT (deliverR sm cfg ⟨P, c⟩)
    StateT.lift (modify fun st => (kemFailCoreTracker (St := St) (Msg := Msg) (C := C) F K).onDeliver s₀ P c res st)
    return res

private def oracleImplRJoint {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (i : ℕ) (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C) (Δ qep : ℕ)
      (cfg : ConfigR St Msg C) :
    QueryImpl (spec St Msg (BitVec 512) C) (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) CoinLogM)) :=
  transmitRJoint i F K sm Δ qep cfg + challRJoint i F K sm Δ qep cfg + deliverRJoint F K sm cfg +
    ((fun q => liftStateT (injectR sm Δ qep cfg q)) : QueryImpl ((Party ×
      C) →ₒ Option (RecvResult Msg)) (StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) CoinLogM))) +
    ((fun P => liftStateT (corrR cfg P)) : QueryImpl (Party →ₒ Option St) (StateT (GameState St Msg C) (StateT
      (KemFailSessionTrack F C) CoinLogM)))

private def bhE2EStepLocalSmJoint {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes)) (i : ℕ)
    (q : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    CoinLogM (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes))) := do
  let (σ, tracks) := σH
  if !bhE2EDrvInstClean σ i then return ((none, none, none), σH)
  else match σ.insts[i]?, σ.instMeta[i]? with
  | some d, some im =>
    if !im.bobAccepted && bhIsBobRecvSMQuery q && bhE2EInstIkACorr σ d then
      return ((none, none, none),
        ({ σ with instMeta := σ.instMeta.set i { im with bobAccepted := true, ikACorrAtAccept := true } }, tracks))
    else match d.gs with
    | none => return ((none, none, none), σH)
    | some gs =>
      let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins
      let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
      let tr₀ := (tracks[i]?).getD (initKemFailSessionTrack C.F Bytes default)
      let runStd (q' : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) (σ0 : BHE2EDrvState S ℓ) :
          CoinLogM (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes))) := do
        let ((r, gs'), tr') ← ((oracleImplRJoint i C.F K sch (2 + 1) qep cfg q').run gs).run tr₀
        let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then
          { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ0 d } else im
        return (bhPackSmResp q' r,
          ({ σ0 with insts := σ0.insts.set i { d with gs := some gs' }, instMeta := σ0.instMeta.set i im' },
          tracks.set i tr'))
      match q with
      | .inl (.inl (.inr (.A, c))) =>
        if (bhDecodePreKeyMsgE c).isSome then return ((none, none, none), σH) else runStd q σ
      | .inl (.inr (.A, c)) => if (bhDecodePreKeyMsgE c).isSome then return ((none, none, none), σH) else runStd q σ
      | .inl (.inl (.inr (.B, c))) =>
        if !im.bobAccepted then
          match bhDecodePreKeyMsgE c with
          | some m =>
            if c == wirePrekey :: (bhExpectedPreKeyMsg (bhInitRegId d.sid) d.hdr m.inner).bytes then
              runStd (.inl (.inl (.inr (.B, m.inner)))) σ else return ((none, none, none), σH)
          | none => return ((none, none, none), σH)
        else match bhDecodePreKeyMsgE c with
          | some m =>
            if bhHdrOfPreKeyMsg m == d.hdr then runStd (.inl (.inl (.inr (.B, m.inner)))) σ else return ((none,
              none, none), σH)
          | none => runStd (.inl (.inl (.inr (.B, c)))) σ
      | .inl (.inr (.B, c)) =>
        if !im.bobAccepted then return ((none, none, none), σH)
        else match bhDecodePreKeyMsgE c with
          | some m =>
            if bhHdrOfPreKeyMsg m == d.hdr && shortCiphertext c &&
                decide (m.inner.length + 2048 < 2 ^ 32) then
              runStd (.inl (.inr (.B, m.inner))) σ
            else
              return ((none, none, none), σH)
          | none => runStd (.inl (.inr (.B, c))) σ
      | _ => runStd q σ
  | _, _ => return ((none, none, none), σH)

private def bhE2EDrvImplJoint {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
      (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (StateT (BHE2EDrvState S ℓ ×
      List (KemFailSessionTrack C.F Bytes)) CoinLogM)
  | .inl n => liftM (query (spec := unifSpec) n : ProbComp (Fin (n + 1)))
  | .inr (.inl (.inl kq)) => do
    let (σ, tracks) ← get
    if !bhDrvKiQueryOk P σ.toModelDriverBase kq then return .noneResp
    else if bhKiRefusedByInstMeta σ.instMeta kq then return .noneResp
    else let (kr, st') ← StateT.lift (liftM ((ki kq).run σ.st)); set (bhE2EMirror { σ with st := st' } kq kr, tracks); return kr
  | .inr (.inl (.inr (.startDR sid))) => do
    let σH ← get
    let (idx?, σH') ← StateT.lift (liftM (bhE2ELocalStartSessionTracked (fun k =>
      initKemFailSessionTrack C.F Bytes k.2.2) ki C K (some σH.1.b) σH sid))
    set σH'
    return idx?
  | .inr (.inr ⟨i, sq⟩) => do
    let σH ← get
    let (sr, σH') ← StateT.lift (bhE2EStepLocalSmJoint C K qep decT encT σH i sq)
    set σH'
    return bhUnpackSmResp sq sr

private def bhE2EExpJoint {ℓ : ℕ} (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    ProbComp ((Bool × List (KemFailSessionTrack C.F Bytes)) × List (ℕ × BitVec 512)) :=
  WriterT.run do
    let b ← liftM ($ᵗ Bool : ProbComp Bool)
    let (b', σH) ← (simulateQ (bhE2EDrvImplJoint P ki C K qep decT encT) B).run
      ({ b := b, st := SignalPqxdh.KeyIndState.empty S true }, [])
    let out ← if !allTestedSessionsFresh P σH.1.st then liftM ($ᵗ Bool : ProbComp Bool) else
      pure (b' == b || bhE2EDrvWon σH.1 b)
    return (out, σH.2)

/-! ## 4. Projection 1: `bhE2EExpJoint` → `bhE2EExpWithKiGhostTrackFull` -/

private theorem projGhost_oracleImplRJoint {St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins]
    (i : ℕ) (F : ShaCompress) (K : MlKem) (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : (spec St Msg (BitVec 512) C).Domain) (gs : GameState St Msg C)
      (st : KemFailSessionTrack F C) :
    Prod.fst <$> (((oracleImplRJoint i F K sm Δ qep cfg q).run gs).run st).run =
      ((oracleImplRSessionTracked (kemFailGhostTracker F K) sm Δ qep cfg q).run gs).run st := by
  have hliftF : ∀ {α : Type} (f : KemFailSessionTrack F C → ProbComp (α ×
    KemFailSessionTrack F C)) (s : GameState St Msg C),
      ((StateT.lift f : StateT (GameState St Msg C) (StateT (KemFailSessionTrack F C) ProbComp) α).run s).run st =
        (f st >>= fun p => pure ((p.1, s), p.2)) := fun _ _ => rfl
  rcases q with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · change Prod.fst <$> (((transmitRJoint i F K sm Δ qep cfg (P, msg,
      r)).run gs).run st).run = ((transmitRSessionTracked (kemFailGhostTracker F K) sm Δ qep cfg (P, msg,
      r)).run gs).run st
    unfold transmitRJoint transmitRSessionTracked
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs P
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, writer_run_pure, map_pure]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases gs.win
    swap
    simp only [↓reduceIte, StateT.run_pure, writer_run_pure, map_pure]
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, writer_run_bind, liftM_coinLogM_run,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    congr 1
    funext ⟨coins, bad⟩
    cases gs.epMgmt Δ qep P bad with
    | none => simp only [StateT.run_pure, writer_run_pure, pure_bind]
    | some s₁ =>
      dsimp only
      rw [StateT.run_bind, StateT.run_bind, writer_run_bind, liftWC_run, writer_run_tell]
      conv_rhs => rw [StateT.run_bind, StateT.run_bind, hliftF]
      dsimp only [kemFailGhostTracker]
      simp only [StateT.run_bind, writer_run_bind, modW_run, StateT.run_set, StateT.run_pure, writer_run_pure,
        pure_bind, Bool.false_eq_true, ↓reduceIte]
  · change Prod.fst <$> (((challRJoint i F K sm Δ qep cfg (P, m₀, m₁,
      r)).run gs).run st).run = ((challRSessionTracked (kemFailGhostTracker F K) sm Δ qep cfg (P, m₀, m₁,
      r)).run gs).run st
    unfold challRJoint challRSessionTracked
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs P
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, writer_run_pure, map_pure]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases gs.win
    swap
    simp only [↓reduceIte, StateT.run_pure, writer_run_pure, map_pure]
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, writer_run_bind, liftM_coinLogM_run,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    congr 1
    funext ⟨coins, bad⟩
    cases gs.epMgmt Δ qep P bad with
    | none => simp only [StateT.run_pure, writer_run_pure, pure_bind]
    | some s₁ =>
      dsimp only
      cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [StateT.run_bind, StateT.run_bind, writer_run_bind, liftWC_run, writer_run_tell]
        conv_rhs => rw [StateT.run_bind, StateT.run_bind, hliftF]
        dsimp only [kemFailGhostTracker]
        simp only [StateT.run_bind, writer_run_bind, modW_run, StateT.run_set, StateT.run_pure, writer_run_pure,
          pure_bind, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte, StateT.run_pure, writer_run_pure, pure_bind]
  · change Prod.fst <$> (((deliverRJoint F K sm cfg (Q,
      w)).run gs).run st).run = ((deliverRSessionTracked (kemFailGhostTracker F K) sm cfg (Q, w)).run gs).run st
    unfold deliverRJoint deliverRSessionTracked
    simp only [StateT.run_bind, StateT.run_get, pure_bind, liftST_run, writer_run_bind,
      deliverRM_smSchemeTrackState_run', modW_run, hliftF, StateT.run_pure, writer_run_pure, map_eq_bind_pure_comp,
      bind_assoc, Function.comp_def, kemFailGhostTracker]
  · change Prod.fst <$> (((liftStateT (injectR sm Δ qep cfg (Q,
      w)) : StateT _ (StateT _ CoinLogM) _).run gs).run st).run = ((injectRM (smSchemeTrackState sm) Δ qep cfg (Q,
      w)).run gs).run st
    rw [liftST_run, injectRM_smSchemeTrackState_run']
    simp [map_eq_bind_pure_comp, bind_assoc]
  · change Prod.fst <$> (((liftStateT (corrR cfg P) : StateT _ (StateT _ CoinLogM) _).run gs).run st).run =
      ((liftStateT (corrR cfg P) : StateT _ (StateT _ ProbComp) _).run gs).run st
    rw [liftST_run, show ((liftStateT (corrR cfg P) : StateT _ (StateT _ ProbComp) _).run gs).run st =
      ((corrR cfg P).run gs >>= fun x => pure (x, st)) from rfl]
    simp [map_eq_bind_pure_comp, bind_assoc]

private theorem projGhost_bhE2EStepLocalSmJoint {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σH : BHE2EDrvState S ℓ ×
      List (KemFailSessionTrack C.F Bytes)) (i : ℕ)
      (sq : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    Prod.fst <$> (bhE2EStepLocalSmJoint C K qep decT encT σH i sq).run =
      bhE2EStepLocalSmSessionTracked (kemFailGhostTracker C.F K) C K qep decT encT σH i sq := by
  rcases σH with ⟨σ, tracks⟩
  unfold bhE2EStepLocalSmJoint bhE2EStepLocalSmSessionTracked
  dsimp only
  cases bhE2EDrvInstClean σ i
  · simp
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases σ.insts[i]? with | none => simp | some d =>
  cases σ.instMeta[i]? with | none => simp | some im =>
  dsimp only
  split
  · simp
  cases d.gs with | none => simp | some gs =>
  dsimp only
  have hrun : ∀ q',
      let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins
      let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
      let tr₀ := (tracks[i]?).getD (initKemFailSessionTrack C.F Bytes default)
      Prod.fst <$> (do
          let ((r, gs'), tr') ← ((oracleImplRJoint i C.F K sch (2 + 1) qep cfg q').run gs).run tr₀
          let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d } else im
          pure (bhPackSmResp q' r, ({ σ with insts := σ.insts.set i { d with gs := some gs' }, instMeta := σ.instMeta.set i im' }, tracks.set i tr')) : CoinLogM _).run =
      (do let ((r, gs'), tr') ← ((oracleImplRSessionTracked (kemFailGhostTracker C.F K) sch (2 + 1) qep cfg q').run gs).run ((tracks[i]?).getD ((kemFailGhostTracker C.F K).init default))
          let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d } else im
          pure (bhPackSmResp q' r, ({ σ with insts := σ.insts.set i { d with gs := some gs' }, instMeta := σ.instMeta.set i im' }, tracks.set i tr'))) := fun q' => by
    dsimp only; rw [writer_run_bind,
      show ((tracks[i]?).getD ((kemFailGhostTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C :=
      Bytes) C.F K).init default)) = (tracks[i]?).getD (initKemFailSessionTrack C.F Bytes default) from rfl,
      ← projGhost_oracleImplRJoint i C.F K _ (2 + 1) qep _ q' gs _]
    simp only [writer_run_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, List.append_nil]
  rcases sq with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P <;> try exact hrun _
  · cases Q <;> dsimp only
    · split <;> [simp; exact hrun _]
    · split <;> (cases bhDecodePreKeyMsgE w with | none => (first | (simp; done) | exact hrun _) | some _ => dsimp only; split <;> [exact hrun _; simp])
  · cases Q <;> dsimp only
    · split <;> [simp; exact hrun _]
    · split
      · simp
      · cases bhDecodePreKeyMsgE w with
        | none => exact hrun _
        | some _ =>
          dsimp only
          split <;> [exact hrun _; simp]

private theorem projGhost_simulateQ {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt α : Type}
    (P : SignalPqxdh.Primitives)
      (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (oa : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α) (σH : BHE2EDrvState S ℓ ×
      List (KemFailSessionTrack C.F Bytes)) :
    Prod.fst <$> ((simulateQ (bhE2EDrvImplJoint P ki C K qep decT encT) oa).run σH).run =
      (simulateQ (bhE2EDrvImplWithSessionTracked (kemFailGhostTracker C.F K) P ki C K qep decT encT) oa).run σH := by
  induction oa using OracleComp.inductionOn generalizing σH with
  | pure a => simp [simulateQ_pure]
  | query_bind t cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, writer_run_bind, simulateQ_bind, simulateQ_spec_query,
      StateT.run_bind]
    have hstep : Prod.fst <$> ((bhE2EDrvImplJoint P ki C K qep decT encT t).run σH).run =
        (bhE2EDrvImplWithSessionTracked (kemFailGhostTracker C.F K) P ki C K qep decT encT t).run σH := by
      rcases t with n | ((kq | cq) | ⟨i, sq⟩)
      · dsimp only [bhE2EDrvImplJoint]
        rw [liftUnif_coinLogM_run,
          show (bhE2EDrvImplWithSessionTracked (ℓ :=
          ℓ) (kemFailGhostTracker C.F K) P ki C K qep decT encT (.inl n)).run σH =
          ((query (spec := unifSpec) n : ProbComp (Fin (n + 1))) >>= fun v => pure (v, σH)) from rfl]
        simp [map_eq_bind_pure_comp, bind_assoc]
      · dsimp only [bhE2EDrvImplJoint, bhE2EDrvImplWithSessionTracked]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        split
        · simp only [StateT.run_pure, writer_run_pure, map_pure]
        split
        · simp only [StateT.run_pure, writer_run_pure, map_pure]
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, writer_run_bind, writer_run_pure, liftM_coinLogM_run, map_eq_bind_pure_comp,
          bind_assoc, pure_bind, Function.comp_def]
      · cases cq with | startDR sid =>
        dsimp only [bhE2EDrvImplJoint, bhE2EDrvImplWithSessionTracked, kemFailGhostTracker]
        simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, writer_run_bind, writer_run_pure, liftM_coinLogM_run,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      · dsimp only [bhE2EDrvImplJoint, bhE2EDrvImplWithSessionTracked]
        simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_monadLift, StateT.run_set,
          StateT.run_pure, writer_run_bind, writer_run_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp_def]
        rw [← projGhost_bhE2EStepLocalSmJoint C K qep decT encT σH i sq]
        simp [map_eq_bind_pure_comp, bind_assoc]
    rw [← hstep]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    exact congrArg (_ >>= ·) (funext fun ⟨⟨u, σH'⟩, _⟩ => by simpa [map_eq_bind_pure_comp, bind_assoc] using ih u σH')

private theorem projGhost_bhE2EExpJoint {ℓ : ℕ} (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    Prod.fst <$> bhE2EExpJoint S P ki C K qep decT encT B =
      bhE2EExpWithKiGhostTrackFull true S P ki C K qep decT encT B := by
  unfold bhE2EExpJoint bhE2EExpWithKiGhostTrackFull
  simp only [writer_run_bind, liftM_coinLogM_run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  congr 1
  funext b
  rw [← projGhost_simulateQ P ki C K qep decT encT B ({ b := b, st := SignalPqxdh.KeyIndState.empty S true }, [])]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  congr 1
  funext ⟨⟨b', σH⟩, _⟩
  cases (!allTestedSessionsFresh P σH.1.st) <;> simp

/-! ## 5. Projection 2: `bhE2EExpJoint` → `modelExpCoinLogged` -/

private theorem projLogged_oracleImplRJoint {St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins]
    (i : ℕ) (F : ShaCompress) (K : MlKem) (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : (spec St Msg (BitVec 512) C).Domain) (gs : GameState St Msg C)
      (st : KemFailSessionTrack F C) :
    (fun z : (((spec St Msg (BitVec 512) C).Range q × GameState St Msg C) × KemFailSessionTrack F C) × List (ℕ ×
      BitVec 512) => (z.1.1, z.2)) <$>
        (((oracleImplRJoint i F K sm Δ qep cfg q).run gs).run st).run =
      ((oracleImplRM (smSchemeTaggedCoinLogged i sm) Δ qep cfg q).run gs).run := by
  have hmodW' : ∀ (f : KemFailSessionTrack F C → KemFailSessionTrack F C) (tr : KemFailSessionTrack F C),
      ((modify f : StateT (KemFailSessionTrack F C) CoinLogM PUnit).run tr).run = pure (((), f tr),
        []) := fun _ _ => rfl
  rcases q with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · change _ <$> (((transmitRJoint i F K sm Δ qep cfg (P, msg,
      r)).run gs).run st).run = ((CryptoVerification.E2E.transmitRM (smSchemeTaggedCoinLogged i sm) Δ qep cfg (P,
      msg, r)).run gs).run
    unfold transmitRJoint CryptoVerification.E2E.transmitRM smSchemeTaggedCoinLogged
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs P
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, writer_run_pure, map_pure]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases gs.win
    swap
    simp only [↓reduceIte, StateT.run_pure, writer_run_pure, map_pure]
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [StateT.run_bind, StateT.run_lift, writer_run_bind, liftM_coinLogM_run, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_def, List.nil_append]
    congr 1
    funext ⟨coins, bad⟩
    cases gs.epMgmt Δ qep P bad with
    | none => simp only [StateT.run_pure, writer_run_pure, pure_bind]
    | some s₁ =>
      dsimp only
      rw [StateT.run_bind, StateT.run_bind, writer_run_bind, liftWC_run, writer_run_tell]
      simp only [StateT.run_bind, StateT.run_lift, writer_run_bind, hmodW', writer_run_tell, StateT.run_set,
        StateT.run_pure, writer_run_pure, pure_bind, List.append_nil]
  · change _ <$> (((challRJoint i F K sm Δ qep cfg (P, m₀, m₁,
      r)).run gs).run st).run = ((CryptoVerification.E2E.challRM (smSchemeTaggedCoinLogged i sm) Δ qep cfg (P,
      m₀, m₁, r)).run gs).run
    unfold challRJoint CryptoVerification.E2E.challRM smSchemeTaggedCoinLogged
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases cfg.sendOK gs P
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, writer_run_pure, map_pure]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases gs.win
    swap
    simp only [↓reduceIte, StateT.run_pure, writer_run_pure, map_pure]
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [StateT.run_bind, StateT.run_lift, writer_run_bind, liftM_coinLogM_run, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_def, List.nil_append]
    congr 1
    funext ⟨coins, bad⟩
    cases gs.epMgmt Δ qep P bad with
    | none => simp only [StateT.run_pure, writer_run_pure, pure_bind]
    | some s₁ =>
      dsimp only
      cases (!(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [StateT.run_bind, StateT.run_bind, writer_run_bind, liftWC_run, writer_run_tell]
        simp only [StateT.run_bind, StateT.run_lift, writer_run_bind, hmodW', writer_run_tell, StateT.run_set,
          StateT.run_pure, writer_run_pure, pure_bind, List.append_nil]
      · simp only [↓reduceIte, StateT.run_pure, writer_run_pure, pure_bind]
  · change _ <$> (((deliverRJoint F K sm cfg (Q,
      w)).run gs).run st).run = ((deliverRM (smSchemeTaggedCoinLogged i sm) cfg (Q, w)).run gs).run
    unfold deliverRJoint
    rw [deliverRM_taggedCoinLogged_run]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, liftST_run, writer_run_bind, modW_run, StateT.run_pure,
      writer_run_pure, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, List.nil_append]
  · change _ <$> (((liftStateT (injectR sm Δ qep cfg (Q,
      w)) : StateT _ (StateT _ CoinLogM) _).run gs).run st).run =
      ((injectRM (smSchemeTaggedCoinLogged i sm) Δ qep cfg (Q, w)).run gs).run
    rw [liftST_run, injectRM_taggedCoinLogged_run]
    simp [map_eq_bind_pure_comp, bind_assoc]
  · change _ <$> (((liftStateT (corrR cfg P) : StateT _ (StateT _ CoinLogM) _).run gs).run st).run =
      ((liftStateT (corrR cfg P) : StateT _ CoinLogM _).run gs).run
    rw [liftST_run, liftStateT_coinLogM_run]
    simp [map_eq_bind_pure_comp, bind_assoc]

private theorem projLogged_bhE2EStepLocalSmJoint {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (tracks : List (KemFailSessionTrack C.F Bytes)) (i : ℕ)
      (sq : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    (fun z : (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes))) × List (ℕ ×
      BitVec 512) => ((z.1.1, z.1.2.1), z.2)) <$>
        (bhE2EStepLocalSmJoint C K qep decT encT (σ, tracks) i sq).run =
      (bhE2EStepLocalSmCoinLogged C K qep decT encT σ i sq).run := by
  unfold bhE2EStepLocalSmJoint bhE2EStepLocalSmCoinLogged
  dsimp only
  cases bhE2EDrvInstClean σ i
  · simp
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases σ.insts[i]? with | none => simp | some d =>
  cases σ.instMeta[i]? with | none => simp | some im =>
  dsimp only
  split
  · simp
  cases d.gs with | none => simp | some gs =>
  dsimp only
  have hrun : ∀ q',
      let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins
      let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
      let tr₀ := (tracks[i]?).getD (initKemFailSessionTrack C.F Bytes default)
      (fun z : (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes))) × List (ℕ ×
        BitVec 512) => ((z.1.1, z.1.2.1), z.2)) <$>
      (do let ((r, gs'), tr') ← ((oracleImplRJoint i C.F K sch (2 + 1) qep cfg q').run gs).run tr₀
          let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d } else im
          pure (bhPackSmResp q' r, ({ σ with insts := σ.insts.set i { d with gs := some gs' }, instMeta := σ.instMeta.set i im' }, tracks.set i tr')) : CoinLogM _).run =
      (do let (r, gs') ← (oracleImplRM (smSchemeTaggedCoinLogged i sch) (2 + 1) qep cfg q').run gs
          let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d } else im
          pure (bhPackSmResp q' r, { σ with insts := σ.insts.set i { d with gs := some gs' }, instMeta := σ.instMeta.set i im' }) : CoinLogM _).run := fun q' => by
    dsimp only
    rw [writer_run_bind, writer_run_bind,
      ← projLogged_oracleImplRJoint i C.F K _ (2 +
      1) qep _ q' gs (tracks[i]?.getD (initKemFailSessionTrack C.F Bytes default))]
    simp only [writer_run_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, List.append_nil]
  rcases sq with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P <;> try exact hrun _
  · cases Q <;> dsimp only
    · split <;> [simp; exact hrun _]
    · split <;> (cases bhDecodePreKeyMsgE w with | none => (first | (simp; done) | exact hrun _) | some _ => dsimp only; split <;> [exact hrun _; simp])
  · cases Q <;> dsimp only
    · split <;> [simp; exact hrun _]
    · split
      · simp
      · cases bhDecodePreKeyMsgE w with
        | none => exact hrun _
        | some _ =>
          dsimp only
          split <;> [exact hrun _; simp]

private theorem projLogged_simulateQ {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt α : Type}
    (P : SignalPqxdh.Primitives)
      (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (oa : OracleComp (unifSpec +
      bhTargetGameSpec S ℓ (BitVec 512)) α) (σ : BHE2EDrvState S ℓ) (tracks : List (KemFailSessionTrack C.F Bytes)) :
    (fun z : (α × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes))) × List (ℕ × BitVec 512) => ((z.1.1,
      z.1.2.1), z.2)) <$>
        ((simulateQ (bhE2EDrvImplJoint P ki C K qep decT encT) oa).run (σ, tracks)).run =
      ((simulateQ (bhE2EDrvImplWithCoinLogged P ki C K qep decT encT) oa).run σ).run := by
  induction oa using OracleComp.inductionOn generalizing σ tracks with
  | pure a => simp [simulateQ_pure]
  | query_bind t cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, writer_run_bind, simulateQ_bind, simulateQ_spec_query,
      StateT.run_bind, writer_run_bind]
    have hstep : (fun z : ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Range t × (BHE2EDrvState S ℓ ×
      List (KemFailSessionTrack C.F Bytes))) × List (ℕ × BitVec 512) => ((z.1.1, z.1.2.1), z.2)) <$>
        ((bhE2EDrvImplJoint P ki C K qep decT encT t).run (σ, tracks)).run =
        ((bhE2EDrvImplWithCoinLogged P ki C K qep decT encT t).run σ).run := by
      rcases t with n | ((kq | cq) | ⟨i, sq⟩)
      · dsimp only [bhE2EDrvImplJoint, bhE2EDrvImplWithCoinLogged]
        rw [liftUnif_coinLogM_run, liftUnif_coinLogM_run]
        simp [map_eq_bind_pure_comp, bind_assoc]
      · dsimp only [bhE2EDrvImplJoint, bhE2EDrvImplWithCoinLogged]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        split
        · simp only [StateT.run_pure, writer_run_pure, map_pure]
        split
        · simp only [StateT.run_pure, writer_run_pure, map_pure]
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, writer_run_bind,
          writer_run_pure, liftM_coinLogM_run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      · cases cq with | startDR sid =>
        dsimp only [bhE2EDrvImplJoint, bhE2EDrvImplWithCoinLogged]
        simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
          writer_run_bind, writer_run_pure, liftM_coinLogM_run, map_eq_bind_pure_comp, bind_assoc, pure_bind,
          Function.comp_def, List.nil_append]
        unfold bhE2ELocalStartSessionTracked compositionLocalStart
        dsimp only
        cases bhE2EGuard σ sid with
        | none => simp
        | some _ =>
          simp only [bind_assoc]
          congr 1
          funext ⟨kr1, _⟩
          cases kr1 <;> simp
      · dsimp only [bhE2EDrvImplJoint, bhE2EDrvImplWithCoinLogged]
        simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
          writer_run_bind, writer_run_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        rw [← projLogged_bhE2EStepLocalSmJoint C K qep decT encT σ tracks i sq]
        simp [map_eq_bind_pure_comp, bind_assoc]
    rw [← hstep]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    exact congrArg (_ >>= ·) (funext fun ⟨⟨u, σ', tracks'⟩, δ⟩ => by
      have h := ih u σ' tracks'; rw [← h]; simp [map_eq_bind_pure_comp, bind_assoc])

private theorem projLogged_bhE2EExpJoint {ℓ : ℕ} (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    (fun z : (Bool × List (KemFailSessionTrack C.F Bytes)) × List (ℕ × BitVec 512) => (z.1.1, z.2)) <$>
        bhE2EExpJoint S P ki C K qep decT encT B = modelExpCoinLogged S P ki C K ℓ qep decT encT B := by
  unfold bhE2EExpJoint modelExpCoinLogged
  simp only [writer_run_bind, liftM_coinLogM_run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def,
    List.nil_append]
  congr 1
  funext b
  rw [← projLogged_simulateQ P ki C K qep decT encT B { b := b, st := SignalPqxdh.KeyIndState.empty S true } []]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  congr 1
  funext ⟨⟨b', σH⟩, δ⟩
  cases (!allTestedSessionsFresh P σH.1.st) <;> simp

/-! ## 6. Per-session `KemTrackLoggedInv` invariant on `bhE2EExpJoint` -/

private def PerSessInv {S : SignalPqxdh.Setup} {ℓ : ℕ} {F : ShaCompress} (K : MlKem)
    (σ : BHE2EDrvState S ℓ) (tracks : List (KemFailSessionTrack F Bytes)) (log : List (ℕ × BitVec 512)) : Prop :=
  tracks.length = σ.insts.length ∧
  (∀ j (hj : j < tracks.length), KemTrackLoggedInv K tracks[j].1 (perSessionCoinLog j log)) ∧
  (∀ j, tracks.length ≤ j → perSessionCoinLog j log = [])

private theorem perSessInv_step_oracleImplRJoint {St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C]
    [SampleableType RCoins]
    (i : ℕ) (F : ShaCompress) (K : MlKem) (sm : SMSchemeR SampledSessionKey St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : (spec St Msg (BitVec 512) C).Domain)
    (gs : GameState St Msg C) (st : KemFailSessionTrack F C) (sLog : List (BitVec 512))
      (hinv : KemTrackLoggedInv K st.1 sLog)
    {z : (((spec St Msg (BitVec 512) C).Range q × GameState St Msg C) × KemFailSessionTrack F C) × List (ℕ ×
      BitVec 512)}
    (hz : z ∈ support ((((oracleImplRJoint i F K sm Δ qep cfg q).run gs).run st).run)) :
    (z.2 = [] ∧ KemTrackLoggedInv K z.1.2.1 sLog) ∨
    (∃ coins : BitVec 512, z.2 = [(i, coins)] ∧ KemTrackLoggedInv K z.1.2.1 (sLog ++ [coins])) := by
  rcases q with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P
  · change z ∈ support ((((transmitRJoint i F K sm Δ qep cfg (P, msg, r)).run gs).run st).run) at hz
    unfold transmitRJoint at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    revert hz
    cases cfg.sendOK gs P
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, writer_run_pure, support_pure, Set.mem_singleton_iff]
      intro hz
      subst hz
      exact Or.inl ⟨rfl, hinv⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases gs.win
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro hz
      simp only [StateT.run_bind, StateT.run_lift, writer_run_bind, liftM_coinLogM_run, bind_assoc, pure_bind,
        List.nil_append, support_bind, Set.mem_iUnion, exists_prop] at hz
      rcases hz with ⟨⟨coins, bad⟩, _, hz⟩
      cases hep : gs.epMgmt Δ qep P bad with
      | none =>
        rw [hep] at hz
        simp only [StateT.run_pure, writer_run_pure, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨rfl, hinv⟩
      | some s₁ =>
        rw [hep] at hz
        dsimp only at hz
        rw [StateT.run_bind, StateT.run_bind, writer_run_bind, liftWC_run, writer_run_tell] at hz
        simp only [StateT.run_bind, writer_run_bind, modW_run, StateT.run_set, StateT.run_pure, writer_run_pure,
          pure_bind, List.append_nil, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨_, rfl, rfl⟩
        exact Or.inr ⟨coins, rfl, kemTrackLoggedInv_stepKemFailSend hinv P coins⟩
    · simp only [↓reduceIte, StateT.run_pure, writer_run_pure, support_pure, Set.mem_singleton_iff]
      intro hz
      subst hz
      exact Or.inl ⟨rfl, hinv⟩
  · change z ∈ support ((((challRJoint i F K sm Δ qep cfg (P, m₀, m₁, r)).run gs).run st).run) at hz
    unfold challRJoint at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    revert hz
    cases cfg.sendOK gs P
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, writer_run_pure, support_pure, Set.mem_singleton_iff]
      intro hz
      subst hz
      exact Or.inl ⟨rfl, hinv⟩
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases gs.win
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro hz
      simp only [StateT.run_bind, StateT.run_lift, writer_run_bind, liftM_coinLogM_run, bind_assoc, pure_bind,
        List.nil_append, support_bind, Set.mem_iUnion, exists_prop] at hz
      rcases hz with ⟨⟨coins, bad⟩, _, hz⟩
      cases hep : gs.epMgmt Δ qep P bad with
      | none =>
        rw [hep] at hz
        simp only [StateT.run_pure, writer_run_pure, support_pure, Set.mem_singleton_iff] at hz
        rcases hz with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨rfl, hinv⟩
      | some s₁ =>
        rw [hep] at hz
        dsimp only at hz
        split at hz
        · simp only [StateT.run_pure, writer_run_pure, support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, rfl, rfl⟩
          exact Or.inl ⟨rfl, hinv⟩
        · rw [StateT.run_bind, StateT.run_bind, writer_run_bind, liftWC_run, writer_run_tell] at hz
          simp only [StateT.run_bind, writer_run_bind, modW_run, StateT.run_set, StateT.run_pure, writer_run_pure,
            pure_bind, List.append_nil, support_pure, Set.mem_singleton_iff] at hz
          rcases hz with ⟨_, rfl, rfl⟩
          exact Or.inr ⟨coins, rfl, kemTrackLoggedInv_stepKemFailSend hinv P coins⟩
    · simp only [↓reduceIte, StateT.run_pure, writer_run_pure, support_pure, Set.mem_singleton_iff]
      intro hz
      subst hz
      exact Or.inl ⟨rfl, hinv⟩
  · change z ∈ support ((((deliverRJoint F K sm cfg (Q, w)).run gs).run st).run) at hz
    unfold deliverRJoint at hz
    simp only [StateT.run_bind, StateT.run_get, pure_bind, liftST_run, writer_run_bind, modW_run, StateT.run_pure,
      writer_run_pure, bind_assoc, List.nil_append, support_bind, Set.mem_iUnion, exists_prop, support_pure,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨⟨res, gs'⟩, _, rfl⟩
    refine Or.inl ⟨rfl, ?_⟩
    dsimp only [kemFailCoreTracker]
    split <;> [exact kemTrackLoggedInv_stepKemFailDeliver hinv Q _; exact hinv]
  · change z ∈ support ((((liftStateT (injectR sm Δ qep cfg (Q,
      w)) : StateT _ (StateT _ CoinLogM) _).run gs).run st).run) at hz
    rw [liftST_run] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    exact Or.inl ⟨rfl, hinv⟩
  · change z ∈ support ((((liftStateT (corrR cfg P) : StateT _ (StateT _ CoinLogM) _).run gs).run st).run) at hz
    rw [liftST_run] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_, _, rfl⟩
    exact Or.inl ⟨rfl, hinv⟩

private theorem perSessInv_bhE2EStepLocalSmJoint {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (σ : BHE2EDrvState S ℓ) (tracks : List (KemFailSessionTrack C.F Bytes)) (log0 : List (ℕ ×
      BitVec 512)) (hinv : PerSessInv K σ tracks log0)
    (i : ℕ) (sq : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    {z : (BHE2ESmResp ℓ × (BHE2EDrvState S ℓ × List (KemFailSessionTrack C.F Bytes))) × List (ℕ × BitVec 512)}
    (hz : z ∈ support ((bhE2EStepLocalSmJoint C K qep decT encT (σ, tracks) i sq).run)) :
    PerSessInv K z.1.2.1 z.1.2.2 (log0 ++ z.2) := by
  unfold bhE2EStepLocalSmJoint at hz
  dsimp only at hz
  have hnoop : ∀ {σ' : BHE2EDrvState S ℓ}, z ∈ support ((pure ((none, none, none), (σ',
    tracks)) : CoinLogM _).run) → σ'.insts = σ.insts → PerSessInv K z.1.2.1 z.1.2.2 (log0 ++ z.2) := by
    intro σ' h0 hEq
    simp only [writer_run_pure, support_pure, Set.mem_singleton_iff] at h0
    subst h0
    rcases hinv with ⟨hlen, htr, hge⟩
    exact ⟨by simp [hEq, hlen], by simpa using htr, by simpa using hge⟩
  cases hcl : bhE2EDrvInstClean σ i
  · simp only [hcl, Bool.not_false, ↓reduceIte] at hz
    exact hnoop hz rfl
  simp only [hcl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hz
  cases hInst : σ.insts[i]? with
  | none =>
    simp only [hInst] at hz
    exact hnoop hz rfl
  | some d =>
  cases hMeta : σ.instMeta[i]? with
  | none =>
    simp only [hInst, hMeta] at hz
    exact hnoop hz rfl
  | some im =>
  simp only [hInst, hMeta] at hz
  split at hz
  · exact hnoop hz rfl
  cases hGs : d.gs with
  | none =>
    simp only [hGs] at hz
    exact hnoop hz rfl
  | some gs =>
  simp only [hGs] at hz
  have hi_lt : i < tracks.length := by
    have := hinv.1
    have := (List.getElem?_eq_some_iff.mp hInst).1
    omega
  have htr_get : (tracks[i]?).getD (initKemFailSessionTrack C.F Bytes default) = tracks[i] := by
    rw [List.getElem?_eq_getElem hi_lt]
    rfl
  have hrun : ∀ q',
      let sch := sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) d.idA d.idB) ℓ d.spkCoins
      let cfg := configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := Plain ℓ) decT encT
      let tr₀ := (tracks[i]?).getD (initKemFailSessionTrack C.F Bytes default)
      z ∈ support ((do
          let ((r, gs'), tr') ← ((oracleImplRJoint i C.F K sch (2 + 1) qep cfg q').run gs).run tr₀
          let im' := if !im.bobAccepted && bhIsBobAcceptSMResp q' r then { im with bobAccepted := true, ikACorrAtAccept := bhE2EInstIkACorr σ d } else im
          pure (bhPackSmResp q' r, ({ σ with insts := σ.insts.set i { d with gs := some gs' }, instMeta := σ.instMeta.set i im' }, tracks.set i tr')) : CoinLogM _).run) →
      PerSessInv K z.1.2.1 z.1.2.2 (log0 ++ z.2) := fun q' h0 => by
    dsimp only at h0
    rw [writer_run_bind] at h0
    simp only [writer_run_pure, pure_bind, List.append_nil, support_bind, Set.mem_iUnion, exists_prop,
      support_pure, Set.mem_singleton_iff] at h0
    rcases h0 with ⟨⟨⟨⟨r, gs'⟩, tr'⟩, δ⟩, hor, rfl⟩
    have hstep := perSessInv_step_oracleImplRJoint i C.F K _ (2 +
      1) qep _ q' gs tracks[i] (perSessionCoinLog i log0) (hinv.2.1 i hi_lt) (by simpa [htr_get] using hor)
    rcases hinv with ⟨hlen, htr, hge⟩
    rcases hstep with ⟨rfl, htr'⟩ | ⟨coins, rfl, htr'⟩
    · refine ⟨by simp [hlen], fun j hj => ?_, fun j hj => by simpa using hge j (by simpa using hj)⟩
      simp only [List.append_nil]
      by_cases hji : j = i
      · subst hji
        rw [List.getElem_set_self hj]
        exact htr'
      · rw [List.getElem_set_ne (Ne.symm hji) hj]
        exact htr j (by simpa using hj)
    · refine ⟨by simp [hlen], fun j hj => ?_, fun j hj => ?_⟩
      · dsimp only
        rw [perSessionCoinLog_append_singleton]
        by_cases hji : j = i
        · subst hji
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [List.getElem_set_self hj]
          exact htr'
        · simp only [beq_false_of_ne (Ne.symm hji), Bool.false_eq_true, ↓reduceIte]
          rw [List.getElem_set_ne (Ne.symm hji) hj]
          exact htr j (by simpa using hj)
      · dsimp only
        rw [perSessionCoinLog_append_singleton]
        have hj' : tracks.length ≤ j := by simpa using hj
        simp only [beq_false_of_ne (show i ≠ j by omega), Bool.false_eq_true, ↓reduceIte]
        exact hge j hj'
  rcases sq with (((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | P <;> try exact hrun _ hz
  · cases Q <;> dsimp only at hz
    · split at hz <;> [exact hnoop hz rfl; exact hrun _ hz]
    · split at hz <;>
        (cases hdec : bhDecodePreKeyMsgE w with | none => simp only [hdec] at hz; (first | exact hnoop hz rfl | exact hrun _ hz) | some _ => simp only [hdec] at hz; split at hz <;> [exact hrun _ hz; exact hnoop hz rfl])
  · cases Q <;> dsimp only at hz
    · split at hz <;> [exact hnoop hz rfl; exact hrun _ hz]
    · split at hz
      · exact hnoop hz rfl
      · cases hdec : bhDecodePreKeyMsgE w with
        | none =>
          simp only [hdec] at hz
          exact hrun _ hz
        | some _ =>
          simp only [hdec] at hz
          split at hz <;> [exact hrun _ hz; exact hnoop hz rfl]

private theorem perSessInv_simulateQ_joint {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt α : Type}
    (P : SignalPqxdh.Primitives)
      (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (oa : OracleComp (unifSpec +
      bhTargetGameSpec S ℓ (BitVec 512)) α) (σ : BHE2EDrvState S ℓ) (tracks : List (KemFailSessionTrack C.F Bytes))
    (log0 : List (ℕ × BitVec 512)) (hinv : PerSessInv K σ tracks log0) :
    ∀ z ∈ support (((simulateQ (bhE2EDrvImplJoint P ki C K qep decT encT) oa).run (σ,
      tracks)).run), PerSessInv K z.1.2.1 z.1.2.2 (log0 ++ z.2) := by
  induction oa using OracleComp.inductionOn generalizing σ tracks log0 with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, writer_run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simpa using hinv
  | query_bind t cont ih =>
    intro z hz
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, writer_run_bind] at hz
    simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨⟨⟨u, ⟨σ₁, tracks₁⟩⟩, δ₁⟩, h1, ⟨⟨a, σH₂⟩, δ₂⟩, h2, rfl⟩
    have hstep : PerSessInv K σ₁ tracks₁ (log0 ++ δ₁) := by
      rcases t with n | ((kq | cq) | ⟨i, sq⟩)
      · dsimp only [bhE2EDrvImplJoint] at h1
        rw [liftUnif_coinLogM_run] at h1
        simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
        rcases h1 with ⟨_, _, ⟨_, rfl, rfl⟩, rfl⟩
        simpa using hinv
      · dsimp only [bhE2EDrvImplJoint] at h1
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at h1
        split at h1
        · simp only [StateT.run_pure, writer_run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
          rcases h1 with ⟨⟨_, rfl, rfl⟩, rfl⟩
          simpa using hinv
        split at h1
        · simp only [StateT.run_pure, writer_run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
          rcases h1 with ⟨⟨_, rfl, rfl⟩, rfl⟩
          simpa using hinv
        simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, writer_run_bind,
          writer_run_pure, liftM_coinLogM_run, bind_assoc, pure_bind, List.nil_append, support_bind,
          Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
        rcases h1 with ⟨⟨kr, st'⟩, _, ⟨_, hσ1, rfl⟩, rfl⟩
        have hinsts : σ₁.insts = σ.insts := by
          rw [hσ1]
          unfold bhE2EMirror
          cases kq <;> cases kr <;> rfl
        rcases hinv with ⟨hlen, htr, hge⟩
        exact ⟨by simp [hinsts, hlen], by simpa using htr, by simpa using hge⟩
      · cases cq with | startDR sid =>
        dsimp only [bhE2EDrvImplJoint] at h1
        simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
          writer_run_bind, writer_run_pure, liftM_coinLogM_run, bind_assoc, pure_bind, List.nil_append,
          support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
        rcases h1 with ⟨⟨idx?, σH'⟩, hst, ⟨_, hσH'⟩, rfl⟩
        have hstay : ∀ {σ' : BHE2EDrvState S ℓ} {tr' : List (KemFailSessionTrack C.F Bytes)}, (σ₁, tracks₁) = (σ',
          tr') → σ'.insts = σ.insts → tr' = tracks → PerSessInv K σ₁ tracks₁ (log0 ++ []) := by
          intro σ' tr' hEq hi ht
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rcases hinv with ⟨hlen, htr, hge⟩
          exact ⟨by simp [hi, ht, hlen], by simpa [ht] using htr, by simpa [ht] using hge⟩
        unfold bhE2ELocalStartSessionTracked at hst
        cases hG : bhE2EGuard σ sid with
        | none =>
          simp only [hG, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hst
          exact hstay (hσH'.trans hst.2) rfl rfl
        | some _ =>
          simp only [hG, support_bind, Set.mem_iUnion, exists_prop] at hst
          rcases hst with ⟨⟨kr1, st1⟩, _, hst⟩
          cases kr1 with
          | drKeyResp dk =>
            simp only [support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff,
              Prod.mk.injEq] at hst
            rcases hst with ⟨⟨kr2, st2⟩, _, _, _, _, hEq⟩
            have hpair := hσH'.trans hEq
            dsimp only [bhE2EFinishStartSpk] at hpair
            cases hG2 : bhE2EGuard { σ with st := st2 } sid with
            | none =>
              simp only [hG2] at hpair
              exact hstay hpair rfl rfl
            | some _ =>
              simp only [hG2] at hpair
              cases kr2 <;> try exact hstay hpair rfl rfl
              dsimp only at hpair
              split_ifs at hpair
              · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                rcases hinv with ⟨hlen, htr, hge⟩
                refine ⟨by simp [hlen], fun j hj => ?_, fun j hj => by simp only [List.append_nil]; simp only [List.length_append, List.length_singleton] at hj; exact hge j (by omega)⟩
                simp only [List.append_nil]
                by_cases hlt : j < tracks.length
                · rw [List.getElem_append_left hlt]
                  exact htr j hlt
                · have hj_eq : j =
                    tracks.length := by simp only [List.length_append, List.length_singleton] at hj; omega
                  subst hj_eq
                  rw [List.getElem_append_right (le_refl _)]
                  simp only [Nat.sub_self, List.getElem_cons_zero, hge tracks.length (le_refl _)]
                  exact kemTrackLoggedInv_init C.F K _
              · exact hstay hpair rfl rfl
          | _ =>
            simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hst
            exact hstay (hσH'.trans hst.2) rfl rfl
      · dsimp only [bhE2EDrvImplJoint] at h1
        simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set, StateT.run_pure,
          writer_run_bind, writer_run_pure, bind_assoc, pure_bind, List.append_nil, support_bind, Set.mem_iUnion,
          exists_prop, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h1
        rcases h1 with ⟨⟨⟨sr, σH'⟩, δ'⟩, hst, ⟨_, hσH'⟩, rfl⟩
        rcases Prod.mk.inj hσH' with ⟨rfl, rfl⟩
        exact perSessInv_bhE2EStepLocalSmJoint C K qep decT encT σ tracks log0 hinv i sq hst
    simpa [List.append_assoc] using ih u σ₁ tracks₁ (log0 ++ δ₁) hstep ((a, σH₂), δ₂) h2

private theorem perSessInv_bhE2EExpJoint {ℓ : ℕ} (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    {z : (Bool × List (KemFailSessionTrack C.F Bytes)) × List (ℕ ×
      BitVec 512)} (hz : z ∈ support (bhE2EExpJoint S P ki C K qep decT encT B)) :
    ∀ st ∈ z.1.2, modelCoinLogBad K z.2 = false → st.1.cand = none := by
  unfold bhE2EExpJoint at hz
  simp only [writer_run_bind, liftM_coinLogM_run, bind_assoc, pure_bind, List.nil_append, support_bind,
    Set.mem_iUnion, exists_prop] at hz
  rcases hz with ⟨b, _, ⟨⟨b', ⟨σ, tracks⟩⟩, δ⟩, hsim, hz⟩
  have hinv := perSessInv_simulateQ_joint P ki C K qep decT encT B
    { b := b, st := SignalPqxdh.KeyIndState.empty S true } [] []
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩ _ hsim
  simp only [List.nil_append] at hinv
  have htracks_eq : z.1.2 = tracks ∧ z.2 = δ := by
    cases hfr : (!allTestedSessionsFresh P σ.st) <;>
      simp only [hfr, Bool.false_eq_true, ↓reduceIte, writer_run_bind, writer_run_pure, liftM_coinLogM_run,
        bind_assoc, pure_bind, List.append_nil, support_bind, Set.mem_iUnion, exists_prop, support_pure,
        Set.mem_singleton_iff] at hz
    · rcases hz with ⟨_, rfl, rfl⟩
      exact ⟨rfl, List.append_nil _⟩
    · rcases hz with ⟨_, ⟨_, _, rfl⟩, rfl⟩
      exact ⟨rfl, List.append_nil _⟩
  rcases htracks_eq with ⟨h1, h2⟩
  intro st hmem hgood
  rw [h1] at hmem
  rw [h2] at hgood
  rcases List.getElem_of_mem hmem with ⟨j, hj, rfl⟩
  have hjInv := hinv.2.1 j hj
  by_cases hnil : perSessionCoinLog j δ = []
  · exact cand_eq_none_of_kemTrackLoggedInv K (hnil ▸ hjInv) rfl
  · have hfalse : K.KemFailBad ((perSessionCoinLog j δ).map coinBytes) = false :=
      Bool.eq_false_iff.mpr
        (List.any_eq_false.mp (by simpa [modelCoinLogBad] using hgood) j
        (mem_map_fst_of_perSessionCoinLog_ne_nil j δ hnil))
    exact cand_eq_none_of_kemTrackLoggedInv K hjInv hfalse

/-! ## 7. Legacy per-session `ModelKemFailProb` coupling theorem -/

/-- **Per-session coin-logged coupling for legacy `ModelKemFailProb`:** bounds
`ComposedAdvantage (modelIface ...) A` by the `kemFailCoreTracker`-halted multi-session bias plus
`2 * ModelKemFailProb ... A`, where `ModelKemFailProb` evaluates `K.KemFailBad` strictly per
session (`perSessionCoinLog i log`) without cross-session coin pooling. -/
theorem composedAdvantage_le_sessionTracked_add_modelKemFailProb {Pt : Type}
    (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
    (ℓ qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool) :
    let ki := SignalPqxdh.pqxdhKeyIndImpl1KeyReal S P
    ComposedAdvantage (modelIface (ℓ := ℓ) P ki C K qep decT encT) A ≤
      𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker C.F K) true S P ki C K qep decT encT
          (modelAdvRun A)].boolBias +
        2 * ModelKemFailProb S P C K ℓ qep decT encT A := by
  intro ki
  let B := modelAdvRun A
  have hAdv : ComposedAdvantage (modelIface (ℓ := ℓ) P ki C K qep decT encT) A =
      𝒟[Prod.fst <$> modelExpCoinLogged S P ki C K ℓ qep decT encT B].boolBias := by
    unfold ComposedAdvantage
    rw [composedExp_modelIface, ← fst_bhE2EExpWithKiGhostTrackFull true S P ki C K qep decT encT B,
      ← projGhost_bhE2EExpJoint S P ki C K qep decT encT B, ← projLogged_bhE2EExpJoint S P ki C K qep decT encT B]
    simp [Functor.map_map]
  rw [hAdv]
  refine boolBias_le_add_two_mul_of_boolDist_le _ _ _ <| boolDist_fst_le_prEvent_of_good_le
    (modelExpCoinLogged S P ki C K ℓ qep decT encT B)
    (bhE2EExpWithKiSessionTracked (kemFailCoreTracker C.F K) true S P ki C K qep decT encT B)
    (fun z => modelCoinLogBad K z.2 = true) fun v => ?_
  rw [← projLogged_bhE2EExpJoint S P ki C K qep decT encT B, prEvent_map]
  calc Pr{let z ← bhE2EExpJoint S P ki C K qep decT encT B}[z.1.1 = v ∧ ¬ modelCoinLogBad K z.2 = true]
      ≤ Pr{let z ← bhE2EExpJoint S P ki C K qep decT encT B}[z.1.1 = v ∧ ∀ st ∈ z.1.2, st.1.cand = none] :=
        prEvent_mono_of_support _ _ _ fun z hz ⟨hv, hnb⟩ => ⟨hv,
          fun st hmem => perSessInv_bhE2EExpJoint S P ki C K qep decT encT B hz st hmem (Bool.eq_false_iff.mpr hnb)⟩
    _ = Pr{let z ← bhE2EExpWithKiGhostTrackFull true S P ki C K qep decT encT B}[z.1 = v ∧ ∀ st ∈ z.2,
      st.1.cand = none] := by
        rw [← projGhost_bhE2EExpJoint S P ki C K qep decT encT B, prEvent_map]
    _ = Pr{let z ← bhE2EExpWithKiSessionTrackedFull true S P ki C K qep decT encT B}[z.1 = v ∧ ∀ st ∈ z.2,
      st.1.cand = none] :=
        (bhE2EExpWithKiSessionTrackedFull_good_eq_ghost true S P ki C K qep decT encT B (fun x => x = v)).symm
    _ ≤ Pr{let z ← bhE2EExpWithKiSessionTrackedFull true S P ki C K qep decT encT B}[z.1 = v] :=
      prEvent_mono _ _ _ fun _ h => h.1
    _ = Pr{let b ← (bhE2EExpWithKiSessionTracked (kemFailCoreTracker C.F K) true S P ki C K qep decT encT B)}[b =
      v] := by
        rw [← fst_bhE2EExpWithKiSessionTrackedFull true S P ki C K qep decT encT B, prEvent_map]

end Computational.Proofs.LibsignalCli.PerSessionCoinLogCoupling

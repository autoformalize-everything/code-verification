/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs
import Computational.Proofs.LibsignalCli.CliKemFailCouplingHopAAux
import Computational.Proofs.LibsignalCli.CliPqRetainedDirEq
import Computational.Proofs.LibsignalCli.Oom.Faithful
import Computational.Proofs.E2E.Relabel.GameEq
import Computational.Proofs.SpecLemmas.Game.StatementPq

/-!
# Retained-directory to projected send-coin coupling

Shows that projecting `cliPqxdhExpFlagged`'s input log with `sendTapesOfInputs` equals mapping
`cliPqExpProjCoinLogged`'s send-coin log with `coinBytes` (`DEV-CLI18`), by lifting the
retained-directory projection to `CoinLogM`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.CliKemFailCouplingHopA

open OracleComp OracleSpec
open CryptoGames (Party SMSchemeR SMSchemeR.sendPart)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoGames.SM (ConfigR GameState)
open CryptoVerification.LibsignalSpqrV1 (coinBytes)
open CryptoVerification.SignalSession (CliRun CliSpecPqxdh Inputs)
open CryptoVerification.E2E (BHDrvM BHDrvMode BinState Bytes CliDriverState CliDrvM CliDrvMT
  CliGameAdversary CliPartyDirInv CliPartyState CliRetainedStateInv
  Dir.cliDrvCtl Dir.cliPqScheme ModelDriverInstance ModelDriverInstanceMeta PEParams
  UnreachedPqxdhPrimitives allTestedSessionsFresh bhAlignTransForBob bhConfigSpkS
  bhDecodePreKeyMsgE bhDrCtlSpec bhDrvInstClean bhDrvInstClean_projCliDrv bhDrvKeyInd
  bhDrvKeyInd_step_proj bhExpectedPreKeyMsg bhHdrOfPreKeyMsg bhInstIkACorrupted
  bhIsBobRecvSMQuery bhLiftCli bhMetaAfterSM bhNoExtWithSpqr bhPartneredInTransitA
  bhPartneredInnerBytes bhSmDefaultWithSpqr challRM cliConfigSpkS cliDrvCtl cliDrvStart_step_proj
  cliGameDrSpec cliGameSmSpec cliGameSpec cliMapGameState cliOracleImplR cliOracleImplRM
  cliOracleImplR_step cliPqScheme cliPqSend_dir_eq_proj cliPqSigsOf cliPqxdhExpFlagged
  cliRetainedStateInv_init cliRetainedStateInv_of_spkLookup deliverRM driverSomeInstanceWon
  driverSomeInstanceWon_projCliDrv injectRM liftQueryImplStateT2 liftStateT modelPrims oracleImplRM
  projCliDrv projInsts smSchemeCoinLogged transmitRM wirePrekey wireWhisper)
open CryptoVerification.E2E.Relabel.GameEq (epMgmt_st_trans mapSt mapSt_b mapSt_epMgmt
  mapSt_epoch mapSt_idx mapSt_inTransit mapSt_record mapSt_safeCh mapSt_st mapSt_win)
open Computational.Proofs.LibsignalCli.Oom.Faithful (instLawfulMonadWriterTList)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (BHDrvMCoinLogged CoinLogM
  cliDrvImplCoinLogged cliDrvSMCoinLogged cliPqExpProjCoinLogged cliRunStdSMCoinLogged
  cliStepLocalSMCoinLogged sendTapesOfInputs)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingHopAAux
  (cliPqxdhExpFlagged_sendTapes_eq_dirCoinLogged dirDrvImplCoinLogged dirDrvSMCoinLogged
  dirPqExpCoinLogged dirRunStdSMCoinLogged dirStepLocalSMCoinLogged)

private theorem cliPartyDirInv_update {S : SignalPqxdh.Setup} {ℓ : ℕ} {W : PEParams} {bi : ModelDriverInstance S ℓ}
    {sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64}
    {st : Party → CliPartyState} (hGs : ∀ Q,
      CliPartyDirInv W bi sigs Q (st Q)) {P : Party} {s' : CliPartyState} (hs' : CliPartyDirInv W bi sigs P s') :
    ∀ Q, CliPartyDirInv W bi sigs Q (Function.update st P s' Q) := fun Q => by
  by_cases hQ : Q = P
  · subst hQ
    simpa using hs'
  · simp [Function.update_of_ne hQ]
    exact hGs Q

private theorem zipWith_getElem?_ret {α β γ : Type} (f : α → β → γ) : ∀ (xs : List α) (ys : List β) (i : ℕ),
    (xs.zipWith f ys)[i]? = match xs[i]?, ys[i]? with | some x, some y => some (f x y) | _, _ => none
  | [], [], _ =>
    by simp | [], _ :: _, _ => by
      simp | _ :: _, [], _ => by
        simp | _ :: _, _ :: _, 0 => rfl | _ :: xs, _ :: ys, i + 1 => zipWith_getElem?_ret f xs ys i

private theorem zipWith_set_ret {α β γ : Type} (f : α → β → γ) : ∀ (xs : List α) (ys : List β) (i : ℕ) (x : α) (y : β),
    (xs.set i x).zipWith f (ys.set i y) = (xs.zipWith f ys).set i (f x y)
  | [], _, _, _, _ =>
    by simp | _ :: _, [], _, _, _ => by
      simp | _ :: _, _ :: _, 0, _, _ => rfl | _ :: xs, _ :: ys, i + 1, x, y => by
        simp [zipWith_set_ret f xs ys i x y]

private theorem writerT_run_pure {ω α : Type} (a : α) : (pure a : WriterT (List ω) ProbComp α).run = pure (a, []) := rfl
private theorem writerT_run_liftM {ω α : Type} (c : ProbComp α) : (liftM c : WriterT (List ω) ProbComp α).run =
    (fun a => (a, [])) <$> c := rfl
private theorem writerT_run_bind {ω α β : Type} (m : WriterT (List ω) ProbComp α) (k : α →
    WriterT (List ω) ProbComp β) :
    (m >>= k).run = m.run >>= fun x => Prod.map id (x.2 ++ ·) <$> (k x.1).run := by
      rw [WriterT.run_bind]
      simp only [map_eq_bind_pure_comp]
      rfl

private theorem smSchemeCoinLogged_send_run' {Key St Msg Coins RCoins C : Type}
    (sm : SMSchemeR Key St Msg Coins RCoins C) (s : St) (m : Msg) (r : Coins) :
    ((smSchemeCoinLogged sm).send s m r).run = pure (sm.send s m r, [r]) := by simp [smSchemeCoinLogged]

private theorem smSchemeCoinLogged_receive_eq_liftM {Key St Msg Coins RCoins C : Type}
    (sm : SMSchemeR Key St Msg Coins RCoins C) (s : St) (c : C) (rc : RCoins) :
    (smSchemeCoinLogged sm).receive s c rc = liftM (pure (sm.receive s c rc) : ProbComp _) := by
  show ((smSchemeCoinLogged sm).receive s c rc).run =
    (liftM (pure (sm.receive s c rc) : ProbComp _) : WriterT (List Coins) ProbComp _).run
  dsimp [smSchemeCoinLogged, liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, WriterT.liftTell]
  simp

private theorem emptyLog_step {α β γ : Type} {f : α → β} {P : α → Prop} {m1 : ProbComp α} {m2 : ProbComp β}
    (hstep : f <$> m1 = m2 ∧ ∀ z ∈ support m1, P z) :
    Prod.map f id <$> ((fun x => (x, ([] : List γ))) <$> m1) = ((fun x => (x, ([] : List γ))) <$> m2) ∧
    ∀ z ∈ support ((fun x => (x, ([] : List γ))) <$> m1), P z.1 :=
  ⟨by rw [← hstep.1]; simp [Functor.map_map], fun z hz => by rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hz; obtain ⟨u, hu, hz⟩ := hz; simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hstep.2 u hu⟩

private theorem cliOracleImplRM_coinLogged_step {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} {run : CliRun}
    {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (bi : ModelDriverInstance S ℓ) (gsProj : Option (GameState BinState (Plain ℓ) Bytes))
      (sigs : List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 64)
    (stA0 stB0 : CliPartyState) (stA0' stB0' : BinState) (gs : GameState CliPartyState (Plain ℓ) Bytes) (hGs : ∀ P,
      CliPartyDirInv W bi sigs P (gs.st P)) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) :
    let schemeDir := Dir.cliPqScheme run ℓ bi stA0 stB0
    let schemeProj := cliPqScheme run W ℓ { bi with gs := gsProj } sigs stA0' stB0'
    Prod.map (Prod.map id (mapSt CliPartyState.bin)) id <$>
      (((cliOracleImplRM CliPartyState.bin (smSchemeCoinLogged schemeDir) (2 + 1) qep (cliConfigSpkS (St :=
      CliPartyState) (Msg := Plain ℓ) decT encT) q).run gs).run) =
      (((oracleImplRM (smSchemeCoinLogged schemeProj) (2 + 1) qep (bhConfigSpkS (Msg :=
        Plain ℓ) decT encT) q).run (mapSt CliPartyState.bin gs)).run) ∧
    ∀ z ∈ support (((cliOracleImplRM CliPartyState.bin (smSchemeCoinLogged schemeDir) (2 + 1) qep (cliConfigSpkS (St :=
      CliPartyState) (Msg := Plain ℓ) decT encT) q).run gs).run), ∀ P, CliPartyDirInv W bi sigs P (z.1.2.st P) := by
  intro schemeDir schemeProj
  have hPure := cliOracleImplR_step hCli hℓ qep decT encT bi gsProj sigs stA0 stB0 stA0' stB0' gs hGs q
  have hDel : ∀ {Key St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (sm : SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C) (cfg : ConfigR St Msg C) (q : Party ×
    C) (gs : GameState St Msg C),
      ((deliverRM (smSchemeCoinLogged sm) cfg q).run gs).run = (fun x => (x,
        ([] : List (BitVec 512)))) <$> (CryptoGames.SM.deliverR sm cfg q).run gs := by
    intro _ _ _ _ _ _ sm cfg ⟨P, c⟩ gs
    unfold deliverRM CryptoGames.SM.deliverR
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases gs.win
    swap
    simp [StateT.run_pure]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases gs.inTransit P.other c with | none => simp [StateT.run_pure] | some _ =>
      dsimp only
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_monadLift, monadLift_self,
        smSchemeCoinLogged_receive_eq_liftM, writerT_run_bind, writerT_run_liftM, map_bind, bind_map_left,
        map_pure, bind_assoc, pure_bind, List.nil_append]
      refine bind_congr_of_forall_mem_support _ fun rc _ => ?_; cases sm.receive (gs.st P) c rc with
      | none => split_ifs <;> simp [StateT.run_map, StateT.run_set, StateT.run_pure]
      | some _ =>
        dsimp only
        split_ifs <;> simp [StateT.run_map, StateT.run_set]
  have hInj : ∀ {Key St Msg C : Type} [DecidableEq C] (sm : SMSchemeR Key St Msg (BitVec 512) (BitVec 256) C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (q : Party × C) (gs : GameState St Msg C),
      ((injectRM (smSchemeCoinLogged sm) Δ qep cfg q).run gs).run = (fun x => (x,
        ([] : List (BitVec 512)))) <$> (CryptoGames.SM.injectR sm Δ qep cfg q).run gs := by
    intro _ _ _ _ _ sm Δ qep cfg ⟨P, c⟩ gs
    unfold injectRM CryptoGames.SM.injectR
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases (gs.win || (gs.inTransit P.other c).isSome || !(gs.safeInj Δ) || !(cfg.injOK c))
    swap
    simp [StateT.run_pure]
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_monadLift,
      monadLift_self, smSchemeCoinLogged_receive_eq_liftM, writerT_run_bind, writerT_run_liftM, map_bind,
      bind_map_left, map_pure, bind_assoc, pure_bind, List.nil_append]
    refine bind_congr_of_forall_mem_support _ fun rc _ => ?_; cases sm.receive (gs.st P) c rc with
    | none =>
      simp [StateT.run_pure]
        | some _ => dsimp only; split_ifs <;> simp [StateT.run_map, StateT.run_set, StateT.run_pure]
  rcases q with (((⟨P, m, rCoins⟩ | ⟨P, m₀, m₁, rCoins⟩) | q₃) | q₄) | _
  · change Prod.map (Prod.map id (mapSt CliPartyState.bin)) id <$> (((transmitRM (smSchemeCoinLogged schemeDir) (2 +
      1) qep (cliConfigSpkS (St := CliPartyState) (Msg := Plain ℓ) decT encT) (P, m, rCoins)).run gs).run) =
        (((transmitRM (smSchemeCoinLogged schemeProj) (2 + 1) qep (bhConfigSpkS (Msg := Plain ℓ) decT encT) (P,
          m, rCoins)).run (mapSt CliPartyState.bin gs)).run) ∧
      ∀ z ∈ support (((transmitRM (smSchemeCoinLogged schemeDir) (2 + 1) qep (cliConfigSpkS (St :=
        CliPartyState) (Msg := Plain ℓ) decT encT) (P, m,
        rCoins)).run gs).run), ∀ P, CliPartyDirInv W bi sigs P (z.1.2.st P)
    unfold transmitRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind,
      show (bhConfigSpkS (Msg := Plain ℓ) decT encT).sendOK (mapSt CliPartyState.bin gs) P =
      (cliConfigSpkS (St := CliPartyState) (Msg := Plain ℓ) decT encT).sendOK gs P from rfl]
    by_cases hok : (!((cliConfigSpkS (St := CliPartyState) (Msg := Plain ℓ) decT encT).sendOK gs P)) = true
    · simp [hok, StateT.run_pure, hGs]
    simp only [Bool.not_eq_true] at hok
    rw [hok]
    simp only [Bool.false_eq_true, ↓reduceIte, mapSt_win]
    by_cases hwin : gs.win = true
    · simp [hwin, StateT.run_pure, hGs]
    simp only [Bool.not_eq_true] at hwin
    simp only [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, writerT_run_bind,
      writerT_run_liftM, bind_map_left, map_bind, bind_assoc, pure_bind, List.nil_append]
    have hm : m.toList.length < 2 ^ 32 := by
      rw [List.Vector.toList_length]
      omega
    refine ⟨bind_congr_of_forall_mem_support _ fun ⟨coins, bad⟩ _ => ?_, fun z hz P' => ?_⟩
    · dsimp only [Prod.map, id]
      rw [mapSt_epMgmt]
      rcases hep : gs.epMgmt (2 + 1) qep P bad with _ | gs₁
      · simp [StateT.run_pure]
      dsimp only [Option.map]
      obtain ⟨hs1, hs2, _⟩ := cliPqSend_dir_eq_proj hCli ((epMgmt_st_trans hep).1 ▸ hGs P) m.toList hm coins
      simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, writerT_run_bind,
        smSchemeCoinLogged_send_run', writerT_run_pure, pure_bind, map_pure, Prod.map_apply, id_eq,
        List.append_nil, mapSt_epoch, mapSt_idx]
      rw [show schemeProj.send ((mapSt CliPartyState.bin gs₁).st P) m coins =
        ((schemeDir.send (gs₁.st P) m coins).1.bin,
        (schemeDir.send (gs₁.st P) m coins).2) from Prod.ext hs1.symm hs2.symm, ← mapSt_record]
    · rw [mem_support_bind_iff] at hz
      obtain ⟨⟨coins, bad⟩, _, hz⟩ := hz
      dsimp only [Prod.map, id] at hz
      rcases hep : gs.epMgmt (2 + 1) qep P bad with _ | gs₁ <;> rw [hep] at hz
      · simp only [StateT.run_pure, writerT_run_pure, map_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hGs P'
      · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, writerT_run_bind, smSchemeCoinLogged_send_run',
          writerT_run_pure, pure_bind, map_pure] at hz
        subst hz
        obtain ⟨_, _, hinv'⟩ := cliPqSend_dir_eq_proj hCli ((epMgmt_st_trans hep).1 ▸ hGs P) m.toList hm coins
        exact cliPartyDirInv_update ((epMgmt_st_trans hep).1 ▸ hGs) hinv' P'
  · change Prod.map (Prod.map id (mapSt CliPartyState.bin)) id <$> (((challRM (smSchemeCoinLogged schemeDir) (2 +
      1) qep (cliConfigSpkS (St := CliPartyState) (Msg := Plain ℓ) decT encT) (P, m₀, m₁, rCoins)).run gs).run) =
        (((challRM (smSchemeCoinLogged schemeProj) (2 + 1) qep (bhConfigSpkS (Msg := Plain ℓ) decT encT) (P,
          m₀, m₁, rCoins)).run (mapSt CliPartyState.bin gs)).run) ∧
      ∀ z ∈ support (((challRM (smSchemeCoinLogged schemeDir) (2 + 1) qep (cliConfigSpkS (St :=
        CliPartyState) (Msg := Plain ℓ) decT encT) (P, m₀, m₁,
        rCoins)).run gs).run), ∀ P, CliPartyDirInv W bi sigs P (z.1.2.st P)
    unfold challRM
    simp only [StateT.run_bind, StateT.run_get, pure_bind,
      show (bhConfigSpkS (Msg := Plain ℓ) decT encT).sendOK (mapSt CliPartyState.bin gs) P =
      (cliConfigSpkS (St := CliPartyState) (Msg := Plain ℓ) decT encT).sendOK gs P from rfl,
      show (bhConfigSpkS (Msg := Plain ℓ) decT encT).base =
      (cliConfigSpkS (St := CliPartyState) (Msg := Plain ℓ) decT encT).base from rfl]
    by_cases hok : (!((cliConfigSpkS (St := CliPartyState) (Msg := Plain ℓ) decT encT).sendOK gs P)) = true
    · simp [hok, StateT.run_pure, hGs]
    simp only [Bool.not_eq_true] at hok
    rw [hok]
    simp only [Bool.false_eq_true, ↓reduceIte, mapSt_win]
    by_cases hwin : gs.win = true
    · simp [hwin, StateT.run_pure, hGs]
    simp only [Bool.not_eq_true] at hwin
    simp only [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, writerT_run_bind,
      writerT_run_liftM, bind_map_left, map_bind, bind_assoc, pure_bind, List.nil_append]
    refine ⟨bind_congr_of_forall_mem_support _ fun ⟨coins, bad⟩ _ => ?_, fun z hz P' => ?_⟩
    · dsimp only [Prod.map, id]
      rw [mapSt_epMgmt]
      rcases hep : gs.epMgmt (2 + 1) qep P bad with _ | gs₁
      · simp [StateT.run_pure]
      dsimp only [Option.map]
      simp only [mapSt_safeCh, mapSt_epoch, mapSt_b, mapSt_idx]
      by_cases hch : (!(gs₁.safeCh (2 + 1) P) || !((cliConfigSpkS (St := CliPartyState) (Msg :=
        Plain ℓ) decT encT).base.challAllowedIn (gs₁.epoch P))) = true
      · simp [hch, StateT.run_pure]
      simp only [Bool.not_eq_true] at hch
      simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_set,
        StateT.run_pure, writerT_run_bind, smSchemeCoinLogged_send_run', writerT_run_pure, pure_bind, map_pure,
        Prod.map_apply, id_eq, List.append_nil]
      let m := ((cliConfigSpkS (St := CliPartyState) (Msg :=
        Plain ℓ) decT encT).base.challMsg (gs₁.epoch P)).getD (if gs.b = true then m₁ else m₀)
      obtain ⟨hs1, hs2,
        _⟩ := cliPqSend_dir_eq_proj hCli ((epMgmt_st_trans hep).1 ▸ hGs P) m.toList
        (by rw [List.Vector.toList_length]; omega) coins
      have hs_proj : schemeProj.send ((mapSt CliPartyState.bin gs₁).st P) m coins =
        ((schemeDir.send (gs₁.st P) m coins).1.bin, (schemeDir.send (gs₁.st P) m coins).2) := Prod.ext hs1.symm hs2.symm
      change pure (((some (schemeDir.send (gs₁.st P) m coins).2,
        mapSt CliPartyState.bin (gs₁.record (2 + 1) P (schemeDir.send (gs₁.st P) m coins).1 ⟨⟨P, gs₁.epoch P,
        gs₁.idx P + 1⟩, m, (schemeDir.send (gs₁.st P) m coins).2⟩ true))), [coins]) =
        pure (((some (schemeProj.send ((mapSt CliPartyState.bin gs₁).st P) m coins).2,
          (mapSt CliPartyState.bin gs₁).record (2 +
          1) P (schemeProj.send ((mapSt CliPartyState.bin gs₁).st P) m coins).1 ⟨⟨P, gs₁.epoch P, gs₁.idx P + 1⟩,
          m, (schemeProj.send ((mapSt CliPartyState.bin gs₁).st P) m coins).2⟩ true)), [coins])
      rw [hs_proj, ← mapSt_record]
    · rw [mem_support_bind_iff] at hz
      obtain ⟨⟨coins, bad⟩, _, hz⟩ := hz
      dsimp only [Prod.map, id] at hz
      rcases hep : gs.epMgmt (2 + 1) qep P bad with _ | gs₁ <;> rw [hep] at hz
      · simp only [StateT.run_pure, writerT_run_pure, map_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hGs P'
      · dsimp only at hz
        by_cases hch : (!(gs₁.safeCh (2 + 1) P) || !((cliConfigSpkS (St := CliPartyState) (Msg :=
          Plain ℓ) decT encT).base.challAllowedIn (gs₁.epoch P))) = true
        · simp only [hch, ↓reduceIte, StateT.run_pure, writerT_run_pure, map_pure, support_pure,
            Set.mem_singleton_iff] at hz
          subst hz
          exact hGs P'
        · simp only [Bool.not_eq_true] at hch
          simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_set,
            StateT.run_pure, writerT_run_bind, smSchemeCoinLogged_send_run', writerT_run_pure, pure_bind,
            map_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          obtain ⟨_, _,
            hinv'⟩ :=
            cliPqSend_dir_eq_proj hCli ((epMgmt_st_trans hep).1 ▸ hGs P) ((cliConfigSpkS (St :=
            CliPartyState) (Msg :=
            Plain ℓ) decT encT).base.challMsg
            (gs₁.epoch P) |>.getD (if gs.b then m₁ else m₀)).toList (by rw [List.Vector.toList_length]; omega) coins
          exact cliPartyDirInv_update ((epMgmt_st_trans hep).1 ▸ hGs) hinv' P'
  · change Prod.map (Prod.map id (mapSt CliPartyState.bin)) id <$>
      (((deliverRM (smSchemeCoinLogged schemeDir) (cliConfigSpkS (St := CliPartyState) (Msg :=
      Plain ℓ) decT encT) q₃).run gs).run) =
        (((deliverRM (smSchemeCoinLogged schemeProj) (bhConfigSpkS (Msg :=
          Plain ℓ) decT encT) q₃).run (mapSt CliPartyState.bin gs)).run) ∧
      ∀ z ∈ support (((deliverRM (smSchemeCoinLogged schemeDir) (cliConfigSpkS (St := CliPartyState) (Msg :=
        Plain ℓ) decT encT) q₃).run gs).run), ∀ P, CliPartyDirInv W bi sigs P (z.1.2.st P)
    rw [hDel, hDel]
    exact emptyLog_step hPure
  · change Prod.map (Prod.map id (mapSt CliPartyState.bin)) id <$> (((injectRM (smSchemeCoinLogged schemeDir) (2 +
      1) qep (cliConfigSpkS (St := CliPartyState) (Msg := Plain ℓ) decT encT) q₄).run gs).run) =
        (((injectRM (smSchemeCoinLogged schemeProj) (2 + 1) qep (bhConfigSpkS (Msg :=
          Plain ℓ) decT encT) q₄).run (mapSt CliPartyState.bin gs)).run) ∧
      ∀ z ∈ support (((injectRM (smSchemeCoinLogged schemeDir) (2 + 1) qep (cliConfigSpkS (St :=
        CliPartyState) (Msg := Plain ℓ) decT encT) q₄).run gs).run), ∀ P, CliPartyDirInv W bi sigs P (z.1.2.st P)
    rw [hInj, hInj]
    exact emptyLog_step hPure
  · dsimp [cliOracleImplRM, oracleImplRM, liftStateT, StateT.run]
    exact emptyLog_step hPure

private theorem dirRunStdSMCoinLogged_step_proj {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} {run : CliRun}
    {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (cds : CliDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S) (hInv : CliRetainedStateInv W cds kst)
    (i : ℕ) (bi : ModelDriverInstance S ℓ) (im : ModelDriverInstanceMeta S)
      (gs : GameState CliPartyState (Plain ℓ) Bytes)
    (hbi : cds.bhInsts[i]? = some bi) (higs : cds.instGs[i]? =
      some (some gs)) (q : (cliGameSmSpec ℓ (BitVec 512)).Domain) :
    let biProj : ModelDriverInstance S ℓ := { bi with gs := some (mapSt CliPartyState.bin gs) }
    Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$>
      ((((dirRunStdSMCoinLogged S ℓ run qep decT encT cds i bi im gs q).run cds).run kst).run) =
      ((((cliRunStdSMCoinLogged S ℓ run W qep decT encT (projCliDrv cds) i biProj im (mapSt CliPartyState.bin gs) q).run
        (projCliDrv cds)).run kst).run) ∧
    ∀ z ∈ support ((((dirRunStdSMCoinLogged S ℓ run qep decT encT cds i bi im gs q).run cds).run kst).run),
      CliRetainedStateInv W z.1.1.2 z.1.2 := by
  intro biProj
  obtain ⟨_, hsig, hdir_all⟩ := hInv.2 i bi hbi
  have hGs := hdir_all gs higs
  have hstep : ∀ (q₀ : (cliGameSmSpec ℓ (BitVec 512)).Domain) (gsIn : GameState CliPartyState (Plain ℓ) Bytes)
    (gsProjIn : GameState BinState (Plain ℓ) Bytes)
      (fDir : (((cliGameSmSpec ℓ (BitVec 512)).Range q₀ × GameState CliPartyState (Plain ℓ) Bytes) ×
        List (BitVec 512)) → GameState CliPartyState (Plain ℓ) Bytes)
      (fProj : (((cliGameSmSpec ℓ (BitVec 512)).Range q₀ × GameState BinState (Plain ℓ) Bytes) ×
        List (BitVec 512)) → GameState BinState (Plain ℓ) Bytes),
      gsProjIn = mapSt CliPartyState.bin gsIn → gsIn.st = gs.st → (∀ r gsOut w, mapSt CliPartyState.bin (fDir ((r,
        gsOut), w)) = fProj ((r, mapSt CliPartyState.bin gsOut), w) ∧ (fDir ((r, gsOut), w)).st = gsOut.st) →
      (Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$> ((((cliOracleImplRM CliPartyState.bin
        (smSchemeCoinLogged (Dir.cliPqScheme run ℓ bi (gs.st .A) (gs.st .B))) (2 +
        1) qep (cliConfigSpkS decT encT) q₀).run gsIn).run) >>= fun x =>
          pure (((x.1.1,
            { cds with bhInsts := cds.bhInsts.set i { bi with gs := some (cliMapGameState CliPartyState.bin (fDir x)) }, instMeta := cds.instMeta.set i (bhMetaAfterSM cds.toModelDriverState bi im q₀ x.1.1), instGs := cds.instGs.set i (some (fDir x)) }), kst), x.2)) =
       ((((oracleImplRM (smSchemeCoinLogged (cliPqScheme run W ℓ biProj (cliPqSigsOf kst bi) biProj.stA0 biProj.stB0))
         (2 + 1) qep (bhConfigSpkS decT encT) q₀).run gsProjIn).run) >>= fun x =>
          pure (((x.1.1,
            { projCliDrv cds with bhInsts := (projCliDrv cds).bhInsts.set i { biProj with gs := some (fProj x) }, instMeta := (projCliDrv cds).instMeta.set i (bhMetaAfterSM (projCliDrv cds) biProj im q₀ x.1.1) }), kst), x.2))) ∧
      ∀ z ∈ support ((((cliOracleImplRM CliPartyState.bin (smSchemeCoinLogged (Dir.cliPqScheme run ℓ bi
        (gs.st .A) (gs.st .B))) (2 + 1) qep (cliConfigSpkS decT encT) q₀).run gsIn).run) >>= fun x =>
          pure (((x.1.1,
            { cds with bhInsts := cds.bhInsts.set i { bi with gs := some (cliMapGameState CliPartyState.bin (fDir x)) }, instMeta := cds.instMeta.set i (bhMetaAfterSM cds.toModelDriverState bi im q₀ x.1.1), instGs := cds.instGs.set i (some (fDir x)) }), kst), x.2)), CliRetainedStateInv W z.1.1.2 z.1.2 := by
    intro q₀ gsIn gsProjIn fDir fProj hgsIn_map hgsIn_st hpost
    obtain ⟨horacle_eq,
      horacle_inv⟩ :=
      cliOracleImplRM_coinLogged_step hCli hℓ qep decT encT bi (some (mapSt CliPartyState.bin gs))
      (cliPqSigsOf kst bi) (gs.st .A) (gs.st .B) bi.stA0 bi.stB0 gsIn (fun P => hgsIn_st ▸ hGs P) q₀
    subst hgsIn_map
    rw [show cliPqScheme run W ℓ biProj (cliPqSigsOf kst bi) biProj.stA0 biProj.stB0 =
      cliPqScheme run W ℓ biProj (cliPqSigsOf kst bi) bi.stA0 bi.stB0 from rfl, ← horacle_eq, map_bind, bind_map_left]
    refine ⟨bind_congr_of_forall_mem_support _ fun ⟨⟨r, gsOut⟩,
      w⟩ _ => by simp only [map_pure, Prod.map_apply, id_eq, show bhMetaAfterSM (projCliDrv cds) biProj im q₀ r = bhMetaAfterSM cds.toModelDriverState bi im q₀ r from rfl]; congr 4; unfold projCliDrv projInsts cliMapGameState; dsimp only [Option.map]; rw [zipWith_set_ret]; dsimp only [Option.map]; rw [(hpost r gsOut w).1], fun z hz => ?_⟩
    rw [mem_support_bind_iff] at hz
    obtain ⟨⟨⟨r, gsOut⟩, w⟩, hro, hz⟩ := hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    have hlt_bi : i < cds.bhInsts.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hcon)] at hbi
      cases hbi
    refine ⟨by simp [hInv.1], fun j bj hj => ?_⟩
    by_cases hji : i = j
    · subst hji
      rw [List.getElem?_set_self hlt_bi] at hj
      cases Option.some.inj hj
      rw [List.getElem?_set_self (hInv.1 ▸ hlt_bi)]
      refine ⟨⟨_, rfl, rfl⟩, hsig, fun gs'' hgs'' P => ?_⟩
      cases Option.some.inj hgs''
      have hbiGs : ∀ (gs1 gs2 : Option (GameState BinState (Plain ℓ) Bytes)),
        CliPartyDirInv W { bi with gs := gs1 } (cliPqSigsOf kst bi) P (fDir ((r, gsOut),
        w) |>.st P) ↔ CliPartyDirInv W { bi with gs := gs2 } (cliPqSigsOf kst bi) P (fDir ((r, gsOut), w) |>.st P) := fun _ _ => by
        cases P <;> rfl
      exact (hbiGs _ bi.gs).mpr ((hpost r gsOut w).2 ▸ horacle_inv ((r, gsOut), w) hro P)
    · rw [List.getElem?_set_ne hji] at hj
      rw [List.getElem?_set_ne hji]
      exact hInv.2 j bj hj
  unfold dirRunStdSMCoinLogged cliRunStdSMCoinLogged
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure, writerT_run_bind,
    writerT_run_pure, pure_bind, bind_assoc, map_pure, Prod.map_apply, id_eq, List.append_nil,
    show cliPqSigsOf kst biProj = cliPqSigsOf kst bi from rfl]
  rcases q with (((_ | _) | ⟨p,
    c⟩) | _) | _ <;> try exact hstep _ gs (mapSt CliPartyState.bin gs) (fun x => x.1.2) (fun x => x.1.2) rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩)
  cases p
  · exact hstep _ gs (mapSt CliPartyState.bin gs) (fun x => x.1.2) (fun x => x.1.2) rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩)
  have hAlMap : bhAlignTransForBob im.bobAccepted bi.meA.regId bi.hdr c (mapSt CliPartyState.bin gs) =
    mapSt CliPartyState.bin (bhAlignTransForBob im.bobAccepted bi.meA.regId bi.hdr c gs) := by
    unfold bhAlignTransForBob
    split_ifs
    · rfl
    · cases bhPartneredInnerBytes true bi.meA.regId bi.hdr c <;> rfl
  have hAlSt : (bhAlignTransForBob im.bobAccepted bi.meA.regId bi.hdr c gs).st = gs.st := by
    unfold bhAlignTransForBob
    split_ifs
    · rfl
    · cases bhPartneredInnerBytes true bi.meA.regId bi.hdr c <;> rfl
  refine hstep (.inl (.inl (.inr (.B, c)))) _ _ _ _ hAlMap hAlSt fun r gsOut _ => ?_
  rcases r with _ | (_ | _) <;> try exact ⟨rfl, rfl⟩
  dsimp only
  rw [hAlMap, mapSt_inTransit]
  cases (bhAlignTransForBob im.bobAccepted bi.meA.regId bi.hdr c gs).inTransit .A c <;> exact ⟨rfl, rfl⟩

private theorem dirDrvSMCoinLogged_step_proj {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type} {run : CliRun}
    {X : UnreachedPqxdhPrimitives} {W : PEParams}
    (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (cds : CliDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S) (hInv : CliRetainedStateInv W cds kst)
      (tq : (cliGameDrSpec ℓ (BitVec 512)).Domain) :
    Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$>
      ((((dirDrvSMCoinLogged S ℓ run qep decT encT (liftQueryImplStateT2 (n :=
      CoinLogM) (bhNoExtWithSpqr : QueryImpl _ (CliDrvM S ℓ))) tq).run cds).run kst).run) =
      ((((cliDrvSMCoinLogged S ℓ run W qep decT encT (liftQueryImplStateT2 (n :=
        CoinLogM) (bhNoExtWithSpqr : QueryImpl _ (BHDrvM S ℓ))) tq).run (projCliDrv cds)).run kst).run) ∧
    ∀ z ∈ support ((((dirDrvSMCoinLogged S ℓ run qep decT encT (liftQueryImplStateT2 (n :=
      CoinLogM) (bhNoExtWithSpqr : QueryImpl _ (CliDrvM S ℓ))) tq).run cds).run kst).run),
      CliRetainedStateInv W z.1.1.2 z.1.2 := by
  rcases tq with ⟨i, q⟩
  unfold dirDrvSMCoinLogged cliDrvSMCoinLogged
  simp only [StateT.run_bind, StateT.run_get, pure_bind, bhDrvInstClean_projCliDrv hInv.1 i,
    show (projCliDrv cds).instMeta = cds.instMeta from rfl]
  split_ifs
  · simp only [StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply, id_eq, support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
  rcases hbi : cds.bhInsts[i]? with _ | bi
  · rw [show (projCliDrv cds).bhInsts[i]? = none by unfold projCliDrv projInsts; dsimp only; rw [zipWith_getElem?_ret, hbi]]
    simp only [StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply, id_eq, support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
  obtain ⟨⟨gsOpt, higs, _⟩, _⟩ := hInv.2 i bi hbi
  rw [show (projCliDrv cds).bhInsts[i]? = some { bi with gs := gsOpt.map (mapSt CliPartyState.bin) } by unfold projCliDrv projInsts; dsimp only; rw [zipWith_getElem?_ret, hbi, higs], higs]
  rcases cds.instMeta[i]? with _ | im
  · simp only [StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply, id_eq, support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
  dsimp only
  rw [show bhInstIkACorrupted (projCliDrv cds) { bi with gs := gsOpt.map (mapSt CliPartyState.bin) } =
    bhInstIkACorrupted cds.toModelDriverState bi from rfl]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, writerT_run_pure, pure_bind, map_pure,
      Prod.map_apply, id_eq]
    exact ⟨rfl, fun z
      hz => by simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact cliRetainedStateInv_of_spkLookup hInv rfl rfl (fun _ _ h => h)⟩
  cases gsOpt with
  | none =>
    dsimp only [Option.map]
    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, writerT_run_bind, writerT_run_pure, pure_bind]
    rw [show WriterT.run (((liftQueryImplStateT2 (n :=
      CoinLogM) (bhNoExtWithSpqr : QueryImpl _ (CliDrvM S ℓ)) q).run cds).run kst) = pure (((bhSmDefaultWithSpqr q,
      cds), kst), []) from rfl,
      show WriterT.run (((liftQueryImplStateT2 (n :=
        CoinLogM) (bhNoExtWithSpqr : QueryImpl _ (BHDrvM S ℓ)) q).run (projCliDrv cds)).run kst) =
        pure (((bhSmDefaultWithSpqr q, projCliDrv cds), kst), []) from rfl]
    simp only [pure_bind, map_pure, Prod.map_apply, id_eq, List.nil_append,
      show bhMetaAfterSM (projCliDrv cds) { bi with gs := none } im q (bhSmDefaultWithSpqr q) =
      bhMetaAfterSM cds.toModelDriverState bi im q (bhSmDefaultWithSpqr q) from rfl]
    exact ⟨rfl, fun z
      hz => by simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact cliRetainedStateInv_of_spkLookup hInv rfl rfl (fun _ _ h => h)⟩
  | some gs =>
    dsimp only [Option.map]
    have hRun := dirRunStdSMCoinLogged_step_proj hCli hℓ qep decT encT cds kst hInv i bi im gs hbi higs
    rcases q with (((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _ <;> try exact hRun _
    · cases p
      all_goals
        dsimp only [dirStepLocalSMCoinLogged, cliStepLocalSMCoinLogged]
        split_ifs
        · simp only [StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply, id_eq, support_pure,
            Set.mem_singleton_iff]
          exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
        · exact hRun _
    · cases p with
      | A =>
        dsimp only [dirStepLocalSMCoinLogged, cliStepLocalSMCoinLogged]
        split_ifs
        · simp only [StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply, id_eq, support_pure,
            Set.mem_singleton_iff]
          exact ⟨trivial, fun _ hz => hz ▸ hInv⟩
        · exact hRun _
      | B =>
        dsimp only [dirStepLocalSMCoinLogged, cliStepLocalSMCoinLogged]
        rw [show bhPartneredInTransitA true bi.meA.regId bi.hdr c (mapSt CliPartyState.bin gs) =
          bhPartneredInTransitA true bi.meA.regId bi.hdr c gs from rfl]
        by_cases hmal : CryptoVerification.E2E.bhMalformedPreKeyForBob im.bobAccepted bi.hdr c = true
        · simp only [hmal, ↓reduceIte]
          obtain ⟨hstep_eq, hstep_inv⟩ := hRun (.inl (.inr (.B, c)))
          constructor
          · rw [StateT.run_bind, StateT.run_bind, WriterT.run_bind,
              StateT.run_bind, StateT.run_bind, WriterT.run_bind]
            simp only [StateT.run_pure, WriterT.run_pure, map_pure, bind_pure_comp, Functor.map_map]
            rw [← hstep_eq, Functor.map_map]
            rfl
          · intro z hz
            rw [StateT.run_bind, StateT.run_bind, WriterT.run_bind] at hz
            simp only [StateT.run_pure, WriterT.run_pure, map_pure, bind_pure_comp,
              support_map, Set.mem_image] at hz
            rcases hz with ⟨w, hw, rfl⟩
            exact hstep_inv w hw
        · simp only [Bool.not_eq_true] at hmal
          rw [hmal]
          simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs <;>
            first
            | (simp only [StateT.run_pure, writerT_run_pure, map_pure, Prod.map_apply, id_eq,
                support_pure, Set.mem_singleton_iff]; exact ⟨trivial, fun _ hz => hz ▸ hInv⟩)
            | exact hRun _

/-- Projecting `cliPqxdhExpFlagged`'s input log with `sendTapesOfInputs` equals mapping
`cliPqExpProjCoinLogged`'s send-coin log with `coinBytes` (`DEV-CLI18`). -/
theorem cliPqxdhExpFlagged_sendTapes_eq_projCoinLogged {Pt : Type} (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt →
      PublicKey) (A : CliGameAdversary S ℓ (BitVec 512)) (hCli : CliSpecPqxdh run X W) (hℓ : ℓ < 10 ^ 6) :
    Prod.map id sendTapesOfInputs <$> cliPqxdhExpFlagged S run X W ℓ qep decT encT A =
      Prod.map id (List.map coinBytes) <$> cliPqExpProjCoinLogged S run X W ℓ qep decT encT A := by
  rw [cliPqxdhExpFlagged_sendTapes_eq_dirCoinLogged]
  have hDirEq : dirPqExpCoinLogged S run X W ℓ qep decT encT A =
    cliPqExpProjCoinLogged S run X W ℓ qep decT encT A := by
    have hSim : ∀ (mode : BHDrvMode S) {α} (oa : OracleComp (cliGameSpec S ℓ (BitVec 512)) α)
      (cds : CliDriverState S ℓ) (kst : SignalPqxdh.KeyIndState S),
        CliRetainedStateInv W cds kst →
        Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$>
          ((((simulateQ (dirDrvImplCoinLogged S ℓ
          (modelPrims X W) run W qep decT encT bhNoExtWithSpqr mode) oa).run cds).run kst).run) =
          ((((simulateQ (cliDrvImplCoinLogged S ℓ (modelPrims X W) run W qep decT encT bhNoExtWithSpqr mode) oa).run
            (projCliDrv cds)).run kst).run) ∧
        ∀ z ∈ support
          ((((simulateQ (dirDrvImplCoinLogged S ℓ
          (modelPrims X W) run W qep decT encT bhNoExtWithSpqr mode) oa).run cds).run kst).run),
          CliRetainedStateInv W z.1.1.2 z.1.2 := by
      intro mode α oa
      induction oa using OracleComp.inductionOn with
      | pure _ =>
        intro cds kst hs
        simp only [simulateQ_pure, StateT.run_pure, writerT_run_pure, map_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨rfl, fun _ hz => by subst hz; exact hs⟩
      | query_bind t k ih =>
        intro cds kst hs
        have hstep : Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$>
          ((((dirDrvImplCoinLogged S ℓ
          (modelPrims X W) run W qep decT encT bhNoExtWithSpqr mode t).run cds).run kst).run) =
            ((((cliDrvImplCoinLogged S ℓ (modelPrims X W) run W qep decT encT bhNoExtWithSpqr mode t).run
              (projCliDrv cds)).run kst).run) ∧
          ∀ z ∈ support
            ((((dirDrvImplCoinLogged S ℓ
            (modelPrims X W) run W qep decT encT bhNoExtWithSpqr mode t).run cds).run kst).run),
            CliRetainedStateInv W z.1.1.2 z.1.2 := by
          rcases t with ((t_unif | t_ki) | t_ctl) | t_sm
          · change Prod.map (Prod.map (Prod.map id projCliDrv) id) id <$>
              ((((QueryImpl.ofLift unifSpec ProbComp).liftTarget (CliDrvMT S ℓ CoinLogM) t_unif).run cds).run kst).run =
                ((((QueryImpl.ofLift unifSpec ProbComp).liftTarget (BHDrvMCoinLogged S ℓ) t_unif).run
                  (projCliDrv cds)).run kst).run ∧
              ∀ z ∈ support
                ((((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                (CliDrvMT S ℓ CoinLogM) t_unif).run cds).run kst).run, CliRetainedStateInv W z.1.1.2 z.1.2
            simp only [QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply]
            dsimp only [liftM, monadLift, MonadLiftT.monadLift, MonadLift.monadLift, StateT.lift, StateT.run,
              StateT.bind, StateT.pure, WriterT.run, WriterT.mk, WriterT.liftTell]
            simp only [map_eq_bind_pure_comp]
            refine ⟨rfl, fun z hz => ?_⟩
            change z ∈ support ((PFunctor.FreeM.liftObj (OracleSpec.query t_unif) >>= pure ∘ fun a => (a,
              ([] : List (BitVec 512)))) >>= fun x => pure (((x.1, cds), kst), x.2)) at hz
            simp only [bind_assoc, Function.comp_apply, pure_bind, mem_support_bind_iff, support_pure,
              Set.mem_singleton_iff] at hz
            obtain ⟨_, _, rfl⟩ := hz
            exact hs
          · exact emptyLog_step (bhDrvKeyInd_step_proj (modelPrims X W) t_ki cds kst hs)
          · rcases t_ctl with ⟨sid⟩
            exact emptyLog_step (cliDrvStart_step_proj hCli (modelPrims X W) mode sid cds kst hs)
          · exact dirDrvSMCoinLogged_step_proj hCli hℓ qep decT encT cds kst hs t_sm
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          StateT.run_bind, writerT_run_bind, map_bind]
        refine ⟨by rw [← hstep.1, bind_map_left]; exact bind_congr_of_forall_mem_support _ fun z hz => by have h := (ih z.1.1.1 z.1.1.2 z.1.2 (hstep.2 z hz)).1; dsimp only [Prod.map, id] at h ⊢; rw [← h, Functor.map_map, Functor.map_map]; rfl,
          fun w hw => by rw [mem_support_bind_iff] at hw; obtain ⟨z, hz, hw⟩ := hw; rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hw; obtain ⟨u, hu, hw⟩ := hw; simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact (ih z.1.1.1 z.1.1.2 z.1.2 (hstep.2 z hz)).2 u hu⟩
    unfold dirPqExpCoinLogged cliPqExpProjCoinLogged
    simp only [writerT_run_bind, writerT_run_liftM, bind_map_left, List.nil_append]
    refine bind_congr_of_forall_mem_support ($ᵗ Bool) fun b _ => ?_; congr 1
    let mode : BHDrvMode S := fun _ _ _ _ _ => some b; let kst₀ := SignalPqxdh.KeyIndState.empty S true
    obtain ⟨hsim_eq, hsim_inv⟩ := hSim mode A.run {} kst₀ (cliRetainedStateInv_init W kst₀)
    change (((((simulateQ (dirDrvImplCoinLogged S ℓ
      (modelPrims X W) run W qep decT encT bhNoExtWithSpqr mode) A.run).run {}).run kst₀).run) >>= _) =
      (((((simulateQ (cliDrvImplCoinLogged S ℓ (modelPrims X W) run W qep decT encT bhNoExtWithSpqr mode) A.run).run
        (projCliDrv {})).run kst₀).run) >>= _)
    rw [← hsim_eq, bind_map_left]
    refine bind_congr_of_forall_mem_support _ fun z hz => ?_; dsimp only [Prod.map, id]; split_ifs; · rfl
    · simp only [writerT_run_pure, map_pure, Prod.map_apply, id_eq]
      rw [driverSomeInstanceWon_projCliDrv (hsim_inv z hz) b]
  rw [hDirEq]

end Computational.Proofs.LibsignalCli.CliKemFailCouplingHopA

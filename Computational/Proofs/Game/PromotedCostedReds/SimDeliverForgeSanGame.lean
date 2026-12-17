/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
public import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEClamp -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeCKA -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs
public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNECell -- proof-setup: allow-public-import

/-!
# Polymorphic `DeliverForge` Runner & Cell-Game `simulateQ` Coupling

Defines the shared `DFRunnerSpec` abstraction and polymorphic hook/coupling lemmas shared across
cell, bucket, and tracker-halted `DeliverForge` couplings, then instantiates them for
`runBaseDFCellTPaper` to couple `simDeliverForgeClampSan` with `simDeliverForgeClamp`. -/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame

open OracleSpec OracleComp
open _root_.ReductionDsl (isGameQuery)
open _root_.CryptoGames (Party SMScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.Ratchet (RootKey)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFig8 ratchetKeyAdmissible)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C SimFig8St SimFig8C SemHook
  inReceiveOnlyEpoch simParseRecvC evalCKClamp semFwdAnswerHook semResyncHook semFwdEvictHook
  semFwdHook semRecvHook semCorrHook semHandleHookDedup deliverForgeSemHook
  simDeliverForgeOracleDedup simDeliverForgeClamp makesAtMostQueries_iff_isGameQuery
  stateT_lift_run)
open _root_.CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState initSimC)
open _root_.CryptoGames.SM (GameState Config Pos RecvResult partyEnc initState transmitImpl
  deliverImpl noAliceCorrWhileAliceBelowEpoch10)
open _root_.CryptoGames.SM.Thm1 (Mirror)
open _root_.CryptoGames.SM.Construction.DeliverForge (sameHdrScheme challSimDF'Paper specDF
  AdversaryDF AdversaryCompDF simImplDF'Paper simOraclesDF'Paper simTransmitDF'Paper
  simChallDF'Paper simDeliverDF simInjectDF simCorrDFPaper simDeliverForgeDF simCoinsDF
  transmitQueryDF challQueryDF deliverQueryDF injectQueryDF corrQueryDF deliverForgeQuery
  corrImplShiftedPaper afterCorrShifted)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState Params
  SignalMessageProtoCodec)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement (sameWireFig8)
open CryptoVerification.E2E (Bytes CellGameClampInv SemHookClampInv
  cellGameClampInv_transmitImpl cellGameClampInv_deliverImpl cellGameClampInv_injectImplCellT
  cellGameClampInv_deliverForgeBaseImplCellT cellGameClampInv_corrImplShiftedPaper)
open CryptoVerification.LibsignalSession.HeadlineV1 (cellDelta cellShift cellTrivialT
  injectImplCellT deliverForgeBaseImplCellT oracleImplCellTPaper oracleImplBaseDFCellTPaper
  fullImplBaseDFCellTPaper runBaseDFCellTPaper)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame (fig8PartyInv_send
  fig8PartyInv_receive lFig8_send_vS_and_idx lFig8_receive_vS_and_idx GameSanInv
  gameSanInv_deliverImpl)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
  (simulateQ_runner_eq_of_inv SanInv sanInv_init SanRunner
   semSendHook_sanInv_gen semRecvHook_sanInv_gen semCorrHookDedup_sanInv_gen)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle
  (simDeliverForgeOracleSan simDeliverForgeClampSan)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem
  (simDeliverForgeOracleSan_inr_inl_eq simDeliverForgeOracleSan_inr_inr_eq_of_support
   run'_simulateQ_simDeliverForgeOracleDedup_eq_public)

local notation "DFSpec" Pt:arg ℓ:arg =>
  unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)

local notation "DFComp" Pt:arg ℓ:arg =>
  AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)

local macro "pure_supp_at " h:ident : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, simulateQ_pure,
    pure_bind, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at $h:ident)

/-! ## Generic `QueryImpl` and `simOraclesDF'Paper` support helpers -/

theorem implDF_liftM_probComp {Pt St α : Type} {ℓ : ℕ}
    (impl : QueryImpl
      (unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
      (StateT St ProbComp))
    (hinl : ∀ n s, impl (.inl n) s = (query (spec := unifSpec) n >>= fun r => pure (r, s)))
    (p : ProbComp α) (s₀ : St) :
    (simulateQ impl (liftM p : AdversaryCompDF
      (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt) α)).run s₀ =
      (p >>= fun a => pure (a, s₀)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t mx ih =>
    change (simulateQ impl (query (spec := DFSpec Pt ℓ) (.inl t) >>= fun u => liftM (mx u))).run s₀ =
      ((query (spec := unifSpec) t >>= mx) >>= fun a => pure (a, s₀))
    rw [simulateQ_bind, StateT.run_bind, bind_assoc]
    simp only [query, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    dsimp only [StateT.run]; rw [hinl]; simp only [bind_assoc, pure_bind]
    exact bind_congr fun u => ih u

theorem simulateQ_nested_eq_runDF {Pt GS α : Type} [DecidableEq Pt] {ℓ : ℕ} (qep : ℕ)
    (baseImpl : QueryImpl
      (unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
      (StateT GS ProbComp))
    (oa : AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
      (SimFig8C Pt) α)
    (mir : Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)) (gs : GS) :
    (simulateQ baseImpl ((simulateQ (simImplDF'Paper (2 + 1) (qep + 1)) oa).run mir)).run gs =
      ((simulateQ (show QueryImpl
          (unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
          (StateT (Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt) × GS) ProbComp) from
        fun q s => do
          let ((a, mir'), gs') ←
            (simulateQ baseImpl ((simImplDF'Paper (2 + 1) (qep + 1) q).run s.1)).run s.2
          return (a, (mir', gs'))) oa).run (mir, gs) >>=
        fun ⟨a, mir', gs'⟩ => pure ((a, mir'), gs')) := by
  induction oa using OracleComp.inductionOn generalizing mir gs with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind q u ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, MonadLift.monadLift]
    rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind]
    simp only [StateT.run, bind_assoc, pure_bind]
    exact bind_congr fun ⟨⟨a, mir'⟩, gs'⟩ => ih a mir' gs'

section BaseMem

variable {Pt GS : Type} [DecidableEq Pt] {ℓ qep : ℕ}
  (baseImpl : QueryImpl (DFSpec Pt ℓ) (StateT GS ProbComp))

private theorem simTransmit_mem {Q msg rc mir mir' gs gs' res}
    (h : ((res, mir'), gs') ∈ support ((simulateQ baseImpl
      ((simTransmitDF'Paper (2 + 1) (qep + 1) (Q, msg, rc)).run mir)).run gs)) :
    (res, gs') ∈ support ((simulateQ baseImpl (transmitQueryDF Q msg none)).run gs) := by
  unfold simTransmitDF'Paper at h
  simp only [StateT.run_bind, StateT.run_get, stateT_lift_run, simulateQ_bind,
    pure_bind, bind_assoc, mem_support_bind_iff] at h
  obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := h
  rcases res₁ with _ | c
  · pure_supp_at h2; exact h2.1.1 ▸ h2.2 ▸ hbase
  · rcases hep : mir.epMgmt (2 + 1) (qep + 1) Q false with _ | s₁ <;>
      (simp only [hep] at h2; pure_supp_at h2; exact h2.1.1 ▸ h2.2 ▸ hbase)

private theorem simChall_mem {Q m₀ m₁ rc mir mir' gs gs' res}
    (h : ((res, mir'), gs') ∈ support ((simulateQ baseImpl
      ((simChallDF'Paper (2 + 1) (qep + 1) (Q, m₀, m₁, rc)).run mir)).run gs)) :
    (res = none ∧ gs' = gs) ∨
      (res, gs') ∈ support ((simulateQ baseImpl
        (transmitQueryDF Q (if mir.b then m₁ else m₀) none)).run gs) := by
  unfold simChallDF'Paper at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  rcases hep : mir.epMgmt (2 + 1) (qep + 1) Q false with _ | s₁ <;> simp only [hep] at h
  · pure_supp_at h; exact Or.inl ⟨h.1.1, h.2⟩
  · cases hsc : s₁.safeCh (2 + 1) Q <;> simp only [hsc] at h
    · simp only [Bool.not_false, ↓reduceIte] at h; pure_supp_at h; exact Or.inl ⟨h.1.1, h.2⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_run,
        simulateQ_bind, bind_assoc, pure_bind, mem_support_bind_iff] at h
      obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := h
      rcases res₁ with _ | c <;> (pure_supp_at h2; exact Or.inr (h2.1.1 ▸ h2.2 ▸ hbase))

private theorem simDeliver_mem {Q c mir mir' gs gs' res}
    (h : ((res, mir'), gs') ∈ support ((simulateQ baseImpl
      ((simDeliverDF (Q, c)).run mir)).run gs)) :
    ∃ res₁, (res₁, gs') ∈ support ((simulateQ baseImpl (deliverQueryDF Q c)).run gs) ∧
      (∀ t i pm, res = some (.accepted t i pm) → ∃ pm', res₁ = some (.accepted t i pm')) := by
  unfold simDeliverDF at h
  simp only [StateT.run_bind, StateT.run_get, stateT_lift_run, simulateQ_bind,
    pure_bind, bind_assoc, mem_support_bind_iff] at h
  obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := h; refine ⟨res₁, ?_⟩
  rcases res₁ with _ | (_ | ⟨t', i', pm'⟩)
  · pure_supp_at h2; exact ⟨h2.2 ▸ hbase, fun _ _ _ hc => by rw [h2.1.1] at hc; cases hc⟩
  · pure_supp_at h2; exact ⟨h2.2 ▸ hbase, fun _ _ _ hc => by rw [h2.1.1] at hc; cases hc⟩
  · rcases htr : mir.inTransit Q.other c with _ | r <;>
      (simp only [htr] at h2; pure_supp_at h2
       exact ⟨h2.2 ▸ hbase, fun t i pm hc => by rw [h2.1.1] at hc; cases hc; exact ⟨pm', rfl⟩⟩)

private theorem simInject_mem {Q c mir mir' gs gs' res}
    (h : ((res, mir'), gs') ∈ support ((simulateQ baseImpl
      ((simInjectDF (Q, c)).run mir)).run gs)) :
    (res, gs') ∈ support ((simulateQ baseImpl (injectQueryDF Q c)).run gs) := by
  unfold simInjectDF at h
  simp only [StateT.run_bind, StateT.run_get, stateT_lift_run, simulateQ_bind,
    pure_bind, bind_assoc, mem_support_bind_iff] at h
  obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := h
  rcases res₁ with _ | (_ | ⟨_, _, _⟩) <;> (pure_supp_at h2; exact h2.1.1 ▸ h2.2 ▸ hbase)

private theorem simCorr_mem {Q mir mir' gs gs' res}
    (h : ((res, mir'), gs') ∈ support ((simulateQ baseImpl
      ((simCorrDFPaper Q).run mir)).run gs)) :
    (res = none ∧ gs' = gs) ∨
      (res, gs') ∈ support ((simulateQ baseImpl (corrQueryDF Q)).run gs) := by
  unfold simCorrDFPaper at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  cases hca : mir.corrAllowedPaper Q <;> simp only [hca] at h
  · simp only [Bool.not_false, ↓reduceIte] at h; pure_supp_at h; exact Or.inl ⟨h.1.1, h.2⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_run,
      simulateQ_bind, bind_assoc, pure_bind, mem_support_bind_iff] at h
    obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := h
    rcases res₁ with _ | st' <;>
      (simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte] at h2; pure_supp_at h2
       exact Or.inr (h2.1.1 ▸ h2.2 ▸ hbase))

private theorem simDeliverForge_mem {Q c c' mir mir' gs gs' res}
    (h : ((res, mir'), gs') ∈ support ((simulateQ baseImpl
      ((simDeliverForgeDF (Q, c, c')).run mir)).run gs)) :
    ∃ res₁, (res₁, gs') ∈ support ((simulateQ baseImpl (deliverForgeQuery Q c c')).run gs) := by
  unfold simDeliverForgeDF at h
  simp only [StateT.run_bind, StateT.run_get, stateT_lift_run, simulateQ_bind,
    pure_bind, bind_assoc, mem_support_bind_iff] at h
  obtain ⟨⟨res₁, gs₁⟩, hbase, h2⟩ := h
  rcases res₁ with _ | (_ | ⟨_, _, _⟩) <;> (pure_supp_at h2; exact ⟨_, h2.2 ▸ hbase⟩)

end BaseMem

/-! ## `GameSanInv` preservation for base cell-game oracles -/

private theorem epMgmt_st_eq {St Msg C : Type}
    {gs s₁ : GameState St Msg C} {Δ qep : ℕ} {Q : Party} {bad : Bool}
    (h : gs.epMgmt Δ qep Q bad = some s₁) : s₁.st = gs.st := by
  unfold GameState.epMgmt at h; split_ifs at h <;> injection h with h <;> subst h <;> rfl

private theorem stateT_liftProb_run {σ α : Type} (p : ProbComp α) (s : σ) :
    (liftM p : StateT σ ProbComp α).run s = (p >>= fun a => pure (a, s)) := rfl

section BaseCellInv

variable {Pt : Type} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {C : Crypto}
  {codec : SignalMessageProtoCodec} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
  {lam : Pt} {q m qep : ℕ} {tL : Option ℕ} {tStar : ℕ}

private theorem gameSanInv_transmitImpl_delta [DecidableEq Pt] [Zero Pt] {Δ : ℕ}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {Q : Party} {msg : LibsignalMsgPublicPart × Plain ℓ} {rc : Option (BitVec 256)}
    {res : Option (Fig8C Pt)} (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support ((transmitImpl
      (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam) Δ (qep + 1) (Q, msg, rc)).run gs)) :
    GameSanInv q m gs' ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
  have hInv0 := hInv.mono (Nat.le_succ m); unfold transmitImpl at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hw : gs.win = true
  · simp only [hw, ↓reduceIte] at hmem; pure_supp_at hmem
    rcases hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ hc => nomatch hc⟩
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_liftProb_run, bind_assoc,
      pure_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨coins, bad⟩, -, hmem⟩ := hmem
    rcases hep : gs.epMgmt Δ (qep + 1) Q bad with _ | s₁ <;>
      (simp only [hep] at hmem; pure_supp_at hmem; rcases hmem with ⟨rfl, rfl⟩)
    · exact ⟨hInv0, fun _ hc => nomatch hc⟩
    · have hst := epMgmt_st_eq hep; have hm1 : m + 1 ≤ q := hInv.hm
      have hsub : (q - (m + 1)) + 1 = q - m := by omega
      have hsend := lFig8_send_vS_and_idx (Dh := Dh) (encPt := encPt) (C := C) (codec := codec)
        (ℓ := ℓ) (encT := encT) (idOf := idOf) (lam := lam) (hst ▸ hInv.hvs Q) msg coins
      refine ⟨{ hm := hInv0.hm, hparty := fun R => ?_, hvs := fun R vs hv => ?_ },
        fun _ hc => Option.some.inj hc ▸ hsend.2.trans_eq hsub⟩
      · dsimp only [GameState.record]; by_cases hR : R = Q
        · subst hR; simp only [Function.update_self]
          exact (fig8PartyInv_send (hst ▸ hInv.hparty R) msg coins).mono (Nat.mul_le_mul_left 25000 (by omega))
        · simp only [Function.update_of_ne hR, hst]; exact hInv0.hparty R
      · dsimp only [GameState.record] at hv; by_cases hR : R = Q
        · subst hR; simp only [Function.update_self] at hv; exact (hsend.1 vs hv).trans_eq hsub
        · simp only [Function.update_of_ne hR, hst] at hv; exact hInv0.hvs R vs hv

private theorem gameSanInv_accept_cell [Zero Pt]
    {gs : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {Q : Party} {c : Fig8C Pt} {st' : Fig8St Pt} {t i : ℕ}
    {pm : LibsignalMsgPublicPart × Plain ℓ} (pos : Pos) (hInv : GameSanInv q (m + 1) gs)
    (hrcv : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive (gs.st Q) c =
      some (st', t, i, pm)) :
    GameSanInv q m (gs.accept Q st' pos) ∧ i = c.2.1 := by
  have hm1 : m + 1 ≤ q := hInv.hm; have hInv0 := hInv.mono (Nat.le_succ m)
  obtain ⟨hvS_eq, hi_eq⟩ := lFig8_receive_vS_and_idx hrcv
  refine ⟨{ hm := hInv0.hm, hparty := fun R => ?_, hvs := fun R vs hv => ?_ }, hi_eq⟩
  · dsimp only [GameState.accept, GameState.delete]; by_cases hR : R = Q
    · subst hR; simp only [Function.update_self]
      exact (fig8PartyInv_receive (hInv.hparty R) hrcv).mono (by omega)
    · simp only [Function.update_of_ne hR]; exact hInv0.hparty R
  · dsimp only [GameState.accept, GameState.delete] at hv; by_cases hR : R = Q
    · subst hR; simp only [Function.update_self, hvS_eq] at hv; exact hInv0.hvs R vs hv
    · simp only [Function.update_of_ne hR] at hv; exact hInv0.hvs R vs hv

private theorem gameSanInv_injectImplCellT [DecidableEq Pt] [Zero Pt]
    {cfg : Config (LibsignalMsgPublicPart × Plain ℓ)}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {Q : Party} {c : Fig8C Pt} {res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))}
    (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support ((injectImplCellT
      (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam) qep tL tStar cfg (Q, c)).run gs)) :
    GameSanInv q m gs' ∧ ∀ t i pm, res = some (.accepted t i pm) → i = c.2.1 := by
  have hInv0 := hInv.mono (Nat.le_succ m); unfold injectImplCellT at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  split_ifs at hmem
  · pure_supp_at hmem; rcases hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ _ _ hc => nomatch hc⟩
  · rcases hrcv : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive (gs.st Q) c with
      _ | ⟨st', t', i', m'⟩ <;> simp only [hrcv] at hmem
    · pure_supp_at hmem; rcases hmem with ⟨rfl, rfl⟩; exact ⟨hInv0, fun _ _ _ hc => nomatch hc⟩
    · split_ifs at hmem <;> (pure_supp_at hmem; rcases hmem with ⟨rfl, rfl⟩)
      · exact ⟨hInv0, fun _ _ _ hc => nomatch hc⟩
      · obtain ⟨hacc, hi_eq⟩ := gameSanInv_accept_cell ⟨Q.other, t', i'⟩ hInv hrcv
        exact ⟨hacc, fun _ _ _ hc => by
          injection hc with hc; injection hc with _ hi _; exact hi.symm.trans hi_eq⟩
      · exact ⟨⟨hInv0.hm, hInv0.hparty, hInv0.hvs⟩, fun _ _ _ hc => nomatch hc⟩
      · exact ⟨⟨hInv0.hm, hInv0.hparty, hInv0.hvs⟩, fun _ _ _ hc => nomatch hc⟩

private theorem gameSanInv_deliverForgeBaseImplCellT [DecidableEq Pt] [Zero Pt]
    {cfg : Config (LibsignalMsgPublicPart × Plain ℓ)}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {Q : Party} {c c' : Fig8C Pt} {res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ))}
    (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support ((deliverForgeBaseImplCellT
      (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam) qep tL tStar
      sameHdrScheme cfg (Q, c, c')).run gs)) :
    GameSanInv q m gs' := by
  have hInv0 := hInv.mono (Nat.le_succ m); unfold deliverForgeBaseImplCellT at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  split_ifs at hmem
  · pure_supp_at hmem; exact hmem.2 ▸ hInv0
  · rcases htr : gs.inTransit Q.other c with _ | r <;> simp only [htr] at hmem
    · pure_supp_at hmem; exact hmem.2 ▸ hInv0
    · split_ifs at hmem
      · pure_supp_at hmem; exact hmem.2 ▸ hInv0
      · rcases hrcv : (lFig8 Dh encPt C codec ℓ encT idOf 25000 lam).receive (gs.st Q) c' with
          _ | ⟨st', t', i', m'⟩ <;> simp only [hrcv] at hmem
        · pure_supp_at hmem; exact hmem.2 ▸ hInv0
        · split_ifs at hmem <;> (pure_supp_at hmem; rcases hmem with ⟨_, rfl⟩)
          · exact hInv0
          · exact (gameSanInv_accept_cell ⟨Q.other, t', i'⟩ hInv hrcv).1
          · exact ⟨hInv0.hm, hInv0.hparty, hInv0.hvs⟩
          · exact ⟨hInv0.hm, hInv0.hparty, hInv0.hvs⟩

private theorem gameSanInv_corrImplShiftedPaper {l : ℕ}
    {gs gs' : GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {Q : Party} {res : Option (Fig8St Pt)}
    (hInv : GameSanInv q (m + 1) gs)
    (hmem : (res, gs') ∈ support
      ((corrImplShiftedPaper (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (C := Fig8C Pt) l Q).run gs)) :
    GameSanInv q m gs' ∧ ∀ fig8st, res = some fig8st → fig8st = gs.st Q := by
  have hInv0 := hInv.mono (Nat.le_succ m); unfold corrImplShiftedPaper at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  split_ifs at hmem <;> (pure_supp_at hmem; rcases hmem with ⟨rfl, rfl⟩)
  · exact ⟨hInv0, fun _ hc => nomatch hc⟩
  · have hst : (afterCorrShifted l gs Q).st = gs.st := by unfold afterCorrShifted; split_ifs <;> rfl
    exact ⟨⟨hInv0.hm, fun R => hst ▸ hInv0.hparty R, fun R => hst ▸ hInv0.hvs R⟩,
      fun _ hc => (Option.some.inj hc).symm⟩

end BaseCellInv

/-! ## Polymorphic `DFRunnerSpec`, `SanRunner`, and `SemHookClampInv` -/

/-- Projection contract for any `DeliverForge` game runner (`cellImplDF` or `bucketImplDF`)
whose `.inr` queries project onto `fullImplBaseDFCellTPaper` composed with `simOraclesDF'Paper`. -/
structure DFRunnerSpec {PQ PQC Pt St : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (qep : ℕ) (tL : Option ℕ) (tStar : ℕ)
    (cfg : Config (LibsignalMsgPublicPart × Plain ℓ))
    (impl : QueryImpl
      (unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
      (StateT St ProbComp))
    (projMir : St → Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt))
    (projGS : St → GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)) :
    Prop where
  inl_eq : ∀ n s, impl (.inl n) s = (query (spec := unifSpec) n >>= fun r => pure (r, s))
  inr_mem : ∀ q₀ s r s', (r, s') ∈ support ((impl (.inr q₀)).run s) →
    ((r, projMir s'), projGS s') ∈ support ((simulateQ
      (fullImplBaseDFCellTPaper (lFig8 Dh encPt P.C P.codec ℓ encT
        (fun R => if R == Party.A then P.idA else P.idB) 25000 lam)
        (qep + 1) tL tStar sameHdrScheme cfg)
      ((simOraclesDF'Paper (2 + 1) (qep + 1) q₀).run (projMir s))).run (projGS s))

@[expose] def deliverForgeRunnerSemHook {PQC Pt St : Type} [DecidableEq Pt] [SampleableType PQC]
    {ℓ : ℕ}
    (impl : QueryImpl
      (unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
      (StateT St ProbComp)) :
    SemHook PQC Pt ℓ unifSpec (List (SimFig8C Pt) × St) where
  sampleBv256 := ($ᵗ (BitVec 256) : ProbComp (BitVec 256))
  samplePqc := ($ᵗ PQC : ProbComp PQC)
  onSendCoins _ _ exs := pure (exs, exs)
  onTr Q m rc exs := do
    let ((res, ex'), s') ←
      (simulateQ impl ((deliverForgeSemHook (PQC := PQC)).onTr Q m rc exs.1)).run exs.2
    return (res, (ex', s'))
  onCh Q m₀ m₁ rc exs := do
    let ((res, ex'), s') ←
      (simulateQ impl ((deliverForgeSemHook (PQC := PQC)).onCh Q m₀ m₁ rc exs.1)).run exs.2
    return (res, (ex', s'))
  onDl Q c exs := do
    let ((res, ex'), s') ←
      (simulateQ impl ((deliverForgeSemHook (PQC := PQC)).onDl Q c exs.1)).run exs.2
    return (res, (ex', s'))
  onIj Q c exs := do
    let ((res, ex'), s') ←
      (simulateQ impl ((deliverForgeSemHook (PQC := PQC)).onIj Q c exs.1)).run exs.2
    return (res, (ex', s'))
  onCr Q exs := do
    let ((res, ex'), s') ←
      (simulateQ impl ((deliverForgeSemHook (PQC := PQC)).onCr Q exs.1)).run exs.2
    return (res, (ex', s'))
  onProbe Q c' exs :=
    (simulateQ impl ((deliverForgeSemHook (PQC := PQC)).onProbe Q c' exs.1)).run exs.2
  onDeliverPost _ _ _ exs := pure exs

@[expose] def packRunnerDF {PQ Pt St α : Type} {ℓ : ℕ}
    (x : (α × (LibsignalToModularSchemeSimState PQ Pt ℓ × List (SimFig8C Pt))) × St) :
    α × (LibsignalToModularSchemeSimState PQ Pt ℓ × (List (SimFig8C Pt) × St)) :=
  (x.1.1, (x.1.2.1, (x.1.2.2, x.2)))

section RunnerTheorems

variable {PQ PQC Pt St : Type} [DecidableEq Pt] [Zero Pt] {ℓ qep : ℕ}
  {tL : Option ℕ} {tStar : ℕ} {cfg : Config (LibsignalMsgPublicPart × Plain ℓ)}
  {P : Params PQ PQC} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
  {impl : QueryImpl (DFSpec Pt ℓ) (StateT St ProbComp)}
  {projMir : St → Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)}
  {projGS : St → GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)}

private abbrev lFig8P (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :=
  lFig8 Dh encPt P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB) 25000 lam

private theorem DFRunnerSpec.inr_bind_mem {β : Type}
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    (q₀ : (specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)).Domain)
    (f : (specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)).Range q₀ → β)
    (s s' : St) {b : β}
    (hy : (b, s') ∈ support ((simulateQ impl (query (spec := DFSpec Pt ℓ) (.inr q₀) >>=
        fun r => pure (f r))).run s)) :
    ∃ r, b = f r ∧ ((r, projMir s'), projGS s') ∈ support ((simulateQ
      (fullImplBaseDFCellTPaper (lFig8P (ℓ := ℓ) P Dh encPt encT lam)
        (qep + 1) tL tStar sameHdrScheme cfg)
      ((simOraclesDF'Paper (2 + 1) (qep + 1) q₀).run (projMir s))).run (projGS s)) := by
  simp only [query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_bind,
    simulateQ_query, simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hy
  obtain ⟨⟨r, s₁⟩, hmem, rfl, rfl⟩ := hy; exact ⟨r, rfl, h.inr_mem q₀ s r s' hmem⟩

private theorem DFRunnerSpec.query_mem_unpack
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    (q₀ : (specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)).Domain)
    (s s' : St) {r}
    (hy : (r, s') ∈ support ((simulateQ impl (query (spec := DFSpec Pt ℓ) (.inr q₀))).run s)) :
    ((r, projMir s'), projGS s') ∈ support ((simulateQ
      (fullImplBaseDFCellTPaper (lFig8P (ℓ := ℓ) P Dh encPt encT lam)
        (qep + 1) tL tStar sameHdrScheme cfg)
      ((simOraclesDF'Paper (2 + 1) (qep + 1) q₀).run (projMir s))).run (projGS s)) := by
  simp only [query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_query] at hy
  exact h.inr_mem q₀ s r s' hy

local macro "base_eval " h:ident : tactic =>
  `(tactic| simpa only [transmitQueryDF, deliverQueryDF, injectQueryDF, corrQueryDF, deliverForgeQuery,
      query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simulateQ_query,
      fullImplBaseDFCellTPaper, oracleImplBaseDFCellTPaper, oracleImplCellTPaper,
      QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] using $h:ident)

private theorem DFRunnerSpec.tr_base_mem
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    {Q msg rc s s' res}
    (hy : (res, s') ∈ support ((simulateQ impl (transmitQueryDF Q msg rc)).run s)) :
    (res, projGS s') ∈ support ((transmitImpl (lFig8P (ℓ := ℓ) P Dh encPt encT lam)
      (cellDelta tL tStar) (qep + 1) (Q, msg, none)).run (projGS s)) := by
  have hmem := h.query_mem_unpack _ s s' hy
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl] at hmem
  have hbase := simTransmit_mem _ hmem; base_eval hbase

private theorem DFRunnerSpec.ch_base_mem
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    {Q m₀ m₁ rc s s' res}
    (hy : (res, s') ∈ support ((simulateQ impl (challQueryDF Q m₀ m₁ rc)).run s)) :
    (res = none ∧ projGS s' = projGS s) ∨
      (res, projGS s') ∈ support ((transmitImpl (lFig8P (ℓ := ℓ) P Dh encPt encT lam)
        (cellDelta tL tStar) (qep + 1)
        (Q, if (projMir s).b then m₁ else m₀, none)).run (projGS s)) := by
  have hmem := h.query_mem_unpack _ s s' hy
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hmem
  exact (simChall_mem _ hmem).imp_right fun hbase => by base_eval hbase

private theorem DFRunnerSpec.dl_base_mem [SampleableType PQC]
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    {Q c ex ex' s s' res}
    (hy : ((res, ex'), s') ∈ support ((simulateQ impl
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onDl Q c ex)).run s)) :
    ∃ res₁, (res₁, projGS s') ∈ support ((deliverImpl (lFig8P (ℓ := ℓ) P Dh encPt encT lam)
        cfg (Q, c)).run (projGS s)) ∧
      (∀ t i pm, res = some (.accepted t i pm) → ∃ pm', res₁ = some (.accepted t i pm')) := by
  dsimp only [deliverForgeSemHook, deliverQueryDF] at hy
  obtain ⟨_, hbf, hmem⟩ := h.inr_bind_mem _ _ s s' hy; rcases Prod.mk.inj hbf with ⟨rfl, -⟩
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hmem
  obtain ⟨res₁, hbase, hacc⟩ := simDeliver_mem _ hmem
  exact ⟨res₁, by base_eval hbase, hacc⟩

private theorem DFRunnerSpec.ij_base_mem [SampleableType PQC]
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    {Q c ex ex' s s' res}
    (hy : ((res, ex'), s') ∈ support ((simulateQ impl
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onIj Q c ex)).run s)) :
    (res, projGS s') ∈ support ((injectImplCellT (lFig8P (ℓ := ℓ) P Dh encPt encT lam)
      (qep + 1) tL tStar cfg (Q, c)).run (projGS s)) := by
  dsimp only [deliverForgeSemHook, injectQueryDF] at hy
  obtain ⟨_, hbf, hmem⟩ := h.inr_bind_mem _ _ s s' hy; rcases Prod.mk.inj hbf with ⟨rfl, -⟩
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hmem
  have hbase := simInject_mem _ hmem; base_eval hbase

private theorem DFRunnerSpec.cr_base_mem [SampleableType PQC]
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    {Q ex ex' s s' res}
    (hy : ((res, ex'), s') ∈ support ((simulateQ impl
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onCr Q ex)).run s)) :
    (res = none ∧ projGS s' = projGS s) ∨
      (res, projGS s') ∈ support ((corrImplShiftedPaper (St := Fig8St Pt)
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (C := Fig8C Pt)
        (cellShift tL tStar) Q).run (projGS s)) := by
  dsimp only [deliverForgeSemHook, corrQueryDF] at hy
  obtain ⟨_, hbf, hmem⟩ := h.inr_bind_mem _ _ s s' hy; rcases Prod.mk.inj hbf with ⟨rfl, -⟩
  simp only [simOraclesDF'Paper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr] at hmem
  exact (simCorr_mem _ hmem).imp_right fun hbase => by base_eval hbase

private theorem DFRunnerSpec.probe_base_mem [SampleableType PQC]
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    {Q c' ex ex' s s'}
    (hy : (ex', s') ∈ support ((simulateQ impl
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onProbe Q c' ex)).run s)) :
    projGS s' = projGS s ∨
      ∃ c res₁, (res₁, projGS s') ∈ support ((deliverForgeBaseImplCellT
        (lFig8P (ℓ := ℓ) P Dh encPt encT lam) (qep + 1) tL tStar sameHdrScheme cfg
        (Q, c, c')).run (projGS s)) := by
  dsimp only [deliverForgeSemHook] at hy
  rcases hfind : ex.find? (fun c => sameWireFig8 c c') with _ | c <;> simp only [hfind] at hy
  · pure_supp_at hy; exact Or.inl (congrArg projGS hy.2)
  · dsimp only [deliverForgeQuery] at hy; obtain ⟨_, -, hmem⟩ := h.inr_bind_mem _ _ s s' hy
    simp only [simOraclesDF'Paper, QueryImpl.add_apply_inr] at hmem
    obtain ⟨res₁, hbase⟩ := simDeliverForge_mem _ hmem
    exact Or.inr ⟨c, res₁, by base_eval hbase⟩

private theorem unpack_runner_hook {α : Type}
    {m : (DFComp Pt ℓ) (α × List (SimFig8C Pt))} {ex' : List (SimFig8C Pt)} {s s' : St} {res : α}
    (hy : (res, (ex', s')) ∈ support ((simulateQ impl m).run s >>= fun ⟨⟨r, e⟩, s₁⟩ => pure (r, (e, s₁)))) :
    ((res, ex'), s') ∈ support ((simulateQ impl m).run s) := by
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hy
  obtain ⟨⟨⟨r, e⟩, s₁⟩, h0, rfl, rfl, rfl⟩ := hy; exact h0

private theorem unpack_onSend_hook {α : Type}
    {m : (DFComp Pt ℓ) α} {f : α → List (SimFig8C Pt)} {ex' : List (SimFig8C Pt)} {s s' : St} {res : α}
    (hy : ((res, ex'), s') ∈ support ((simulateQ impl (m >>= fun r => pure (r, f r))).run s)) :
    (res, s') ∈ support ((simulateQ impl m).run s) := by
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure, StateT.run_pure,
    support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hy
  obtain ⟨⟨r, s₁⟩, h0, ⟨rfl, _⟩, rfl⟩ := hy; exact h0

theorem DFRunnerSpec.transmitQueryDF_sanInv {q m : ℕ}
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    (Q : Party) (msg : LibsignalMsgPublicPart × Plain ℓ) (rc : Option (BitVec 256))
    (s s' : St) (res : Option (Fig8C Pt)) (hInv : GameSanInv q (m + 1) (projGS s))
    (hy : (res, s') ∈ support ((simulateQ impl (transmitQueryDF Q msg rc)).run s)) :
    GameSanInv q m (projGS s') ∧ ∀ c, res = some c → c.2.1 ≤ q - m :=
  gameSanInv_transmitImpl_delta hInv (h.tr_base_mem hy)

theorem DFRunnerSpec.challQueryDF_sanInv {q m : ℕ}
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    (Q : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (rc : Option (BitVec 256))
    (s s' : St) (res : Option (Fig8C Pt)) (hInv : GameSanInv q (m + 1) (projGS s))
    (hy : (res, s') ∈ support ((simulateQ impl (challQueryDF Q m₀ m₁ rc)).run s)) :
    GameSanInv q m (projGS s') ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
  rcases h.ch_base_mem hy with ⟨rfl, hgs⟩ | hbase
  · rw [hgs]; exact ⟨hInv.mono (Nat.le_succ m), fun _ hc => nomatch hc⟩
  · exact gameSanInv_transmitImpl_delta hInv hbase

theorem DFRunnerSpec.onCr_sanInv [SampleableType PQC] {q m : ℕ}
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    (Q : Party) (ex ex' : List (Fig8C Pt)) (s s' : St) (res : Option (Fig8St Pt))
    (hInv : GameSanInv q (m + 1) (projGS s))
    (hy : ((res, ex'), s') ∈ support ((simulateQ impl
      ((deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onCr Q ex)).run s)) :
    GameSanInv q m (projGS s') ∧ ∀ fig8st, res = some fig8st → fig8st = (projGS s).st Q := by
  rcases h.cr_base_mem hy with ⟨rfl, hgs⟩ | hbase
  · rw [hgs]; exact ⟨hInv.mono (Nat.le_succ m), fun _ hc => nomatch hc⟩
  · exact gameSanInv_corrImplShiftedPaper hInv hbase

theorem DFRunnerSpec.toSanRunner [SampleableType PQC] {q : ℕ}
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS) :
    SanRunner (St := St) (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) q impl projGS where
  hSamplePqc _ _ _ hx := by
    simp only [deliverForgeSemHook, simulateQ_bind, StateT.run_bind,
      implDF_liftM_probComp impl h.inl_eq, bind_assoc, pure_bind, mem_support_bind_iff] at hx
    obtain ⟨rq, -, hx⟩ := hx; exact ⟨rq, hx⟩
  hSampleBv256 _ _ _ hx := by
    simp only [deliverForgeSemHook, simulateQ_bind, StateT.run_bind,
      implDF_liftM_probComp impl h.inl_eq, bind_assoc, pure_bind, mem_support_bind_iff] at hx
    obtain ⟨rc, -, hx⟩ := hx; exact ⟨rc, hx⟩
  hSendCoins hx := by
    dsimp only [deliverForgeSemHook] at hx
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    exact congrArg Prod.snd hx
  hTr hg hx := h.transmitQueryDF_sanInv _ _ _ _ _ _ hg (unpack_onSend_hook hx)
  hCh hg hx := h.challQueryDF_sanInv _ _ _ _ _ _ _ hg (unpack_onSend_hook hx)
  hDl hg hx := by
    obtain ⟨res₁, hbase, hacc⟩ := h.dl_base_mem hx
    obtain ⟨hfg', hi⟩ := gameSanInv_deliverImpl hg hbase
    exact ⟨hfg', fun t i pm hc => by obtain ⟨pm', h1⟩ := hacc t i pm hc; exact hi t i pm' h1⟩
  hIj hg hx := gameSanInv_injectImplCellT hg (h.ij_base_mem hx)
  hCr hg hx := h.onCr_sanInv _ _ _ _ _ _ hg hx
  hProbe {m Q c' ex st y} hg hx := by
    rcases y with ⟨ex', s'⟩
    rcases h.probe_base_mem hx with hgs | ⟨c, res₁, hbase⟩
    · rw [hgs]; exact hg.mono (Nat.le_succ _)
    · exact gameSanInv_deliverForgeBaseImplCellT hg hbase

theorem DFRunnerSpec.inl_lift {StO : Type}
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    (O : QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)
      (StateT StO (DFComp Pt ℓ)))
    (hO : ∀ n, O (.inl n) = StateT.lift (query (spec := DFSpec Pt ℓ) (.inl n)))
    (n : unifSpec.Domain) (st : StO) (s : St) :
    (simulateQ impl ((O (.inl n)).run st)).run s =
      (query (spec := unifSpec) n >>= fun r => pure ((r, st), s)) := by
  rw [hO n]; simp only [stateT_lift_run, query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, simulateQ_bind, simulateQ_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  dsimp only [StateT.run]; rw [h.inl_eq]; simp only [bind_assoc, pure_bind]; rfl

theorem DFRunnerSpec.simulateQ_simDeliverForgeOracleSan_eq [SampleableType PQC] {q : ℕ}
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS)
    (decT : PublicKey → Option Pt) (B T Kc Bsk : ℕ) {α : Type}
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes) α)
    (m : ℕ) (hq : oa.IsQueryBoundP
      (isGameQuery (G := CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes)) m)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : List (Fig8C Pt)) (ms : St)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk)
    (hInv : SanInv q m sC (projGS ms)) :
    (simulateQ impl ((simulateQ (simDeliverForgeOracleSan P Dh encPt encT decT lam qep B T Kc Bsk)
        oa).run (sC, ex))).run ms =
      (simulateQ impl ((simulateQ (simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B)
        oa).run (sC, ex))).run ms := by
  have hrun := h.toSanRunner (q := q)
  refine simulateQ_runner_eq_of_inv impl _ _ (h.inl_lift _ fun _ => rfl) (h.inl_lift _ fun _ => rfl)
    (fun m st s => SanInv q m st.1 (projGS s))
    (fun m' t ⟨sC, ex⟩ s hInv' => ?_) (fun m' t ⟨sC, ex⟩ s hInv' => ?_) oa m hq (sC, ex) ms hInv
  · have hm1 : m' + 1 ≤ q := hInv'.hgame.hm
    rcases t with t₀ | Q
    · rw [simDeliverForgeOracleSan_inr_inl_eq P Dh encPt encT decT lam qep t₀ (sC, ex)
        (B0 := 25000 * (q - (m' + 1))) (by omega) hInv'.hkept (by omega)
        (fun R g hg => by have := hInv'.hchains R g hg; omega)]
    · refine simDeliverForgeOracleSan_inr_inr_eq_of_support P Dh encPt encT decT lam qep Q
        (sC, ex) impl s fun ⟨⟨res, ex'⟩, s'⟩ hx fig8st hres t_ep v hv => ?_
      obtain ⟨-, hst_eq⟩ := h.onCr_sanInv Q ex ex' s s' res hInv'.hgame hx
      rw [hst_eq fig8st hres] at hv
      exact ((hInv'.hgame.hparty Q).2 t_ep v hv).mono (by omega)
  · rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
    · exact semSendHook_sanInv_gen hrun P Dh encPt encT lam sC ex s Q m₀ none r hInv'
    · exact semSendHook_sanInv_gen hrun P Dh encPt encT lam sC ex s Q m₀ (some m₁) r hInv'
    · have hstep : ((simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B
          (.inr (.inl (.inl (.inr (Q, w)))))).run (sC, ex)) =
        semRecvHook P Dh encPt encT decT lam
          (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) qep B sC ex Q w true := by
        dsimp only [simDeliverForgeOracleDedup, StateT.run, StateT.mk, semHandleHookDedup]
        have hpost : (deliverForgeSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ)).onDeliverPost =
            fun _ _ _ ex' => pure ex' := rfl
        rw [hpost]; simp only [pure_bind, Prod.mk.eta, bind_pure]
      rw [hstep]; exact semRecvHook_sanInv_gen hrun P Dh encPt encT decT lam sC ex s Q w true hInv'
    · exact semRecvHook_sanInv_gen hrun P Dh encPt encT decT lam sC ex s Q w false hInv'
    · exact semCorrHookDedup_sanInv_gen hrun P Dh encT sC ex s Q hInv'

theorem DFRunnerSpec.semHookClampInv [SampleableType PQC] (B : ℕ)
    (h : DFRunnerSpec P Dh encPt encT lam qep tL tStar cfg impl projMir projGS) :
    SemHookClampInv B (fun m (exs : List (SimFig8C Pt) × St) => CellGameClampInv B m (projGS exs.2))
      (deliverForgeRunnerSemHook (PQC := PQC) impl) where
  mono hle hg := hg.mono hle
  onSendCoins_inv := by
    rintro m Q rq exs hg y hy; change y ∈ support (pure (exs, exs)) at hy
    rw [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact ⟨hg, hg⟩
  onTr_inv := by
    rintro m Q msg rc ⟨ex, s⟩ hg ⟨res, ex', s'⟩ hy
    exact cellGameClampInv_transmitImpl P Dh encPt encT lam _ (cellDelta tL tStar) B m (qep + 1)
      (projGS s) (projGS s') Q msg none res hg (h.tr_base_mem (unpack_onSend_hook (unpack_runner_hook hy)))
  onCh_inv := by
    rintro m Q m₀ m₁ rc ⟨ex, s⟩ hg ⟨res, ex', s'⟩ hy
    rcases h.ch_base_mem (unpack_onSend_hook (unpack_runner_hook hy)) with ⟨rfl, hgs⟩ | hbase
    · rw [hgs]; exact ⟨hg.mono (Nat.le_succ m), fun _ hc => nomatch hc⟩
    · exact cellGameClampInv_transmitImpl P Dh encPt encT lam _ (cellDelta tL tStar) B m (qep + 1)
        (projGS s) (projGS s') Q (if (projMir s).b then m₁ else m₀) none res hg hbase
  onDl_inv := by
    rintro m Q c ⟨ex, s⟩ _ hg ⟨res, ex', s'⟩ hy
    obtain ⟨res₁, hbase, hacc⟩ := h.dl_base_mem (unpack_runner_hook hy)
    obtain ⟨hfg', hi⟩ := cellGameClampInv_deliverImpl P Dh encPt encT lam _ B m cfg
      (projGS s) (projGS s') Q c res₁ hg hbase
    exact ⟨hfg', fun t i pm hc => by obtain ⟨pm', h1⟩ := hacc t i pm hc; exact hi t i pm' h1⟩
  onIj_inv := by
    rintro m Q c ⟨ex, s⟩ _ hg ⟨res, ex', s'⟩ hy
    exact cellGameClampInv_injectImplCellT P Dh encPt encT lam _ B m (qep + 1) tL tStar cfg
      (projGS s) (projGS s') Q c res hg (h.ij_base_mem (unpack_runner_hook hy))
  onCr_inv := by
    rintro m Q ⟨ex, s⟩ hg ⟨res, ex', s'⟩ hy
    rcases h.cr_base_mem (unpack_runner_hook hy) with ⟨rfl, hgs⟩ | hbase
    · rw [hgs]; exact hg.mono (Nat.le_succ m)
    · exact cellGameClampInv_corrImplShiftedPaper B m (cellShift tL tStar) (projGS s) (projGS s') Q res hg hbase
  onProbe_inv := by
    rintro m Q c' ⟨ex, s⟩ hg ⟨ex', s'⟩ hy
    rcases h.probe_base_mem hy with hgs | ⟨c, res₁, hbase⟩
    · rw [hgs]; exact hg.mono (Nat.le_succ m)
    · exact cellGameClampInv_deliverForgeBaseImplCellT P Dh encPt encT lam _ B m (qep + 1) tL tStar cfg
        (projGS s) (projGS s') Q c c' res₁ hg hbase
  onDeliverPost_inv := by
    rintro m Q j? rr exs hg exs' hy; change exs' ∈ support (pure exs) at hy
    rw [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact hg

end RunnerTheorems

section RunnerHookBridge

variable {PQ PQC Pt St : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
  (impl : QueryImpl (DFSpec Pt ℓ) (StateT St ProbComp))
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

local macro "runner_simp" : tactic =>
  `(tactic| simp only [deliverForgeRunnerSemHook, packRunnerDF, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind])

private theorem runRunnerDF_semFwdAnswerHook (qep : ℕ)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : List (SimFig8C Pt)) (s₀ : St)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ)
    (c' : SimFig8C Pt) :
    packRunnerDF <$> (simulateQ impl (semFwdAnswerHook P Dh encPt encT lam
      (deliverForgeSemHook (PQC := PQC)) qep sC₀ ex₀ Q w isDel ci? Tpk pq' c')).run s₀ =
    semFwdAnswerHook P Dh encPt encT lam (deliverForgeRunnerSemHook impl)
      qep sC₀ (ex₀, s₀) Q w isDel ci? Tpk pq' c' := by
  unfold semFwdAnswerHook; dsimp only []; split_ifs <;> runner_simp

private theorem runRunnerDF_semFwdHook (qep B : ℕ)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : List (SimFig8C Pt)) (s₀ : St)
    (Q : Party) (w : Bytes) (isDel : Bool) (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ)
    (honestC : Option (SimFig8C Pt)) (c' : SimFig8C Pt) :
    packRunnerDF <$> (simulateQ impl (semFwdHook P Dh encPt encT lam
      (deliverForgeSemHook (PQC := PQC)) qep B sC₀ ex₀ Q w isDel ci? Tpk pq' honestC c')).run s₀ =
    semFwdHook P Dh encPt encT lam (deliverForgeRunnerSemHook impl)
      qep B sC₀ (ex₀, s₀) Q w isDel ci? Tpk pq' honestC c' := by
  unfold semFwdHook; rcases honestC with _ | c
  · exact runRunnerDF_semFwdAnswerHook impl P Dh encPt encT lam qep sC₀ ex₀ s₀ Q w isDel ci? Tpk pq' c'
  · dsimp only []; split_ifs
    · rcases evalCKClamp P Dh encPt encT lam B sC₀ Q w c c' with _ | r
      · runner_simp
      · unfold semResyncHook; rcases r with _ | ⟨t, i, _, m'⟩
        · rfl
        · runner_simp; refine bind_congr fun ⟨⟨res, ex₁⟩, s₁⟩ => ?_; rcases res with _ | (_ | ⟨_, _, _⟩) <;> rfl
    · exact runRunnerDF_semFwdAnswerHook impl P Dh encPt encT lam qep sC₀ ex₀ s₀ Q w isDel ci? Tpk pq' c'

theorem runRunnerDF_semRecvHook (decT : PublicKey → Option Pt) (qep B : ℕ)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : List (SimFig8C Pt)) (s₀ : St)
    (Q : Party) (w : Bytes) (isDel : Bool) :
    packRunnerDF <$> (simulateQ impl (semRecvHook P Dh encPt encT decT lam
      (deliverForgeSemHook (PQC := PQC)) qep B sC₀ ex₀ Q w isDel)).run s₀ =
    semRecvHook P Dh encPt encT decT lam (deliverForgeRunnerSemHook impl)
      qep B sC₀ (ex₀, s₀) Q w isDel := by
  unfold semRecvHook; dsimp only []
  cases href : (sC₀.base.stopped || sC₀.base.mir.win ||
      (isDel && (sC₀.base.mir.inTransit Q.other w).isNone) ||
      (!isDel && ((sC₀.base.mir.inTransit Q.other w).isSome || !(sC₀.base.mir.safeInj 3) ||
        !(ratchetKeyAdmissible P.codec decT encT w))))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC₀.base.pq Q) w with _ | ⟨pq', i, pk, T?, lct⟩
    · rfl
    · dsimp only []
      rcases hidx : (sC₀.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci <;>
        simp only [hidx]
      · split; · rfl
        split; · rfl
        split; · rfl
        rcases T? with _ | T; · rfl
        dsimp only []; split
        · generalize ({ sC₀ with base := _ } : LibsignalToModularSchemeSimState PQ Pt ℓ) = sA
          unfold semFwdEvictHook; split_ifs
          · runner_simp
          · exact runRunnerDF_semFwdAnswerHook impl P Dh encPt encT lam qep sA ex₀ s₀ Q w isDel none pk pq' _
        · exact runRunnerDF_semFwdHook impl P Dh encPt encT lam qep B _ ex₀ s₀ Q w isDel none pk pq' _ _
      · split; · rfl
        exact runRunnerDF_semFwdHook impl P Dh encPt encT lam qep B sC₀ ex₀ s₀ Q w isDel (some ci) pk pq' _ _
  · rfl

omit [Zero Pt] in
theorem runRunnerDF_semCorrHook
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : List (SimFig8C Pt)) (s₀ : St)
    (Q : Party) :
    packRunnerDF <$> (simulateQ impl (semCorrHook P Dh encT
      (deliverForgeSemHook (PQC := PQC)) sC₀ ex₀ Q)).run s₀ =
    semCorrHook P Dh encT (deliverForgeRunnerSemHook impl) sC₀ (ex₀, s₀) Q := by
  unfold semCorrHook; dsimp only []
  cases href : (sC₀.base.stopped || sC₀.base.mir.win || !sC₀.base.mir.corrAllowed Q ||
    inReceiveOnlyEpoch sC₀.base.mir Q || !noAliceCorrWhileAliceBelowEpoch10 sC₀.base.mir Q)
  · simp only [Bool.false_eq_true, ↓reduceIte]; runner_simp
    refine bind_congr fun ⟨⟨res, ex₁⟩, s₁⟩ => ?_; rcases res with _ | fig8st <;> rfl
  · rfl

end RunnerHookBridge

/-! ## Cell-game specialization -/

abbrev CellState (Pt : Type) (ℓ : ℕ) :=
  Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt) ×
    GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)

section CellSetup

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
  (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
  (qep : ℕ) (tL : Option ℕ) (tStar : ℕ)

@[expose] def cellImplDF : QueryImpl
    (unifSpec + specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt))
    (StateT (CellState Pt ℓ) ProbComp) := fun q s => do
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT (fun R => if R == Party.A then P.idA else P.idB)
    25000 lam
  let ((a, mir'), gs') ←
    (simulateQ (fullImplBaseDFCellTPaper fig (qep + 1) tL tStar sameHdrScheme (Config.auth tStar))
      ((simImplDF'Paper (2 + 1) (qep + 1) q).run s.1)).run s.2
  return (a, (mir', gs'))

theorem cellImplDF_run
    (q : (unifSpec +
      specDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)).Domain)
    (mir : Mirror (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt))
    (gs : GameState (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (SimFig8C Pt)) :
    (cellImplDF P Dh encPt encT lam qep tL tStar q).run (mir, gs) =
      (do
        let fig := lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
        let ((a, mir'), gs') ←
          (simulateQ
            (fullImplBaseDFCellTPaper fig (qep + 1) tL tStar sameHdrScheme (Config.auth tStar))
            ((simImplDF'Paper (2 + 1) (qep + 1) q).run mir)).run gs
        return (a, (mir', gs'))) := rfl

@[expose] def runCellDF {α : Type}
    (oa : AdversaryCompDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
      (SimFig8C Pt) α)
    (ms₀ : CellState Pt ℓ) : ProbComp (α × CellState Pt ℓ) :=
  (simulateQ (cellImplDF P Dh encPt encT lam qep tL tStar) oa).run ms₀

theorem cellImplDF_inl (n : unifSpec.Domain) (s : CellState Pt ℓ) :
    cellImplDF P Dh encPt encT lam qep tL tStar (.inl n) s =
      (query (spec := unifSpec) n >>= fun r => pure (r, s)) := by
  rcases s with ⟨mir, gs⟩; unfold cellImplDF simImplDF'Paper simCoinsDF fullImplBaseDFCellTPaper; simp

theorem cellImplDF_liftM_probComp {α : Type} (p : ProbComp α) (s₀ : CellState Pt ℓ) :
    (simulateQ (cellImplDF P Dh encPt encT lam qep tL tStar)
      (liftM p : AdversaryCompDF
        (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt) α)).run s₀ =
      (p >>= fun a => pure (a, s₀)) :=
  implDF_liftM_probComp _ (cellImplDF_inl P Dh encPt encT lam qep tL tStar) p s₀

theorem cellRunnerSpec :
    DFRunnerSpec (ℓ := ℓ) (St := CellState Pt ℓ) P Dh encPt encT lam qep tL tStar
      (Config.auth tStar) (cellImplDF P Dh encPt encT lam qep tL tStar) Prod.fst Prod.snd where
  inl_eq := cellImplDF_inl P Dh encPt encT lam qep tL tStar
  inr_mem q₀ s r s' hmem := by
    rcases s with ⟨mir, gs⟩; rcases s' with ⟨mir', gs'⟩
    rw [cellImplDF_run] at hmem
    simp only [simImplDF'Paper, QueryImpl.add_apply_inr, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨⟨⟨r', mir₁⟩, gs₁⟩, hmem, rfl, rfl, rfl⟩ := hmem; exact hmem

theorem runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF
    (oa : AdversaryDF (SimFig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (SimFig8C Pt)) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
    runBaseDFCellTPaper fig (qep + 1) tL tStar sameHdrScheme (Config.auth tStar) false
      (challSimDF'Paper (2 + 1) (qep + 1) oa) =
    (do
      let k ← ($ᵗ (RootKey × BitVec 256) : ProbComp (RootKey × BitVec 256))
      let b ← ($ᵗ Bool : ProbComp Bool)
      let (u, _, gs') ← runCellDF P Dh encPt encT lam qep tL tStar oa
        ({ st := fun _ => (), b := b }, initState fig k false)
      return (u, gs')) := by
  dsimp only [runBaseDFCellTPaper, challSimDF'Paper]; refine bind_congr fun k => ?_
  rw [simulateQ_bind]
  change (StateT.lift ($ᵗ Bool : ProbComp Bool) >>= fun b =>
    simulateQ _ ((simulateQ (simImplDF'Paper (2 + 1) (qep + 1)) oa).run'
      { st := fun _ => (), b := b })).run _ = _
  simp only [StateT.run_bind, stateT_lift_run, StateT.run'_eq, map_eq_bind_pure_comp,
    Function.comp_def, simulateQ_bind, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
  refine bind_congr fun b => ?_
  rw [simulateQ_nested_eq_runDF qep]; simp only [runCellDF, bind_assoc, pure_bind]; rfl

end CellSetup

/-- Sanitized-to-clamped oracle coupling in `runBaseDFCellTPaper` under `25000 * q ≤ T`,
`25001 * q + 25000 ≤ Kc`, and `25000 * q ≤ Bsk`. -/
theorem runBaseDFCellTPaper_challSimDF'Paper_simDeliverForgeClampSan_eq
    {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ) (tL : Option ℕ) (t : ℕ)
    (idOf : Party → IdentityKey)
    (hid : idOf = fun R => if R == Party.A then P.idA else P.idB)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes)
    (q : ℕ) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hT : 25000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    runBaseDFCellTPaper fig (qep + 1) tL t sameHdrScheme (Config.auth t) false
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A)) =
      runBaseDFCellTPaper fig (qep + 1) tL t sameHdrScheme (Config.auth t) false
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeClamp P Dh encPt encT decT lam qep B A)) := by
  subst hid; dsimp only
  have hClamp : simDeliverForgeClamp P Dh encPt encT decT lam qep B A =
      (do
        let pqrKey ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) : (DFComp Pt ℓ) (BitVec 256))
        let sC₀ := initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)
        (simulateQ (simDeliverForgeOracleDedup P Dh encPt encT decT lam qep B) A).run' (sC₀, [])) := by
    unfold simDeliverForgeClamp
    exact bind_congr fun _ =>
      (run'_simulateQ_simDeliverForgeOracleDedup_eq_public P Dh encPt encT decT lam qep B A _).symm
  rw [hClamp, runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF,
    runBaseDFCellTPaper_challSimDF'Paper_eq_runCellDF]
  refine bind_congr fun k => bind_congr fun b => ?_
  unfold simDeliverForgeClampSan
  simp only [runCellDF, simulateQ_bind, StateT.run_bind, cellImplDF_liftM_probComp,
    StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def, simulateQ_pure, StateT.run_pure,
    bind_assoc, pure_bind]
  refine bind_congr fun pqrKey => ?_
  rw [(cellRunnerSpec P Dh encPt encT lam qep tL t).simulateQ_simDeliverForgeOracleSan_eq
    decT B T Kc Bsk A q ((makesAtMostQueries_iff_isGameQuery A q).mp hq)
    (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey)) []
    ({ st := fun _ => (), b := b }, initState _ k false)
    hT hKc hBsk (sanInv_init P Dh encPt encT lam q k pqrKey false)]

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanGame

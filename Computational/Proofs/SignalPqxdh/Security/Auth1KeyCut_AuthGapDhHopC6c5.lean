/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c3 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyHybrid -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdSim -- proof-setup: allow-public-import
public import VCVio.EvalDist.Monad.Basic
public import VCVio.OracleComp.EvalDist.Measure
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC2
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC2b
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3b
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC4
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyShallowSims
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrapBase
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrap_AuthG0G3
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingB
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingE
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# One-Key `Auth` Cutoff/Latched Wrappers, Run Invariants, Step Couplings, and Bad-Event Bounds

Consolidates the one-key `Auth` cutoff/latched oracle wrappers (`pqxdhAuthAdvStageImpl1Key`,
`pqxdhAuthAdvLatchedStageImpl1Key`, `pqxdhAuthSendLatchedStageImpl1Key`,
`pqxdhAuthSendLatchedFrozenG3Impl1Key`), step-support and run-invariant preservation,
RO-cache commutation, unified non-RO/`.roQuery`/`.send*`/`.recv*` step couplings,
`AuthRecvOriginInv` preservation, and bad-event transfer bounds for the `G3 → G3.5` hop.
-/

public section

set_option autoImplicit false

open Classical
open SignalPqxdh SignalPqxdh.Security OracleSpec OracleComp MeasureTheory
open scoped ENNReal BigOperators
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## Cutoff, latched-`dh1`, and send-latched one-key oracle wrappers -/

/-- Stage-parameterized one-key `Auth` oracle wrapper recording `advRoLog` and `respRecs`. -/
@[expose] def pqxdhAuthAdvStageImpl1Key (stage : AuthHybridStage) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthAdvCutoffState S) ProbComp)
  | .roQuery secrets => StateT.mk (fun hst => do
    let (resp, h') ← (pqxdhAuthHybridKoskImpl1Key stage true true S P (.roQuery secrets)).run hst.hyb
    return (resp, { hst with hyb := h', advRoLog := secrets :: hst.advRoLog }))
  | .recvOPK k j o msg => StateT.mk (fun hst => do
    let (resp, h') ← (pqxdhAuthHybridKoskImpl1Key stage true true S P (.recvOPK k j o msg)).run hst.hyb
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then rRec :: hst.respRecs else hst.respRecs
    return (resp, { hst with hyb := h', respRecs := respRecs' }))
  | .recvNoOPK k j l msg => StateT.mk (fun hst => do
    let (resp, h') ← (pqxdhAuthHybridKoskImpl1Key stage true true S P (.recvNoOPK k j l msg)).run hst.hyb
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    let respRecs' :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then rRec :: hst.respRecs else hst.respRecs
    return (resp, { hst with hyb := h', respRecs := respRecs' }))
  | q => StateT.mk (fun hst => do
    let (resp, h') ← (pqxdhAuthHybridKoskImpl1Key stage true true S P q).run hst.hyb
    return (resp, { hst with hyb := h' }))

/-- Stage-parameterized one-key `Auth` oracle wrapper updating `latchedDh1` at `.corruptIK`. -/
@[expose] def pqxdhAuthAdvLatchedStageImpl1Key (stage : AuthHybridStage) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthAdvLatchedState S) ProbComp)
  | .corruptIK u => StateT.mk (fun s => do
    let latched' :=
      latchDh1ForPrincipal S P u.val s.adv.hyb.base s.adv.advRoLog s.adv.respRecs s.latchedDh1
    let (resp, adv') ← (pqxdhAuthAdvStageImpl1Key stage S P (.corruptIK u)).run s.adv
    return (resp, { adv := adv', latchedDh1 := latched' }))
  | q => StateT.mk (fun s => do
    let (resp, adv') ← (pqxdhAuthAdvStageImpl1Key stage S P q).run s.adv
    return (resp, { s with adv := adv' }))

/-- One-key `Auth` stage wrapper latching responder-EK collisions on `.sendOPK`/`.sendNoOPK`. -/
@[expose] def pqxdhAuthSendLatchedStageImpl1Key (stage : AuthHybridStage) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthSendLatchedState S) ProbComp)
  | .sendOPK u i bundle m0 m1 => StateT.mk (fun s =>
    ((pqxdhAuthAdvLatchedStageImpl1Key stage S P (.sendOPK u i bundle m0 m1)).run
      s.toAuthAdvLatchedState) >>= fun p => pure (wrapSendLatched P s p))
  | .sendNoOPK u i bundle m0 m1 => StateT.mk (fun s =>
    ((pqxdhAuthAdvLatchedStageImpl1Key stage S P (.sendNoOPK u i bundle m0 m1)).run
      s.toAuthAdvLatchedState) >>= fun p => pure (wrapSendLatched P s p))
  | q => StateT.mk (fun s =>
    ((pqxdhAuthAdvLatchedStageImpl1Key stage S P q).run s.toAuthAdvLatchedState) >>=
      fun p => pure (p.1, { s with toAuthAdvLatchedState := p.2 }))

/-- One-key `Auth` send-latched simulation runner. -/
@[expose] def runAuthSendLatchedSim1Key (stage : AuthHybridStage) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ProbComp (Bool × Bool × AuthSendLatchedState S) := do
  let secb ← $ᵗ Bool
  let initSt := AuthSendLatchedState.empty S secb
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (AuthSendLatchedState S) ProbComp) + pqxdhAuthSendLatchedStageImpl1Key stage S P
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalSt)

/-- One-key `.g3` `AuthSendLatchedState` oracle frozen once `hasWonAuth` holds. -/
@[expose] def pqxdhAuthSendLatchedFrozenG3Impl1Key (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthSendLatchedState S) ProbComp) :=
  freezeImpl (fun s : AuthSendLatchedState S => s.hyb.base.hasWonAuth)
    (fun _ => .noneResp) (pqxdhAuthSendLatchedStageImpl1Key .g3 S P)

theorem map_hyb_pqxdhAuthAdvStageImpl1Key (stage : AuthHybridStage) (S : Setup) (P : Primitives)
    (q : AuthQuery S) (hst : AuthAdvCutoffState S) :
    Prod.map id AuthAdvCutoffState.hyb <$> ((pqxdhAuthAdvStageImpl1Key stage S P q).run hst) =
      (pqxdhAuthHybridKoskImpl1Key stage true true S P q).run hst.hyb := by
  cases q <;> simp [pqxdhAuthAdvStageImpl1Key, StateT.run_mk, Prod.map]

theorem simulateQ_map_hyb_fullAuthAdvStageImpl1Key (stage : AuthHybridStage) (S : Setup)
    (P : Primitives) {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
    (hst : AuthAdvCutoffState S) :
    let fullAdv := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthAdvCutoffState S) ProbComp) + pqxdhAuthAdvStageImpl1Key stage S P
    let fullHyb := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthHybridState S) ProbComp) + pqxdhAuthHybridKoskImpl1Key stage true true S P
    Prod.map id AuthAdvCutoffState.hyb <$> ((simulateQ fullAdv oa).run hst) =
      (simulateQ fullHyb oa).run hst.hyb :=
  _root_.Proofs.SignalPqxdh.Security.map_proj_simulateQ AuthAdvCutoffState.hyb _ _
    (fun q s => by
      cases q with
      | inl _ => simp [QueryImpl.liftTarget, StateT.run_monadLift, Prod.map]
      | inr gq => exact map_hyb_pqxdhAuthAdvStageImpl1Key stage S P gq s) oa hst

theorem map_adv_pqxdhAuthAdvLatchedStageImpl1Key (stage : AuthHybridStage) (S : Setup)
    (P : Primitives) (q : AuthQuery S) (s : AuthAdvLatchedState S) :
    Prod.map id AuthAdvLatchedState.adv <$>
        ((pqxdhAuthAdvLatchedStageImpl1Key stage S P q).run s) =
      (pqxdhAuthAdvStageImpl1Key stage S P q).run s.adv := by
  cases q <;> simp [pqxdhAuthAdvLatchedStageImpl1Key, StateT.run_mk, Prod.map]

theorem simulateQ_map_adv_fullAuthAdvLatchedStageImpl1Key (stage : AuthHybridStage) (S : Setup)
    (P : Primitives) {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
    (s : AuthAdvLatchedState S) :
    let fullLatched := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthAdvLatchedState S) ProbComp) + pqxdhAuthAdvLatchedStageImpl1Key stage S P
    let fullAdv := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthAdvCutoffState S) ProbComp) + pqxdhAuthAdvStageImpl1Key stage S P
    Prod.map id AuthAdvLatchedState.adv <$> ((simulateQ fullLatched oa).run s) =
      (simulateQ fullAdv oa).run s.adv :=
  _root_.Proofs.SignalPqxdh.Security.map_proj_simulateQ AuthAdvLatchedState.adv _ _
    (fun q st => by
      cases q with
      | inl _ => simp [QueryImpl.liftTarget, StateT.run_monadLift, Prod.map]
      | inr gq => exact map_adv_pqxdhAuthAdvLatchedStageImpl1Key stage S P gq st) oa s

private theorem map_toAuthAdvLatchedState_pqxdhAuthSendLatchedStageImpl1Key
    (stage : AuthHybridStage) (S : Setup) (P : Primitives)
    (q : AuthQuery S) (s : AuthSendLatchedState S) :
    Prod.map id AuthSendLatchedState.toAuthAdvLatchedState <$>
        ((pqxdhAuthSendLatchedStageImpl1Key stage S P q).run s) =
      (pqxdhAuthAdvLatchedStageImpl1Key stage S P q).run s.toAuthAdvLatchedState := by
  cases q <;> simp [pqxdhAuthSendLatchedStageImpl1Key, wrapSendLatched, StateT.run_mk, Prod.map]

theorem simulateQ_map_toAuthAdvLatchedState_fullAuthSendLatchedStageImpl1Key
    (stage : AuthHybridStage) (S : Setup) (P : Primitives)
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (s : AuthSendLatchedState S) :
    let fullSend := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthSendLatchedState S) ProbComp) + pqxdhAuthSendLatchedStageImpl1Key stage S P
    let fullAdv := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthAdvLatchedState S) ProbComp) + pqxdhAuthAdvLatchedStageImpl1Key stage S P
    Prod.map id AuthSendLatchedState.toAuthAdvLatchedState <$> ((simulateQ fullSend oa).run s) =
      (simulateQ fullAdv oa).run s.toAuthAdvLatchedState :=
  _root_.Proofs.SignalPqxdh.Security.map_proj_simulateQ AuthSendLatchedState.toAuthAdvLatchedState
    _ _ (fun q st => by
      cases q with
      | inl _ => simp [QueryImpl.liftTarget, StateT.run_monadLift, Prod.map]
      | inr gq => exact map_toAuthAdvLatchedState_pqxdhAuthSendLatchedStageImpl1Key stage S P gq st)
    oa s

theorem authKoskExpAtStage_eq_sendLatchedStage1Key (stage : AuthHybridStage) (S : Setup)
    (P : Primitives) (A : AuthAdversary S) :
    authKoskExpAtStage1Key stage S P A = (do
      let secb ← $ᵗ Bool
      let initSt := AuthSendLatchedState.empty S secb
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthSendLatchedState S) ProbComp) + pqxdhAuthSendLatchedStageImpl1Key stage S P
      let (b', finalSt) ← (simulateQ impl A.run).run initSt
      finalizeAuthKosk S P secb b' finalSt.hyb) := by
  unfold authKoskExpAtStage1Key; congr 1; funext secb
  have h1 := simulateQ_map_hyb_fullAuthAdvStageImpl1Key stage S P A.run
    (AuthAdvCutoffState.empty S secb)
  have h2 := simulateQ_map_adv_fullAuthAdvLatchedStageImpl1Key stage S P A.run
    (AuthAdvLatchedState.empty S secb)
  have h3 := simulateQ_map_toAuthAdvLatchedState_fullAuthSendLatchedStageImpl1Key stage S P A.run
    (AuthSendLatchedState.empty S secb)
  dsimp only [AuthAdvCutoffState.hyb_empty, AuthAdvLatchedState.adv_empty,
    AuthSendLatchedState.toAuthAdvLatchedState_empty] at h1 h2 h3
  dsimp only; rw [← h1, ← h2, ← h3, bind_map_left, bind_map_left, bind_map_left]; rfl

theorem authFixedAdvG3_sub_G3_5_le_two_mul_abs_sub1Key
    (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    |authFixedAdvG3_1Key S P A - authFixedAdvG3_5_1Key S P A| ≤
      2 * |(𝒟[authKoskExpAtStage1Key .g3_5 S P A] {true}).toReal -
           (𝒟[authKoskExpAtStage1Key .g3 S P A] {true}).toReal| := by
  have hG3 : authFixedAdvG3_1Key S P A = (𝒟[authKoskExpAtStage1Key .g3 S P A].boolBias).toReal := by
    change (𝒟[authFixedExpAtStage1Key .g3 S P A].boolBias).toReal = _
    rw [authFixedExpAtStage_eq_authKoskExpAtStage1Key .g3 S P A rfl]
  have hG35 : authFixedAdvG3_5_1Key S P A =
      (𝒟[authKoskExpAtStage1Key .g3_5 S P A].boolBias).toReal := by
    change (𝒟[authFixedExpAtStage1Key .g3_5 S P A].boolBias).toReal = _
    rw [authFixedExpAtStage_eq_authKoskExpAtStage1Key .g3_5 S P A rfl]
  rw [hG3, hG35, abs_sub_comm (𝒟[authKoskExpAtStage1Key .g3_5 S P A] {true}).toReal]
  exact abs_sub_boolBias_toReal_le_two_mul_abs_sub
    (authKoskExpAtStage1Key .g3 S P A) (authKoskExpAtStage1Key .g3_5 S P A)

private theorem mem_support_adv_of_mem_support_advLatched1Key
    {S : Setup} (stage : AuthHybridStage) (P : Primitives)
    (q : AuthQuery S) (s : AuthAdvLatchedState S) (y : AuthResponse × AuthAdvLatchedState S)
    (hy : y ∈ support ((pqxdhAuthAdvLatchedStageImpl1Key stage S P q).run s)) :
    (y.1, y.2.adv) ∈ support ((pqxdhAuthAdvStageImpl1Key stage S P q).run s.adv) := by
  rw [← map_adv_pqxdhAuthAdvLatchedStageImpl1Key stage S P q s, support_map]; exact ⟨y, hy, rfl⟩

theorem mem_support_hyb_of_mem_support_advLatched1Key
    {S : Setup} (stage : AuthHybridStage) (P : Primitives)
    (q : AuthQuery S) (s : AuthAdvLatchedState S) {y : AuthResponse × AuthAdvLatchedState S}
    (hy : y ∈ support ((pqxdhAuthAdvLatchedStageImpl1Key stage S P q).run s)) :
    (y.1, y.2.hyb) ∈ support ((pqxdhAuthHybridKoskImpl1Key stage true true S P q).run s.hyb) := by
  have hyAdv := mem_support_adv_of_mem_support_advLatched1Key stage P q s y hy
  unfold AuthAdvLatchedState.hyb
  rw [← map_hyb_pqxdhAuthAdvStageImpl1Key stage S P q s.adv, support_map]
  exact ⟨(y.1, y.2.adv), hyAdv, rfl⟩

theorem mem_support_toAuthAdvLatchedState_of_mem_support_pqxdhAuthSendLatchedStageImpl1Key
    {S : Setup} (stage : AuthHybridStage) (P : Primitives)
    (q : AuthQuery S) (s : AuthSendLatchedState S) (y : AuthResponse × AuthSendLatchedState S)
    (hy : y ∈ support ((pqxdhAuthSendLatchedStageImpl1Key stage S P q).run s)) :
    (y.1, y.2.toAuthAdvLatchedState) ∈
      support ((pqxdhAuthAdvLatchedStageImpl1Key stage S P q).run s.toAuthAdvLatchedState) := by
  rw [← map_toAuthAdvLatchedState_pqxdhAuthSendLatchedStageImpl1Key stage S P q s, support_map]
  exact ⟨y, hy, rfl⟩

private theorem advLatched_list_steps1Key {S : Setup} (stage : AuthHybridStage) (P : Primitives)
    (q : AuthQuery S) (s : AuthAdvLatchedState S) (y : AuthResponse × AuthAdvLatchedState S)
    (hy : y ∈ support ((pqxdhAuthAdvLatchedStageImpl1Key stage S P q).run s)) :
    s.adv.advRoLog.Sublist y.2.adv.advRoLog ∧
    y.2.adv.advRoLog.length = s.adv.advRoLog.length + authRoStepInc q ∧
    s.adv.respRecs.Sublist y.2.adv.respRecs ∧
    y.2.adv.respRecs.length = s.adv.respRecs.length + authRecvStepInc q := by
  have hyAdv := mem_support_adv_of_mem_support_advLatched1Key stage P q s y hy
  cases q <;> (
    unfold pqxdhAuthAdvStageImpl1Key at hyAdv
    simp only [StateT.run_mk, MonadAttach.mem_support_bind, support_pure,
      Set.mem_singleton_iff] at hyAdv
    rcases hyAdv with ⟨⟨_, _⟩, _, hEq⟩
    rw [(Prod.mk.inj hEq).2]
    refine ⟨by simp, by simp [authRoStepInc], by (try split_ifs) <;> simp,
      by simp only [authRecvStepInc]; (try split_ifs) <;> simp⟩)

/-! ## Unified step characterizations and run-invariant preservation -/

private def isAuthNonSendRecvQuery {S : Setup} : AuthQuery S → Bool
  | .sendOPK _ _ _ _ _ | .sendNoOPK _ _ _ _ _ | .recvOPK _ _ _ _ | .recvNoOPK _ _ _ _ => false
  | _ => true

private inductive RecvStep {S : Setup} (P : Primitives) (hst : AuthHybridState S) :
    AuthHybridState S → Prop
  | refl : RecvStep P hst hst
  | decOnly (rRec : _root_.SignalPqxdh.Security.RecvKemRecord)
      (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × Bytes × Bytes)) :
      RecvStep P hst
        { hst with
          base := { hst.base with roCache := rc, rootRoCache := rrc },
          recvKemRecs := rRec :: hst.recvKemRecs }
  | opkDone (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
      (rRec : _root_.SignalPqxdh.Security.RecvKemRecord) (won' : Bool)
      (usedTriples' : List (Nat × KeyId × KeyId × Bytes))
      (sentOPK' : List SentOPKEvent) (recvdOPK' : List RecvdOPKEvent)
      (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × Bytes × Bytes))
      (hSent : sentOPK' = hst.base.sentOPKEvents ∨
        ∃ ev, sentOPK' = (consumeMatchingSentOPK P ev hst.base.sentOPKEvents).2) :
      RecvStep P hst
        { hst with
          base := { hst.base with
            hasWonAuth := won',
            opkEntries := hst.base.opkEntries.map (fun (idx, e) =>
              if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
            usedRecvOPK := (k.val, j.val, o.val) :: hst.base.usedRecvOPK,
            seenKyberBaseKeys := usedTriples',
            sentOPKEvents := sentOPK', recvdOPKEvents := recvdOPK',
            roCache := rc, rootRoCache := rrc },
          recvKemRecs := rRec :: hst.recvKemRecs }
  | noOpkDone (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
      (rRec : _root_.SignalPqxdh.Security.RecvKemRecord) (won' : Bool)
      (usedTriples' : List (Nat × KeyId × KeyId × Bytes))
      (sentNoOPK' : List SentNoOPKEvent) (recvdNoOPK' : List RecvdNoOPKEvent)
      (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × Bytes × Bytes))
      (hSent : sentNoOPK' = hst.base.sentNoOPKEvents ∨
        ∃ ev, sentNoOPK' = (consumeMatchingSentNoOPK P ev hst.base.sentNoOPKEvents).2) :
      RecvStep P hst
        { hst with
          base := { hst.base with
            hasWonAuth := won',
            usedRecvNoOPK := (k.val, j.val, l.val) :: hst.base.usedRecvNoOPK,
            seenKyberBaseKeys := usedTriples',
            sentNoOPKEvents := sentNoOPK', recvdNoOPKEvents := recvdNoOPK',
            roCache := rc, rootRoCache := rrc },
          recvKemRecs := rRec :: hst.recvKemRecs }

private inductive NonSendRecvStep {S : Setup} (P : Primitives) (q : AuthQuery S)
    (hst : AuthHybridState S) : AuthHybridState S → Prop
  | refl : NonSendRecvStep P q hst hst
  | initPrin (u : Fin S.N_id) (sec0 : Bytes) (hq : q = .initPrin u)
      (hFresh : hst.base.principals.any (fun (idx, _) => idx == u.val) = false)
      (hLen : sec0.length = 32) :
      NonSendRecvStep P q hst
        { hst with
          base := { hst.base with
            principals := (u.val,
              { secIKA0 := sec0, ikAPk := P.x25519Base sec0,
                secIKAsign := sec0, ikSignPk := P.x25519Base sec0, corrupted := false }) ::
              hst.base.principals } }
  | corruptIK (u : Fin S.N_id) (hq : q = .corruptIK u) :
      NonSendRecvStep P q hst
        { hst with
          base := { hst.base with
            principals := hst.base.principals.map (fun (idx, e) =>
              if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) } }
  | genSPK (u : Fin S.N_id) (j : Fin S.N_recv) (uEntry : PrincipalEntry)
      (spkSk spkSig pqPk pqSk pqSig : Bytes) (hq : q = .genSPK u j)
      (hFresh : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false)
      (huMem : (u.val, uEntry) ∈ hst.base.principals) (hLen : spkSk.length = 32)
      (hKem : ∃ kpCoins, (P.kemKeyGen kpCoins).1 = pqPk ∧ (P.kemKeyGen kpCoins).2 = pqSk) :
      NonSendRecvStep P q hst
        { hst with
          base := { hst.base with
            spkBundles := ((u.val, j.val),
              { spkSk := spkSk, spkPk := P.x25519Base spkSk,
                spkSig := spkSig, pqspkSk := pqSk, pqspkPk := pqPk, pqspkSig := pqSig }) ::
              hst.base.spkBundles } }
  | genOPK (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (opkSk : Bytes)
      (hq : q = .genOPK u j o)
      (hFresh : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = false)
      (hLen : opkSk.length = 32) :
      NonSendRecvStep P q hst
        { hst with
          base := { hst.base with
            opkEntries := ((u.val, j.val, o.val),
              { opkSk := opkSk, opkPk := P.x25519Base opkSk, consumed := false }) ::
              hst.base.opkEntries } }
  | registerKey (sk : Bytes) (hq : q = .registerKey sk) (hLen : sk.length = 32) :
      NonSendRecvStep P q hst
        { hst with base := { hst.base with advKeys := (sk, P.x25519Base sk) :: hst.base.advKeys } }
  | roQuery (secrets : Bytes) (rc : List (Bytes × DRKey)) (hq : q = .roQuery secrets) :
      NonSendRecvStep P q hst { hst with base := { hst.base with roCache := rc } }
  | roRootQuery (rk dh : Bytes) (rrc : List ((Bytes × Bytes) × Bytes × Bytes))
      (hq : q = .roRootQuery rk dh) :
      NonSendRecvStep P q hst { hst with base := { hst.base with rootRoCache := rrc } }

private theorem mem_support_if_noneResp {S : Setup} {Q : AuthHybridState S → Prop}
    (c : Prop) [Decidable c] (m : StateT (AuthHybridState S) ProbComp AuthResponse)
    (hst : AuthHybridState S) (hRefl : Q hst) {y : AuthResponse × AuthHybridState S}
    (h : y ∈ support (m.run hst) → Q y.2)
    (hy : y ∈ support ((if c then pure AuthResponse.noneResp else m).run hst)) : Q y.2 := by
  split_ifs at hy
  · rw [StateT.run_pure, mem_support_pure_iff] at hy; rcases hy with ⟨_, rfl⟩; exact hRefl
  · exact h hy

private theorem mem_support_send_step1Key {S : Setup} {Q : AuthHybridState S → Prop}
    (stage : AuthHybridStage) (useRo checkAuth : Bool) (P : Primitives)
    (u : Fin S.N_id) (sid : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (hst : AuthHybridState S) (hRefl : Q hst)
    {y : AuthResponse × AuthHybridState S}
    (hSend : y ∈ support ((runAuthHybridSendKosk stage useRo S P
        (match sid with | .inl i => .sendOPK u i | .inr i => .sendNoOPK u i)
        u bundle m0 m1).run hst) → Q y.2)
    (hy : y ∈ support ((pqxdhAuthHybridKoskImpl1Key stage useRo checkAuth S P
        (match sid with | .inl i => .sendOPK u i bundle m0 m1 | .inr i => .sendNoOPK u i bundle m0 m1)).run hst)) :
    Q y.2 := by
  cases sid <;> (
    unfold pqxdhAuthHybridKoskImpl1Key at hy
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hy
    exact mem_support_if_noneResp _ _ hst hRefl
      (fun hy => mem_support_if_noneResp _ _ hst hRefl hSend hy) hy)

private theorem mem_support_recv_step1Key {S : Setup} (stage : AuthHybridStage)
    (useRo checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S) (msg : PreKeyMsg)
    (hst : AuthHybridState S) {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((pqxdhAuthHybridKoskImpl1Key stage useRo checkAuth S P
      (arm.toQuery k j msg)).run hst)) : RecvStep P hst y.2 := by
  have hPure : y ∈ support ((pure AuthResponse.noneResp : StateT (AuthHybridState S) ProbComp AuthResponse).run hst) →
      RecvStep P hst y.2 := fun h => by
    rw [StateT.run_pure, mem_support_pure_iff] at h; rcases h with ⟨_, rfl⟩; exact .refl
  rcases arm with o | l
  all_goals
    unfold AuthRecvArm.toQuery pqxdhAuthHybridKoskImpl1Key at hy
    rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
    refine mem_support_if_noneResp _ _ hst .refl (fun hy => mem_support_if_noneResp _ _ hst .refl (fun hy =>
      mem_support_if_noneResp _ _ hst .refl (fun hy => mem_support_if_noneResp _ _ hst .refl (fun hy => ?_) hy) hy) hy) hy
    rcases hFk : hst.base.principals.find? (fun (idx, _) => idx == k.val) with _ | ⟨_, kEntry⟩
    · rw [hFk] at hy; exact hPure hy
    rw [hFk] at hy; dsimp only at hy
    rcases hFb : hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨_, bEntry⟩
    · rw [hFb] at hy; exact hPure hy
    rw [hFb] at hy; dsimp only at hy
  on_goal 1 =>
    rcases hFo : hst.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with _ | ⟨_, oEntry⟩
    · rw [hFo] at hy; exact hPure hy
    rw [hFo] at hy; dsimp only at hy
    refine mem_support_if_noneResp _ _ hst .refl (fun hy => mem_support_if_noneResp _ _ hst .refl (fun hy => ?_) hy) hy
  on_goal 2 =>
    refine mem_support_if_noneResp _ _ hst .refl (fun hy => ?_) hy
  all_goals
    cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
    | none => rw [hDec] at hy; exact hPure hy
    | some ss =>
      rw [hDec] at hy; dsimp only at hy
      simp only [StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self,
        pure_bind, bind_assoc, MonadAttach.mem_support_bind] at hy
      rcases hy with ⟨⟨res?, rc, rrc⟩, _, hy⟩; dsimp only at hy
      cases res? with
      | none => rw [StateT.run_pure, mem_support_pure_iff] at hy; rcases hy with ⟨_, rfl⟩; exact .decOnly _ rc rrc
      | some out =>
        rcases out with ⟨_, _, _, _⟩; dsimp only at hy
        rcases hFS : findHonestPrincipal P hst.base.principals msg.hdr.ikAPk with _ | ⟨_, _⟩
        · rw [hFS] at hy; simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hy; rcases hy with ⟨_, rfl⟩
          first | exact .opkDone k j _ _ _ _ _ _ rc rrc (.inl rfl)
                | exact .noOpkDone k j _ _ _ _ _ _ rc rrc (.inl rfl)
        · rw [hFS] at hy; dsimp only at hy
          split_ifs at hy <;> (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
            mem_support_pure_iff] at hy; rcases hy with ⟨_, rfl⟩)
          · first | exact .opkDone k j _ _ _ _ _ _ rc rrc (.inr ⟨_, rfl⟩)
                  | exact .noOpkDone k j _ _ _ _ _ _ rc rrc (.inr ⟨_, rfl⟩)
          · first | exact .opkDone k j _ _ _ _ _ _ rc rrc (.inl rfl)
                  | exact .noOpkDone k j _ _ _ _ _ _ rc rrc (.inl rfl)

private theorem mem_support_nonSendRecv_step1Key {S : Setup} (stage : AuthHybridStage)
    (useRo checkAuth : Bool) (P : Primitives) (q : AuthQuery S) (hst : AuthHybridState S)
    (hQ : isAuthNonSendRecvQuery q = true) {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((pqxdhAuthHybridKoskImpl1Key stage useRo checkAuth S P q).run hst)) :
    NonSendRecvStep P q hst y.2 := by
  unfold pqxdhAuthHybridKoskImpl1Key at hy
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hy; dsimp only at hy
  refine mem_support_if_noneResp _ _ hst .refl (fun hy' => ?_) hy
  have hBase : ∃ p ∈ support ((pqxdhAuthImpl1KeyG useRo true S P q).run hst.base),
      y.2 = { hst with base := p.2 } := by
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => nomatch hQ
    | _ =>
      simp only [liftAuthBase, StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff] at hy'
      rcases hy' with ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
  clear hy hy'
  rcases hBase with ⟨p, hp, hEqY⟩; rw [hEqY]
  have hPure : ∀ r, p ∈ support ((pure r : StateT (AuthState S) ProbComp AuthResponse).run hst.base) →
      NonSendRecvStep P q hst { hst with base := p.2 } := fun _ h => by
    rw [StateT.run_pure, mem_support_pure_iff] at h; rcases h with ⟨_, rfl⟩; exact .refl
  cases q
  all_goals try (cases hQ; done)
  all_goals (unfold pqxdhAuthImpl1KeyG at hp; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hp)
  case initPrin u =>
    cases hFresh : hst.base.principals.any (fun (idx, _) => idx == u.val) with
    | true => simp only [hFresh, ↓reduceIte] at hp; exact hPure _ hp
    | false =>
      simp only [hFresh, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨sec0, hSec0, rfl⟩
      exact .initPrin u sec0 rfl hFresh (length_of_mem_support_sampleScalar32 hSec0)
  case corruptIK u =>
    cases hF : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => rw [hF] at hp; exact hPure _ hp
    | some ue =>
      rcases ue with ⟨_, _⟩; rw [hF] at hp
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hp
      rcases hp with ⟨_, rfl⟩; exact .corruptIK u rfl
  case genSPK u j =>
    cases hFresh : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) with
    | true => simp only [hFresh, ↓reduceIte] at hp; exact hPure _ hp
    | false =>
      simp only [hFresh, Bool.false_eq_true, ↓reduceIte] at hp
      cases hF : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => rw [hF] at hp; exact hPure _ hp
      | some ue =>
        rcases ue with ⟨u0, uEntry⟩; rw [hF] at hp
        have huMem := List.mem_of_find?_eq_some hF
        cases beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hF)
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure,
          Set.mem_singleton_iff] at hp
        rcases hp with ⟨spkSk, hSpk, _, _, ⟨pqPk, pqSk⟩, hPq, _, _, rfl⟩
        have hKem : ∃ kpCoins, (P.kemKeyGen kpCoins).1 = pqPk ∧ (P.kemKeyGen kpCoins).2 = pqSk := by
          unfold sampleKemKeyGen at hPq
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hPq
          rcases hPq with ⟨seed, _, hEq⟩
          exact ⟨seed, congrArg Prod.fst hEq.symm, congrArg Prod.snd hEq.symm⟩
        exact .genSPK u j uEntry spkSk _ pqPk pqSk _ rfl hFresh huMem
          (length_of_mem_support_sampleScalar32 hSpk) hKem
  case genOPK u j o =>
    cases hFresh : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) with
    | true => simp only [hFresh, ↓reduceIte] at hp; exact hPure _ hp
    | false =>
      simp only [hFresh, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
      rcases hp with ⟨opkSk, hOpk, rfl⟩
      exact .genOPK u j o opkSk rfl hFresh (length_of_mem_support_sampleScalar32 hOpk)
  case roQuery secrets =>
    split_ifs at hp
    · exact hPure _ hp
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hp
      rcases hp with ⟨⟨_, rc⟩, _, rfl⟩; exact .roQuery secrets rc rfl
  case roRootQuery rk dh =>
    split_ifs at hp
    · exact hPure _ hp
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hp
      rcases hp with ⟨⟨_, rrc⟩, _, rfl⟩; exact .roRootQuery rk dh rrc rfl
  case revealDhSecrets => split_ifs at hp <;> exact hPure _ hp
  case registerKey sk =>
    cases hReg : registerAdvKey P hst.base.advKeys sk with
    | none => rw [hReg] at hp; exact hPure _ hp
    | some pa =>
      rcases pa with ⟨pk, advKeys'⟩; rw [hReg] at hp
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
        mem_support_pure_iff] at hp
      rcases hp with ⟨_, rfl⟩; unfold registerAdvKey at hReg
      cases hLenNe : (sk.length != 32) with
      | true => rw [hLenNe] at hReg; nomatch hReg
      | false =>
        rw [hLenNe] at hReg; simp only [Bool.false_eq_true, ↓reduceIte] at hReg
        injection hReg with hPair; injection hPair with hPk hAdv'; subst hPk hAdv'
        exact .registerKey sk rfl (by revert hLenNe; simp)

private theorem list_map_ite_congr {κ α β : Type} [BEq κ] (target : κ) (g : α → α) (f : κ × α → β)
    (hf : ∀ idx e, f (idx, g e) = f (idx, e)) (xs : List (κ × α)) :
    (xs.map (fun (idx, e) => if idx == target then (idx, g e) else (idx, e))).map f = xs.map f := by
  rw [List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp_apply]
  split_ifs
  · exact hf idx e
  · rfl

private theorem authHybridExtends_of_traceSub {S : Setup} (P : Primitives)
    {h1 h2 : AuthHybridState S} (h : AuthHybridTraceSub h1 h2) : AuthHybridExtends P h1 h2 :=
  ⟨by simpa [List.map_map, Function.comp_def] using h.base_sub.prin_keys_sub.map (fun (_, _, pk) => P.pow8 pk),
   h.base_sub.spkBundles_sub.map _,
   by simpa [List.map_map, Function.comp_def] using h.base_sub.opk_keys_sub.map (fun (_, _, pk) => P.pow8 pk),
   h.base_sub.spkBundles_sub.map _, h.base_sub.sessions_sub, h.initRecs_sub, h.recvRecs_sub⟩

private theorem authHybridTraceSub_pqxdhAuthHybridKoskImpl1Key {S : Setup} (stage : AuthHybridStage)
    (useRo checkAuth : Bool) (P : Primitives) (q : AuthQuery S) (hst : AuthHybridState S)
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((pqxdhAuthHybridKoskImpl1Key stage useRo checkAuth S P q).run hst)) :
    AuthHybridTraceSub hst y.2 := by
  rcases y with ⟨r, hst'⟩; dsimp only at *
  cases q with
  | sendOPK u i bundle m0 m1 =>
    exact mem_support_send_step1Key stage useRo checkAuth P u (.inl i) bundle m0 m1 hst
      (.refl hst) (authHybridTraceSub_runAuthHybridSendKosk stage useRo P (.sendOPK u i) u bundle m0 m1 hst) hy
  | sendNoOPK u i bundle m0 m1 =>
    exact mem_support_send_step1Key stage useRo checkAuth P u (.inr i) bundle m0 m1 hst
      (.refl hst) (authHybridTraceSub_runAuthHybridSendKosk stage useRo P (.sendNoOPK u i) u bundle m0 m1 hst) hy
  | recvOPK k j o msg | recvNoOPK k j o msg =>
    have hR : RecvStep P hst hst' := by
      first | exact mem_support_recv_step1Key stage useRo checkAuth P k j (.inl o) msg hst hy
            | exact mem_support_recv_step1Key stage useRo checkAuth P k j (.inr o) msg hst hy
    cases hR with
    | refl => exact .refl _
    | decOnly _ _ _ | noOpkDone _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, List.sublist_cons_self _ _, .refl _⟩
    | opkDone k' j' o' _ _ _ _ _ _ _ _ =>
      refine ⟨⟨.refl _, .refl _, ?_, .refl _, .refl _⟩, .refl _, List.sublist_cons_self _ _, .refl _⟩
      dsimp only
      rw [list_map_ite_congr (k'.val, j'.val, o'.val) (fun (e : OpkEntry) => { e with consumed := true }) _ (fun _ _ => rfl)]
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    cases mem_support_nonSendRecv_step1Key stage useRo checkAuth P _ hst rfl hy with
    | refl => exact .refl _
    | roQuery _ _ _ | roRootQuery _ _ _ _ =>
      exact ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩
    | initPrin _ _ _ _ _ =>
      exact ⟨⟨List.sublist_cons_self _ _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩
    | corruptIK u _ =>
      refine ⟨⟨?_, .refl _, .refl _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩
      dsimp only
      rw [list_map_ite_congr u.val (fun (e : PrincipalEntry) => { e with corrupted := true }) _ (fun _ _ => rfl)]
    | genSPK _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨⟨.refl _, List.sublist_cons_self _ _, .refl _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩
    | genOPK _ _ _ _ _ _ _ =>
      exact ⟨⟨.refl _, .refl _, List.sublist_cons_self _ _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩
    | registerKey _ _ _ =>
      exact ⟨⟨.refl _, .refl _, .refl _, List.sublist_cons_self _ _, .refl _⟩, .refl _, .refl _, .refl _⟩

private theorem validAuthKeyStoresFull_pqxdhAuthHybridKoskImpl1Key {S : Setup} (stage : AuthHybridStage)
    (useRo checkAuth : Bool) (P : Primitives) (q : AuthQuery S)
    (hst : AuthHybridState S) (hV : ValidAuthKeyStoresFull S P hst.base)
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((pqxdhAuthHybridKoskImpl1Key stage useRo checkAuth S P q).run hst)) :
    ValidAuthKeyStoresFull S P y.2.base := by
  rcases y with ⟨r, hst'⟩; dsimp only at *
  rcases hV with ⟨⟨hVP, hVS, hVO, hPrins, hSpks, hOpks, hAdvs⟩, hVSess, hUsed⟩
  have hV : ValidAuthKeyStoresFull S P hst.base :=
    ⟨⟨hVP, hVS, hVO, hPrins, hSpks, hOpks, hAdvs⟩, hVSess, hUsed⟩
  cases q with
  | sendOPK u i bundle m0 m1 =>
    exact mem_support_send_step1Key (Q := fun s => ValidAuthKeyStoresFull S P s.base) stage useRo
      checkAuth P u (.inl i) bundle m0 m1 hst hV
      (validAuthKeyStoresFull_runAuthHybridSendKosk stage useRo P (.sendOPK u i) trivial u bundle m0 m1 hst hV) hy
  | sendNoOPK u i bundle m0 m1 =>
    exact mem_support_send_step1Key (Q := fun s => ValidAuthKeyStoresFull S P s.base) stage useRo
      checkAuth P u (.inr i) bundle m0 m1 hst hV
      (validAuthKeyStoresFull_runAuthHybridSendKosk stage useRo P (.sendNoOPK u i) trivial u bundle m0 m1 hst hV) hy
  | recvOPK k j o msg | recvNoOPK k j o msg =>
    have hR : RecvStep P hst hst' := by
      first | exact mem_support_recv_step1Key stage useRo checkAuth P k j (.inl o) msg hst hy
            | exact mem_support_recv_step1Key stage useRo checkAuth P k j (.inr o) msg hst hy
    cases hR with
    | refl => exact hV
    | decOnly _ _ _ | noOpkDone _ _ _ _ _ _ _ _ _ _ _ => exact validAuthKeyStoresFull_of_fields_eq hV
    | opkDone k' j' o' _ _ _ _ _ _ _ _ =>
      refine ⟨⟨hVP, hVS,
        (validOpkEntries_map_consumed S P (k'.val, j'.val, o'.val) hst.base.opkEntries hVO).1,
        hPrins, hSpks, ?_, hAdvs⟩, hVSess, hUsed⟩
      intro kv hkv; rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heMem, hEq⟩
      have hO := hOpks (idx, e) heMem; dsimp only at hEq; split_ifs at hEq <;> (subst hEq; exact hO)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    cases mem_support_nonSendRecv_step1Key stage useRo checkAuth P _ hst rfl hy with
    | refl => exact hV
    | roQuery _ _ _ | roRootQuery _ _ _ _ => exact validAuthKeyStoresFull_of_fields_eq hV
    | initPrin u sec0 _ hFresh hLen =>
      refine ⟨⟨(validPrincipals_cons S u _ hst.base.principals hVP hFresh).1, hVS, hVO, ?_, ?_,
        hOpks, hAdvs⟩, hVSess, hUsed⟩
      · intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hMem
        · exact ⟨hLen, rfl⟩
        · exact hPrins kv hMem
      · intro kv hkv; rcases hSpks kv hkv with ⟨h1, h2, ⟨uE, huE⟩, h4⟩
        exact ⟨h1, h2, ⟨uE, List.mem_cons_of_mem _ huE⟩, h4⟩
    | corruptIK u _ =>
      refine ⟨⟨(validPrincipals_map_corrupted S P u.val hst.base.principals hVP).1, hVS, hVO, ?_, ?_,
        hOpks, hAdvs⟩, hVSess, hUsed⟩
      · intro kv hkv; rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heMem, hEq⟩
        have hP0 := hPrins (idx, e) heMem; dsimp only at hEq; split_ifs at hEq <;> (subst hEq; exact hP0)
      · intro kv hkv; rcases hSpks kv hkv with ⟨h1, h2, ⟨uE, huE⟩, h4⟩
        refine ⟨h1, h2, ⟨if kv.1.1 == u.val then { uE with corrupted := true } else uE, ?_⟩, h4⟩
        have hMap := List.mem_map_of_mem (f := fun ((idx, e) : Nat × PrincipalEntry) =>
          if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) huE
        dsimp only at hMap; split_ifs at hMap ⊢ <;> exact hMap
    | genSPK u j uEntry _ _ _ _ _ _ hFresh huMem hLen hKem =>
      refine ⟨⟨hVP, (validSpkBundles_cons S u j _ hst.base.spkBundles hVS hFresh).1, hVO, hPrins,
        ?_, hOpks, hAdvs⟩, hVSess, hUsed⟩
      intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hMem
      · exact ⟨hLen, rfl, ⟨uEntry, huMem⟩, hKem⟩
      · exact hSpks kv hMem
    | genOPK u j o _ _ hFresh hLen =>
      refine ⟨⟨hVP, hVS, (validOpkEntries_cons S u j o _ hst.base.opkEntries hVO hFresh).1, hPrins,
        hSpks, ?_, hAdvs⟩, hVSess, hUsed⟩
      intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hMem
      · exact ⟨hLen, rfl⟩
      · exact hOpks kv hMem
    | registerKey _ _ hLen =>
      refine ⟨⟨hVP, hVS, hVO, hPrins, hSpks, hOpks, ?_⟩, hVSess, hUsed⟩
      intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hMem
      · exact ⟨hLen, rfl⟩
      · exact hAdvs kv hMem

private theorem validAuthHybridRunInv_pqxdhAuthHybridKoskImpl1Key {S : Setup} (stage : AuthHybridStage)
    (useRo checkAuth : Bool) (P : Primitives) (q : AuthQuery S)
    (hst : AuthHybridState S) (hInv : ValidAuthHybridRunInv S P hst)
    {y : AuthResponse × AuthHybridState S}
    (hy : y ∈ support ((pqxdhAuthHybridKoskImpl1Key stage useRo checkAuth S P q).run hst)) :
    ValidAuthHybridRunInv S P y.2 := by
  have hSub := authHybridTraceSub_pqxdhAuthHybridKoskImpl1Key stage useRo checkAuth P q hst hy
  refine ⟨validAuthKeyStoresFull_pqxdhAuthHybridKoskImpl1Key stage useRo checkAuth P q hst hInv.1 hy,
    ?_, ?_⟩
  · rcases y with ⟨r, hst'⟩; dsimp only at *
    cases q with
    | sendOPK u i bundle m0 m1 =>
      exact mem_support_send_step1Key (Q := ValidAllIdealAuthSessions S P) stage useRo checkAuth P u
        (.inl i) bundle m0 m1 hst hInv.2.1
        (validAllIdealAuthSessions_runAuthHybridSendKosk stage useRo P (.sendOPK u i) u rfl bundle
          m0 m1 hst hInv.1.1 hInv.2.1) hy
    | sendNoOPK u i bundle m0 m1 =>
      exact mem_support_send_step1Key (Q := ValidAllIdealAuthSessions S P) stage useRo checkAuth P u
        (.inr i) bundle m0 m1 hst hInv.2.1
        (validAllIdealAuthSessions_runAuthHybridSendKosk stage useRo P (.sendNoOPK u i) u rfl bundle
          m0 m1 hst hInv.1.1 hInv.2.1) hy
    | recvOPK k j o msg | recvNoOPK k j o msg =>
      have hR : RecvStep P hst hst' := by
        first | exact mem_support_recv_step1Key stage useRo checkAuth P k j (.inl o) msg hst hy
              | exact mem_support_recv_step1Key stage useRo checkAuth P k j (.inr o) msg hst hy
      exact validAllIdealAuthSessions_of_traceSub P hSub (by cases hR <;> rfl) hInv.2.1
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      have hS := mem_support_nonSendRecv_step1Key stage useRo checkAuth P _ hst rfl hy
      exact validAllIdealAuthSessions_of_traceSub P hSub (by cases hS <;> rfl) hInv.2.1
  · rcases y with ⟨r, hst'⟩; dsimp only at *
    cases q with
    | sendOPK u i bundle m0 m1 =>
      exact mem_support_send_step1Key (Q := ValidSentEvents S P) stage useRo checkAuth P u
        (.inl i) bundle m0 m1 hst hInv.2.2
        (validSentEvents_runAuthHybridSendKosk stage useRo P (.sendOPK u i) u rfl bundle m0 m1 hst hInv.2.2) hy
    | sendNoOPK u i bundle m0 m1 =>
      exact mem_support_send_step1Key (Q := ValidSentEvents S P) stage useRo checkAuth P u
        (.inr i) bundle m0 m1 hst hInv.2.2
        (validSentEvents_runAuthHybridSendKosk stage useRo P (.sendNoOPK u i) u rfl bundle m0 m1 hst hInv.2.2) hy
    | recvOPK k j o msg | recvNoOPK k j o msg =>
      have hR : RecvStep P hst hst' := by
        first | exact mem_support_recv_step1Key stage useRo checkAuth P k j (.inl o) msg hst hy
              | exact mem_support_recv_step1Key stage useRo checkAuth P k j (.inr o) msg hst hy
      cases hR with
      | refl | decOnly _ _ _ => exact validSentEvents_of_traceSub_and_eq P hSub rfl rfl hInv.2.2
      | opkDone _ _ _ _ _ _ _ _ _ _ hSent =>
        rcases hSent with rfl | ⟨ev, rfl⟩
        · exact validSentEvents_of_traceSub_and_eq P hSub rfl rfl hInv.2.2
        · refine ⟨fun s' hs' => ?_, fun s' hs' => validSentNoOPKEvent_of_traceSub P hSub (hInv.2.2.2 s' hs')⟩
          rcases mem_consumeMatchingSentOPK_snd P ev hst.base.sentOPKEvents hs' with ⟨s0, hs0, rfl | rfl⟩
          · exact validSentOPKEvent_of_traceSub P hSub (hInv.2.2.1 s' hs0)
          · exact validSentOPKEvent_with_matched P _ true (validSentOPKEvent_of_traceSub P hSub (hInv.2.2.1 s0 hs0))
      | noOpkDone _ _ _ _ _ _ _ _ _ _ hSent =>
        rcases hSent with rfl | ⟨ev, rfl⟩
        · exact validSentEvents_of_traceSub_and_eq P hSub rfl rfl hInv.2.2
        · refine ⟨fun s' hs' => validSentOPKEvent_of_traceSub P hSub (hInv.2.2.1 s' hs'), fun s' hs' => ?_⟩
          rcases mem_consumeMatchingSentNoOPK_snd P ev hst.base.sentNoOPKEvents hs' with ⟨s0, hs0, rfl | rfl⟩
          · exact validSentNoOPKEvent_of_traceSub P hSub (hInv.2.2.2 s' hs0)
          · exact validSentNoOPKEvent_with_matched P _ true (validSentNoOPKEvent_of_traceSub P hSub (hInv.2.2.2 s0 hs0))
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      have hS := mem_support_nonSendRecv_step1Key stage useRo checkAuth P _ hst rfl hy
      exact validSentEvents_of_traceSub_and_eq P hSub (by cases hS <;> rfl) (by cases hS <;> rfl) hInv.2.2

theorem validAuthHybridRunInv_pqxdhAuthAdvLatchedStageImpl1Key
    {S : Setup} (stage : AuthHybridStage) (P : Primitives) (q : AuthQuery S)
    (s : AuthAdvLatchedState S) (hInv : ValidAuthHybridRunInv S P s.hyb)
    {y : AuthResponse × AuthAdvLatchedState S}
    (hy : y ∈ support ((pqxdhAuthAdvLatchedStageImpl1Key stage S P q).run s)) :
    ValidAuthHybridRunInv S P y.2.hyb :=
  validAuthHybridRunInv_pqxdhAuthHybridKoskImpl1Key stage true true P q s.hyb hInv
    (mem_support_hyb_of_mem_support_advLatched1Key stage P q s hy)

/-! ## Non-RO, `.roQuery`, and `.send*` step couplings -/

private theorem pqxdhAuthAdvLatchedStageImpl_nonRo_withAuthAdvLatchedRoCache1Key
    {S : Setup} (P : Primitives) (q : AuthQuery S) (hq : isAuthNonRoQuery q = true)
    (c : List (Bytes × DRKey)) (s : AuthAdvLatchedState S) :
    (pqxdhAuthAdvLatchedStageImpl1Key .g3_5 S P q).run (withAuthAdvLatchedRoCache c s) =
      Prod.map id (withAuthAdvLatchedRoCache c) <$>
        ((pqxdhAuthAdvLatchedStageImpl1Key .g3 S P q).run s) := by
  have hAdv : (pqxdhAuthAdvStageImpl1Key .g3_5 S P q).run (withAuthAdvRoCache c s.adv) =
      Prod.map id (withAuthAdvRoCache c) <$> ((pqxdhAuthAdvStageImpl1Key .g3 S P q).run s.adv) := by
    by_cases hWon : s.adv.hyb.base.hasWonAuth = true
    · cases q with
      | roQuery _ | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => nomatch hq
      | _ =>
        simp [pqxdhAuthAdvStageImpl1Key, pqxdhAuthHybridKoskImpl1Key, withAuthAdvRoCache,
          withAuthHybRoCache, withAuthBaseRoCache, hWon, StateT.run_mk, Prod.map]
    · have hWonF : s.adv.hyb.base.hasWonAuth = false := Bool.eq_false_iff.mpr hWon
      cases q with
      | roQuery _ | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => nomatch hq
      | corruptIK u | genSPK u _ =>
        simp only [pqxdhAuthAdvStageImpl1Key, pqxdhAuthHybridKoskImpl1Key, liftAuthBase,
          pqxdhAuthImpl1KeyG, withAuthAdvRoCache, withAuthHybRoCache, withAuthBaseRoCache, hWonF,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, StateT.run_mk, StateT.run_bind,
          StateT.run_get, pure_bind]
        cases s.adv.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
          simp [StateT.run_pure, Prod.map, withAuthAdvRoCache, withAuthHybRoCache,
            withAuthBaseRoCache, hWonF]
        | some p =>
          rcases p with ⟨_, _⟩
          (try split_ifs) <;>
            simp [StateT.run_pure, StateT.run_set, StateT.run_monadLift, monadLift_self, Prod.map,
              withAuthAdvRoCache, withAuthHybRoCache, withAuthBaseRoCache, hWonF]
      | initPrin _ | genOPK _ _ _ | registerKey _ | roRootQuery _ _ | revealDhSecrets =>
        simp only [pqxdhAuthAdvStageImpl1Key, pqxdhAuthHybridKoskImpl1Key, liftAuthBase,
          pqxdhAuthImpl1KeyG, registerAdvKey, withAuthAdvRoCache, withAuthHybRoCache,
          withAuthBaseRoCache, hWonF, Bool.and_false, Bool.false_eq_true, ↓reduceIte, StateT.run_mk,
          StateT.run_bind, StateT.run_get, pure_bind]
        (try split_ifs) <;>
          simp [StateT.run_pure, StateT.run_set, StateT.run_monadLift, monadLift_self, Prod.map,
            withAuthAdvRoCache, withAuthHybRoCache, withAuthBaseRoCache, hWonF]
  cases q with
  | corruptIK u =>
    unfold pqxdhAuthAdvLatchedStageImpl1Key withAuthAdvLatchedRoCache; dsimp only [StateT.run_mk]
    rw [show (withAuthAdvRoCache c s.adv).hyb.base = withAuthBaseRoCache c s.adv.hyb.base from rfl,
        show (withAuthAdvRoCache c s.adv).advRoLog = s.adv.advRoLog from rfl,
        show (withAuthAdvRoCache c s.adv).respRecs = s.adv.respRecs from rfl,
        latchDh1ForPrincipal_withAuthBaseRoCache, hAdv]
    simp [Prod.map, map_eq_bind_pure_comp, bind_assoc]
  | _ =>
    unfold pqxdhAuthAdvLatchedStageImpl1Key withAuthAdvLatchedRoCache; dsimp only [StateT.run_mk]
    rw [hAdv]; simp [Prod.map, map_eq_bind_pure_comp, bind_assoc]

theorem fgAuthStepCoupling_nonRo_full1Key {S : Setup} (P : Primitives) (maxRo : ℕ)
    (q : AuthQuery S) (hq : isAuthNonRoQuery q = true)
    (s35 s3 : AuthAdvLatchedState S) (hFull : AuthFullG3G3_5CoupledInv P s35 s3) :
    RelProbUpToBad (fun y35 y3 =>
        (y35.1 = y3.1 ∧ AuthFullG3G3_5CoupledInv P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg)
      ((pqxdhAuthAdvLatchedStageImpl1Key .g3_5 S P q).run s35)
      ((pqxdhAuthAdvLatchedStageImpl1Key .g3 S P q).run s3) := by
  rw [hFull.1.1, pqxdhAuthAdvLatchedStageImpl_nonRo_withAuthAdvLatchedRoCache1Key P q hq _ s3]
  refine RelProbUpToBad.of_map_left
    (Prod.map id (withAuthAdvLatchedRoCache s35.adv.hyb.base.roCache)) _ (fun y3 hy3 _ => ?_)
  dsimp only [Prod.map, id_eq]
  have hyHyb := mem_support_hyb_of_mem_support_advLatched1Key .g3 P q s3 hy3
  have hyAdv := mem_support_adv_of_mem_support_advLatched1Key .g3 P q s3 y3 hy3
  have hSub := authHybridTraceSub_pqxdhAuthHybridKoskImpl1Key .g3 true true P q s3.hyb hyHyb
  have hRun' := validAuthHybridRunInv_pqxdhAuthAdvLatchedStageImpl1Key .g3 P q s3 hFull.1.2.1 hy3
  have hQ : isAuthNonSendRecvQuery q = true := by cases q <;> first | exact rfl | nomatch hq
  have hHybEq : ∀ hst', NonSendRecvStep P q s3.hyb hst' →
      hst'.base.roCache = s3.adv.hyb.base.roCache ∧ hst'.idealSessions = s3.hyb.idealSessions ∧
      hst'.base.usedSendSessions = s3.hyb.base.usedSendSessions := fun hst' hS => by
    cases hS with
    | roQuery _ _ h => subst h; nomatch hq
    | _ => exact ⟨rfl, rfl, rfl⟩
  have hHybEq := hHybEq y3.2.hyb (mem_support_nonSendRecv_step1Key .g3 true true P q s3.hyb hQ hyHyb)
  have hLogResp : y3.2.adv.advRoLog = s3.adv.advRoLog ∧ y3.2.adv.respRecs = s3.adv.respRecs := by
    cases q with
    | roQuery _ | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => nomatch hq
    | _ =>
      unfold pqxdhAuthAdvStageImpl1Key at hyAdv
      simp only [StateT.run_mk, MonadAttach.mem_support_bind, support_pure,
        Set.mem_singleton_iff] at hyAdv
      rcases hyAdv with ⟨⟨_, _⟩, _, hEq⟩; rw [(Prod.mk.inj hEq).2]; exact ⟨rfl, rfl⟩
  exact Or.inl ⟨rfl,
    ⟨.of_withAuthAdvLatchedRoCache _ _, hRun',
      authRoCacheCoupled_of_traceSub_eq_roCache P hFull.1.2.2 hSub hHybEq.1 hHybEq.2.1
        (fun _ hx => hLogResp.1 ▸ hx) (fun _ hx => hHybEq.2.2 ▸ hx) (fun _ hx => hLogResp.2 ▸ hx)⟩,
    authRecvOriginInv_of_traceSub_eq_roCache P hFull.2 hSub hHybEq.1
      (fun _ hx => hLogResp.1 ▸ hx) (by rw [hLogResp.2])⟩

private theorem validAuthHybridRunInv_withAuthHybRoCache {S : Setup} (P : Primitives)
    (rc : List (Bytes × DRKey)) (hst : AuthHybridState S) (hRun : ValidAuthHybridRunInv S P hst) :
    ValidAuthHybridRunInv S P (withAuthHybRoCache rc hst) := by
  have hSub : AuthHybridTraceSub hst (withAuthHybRoCache rc hst) :=
    ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩
  exact ⟨validAuthKeyStoresFull_of_fields_eq hRun.1,
    validAllIdealAuthSessions_of_traceSub P hSub rfl hRun.2.1,
    validSentEvents_of_traceSub_and_eq P hSub rfl rfl hRun.2.2⟩

private theorem pqxdhAuthAdvLatchedStageImpl_roQuery_run_of_hasWonAuth1Key {S : Setup}
    (stage : AuthHybridStage) (P : Primitives) (secrets : Bytes)
    (s : AuthAdvLatchedState S) (hWon : s.adv.hyb.base.hasWonAuth = true) :
    (pqxdhAuthAdvLatchedStageImpl1Key stage S P (.roQuery secrets)).run s =
      pure (.noneResp, updateRoQueryLatched secrets s.adv.hyb.base.roCache s) := by
  unfold pqxdhAuthAdvLatchedStageImpl1Key pqxdhAuthAdvStageImpl1Key pqxdhAuthHybridKoskImpl1Key
    updateRoQueryLatched
  simp [StateT.run_mk, StateT.run_bind, StateT.run_get, pure_bind, hWon]; rfl

private theorem pqxdhAuthAdvLatchedStageImpl_roQuery_run_eq1Key {S : Setup}
    (stage : AuthHybridStage) (P : Primitives) (secrets : Bytes)
    (s : AuthAdvLatchedState S) (hWonF : s.adv.hyb.base.hasWonAuth = false) :
    (pqxdhAuthAdvLatchedStageImpl1Key stage S P (.roQuery secrets)).run s =
      (evalHkdfOrRo true P s.adv.hyb.base.roCache secrets >>= fun p =>
        pure (.drKeyResp p.1, updateRoQueryLatched secrets p.2 s)) := by
  have hIf : (true && s.adv.hyb.base.hasWonAuth) = false := by simp [hWonF]
  unfold pqxdhAuthAdvLatchedStageImpl1Key pqxdhAuthAdvStageImpl1Key pqxdhAuthHybridKoskImpl1Key
  dsimp only [StateT.run_mk]; rw [StateT.run_bind, StateT.run_get, pure_bind, hIf]
  simp only [liftAuthBase, pqxdhAuthImpl1KeyG, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
    StateT.run_pure, bind_assoc, pure_bind]
  rfl

theorem fgAuthStepCoupling_cutoff_latched_roQuery_full1Key
    (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (maxRo : ℕ) (secrets : Bytes) (s35 s3 : AuthAdvLatchedState S)
    (hFull : AuthFullG3G3_5CoupledInv P s35 s3) (hAbF : isAuthG3Abort P s3.hyb = false)
    (hRoStep : s3.adv.advRoLog.length + 1 ≤ maxRo) :
    RelProbUpToBad (fun y35 y3 =>
        (y35.1 = y3.1 ∧ AuthFullG3G3_5CoupledInv P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg)
      ((pqxdhAuthAdvLatchedStageImpl1Key .g3_5 S P (.roQuery secrets)).run s35)
      ((pqxdhAuthAdvLatchedStageImpl1Key .g3 S P (.roQuery secrets)).run s3) := by
  have hw := hP.toWellFormedPrimitivesδ
  rcases hFull with ⟨⟨hAg, hRun, hRc⟩, hOrig⟩
  have hWonEq : s35.adv.hyb.base.hasWonAuth = s3.adv.hyb.base.hasWonAuth := by rw [hAg]; rfl
  have hSub : ∀ c', AuthHybridTraceSub s3.hyb (updateRoQueryLatched secrets c' s3).hyb :=
    fun _ => ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩
  have hHitFull : AuthFullG3G3_5CoupledInv P
      (updateRoQueryLatched secrets s35.adv.hyb.base.roCache s3)
      (updateRoQueryLatched secrets s3.adv.hyb.base.roCache s3) := by
    have hEqL : updateRoQueryLatched secrets s35.adv.hyb.base.roCache s3 =
        withAuthAdvLatchedRoCache s35.adv.hyb.base.roCache
          (updateRoQueryLatched secrets s3.adv.hyb.base.roCache s3) := by
      rw [← withAuthAdvLatchedRoCache_updateRoQueryLatched]
    rw [hEqL]
    exact ⟨⟨.of_withAuthAdvLatchedRoCache _ _, hRun,
        authRoCacheCoupled_of_traceSub_eq_roCache P hRc (hSub _) rfl rfl
          (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx) (fun _ hx => hx)⟩,
      authRecvOriginInv_of_traceSub_eq_roCache P hOrig (hSub _) rfl
        (fun _ hx => List.mem_cons_of_mem _ hx) (.refl _)⟩
  by_cases hWon : s3.adv.hyb.base.hasWonAuth = true
  · rw [pqxdhAuthAdvLatchedStageImpl_roQuery_run_of_hasWonAuth1Key _ _ _ _ (hWonEq.trans hWon),
        pqxdhAuthAdvLatchedStageImpl_roQuery_run_of_hasWonAuth1Key _ _ _ _ hWon]
    conv_lhs => rw [hAg]
    simp only [withAuthAdvLatchedRoCache_roCache, updateRoQueryLatched_withAuthAdvLatchedRoCache]
    exact RelProbUpToBad.of_pure (Or.inl ⟨rfl, hHitFull⟩)
  · have hWonF : s3.adv.hyb.base.hasWonAuth = false := Bool.eq_false_iff.mpr hWon
    rw [pqxdhAuthAdvLatchedStageImpl_roQuery_run_eq1Key _ _ _ _ (hWonEq.trans hWonF),
        pqxdhAuthAdvLatchedStageImpl_roQuery_run_eq1Key _ _ _ _ hWonF]
    conv_lhs => rw [hAg]
    simp only [withAuthAdvLatchedRoCache_roCache, updateRoQueryLatched_withAuthAdvLatchedRoCache]
    rw [evalHkdfOrRo_true_bind_eq, evalHkdfOrRo_true_bind_eq]
    cases hF35 : s35.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) with
    | some p =>
      rw [hRc.1 secrets p hF35]; rcases p with ⟨_, dk⟩; dsimp only
      exact RelProbUpToBad.of_pure (Or.inl ⟨rfl, hHitFull⟩)
    | none =>
      cases hF3 : s3.adv.hyb.base.roCache.find? (fun (s, _) => s == secrets) with
      | none =>
        dsimp only
        refine RelProbUpToBad.bind_same sampleDRKey96 (fun dk => RelProbUpToBad.of_pure (Or.inl ⟨rfl, ?_⟩))
        have hEqL : updateRoQueryLatched secrets ((secrets, dk) :: s35.adv.hyb.base.roCache) s3 =
            withAuthAdvLatchedRoCache ((secrets, dk) :: s35.adv.hyb.base.roCache)
              (updateRoQueryLatched secrets ((secrets, dk) :: s3.adv.hyb.base.roCache) s3) := by
          rw [← withAuthAdvLatchedRoCache_updateRoQueryLatched]
        rw [hEqL]
        exact ⟨⟨.of_withAuthAdvLatchedRoCache _ _,
            validAuthHybridRunInv_withAuthHybRoCache P _ s3.hyb hRun,
            authRoCacheCoupled_of_traceSub_cons_both P hRc hF3 (hSub _) rfl rfl
              (fun _ hx => List.mem_cons_of_mem _ hx) (fun _ hx => hx) (fun _ hx => hx)
              (Or.inl List.mem_cons_self)⟩,
          authRecvOriginInv_of_traceSub_cons_roCache P hOrig (hSub _) rfl
            (fun _ hx => List.mem_cons_of_mem _ hx) (.refl _) (Or.inl List.mem_cons_self)⟩
      | some p =>
        rcases p with ⟨sKey, dk⟩; dsimp only
        refine @RelProbUpToBad.of_bind_left_pure_right (AuthResponse × AuthAdvLatchedState S) DRKey
          _ _ sampleDRKey96 _ _ (Or.inr ?_)
        dsimp only
        rw [badAuthFgDh3AnyMono_updateRoQueryLatched]
        rcases hRc.2.2.2 secrets (sKey, dk) hF35 hF3 with
          ⟨s, _, sessEntry, u, uEntry, kemCoins, ss_s, initRec, hVi, hVh, hSec, _⟩
        have hNoBadSig : hasBadSigAuth s3.hyb = false := by
          unfold isAuthG3Abort at hAbF; simp only [Bool.or_eq_false_iff] at hAbF; exact hAbF.1.1.2
        rcases validIdealSessionHonesty_imp_spk_and_pqspk_of_hasBadSigAuth_false
            P s3.hyb hNoBadSig hVi.1 hVh with ⟨⟨k_s, j_s, b_s, hbMem, hPowSpk⟩, _⟩
        have hTake : secrets ∈ (secrets :: s3.adv.advRoLog).take maxRo := by
          cases maxRo with | zero => omega | succ _ => simp
        exact badAuthFgAnyLatched_true_of_advRoLog_dh3 P hP maxRo
          { s3.toFg with advRoLog := secrets :: s3.adv.advRoLog } hRun.1 hVi.1 hbMem
          (by rw [hVi.2.2.2.2.2.1, hPowSpk]) hTake
          (by rw [hSec, hVi.2.2.2.2.2.1, extractDh3_idealSessionSecrets P hw])

private theorem pqxdhAuthAdvLatchedStageImpl_send_run_eq1Key {S : Setup} (stage : AuthHybridStage)
    (P : Primitives) (u : Fin S.N_id) (sid : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (st : AuthAdvLatchedState S) :
    (pqxdhAuthAdvLatchedStageImpl1Key stage S P
      (match sid with | .inl i => .sendOPK u i bundle m0 m1 | .inr i => .sendNoOPK u i bundle m0 m1)).run st =
      if (true && st.adv.hyb.base.hasWonAuth) = true then pure (.noneResp, st)
      else if (match sid with | .inl _ => bundle.opkB?.isNone | .inr _ => bundle.opkB?.isSome) = true then
        pure (.noneResp, st)
      else runAuthHybridSendLatched stage S P
        (match sid with | .inl i => .sendOPK u i | .inr i => .sendNoOPK u i) u bundle m0 m1 st := by
  cases sid <;> (
    unfold pqxdhAuthAdvLatchedStageImpl1Key pqxdhAuthAdvStageImpl1Key pqxdhAuthHybridKoskImpl1Key
      runAuthHybridSendLatched withLatchedHyb
    simp only [StateT.run_mk, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
    split_ifs <;> simp [StateT.run_pure, AuthAdvLatchedState.hyb])

private theorem authRecvOriginInv_of_runAuthHybridSendLatched {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sid : SessionId S) (u : Fin S.N_id)
    (hSender : sessionSenderIdx sid = u.val) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (s3 : AuthAdvLatchedState S) (hKS : ValidAuthKeyStores S P s3.hyb.base)
    (hOrig : AuthRecvOriginInv S P s3) {y3 : AuthResponse × AuthAdvLatchedState S}
    (hy3 : y3 ∈ support (runAuthHybridSendLatched .g3 S P sid u bundle m0 m1 s3)) :
    AuthRecvOriginInv S P y3.2 := by
  revert hy3; rw [runAuthHybridSendLatched_eq .g3 P sid u bundle m0 m1 s3]; dsimp only
  split; · rw [mem_support_pure_iff]; rintro rfl; exact hOrig
  split; · rw [mem_support_pure_iff]; rintro rfl; exact hOrig
  cases hFU : s3.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => dsimp only; rw [mem_support_pure_iff]; rintro rfl; exact hOrig
  | some ue =>
    rcases ue with ⟨uIdx, uEntry⟩; dsimp only
    cases beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
    split_ifs with h3 h4 h5 <;> try (rw [mem_support_pure_iff]; rintro rfl; exact hOrig)
    · intro hy3; simp only [support_bind, Set.mem_iUnion, mem_support_pure_iff] at hy3
      rcases hy3 with ⟨_, _, _, _, _, _, _, _, rfl⟩; exact hOrig
    · have hKosk : koskBundleOk P s3.hyb.base.principals s3.hyb.base.spkBundles
          s3.hyb.base.opkEntries s3.hyb.base.advKeys bundle = true := by revert h4; simp
      intro hy3; simp only [support_bind, Set.mem_iUnion] at hy3
      rcases hy3 with ⟨ekASk, hek, kemCoins, _, ephASk, _, spqrCoins, _, hy3⟩
      have hEkLen : ekASk.length = 32 := length_of_mem_support_sampleScalar32 hek
      cases hKem : P.kemEncaps bundle.pqspkB kemCoins with
      | none => rw [hKem] at hy3; dsimp only at hy3; rw [mem_support_pure_iff] at hy3; subst hy3; exact hOrig
      | some sc =>
        rcases sc with ⟨ss, kemCt⟩; rw [hKem] at hy3; dsimp only at hy3
        simp only [support_bind, Set.mem_iUnion] at hy3
        rcases hy3 with ⟨⟨drKey, roCache'⟩, hDr, hyPost⟩
        unfold finishAuthHybridSendPost at hyPost
        simp only [support_bind, Set.mem_iUnion, mem_support_pure_iff] at hyPost
        rcases hyPost with ⟨⟨⟨rk1, ck1_0⟩, rootRoCache'⟩, _, rfl⟩
        cases hSpqr : P.spqrInitSend drKey.pqrKey spqrCoins with
        | none =>
          have hSome := hP.toWellFormedPrimitivesδ.spqrInitSend_some drKey.pqrKey spqrCoins
          rw [hSpqr] at hSome; cases hSome
        | some pqr =>
          rcases pqr with ⟨pqrStA, spqrSalt?, pqRatchetMsg⟩
          have hSub : AuthHybridTraceSub s3.hyb (withLatchedHyb s3 (finishAuthHybridSendPure P
              sid bundle m0 m1 uEntry ekASk ephASk spqrCoins ss kemCt s3.hyb drKey roCache'
              rk1 ck1_0 rootRoCache').2).hyb := by
            unfold finishAuthHybridSendPure; rw [hSpqr]
            dsimp only [withLatchedHyb, AuthAdvLatchedState.hyb]
            refine ⟨⟨.refl _, .refl _, .refl _, .refl _, List.sublist_cons_self _ _⟩,
              List.sublist_cons_self _ _, .refl _, ?_⟩
            dsimp only; split_ifs <;> first | exact List.sublist_cons_self _ _ | exact .refl _
          have hSendOrig := authSendRoOrigin_finishSend_of_spqr_some P sid u hSender bundle
            m0 m1 uEntry ekASk kemCoins ephASk spqrCoins ss kemCt hEkLen s3 hKS hFU hKosk
            hKem drKey roCache' rk1 ck1_0 rootRoCache' hSpqr
          have hRoEq : (withLatchedHyb s3 (finishAuthHybridSendPure P sid bundle m0 m1 uEntry
              ekASk ephASk spqrCoins ss kemCt s3.hyb drKey roCache' rk1 ck1_0 rootRoCache').2
              ).adv.hyb.base.roCache = roCache' := by unfold finishAuthHybridSendPure; rw [hSpqr]; rfl
          unfold evalAuthHybridSendDrKey AuthHybridStage.idealDrKey evalHkdfOrRo at hDr
          simp only [Bool.and_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDr
          let secrets := buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB)
            (P.x25519 ekASk bundle.ikB) (P.x25519 ekASk bundle.spkB)
            (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss
          cases hF : s3.hyb.base.roCache.find? (fun (s, _) => s == secrets) with
          | some p =>
            rw [hF] at hDr; rcases p with ⟨_, dk⟩; dsimp only at hDr
            rw [mem_support_pure_iff] at hDr; injection hDr with _ hRcEq; subst hRcEq
            exact authRecvOriginInv_of_traceSub_eq_roCache P hOrig hSub hRoEq (fun _ hx => hx) (.refl _)
          | none =>
            rw [hF] at hDr; dsimp only at hDr
            simp only [support_bind, Set.mem_iUnion, mem_support_pure_iff] at hDr
            rcases hDr with ⟨dk, _, hEq⟩; injection hEq with hDkEq hRcEq; subst hDkEq hRcEq
            exact authRecvOriginInv_of_traceSub_cons_roCache P hOrig hSub hRoEq (fun _ hx => hx)
              (.refl _) (Or.inr (Or.inl hSendOrig))

theorem fgAuthStepCoupling_cutoff_latched_send_or_respEkColl_full1Key
    (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (maxRo : ℕ) (u : Fin S.N_id) (sid : Fin S.N_send_opk ⊕ Fin S.N_send_no_opk)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (s35 s3 : AuthAdvLatchedState S)
    (hFull : AuthFullG3G3_5CoupledInv P s35 s3) (hAbF : isAuthG3Abort P s3.hyb = false)
    (hLogLen : s3.adv.advRoLog.length ≤ maxRo) (hRespLen : s3.adv.respRecs.length ≤ S.N_sess_tot) :
    let q := match sid with | .inl i => .sendOPK u i bundle m0 m1 | .inr i => .sendNoOPK u i bundle m0 m1
    RelProbUpToBad (fun y35 y3 =>
        (y35.1 = y3.1 ∧ AuthFullG3G3_5CoupledInv P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg || latchRespEkCollSendStep P s3 y3.2 false)
      ((pqxdhAuthAdvLatchedStageImpl1Key .g3_5 S P q).run s35)
      ((pqxdhAuthAdvLatchedStageImpl1Key .g3 S P q).run s3) := by
  rcases sid with i | i <;> (
    intro q
    refine relProbUpToBad_of_imp_support_right ?_
    have hStep : RelProbUpToBad (fun y35 y3 =>
        (y35.1 = y3.1 ∧ AuthAdvLatchedAgreeOffRo y35.2 y3.2 ∧ AuthRoCacheCoupled P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg || latchRespEkCollSendStep P s3 y3.2 false)
      ((pqxdhAuthAdvLatchedStageImpl1Key .g3_5 S P q).run s35)
      ((pqxdhAuthAdvLatchedStageImpl1Key .g3 S P q).run s3) := by
      dsimp only [q]
      first
      | rw [pqxdhAuthAdvLatchedStageImpl_send_run_eq1Key .g3_5 P u (.inl i) bundle m0 m1 s35,
            pqxdhAuthAdvLatchedStageImpl_send_run_eq1Key .g3 P u (.inl i) bundle m0 m1 s3]
      | rw [pqxdhAuthAdvLatchedStageImpl_send_run_eq1Key .g3_5 P u (.inr i) bundle m0 m1 s35,
            pqxdhAuthAdvLatchedStageImpl_send_run_eq1Key .g3 P u (.inr i) bundle m0 m1 s3]
      have hWonEq : s35.adv.hyb.base.hasWonAuth = s3.adv.hyb.base.hasWonAuth := by rw [hFull.1.1]; rfl
      rw [hWonEq]; split_ifs
      · exact RelProbUpToBad.of_pure (Or.inl ⟨rfl, hFull.1.1, hFull.1.2.2⟩)
      · exact RelProbUpToBad.of_pure (Or.inl ⟨rfl, hFull.1.1, hFull.1.2.2⟩)
      · first
        | exact relProbUpToBad_runAuthHybridSendKosk_latched P hP maxRo (.sendOPK u i) u rfl trivial
            bundle m0 m1 s35 s3 hFull.1 hAbF hLogLen hRespLen
        | exact relProbUpToBad_runAuthHybridSendKosk_latched P hP maxRo (.sendNoOPK u i) u rfl trivial
            bundle m0 m1 s35 s3 hFull.1 hAbF hLogLen hRespLen
    refine RelProbUpToBad.mono hStep (fun y35 y3 hRel _ hy3 => ?_) (fun _ h => h)
    rcases hRel with ⟨hEq, hAg, hRc⟩ | hAb
    · refine Or.inl ⟨hEq, ⟨hAg,
        validAuthHybridRunInv_pqxdhAuthAdvLatchedStageImpl1Key .g3 P q s3 hFull.1.2.1 hy3, hRc⟩, ?_⟩
      dsimp only [q] at hy3
      first
      | rw [pqxdhAuthAdvLatchedStageImpl_send_run_eq1Key .g3 P u (.inl i) bundle m0 m1 s3] at hy3
      | rw [pqxdhAuthAdvLatchedStageImpl_send_run_eq1Key .g3 P u (.inr i) bundle m0 m1 s3] at hy3
      split_ifs at hy3
      · rw [mem_support_pure_iff] at hy3; subst hy3; exact hFull.2
      · rw [mem_support_pure_iff] at hy3; subst hy3; exact hFull.2
      · exact authRecvOriginInv_of_runAuthHybridSendLatched P hP _ u rfl bundle m0 m1
          s3 hFull.1.2.1.1.1 hFull.2 hy3
    · exact Or.inr hAb)

/-! ## Unified receive step unfolding, coupling, and `AuthRecvOriginInv` preservation -/

theorem pqxdhAuthAdvLatchedStageImpl_recv_run_eq1Key {S : Setup} (stage : AuthHybridStage)
    (P : Primitives) (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S)
    (msg : PreKeyMsg) (s : AuthAdvLatchedState S) :
    (pqxdhAuthAdvLatchedStageImpl1Key stage S P (arm.toQuery k j msg)).run s =
      match parseAuthRecvPre P k j arm msg s.hyb.base with
      | none => pure (wrapAuthAdvLatchedRecv k j msg s (.noneResp, s.hyb))
      | some (kEntry, bEntry, oEntry?, usedTriples', ss) =>
        let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
          k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
          pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
        let hstDec := { s.hyb with recvKemRecs := rRec :: s.hyb.recvKemRecs }
        let dh4? := oEntry?.map (fun o => P.x25519 o.opkSk msg.hdr.ekAPk)
        let secrets := recvHandshakeSecrets P kEntry bEntry dh4? ss msg.hdr
        evalAuthHybridRecvSchedule stage true P hstDec kEntry bEntry
            (oEntry?.map OpkEntry.opkPk) secrets msg >>= fun res? =>
          pure (finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg s hstDec res?) := by
  rcases arm with o | l
  all_goals
    unfold AuthRecvArm.toQuery pqxdhAuthAdvLatchedStageImpl1Key pqxdhAuthAdvStageImpl1Key
      pqxdhAuthHybridKoskImpl1Key parseAuthRecvPre AuthRecvArm.opkId? finishLatchedRecv
      wrapAuthAdvLatchedRecv recvHandshakeSecrets AuthAdvLatchedState.hyb
    simp only [StateT.run_mk, StateT.run_bind, StateT.run_get, pure_bind]
    set respRecs' : List AuthRespRecord :=
      if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: s.adv.respRecs
      else s.adv.respRecs
    split_ifs with hWon h1 h2 h3 hRep <;> try (simp [StateT.run_pure]; done)
    all_goals
      rcases hPk : s.adv.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with _ | ⟨_, kEntry⟩
      · rw [hPk]; simp [StateT.run_pure]
      rw [hPk]
      rcases hPb : s.adv.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨_, bEntry⟩
      · rw [hPb]; simp [StateT.run_pure]
      rw [hPb]; dsimp (config := { zetaHave := true }) only
  on_goal 1 =>
    rcases hPo : s.adv.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with _ | ⟨_, oEntry⟩
    · rw [hPo]; simp [StateT.run_pure]
    rw [hPo]; dsimp only; split_ifs <;> simp [StateT.run_pure]
  on_goal 1 =>
    rcases hPo : s.adv.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with _ | ⟨_, oEntry⟩
    · rw [hPo]; simp [StateT.run_pure]
    rw [hPo]; dsimp (config := { zetaHave := true }) only
    split_ifs; · simp [StateT.run_pure]
  on_goal 2 => simp [StateT.run_pure]
  all_goals
    cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
    | none => simp [StateT.run_pure]
    | some ss =>
      simp only [Bool.true_and] at hWon
      simp only [StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self,
        pure_bind, bind_assoc]
      congr 1; funext ⟨res?, roCache', rootRoCache'⟩
      cases res? with
      | none =>
        first | (unfold finishAuthHybridRecvOPKM5; simp [StateT.run_pure])
              | (unfold finishAuthHybridRecvNoOPKM5; simp [StateT.run_pure])
      | some r =>
        rcases r with ⟨_, _, _, _⟩
        first | unfold finishAuthHybridRecvOPKM5 | unfold finishAuthHybridRecvNoOPKM5
        dsimp only
        rcases findHonestPrincipal P s.adv.hyb.base.principals msg.hdr.ikAPk with _ | ⟨_, _⟩
        · simp [StateT.run_set, hWon]
        · dsimp only; split_ifs <;> simp [StateT.run_set, hWon]

theorem fgAuthStepCoupling_cutoff_latched_recv1Key {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxRo : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S) (msg : PreKeyMsg)
    (s35 s3 : AuthAdvLatchedState S) (hAg : AuthAdvLatchedAgreeOffRo s35 s3)
    (hKS : ValidAuthKeyStores S P s3.hyb.base)
    (hRcOrWon : AuthRoCacheCoupled P s35 s3 ∨
      (s35.hyb.base.hasWonAuth = true ∧ s3.hyb.base.hasWonAuth = true))
    (hMatchSec : ∀ kEntry bEntry oEntry? usedTriples' ss s,
      parseAuthRecvPre P k j arm msg s3.hyb.base = some (kEntry, bEntry, oEntry?, usedTriples', ss) →
      let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
        k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
        pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
      let hstDec := { s3.hyb with recvKemRecs := rRec :: s3.hyb.recvKemRecs }
      ∀ {sessEntry u uEntry kemCoins ss_s initRec},
        ValidIdealAuthSession S P hstDec s sessEntry u uEntry kemCoins ss_s initRec →
        ValidAuthRespHandshake S P hstDec k j kEntry bEntry (oEntry?.map OpkEntry.opkPk)
          (oEntry?.map (fun o => P.x25519 o.opkSk msg.hdr.ekAPk)) ss rRec msg.hdr →
        matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk (oEntry?.map OpkEntry.opkPk)
          bEntry.pqspkPk msg.hdr s = true →
        idealSessionSecrets P uEntry sessEntry.ekASk ss_s s =
          recvHandshakeSecrets P kEntry bEntry
            (oEntry?.map (fun o => P.x25519 o.opkSk msg.hdr.ekAPk)) ss msg.hdr) :
    RelProbUpToBad (fun y35 y3 => (y35.1 = y3.1 ∧ AuthRoCacheOrWon P y35.2 y3.2) ∨
        (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
      (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg)
      ((pqxdhAuthAdvLatchedStageImpl1Key .g3_5 S P (arm.toQuery k j msg)).run s35)
      ((pqxdhAuthAdvLatchedStageImpl1Key .g3 S P (arm.toQuery k j msg)).run s3) := by
  rw [pqxdhAuthAdvLatchedStageImpl_recv_run_eq1Key, pqxdhAuthAdvLatchedStageImpl_recv_run_eq1Key]
  have hBase35 : s35.hyb.base = withAuthBaseRoCache s35.hyb.base.roCache s3.hyb.base := by
    conv_lhs => rw [hAg]
    rfl
  rw [show parseAuthRecvPre P k j arm msg s35.hyb.base = parseAuthRecvPre P k j arm msg s3.hyb.base
    by rw [hBase35, parseAuthRecvPre_withAuthBaseRoCache]]
  cases hPre : parseAuthRecvPre P k j arm msg s3.hyb.base with
  | none =>
    refine RelProbUpToBad.of_pure (Or.inl ⟨rfl, ?_⟩)
    have hWrapEq : (wrapAuthAdvLatchedRecv k j msg s35 (.noneResp, s35.hyb)).2 =
        withAuthAdvLatchedRoCache s35.adv.hyb.base.roCache
          (wrapAuthAdvLatchedRecv k j msg s3 (.noneResp, s3.hyb)).2 := by
      conv_lhs => rw [hAg]
      rfl
    rw [hWrapEq]
    rcases hRcOrWon with hRc | ⟨_, hWon3⟩
    · have hSub : AuthHybridTraceSub s3.hyb
          (wrapAuthAdvLatchedRecv k j msg s3 (.noneResp, s3.hyb)).2.hyb :=
        ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩
      exact ⟨.of_withAuthAdvLatchedRoCache _ _,
        Or.inl (authRoCacheCoupled_of_traceSub_eq_roCache P hRc hSub rfl rfl (fun _ hx => hx)
          (fun _ hx => hx) (fun _ hx => by
            dsimp only [wrapAuthAdvLatchedRecv]; split_ifs <;> simp [hx]))⟩
    · exact ⟨.of_withAuthAdvLatchedRoCache _ _, Or.inr ⟨hWon3, hWon3⟩⟩
  | some p =>
    rcases p with ⟨kEntry, bEntry, oEntry?, usedTriples', ss⟩; dsimp only
    have hProps := parseAuthRecvPre_some_props P k j arm msg s3.hyb hPre
    have hRc := hRcOrWon.resolve_right (fun ⟨_, hT⟩ => by rw [hProps.1] at hT; nomatch hT)
    have hArm := hProps.2.2.2.2.2.2.2.1
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
    let hstDec3 := { s3.hyb with recvKemRecs := rRec :: s3.hyb.recvKemRecs }
    let secrets := recvHandshakeSecrets P kEntry bEntry
      (oEntry?.map (fun o => P.x25519 o.opkSk msg.hdr.ekAPk)) ss msg.hdr
    have hDecEq : ({
        base := s35.hyb.base, initKemRecs := s35.hyb.initKemRecs,
        recvKemRecs := rRec :: s35.hyb.recvKemRecs, idealSessions := s35.hyb.idealSessions } :
        AuthHybridState S) = withAuthHybRoCache s35.hyb.base.roCache hstDec3 := by
      change { s35.hyb with recvKemRecs := rRec :: s35.hyb.recvKemRecs } = _
      conv_lhs => rw [hAg]
      rfl
    rw [hDecEq]
    by_cases hAbDec : isAuthG3Abort P hstDec3 = true
    · refine RelProbUpToBad.of_support_rel _ _ (fun y35 hy35 y3 hy3 _ => ?_)
      simp only [support_bind, Set.mem_iUnion, mem_support_pure_iff] at hy35 hy3
      rcases hy35 with ⟨res35, _, rfl⟩; rcases hy3 with ⟨res3, _, rfl⟩
      refine Or.inr ⟨?_, ?_⟩
      · rw [isAuthG3Abort_finishLatchedRecv, isAuthG3Abort_withBaseRoCache]; exact hAbDec
      · rw [isAuthG3Abort_finishLatchedRecv]; exact hAbDec
    · have hAbDecF : isAuthG3Abort P hstDec3 = false := Bool.eq_false_iff.mpr hAbDec
      have hFinComm : ∀ res rc35 rc3 rrc,
          finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg
            s35 (withAuthHybRoCache s35.hyb.base.roCache hstDec3) (res, rc35, rrc) =
          Prod.map id (withAuthAdvLatchedRoCache rc35)
            (finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg
              s3 hstDec3 (res, rc3, rrc)) := fun res rc35 rc3 rrc => by
        conv_lhs => rw [hAg]
        cases res with
        | none =>
          exact finishLatchedRecv_withAuthAdvLatchedRoCache_none P k j arm kEntry bEntry oEntry?
            usedTriples' msg s35.adv.hyb.base.roCache rc35 rc3 s3 hstDec3 rrc hArm
        | some r =>
          rcases r with ⟨dk, rk1, ck1_1, pt⟩
          exact finishLatchedRecv_withAuthAdvLatchedRoCache_some P k j arm kEntry bEntry oEntry?
            usedTriples' msg s35.adv.hyb.base.roCache rc35 rc3 s3 hstDec3 dk rk1 ck1_1 pt rrc hArm
      have hStepEq : ∀ res rrc, RelProbUpToBad
          (fun y35 y3 => (y35.1 = y3.1 ∧ AuthRoCacheOrWon P y35.2 y3.2) ∨
            (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
          (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg)
          (pure (finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg
            s35 (withAuthHybRoCache s35.hyb.base.roCache hstDec3) (res, s35.hyb.base.roCache, rrc)))
          (pure (finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg
            s3 hstDec3 (res, s3.hyb.base.roCache, rrc))) := fun res rrc => by
        rw [hFinComm res s35.hyb.base.roCache s3.hyb.base.roCache rrc]
        rcases finishLatchedRecv_ext P k j arm kEntry bEntry oEntry? usedTriples' msg s3 rRec
          res s3.hyb.base.roCache rrc hArm with ⟨hSub, hRoEq, hIdEq, hAdvEq, hUsedEq, hRespSub, _⟩
        exact RelProbUpToBad.of_pure (Or.inl ⟨rfl, .of_withAuthAdvLatchedRoCache _ _,
          Or.inl (authRoCacheCoupled_of_traceSub_eq_roCache P hRc hSub hRoEq hIdEq
            (fun _ hx => hAdvEq ▸ hx) (fun _ hx => hUsedEq ▸ hx) (fun _ hx => hRespSub.subset hx))⟩)
      have hStepCons : ∀ dk res rrc,
          s3.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) = none →
          RelProbUpToBad
            (fun y35 y3 => (y35.1 = y3.1 ∧ AuthRoCacheOrWon P y35.2 y3.2) ∨
              (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
            (fun y3 => badAuthFgDh3AnyMono P maxRo y3.2.toFg)
            (pure (finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg
              s35 (withAuthHybRoCache s35.hyb.base.roCache hstDec3)
              (res, (secrets, dk) :: s35.hyb.base.roCache, rrc)))
            (pure (finishLatchedRecv P k j arm kEntry bEntry oEntry? usedTriples' msg
              s3 hstDec3 (res, (secrets, dk) :: s3.hyb.base.roCache, rrc))) := fun dk res rrc hF3 => by
        rw [hFinComm res ((secrets, dk) :: s35.hyb.base.roCache) ((secrets, dk) :: s3.hyb.base.roCache) rrc]
        rcases finishLatchedRecv_ext P k j arm kEntry bEntry oEntry? usedTriples' msg s3 rRec
          res ((secrets, dk) :: s3.hyb.base.roCache) rrc hArm with
          ⟨hSub, hRoEq, hIdEq, hAdvEq, hUsedEq, hRespSub, _⟩
        rcases authRespRoOrigin_finishLatchedRecv_any P hP k j arm msg s3 hPre
          (res, (secrets, dk) :: s3.hyb.base.roCache, rrc) with
          ⟨r, rKem, b_r, hrMem, _, hbMem, hbKey, _, _, _, _, hEkLen, _, _, hDh3, _⟩
        exact RelProbUpToBad.of_pure (Or.inl ⟨rfl, .of_withAuthAdvLatchedRoCache _ _,
          Or.inl (authRoCacheCoupled_of_traceSub_cons_both P hRc hF3 hSub hRoEq hIdEq
            (fun _ hx => hAdvEq ▸ hx) (fun _ hx => hUsedEq ▸ hx) (fun _ hx => hRespSub.subset hx)
            (Or.inr (Or.inr ⟨rKem.k, rKem.j, b_r, r, hbKey ▸ hbMem, hrMem, hbKey, hEkLen, hDh3⟩)))⟩)
      refine relProbUpToBad_evalAuthHybridRecvSchedule_bind _ _ P
        (withAuthHybRoCache s35.hyb.base.roCache hstDec3) hstDec3 kEntry bEntry
        (oEntry?.map OpkEntry.opkPk) secrets msg _ _ rfl rfl rfl ?_ ?_
      · intro s hMatch
        refine ⟨?_, fun rrc _ => hStepEq none rrc,
          fun rk1 ck1_1 pt rrc _ => hStepEq (some (s.drKey, rk1, ck1_1, pt)) rrc⟩
        rcases hRc.2.1 s (List.mem_of_find?_eq_some hMatch) with ⟨sessEntry, u, uEntry1, _, ss_s, _, hVi1, _, hFind1⟩
        have hSubDec : AuthHybridTraceSub s3.hyb hstDec3 :=
          ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, List.sublist_cons_self _ _, .refl _⟩
        rcases validIdealAuthSession_of_traceSub P hSubDec hVi1 with ⟨_, hSecEq, _, hVi2⟩
        have hSecretsEq := hMatchSec kEntry bEntry oEntry? usedTriples' ss s hPre hVi2
          hProps.2.2.2.2.2.2.2.2 (List.find?_some hMatch)
        have hIdealSecEq : idealSessionSecrets P uEntry1 sessEntry.ekASk ss_s s = secrets := by
          change idealSessionSecrets P uEntry1 sessEntry.ekASk ss_s s =
            recvHandshakeSecrets P kEntry bEntry (oEntry?.map (fun o => P.x25519 o.opkSk msg.hdr.ekAPk)) ss msg.hdr
          rw [← hSecretsEq]; unfold idealSessionSecrets; rw [hSecEq]
        dsimp only at hFind1; rwa [hIdealSecEq] at hFind1
      · intro hMatchNone
        rcases recv_subcaseB_roCache_cases P hP hRc hKS hAbDecF hProps.2.2.2.2.2.2.2.2 hMatchNone with
          ⟨sec35, sec3, dk, hF35, hF3⟩ | ⟨hF35, hF3⟩
        · exact Or.inl ⟨sec35, sec3, dk, hF35, hF3,
            fun rrc _ => hStepEq none rrc,
            fun rk1 ck1_1 pt rrc _ => hStepEq (some (dk, rk1, ck1_1, pt)) rrc⟩
        · exact Or.inr ⟨hF35, hF3, fun dk _ =>
            ⟨fun rrc _ => hStepCons dk none rrc hF3,
             fun rk1 ck1_1 pt rrc _ => hStepCons dk (some (dk, rk1, ck1_1, pt)) rrc hF3⟩⟩

theorem authRecvOriginInv_of_recv1Key {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : AuthRecvArm S) (msg : PreKeyMsg)
    (s3 : AuthAdvLatchedState S) (hOrig : AuthRecvOriginInv S P s3)
    {y3 : AuthResponse × AuthAdvLatchedState S}
    (hy3 : y3 ∈ support ((pqxdhAuthAdvLatchedStageImpl1Key .g3 S P (arm.toQuery k j msg)).run s3)) :
    AuthRecvOriginInv S P y3.2 := by
  rw [pqxdhAuthAdvLatchedStageImpl_recv_run_eq1Key] at hy3
  cases hPre : parseAuthRecvPre P k j arm msg s3.hyb.base with
  | none =>
    rw [hPre, mem_support_pure_iff] at hy3; subst hy3
    exact authRecvOriginInv_of_traceSub_eq_roCache P hOrig
      ⟨⟨.refl _, .refl _, .refl _, .refl _, .refl _⟩, .refl _, .refl _, .refl _⟩ rfl
      (fun _ hx => hx) (by unfold wrapAuthAdvLatchedRecv; dsimp only; split_ifs <;> simp)
  | some pre =>
    rcases pre with ⟨kEntry, bEntry, oEntry?, usedTriples', ss⟩
    rw [hPre] at hy3; dsimp only at hy3
    simp only [support_bind, Set.mem_iUnion, mem_support_pure_iff] at hy3
    rcases hy3 with ⟨⟨res?, roCache', rootRoCache'⟩, hRes, rfl⟩
    have hProps := parseAuthRecvPre_some_props P k j arm msg s3.hyb hPre
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
    let hstDec : AuthHybridState S := { s3.hyb with recvKemRecs := rRec :: s3.hyb.recvKemRecs }
    have hNewResp := authRespRoOrigin_finishLatchedRecv_any P hP k j arm msg s3 hPre
      (res?, roCache', rootRoCache')
    have hRcCases := roCache_of_mem_support_evalAuthHybridRecvSchedule_g3 P hstDec kEntry bEntry
      (oEntry?.map OpkEntry.opkPk) _ msg hRes
    rcases finishLatchedRecv_ext P k j arm kEntry bEntry oEntry? usedTriples' msg
      s3 rRec res? roCache' rootRoCache' hProps.2.2.2.2.2.2.2.1 with
      ⟨hSub, hRoEq, _, hAdvEq, _, hRespSub, _⟩
    rcases hRcCases with hEq | ⟨dk, hCons⟩
    · exact authRecvOriginInv_of_traceSub_eq_roCache P hOrig hSub (hRoEq.trans hEq)
        (fun _ hx => hAdvEq ▸ hx) hRespSub
    · exact authRecvOriginInv_of_traceSub_cons_roCache P hOrig hSub (hRoEq.trans hCons)
        (fun _ hx => hAdvEq ▸ hx) hRespSub (Or.inr (Or.inr hNewResp))

/-! ## Send-latched monotonicity, post-win freezing, and bad-event bounds -/

private theorem advRoLog_length_send1Key {S : Setup} (stage : AuthHybridStage) (P : Primitives)
    (q : AuthQuery S) (s : AuthSendLatchedState S) (y : AuthResponse × AuthSendLatchedState S)
    (hy : y ∈ support ((pqxdhAuthSendLatchedStageImpl1Key stage S P q).run s)) :
    y.2.adv.advRoLog.length = s.adv.advRoLog.length + authRoStepInc q :=
  (advLatched_list_steps1Key stage P q s.toAuthAdvLatchedState _
    (mem_support_toAuthAdvLatchedState_of_mem_support_pqxdhAuthSendLatchedStageImpl1Key stage P q s y hy)).2.1

private theorem respRecs_length_send1Key {S : Setup} (stage : AuthHybridStage) (P : Primitives)
    (q : AuthQuery S) (s : AuthSendLatchedState S) (y : AuthResponse × AuthSendLatchedState S)
    (hy : y ∈ support ((pqxdhAuthSendLatchedStageImpl1Key stage S P q).run s)) :
    y.2.adv.respRecs.length = s.adv.respRecs.length + authRecvStepInc q :=
  (advLatched_list_steps1Key stage P q s.toAuthAdvLatchedState _
    (mem_support_toAuthAdvLatchedState_of_mem_support_pqxdhAuthSendLatchedStageImpl1Key stage P q s y hy)).2.2.2

private theorem validRunInv_send1Key {S : Setup} (stage : AuthHybridStage) (P : Primitives)
    (q : AuthQuery S) (s : AuthSendLatchedState S) (hInv : ValidAuthHybridRunInv S P s.hyb)
    {y : AuthResponse × AuthSendLatchedState S}
    (hy : y ∈ support ((pqxdhAuthSendLatchedStageImpl1Key stage S P q).run s)) :
    ValidAuthHybridRunInv S P y.2.hyb :=
  validAuthHybridRunInv_pqxdhAuthAdvLatchedStageImpl1Key stage P q s.toAuthAdvLatchedState hInv
    (mem_support_toAuthAdvLatchedState_of_mem_support_pqxdhAuthSendLatchedStageImpl1Key stage P q s y hy)

private theorem isAuthG3Abort_mono_send1Key {S : Setup} (stage : AuthHybridStage) (P : Primitives)
    (q : AuthQuery S) (s : AuthSendLatchedState S) (hAb : isAuthG3Abort P s.hyb = true)
    (y : AuthResponse × AuthSendLatchedState S)
    (hy : y ∈ support ((pqxdhAuthSendLatchedStageImpl1Key stage S P q).run s)) :
    isAuthG3Abort P y.2.hyb = true :=
  isAuthG3Abort_mono_of_extends P
    (authHybridExtends_of_traceSub P
      (authHybridTraceSub_pqxdhAuthHybridKoskImpl1Key stage true true P q s.hyb
        (mem_support_hyb_of_mem_support_advLatched1Key stage P q s.toAuthAdvLatchedState
          (mem_support_toAuthAdvLatchedState_of_mem_support_pqxdhAuthSendLatchedStageImpl1Key stage P q s y hy))))
    hAb

private theorem respEkCollLatched_mono_send1Key {S : Setup} (stage : AuthHybridStage)
    (P : Primitives) (q : AuthQuery S) (s : AuthSendLatchedState S)
    (hBad : s.respEkCollLatched = true) (y : AuthResponse × AuthSendLatchedState S)
    (hy : y ∈ support ((pqxdhAuthSendLatchedStageImpl1Key stage S P q).run s)) :
    y.2.respEkCollLatched = true := by
  cases q <;>
    simp only [pqxdhAuthSendLatchedStageImpl1Key, wrapSendLatched, StateT.run_mk,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy <;>
    rcases hy with ⟨p, _, rfl⟩ <;> simp [hBad]

theorem badFg_or_respEkCollLatched_mono_pqxdhAuthSendLatchedStageImpl1Key {S : Setup}
    (stage : AuthHybridStage) (P : Primitives) (maxRo maxRecv : ℕ)
    (badFg : AuthFgCutoffState S → Bool)
    (hBadMono : ∀ (q : AuthQuery S) (s : AuthAdvLatchedState S), ValidAuthHybridRunInv S P s.hyb →
      s.adv.advRoLog.length + authRoStepInc q ≤ maxRo →
      s.adv.respRecs.length + authRecvStepInc q ≤ maxRecv → badFg s.toFg = true →
      ∀ y ∈ support ((pqxdhAuthAdvLatchedStageImpl1Key stage S P q).run s), badFg y.2.toFg = true)
    (q : AuthQuery S) (s : AuthSendLatchedState S) (hRunInv : ValidAuthHybridRunInv S P s.hyb)
    (hRo : s.adv.advRoLog.length + authRoStepInc q ≤ maxRo)
    (hRecv : s.adv.respRecs.length + authRecvStepInc q ≤ maxRecv)
    (hBad : (badFg s.toFg || s.respEkCollLatched) = true)
    (y : AuthResponse × AuthSendLatchedState S)
    (hy : y ∈ support ((pqxdhAuthSendLatchedStageImpl1Key stage S P q).run s)) :
    (badFg y.2.toFg || y.2.respEkCollLatched) = true := by
  rcases Bool.or_eq_true_iff.mp hBad with hFg | hColl
  · exact Bool.or_eq_true_iff.mpr (Or.inl (hBadMono q s.toAuthAdvLatchedState hRunInv hRo hRecv hFg _
      (mem_support_toAuthAdvLatchedState_of_mem_support_pqxdhAuthSendLatchedStageImpl1Key
        stage P q s y hy)))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (respEkCollLatched_mono_send1Key stage P q s hColl y hy))

private theorem badAuthFgDh3AtMono_of_traceSub {S : Setup} (P : Primitives)
    (maxLen sIdx bIdx : ℕ) {st1 st2 : AuthState S} {advRoLog1 advRoLog2 : List Bytes}
    {respRecs1 respRecs2 : List AuthRespRecord}
    (hKS1 : ValidAuthKeyStoresFull S P st1) (hKS2 : ValidAuthKeyStoresFull S P st2)
    (hSub : AuthBaseTraceSub st1 st2)
    (hRoSub : advRoLog1.Sublist advRoLog2) (hRoLen : advRoLog2.length ≤ maxLen)
    (hRespSub : respRecs1.Sublist respRecs2) (hRespLen : respRecs2.length ≤ S.N_sess_tot)
    (hBad : badAuthFgDh3AtMono P maxLen sIdx bIdx st1 advRoLog1 respRecs1 = true) :
    badAuthFgDh3AtMono P maxLen sIdx bIdx st2 advRoLog2 respRecs2 = true := by
  have hFindErase : ∀ (bKey : Nat × Nat) (L : List ((Nat × Nat) × SpkBundleEntry)),
      (eraseSpkBundlesFg S bIdx L).find? (fun (idx, _) => idx == bKey) =
        (L.find? (fun (idx, _) => idx == bKey)).map (fun (k, b) => (k, eraseSpkBundleEntryFg S bIdx k b)) := by
    intro bKey L; induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨idx, _⟩; simp only [eraseSpkBundlesFg, List.map_cons, List.find?_cons]
      cases idx == bKey <;> [exact ih; rfl]
  have hL1 := validAuthKeyStoresFull_lengths_le S P st1 hKS1
  have hL2 := validAuthKeyStoresFull_lengths_le S P st2 hKS2
  unfold badAuthFgDh3AtMono at hBad ⊢
  cases hFS1 : st1.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
  | none => rw [hFS1] at hBad; nomatch hBad
  | some s =>
    cases hFB1 : st1.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
    | none => rw [hFS1, hFB1] at hBad; nomatch hBad
    | some bp =>
      rcases bp with ⟨⟨k0, j0⟩, bEntry⟩
      rw [hFS1, hFB1] at hBad; dsimp only at hBad
      cases beq_iff_eq.mp (List.find?_some (p := fun (x : AuthInitiatorEntry S) =>
        initSessionSlotIdx x.sid == sIdx) hFS1)
      cases beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) =>
        spkBundleFlatIdxVal S x.1 == bIdx) hFB1)
      rw [find_sessions_slotIdx_eq_some_of_mem hKS2 (hSub.sessions_sub.subset (List.mem_of_find?_eq_some hFS1)),
          find_spkBundles_flatIdx_eq_some_of_mem hKS2.1.2.1 (hSub.spkBundles_sub.subset (List.mem_of_find?_eq_some hFB1))]
      dsimp only
      rw [List.take_of_length_le (le_trans hRoSub.length_le hRoLen), List.take_of_length_le hL1.2.2.2,
          List.take_of_length_le (le_trans hRespSub.length_le hRespLen)] at hBad
      rw [List.take_of_length_le hRoLen, List.take_of_length_le hL2.2.2.2, List.take_of_length_le hRespLen]
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hBad ⊢
      rcases hBad with ⟨hPow, (⟨sec, hSec, hEq⟩ | ⟨s', hs', hEq⟩) | ⟨r, hr, hG, hEq⟩⟩
      · exact ⟨hPow, Or.inl (Or.inl ⟨sec, hRoSub.subset hSec, hEq⟩)⟩
      · exact ⟨hPow, Or.inl (Or.inr ⟨s', hSub.sessions_sub.subset hs', hEq⟩)⟩
      · have hCand : respAuthCandGuard S (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k0, j0)) st2.spkBundles) r.bKey = true ∧
            respAuthCand S P (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k0, j0)) st2.spkBundles) r.bKey r.ekAPk =
            respAuthCand S P (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k0, j0)) st1.spkBundles) r.bKey r.ekAPk := by
          have hLenE : ∀ st : AuthState S, st.spkBundles.length ≤ S.N_dh →
              (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k0, j0)) st.spkBundles).length ≤ S.N_dh :=
            fun _ h => by unfold eraseSpkBundlesFg; rwa [List.length_map]
          unfold respAuthCandGuard at hG ⊢; unfold respAuthCand
          rw [List.take_of_length_le (hLenE st1 hL1.2.1), hFindErase] at hG ⊢
          rw [List.take_of_length_le (hLenE st2 hL2.2.1), hFindErase]
          cases hF1 : st1.spkBundles.find? (fun (idx, _) => idx == r.bKey) with
          | none => rw [hF1] at hG; nomatch hG
          | some p =>
            rcases p with ⟨idx, _⟩
            cases beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) => x.1 == r.bKey) hF1)
            have hNodup : (st2.spkBundles.map Prod.fst).Nodup :=
              List.Nodup.of_map (ecSpkSlotIdx S) (by simpa [List.map_map, Function.comp_def] using hKS2.1.2.1.2)
            rw [hF1] at hG
            rw [find?_eq_some_of_nodup_map Prod.fst hNodup (hSub.spkBundles_sub.subset (List.mem_of_find?_eq_some hF1))]
            exact ⟨hG, rfl⟩
        refine ⟨hPow, Or.inr ⟨r, hRespSub.subset hr, hCand.1, ?_⟩⟩
        rw [beq_iff_eq] at hEq ⊢; unfold respAuthDh3Cand at hEq ⊢; rw [hCand.2, hEq]

private theorem badAuthFgDh3AnyMono_mono_of_step {S : Setup} (P : Primitives) (maxRo : ℕ)
    {st1 st2 : AuthFgCutoffState S} (hKS1 : ValidAuthKeyStoresFull S P st1.base)
    (hKS2 : ValidAuthKeyStoresFull S P st2.base) (hSub : AuthBaseTraceSub st1.base st2.base)
    (hRoSub : st1.advRoLog.Sublist st2.advRoLog) (hRoLen : st2.advRoLog.length ≤ maxRo)
    (hRespSub : st1.respRecs.Sublist st2.respRecs) (hRespLen : st2.respRecs.length ≤ S.N_sess_tot)
    (hBad : badAuthFgDh3AnyMono P maxRo st1 = true) :
    badAuthFgDh3AnyMono P maxRo st2 = true := by
  unfold badAuthFgDh3AnyMono at hBad ⊢
  rcases List.any_eq_true.mp hBad with ⟨sIdx, hsRange, hB⟩
  rcases List.any_eq_true.mp hB with ⟨bIdx, hbRange, hAt⟩
  exact List.any_eq_true.mpr ⟨sIdx, hsRange, List.any_eq_true.mpr ⟨bIdx, hbRange,
    badAuthFgDh3AtMono_of_traceSub P maxRo sIdx bIdx hKS1 hKS2 hSub hRoSub hRoLen hRespSub hRespLen hAt⟩⟩

theorem badAuthFgDh3AnyMono_mono_advLatched_g3_1Key
    {S : Setup} (P : Primitives) (maxRo : ℕ) (q : AuthQuery S) (s3 : AuthAdvLatchedState S)
    (hRunInv : ValidAuthHybridRunInv S P s3.hyb)
    (hRo : s3.adv.advRoLog.length + authRoStepInc q ≤ maxRo)
    (hRecv : s3.adv.respRecs.length + authRecvStepInc q ≤ S.N_recv_tot)
    (hBad : badAuthFgDh3AnyMono P maxRo s3.toFg = true)
    (y : AuthResponse × AuthAdvLatchedState S)
    (hy : y ∈ support ((pqxdhAuthAdvLatchedStageImpl1Key .g3 S P q).run s3)) :
    badAuthFgDh3AnyMono P maxRo y.2.toFg = true := by
  have hh := mem_support_hyb_of_mem_support_advLatched1Key .g3 P q s3 hy
  rcases advLatched_list_steps1Key .g3 P q s3 y hy with ⟨hRoSub, hRoLen, hRespSub, hRespLen⟩
  exact badAuthFgDh3AnyMono_mono_of_step P maxRo hRunInv.1
    (validAuthKeyStoresFull_pqxdhAuthHybridKoskImpl1Key .g3 true true P q s3.hyb hRunInv.1 hh)
    (authHybridTraceSub_pqxdhAuthHybridKoskImpl1Key .g3 true true P q s3.hyb hh).base_sub
    hRoSub (by change y.2.adv.advRoLog.length ≤ maxRo; omega)
    hRespSub (by change y.2.adv.respRecs.length ≤ S.N_sess_tot; unfold Setup.N_sess_tot; omega) hBad

theorem hyb_eq_of_mem_support_pqxdhAuthSendLatchedStageImpl_of_hasWonAuth1Key
    {S : Setup} (stage : AuthHybridStage) (P : Primitives)
    (q : AuthQuery S) (s : AuthSendLatchedState S) (hWon : s.hyb.base.hasWonAuth = true)
    (y : AuthResponse × AuthSendLatchedState S)
    (hy : y ∈ support ((pqxdhAuthSendLatchedStageImpl1Key stage S P q).run s)) :
    y.2.hyb = s.hyb := by
  have hyHyb := mem_support_hyb_of_mem_support_advLatched1Key stage P q s.toAuthAdvLatchedState
    (mem_support_toAuthAdvLatchedState_of_mem_support_pqxdhAuthSendLatchedStageImpl1Key stage P q s y hy)
  have hRun : (pqxdhAuthHybridKoskImpl1Key stage true true S P q).run s.hyb = pure (.noneResp, s.hyb) := by
    unfold pqxdhAuthHybridKoskImpl1Key; simp [StateT.run_bind, StateT.run_get, hWon]
  rw [hRun, support_pure, Set.mem_singleton_iff] at hyHyb
  exact (Prod.mk.inj hyHyb).2

private theorem evalDist_simulateQ_sendLatchedStage_of_hasWonAuth1Key
    (stage : AuthHybridStage) (S : Setup) (P : Primitives) (secb : Bool)
    (oa : OracleComp (unifSpec + authSpec S) Bool) (st : AuthSendLatchedState S)
    (hWon : st.hyb.base.hasWonAuth = true) :
    let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthSendLatchedState S) ProbComp) + pqxdhAuthSendLatchedStageImpl1Key stage S P
    𝒟[(simulateQ full oa).run st >>= fun p => finalizeAuthKosk S P secb p.1 p.2.hyb] =
      𝒟[if isAuthG3Abort P st.hyb then $ᵗ Bool else pure true] := by
  intro full
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind,
      finalizeAuthKosk_of_hasWonAuth P secb a st.hyb hWon]
  | query_bind q mx ih =>
    rcases q with uq | gq
    · dsimp only [full]; rw [simulateQ_run_query_inl, bind_assoc]
      exact (OracleComp.evalDist_bind_congr_of_support _ _ _ (fun u _ => ih u st hWon)).trans
        (OracleComp.evalDist_bind_const _ _)
    · dsimp only [full]; rw [simulateQ_run_query_inr, bind_assoc]
      refine (OracleComp.evalDist_bind_congr_of_support _ _ _ (fun x hx => ?_)).trans
        (OracleComp.evalDist_bind_const _ _)
      have hHyb := hyb_eq_of_mem_support_pqxdhAuthSendLatchedStageImpl_of_hasWonAuth1Key
        stage P gq st hWon x hx
      rw [← hHyb]; exact ih x.1 x.2 (by rw [hHyb]; exact hWon)

private theorem simulateQ_bad_mono_qb1Key {S : Setup} {σ α : Type}
    (impl : QueryImpl (authSpec S) (StateT σ ProbComp)) (maxRo maxRecv : ℕ)
    (Inv : σ → Prop) (roLen recvLen : σ → ℕ) (bad : σ → Bool)
    (hStep : ∀ (q : AuthQuery S) (s : σ), Inv s →
      roLen s + authRoStepInc q ≤ maxRo → recvLen s + authRecvStepInc q ≤ maxRecv → bad s = true →
      ∀ y ∈ support ((impl q).run s),
        Inv y.2 ∧ roLen y.2 ≤ roLen s + authRoStepInc q ∧
        recvLen y.2 ≤ recvLen s + authRecvStepInc q ∧ bad y.2 = true)
    (oa : OracleComp (unifSpec + authSpec S) α) (fuelRo fuelRecv : ℕ)
    (hQbRo : IsQueryBoundP oa isAuthRoQuery fuelRo)
    (hQbRecv : IsQueryBoundP oa isAuthRecvQuery fuelRecv) (s : σ) (hInv : Inv s)
    (hRoB : roLen s + fuelRo ≤ maxRo) (hRecvB : recvLen s + fuelRecv ≤ maxRecv) (hBad : bad s = true) :
    let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl
    ∀ x ∈ support ((simulateQ full oa).run s), bad x.2 = true := by
  intro full
  induction oa using OracleComp.inductionOn generalizing s fuelRo fuelRecv with
  | pure _ =>
    intro x hx; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact hBad
  | query_bind q mx ih =>
    rcases q with uq | gq
    · rcases hQbRo with ⟨_, hCRo⟩; rcases hQbRecv with ⟨_, hCRecv⟩
      intro x hx; dsimp only [full] at hx; rw [simulateQ_run_query_inl] at hx
      simp only [support_bind, Set.mem_iUnion] at hx; rcases hx with ⟨u, _, hx'⟩
      exact ih u fuelRo fuelRecv (hCRo u) (hCRecv u) s hInv hRoB hRecvB hBad x hx'
    · rcases hQbRo with ⟨hRoG, hCRo⟩; rcases hQbRecv with ⟨hRecvG, hCRecv⟩
      have hRo := authRoStepInc_le_of_queryGuard gq hRoG hRoB
      have hRecv := authRecvStepInc_le_of_queryGuard gq hRecvG hRecvB
      intro x hx; dsimp only [full] at hx; rw [simulateQ_run_query_inr] at hx
      simp only [support_bind, Set.mem_iUnion] at hx; rcases hx with ⟨y, hy, hx'⟩
      rcases hStep gq s hInv hRo.1 hRecv.1 hBad y hy with ⟨hInv', hRoL, hRecvL, hBad'⟩
      exact ih y.1 _ _ (hCRo y.1) (hCRecv y.1) y.2 hInv'
        (le_trans (Nat.add_le_add_right hRoL _) hRo.2)
        (le_trans (Nat.add_le_add_right hRecvL _) hRecv.2) hBad' x hx'

theorem evalDist_simulateQ_sendLatchedStage_qb_runInv_le_of_step_or_abort_or_won1Key
    (S : Setup) (P : Primitives) (secb : Bool) (maxRo maxRecv : ℕ)
    (Inv : AuthSendLatchedState S → AuthSendLatchedState S → Prop)
    (badSend : AuthSendLatchedState S → Bool) (hAgree : ∀ s35 s3, Inv s35 s3 →
      AuthAdvLatchedAgreeOffRo s35.toAuthAdvLatchedState s3.toAuthAdvLatchedState)
    (hBadMono : ∀ (q : AuthQuery S) (s3 : AuthSendLatchedState S),
      ValidAuthHybridRunInv S P s3.hyb →
      s3.adv.advRoLog.length + authRoStepInc q ≤ maxRo →
      s3.adv.respRecs.length + authRecvStepInc q ≤ maxRecv → badSend s3 = true →
      ∀ y ∈ support ((pqxdhAuthSendLatchedStageImpl1Key .g3 S P q).run s3), badSend y.2 = true)
    (hStep : ∀ (q : AuthQuery S) (s35 s3 : AuthSendLatchedState S),
      Inv s35 s3 → ValidAuthHybridRunInv S P s3.hyb →
      isAuthG3Abort P s3.hyb = false → s3.hyb.base.hasWonAuth = false → badSend s3 = false →
      s3.adv.advRoLog.length + authRoStepInc q ≤ maxRo →
      s3.adv.respRecs.length + authRecvStepInc q ≤ maxRecv →
      RelProbUpToBad (fun y35 y3 => (y35.1 = y3.1 ∧ Inv y35.2 y3.2) ∨
          (isAuthG3Abort P y35.2.hyb = true ∧ isAuthG3Abort P y3.2.hyb = true))
        (fun y3 => badSend y3.2)
        ((pqxdhAuthSendLatchedStageImpl1Key .g3_5 S P q).run s35)
        ((pqxdhAuthSendLatchedStageImpl1Key .g3 S P q).run s3))
    (oa : OracleComp (unifSpec + authSpec S) Bool) (fuelRo fuelRecv : ℕ)
    (hQbRo : IsQueryBoundP oa isAuthRoQuery fuelRo)
    (hQbRecv : IsQueryBoundP oa isAuthRecvQuery fuelRecv) (s35 s3 : AuthSendLatchedState S)
    (hInv : Inv s35 s3) (hRunInv : ValidAuthHybridRunInv S P s3.hyb)
    (hRoBudget : s3.adv.advRoLog.length + fuelRo ≤ maxRo)
    (hRecvBudget : s3.adv.respRecs.length + fuelRecv ≤ maxRecv) :
    let full35 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthSendLatchedState S) ProbComp) + pqxdhAuthSendLatchedStageImpl1Key .g3_5 S P
    let full3 := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthSendLatchedState S) ProbComp) + pqxdhAuthSendLatchedStageImpl1Key .g3 S P
    let full3F := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthSendLatchedState S) ProbComp) + pqxdhAuthSendLatchedFrozenG3Impl1Key S P
    let fin : Bool × AuthSendLatchedState S → ProbComp Bool :=
      fun p => finalizeAuthKosk S P secb p.1 p.2.hyb
    𝒟[(simulateQ full35 oa).run s35 >>= fin] {true} ≤
      𝒟[(simulateQ full3 oa).run s3 >>= fin] {true} +
      𝒟[(simulateQ full3F oa).run s3 >>= fun p => pure (badSend p.2)] {true} ∧
    𝒟[(simulateQ full3 oa).run s3 >>= fin] {true} ≤
      𝒟[(simulateQ full35 oa).run s35 >>= fin] {true} +
      𝒟[(simulateQ full3F oa).run s3 >>= fun p => pure (badSend p.2)] {true} := by
  intro full35 full3 full3F fin
  have hMonoFrStep : ∀ (q : AuthQuery S) (s : AuthSendLatchedState S),
      ValidAuthHybridRunInv S P s.hyb →
      s.adv.advRoLog.length + authRoStepInc q ≤ maxRo →
      s.adv.respRecs.length + authRecvStepInc q ≤ maxRecv → badSend s = true →
      ∀ y ∈ support ((pqxdhAuthSendLatchedFrozenG3Impl1Key S P q).run s),
        ValidAuthHybridRunInv S P y.2.hyb ∧
        y.2.adv.advRoLog.length ≤ s.adv.advRoLog.length + authRoStepInc q ∧
        y.2.adv.respRecs.length ≤ s.adv.respRecs.length + authRecvStepInc q ∧ badSend y.2 = true := by
    intro q s hR hRo hRec hB y hy
    by_cases hW : s.hyb.base.hasWonAuth = true
    · simp only [pqxdhAuthSendLatchedFrozenG3Impl1Key, freezeImpl, StateT.run_bind, StateT.run_get,
        hW, ↓reduceIte, pure_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact ⟨hR, Nat.le_add_right _ _, Nat.le_add_right _ _, hB⟩
    · have hWF : s.hyb.base.hasWonAuth = false := Bool.eq_false_iff.mpr hW
      simp only [pqxdhAuthSendLatchedFrozenG3Impl1Key, freezeImpl, StateT.run_bind, StateT.run_get,
        hWF, Bool.false_eq_true, ↓reduceIte, pure_bind] at hy
      exact ⟨validRunInv_send1Key .g3 P q s hR hy,
        (advRoLog_length_send1Key .g3 P q s y hy).le,
        (respRecs_length_send1Key .g3 P q s y hy).le, hBadMono q s hR hRo hRec hB y hy⟩
  have hAbortBoth : ∀ (oa1 oa2 : OracleComp (unifSpec + authSpec S) Bool)
      (st1 st2 : AuthSendLatchedState S),
      isAuthG3Abort P st1.hyb = true → isAuthG3Abort P st2.hyb = true →
      𝒟[(simulateQ full35 oa1).run st1 >>= fin] = 𝒟[(simulateQ full3 oa2).run st2 >>= fin] := by
    intro oa1 oa2 st1 st2 h1 h2
    exact (evalDist_simulateQ_eq_uniformBool_of_bad_preserved
        (fun s : AuthSendLatchedState S => isAuthG3Abort P s.hyb)
        (pqxdhAuthSendLatchedStageImpl1Key .g3_5 S P) (isAuthG3Abort_mono_send1Key .g3_5 P) fin
        (fun a s hAb => evalDist_finalizeAuthKosk_of_isAuthG3Abort P secb a s.hyb hAb) oa1 st1 h1).trans
      (evalDist_simulateQ_eq_uniformBool_of_bad_preserved
        (fun s : AuthSendLatchedState S => isAuthG3Abort P s.hyb)
        (pqxdhAuthSendLatchedStageImpl1Key .g3 S P) (isAuthG3Abort_mono_send1Key .g3 P) fin
        (fun a s hAb => evalDist_finalizeAuthKosk_of_isAuthG3Abort P secb a s.hyb hAb) oa2 st2 h2).symm
  induction oa using OracleComp.inductionOn generalizing s35 s3 fuelRo fuelRecv with
  | pure b' =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, fin]
    rw [finalizeAuthKosk_eq_of_latchedAgreeOffRo P secb b' (hAgree s35 s3 hInv)]
    exact ⟨le_self_add, le_self_add⟩
  | query_bind q mx ih =>
    by_cases hAb : isAuthG3Abort P s3.hyb = true
    · have hAb35 : isAuthG3Abort P s35.hyb = true := by
        rw [isAuthG3Abort_eq_of_latchedAgreeOffRo P (hAgree s35 s3 hInv), hAb]
      rw [hAbortBoth _ _ s35 s3 hAb35 hAb]; exact ⟨le_self_add, le_self_add⟩
    · have hAbF : isAuthG3Abort P s3.hyb = false := Bool.eq_false_iff.mpr hAb
      by_cases hWon : s3.hyb.base.hasWonAuth = true
      · have hAg := hAgree s35 s3 hInv
        have hWon35 : s35.hyb.base.hasWonAuth = true := by
          change s35.toAuthAdvLatchedState.adv.hyb.base.hasWonAuth = true; rw [hAg]; exact hWon
        have hEq : 𝒟[(simulateQ full35 (liftM (OracleSpec.query q) >>= mx)).run s35 >>= fin] =
            𝒟[(simulateQ full3 (liftM (OracleSpec.query q) >>= mx)).run s3 >>= fin] := by
          rw [evalDist_simulateQ_sendLatchedStage_of_hasWonAuth1Key .g3_5 S P secb _ s35 hWon35,
              evalDist_simulateQ_sendLatchedStage_of_hasWonAuth1Key .g3 S P secb _ s3 hWon,
              isAuthG3Abort_eq_of_latchedAgreeOffRo P hAg]
        rw [hEq]; exact ⟨le_self_add, le_self_add⟩
      · have hWonF : s3.hyb.base.hasWonAuth = false := Bool.eq_false_iff.mpr hWon
        by_cases hb : badSend s3 = true
        · have hOne : 𝒟[(simulateQ full3F (liftM (OracleSpec.query q) >>= mx)).run s3 >>=
              fun p => pure (badSend p.2)] {true} = 1 := by
            rw [evalDist_bind_true_eq_probExpect]
            refine probExpect_eq_const_of_support _ _ 1 (fun x hx => ?_)
            rw [simulateQ_bad_mono_qb1Key (pqxdhAuthSendLatchedFrozenG3Impl1Key S P) maxRo maxRecv
              (fun st => ValidAuthHybridRunInv S P st.hyb) (fun st => st.adv.advRoLog.length)
              (fun st => st.adv.respRecs.length) badSend hMonoFrStep _
              fuelRo fuelRecv hQbRo hQbRecv s3 hRunInv hRoBudget hRecvBudget hb x hx]; simp
          rw [hOne]
          exact ⟨le_trans MeasureTheory.prob_le_one le_add_self,
                 le_trans MeasureTheory.prob_le_one le_add_self⟩
        · have hbF : badSend s3 = false := Bool.eq_false_iff.mpr hb
          rcases q with uq | gq
          · rcases hQbRo with ⟨_, hCRo⟩; rcases hQbRecv with ⟨_, hCRecv⟩
            dsimp only [full35, full3, full3F]
            rw [simulateQ_run_query_inl, simulateQ_run_query_inl, simulateQ_run_query_inl,
                bind_assoc, bind_assoc, bind_assoc]
            exact RelProbUpToBad.evalDist_bind_step_le
              (RelProbUpToBad.bind_same (liftM (unifSpec.query uq)) (fun _ =>
                RelProbUpToBad.of_pure (R := fun x y : _ => x = y) (bad := fun _ => false) rfl))
              (fun u => (simulateQ full35 (mx u)).run s35 >>= fin)
              (fun u => (simulateQ full3 (mx u)).run s3 >>= fin)
              (fun u => (simulateQ full3F (mx u)).run s3 >>= fun p => pure (badSend p.2))
              (fun _ h => nomatch h)
              (fun _ u6 hEq _ => hEq ▸ ih u6 fuelRo fuelRecv (hCRo u6) (hCRecv u6)
                s35 s3 hInv hRunInv hRoBudget hRecvBudget)
          · rcases hQbRo with ⟨hRoG, hCRo⟩; rcases hQbRecv with ⟨hRecvG, hCRecv⟩
            have hRo := authRoStepInc_le_of_queryGuard gq hRoG hRoBudget
            have hRecv := authRecvStepInc_le_of_queryGuard gq hRecvG hRecvBudget
            dsimp only [full35, full3, full3F]
            rw [simulateQ_run_query_inr, simulateQ_run_query_inr, simulateQ_run_query_inr,
                show (pqxdhAuthSendLatchedFrozenG3Impl1Key S P gq).run s3 =
                  (pqxdhAuthSendLatchedStageImpl1Key .g3 S P gq).run s3 by
                  simp [pqxdhAuthSendLatchedFrozenG3Impl1Key, freezeImpl, StateT.run_bind,
                    StateT.run_get, hWonF],
                bind_assoc, bind_assoc, bind_assoc]
            refine RelProbUpToBad.evalDist_bind_step_le
              (RelProbUpToBad.restrict_support_right
                (hStep gq s35 s3 hInv hRunInv hAbF hWonF hbF hRo.1 hRecv.1))
              (fun y35 => (simulateQ full35 (mx y35.1)).run y35.2 >>= fin)
              (fun y3 => (simulateQ full3 (mx y3.1)).run y3.2 >>= fin)
              (fun y3 => (simulateQ full3F (mx y3.1)).run y3.2 >>= fun p => pure (badSend p.2))
              (fun y3 hyb => by
                rcases of_decide_eq_true hyb with ⟨hBadY, hy3Sup⟩
                rw [evalDist_bind_true_eq_probExpect]
                refine probExpect_eq_const_of_support _ _ 1 (fun x hx => ?_)
                rw [simulateQ_bad_mono_qb1Key (pqxdhAuthSendLatchedFrozenG3Impl1Key S P) maxRo maxRecv
                  (fun st => ValidAuthHybridRunInv S P st.hyb) (fun st => st.adv.advRoLog.length)
                  (fun st => st.adv.respRecs.length) badSend hMonoFrStep (mx y3.1) _ _
                  (hCRo y3.1) (hCRecv y3.1) y3.2 (validRunInv_send1Key .g3 P gq s3 hRunInv hy3Sup)
                  (by rw [advRoLog_length_send1Key .g3 P gq s3 y3 hy3Sup]; exact hRo.2)
                  (by rw [respRecs_length_send1Key .g3 P gq s3 y3 hy3Sup]; exact hRecv.2)
                  hBadY x hx]; simp)
              (fun y35 y3 ⟨hDisj, hy3Sup⟩ _ => ?_)
            rcases hDisj with ⟨hrEq, hInv'⟩ | ⟨hAb35', hAb3'⟩
            · rw [hrEq]
              exact ih y3.1 _ _ (hCRo y3.1) (hCRecv y3.1) y35.2 y3.2 hInv'
                (validRunInv_send1Key .g3 P gq s3 hRunInv hy3Sup)
                (by rw [advRoLog_length_send1Key .g3 P gq s3 y3 hy3Sup]; exact hRo.2)
                (by rw [respRecs_length_send1Key .g3 P gq s3 y3 hy3Sup]; exact hRecv.2)
            · rw [hAbortBoth _ _ y35.2 y3.2 hAb35' hAb3']; exact ⟨le_self_add, le_self_add⟩

theorem prob_respEkCollLatched_sendLatchedFrozen_le1Key
    (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    let fullFr := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthSendLatchedState S) ProbComp) + pqxdhAuthSendLatchedFrozenG3Impl1Key S P
    (𝒟[($ᵗ Bool : ProbComp Bool) >>= fun secb =>
      (simulateQ fullFr A.1.run).run (AuthSendLatchedState.empty S secb) >>= fun p =>
        pure p.2.respEkCollLatched] {true}).toReal ≤
    (S.N_send_tot : ℝ) * (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 250 := by
  intro fullFr
  have hStepColl : ∀ (maxRecv : ℕ) (q : AuthQuery S) (s : AuthSendLatchedState S),
      s.respEkCollLatched = false → s.adv.respRecs.length ≤ maxRecv →
      𝒟[(pqxdhAuthSendLatchedStageImpl1Key .g3 S P q).run s >>= fun y =>
          pure y.2.respEkCollLatched] {true} ≤
        (authSendStepInc q : ℝ≥0∞) * (maxRecv : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec := by
    intro maxRecv q s hFalse hRecvLen
    cases q with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      simp only [authSendStepInc, Nat.cast_one, one_mul]
      refine le_trans ?_
        (evalDist_sampleScalar32_latchRespEkCollAtSend_le_of_length_le P hP s.adv.respRecs maxRecv hRecvLen)
      change 𝒟[((pqxdhAuthAdvLatchedStageImpl1Key .g3 S P _).run s.toAuthAdvLatchedState >>=
        fun p => pure (wrapSendLatched P s p)) >>= fun y => pure y.2.respEkCollLatched] {true} ≤ _
      first
      | rw [pqxdhAuthAdvLatchedStageImpl_send_run_eq1Key .g3 P u (.inl i) bundle m0 m1]
      | rw [pqxdhAuthAdvLatchedStageImpl_send_run_eq1Key .g3 P u (.inr i) bundle m0 m1]
      simp only [wrapSendLatched, bind_assoc, pure_bind, hFalse, Bool.true_and]
      split_ifs
      · simp
      · simp
      · simpa [bind_assoc] using evalDist_runAuthHybridSendLatched_latchRespEkCollSendStep_le .g3 P
          _ u bundle m0 m1 s.toAuthAdvLatchedState rfl rfl rfl rfl
    | _ =>
      rw [evalDist_bind_pure_eq_zero_of_support_false]; · exact zero_le
      intro y hy
      simp only [pqxdhAuthSendLatchedStageImpl1Key, StateT.run_mk, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff] at hy
      rcases hy with ⟨_, _, rfl⟩; exact hFalse
  have hSimColl : ∀ {α : Type} (maxRecv : ℕ) (oa : OracleComp (unifSpec + authSpec S) α)
      (fuelSend fuelRecv : ℕ) (hQbSend : IsQueryBoundP oa isAuthSendQuery fuelSend)
      (hQbRecv : IsQueryBoundP oa isAuthRecvQuery fuelRecv) (s : AuthSendLatchedState S)
      (hRecvBudget : s.adv.respRecs.length + fuelRecv ≤ maxRecv),
      let fullSend := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthSendLatchedState S) ProbComp) + pqxdhAuthSendLatchedStageImpl1Key .g3 S P
      𝒟[(simulateQ fullSend oa).run s >>= fun p => pure p.2.respEkCollLatched] {true} ≤
        𝒟[(pure s.respEkCollLatched : ProbComp Bool)] {true} +
        (fuelSend : ℝ≥0∞) * (maxRecv : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec := by
    intro α maxRecv oa fuelSend fuelRecv hQbSend hQbRecv s hRecvBudget fullSend
    induction oa using OracleComp.inductionOn generalizing s fuelSend fuelRecv with
    | pure _ => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact le_self_add
    | query_bind q mx ih =>
      by_cases hBad : s.respEkCollLatched = true
      · rw [show 𝒟[(pure s.respEkCollLatched : ProbComp Bool)] {true} = 1 by simp [hBad]]
        exact le_trans MeasureTheory.prob_le_one le_self_add
      · have hFalse : s.respEkCollLatched = false := Bool.eq_false_iff.mpr hBad
        have hZero : 𝒟[(pure s.respEkCollLatched : ProbComp Bool)] {true} = 0 := by simp [hFalse]
        rw [hZero, zero_add]; rw [isQueryBoundP_query_bind_iff] at hQbSend hQbRecv
        rcases q with uq | gq
        · rcases hQbSend with ⟨_, hCS⟩; rcases hQbRecv with ⟨_, hCR⟩
          simp only [isAuthSendQuery, ↓reduceIte] at hCS; simp only [isAuthRecvQuery, ↓reduceIte] at hCR
          dsimp only [fullSend]
          rw [simulateQ_run_query_inl, bind_assoc, evalDist_bind_true_eq_probExpect_gen]
          refine probExpect_const_le_of_support _ _ _ (fun u _ => ?_)
          have hIH := ih u fuelSend fuelRecv (hCS u) (hCR u) s hRecvBudget
          rwa [hZero, zero_add] at hIH
        · rcases hQbSend with ⟨hSG, hCS⟩; rcases hQbRecv with ⟨hRG, hCR⟩
          have hRecv := authRecvStepInc_le_of_queryGuard gq hRG hRecvBudget
          let fuelSend' := if isAuthSendQuery (Sum.inr gq) then fuelSend - 1 else fuelSend
          let mStep := (pqxdhAuthSendLatchedStageImpl1Key .g3 S P gq).run s
          dsimp only [fullSend]
          rw [simulateQ_run_query_inr, bind_assoc, evalDist_bind_true_eq_probExpect_gen]
          calc probExpect mStep (fun y =>
                𝒟[(simulateQ fullSend (mx y.1)).run y.2 >>= fun p => pure p.2.respEkCollLatched] {true})
              ≤ probExpect mStep (fun y =>
                  𝒟[(pure y.2.respEkCollLatched : ProbComp Bool)] {true} +
                  (fuelSend' : ℝ≥0∞) * (maxRecv : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec) :=
                probExpect_mono_of_support mStep _ _ (fun y hy =>
                  ih y.1 fuelSend' _ (hCS y.1) (hCR y.1) y.2
                    (by rw [respRecs_length_send1Key .g3 P gq s y hy]; exact hRecv.2))
            _ ≤ probExpect mStep (fun y => 𝒟[(pure y.2.respEkCollLatched : ProbComp Bool)] {true}) +
                probExpect mStep (fun _ =>
                  (fuelSend' : ℝ≥0∞) * (maxRecv : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec) :=
                probExpect_add_le mStep _ _ _ (fun _ => le_rfl)
            _ = 𝒟[mStep >>= fun y => pure y.2.respEkCollLatched] {true} +
                (fuelSend' : ℝ≥0∞) * (maxRecv : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec := by
                rw [← evalDist_bind_true_eq_probExpect, probExpect_const]
            _ ≤ (authSendStepInc gq : ℝ≥0∞) * (maxRecv : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec +
                (fuelSend' : ℝ≥0∞) * (maxRecv : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec := by
                gcongr; exact hStepColl maxRecv gq s hFalse (by have := hRecv.1; omega)
            _ = (fuelSend : ℝ≥0∞) * (maxRecv : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec := by
                rw [← add_mul, ← add_mul, ← Nat.cast_add, authSendStepInc_add_fuel_eq_of_queryGuard gq hSG]
  have hEnn : 𝒟[($ᵗ Bool : ProbComp Bool) >>= fun secb =>
        (simulateQ fullFr A.1.run).run (AuthSendLatchedState.empty S secb) >>= fun p =>
          pure p.2.respEkCollLatched] {true} ≤
      (S.N_send_tot : ℝ≥0∞) * (S.N_recv_tot : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec := by
    rw [evalDist_bind_true_eq_probExpect_gen]
    refine probExpect_const_le_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
    have hFrLe := evalDist_simulateQ_bad_freeze_le_unfrozen
      (fun s : AuthSendLatchedState S => s.hyb.base.hasWonAuth) (fun _ : AuthQuery S => AuthResponse.noneResp)
      (pqxdhAuthSendLatchedStageImpl1Key .g3 S P) AuthSendLatchedState.respEkCollLatched
      (fun q st x hx hB => respEkCollLatched_mono_send1Key .g3 P q st hB x hx)
      A.1.run (AuthSendLatchedState.empty S secb)
    have hUnfLe := hSimColl S.N_recv_tot A.1.run S.N_send_tot S.N_recv_tot
      (QueryBounded.auth_send A.2) (QueryBounded.auth_recv A.2) (AuthSendLatchedState.empty S secb)
      (by simp [AuthSendLatchedState.empty, AuthAdvLatchedState.empty, AuthAdvCutoffState.empty])
    have hZ : 𝒟[(pure (AuthSendLatchedState.empty S secb).respEkCollLatched : ProbComp Bool)] {true} = 0 := by
      simp [AuthSendLatchedState.respEkCollLatched_empty]
    rw [hZ, zero_add] at hUnfLe; exact le_trans hFrLe hUnfLe
  have hRhs : (S.N_send_tot : ℝ≥0∞) * (S.N_recv_tot : ℝ≥0∞) * ENNReal.ofReal Pfixed_pk_ec =
      ENNReal.ofReal ((S.N_send_tot : ℝ) * (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 250) := by
    rw [show (S.N_send_tot : ℝ) * (S.N_recv_tot : ℝ) / (2 : ℝ) ^ 250 =
        (S.N_send_tot : ℝ) * (S.N_recv_tot : ℝ) * Pfixed_pk_ec by unfold Pfixed_pk_ec; ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hRhs] at hEnn
  have hReal := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hEnn
  rwa [ENNReal.toReal_ofReal (by positivity)] at hReal

private theorem pqxdhAuthFgLatchedImpl1Key_initPrin_run_eq {S : Setup} (P : Primitives)
    (u : Fin S.N_id) (hst : AuthFgCutoffState S) :
    (pqxdhAuthFgLatchedImpl1Key S P (.initPrin u)).run hst = (do
      let (resp, h') ←
        (pqxdhAuthHybridKoskImpl1Key .g3 true false S P (.initPrin u)).run (mkG3Hybrid hst.base)
      return (resp, { hst with base := h'.base })) := by
  rw [pqxdhAuthFgLatchedImpl1Key_initPrin, ← pqxdhAuthImpl1KeyG_true_true]
  unfold liftAuthFgBase pqxdhAuthHybridKoskImpl1Key liftAuthBase mkG3Hybrid pqxdhAuthImpl1KeyG
  simp [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
    StateT.run_pure, bind_assoc, pure_bind, map_eq_bind_pure_comp]

private theorem map_projSendToFg_g3_1Key (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (q : AuthQuery S) (s : AuthSendLatchedState S)
    (hWon : s.hyb.base.hasWonAuth = false) :
    Prod.map id projSendToFg <$> ((pqxdhAuthSendLatchedStageImpl1Key .g3 S P q).run s) =
      (pqxdhAuthFgLatchedImpl1Key S P q).run (projSendToFg s) := by
  have hClearHyb : ∀ (hst : AuthHybridState S), hst.base.hasWonAuth = false →
      Prod.map id (fun h : AuthHybridState S => clearAuthWon h.base) <$>
        (pqxdhAuthHybridKoskImpl1Key .g3 true true S P q).run hst =
      Prod.map id AuthHybridState.base <$>
        (pqxdhAuthHybridKoskImpl1Key .g3 true false S P q).run (mkG3Hybrid hst.base) := by
    intro hst hW
    have hComp : (Prod.map (α₁ := (authSpec S).Range q) id
        (fun h : AuthHybridState S => clearAuthWon h.base)) =
        fun a => Prod.map id clearAuthWon (Prod.map id AuthHybridState.base a) := by
      funext ⟨_, _⟩; rfl
    rw [hComp, ← Functor.map_map, map_base_pqxdhAuthHybridKoskImpl_g3_1Key S P hP q hst,
        ← map_base_pqxdhAuthHybridKoskImpl_g3_1Key S P hP q (mkG3Hybrid hst.base),
        Functor.map_map, ← hComp]
    by_cases hInit : ∃ u, q = .initPrin u
    · rcases hInit with ⟨u, rfl⟩
      unfold pqxdhAuthHybridKoskImpl1Key liftAuthBase pqxdhAuthImpl1KeyG mkG3Hybrid
      simp only [hW, Bool.and_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      split_ifs
      · simp only [StateT.run_pure, map_eq_bind_pure_comp, pure_bind, Function.comp_def,
          Prod.map, id_eq, clearAuthWon_of_hasWonAuth_false _ hW]
      · simp [clearAuthWon, map_eq_bind_pure_comp, Prod.map]
    · have hNe : ∀ u, q ≠ .initPrin u := fun u h => hInit ⟨u, h⟩
      rw [pqxdhAuthHybridKoskImpl1Key_eq_of_ne_initPrin .g3 true true S P q hNe,
          pqxdhAuthHybridKoskImpl1Key_eq_of_ne_initPrin .g3 true false S P q hNe]
      exact map_clearAuthWon_pqxdhAuthHybridKoskImpl_g3_mkG3Hybrid S P hP q hst.base hW
  have hMapF : ∀ (f : AuthState S → AuthFgCutoffState S),
      ((pqxdhAuthHybridKoskImpl1Key .g3 true true S P q).run s.adv.hyb >>= fun p =>
        pure (p.1, f (clearAuthWon p.2.base))) =
      ((pqxdhAuthHybridKoskImpl1Key .g3 true false S P q).run (mkG3Hybrid s.adv.hyb.base) >>= fun p =>
        pure (p.1, f p.2.base)) := fun f => by
    have h1 : ∀ {m : ProbComp (AuthResponse × AuthHybridState S)} (g : AuthHybridState S → AuthState S),
        (m >>= fun p => pure (p.1, f (g p.2))) = Prod.map id f <$> (Prod.map id g <$> m) := by
      intro m g; rw [Functor.map_map, map_eq_bind_pure_comp]; rfl
    rw [h1 (fun h => clearAuthWon h.base), h1 AuthHybridState.base, hClearHyb s.adv.hyb hWon]
  have hComp : (Prod.map (α₁ := (authSpec S).Range q) id (projSendToFg (S := S))) =
      fun a => Prod.map id projAdvToFg (Prod.map id AuthSendLatchedState.toAuthAdvLatchedState a) := by
    funext ⟨_, _⟩; rfl
  rw [hComp, ← Functor.map_map, map_toAuthAdvLatchedState_pqxdhAuthSendLatchedStageImpl1Key .g3 S P q s]
  have hBase : clearAuthWon s.adv.hyb.base = s.adv.hyb.base :=
    clearAuthWon_of_hasWonAuth_false s.adv.hyb.base hWon
  cases q with
  | initPrin u =>
    rw [pqxdhAuthFgLatchedImpl1Key_initPrin_run_eq]
    simp only [pqxdhAuthAdvLatchedStageImpl1Key, pqxdhAuthAdvStageImpl1Key, projSendToFg,
      projAdvToFg, AuthAdvLatchedState.toFg, AuthAdvLatchedState.hyb, StateT.run_mk,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq, hBase]
    exact hMapF (fun b => { s.toFg with base := b })
  | recvOPK k j _ msg | recvNoOPK k j _ msg =>
    simp only [pqxdhAuthAdvLatchedStageImpl1Key, pqxdhAuthAdvStageImpl1Key,
      pqxdhAuthFgLatchedImpl1Key, pqxdhAuthFgLatchedImpl, pqxdhAuthFgImpl, projSendToFg,
      projAdvToFg, AuthAdvLatchedState.toFg, AuthAdvLatchedState.hyb, StateT.run_mk,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq, hBase]
    rw [← pqxdhAuthHybridKoskImpl1Key_eq_of_ne_initPrin .g3 true false S P _ (by intro _ h; cases h)]
    exact hMapF (fun b => { s.toFg with
      base := b,
      respRecs := if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
        { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: s.adv.respRecs
      else s.adv.respRecs })
  | _ =>
    simp only [pqxdhAuthAdvLatchedStageImpl1Key, pqxdhAuthAdvStageImpl1Key,
      pqxdhAuthFgLatchedImpl1Key, pqxdhAuthFgLatchedImpl, pqxdhAuthFgImpl, projSendToFg,
      projAdvToFg, AuthAdvLatchedState.toFg, AuthAdvLatchedState.hyb, StateT.run_mk,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq, hBase]
    rw [← pqxdhAuthHybridKoskImpl1Key_eq_of_ne_initPrin .g3 true false S P _ (by intro _ h; cases h)]
    first
    | exact hMapF (fun b => { s.toFg with base := b })
    | exact hMapF (fun b => { s.toFg with base := b, advRoLog := _ :: s.adv.advRoLog })
    | exact hMapF (fun b => { s.toFg with
        base := b,
        latchedDh1 := latchDh1ForPrincipal S P _ s.adv.hyb.base s.adv.advRoLog s.adv.respRecs s.latchedDh1 })

theorem prob_badAuthFgDh3AnyMono_sendLatchedFrozen_le_fgLatched1Key
    (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    let fullFr := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthSendLatchedState S) ProbComp) + pqxdhAuthSendLatchedFrozenG3Impl1Key S P
    (𝒟[($ᵗ Bool : ProbComp Bool) >>= fun secb =>
      (simulateQ fullFr A.1.run).run (AuthSendLatchedState.empty S secb) >>= fun p =>
        pure (badAuthFgDh3AnyMono P b.q_ro p.2.toFg)] {true}).toReal ≤
    (𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
      pure (badAuthFgDh3Any P b.q_ro x.2.2)] {true}).toReal := by
  intro fullFr
  have hFgStep : ∀ (q : AuthQuery S) (hst : AuthFgCutoffState S)
      {y : AuthResponse × AuthFgCutoffState S}
      (hy : y ∈ support ((pqxdhAuthFgLatchedImpl1Key S P q).run hst)),
      (ValidAuthKeyStoresFull S P hst.base → ValidAuthKeyStoresFull S P y.2.base) ∧
      AuthBaseTraceSub hst.base y.2.base ∧
      hst.advRoLog.Sublist y.2.advRoLog ∧ y.2.advRoLog.length = hst.advRoLog.length + authRoStepInc q ∧
      hst.respRecs.Sublist y.2.respRecs ∧ y.2.respRecs.length = hst.respRecs.length + authRecvStepInc q := by
    intro q hst y hy
    cases q <;>
      (first
        | rw [pqxdhAuthFgLatchedImpl1Key_initPrin_run_eq] at hy
        | simp only [pqxdhAuthFgLatchedImpl1Key, pqxdhAuthFgLatchedImpl, pqxdhAuthFgImpl] at hy) <;>
      (simp only [StateT.run_mk, MonadAttach.mem_support_bind, support_pure,
         Set.mem_singleton_iff] at hy
       rcases hy with ⟨⟨_, h'⟩, hh, rfl⟩
       refine ⟨fun hV => validAuthKeyStoresFull_pqxdhAuthHybridKoskImpl1Key .g3 true false P _
           (mkG3Hybrid hst.base) hV hh,
         (authHybridTraceSub_pqxdhAuthHybridKoskImpl1Key .g3 true false P _
           (mkG3Hybrid hst.base) hh).base_sub,
         by simp, by simp [authRoStepInc], by (try split_ifs) <;> simp,
         by dsimp only [authRecvStepInc]; (try split_ifs) <;> simp⟩)
  have hMonoFgStep : ∀ (q : AuthQuery S) (hst : AuthFgCutoffState S),
      ValidAuthKeyStoresFull S P hst.base →
      hst.advRoLog.length + authRoStepInc q ≤ b.q_ro →
      hst.respRecs.length + authRecvStepInc q ≤ S.N_recv_tot →
      badAuthFgDh3AnyMono P b.q_ro hst = true →
      ∀ y ∈ support ((pqxdhAuthFgLatchedImpl1Key S P q).run hst),
        ValidAuthKeyStoresFull S P y.2.base ∧
        y.2.advRoLog.length ≤ hst.advRoLog.length + authRoStepInc q ∧
        y.2.respRecs.length ≤ hst.respRecs.length + authRecvStepInc q ∧
        badAuthFgDh3AnyMono P b.q_ro y.2 = true := by
    intro q hst hKS hRo hRec hBad y hy
    rcases hFgStep q hst hy with ⟨hKS', hSub, hRoSub, hRoLen, hRespSub, hRespLen⟩
    exact ⟨hKS' hKS, hRoLen.le, hRespLen.le,
      badAuthFgDh3AnyMono_mono_of_step P b.q_ro hKS (hKS' hKS) hSub hRoSub (by omega)
        hRespSub (by unfold Setup.N_sess_tot; omega) hBad⟩
  have hSimLe : ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (fuelRo fuelRecv : ℕ)
      (hQbRo : IsQueryBoundP oa isAuthRoQuery fuelRo)
      (hQbRecv : IsQueryBoundP oa isAuthRecvQuery fuelRecv) (s : AuthSendLatchedState S)
      (hKS : ValidAuthKeyStoresFull S P (projSendToFg s).base)
      (hRoB : (projSendToFg s).advRoLog.length + fuelRo ≤ b.q_ro)
      (hRecvB : (projSendToFg s).respRecs.length + fuelRecv ≤ S.N_recv_tot),
      let fullFg := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthFgCutoffState S) ProbComp) + pqxdhAuthFgLatchedImpl1Key S P
      𝒟[(simulateQ fullFr oa).run s >>= fun x => pure (badAuthFgDh3AnyMono P b.q_ro x.2.toFg)] {true} ≤
      𝒟[(simulateQ fullFg oa).run (projSendToFg s) >>= fun x => pure (badAuthFgDh3AnyMono P b.q_ro x.2)]
        {true} := by
    intro α oa fuelRo fuelRecv hQbRo hQbRecv s hKS hRoB hRecvB fullFg
    have hSub : ∀ p : α × AuthSendLatchedState S,
        badAuthFgDh3AnyMono P b.q_ro p.2.toFg = badAuthFgDh3AnyMono P b.q_ro (projSendToFg p.2) :=
      fun _ => rfl
    simp only [hSub]; rw [evalDist_bind_true_eq_probExpect_ite, evalDist_bind_true_eq_probExpect_ite]
    induction oa using OracleComp.inductionOn generalizing s fuelRo fuelRecv with
    | pure _ => simp [simulateQ_pure, probExpect_pure]
    | query_bind q k ih =>
      rcases q with uq | gq
      · rcases hQbRo with ⟨_, hCRo⟩; rcases hQbRecv with ⟨_, hCRecv⟩
        dsimp only [fullFr, fullFg]
        rw [simulateQ_run_query_inl, simulateQ_run_query_inl, probExpect_bind, probExpect_bind]
        exact probExpect_mono_of_support _ _ _ (fun u _ =>
          ih u fuelRo fuelRecv (hCRo u) (hCRecv u) s hKS hRoB hRecvB)
      · cases hWon : s.hyb.base.hasWonAuth
        · rcases hQbRo with ⟨hRoG, hCRo⟩; rcases hQbRecv with ⟨hRecvG, hCRecv⟩
          have hRo := authRoStepInc_le_of_queryGuard gq hRoG hRoB
          have hRecv := authRecvStepInc_le_of_queryGuard gq hRecvG hRecvB
          dsimp only [fullFr, fullFg]
          rw [simulateQ_run_query_inr, simulateQ_run_query_inr, probExpect_bind, probExpect_bind,
              show (pqxdhAuthSendLatchedFrozenG3Impl1Key S P gq).run s =
                (pqxdhAuthSendLatchedStageImpl1Key .g3 S P gq).run s by
                simp [pqxdhAuthSendLatchedFrozenG3Impl1Key, freezeImpl, StateT.run_bind,
                  StateT.run_get, pure_bind, hWon],
              ← map_projSendToFg_g3_1Key S P hP gq s hWon, probExpect_map]
          refine probExpect_mono_of_support _ _ _ (fun x hx => ?_)
          have hy : (x.1, projSendToFg x.2) ∈
              support ((pqxdhAuthFgLatchedImpl1Key S P gq).run (projSendToFg s)) := by
            rw [← map_projSendToFg_g3_1Key S P hP gq s hWon, support_map]; exact ⟨x, hx, rfl⟩
          rcases hFgStep gq (projSendToFg s) hy with ⟨hKS', _, _, hRoLen, _, hRespLen⟩
          exact ih x.1 _ _ (hCRo x.1) (hCRecv x.1) x.2 (hKS' hKS)
            (by rw [hRoLen]; exact hRo.2) (by rw [hRespLen]; exact hRecv.2)
        · cases hBad : badAuthFgDh3AnyMono P b.q_ro (projSendToFg s)
          · refine le_of_eq_of_le (FgGapDh.probExpect_eq_zero_of_support _ _ (fun x hx => ?_)) zero_le
            have hst := simulateQ_freezeImpl_mem_support_of_true
              (fun st : AuthSendLatchedState S => st.hyb.base.hasWonAuth)
              (fun _ : AuthQuery S => AuthResponse.noneResp)
              (pqxdhAuthSendLatchedStageImpl1Key .g3 S P) _ s hWon x hx
            simp [hst, hBad]
          · refine (probExpect_const_le_of_support _ _ 1 (fun _ _ => by split_ifs <;> simp)).trans
              (FgGapDh.le_probExpect_const_of_support _ _ 1 (fun x hx => ?_))
            simp [simulateQ_bad_mono_qb1Key (pqxdhAuthFgLatchedImpl1Key S P) b.q_ro S.N_recv_tot
              (fun st => ValidAuthKeyStoresFull S P st.base) (fun st => st.advRoLog.length)
              (fun st => st.respRecs.length) (badAuthFgDh3AnyMono P b.q_ro) hMonoFgStep
              _ fuelRo fuelRecv hQbRo hQbRecv (projSendToFg s) hKS hRoB hRecvB hBad x hx]
  have hLe1 : 𝒟[($ᵗ Bool : ProbComp Bool) >>= fun secb =>
        (simulateQ fullFr A.1.run).run (AuthSendLatchedState.empty S secb) >>= fun p =>
          pure (badAuthFgDh3AnyMono P b.q_ro p.2.toFg)] {true} ≤
      𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
        pure (badAuthFgDh3AnyMono P b.q_ro x.2.2)] {true} := by
    unfold runAuthFgLatchedSim1Key; simp only [bind_assoc, pure_bind]
    refine evalDist_bind_true_mono_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
    rw [show AuthFgCutoffState.empty S secb = projSendToFg (AuthSendLatchedState.empty S secb) from rfl]
    exact hSimLe A.1.run b.q_ro S.N_recv_tot (QueryBounded.auth_ro A.2) (QueryBounded.auth_recv A.2)
      (AuthSendLatchedState.empty S secb) (validAuthHybridRunInv_empty S P secb).1
      (by simp [projSendToFg_empty, AuthFgCutoffState.empty])
      (by simp [projSendToFg_empty, AuthFgCutoffState.empty])
  have hLe2 : 𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
        pure (badAuthFgDh3AnyMono P b.q_ro x.2.2)] {true} ≤
      𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
        pure (badAuthFgDh3Any P b.q_ro x.2.2)] {true} := by
    rw [evalDist_bind_true_eq_probExpect, evalDist_bind_true_eq_probExpect]
    refine probExpect_mono_of_support _ _ _ (fun x _ => ?_)
    cases hM : badAuthFgDh3AnyMono P b.q_ro x.2.2
    · simp
    · rw [badAuthFgDh3AnyMono_imp_badAuthFgDh3Any P b.q_ro x.2.2 hM]
  exact (ENNReal.toReal_le_toReal (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_ne_top _ _)).mpr (le_trans hLe1 hLe2)

end Proofs.SignalPqxdh.Security

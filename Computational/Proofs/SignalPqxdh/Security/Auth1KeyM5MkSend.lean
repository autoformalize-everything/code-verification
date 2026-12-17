/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5CkSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.SaltKey -- proof-setup: allow-public-import

/-!
# M5 Auth Hop `G3.7_send → G3.8_send`: `PrfMsgKeys` on Ideal Send Sessions

**Checked by Lean.** Proves the `PrfMsgKeys` hybrid hop on persisted-RO M5 states:

- `prfMkSendReductionAuth1Key`: explicit `PrfMsgKeysAdv` (`q_prf := S.N_recv_tot + 1`,
  `q_prim := primQueryBudget S b`).
- `prfMkSendReductionAuth1Key_bounded`: query-budget compliance.
- `authM5_hop_G3_7_G3_8_le`:
  `|authM5Adv .g3_7_send S P A.1 - authM5Adv .g3_8_send S P A.1| ≤
    2 * (S.N_send_tot : ℝ) * (PrfMsgKeys P (prfMkSendReductionAuth1Key S b A)).toReal`.

Also provides the reusable stateful challenger-oracle lifting lemmas
`simulateQ_liftTarget_stateless_m5` and `simulateQ_runWithChalStepM5_stateT`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh
open OracleSpec OracleComp ENNReal MeasureTheory

namespace Proofs.SignalPqxdh.Security

/-! ## Reusable `StateT` challenger-oracle lifting lemmas -/

private theorem bind_congr_of_support {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (mx : OracleComp spec α) (f g : α → OracleComp spec β)
    (h : ∀ x ∈ support mx, f x = g x) : mx >>= f = mx >>= g := by
  induction mx using OracleComp.inductionOn with
  | pure a => rw [pure_bind, pure_bind]; exact h a (by simp)
  | query_bind q k ih =>
    simp only [bind_assoc]
    exact bind_congr fun u => ih u (fun x hx => h x (by simp; exact ⟨u, hx⟩))

private theorem validAuthM5_cacheAuthAdvKeysM5 {S : Setup} (P : Primitives) (mst : AuthM5State S)
    (h : ValidAuthM5 S P mst) : ValidAuthM5 S P (cacheAuthAdvKeysM5 P mst) :=
  ⟨h.validEc, h.sess_le, h.ideal_le, h.sentOPK_le, h.sentNoOPK_le, h.validKem⟩

private theorem advKeys_map_eq_self_of_valid (P : Primitives)
    (l : List (Bytes × Bytes)) (h : ValidAdvKeysPow8 P l) :
    l.map (fun (_, pk) => (P.pow8 pk, pk)) = l := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have h1 := h e (List.mem_cons_self ..)
    rcases e with ⟨p8, pk⟩
    simp only [List.map_cons, ← h1, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem cacheAuthAdvKeysM5_eq_self_of_valid {S : Setup} (P : Primitives)
    (mst : AuthM5State S) (h : ValidAdvKeysPow8 P mst.hyb.base.advKeys) :
    cacheAuthAdvKeysM5 P mst = mst := by
  unfold cacheAuthAdvKeysM5
  have hMap := advKeys_map_eq_self_of_valid P mst.hyb.base.advKeys h
  cases mst with | mk hyb _ _ => cases hyb with | mk base _ _ _ => dsimp only at hMap ⊢; rw [hMap]

/-- Lifting a stateless challenger oracle `chalImpl : QueryImpl CSpec ProbComp` into
    `StateT CSt ProbComp` preserves the state `cst` verbatim. -/
theorem simulateQ_liftTarget_stateless_m5
    {Chal : Type} {CSpec : OracleSpec Chal} {CSt α : Type}
    (P : Primitives) (chalImpl : QueryImpl CSpec ProbComp)
    (oa : OracleComp (PrimBaseSpec + CSpec) α) (cst : CSt) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) +
        chalImpl.liftTarget (StateT CSt ProbComp)) oa).run cst =
      (·, cst) <$> simulateQ (primBaseImpl P + chalImpl) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q mx ih =>
    simp only [simulateQ_bind, StateT.run_bind, map_bind]
    rcases q with pq | cq <;> (
      simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
        OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
        StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
      exact bind_congr ih)

/-- Evaluating `embedPrim oc` under a stateless challenger `primBaseImpl P + chalImpl`. -/
theorem simulateQ_embedPrim {Chal : Type} {CSpec : OracleSpec Chal} {α : Type}
    (P : Primitives) (chalImpl : QueryImpl CSpec ProbComp)
    (oc : OracleComp PrimBaseSpec α) :
    simulateQ (primBaseImpl P + chalImpl) (embedPrim oc) =
      simulateQ (primBaseImpl P) oc := by
  induction oc using OracleComp.inductionOn with
  | pure a => rw [embedPrim_pure]; simp only [simulateQ_pure]
  | query_bind q mx ih =>
    rw [embedPrim_query_bind, simulateQ_bind, simulateQ_bind]
    simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
      OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
    refine bind_congr fun x => ih x

theorem simulateQ_embedPrim_stateT {Chal : Type} {CSpec : OracleSpec Chal} {CSt α : Type}
    (P : Primitives) (chalImpl : QueryImpl CSpec (StateT CSt ProbComp))
    (oc : OracleComp PrimBaseSpec α) (cst : CSt) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + chalImpl)
      (embedPrim oc)).run cst =
    (·, cst) <$> simulateQ (primBaseImpl P) oc := by
  induction oc using OracleComp.inductionOn with
  | pure a => rw [embedPrim_pure]; simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q mx ih =>
    rw [embedPrim_query_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, map_bind]
    simp only [simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
      OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
      StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
    refine bind_congr fun x => ih x

/-- Evaluating `runWithChalStepM5` under a stateful challenger oracle
    `(primBaseImpl P).liftTarget (StateT CSt ProbComp) + chalImpl` flattens into a single
    `StateT (St × CSt) ProbComp` simulation over `unifSpec + QSpec`. -/
theorem simulateQ_runWithChalStepM5_stateT
    {ι Chal : Type} {QSpec : OracleSpec ι} {CSpec : OracleSpec Chal}
    {St CSt α : Type} (P : Primitives)
    (chalImpl : QueryImpl CSpec (StateT CSt ProbComp))
    (step : (q : QSpec.Domain) → St → OracleComp (PrimBaseSpec + CSpec) (QSpec.Range q × St))
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) (cst : CSt) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + chalImpl)
      (runWithChalStepM5 step oa st)).run cst =
    (fun x => ((x.1, x.2.1), x.2.2)) <$>
      (simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (St × CSt) ProbComp) +
         (fun q => StateT.mk fun s =>
           (fun y => (y.1.1, (y.1.2, y.2))) <$>
             (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + chalImpl)
               (step q s.1)).run s.2))
        oa).run (st, cst) := by
  induction oa using OracleComp.inductionOn generalizing st cst with
  | pure a =>
    rw [runWithChalStepM5_pure]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q mx ih =>
    rcases q with uq | gq
    · rw [runWithChalStepM5_query_bind_inl, simulateQ_bind, StateT.run_bind,
        simulateQ_embedPrim_stateT P chalImpl, simulateQ_embedUnif, bind_map_left]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
        OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map,
        QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self,
        QueryImpl.ofLift_apply, map_bind, bind_assoc, pure_bind]
      refine bind_congr fun u => ih u st cst
    · rw [runWithChalStepM5_query_bind_inr, simulateQ_bind, StateT.run_bind]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
        OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map, map_bind]
      dsimp only [StateT.run, StateT.mk]
      rw [bind_map_left]
      refine bind_congr fun x => ih x.1.1 x.1.2 x.2

private theorem simulateQ_runWithChalStepM5_stateless
    {ι Chal : Type} {QSpec : OracleSpec ι} {CSpec : OracleSpec Chal} {St α : Type}
    (P : Primitives) (chalImpl : QueryImpl CSpec ProbComp)
    (step : (q : QSpec.Domain) → St → OracleComp (PrimBaseSpec + CSpec) (QSpec.Range q × St))
    (oa : OracleComp (unifSpec + QSpec) α) (st : St) :
    simulateQ (primBaseImpl P + chalImpl) (runWithChalStepM5 step oa st) =
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) +
      (fun q => StateT.mk fun s => simulateQ (primBaseImpl P + chalImpl) (step q s))) oa).run st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => rw [runWithChalStepM5_pure]; simp only [simulateQ_pure, StateT.run_pure]
  | query_bind q mx ih =>
    rcases q with uq | gq
    · rw [runWithChalStepM5_query_bind_inl, simulateQ_bind, simulateQ_embedPrim, simulateQ_embedUnif]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
        OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map,
        QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply]
      exact bind_congr fun u => ih u st
    · rw [runWithChalStepM5_query_bind_inr, simulateQ_bind]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
        OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
      exact bind_congr fun x => ih x.1 x.2

/-- Query helper for `prfMsgKeysSpec`. -/
@[expose] def mkChalQ (salt : List.Vector UInt8 32) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) MessageKeys :=
  liftM (OracleSpec.query (spec := PrimBaseSpec + prfMsgKeysSpec) (Sum.inr (.derive salt)))

/-- Evaluating `mkChalQ salt` inside `StateT CSt ProbComp`. -/
theorem simulateQ_mkChalQ_stateT {CSt : Type}
    (P : Primitives) (chalImpl : QueryImpl prfMsgKeysSpec (StateT CSt ProbComp))
    (salt : List.Vector UInt8 32) (cst : CSt) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT CSt ProbComp) + chalImpl)
      (mkChalQ salt)).run cst =
    (chalImpl (.derive salt)).run cst := by
  simp only [mkChalQ, simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
    OracleQuery.cont_mk, OracleQuery.input_mk, id_map]

/-! ## State, helpers, and `PrfMsgKeys` send-side reduction -/

/-- State for the `G3.7_send → G3.8_send` message-key PRF cutoff and reduction. -/
structure AuthM5MkState (S : Setup) where
  mst       : AuthM5State S
  sendCount : Nat := 0
  slotOfSid : List (SessionId S × Nat) := []

@[expose] def AuthM5MkState.empty (S : Setup) (secb : Bool) : AuthM5MkState S :=
  { mst := AuthM5State.empty S secb, sendCount := 0, slotOfSid := [] }

@[expose] def lookupMkSlot {S : Setup} (tbl : List (SessionId S × Nat))
    (sid : SessionId S) : Option Nat :=
  (tbl.find? (fun e => e.1 == sid)).map Prod.snd

/-- Derives or samples `MessageKeys` on an accepted send at send index `sendCount` vs `idx`. -/
@[expose] def sampleMkSendChal (idx sendCount : Nat) (isIdealSend : Bool)
    (mkSeed : Bytes) (spqrSalt? : Option Bytes) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) MessageKeys :=
  if isIdealSend then
    if sendCount < idx then
      embedPrim (embedUnif sampleMessageKeys80)
    else if sendCount == idx then
      mkChalQ (effectiveHkdfSaltBytes spqrSalt?)
    else
      embedPrim (primQ (.deriveMsgKeys mkSeed spqrSalt?))
  else
    embedPrim (primQ (.deriveMsgKeys mkSeed spqrSalt?))

/-- Finishes a prepared send in `prfMkSendStepChal`. -/
@[expose] def finishPreparedSendMkChal {S : Setup} (idx sendCount : Nat)
    (p : PreparedAuthM5Send S) (mkSeed ck1_1 : Bytes) (mkSt : AuthM5MkState S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) (AuthResponse × AuthM5MkState S) :=
  embedPrim (primQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins)) >>= fun sp? =>
    match sp? with
    | none =>
      let st := mkSt.mst.hyb.base
      let mstPersisted : AuthM5State S :=
        { mkSt.mst with
          hyb := { mkSt.mst.hyb with
            base := { st with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
      pure (.noneResp, { mkSt with mst := mstPersisted, sendCount := sendCount + 1 })
    | some (_, spqrSalt?, pqRatchetMsg) =>
      sampleMkSendChal idx sendCount p.isIdealSend mkSeed spqrSalt? >>= fun mk =>
        let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
        embedPrim (primQ (.aeadEnc mk ad p.msgPlain)) >>= fun aeadCt =>
          let (resp, mst') :=
            finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
              p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
              p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt?
              pqRatchetMsg mk ad aeadCt p.msgPlain p.roCache' p.rootRoCache' mkSt.mst
          let slotOfSid' :=
            if p.isIdealSend then (p.sid, sendCount) :: mkSt.slotOfSid else mkSt.slotOfSid
          pure (resp, { mst := mst', sendCount := sendCount + 1, slotOfSid := slotOfSid' })

/-- Samples `(mkSeed, ck1_1)` for `.g3_7_send` / `.g3_8_send` sends over `PrimBaseSpec`. -/
@[expose] def sampleCkG3_7Prim (isIdealSend : Bool) (ck1_0 : Bytes) :
    OracleComp PrimBaseSpec (Bytes × Bytes) :=
  if isIdealSend then do
    let ms ← embedUnif sampleBytes32
    let cn ← embedUnif sampleBytes32
    pure (ms, cn)
  else do
    let ms ← primQ (.chainKdfSeed ck1_0)
    let cn ← primQ (.chainKdfNext ck1_0)
    pure (ms, cn)

/-- Pure `ProbComp` version of `sampleCkG3_7Prim`. -/
@[expose] def sampleCkG3_7Pure (P : Primitives) (isIdealSend : Bool) (ck1_0 : Bytes) :
    ProbComp (Bytes × Bytes) :=
  if isIdealSend then do
    let ms ← sampleBytes32
    let cn ← sampleBytes32
    pure (ms, cn)
  else
    pure (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)

theorem primBounded_sampleCkG3_7Prim (isIdealSend : Bool) (ck1_0 : Bytes) :
    PrimBounded (sampleCkG3_7Prim isIdealSend ck1_0) 2 := by
  unfold sampleCkG3_7Prim
  cases isIdealSend
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega)
  · simp only [↓reduceIte]
    refine primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => ?_) (by omega)
    exact primBounded_bind_le 0 (primBounded_embedUnif _ 0) (fun _ => primBounded_pure') (by omega)

theorem simulateQ_sampleCkG3_7Prim (P : Primitives) (isIdealSend : Bool) (ck1_0 : Bytes) :
    simulateQ (primBaseImpl P) (sampleCkG3_7Prim isIdealSend ck1_0) =
      sampleCkG3_7Pure P isIdealSend ck1_0 := by
  unfold sampleCkG3_7Prim sampleCkG3_7Pure
  cases isIdealSend
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind, simulateQ_pure]
  · simp only [↓reduceIte, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]

/-- Derives or samples `MessageKeys` on a Type (a) receive matching ideal session `s`. -/
@[expose] def evalTypeAMkChal {S : Setup} (idx : Nat) (mkSt : AuthM5MkState S)
    (s : IdealAuthSession S) (spqrSalt? : Option Bytes) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec)
      (MessageKeys × List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :=
  match lookupMkSlot mkSt.slotOfSid s.sid with
  | some c =>
    if c < idx then
      if sameSaltKey spqrSalt? s.spqrSalt? then
        pure (s.deriveMessageKeys, mkSt.mst.mkSaltCache)
      else
        embedPrim (embedUnif (evalMkSaltCache mkSt.mst.mkSaltCache s.sid
          (effectiveHkdfSaltBytes spqrSalt?)))
    else if c == idx then
      mkChalQ (effectiveHkdfSaltBytes spqrSalt?) >>= fun mk =>
        pure (mk, mkSt.mst.mkSaltCache)
    else
      embedPrim (primQ (.deriveMsgKeys s.mkSeed spqrSalt?)) >>= fun mk =>
        pure (mk, mkSt.mst.mkSaltCache)
  | none =>
    embedPrim (primQ (.deriveMsgKeys s.mkSeed spqrSalt?)) >>= fun mk =>
      pure (mk, mkSt.mst.mkSaltCache)

/-- Tail of Type (a) receive in `prfMkSendStepChal`. -/
@[expose] def evalTypeARecvMkChal {S : Setup} (idx : Nat) (mkSt : AuthM5MkState S)
    (p : PreparedAuthM5Recv S) (s : IdealAuthSession S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) (AuthM5RecvScheduleRes S) :=
  let st := mkSt.mst.hyb.base
  embedPrim (primQ (.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg)) >>= fun sp? =>
    match sp? with
    | none => pure (none, st.roCache, st.rootRoCache, mkSt.mst.idealRootCache, mkSt.mst.mkSaltCache)
    | some (_, spqrSalt?) =>
      evalTypeAMkChal idx mkSt s spqrSalt? >>= fun mkPair =>
        embedPrim (primQ (.aeadDec mkPair.1 p.ad p.msg.aeadCt)) >>= fun pt? =>
          match pt? with
          | none => pure (none, st.roCache, st.rootRoCache, mkSt.mst.idealRootCache, mkPair.2)
          | some pt =>
            pure (some (s.drKey, s.rk1, s.ck1_1, pt),
              st.roCache, st.rootRoCache, mkSt.mst.idealRootCache, mkPair.2)

/-- Receive schedule over `PrimBaseSpec + prfMsgKeysSpec` for `prfMkSendStepChal`. -/
@[expose] def evalAuthM5RecvScheduleMkChal {S : Setup} (idx : Nat)
    (mkSt : AuthM5MkState S) (p : PreparedAuthM5Recv S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) (AuthM5RecvScheduleRes S) :=
  match p.matchedSess? with
  | some s =>
    if p.sameEph then
      evalTypeARecvMkChal idx mkSt p s
    else
      embedPrim (evalAuthM5RecvScheduleG3_7Prim { mkSt.mst with hyb := p.hstDec } p)
  | none =>
    embedPrim (evalAuthM5RecvScheduleG3_7Prim { mkSt.mst with hyb := p.hstDec } p)

/-- Per-query step of the `PrfMsgKeys` send-side reduction at target send index `idx`. -/
@[expose] def prfMkSendStepChal (S : Setup) (idx : Nat)
    (q : AuthQuery S) (mkSt : AuthM5MkState S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) (AuthResponse × AuthM5MkState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    let mkSt' := { mkSt with sendCount := mkSt.sendCount + 1 }
    if bundle.opkB?.isNone then pure (.noneResp, mkSt')
    else
      embedPrim (prepareAuthM5SendPrim true false S (.sendOPK u i) u bundle m0 m1 mkSt.mst) >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mkSt')
        | some p =>
          embedPrim (sampleCkG3_7Prim p.isIdealSend p.ck1_0) >>= fun ckPair =>
            finishPreparedSendMkChal idx mkSt.sendCount p ckPair.1 ckPair.2 mkSt
  | .sendNoOPK u i bundle m0 m1 =>
    let mkSt' := { mkSt with sendCount := mkSt.sendCount + 1 }
    if bundle.opkB?.isSome then pure (.noneResp, mkSt')
    else
      embedPrim (prepareAuthM5SendPrim true false S (.sendNoOPK u i) u bundle m0 m1 mkSt.mst) >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mkSt')
        | some p =>
          embedPrim (sampleCkG3_7Prim p.isIdealSend p.ck1_0) >>= fun ckPair =>
            finishPreparedSendMkChal idx mkSt.sendCount p ckPair.1 ckPair.2 mkSt
  | .recvOPK k j o msg =>
    embedPrim (prepareAuthM5RecvOPKPrim true S k j o msg mkSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, mkSt)
      | some p =>
        evalAuthM5RecvScheduleMkChal idx mkSt p >>= fun schedRes =>
          embedPrim (p.tag.finishPrim true schedRes) >>= fun r =>
            pure (r.1, { mkSt with mst := r.2 })
  | .recvNoOPK k j l msg =>
    embedPrim (prepareAuthM5RecvNoOPKPrim true S k j l msg mkSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, mkSt)
      | some p =>
        evalAuthM5RecvScheduleMkChal idx mkSt p >>= fun schedRes =>
          embedPrim (p.tag.finishPrim true schedRes) >>= fun r =>
            pure (r.1, { mkSt with mst := r.2 })
  | .initPrin _ | .corruptIK _ | .genSPK _ _ | .genOPK _ _ _ | .registerKey _
  | .roQuery _ | .roRootQuery _ _ | .revealDhSecrets =>
    embedPrim (stepAuthM5OtherPrim true S q mkSt.mst) >>= fun r =>
      pure (r.1, { mkSt with mst := r.2 })

/-- Explicit `PrfMsgKeysAdv` for the M5 `G3.7_send → G3.8_send` hop (`q_prf := S.N_recv_tot + 1`,
    `q_prim := primQueryBudget S b`). -/
@[expose] def prfMkSendReductionAuth1Key (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfMsgKeysAdv where
  run := do
    let idx ← embedPrim (embedUnif (sampleIndexRange S.N_send_tot))
    let secb ← embedPrim (embedUnif ($ᵗ Bool))
    let (b', finalSt) ← runWithChalStepM5 (prfMkSendStepChal S idx) A.1.run (AuthM5MkState.empty S secb)
    embedPrim (finalizeAuthM5Prim S true secb b' finalSt.mst)
  q_prf := S.N_recv_tot + 1
  q_prim := primQueryBudget S b

/-! ## Query-budget compliance (`prfMkSendReductionAuth1Key_bounded`) -/

/-- Reusable `IsQueryBoundP` bind helper with explicit second bound `n2`. -/
theorem isQueryBoundP_bind_le {ι α β : Type} {spec : OracleSpec.{0, 0} ι}
    {p : spec.Domain → Prop} [DecidablePred p]
    {oa : OracleComp spec α} {f : α → OracleComp spec β}
    {n1 n : Nat} (n2 : Nat)
    (h1 : OracleComp.IsQueryBoundP oa p n1)
    (h2 : ∀ x, OracleComp.IsQueryBoundP (f x) p n2)
    (hle : n1 + n2 ≤ n) :
    OracleComp.IsQueryBoundP (oa >>= f) p n :=
  (OracleComp.isQueryBoundP_bind h1 (fun x _ => h2 x)).mono hle

private theorem isQueryBoundP_mkChalQ_prim (salt : List.Vector UInt8 32) :
    OracleComp.IsQueryBoundP (mkChalQ salt) (fun q => isPrimQuery q = true) 0 := by
  change OracleComp.IsQueryBoundP
    (liftM (OracleSpec.query (spec := PrimBaseSpec + prfMsgKeysSpec) (Sum.inr (.derive salt))) >>= pure) _ 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp [isPrimQuery]), fun _ => OracleComp.isQueryBoundP_pure _ _ 0⟩

private theorem isQueryBoundP_mkChalQ_right (salt : List.Vector UInt8 32) :
    OracleComp.IsQueryBoundP (mkChalQ salt) (fun q => q.isRight = true) 1 := by
  change OracleComp.IsQueryBoundP
    (liftM (OracleSpec.query (spec := PrimBaseSpec + prfMsgKeysSpec) (Sum.inr (.derive salt))) >>= pure) _ 1
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (by omega), fun _ => OracleComp.isQueryBoundP_pure _ _ 0⟩

private theorem isQueryBoundP_finishPreparedSendMkChal_gen {S : Setup} (idx sendCount : Nat)
    (p : PreparedAuthM5Send S) (mkSeed ck1_1 : Bytes) (mkSt : AuthM5MkState S)
    (pred : (PrimBaseSpec + prfMsgKeysSpec).Domain → Prop) [DecidablePred pred]
    (nPrim1 nChal nTot : Nat)
    (hPrim1 : ∀ {α : Type} (oc : OracleComp PrimBaseSpec α), PrimBounded oc 1 →
      OracleComp.IsQueryBoundP (embedPrim oc : OracleComp (PrimBaseSpec + prfMsgKeysSpec) α) pred nPrim1)
    (hUnif : ∀ {α : Type} (oc : ProbComp α),
      OracleComp.IsQueryBoundP (embedPrim (embedUnif oc) : OracleComp (PrimBaseSpec + prfMsgKeysSpec) α) pred 0)
    (hChal : ∀ salt, OracleComp.IsQueryBoundP (mkChalQ salt) pred nChal)
    (hLe : nPrim1 + ((if sendCount == idx then max nPrim1 nChal else nPrim1) + nPrim1) ≤ nTot) :
    OracleComp.IsQueryBoundP (finishPreparedSendMkChal idx sendCount p mkSeed ck1_1 mkSt) pred nTot := by
  unfold finishPreparedSendMkChal
  refine isQueryBoundP_bind_le _ (hPrim1 _ (primBounded_primQ _)) (fun sp? => ?_) hLe
  cases sp? with
  | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  | some sp =>
    have hMk : OracleComp.IsQueryBoundP (sampleMkSendChal idx sendCount p.isIdealSend mkSeed sp.2.1)
        pred (if sendCount == idx then max nPrim1 nChal else nPrim1) := by
      unfold sampleMkSendChal; cases p.isIdealSend
      · exact (hPrim1 _ (primBounded_primQ _)).mono (by split <;> omega)
      · simp only [↓reduceIte]; split
        · exact (hUnif _).mono (Nat.zero_le _)
        · cases (sendCount == idx)
          · exact hPrim1 _ (primBounded_primQ _)
          · exact (hChal _).mono (Nat.le_max_right _ _)
    exact isQueryBoundP_bind_le nPrim1 hMk
      (fun _ => isQueryBoundP_bind_le 0 (hPrim1 _ (primBounded_primQ _))
        (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)) (by omega)

private theorem isQueryBoundP_evalAuthM5RecvScheduleMkChal_gen {S : Setup} (idx : Nat)
    (mkSt : AuthM5MkState S) (p : PreparedAuthM5Recv S)
    (pred : (PrimBaseSpec + prfMsgKeysSpec).Domain → Prop) [DecidablePred pred]
    (nOther nPrim1 nChal nTot : Nat)
    (hOther : OracleComp.IsQueryBoundP
      (embedPrim (evalAuthM5RecvScheduleG3_7Prim { mkSt.mst with hyb := p.hstDec } p) :
        OracleComp (PrimBaseSpec + prfMsgKeysSpec) (AuthM5RecvScheduleRes S)) pred nOther)
    (hPrim1 : ∀ {α : Type} (oc : OracleComp PrimBaseSpec α), PrimBounded oc 1 →
      OracleComp.IsQueryBoundP (embedPrim oc : OracleComp (PrimBaseSpec + prfMsgKeysSpec) α) pred nPrim1)
    (hUnif : ∀ {α : Type} (oc : ProbComp α),
      OracleComp.IsQueryBoundP (embedPrim (embedUnif oc) : OracleComp (PrimBaseSpec + prfMsgKeysSpec) α) pred 0)
    (hChal : ∀ salt, OracleComp.IsQueryBoundP (mkChalQ salt) pred nChal)
    (hLe1 : nOther ≤ nTot) (hLe2 : nPrim1 + (max nPrim1 nChal + nPrim1) ≤ nTot) :
    OracleComp.IsQueryBoundP (evalAuthM5RecvScheduleMkChal idx mkSt p) pred nTot := by
  unfold evalAuthM5RecvScheduleMkChal
  cases p.matchedSess? with
  | none => exact hOther.mono hLe1
  | some s =>
    cases p.sameEph
    · exact hOther.mono hLe1
    · simp only [↓reduceIte]; unfold evalTypeARecvMkChal
      refine isQueryBoundP_bind_le (max nPrim1 nChal + nPrim1) (hPrim1 _ (primBounded_primQ _)) (fun sp? => ?_) hLe2
      cases sp? with
      | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
      | some sp =>
        have hMk : OracleComp.IsQueryBoundP (evalTypeAMkChal idx mkSt s sp.2) pred (max nPrim1 nChal) := by
          unfold evalTypeAMkChal
          cases lookupMkSlot mkSt.slotOfSid s.sid with
          | none =>
            exact isQueryBoundP_bind_le 0 (hPrim1 _ (primBounded_primQ _))
              (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          | some c =>
            dsimp only
            by_cases hLt : c < idx
            · simp only [hLt, ↓reduceIte]
              cases sameSaltKey sp.2 s.spqrSalt?
              · exact (hUnif _).mono (Nat.zero_le _)
              · exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
            · simp only [hLt, ↓reduceIte]
              cases (c == idx)
              · exact isQueryBoundP_bind_le 0 (hPrim1 _ (primBounded_primQ _))
                  (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
              · exact isQueryBoundP_bind_le 0 (hChal _)
                  (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
        exact isQueryBoundP_bind_le nPrim1 hMk
          (fun _ => isQueryBoundP_bind_le 0 (hPrim1 _ (primBounded_primQ _))
            (fun r => by cases r <;> exact OracleComp.isQueryBoundP_pure _ _ 0) (by omega)) (by omega)

private theorem isQueryBoundP_prfMkSendStepChal_prim (S : Setup) (idx : Nat)
    (q : AuthQuery S) (mkSt : AuthM5MkState S) :
    OracleComp.IsQueryBoundP (prfMkSendStepChal S idx q mkSt)
      (fun q => isPrimQuery q = true) (S.N_dh * 26 + 18) := by
  unfold prfMkSendStepChal
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split
    · exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
    · refine isQueryBoundP_bind_le 5
        (isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5SendPrim true false S _ u bundle m0 m1 mkSt.mst))
        (fun p? => ?_) (by omega)
      cases p? with
      | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
      | some p =>
        exact isQueryBoundP_bind_le 3 (isQueryBoundP_embedPrim_prim (primBounded_sampleCkG3_7Prim p.isIdealSend p.ck1_0))
          (fun ckPair => isQueryBoundP_finishPreparedSendMkChal_gen idx mkSt.sendCount p ckPair.1 ckPair.2 mkSt _ 1 0 3
            (fun _ h => isQueryBoundP_embedPrim_prim h) (fun _ => isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0))
            isQueryBoundP_mkChalQ_prim (by split <;> omega)) (by omega)
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    dsimp only
    refine isQueryBoundP_bind_le (S.N_dh * 12 + 5)
      (by first
        | exact isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5RecvOPKPrim true S k j o msg mkSt.mst)
        | exact isQueryBoundP_embedPrim_prim (primBounded_prepareAuthM5RecvNoOPKPrim true S k j l msg mkSt.mst))
      (fun p? => ?_) (by omega)
    cases p? with
    | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
    | some p =>
      exact isQueryBoundP_bind_le (S.N_dh * 12)
        (isQueryBoundP_evalAuthM5RecvScheduleMkChal_gen idx mkSt p (fun q => isPrimQuery q = true) 5 1 0 5
          (isQueryBoundP_embedPrim_prim (primBounded_evalAuthM5RecvScheduleG3_7Prim _ _))
          (fun _ h => isQueryBoundP_embedPrim_prim h)
          (fun _ => isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0))
          isQueryBoundP_mkChalQ_prim (by omega) (by omega))
        (fun schedRes => isQueryBoundP_bind_le 0
          (isQueryBoundP_embedPrim_prim (primBounded_authM5RecvTag_finishPrim true p.tag schedRes))
          (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)) (by omega)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_prim (primBounded_stepAuthM5OtherPrim true S _ mkSt.mst))
      (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)

private theorem prfMkSendStepChal_sendCount_eq (S : Setup) (idx : Nat)
    (q : AuthQuery S) (mkSt : AuthM5MkState S) :
    ∀ x ∈ support (prfMkSendStepChal S idx q mkSt),
      x.2.sendCount = if isAuthSendQuery (.inr q) then mkSt.sendCount + 1 else mkSt.sendCount := by
  unfold prfMkSendStepChal
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    intro x hx; dsimp only at hx; simp only [isAuthSendQuery, ↓reduceIte]
    split at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    · rcases MonadAttach.mem_support_bind.mp hx with ⟨p?, _, hx⟩
      cases p? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      | some p =>
        rcases MonadAttach.mem_support_bind.mp hx with ⟨ckPair, _, hx⟩
        unfold finishPreparedSendMkChal at hx
        rcases MonadAttach.mem_support_bind.mp hx with ⟨sp?, _, hx⟩
        cases sp? with
        | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        | some _ =>
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
          rcases hx with ⟨_, _, _, _, rfl⟩; rfl
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    intro x hx; dsimp only at hx; simp only [isAuthSendQuery, ↓reduceIte]
    rcases MonadAttach.mem_support_bind.mp hx with ⟨p?, _, hx⟩
    cases p? with
    | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    | some _ =>
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨_, _, _, _, rfl⟩; rfl
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    intro x hx; simp only [isAuthSendQuery, ↓reduceIte]
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl

theorem prfMkSendReductionAuth1Key_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (prfMkSendReductionAuth1Key S b A).Bounded := by
  unfold PrfMsgKeysAdv.Bounded prfMkSendReductionAuth1Key; dsimp only
  constructor
  · refine isQueryBoundP_bind_le (S.N_recv_tot + 1) (isQueryBoundP_embedPrim_right _) (fun idx => ?_) (by omega)
    refine isQueryBoundP_bind_le (S.N_recv_tot + 1) (isQueryBoundP_embedPrim_right _) (fun secb => ?_) (by omega)
    have hSendRight : ∀ (q : AuthQuery S) (s : AuthM5MkState S) (n : Nat),
        ¬isAuthRecvQuery (.inr q) → ((s.sendCount == idx) = false ∨ 1 ≤ n) →
        OracleComp.IsQueryBoundP (prfMkSendStepChal S idx q s) (fun q => q.isRight = true) n := by
      intro q s n hNotRecv hCond
      unfold prfMkSendStepChal
      cases q with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        dsimp only; split
        · exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
        · refine isQueryBoundP_bind_le n (isQueryBoundP_embedPrim_right _) (fun p? => ?_) (by omega)
          cases p? with
          | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
          | some p =>
            refine isQueryBoundP_bind_le n (isQueryBoundP_embedPrim_right _) (fun ckPair => ?_) (by omega)
            exact isQueryBoundP_finishPreparedSendMkChal_gen idx s.sendCount p ckPair.1 ckPair.2 s _ 0 1 n
              (fun _ _ => isQueryBoundP_embedPrim_right _) (fun _ => isQueryBoundP_embedPrim_right _)
              isQueryBoundP_mkChalQ_right (by rcases hCond with hNe | hGe; simp [hNe]; split <;> omega)
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hNotRecv trivial)
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
        exact isQueryBoundP_bind_le n (isQueryBoundP_embedPrim_right _)
          (fun _ => (OracleComp.isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)) (by omega)
    have hMono : ∀ (q : AuthQuery S) (s : AuthM5MkState S), decide (idx < s.sendCount) = true →
        ∀ x ∈ support (prfMkSendStepChal S idx q s), decide (idx < x.2.sendCount) = true := by
      intro q s hf x hx
      have hGt := decide_eq_true_eq.mp hf
      have hCnt := prfMkSendStepChal_sendCount_eq S idx q s x hx
      exact decide_eq_true_eq.mpr (by split at hCnt <;> omega)
    have hRun := isQueryBoundP_runWithChalStepM5_once_plus_pred (prfMkSendStepChal S idx) isAuthRecvQuery
      (fun s : AuthM5MkState S => decide (idx < s.sendCount))
      (fun q s hRecv => ⟨by
        cases q with
        | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
          unfold prfMkSendStepChal; dsimp only
          refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun p? => ?_) (by omega)
          cases p? with
          | none => exact (OracleComp.isQueryBoundP_pure _ _ 0).mono (by omega)
          | some p =>
            exact isQueryBoundP_bind_le 0
              (isQueryBoundP_evalAuthM5RecvScheduleMkChal_gen idx s p (fun q => q.isRight = true) 0 0 1 1
                (isQueryBoundP_embedPrim_right _) (fun _ _ => isQueryBoundP_embedPrim_right _)
                (fun _ => isQueryBoundP_embedPrim_right _) isQueryBoundP_mkChalQ_right (by omega) (by omega))
              (fun _ => isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
                (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)) (by omega)
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
        | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => exact False.elim hRecv,
        hMono q s⟩)
      (fun q s hNotRecv hf =>
        ⟨hSendRight q s 0 hNotRecv (Or.inl (beq_false_of_ne (by have := decide_eq_true_eq.mp hf; omega))),
         hMono q s hf⟩)
      (fun q s hNotRecv _ => by
        by_cases hS : isAuthSendQuery (.inr q) ∧ s.sendCount = idx
        · exact Or.inr ⟨hSendRight q s 1 hNotRecv (Or.inr le_rfl), fun x hx => by
            have hCnt := prfMkSendStepChal_sendCount_eq S idx q s x hx
            simp only [hS.1, ↓reduceIte] at hCnt; exact decide_eq_true_eq.mpr (by omega)⟩
        · left
          by_cases hEq : s.sendCount = idx
          · cases q with
            | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hS ⟨trivial, hEq⟩)
            | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hNotRecv trivial)
            | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
            | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
              unfold prfMkSendStepChal
              exact isQueryBoundP_bind_le 0 (isQueryBoundP_embedPrim_right _)
                (fun _ => OracleComp.isQueryBoundP_pure _ _ 0) (by omega)
          · exact hSendRight q s 0 hNotRecv (Or.inl (beq_false_of_ne hEq)))
      A.1.run S.N_recv_tot A.2.2.2.1 (AuthM5MkState.empty S secb)
    refine isQueryBoundP_bind_le 0 hRun (fun _ => isQueryBoundP_embedPrim_right _) ?_
    simp only [AuthM5MkState.empty, Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact le_rfl
  · refine isQueryBoundP_bind_le (primQueryBudget S b)
      (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0)) (fun idx => ?_) (by omega)
    refine isQueryBoundP_bind_le (primQueryBudget S b)
      (isQueryBoundP_embedPrim_prim (primBounded_embedUnif _ 0)) (fun secb => ?_) (by omega)
    exact isQueryBoundP_bind_le (S.N_dh * 5)
      (isQueryBoundP_runWithChalStepM5_prim (prfMkSendStepChal S idx) (S.N_dh * 26 + 18)
        (isQueryBoundP_prfMkSendStepChal_prim S idx)
        A.1.run b.q_total A.2.2.2.2.2.1 (AuthM5MkState.empty S secb))
      (fun res => isQueryBoundP_embedPrim_prim (primBounded_finalizeAuthM5Prim S true secb res.1 res.2.mst))
      (primQueryBudget_ge_m5 S b)

/-! ## Pure cutoff game and slot invariants -/

private def sampleMkSendPure (P : Primitives) (idx sendCount : Nat) (isIdealSend : Bool)
    (mkSeed : Bytes) (spqrSalt? : Option Bytes) : ProbComp MessageKeys :=
  if isIdealSend && decide (sendCount < idx) then sampleMessageKeys80
  else pure (P.deriveMsgKeys mkSeed spqrSalt?)

private def finishPreparedSendMkPure {S : Setup} (P : Primitives) (idx sendCount : Nat)
    (p : PreparedAuthM5Send S) (mkSeed ck1_1 : Bytes) (mkSt : AuthM5MkState S) :
    ProbComp (AuthResponse × AuthM5MkState S) :=
  match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none =>
    let st := mkSt.mst.hyb.base
    pure (.noneResp, { mkSt with
      mst := { mkSt.mst with hyb := { mkSt.mst.hyb with base :=
        { st with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
      sendCount := sendCount + 1 })
  | some (_, spqrSalt?, pqRatchetMsg) =>
    sampleMkSendPure P idx sendCount p.isIdealSend mkSeed spqrSalt? >>= fun mk =>
      let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
      let (resp, mst') := p.finish mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad p.msgPlain) mkSt.mst
      let slotOfSid' := if p.isIdealSend then (p.sid, sendCount) :: mkSt.slotOfSid else mkSt.slotOfSid
      pure (resp, { mst := mst', sendCount := sendCount + 1, slotOfSid := slotOfSid' })

private def evalTypeAMkPure {S : Setup} (P : Primitives) (idx : Nat) (mkSt : AuthM5MkState S)
    (s : IdealAuthSession S) (spqrSalt? : Option Bytes) :
    ProbComp (MessageKeys × List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :=
  match lookupMkSlot mkSt.slotOfSid s.sid with
  | some c =>
    if c < idx then
      if sameSaltKey spqrSalt? s.spqrSalt? then pure (s.deriveMessageKeys, mkSt.mst.mkSaltCache)
      else evalMkSaltCache mkSt.mst.mkSaltCache s.sid (effectiveHkdfSaltBytes spqrSalt?)
    else pure (P.deriveMsgKeys s.mkSeed spqrSalt?, mkSt.mst.mkSaltCache)
  | none => pure (P.deriveMsgKeys s.mkSeed spqrSalt?, mkSt.mst.mkSaltCache)

private def evalAuthM5RecvScheduleMkPure {S : Setup} (P : Primitives) (idx : Nat)
    (mkSt : AuthM5MkState S) (p : PreparedAuthM5Recv S) : ProbComp (AuthM5RecvScheduleRes S) :=
  let st := mkSt.mst.hyb.base
  match p.matchedSess? with
  | some s =>
    if p.sameEph then
      match P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => pure (none, st.roCache, st.rootRoCache, mkSt.mst.idealRootCache, mkSt.mst.mkSaltCache)
      | some (_, spqrSalt?) =>
        evalTypeAMkPure P idx mkSt s spqrSalt? >>= fun mkPair =>
          match P.aeadDec mkPair.1 p.ad p.msg.aeadCt with
          | none => pure (none, st.roCache, st.rootRoCache, mkSt.mst.idealRootCache, mkPair.2)
          | some pt =>
            pure (some (s.drKey, s.rk1, s.ck1_1, pt), st.roCache, st.rootRoCache, mkSt.mst.idealRootCache, mkPair.2)
    else
      evalAuthM5RecvSchedule .g3_7_send P { mkSt.mst with hyb := p.hstDec }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg
  | none =>
    evalAuthM5RecvSchedule .g3_7_send P { mkSt.mst with hyb := p.hstDec }
      p.kEntry p.bEntry p.opkPk? p.secrets p.msg

private def authM5MkStepCore (S : Setup) (P : Primitives) (idx : Nat) (mkSeedChal? : Option Bytes)
    (q : AuthQuery S) (mkSt : AuthM5MkState S) : ProbComp (AuthResponse × AuthM5MkState S) :=
  let doSend (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) :=
    prepareAuthM5SendPure true false P sid u bundle m0 m1 mkSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, { mkSt with sendCount := mkSt.sendCount + 1 })
      | some p =>
        sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
          let effSeed := match mkSeedChal? with
            | some ms => if p.isIdealSend && (mkSt.sendCount == idx) then ms else ckPair.1
            | none => ckPair.1
          finishPreparedSendMkPure P idx mkSt.sendCount p effSeed ckPair.2 mkSt
  let doRecv (p? : Option (PreparedAuthM5Recv S)) :=
    match p? with
    | none => pure (.noneResp, mkSt)
    | some p =>
      evalAuthM5RecvScheduleMkPure P idx mkSt p >>= fun schedRes =>
        let (resp, mst') := p.tag.finishPure true P schedRes; pure (resp, { mkSt with mst := mst' })
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, { mkSt with sendCount := mkSt.sendCount + 1 })
    else doSend (.sendOPK u i) u bundle m0 m1
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, { mkSt with sendCount := mkSt.sendCount + 1 })
    else doSend (.sendNoOPK u i) u bundle m0 m1
  | .recvOPK k j o msg => doRecv (prepareAuthM5RecvOPKPure true P k j o msg mkSt.mst)
  | .recvNoOPK k j l msg => doRecv (prepareAuthM5RecvNoOPKPure true P k j l msg mkSt.mst)
  | .initPrin _ | .corruptIK _ | .genSPK _ _ | .genOPK _ _ _ | .registerKey _
  | .roQuery _ | .roRootQuery _ _ | .revealDhSecrets =>
    authM5Step .g3_7_send true S P q mkSt.mst >>= fun r => pure (r.1, { mkSt with mst := r.2 })

private abbrev authM5MkCutStep (S : Setup) (P : Primitives) (idx : Nat) := authM5MkStepCore S P idx none

private def authM5MkCutImpl (S : Setup) (P : Primitives) (idx : Nat) :
    QueryImpl (authSpec S) (StateT (AuthM5MkState S) ProbComp) :=
  fun q => StateT.mk fun s => authM5MkCutStep S P idx q s

private def authM5MkCutExp (S : Setup) (P : Primitives) (idx : Nat)
    (A : AuthAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let fullImpl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
    authM5MkCutImpl S P idx
  let (b', finalSt) ← (simulateQ fullImpl A.run).run (AuthM5MkState.empty S secb)
  finalizeAuthM5 S P true secb b' finalSt.mst

/-- Structural invariant linking `usedSendSessions`, `idealSessions`, `slotOfSid`, and `mkSaltCache`. -/
private structure MkSlotInv {S : Setup} (st : AuthM5MkState S) : Prop where
  ideal_used     : ∀ s ∈ st.mst.hyb.idealSessions, st.mst.hyb.base.usedSendSessions.contains s.sid = true
  slot_used      : ∀ e ∈ st.slotOfSid, st.mst.hyb.base.usedSendSessions.contains e.1 = true
  slot_lt        : ∀ e ∈ st.slotOfSid, e.2 < st.sendCount
  slot_inj       : ∀ e1 ∈ st.slotOfSid, ∀ e2 ∈ st.slotOfSid, e1.2 = e2.2 → e1.1 = e2.1
  ideal_has_slot : ∀ s ∈ st.mst.hyb.idealSessions, ∃ c, lookupMkSlot st.slotOfSid s.sid = some c ∧ c < st.sendCount
  ideal_sid_inj  : ∀ s1 ∈ st.mst.hyb.idealSessions, ∀ s2 ∈ st.mst.hyb.idealSessions, s1.sid = s2.sid → s1 = s2
  mkc_used       : ∀ e ∈ st.mst.mkSaltCache, st.mst.hyb.base.usedSendSessions.contains e.1.1 = true

private theorem mkSlotInv_empty (S : Setup) (secb : Bool) : MkSlotInv (AuthM5MkState.empty S secb) where
  ideal_used _ h := by cases h
  slot_used _ h := by cases h
  slot_lt _ h := by cases h
  slot_inj _ h := by cases h
  ideal_has_slot _ h := by cases h
  ideal_sid_inj _ h := by cases h
  mkc_used _ h := by cases h

private theorem mkSlotInv_incSend {S : Setup} {st : AuthM5MkState S} (hI : MkSlotInv st)
    (mst' : AuthM5State S)
    (hUsed : mst'.hyb.base.usedSendSessions = st.mst.hyb.base.usedSendSessions)
    (hIdeal : mst'.hyb.idealSessions = st.mst.hyb.idealSessions)
    (hMkc : mst'.mkSaltCache = st.mst.mkSaltCache) :
    MkSlotInv { st with mst := mst', sendCount := st.sendCount + 1 } where
  ideal_used s hs := by rw [hUsed]; exact hI.ideal_used s (hIdeal ▸ hs)
  slot_used e he := by rw [hUsed]; exact hI.slot_used e he
  slot_lt e he := Nat.lt_succ_of_lt (hI.slot_lt e he)
  slot_inj := hI.slot_inj
  ideal_has_slot s hs := by obtain ⟨c, hc, hlt⟩ := hI.ideal_has_slot s (hIdeal ▸ hs); exact ⟨c, hc, Nat.lt_succ_of_lt hlt⟩
  ideal_sid_inj s1 h1 s2 h2 := hI.ideal_sid_inj s1 (hIdeal ▸ h1) s2 (hIdeal ▸ h2)
  mkc_used e he := by rw [hUsed]; exact hI.mkc_used e (hMkc ▸ he)

private theorem mkSlotInv_finishSend {S : Setup} {st : AuthM5MkState S} (hI : MkSlotInv st)
    (p : PreparedAuthM5Send S)
    (hNotUsed : st.mst.hyb.base.usedSendSessions.contains p.sid = false)
    (mkSeed ck1_1 : Bytes) (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes)
    (mk : MessageKeys) (ad aeadCt : Bytes) :
    let mst' := (p.finish mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt st.mst).2
    let slotOfSid' := if p.isIdealSend then (p.sid, st.sendCount) :: st.slotOfSid else st.slotOfSid
    MkSlotInv { mst := mst', sendCount := st.sendCount + 1, slotOfSid := slotOfSid' } := by
  intro mst' slotOfSid'
  obtain ⟨hUsedEq, _, _, hMkcEq, hIdealEq⟩ :=
    finishAuthM5SendNoP_prep_fields p mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt st.mst
  change mst'.hyb.base.usedSendSessions = _ at hUsedEq
  change mst'.mkSaltCache = _ at hMkcEq
  change mst'.hyb.idealSessions = _ at hIdealEq
  have hContMono : ∀ x, st.mst.hyb.base.usedSendSessions.contains x = true →
      mst'.hyb.base.usedSendSessions.contains x = true := fun x hx => by
    rw [hUsedEq, List.contains_cons, hx, Bool.or_true]
  have hContNew : mst'.hyb.base.usedSendSessions.contains p.sid = true := by
    rw [hUsedEq, List.contains_cons, beq_self_eq_true, Bool.true_or]
  have hNeIdeal : ∀ s ∈ st.mst.hyb.idealSessions, s.sid ≠ p.sid := fun s hs hEq => by
    have h1 := hI.ideal_used s hs; rw [hEq, hNotUsed] at h1; cases h1
  cases hId : p.isIdealSend
  · simp only [hId, Bool.false_eq_true, ↓reduceIte] at hIdealEq
    have hSlotEq : slotOfSid' = st.slotOfSid := by simp [slotOfSid', hId]
    exact ⟨fun s hs => hContMono s.sid (hI.ideal_used s (hIdealEq ▸ hs)),
      fun e he => hContMono e.1 (hI.slot_used e (hSlotEq ▸ he)),
      fun e he => Nat.lt_succ_of_lt (hI.slot_lt e (hSlotEq ▸ he)),
      fun e1 h1 e2 h2 => hI.slot_inj e1 (hSlotEq ▸ h1) e2 (hSlotEq ▸ h2),
      fun s hs => by obtain ⟨c, hc, hlt⟩ := hI.ideal_has_slot s (hIdealEq ▸ hs); exact ⟨c, hSlotEq ▸ hc, Nat.lt_succ_of_lt hlt⟩,
      fun s1 h1 s2 h2 => hI.ideal_sid_inj s1 (hIdealEq ▸ h1) s2 (hIdealEq ▸ h2),
      fun e he => hContMono e.1.1 (hI.mkc_used e (hMkcEq ▸ he))⟩
  · simp only [hId, ↓reduceIte] at hIdealEq
    have hSlotEq : slotOfSid' = (p.sid, st.sendCount) :: st.slotOfSid := by simp [slotOfSid', hId]
    exact ⟨fun s hs => by rw [hIdealEq] at hs; rcases List.mem_cons.mp hs with rfl | hs'; exact hContNew; exact hContMono s.sid (hI.ideal_used s hs'),
      fun e he => by rw [hSlotEq] at he; rcases List.mem_cons.mp he with rfl | he'; exact hContNew; exact hContMono e.1 (hI.slot_used e he'),
      fun e he => by rw [hSlotEq] at he; rcases List.mem_cons.mp he with rfl | he'; exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt (hI.slot_lt e he'),
      fun e1 h1 e2 h2 hEq => by
        rw [hSlotEq] at h1 h2; rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
        · rfl
        · exact absurd hEq.symm (Nat.ne_of_lt (hI.slot_lt e2 h2'))
        · exact absurd hEq (Nat.ne_of_lt (hI.slot_lt e1 h1'))
        · exact hI.slot_inj e1 h1' e2 h2' hEq,
      fun s hs => by
        rw [hIdealEq] at hs; rw [hSlotEq]; rcases List.mem_cons.mp hs with rfl | hs'
        · exact ⟨st.sendCount, by simp [lookupMkSlot], Nat.lt_succ_self _⟩
        · obtain ⟨c, hc, hlt⟩ := hI.ideal_has_slot s hs'
          exact ⟨c, by simp only [lookupMkSlot, List.find?_cons, beq_false_of_ne (hNeIdeal s hs').symm]; exact hc, Nat.lt_succ_of_lt hlt⟩,
      fun s1 h1 s2 h2 hEq => by
        rw [hIdealEq] at h1 h2; rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
        · rfl
        · exact absurd hEq.symm (hNeIdeal s2 h2')
        · exact absurd hEq (hNeIdeal s1 h1')
        · exact hI.ideal_sid_inj s1 h1' s2 h2' hEq,
      fun e he => hContMono e.1.1 (hI.mkc_used e (hMkcEq ▸ he))⟩

private theorem authM5RecvTag_finishPure_fields {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S) :
    (tag.finishPure true P schedRes).2.hyb.base.usedSendSessions = tag.hstDec.base.usedSendSessions ∧
    (tag.finishPure true P schedRes).2.hyb.base.advKeys = tag.hstDec.base.advKeys ∧
    (tag.finishPure true P schedRes).2.hyb.idealSessions = tag.hstDec.idealSessions ∧
    (tag.finishPure true P schedRes).2.mkSaltCache = schedRes.2.2.2.2 := by
  rcases schedRes with ⟨res?, _, _, _, _⟩
  cases tag <;> (
    unfold AuthM5RecvTag.finishPure AuthM5RecvTag.hstDec finishAuthM5RecvOPK finishAuthM5RecvNoOPK; dsimp only
    cases res? with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some _ => cases findHonestPrincipal P _ _ with | none => exact ⟨rfl, rfl, rfl, rfl⟩ | some _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩)

private theorem authM5RecvTag_finishPure_mkc_irrel {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (res? : Option (DRKey × Bytes × Bytes × Bytes))
    (rc' : List (Bytes × DRKey)) (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc1 mkc2 : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    let r1 := tag.finishPure true P (res?, rc', rrc', irc', mkc1)
    let r2 := tag.finishPure true P (res?, rc', rrc', irc', mkc2)
    r1.1 = r2.1 ∧ r1.2.hyb = r2.2.hyb ∧ r1.2.idealRootCache = r2.2.idealRootCache := by
  cases tag <;> (
    unfold AuthM5RecvTag.finishPure finishAuthM5RecvOPK finishAuthM5RecvNoOPK; dsimp only
    cases res? with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some _ => cases findHonestPrincipal P _ _ with | none => exact ⟨rfl, rfl, rfl⟩ | some _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl⟩)

private theorem authM5RecvTag_mapHst_advKeys_finishPure {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S) :
    let rL := (tag.mapHst (fun h => { h with base := { h.base with
        advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } })).finishPure true P schedRes
    let rR := tag.finishPure true P schedRes
    rL.1 = rR.1 ∧ cacheAuthAdvKeysM5 P rL.2 = cacheAuthAdvKeysM5 P rR.2 ∧
      rL.2.idealRootCache = rR.2.idealRootCache := by
  rcases schedRes with ⟨res?, _, _, _, _⟩
  cases tag <;> (
    unfold AuthM5RecvTag.mapHst AuthM5RecvTag.finishPure finishAuthM5RecvOPK finishAuthM5RecvNoOPK cacheAuthAdvKeysM5
    dsimp only
    cases res? with
    | none => simp [List.map_map, Function.comp_def]
    | some _ => cases findHonestPrincipal P _ _ with
      | none => simp [List.map_map, Function.comp_def]
      | some _ => dsimp only; split_ifs <;> simp [List.map_map, Function.comp_def])

private theorem authM5RecvTag_mapHst_ideal_finishPure {S : Setup} (P : Primitives)
    (f : List (IdealAuthSession S) → List (IdealAuthSession S))
    (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S) :
    let rL := (tag.mapHst (fun h => { h with idealSessions := f h.idealSessions })).finishPure true P schedRes
    let rR := tag.finishPure true P schedRes
    rL.1 = rR.1 ∧ rL.2 = { rR.2 with hyb := { rR.2.hyb with idealSessions := f rR.2.hyb.idealSessions } } := by
  rcases schedRes with ⟨res?, _, _, _, _⟩
  cases tag <;> (
    unfold AuthM5RecvTag.mapHst AuthM5RecvTag.finishPure finishAuthM5RecvOPK finishAuthM5RecvNoOPK; dsimp only
    cases res? with
    | none => exact ⟨rfl, rfl⟩
    | some _ => cases findHonestPrincipal P _ _ with | none => exact ⟨rfl, rfl⟩ | some _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩)

private theorem mkSlotInv_unique_target {S : Setup} {s : AuthM5MkState S} (hI : MkSlotInv s) (idx : Nat) :
    ∀ s1 s2, s1 ∈ s.mst.hyb.idealSessions → s2 ∈ s.mst.hyb.idealSessions →
      lookupMkSlot s.slotOfSid s1.sid = some idx → lookupMkSlot s.slotOfSid s2.sid = some idx → s1 = s2 := by
  intro s1 s2 h1 h2 hs1 hs2; unfold lookupMkSlot at hs1 hs2
  cases hf1 : s.slotOfSid.find? (fun e => e.1 == s1.sid) with
  | none => rw [hf1] at hs1; cases hs1
  | some e1 =>
    rw [hf1] at hs1; injection hs1 with he1
    cases hf2 : s.slotOfSid.find? (fun e => e.1 == s2.sid) with
    | none => rw [hf2] at hs2; cases hs2
    | some e2 =>
      rw [hf2] at hs2; injection hs2 with he2
      have hSid1 := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hf1).1
      have hSid2 := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hf2).1
      have hEq1 := hI.slot_inj e1 (List.mem_of_find?_eq_some hf1) e2 (List.mem_of_find?_eq_some hf2) (he1.trans he2.symm)
      exact hI.ideal_sid_inj s1 h1 s2 h2 (hSid1.symm.trans (hEq1.trans hSid2))

private theorem mkSlotInv_recvFinish {S : Setup} {st : AuthM5MkState S} (hI : MkSlotInv st)
    (P : Primitives) (tag : AuthM5RecvTag S) (schedRes : AuthM5RecvScheduleRes S)
    (hUsedTag : tag.hstDec.base.usedSendSessions = st.mst.hyb.base.usedSendSessions)
    (hIdealTag : tag.hstDec.idealSessions = st.mst.hyb.idealSessions)
    (hMkcRes : ∀ e ∈ schedRes.2.2.2.2, st.mst.hyb.base.usedSendSessions.contains e.1.1 = true) :
    MkSlotInv { st with mst := (tag.finishPure true P schedRes).2 } := by
  obtain ⟨hU, _, hId, hM⟩ := authM5RecvTag_finishPure_fields P tag schedRes
  rw [hUsedTag] at hU; rw [hIdealTag] at hId
  exact {
    ideal_used := fun s hs => by rw [hU]; exact hI.ideal_used s (hId ▸ hs)
    slot_used := fun e he => by rw [hU]; exact hI.slot_used e he
    slot_lt := hI.slot_lt, slot_inj := hI.slot_inj
    ideal_has_slot := fun s hs => hI.ideal_has_slot s (hId ▸ hs)
    ideal_sid_inj := fun s1 h1 s2 h2 => hI.ideal_sid_inj s1 (hId ▸ h1) s2 (hId ▸ h2)
    mkc_used := fun e he => by rw [hU]; exact hMkcRes e (hM ▸ he) }

private theorem pqxdhAuthImpl1KeyG_other_usedSend_eq {S : Setup} (P : Primitives)
    (q : AuthQuery S) (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q))
    (st : AuthState S) {y : AuthResponse × AuthState S}
    (hy : y ∈ support ((pqxdhAuthImpl1KeyG true true S P q).run st)) :
    y.2.usedSendSessions = st.usedSendSessions := by
  unfold pqxdhAuthImpl1KeyG at hy; rw [StateT.run_bind, StateT.run_get, pure_bind] at hy
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
  | initPrin _ | genOPK _ _ _ =>
    dsimp only at hy; split at hy
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
      rcases hy with ⟨_, _, _, rfl, rfl⟩; rfl
  | corruptIK _ | registerKey _ =>
    dsimp only at hy
    first
    | (cases hF : st.principals.find? _ <;> rw [hF] at hy <;> (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl))
    | (cases hR : registerAdvKey P st.advKeys _ <;> rw [hR] at hy <;> (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl))
  | genSPK u _ =>
    dsimp only at hy; split at hy
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
    · cases hF : st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => rw [hF] at hy; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
      | some _ =>
        rw [hF] at hy
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
        rcases hy with ⟨_, _, _, _, ⟨_, _⟩, _, _, _, _, rfl, rfl⟩; rfl
  | roQuery _ | roRootQuery _ _ =>
    dsimp only at hy; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
    rcases hy with ⟨_, _, _, rfl, rfl⟩; rfl
  | revealDhSecrets => dsimp only at hy; subst hy; rfl

private theorem mkSlotInv_other {S : Setup} {P : Primitives} {st : AuthM5MkState S} (hI : MkSlotInv st)
    (q : AuthQuery S) (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q)) :
    ∀ x ∈ support (authM5Step .g3_7_send true S P q st.mst), MkSlotInv { st with mst := x.2 } := by
  intro x hx; unfold authM5Step at hx; dsimp only at hx
  cases hWon : (true && st.mst.hyb.base.hasWonAuth)
  · rw [hWon] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨y, hy, rfl⟩
      have hUsedEq := pqxdhAuthImpl1KeyG_other_usedSend_eq P _ hOther st.mst.hyb.base hy
      exact {
        ideal_used := fun s hs => by dsimp only; rw [hUsedEq]; exact hI.ideal_used s hs
        slot_used := fun e he => by dsimp only; rw [hUsedEq]; exact hI.slot_used e he
        slot_lt := hI.slot_lt, slot_inj := hI.slot_inj
        ideal_has_slot := hI.ideal_has_slot, ideal_sid_inj := hI.ideal_sid_inj
        mkc_used := fun e he => by dsimp only; rw [hUsedEq]; exact hI.mkc_used e he }
  · rw [hWon] at hx; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hI

private theorem evalMkSaltCache_support_mem {S : Setup}
    (cache : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (sid : SessionId S) (salt : List.Vector UInt8 32)
    {r : MessageKeys × List ((SessionId S × List.Vector UInt8 32) × MessageKeys)}
    (hr : r ∈ support (evalMkSaltCache cache sid salt)) :
    ∀ e ∈ r.2, e ∈ cache ∨ e.1 = (sid, salt) := by
  unfold evalMkSaltCache at hr
  cases h : cache.find? (fun k => k.1 == (sid, salt)) with
  | some _ => rw [h] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact fun _ => Or.inl
  | none =>
    rw [h] at hr; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨_, _, rfl⟩
    intro e he; rcases List.mem_cons.mp he with rfl | he'
    · exact Or.inr rfl
    · exact Or.inl he'

private theorem evalAuthM5RecvSchedule_g3_7_mkc_set {S : Setup} (P : Primitives)
    (mst : AuthM5State S) (hst : AuthHybridState S)
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (kE : PrincipalEntry) (bE : SpkBundleEntry)
    (opk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    evalAuthM5RecvSchedule .g3_7_send P { mst with hyb := hst, mkSaltCache := mkc' }
        kE bE opk? secrets msg =
      (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, mkc')) <$>
        evalAuthM5RecvSchedule .g3_7_send P { mst with hyb := hst } kE bE opk? secrets msg := by
  unfold evalAuthM5RecvSchedule
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend, AuthM5Stage.forcedNone]
  have hTail : ∀ (dk : DRKey) (rk ck : Bytes) (rc' : List (Bytes × DRKey))
      (rrc' : List ((Bytes × Bytes) × (Bytes × Bytes))) (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
      (mk : MessageKeys),
      ((match P.aeadDec mk (firstMsgAD msg.hdr.ikAPk kE.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
        | none => pure (none, rc', rrc', irc', mkc')
        | some pt => pure (some (dk, rk, ck, pt), rc', rrc', irc', mkc')) : ProbComp (AuthM5RecvScheduleRes S)) =
      (fun r : AuthM5RecvScheduleRes S => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, mkc')) <$>
        (match P.aeadDec mk (firstMsgAD msg.hdr.ikAPk kE.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
          | none => pure (none, rc', rrc', irc', mst.mkSaltCache)
          | some pt => pure (some (dk, rk, ck, pt), rc', rrc', irc', mst.mkSaltCache)) := by
    intro _ _ _ _ _ _ _; cases P.aeadDec _ _ msg.aeadCt <;> rfl
  cases hst.idealSessions.find? _ with
  | none =>
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, map_bind]
    refine bind_congr fun dkp => bind_congr fun _ => ?_
    cases P.spqrInitRecv dkp.1.pqrKey msg.pqRatchetMsg with | none => rfl | some sp => exact hTail ..
  | some sess =>
    dsimp only; cases (P.pow8 msg.ephAPk == P.pow8 sess.ephAPk)
    · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, pure_bind]
      refine bind_congr fun _ => ?_
      cases P.spqrInitRecv sess.drKey.pqrKey msg.pqRatchetMsg with | none => rfl | some sp => exact hTail ..
    · simp only [↓reduceIte, Bool.false_eq_true, pure_bind]
      cases P.spqrInitRecv sess.drKey.pqrKey msg.pqRatchetMsg with | none => rfl | some sp => exact hTail ..

private theorem evalAuthM5RecvSchedule_g3_7_mkc_eq {S : Setup} (P : Primitives)
    (mst : AuthM5State S) (kE : PrincipalEntry) (bE : SpkBundleEntry)
    (opk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    {r : AuthM5RecvScheduleRes S}
    (hr : r ∈ support (evalAuthM5RecvSchedule .g3_7_send P mst kE bE opk? secrets msg)) :
    r.2.2.2.2 = mst.mkSaltCache := by
  have hEq := evalAuthM5RecvSchedule_g3_7_mkc_set P mst mst.hyb mst.mkSaltCache kE bE opk? secrets msg
  rw [show { mst with hyb := mst.hyb, mkSaltCache := mst.mkSaltCache } = mst from rfl] at hEq
  rw [hEq, support_map] at hr; rcases hr with ⟨_, _, rfl⟩; rfl

private theorem evalAuthM5RecvScheduleMkPure_mkc_used {S : Setup} (P : Primitives) (idx : Nat)
    (mkSt : AuthM5MkState S) (p : PreparedAuthM5Recv S)
    (hMkcUsed : ∀ e ∈ mkSt.mst.mkSaltCache, mkSt.mst.hyb.base.usedSendSessions.contains e.1.1 = true)
    (hMatchUsed : ∀ s, p.matchedSess? = some s → mkSt.mst.hyb.base.usedSendSessions.contains s.sid = true)
    {schedRes : AuthM5RecvScheduleRes S}
    (hSched : schedRes ∈ support (evalAuthM5RecvScheduleMkPure P idx mkSt p)) :
    ∀ e ∈ schedRes.2.2.2.2, mkSt.mst.hyb.base.usedSendSessions.contains e.1.1 = true := by
  unfold evalAuthM5RecvScheduleMkPure at hSched
  cases hm : p.matchedSess? with
  | none =>
    rw [hm] at hSched; rw [evalAuthM5RecvSchedule_g3_7_mkc_eq P _ _ _ _ _ _ hSched]; exact hMkcUsed
  | some s =>
    rw [hm] at hSched; have hsUsed := hMatchUsed s hm
    cases heph : p.sameEph
    · rw [heph] at hSched; simp only [Bool.false_eq_true, ↓reduceIte] at hSched
      rw [evalAuthM5RecvSchedule_g3_7_mkc_eq P _ _ _ _ _ _ hSched]; exact hMkcUsed
    · rw [heph] at hSched; simp only [↓reduceIte] at hSched
      cases hSpqr : P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => rw [hSpqr] at hSched; simp only [support_pure, Set.mem_singleton_iff] at hSched; subst hSched; exact hMkcUsed
      | some sp =>
        rw [hSpqr] at hSched; rcases sp with ⟨_, spqrSalt?⟩; dsimp only at hSched
        rcases MonadAttach.mem_support_bind.mp hSched with ⟨mkPair, hMk, hDec⟩
        have hMkcPair : ∀ e ∈ mkPair.2, mkSt.mst.hyb.base.usedSendSessions.contains e.1.1 = true := by
          unfold evalTypeAMkPure at hMk
          cases hSl : lookupMkSlot mkSt.slotOfSid s.sid with
          | none => rw [hSl] at hMk; simp only [support_pure, Set.mem_singleton_iff] at hMk; subst hMk; exact hMkcUsed
          | some c =>
            rw [hSl] at hMk
            by_cases hLt : c < idx
            · simp only [hLt, ↓reduceIte] at hMk
              cases hSame : sameSaltKey spqrSalt? s.spqrSalt?
              · rw [hSame] at hMk; simp only [Bool.false_eq_true, ↓reduceIte] at hMk
                intro e he; rcases evalMkSaltCache_support_mem _ _ _ hMk e he with he' | hEq
                · exact hMkcUsed e he'
                · rw [hEq]; exact hsUsed
              · rw [hSame] at hMk; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hMk; subst hMk; exact hMkcUsed
            · simp only [hLt, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hMk; subst hMk; exact hMkcUsed
        cases hDecC : P.aeadDec mkPair.1 p.ad p.msg.aeadCt <;>
          (rw [hDecC] at hDec; simp only [support_pure, Set.mem_singleton_iff] at hDec; subst hDec; exact hMkcPair)

private theorem authM5MkStepCore_sendCount_eq (S : Setup) (P : Primitives) (idx : Nat)
    (ms? : Option Bytes) (q : AuthQuery S) (mkSt : AuthM5MkState S) :
    ∀ x ∈ support (authM5MkStepCore S P idx ms? q mkSt),
      x.2.sendCount = if isAuthSendQuery (.inr q) then mkSt.sendCount + 1 else mkSt.sendCount := by
  unfold authM5MkStepCore; intro x hx; dsimp only at hx
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    dsimp only at hx; simp only [isAuthSendQuery, ↓reduceIte]; split at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    · rcases MonadAttach.mem_support_bind.mp hx with ⟨p?, _, hx⟩
      cases p? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
      | some p =>
        rcases MonadAttach.mem_support_bind.mp hx with ⟨_, _, hx⟩
        unfold finishPreparedSendMkPure at hx
        cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
        | some _ => rw [hSp] at hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    dsimp only at hx; simp only [isAuthSendQuery, ↓reduceIte]; split at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; rfl
    · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    simp only [isAuthSendQuery, ↓reduceIte]
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨_, _, rfl⟩; rfl

private theorem lookupMkSlot_cons_old {S : Setup} {s : AuthM5MkState S} (hSlot : MkSlotInv s)
    {sid : SessionId S} {p : PreparedAuthM5Send S}
    (hSid : p.sid = sid) (hNotUsed : s.mst.hyb.base.usedSendSessions.contains sid = false) :
    ∀ x ∈ s.mst.hyb.idealSessions,
      lookupMkSlot ((p.sid, s.sendCount) :: s.slotOfSid) x.sid = lookupMkSlot s.slotOfSid x.sid := fun x hx => by
  have hNe : p.sid ≠ x.sid := fun hEq => by
    have h1 := hSlot.ideal_used x hx; rw [← hEq, hSid, hNotUsed] at h1; cases h1
  simp [lookupMkSlot, beq_false_of_ne hNe]

private theorem finishSend_valid_slot {S : Setup} (P : Primitives) {s : AuthM5MkState S}
    (hV : ValidAuthM5 S P s.mst) (hSlot : MkSlotInv s)
    {sid : SessionId S} (hIsSid : IsSendSessionId S sid) {p : PreparedAuthM5Send S}
    (hSid : p.sid = sid) (hNotUsed : s.mst.hyb.base.usedSendSessions.contains sid = false)
    (mkSeed ck1_1 : Bytes) (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes)
    (mk : MessageKeys) (ad aeadCt : Bytes) :
    let mst' := (p.finish mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt s.mst).2
    let slotOfSid' := if p.isIdealSend then (p.sid, s.sendCount) :: s.slotOfSid else s.slotOfSid
    ValidAuthM5 S P mst' ∧ MkSlotInv { mst := mst', sendCount := s.sendCount + 1, slotOfSid := slotOfSid' } := by
  have hNU : s.mst.hyb.base.usedSendSessions.contains p.sid = false := hSid ▸ hNotUsed
  refine ⟨?_, mkSlotInv_finishSend hSlot p hNU mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt⟩
  dsimp only [PreparedAuthM5Send.finish]; rw [finishAuthM5SendNoP_eq P]
  exact hV.finishSend p.sid (hSid ▸ hIsSid) hNU p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
    p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon
    p.drKey p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain p.roCache' p.rootRoCache'

private theorem authM5MkCutStep_preserves_valid_slot (S : Setup) (P : Primitives) (idx : Nat)
    (q : AuthQuery S) (mkSt : AuthM5MkState S)
    (hV : ValidAuthM5 S P mkSt.mst) (hI : MkSlotInv mkSt) :
    ∀ x ∈ support (authM5MkCutStep S P idx q mkSt), ValidAuthM5 S P x.2.mst ∧ MkSlotInv x.2 := by
  unfold authM5MkCutStep authM5MkStepCore
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split
    · intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨hV, mkSlotInv_incSend hI mkSt.mst rfl rfl rfl⟩
    · intro x hx; rcases MonadAttach.mem_support_bind.mp hx with ⟨p?, hp?, hx⟩
      cases p? with
      | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hV, mkSlotInv_incSend hI mkSt.mst rfl rfl rfl⟩
      | some p =>
        obtain ⟨hSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed true false P _ u bundle m0 m1 mkSt.mst hp?
        rcases MonadAttach.mem_support_bind.mp hx with ⟨ckPair, _, hx⟩
        unfold finishPreparedSendMkPure at hx
        cases hSpqr : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none => rw [hSpqr] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hV.withCaches _ _ _ _, mkSlotInv_incSend hI _ rfl rfl rfl⟩
        | some sp =>
          rw [hSpqr] at hx; rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only at hx
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨mk, _, rfl⟩
          exact finishSend_valid_slot P hV hI (by trivial) hSid hNotUsed ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk _ _
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    dsimp only; split
    · intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hV, hI⟩
    · rename_i p hp
      obtain ⟨hTag, hVP⟩ := by
        first | exact prepareAuthM5RecvOPKPure_valid true P k j o msg mkSt.mst hV hp
              | exact prepareAuthM5RecvNoOPKPure_valid true P k j l msg mkSt.mst hV hp
      have hSp : PreparedAuthM5RecvSpec P mkSt.mst p := by
        first | exact prepareAuthM5RecvOPKPure_spec true P k j o msg mkSt.mst hp
              | exact prepareAuthM5RecvNoOPKPure_spec true P k j l msg mkSt.mst hp
      intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨schedRes, hSched, rfl⟩
      exact ⟨authM5RecvTag_finishPure_preserves_valid true P p.tag schedRes (hTag ▸ hVP),
        mkSlotInv_recvFinish hI P p.tag schedRes (by rw [hSp.base]) hSp.ideal
          (evalAuthM5RecvScheduleMkPure_mkc_used P idx mkSt p hI.mkc_used
            (fun s hm => hI.ideal_used s (List.mem_of_find?_eq_some (hm ▸ hSp.matched).symm)) hSched)⟩
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨authM5Step_other_preserves_valid .g3_7_send true P _ mkSt.mst
        ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hV y hy,
      mkSlotInv_other hI _ ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ y hy⟩

/-! ## Cutoff endpoints (`idx = 0` equals `.g3_7_send`; `idx = N_send_tot` equals `.g3_8_send`) -/

private theorem authM5SendStep_eq_prepare_g3_7_8 (stage : AuthM5Stage) (S : Setup) (P : Primitives)
    (cut : Nat) (mkSt : AuthM5MkState S) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hNotWon : (true && mkSt.mst.hyb.base.hasWonAuth) = false)
    (hRk : stage.idealRkSend = true) (hCk : stage.idealCkSend = true)
    (hAead : stage.idealFreshAead = false)
    (hCut : stage.idealMkSend = decide (mkSt.sendCount < cut)) :
    authM5SendStep stage S P sid u bundle m0 m1 mkSt.mst =
      Prod.map id AuthM5MkState.mst <$> (
        prepareAuthM5SendPure true false P sid u bundle m0 m1 mkSt.mst >>= fun p? =>
          match p? with
          | none => pure (.noneResp, { mkSt with sendCount := mkSt.sendCount + 1 })
          | some p =>
            sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
              finishPreparedSendMkPure P cut mkSt.sendCount p ckPair.1 ckPair.2 mkSt) := by
  rw [authM5SendStep_eq_prepare stage P sid u bundle m0 m1 mkSt.mst hNotWon hAead hRk, map_bind]
  refine bind_congr fun p? => ?_
  cases p? with
  | none => simp [map_pure]
  | some p =>
    dsimp only
    rw [show sampleCkG3_7Pure P p.isIdealSend p.ck1_0 =
        (if stage.idealCkSend && p.isIdealSend then sampleBytes32 >>= fun ms => sampleBytes32 >>= fun cn => pure (ms, cn)
         else pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0)) by
      unfold sampleCkG3_7Pure; simp only [hCk, Bool.true_and]]
    rw [map_bind]; refine bind_congr fun ckPair => ?_
    unfold finishPreparedSendMkPure sampleMkSendPure; dsimp only
    cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none => simp [map_pure]
    | some _ =>
      dsimp only [PreparedAuthM5Send.finish]; rw [hCut, map_bind]
      cases p.isIdealSend
      · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure, Prod.map, id_eq]
      · by_cases hLt : mkSt.sendCount < cut
        · simp only [hLt, decide_true, Bool.true_and, ↓reduceIte, map_pure, Prod.map, id_eq]
        · simp only [hLt, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure, Prod.map, id_eq]

private theorem authM5MkCutStep_won_eq (stage : AuthM5Stage) {S : Setup} (P : Primitives) (idx : Nat)
    (gq : AuthQuery S) (mkSt : AuthM5MkState S) (hWon : (true && mkSt.mst.hyb.base.hasWonAuth) = true) :
    authM5Step stage true S P gq mkSt.mst =
      Prod.map id AuthM5MkState.mst <$> authM5MkCutStep S P idx gq mkSt := by
  unfold authM5Step authM5MkCutStep authM5MkStepCore
  cases gq with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    dsimp only; simp only [hWon, ↓reduceIte]; split
    · simp [map_pure]
    · unfold prepareAuthM5SendPure; simp only [hWon, ↓reduceIte, pure_bind, map_pure, Prod.map, id_eq]
  | recvOPK _ _ _ _ => dsimp only; unfold prepareAuthM5RecvOPKPure; simp only [hWon, ↓reduceIte, map_pure, Prod.map, id_eq]
  | recvNoOPK _ _ _ _ => dsimp only; unfold prepareAuthM5RecvNoOPKPure; simp only [hWon, ↓reduceIte, map_pure, Prod.map, id_eq]
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    simp only [authM5Step, hWon, ↓reduceIte, pure_bind, map_pure, Prod.map, id_eq]

private theorem authM5Step_eq_mkCutStep (stage : AuthM5Stage) (S : Setup) (P : Primitives) (cut : Nat)
    (gq : AuthQuery S) (mkSt : AuthM5MkState S)
    (hRk : stage.idealRkSend = true) (hCk : stage.idealCkSend = true) (hAead : stage.idealFreshAead = false)
    (hCut : isAuthSendQuery (.inr gq) → stage.idealMkSend = decide (mkSt.sendCount < cut))
    (hRecv : ∀ (p : PreparedAuthM5Recv S), PreparedAuthM5RecvSpec P mkSt.mst p →
      evalAuthM5RecvSchedule stage P { mkSt.mst with hyb := p.hstDec }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg = evalAuthM5RecvScheduleMkPure P cut mkSt p) :
    authM5Step stage true S P gq mkSt.mst =
      Prod.map id AuthM5MkState.mst <$> authM5MkCutStep S P cut gq mkSt := by
  cases hWon : (true && mkSt.mst.hyb.base.hasWonAuth)
  · cases gq with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      unfold authM5Step authM5MkCutStep authM5MkStepCore; dsimp only; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
      split; · simp [map_pure]
      exact authM5SendStep_eq_prepare_g3_7_8 stage S P cut mkSt _ u bundle m0 m1 hWon hRk hCk hAead (hCut trivial)
    | recvOPK k j o msg | recvNoOPK k j l msg =>
      have hOpt : ∀ (p? : Option (PreparedAuthM5Recv S)), (∀ p, p? = some p → PreparedAuthM5RecvSpec P mkSt.mst p) →
          (match p? with | none => pure (AuthResponse.noneResp, mkSt.mst) | some p => evalAuthM5RecvSchedule stage P { mkSt.mst with hyb := p.hstDec } p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun r => pure (p.tag.finishPure true P r)) =
          Prod.map id AuthM5MkState.mst <$> (match p? with | none => pure (AuthResponse.noneResp, mkSt) | some p => evalAuthM5RecvScheduleMkPure P cut mkSt p >>= fun sr => let r := p.tag.finishPure true P sr; pure (r.1, { mkSt with mst := r.2 })) := fun p? hP => by
        cases p? with | none => simp | some p => dsimp only; rw [hRecv p (hP p rfl), map_bind]; exact bind_congr fun _ => by simp [map_pure]
      unfold authM5MkCutStep authM5MkStepCore
      first
      | (rw [authM5Step_recvOPK_eq_prep]; exact hOpt _ fun p hp => prepareAuthM5RecvOPKPure_spec true P k j o msg mkSt.mst hp)
      | (rw [authM5Step_recvNoOPK_eq_prep]; exact hOpt _ fun p hp => prepareAuthM5RecvNoOPKPure_spec true P k j l msg mkSt.mst hp)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      unfold authM5MkCutStep authM5MkStepCore
      simp only [authM5Step, hWon, Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, Prod.map, id_eq, Prod.mk.eta, bind_pure]
  · exact authM5MkCutStep_won_eq stage P cut gq mkSt hWon

private theorem authM5MkCutExp_zero_eq_g3_7 (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    authM5MkCutExp S P 0 A = authM5Exp .g3_7_send S P A := by
  unfold authM5MkCutExp authM5Exp authM5ExpWith
  refine bind_congr fun secb => ?_; symm
  refine simulateQ_proj_inv_obs_m5 (fun s : AuthM5MkState S => s.mst) (fun _ => True)
    (authM5MkCutImpl S P 0) (pqxdhAuthM5Impl1Key .g3_7_send true S P) (fun gq mkSt _ => ⟨?_, fun _ _ => trivial⟩)
    A.run (AuthM5MkState.empty S secb) trivial
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) (fun x => finalizeAuthM5 S P true secb x.1 x.2) (fun _ _ => rfl)
  refine authM5Step_eq_mkCutStep .g3_7_send S P 0 gq mkSt rfl rfl rfl (fun _ => by simp [AuthM5Stage.idealMkSend]) fun p hSp => ?_
  unfold evalAuthM5RecvScheduleMkPure
  cases hm : p.matchedSess? with
  | none => rfl
  | some s =>
    have hSE := hSp.sameEph; rw [hm] at hSE; dsimp only at hSE; rw [hSE]
    cases hE : (P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]; unfold evalAuthM5RecvSchedule
      dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend, AuthM5Stage.forcedNone]
      rw [hSp.hst, hSp.base, hSp.ideal, ← hSp.matched, hm, ← hSp.ad]; dsimp only; simp only [hE, ↓reduceIte, Bool.false_eq_true, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => rfl
      | some _ => dsimp only; unfold evalTypeAMkPure; cases lookupMkSlot mkSt.slotOfSid s.sid <;> simp only [Nat.not_lt_zero, ↓reduceIte, pure_bind] <;> rfl

private theorem authM5MkCutExp_end_eq_g3_8 (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    authM5MkCutExp S P S.N_send_tot A.1 = authM5Exp .g3_8_send S P A.1 := by
  unfold authM5MkCutExp authM5Exp authM5ExpWith
  refine bind_congr fun secb => ?_; symm
  refine simulateQ_proj_bound_obs_m5 isAuthSendQuery (fun s : AuthM5MkState S => s.mst)
    (fun k s => s.sendCount + k ≤ S.N_send_tot ∧ ValidAuthM5 S P s.mst ∧ MkSlotInv s)
    (authM5MkCutImpl S P S.N_send_tot) (pqxdhAuthM5Impl1Key .g3_8_send true S P)
    (fun hLe hI => ⟨by omega, hI.2.1, hI.2.2⟩) (fun gq k mkSt hInv hPos => ?_)
    A.1.run S.N_send_tot A.2.2.1 (AuthM5MkState.empty S secb)
    ⟨by simp [AuthM5MkState.empty], validAuthM5_empty S P secb, mkSlotInv_empty S secb⟩
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) (fun x => finalizeAuthM5 S P true secb x.1 x.2) (fun _ _ _ => rfl)
  obtain ⟨hCntLe, hV, hSlot⟩ := hInv
  refine ⟨?_, fun x hx => ?_⟩
  · refine authM5Step_eq_mkCutStep .g3_8_send S P S.N_send_tot gq mkSt rfl rfl rfl
      (fun hs => by have := hPos hs; simp [AuthM5Stage.idealMkSend, show mkSt.sendCount < S.N_send_tot by omega]) fun p hSp => ?_
    unfold evalAuthM5RecvScheduleMkPure
    cases hm : p.matchedSess? with
    | none =>
      unfold evalAuthM5RecvSchedule
      simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend, AuthM5Stage.forcedNone, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
      rw [hSp.hst, hSp.ideal, ← hSp.matched, hm]
    | some s =>
      have hSE := hSp.sameEph; have hM := hSp.matched; rw [hm] at hSE hM; dsimp only at hSE; rw [hSE]
      obtain ⟨c, hcSlot, hcLt⟩ := hSlot.ideal_has_slot s (List.mem_of_find?_eq_some hM.symm)
      cases hE : (P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk)
      · simp only [Bool.false_eq_true, ↓reduceIte]; unfold evalAuthM5RecvSchedule
        simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend, AuthM5Stage.forcedNone, ↓reduceIte, Bool.false_eq_true]
        rw [hSp.hst, hSp.ideal, ← hM]; dsimp only; simp only [hE, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]; unfold evalAuthM5RecvSchedule
        simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend, AuthM5Stage.forcedNone, ↓reduceIte, Bool.false_eq_true]
        rw [hSp.hst, hSp.base, hSp.ideal, ← hM, ← hSp.ad]; dsimp only; simp only [hE, ↓reduceIte, pure_bind]
        cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
        | none => rfl
        | some sp => dsimp only; unfold evalTypeAMkPure; rw [hcSlot]; simp only [show c < S.N_send_tot by omega, ↓reduceIte]; cases sameSaltKey sp.2 s.spqrSalt? <;> simp only [↓reduceIte, Bool.false_eq_true, pure_bind] <;> rfl
  · obtain ⟨hVx, hIx⟩ := authM5MkCutStep_preserves_valid_slot S P S.N_send_tot gq mkSt hV hSlot x hx
    have hEq := authM5MkStepCore_sendCount_eq S P S.N_send_tot none gq mkSt x hx
    refine ⟨?_, hVx, hIx⟩; by_cases hs : isAuthSendQuery (.inr gq) <;> [have := hPos hs; skip] <;> (simp only [hs, ↓reduceIte] at hEq ⊢; omega)

/-! ## Real-oracle branch (`b = true`): equals `authM5MkCutExp idx` -/

private abbrev authM5MkEagerRealStep (S : Setup) (P : Primitives) (idx : Nat) (mkSeedChal : Bytes) :=
  authM5MkStepCore S P idx (some mkSeedChal)

private abbrev MkPrfCache := List (List.Vector UInt8 32 × MessageKeys)
private abbrev MkSaltCache (S : Setup) := List ((SessionId S × List.Vector UInt8 32) × MessageKeys)

private def mkRealChal (P : Primitives) (mkSeedChal : Bytes) : QueryImpl prfMsgKeysSpec ProbComp :=
  fun (.derive salt) => pure (P.deriveMsgKeys mkSeedChal (some salt.toList))

private abbrev projMkCache {S : Setup} (P : Primitives) (x : AuthM5MkState S) : AuthM5MkState S :=
  { x with mst := cacheAuthAdvKeysM5 P x.mst }

private theorem authM5MkStepCore_other_eq {S : Setup} (P : Primitives) (idx : Nat) (ms? : Option Bytes)
    (q : AuthQuery S) (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q)) (t : AuthM5MkState S) :
    authM5MkStepCore S P idx ms? q t =
      (authM5Step .g3_7_send true S P q t.mst >>= fun r => pure (r.1, { t with mst := r.2 })) := by
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl

private theorem prfMkSendStepChal_other_eq {S : Setup} (idx : Nat)
    (q : AuthQuery S) (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q)) (t : AuthM5MkState S) :
    prfMkSendStepChal S idx q t =
      (embedPrim (stepAuthM5OtherPrim true S q t.mst) >>= fun r => pure (r.1, { t with mst := r.2 })) := by
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl

private def setSlotMkSeed {S : Setup} (P : Primitives) (idx : Nat) (mkSeedChal : Bytes)
    (mkSt : AuthM5MkState S) : AuthM5MkState S :=
  let mstC := cacheAuthAdvKeysM5 P mkSt.mst
  let ideal' := mstC.hyb.idealSessions.map (fun s =>
    if lookupMkSlot mkSt.slotOfSid s.sid == some idx then { s with mkSeed := mkSeedChal } else s)
  { mkSt with mst := { mstC with hyb := { mstC.hyb with idealSessions := ideal' } } }

private theorem setSlotMkSeed_mk {S : Setup} (P : Primitives) (idx : Nat) (mkSeedChal : Bytes)
    (mst : AuthM5State S) (sc : Nat) (tbl : List (SessionId S × Nat))
    (hAdv : ValidAdvKeysPow8 P mst.hyb.base.advKeys) :
    setSlotMkSeed P idx mkSeedChal { mst := mst, sendCount := sc, slotOfSid := tbl } =
      { mst := { mst with hyb := { mst.hyb with
          idealSessions := mst.hyb.idealSessions.map (fun s =>
            if lookupMkSlot tbl s.sid == some idx then { s with mkSeed := mkSeedChal } else s) } }
        sendCount := sc, slotOfSid := tbl } := by
  unfold setSlotMkSeed; dsimp only; rw [cacheAuthAdvKeysM5_eq_self_of_valid P mst hAdv]

private theorem evalAuthM5RecvSchedule_g3_7_setSlotMkSeed {S : Setup} (P : Primitives)
    (idx : Nat) (mkSeedChal : Bytes) (tbl : List (SessionId S × Nat))
    (mst : AuthM5State S) (kE : PrincipalEntry) (bE : SpkBundleEntry)
    (opk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (hNotSameEph : ∀ s, mst.hyb.idealSessions.find?
        (matchIdealAuthHandshake P kE.ikAPk bE.spkPk opk? bE.pqspkPk msg.hdr) = some s →
        (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) = false) :
    let ideal' := mst.hyb.idealSessions.map (fun s =>
      if lookupMkSlot tbl s.sid == some idx then { s with mkSeed := mkSeedChal } else s)
    evalAuthM5RecvSchedule .g3_7_send P { mst with hyb := { mst.hyb with idealSessions := ideal' } }
        kE bE opk? secrets msg =
      evalAuthM5RecvSchedule .g3_7_send P mst kE bE opk? secrets msg := by
  intro ideal'; unfold evalAuthM5RecvSchedule
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend, AuthM5Stage.forcedNone]
  rw [list_find?_map_of_pred _ _ (fun s => by split <;> rfl)]
  cases hm : mst.hyb.idealSessions.find? _ with
  | none => rfl
  | some s =>
    have hE := hNotSameEph s hm; dsimp only [Option.map_some]
    split <;> simp only [hE, Bool.false_eq_true, ↓reduceIte]

private theorem cacheAuthAdvKeysM5_idem {S : Setup} (P : Primitives) (mst : AuthM5State S) :
    cacheAuthAdvKeysM5 P (cacheAuthAdvKeysM5 P mst) = cacheAuthAdvKeysM5 P mst := by
  unfold cacheAuthAdvKeysM5; simp [List.map_map, Function.comp_def]

private theorem authM5Step_other_cache (stage : AuthM5Stage) {S : Setup} (P : Primitives)
    (q : AuthQuery S) (mst : AuthM5State S)
    (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q)) :
    Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step stage true S P q (cacheAuthAdvKeysM5 P mst) =
      Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step stage true S P q mst := by
  rw [← simulateQ_stepAuthM5OtherPrim true P stage q (cacheAuthAdvKeysM5 P mst) hOther,
    cacheAuthAdvKeysM5_idem, simulateQ_stepAuthM5OtherPrim true P stage q mst hOther]

private theorem authM5Step_other_mkc_set (stage : AuthM5Stage) {S : Setup} (P : Primitives)
    (q : AuthQuery S) (mst : AuthM5State S)
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q)) :
    authM5Step stage true S P q { mst with mkSaltCache := mkc' } =
      (fun r => (r.1, { r.2 with mkSaltCache := mkc' })) <$> authM5Step stage true S P q mst := by
  unfold authM5Step
  cases hWon : mst.hyb.base.hasWonAuth
  · simp only [hWon, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets => simp only [map_bind, map_pure]
  · simp only [hWon, Bool.true_and, ↓reduceIte, map_pure]

private theorem authM5Step_other_id_mkc_support (stage : AuthM5Stage) {S : Setup} (P : Primitives)
    (q : AuthQuery S) (mst : AuthM5State S)
    (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q)) :
    ∀ z ∈ support (authM5Step stage true S P q mst),
      z.2.hyb.idealSessions = mst.hyb.idealSessions ∧ z.2.mkSaltCache = mst.mkSaltCache := by
  intro z hz; unfold authM5Step at hz; dsimp only at hz
  cases hWon : (true && mst.hyb.base.hasWonAuth)
  · rw [hWon] at hz; simp only [Bool.false_eq_true, ↓reduceIte] at hz
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOther.1 trivial)
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOther.2 trivial)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hz
      rcases hz with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩
  · rw [hWon] at hz; simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact ⟨rfl, rfl⟩

/-- Parameterized simulation of the send step in `prfMkSendStepChal` under any stateful
    `prfMsgKeysSpec` challenger oracle `chal`. -/
private theorem simulateQ_prfMkSend_send_stateT {S : Setup} {σ : Type} (P : Primitives)
    (chal : QueryImpl prfMsgKeysSpec (StateT σ ProbComp)) (idx : Nat)
    (s : AuthM5MkState S) (cst : σ)
    (hV : ValidAuthM5 S P s.mst) (hAdv : ValidAdvKeysPow8 P s.mst.hyb.base.advKeys)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) :
    let fullImpl := (primBaseImpl P).liftTarget (StateT σ ProbComp) + chal
    (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ fullImpl (
      embedPrim (prepareAuthM5SendPrim true false S sid u bundle m0 m1 s.mst) >>= fun p? =>
        match p? with
        | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
        | some p =>
          embedPrim (sampleCkG3_7Prim p.isIdealSend p.ck1_0) >>= fun ckPair =>
            finishPreparedSendMkChal idx s.sendCount p ckPair.1 ckPair.2 s)).run cst =
    (prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, ({ s with sendCount := s.sendCount + 1 }, cst))
      | some p =>
        sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
          match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
          | none => pure (.noneResp, ({ s with
              mst := { s.mst with hyb := { s.mst.hyb with base :=
                { s.mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
              sendCount := s.sendCount + 1 }, cst))
          | some (_, spqrSalt?, pqRatchetMsg) =>
            (if p.isIdealSend then
              if s.sendCount < idx then (·, cst) <$> sampleMessageKeys80
              else if s.sendCount == idx then (chal (.derive (effectiveHkdfSaltBytes spqrSalt?))).run cst
              else pure (P.deriveMsgKeys ckPair.1 spqrSalt?, cst)
             else pure (P.deriveMsgKeys ckPair.1 spqrSalt?, cst)) >>= fun mkPair =>
              let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
              let aeadCt := P.aeadEnc mkPair.1 ad p.msgPlain
              let (resp, mst') := p.finish ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mkPair.1 ad aeadCt s.mst
              let slotOfSid' := if p.isIdealSend then (p.sid, s.sendCount) :: s.slotOfSid else s.slotOfSid
              pure (resp, ({ mst := mst', sendCount := s.sendCount + 1, slotOfSid := slotOfSid' }, mkPair.2))) := by
  intro fullImpl
  rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal,
    simulateQ_prepareAuthM5SendPrim _ _ _ _ _ _ _ _ _ _ hV hAdv, bind_map_left, map_bind]
  refine bind_congr fun p? => ?_
  cases p? with
  | none => simp [map_pure]
  | some p =>
    rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal, simulateQ_sampleCkG3_7Prim, bind_map_left, map_bind]
    refine bind_congr fun ckPair => ?_
    unfold finishPreparedSendMkChal
    rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal, simulateQ_primQ_spqrInitSend_m5, map_pure, pure_bind]
    cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none => simp [map_pure]
    | some sp =>
      rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only; rw [simulateQ_bind, StateT.run_bind]
      have hMk : (simulateQ fullImpl (sampleMkSendChal idx s.sendCount p.isIdealSend ckPair.1 spqrSalt?)).run cst =
          (if p.isIdealSend then
            if s.sendCount < idx then (·, cst) <$> sampleMessageKeys80
            else if s.sendCount == idx then (chal (.derive (effectiveHkdfSaltBytes spqrSalt?))).run cst
            else pure (P.deriveMsgKeys ckPair.1 spqrSalt?, cst)
           else pure (P.deriveMsgKeys ckPair.1 spqrSalt?, cst)) := by
        unfold sampleMkSendChal; cases p.isIdealSend
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [simulateQ_embedPrim_stateT P chal, simulateQ_primQ_deriveMsgKeys_m5, map_pure]
        · simp only [↓reduceIte]; split
          · rw [simulateQ_embedPrim_stateT P chal, simulateQ_embedUnif]
          · split
            · exact simulateQ_mkChalQ_stateT P chal _ cst
            · rw [simulateQ_embedPrim_stateT P chal, simulateQ_primQ_deriveMsgKeys_m5, map_pure]
      rw [hMk, map_bind]; refine bind_congr fun _ => ?_
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal,
        simulateQ_primQ_aeadEnc_m5, map_pure, pure_bind, simulateQ_pure, StateT.run_pure, map_pure]

private theorem prfMkSend_real_step_send {S : Setup} (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (idx : Nat) (mkSeedChal : Bytes) (s : AuthM5MkState S)
    (hV : ValidAuthM5 S P s.mst) (hAdv : ValidAdvKeysPow8 P s.mst.hyb.base.advKeys) (hSlot : MkSlotInv s)
    (sid : SessionId S) (hIsSid : IsSendSessionId S sid)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) :
    let proj := setSlotMkSeed P idx mkSeedChal
    let lhs := simulateQ (primBaseImpl P + mkRealChal P mkSeedChal) (
      embedPrim (prepareAuthM5SendPrim true false S sid u bundle m0 m1 s.mst) >>= fun p? =>
        match p? with
        | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
        | some p =>
          embedPrim (sampleCkG3_7Prim p.isIdealSend p.ck1_0) >>= fun ckPair =>
            finishPreparedSendMkChal idx s.sendCount p ckPair.1 ckPair.2 s)
    let rhs := Prod.map id (projMkCache P) <$> (
      prepareAuthM5SendPure true false P sid u bundle m0 m1 (proj s).mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, { proj s with sendCount := (proj s).sendCount + 1 })
        | some p =>
          sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
            let effSeed := if p.isIdealSend && ((proj s).sendCount == idx) then mkSeedChal else ckPair.1
            finishPreparedSendMkPure P idx (proj s).sendCount p effSeed ckPair.2 (proj s))
    (rhs = Prod.map id proj <$> lhs) ∧
    (∀ x ∈ support lhs, ValidAuthM5 S P x.2.mst ∧ ValidAdvKeysPow8 P x.2.mst.hyb.base.advKeys ∧ MkSlotInv x.2) := by
  intro proj
  have hCacheSelf := cacheAuthAdvKeysM5_eq_self_of_valid P s.mst hAdv
  have hMapAdvSelf := advKeys_map_eq_self_of_valid P s.mst.hyb.base.advKeys hAdv
  have hPrepEq : prepareAuthM5SendPure true false P sid u bundle m0 m1 (proj s).mst =
      prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst := by
    dsimp only [proj, setSlotMkSeed]; rw [hCacheSelf]; rfl
  have hUn := congrArg (Prod.map id Prod.fst <$> ·)
    (simulateQ_prfMkSend_send_stateT P ((mkRealChal P mkSeedChal).liftTarget (StateT Unit ProbComp)) idx s () hV hAdv sid u bundle m0 m1)
  rw [simulateQ_liftTarget_stateless_m5 P (mkRealChal P mkSeedChal)] at hUn
  have hId : ∀ {α : Type} (m : ProbComp α), (fun a => a) <$> m = m := fun m => id_map m
  simp only [Functor.map_map, Prod.map, id_eq, Prod.mk.eta, hId] at hUn
  dsimp only; rw [hUn, hPrepEq]
  constructor
  · rw [map_bind, map_bind, map_bind]
    refine bind_congr_of_support (prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst) _ _ (fun p? hp? => ?_)
    cases p? with
    | none => simp [map_pure, proj, projMkCache, setSlotMkSeed, cacheAuthAdvKeysM5, hMapAdvSelf]
    | some p =>
      obtain ⟨hSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed true false P sid u bundle m0 m1 s.mst hp?
      rw [map_bind, map_bind, map_bind]; refine bind_congr fun ckPair => ?_
      unfold finishPreparedSendMkPure
      cases hSpqr : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => simp [map_pure, proj, projMkCache, setSlotMkSeed, cacheAuthAdvKeysM5, hMapAdvSelf]
      | some sp =>
        rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
        have hMkFin : ∀ (mk : MessageKeys),
            let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
            let aeadCt := P.aeadEnc mk ad p.msgPlain
            let rL := p.finish (if (p.isIdealSend && (s.sendCount == idx)) = true then mkSeedChal else ckPair.1)
              ckPair.2 spqrSalt? pqRatchetMsg mk ad aeadCt (proj s).mst
            let rR := p.finish ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk ad aeadCt s.mst
            let slot' := if p.isIdealSend then (p.sid, s.sendCount) :: s.slotOfSid else s.slotOfSid
            (rL.1, projMkCache P { mst := rL.2, sendCount := s.sendCount + 1, slotOfSid := slot' }) =
            (rR.1, proj { mst := rR.2, sendCount := s.sendCount + 1, slotOfSid := slot' }) := fun mk => by
          intro ad aeadCt
          have hOldSlot := lookupMkSlot_cons_old hSlot hSid hNotUsed
          dsimp only [projMkCache]
          rw [cacheAuthAdvKeysM5_eq_self_of_valid P _ (by
            rw [(finishAuthM5SendNoP_prep_fields p _ ckPair.2 spqrSalt? pqRatchetMsg mk ad aeadCt (proj s).mst).2.1]
            dsimp only [proj, setSlotMkSeed]; rw [hCacheSelf]; exact hAdv)]
          dsimp only [proj]
          conv_rhs => rw [setSlotMkSeed_mk P idx mkSeedChal _ _ _ (by rw [(finishAuthM5SendNoP_prep_fields p ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk _ _ s.mst).2.1]; exact hAdv)]
          dsimp only [setSlotMkSeed]; rw [hCacheSelf]; unfold PreparedAuthM5Send.finish finishAuthM5SendNoP; dsimp only
          cases p.isIdealSend
          · cases p.peerPrincipal?.isSome <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · cases p.peerPrincipal?.isSome <;> (
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, List.map_cons]
              congr 1; congr 1; congr 1; congr 1; congr 1
              · rw [show lookupMkSlot ((p.sid, s.sendCount) :: s.slotOfSid) p.sid = some s.sendCount by simp [lookupMkSlot]]
                by_cases hEqIdx : s.sendCount = idx <;> simp [hEqIdx]
              · exact List.map_congr_left (fun x hx => by simp only [hOldSlot x hx]))
        rw [show (proj s).sendCount = s.sendCount from rfl, show (proj s).slotOfSid = s.slotOfSid from rfl]
        unfold sampleMkSendPure; by_cases hId : p.isIdealSend = true
        · by_cases hLt : s.sendCount < idx
          · simp only [hId, hLt, decide_true, Bool.true_and, ↓reduceIte, map_bind, map_pure, bind_map_left, Prod.map, id_eq]
            exact bind_congr fun mk => congrArg pure (by simpa only [PreparedAuthM5Send.finish, hId, Bool.true_and, ↓reduceIte] using hMkFin mk)
          · by_cases hEq : s.sendCount = idx
            · subst hEq
              simp only [hId, Nat.lt_irrefl, decide_false, beq_self_eq_true, Bool.true_and, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self, mkRealChal, pure_bind, map_pure, Prod.map, id_eq]
              rw [deriveMsgKeys_saltKeyB hWF mkSeedChal spqrSalt? (saltOK_of_spqrInitSend hWF hSpqr)]
              exact congrArg pure (by simpa only [PreparedAuthM5Send.finish, hId, beq_self_eq_true, Bool.true_and, ↓reduceIte] using hMkFin (P.deriveMsgKeys mkSeedChal spqrSalt?))
            · simp only [hId, hLt, decide_false, beq_false_of_ne hEq, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure, Prod.map, id_eq]
              exact congrArg pure (by simpa only [PreparedAuthM5Send.finish, hId, beq_false_of_ne hEq, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] using hMkFin (P.deriveMsgKeys ckPair.1 spqrSalt?))
        · have hIdF := Bool.eq_false_iff.mpr hId
          simp only [hIdF, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure, Prod.map, id_eq]
          exact congrArg pure (by simpa only [PreparedAuthM5Send.finish, hIdF, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hMkFin (P.deriveMsgKeys ckPair.1 spqrSalt?))
  · intro x hx
    simp only [support_map, Set.mem_image] at hx; rcases hx with ⟨⟨r0, s0, u0⟩, hx, rfl⟩
    rcases MonadAttach.mem_support_bind.mp hx with ⟨p?, hp?, hx⟩
    cases p? with
    | none => simp only [support_pure, Set.mem_singleton_iff] at hx; rcases Prod.mk.inj hx with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; exact ⟨hV, hAdv, mkSlotInv_incSend hSlot s.mst rfl rfl rfl⟩
    | some p =>
      obtain ⟨hSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed true false P sid u bundle m0 m1 s.mst hp?
      rcases MonadAttach.mem_support_bind.mp hx with ⟨ckPair, _, hx⟩
      cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; rcases Prod.mk.inj hx with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩; exact ⟨hV.withCaches _ _ _ _, hAdv, mkSlotInv_incSend hSlot _ rfl rfl rfl⟩
      | some sp =>
        rw [hSp] at hx; rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only at hx
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨mkP, _, hEqP⟩
        rcases Prod.mk.inj hEqP with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, _⟩
        set ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
        set aeadCt := P.aeadEnc mkP.1 ad p.msgPlain
        obtain ⟨hV', hS'⟩ := finishSend_valid_slot P hV hSlot hIsSid hSid hNotUsed ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mkP.1 ad aeadCt
        have hAdvEq := (finishAuthM5SendNoP_prep_fields p ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mkP.1 ad aeadCt s.mst).2.1
        exact ⟨hV', by dsimp only [Prod.map, id]; rw [hAdvEq]; exact hAdv, hS'⟩

private theorem prfMkSend_real_step_other {S : Setup} (P : Primitives) (idx : Nat) (mkSeedChal : Bytes)
    (s : AuthM5MkState S) (hV : ValidAuthM5 S P s.mst) (hAdv : ValidAdvKeysPow8 P s.mst.hyb.base.advKeys)
    (hSlot : MkSlotInv s) (q : AuthQuery S) (hOtherP : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q)) :
    let proj := setSlotMkSeed P idx mkSeedChal
    (Prod.map id (projMkCache P) <$> authM5MkEagerRealStep S P idx mkSeedChal q (proj s) =
      Prod.map id proj <$> simulateQ (primBaseImpl P + mkRealChal P mkSeedChal) (prfMkSendStepChal S idx q s)) ∧
    (∀ x ∈ support (simulateQ (primBaseImpl P + mkRealChal P mkSeedChal) (prfMkSendStepChal S idx q s)),
      ValidAuthM5 S P x.2.mst ∧ ValidAdvKeysPow8 P x.2.mst.hyb.base.advKeys ∧ MkSlotInv x.2) := by
  intro proj
  have hCacheSelf := cacheAuthAdvKeysM5_eq_self_of_valid P s.mst hAdv
  unfold authM5MkEagerRealStep
  rw [authM5MkStepCore_other_eq P idx (some mkSeedChal) q hOtherP, prfMkSendStepChal_other_eq idx q hOtherP,
    simulateQ_bind, simulateQ_embedPrim, ← hCacheSelf, simulateQ_stepAuthM5OtherPrim true P .g3_7_send q s.mst hOtherP]
  have hStepCache : authM5Step .g3_7_send true S P q (proj s).mst =
      (fun y => (y.1, { y.2 with hyb := { y.2.hyb with
        idealSessions := y.2.hyb.idealSessions.map (fun x =>
          if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x) } })) <$>
        authM5Step .g3_7_send true S P q s.mst := by
    unfold authM5Step; dsimp only [proj, setSlotMkSeed]; rw [hCacheSelf]
    cases (true && s.mst.hyb.base.hasWonAuth)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases q with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOtherP.1 trivial)
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOtherP.2 trivial)
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets => simp only [map_bind, map_pure]
    · simp only [↓reduceIte, map_pure]
  rw [hStepCache]
  constructor
  · simp only [map_bind, bind_map_left, map_pure, Prod.map, id_eq,
      proj, projMkCache, setSlotMkSeed, simulateQ_pure, cacheAuthAdvKeysM5_idem]
    exact bind_congr fun _ => rfl
  · intro x hx
    simp only [MonadAttach.mem_support_bind, support_map, support_pure, Set.mem_singleton_iff, simulateQ_pure] at hx
    rcases hx with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hS := mkSlotInv_other hSlot q hOtherP z hz
    exact ⟨validAuthM5_cacheAuthAdvKeysM5 P _ (authM5Step_other_preserves_valid .g3_7_send true P q s.mst hOtherP hV z hz),
      validAdvKeysPow8_cacheAuthAdvKeysM5 P z.2,
      ⟨hS.ideal_used, hS.slot_used, hS.slot_lt, hS.slot_inj, hS.ideal_has_slot, hS.ideal_sid_inj, hS.mkc_used⟩⟩

private theorem prfMkSend_real_step_recv {S : Setup} (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (idx : Nat) (mkSeedChal : Bytes) (s : AuthM5MkState S)
    (hAdv : ValidAdvKeysPow8 P s.mst.hyb.base.advKeys) (hSlot : MkSlotInv s) (p : PreparedAuthM5Recv S)
    (hTag : p.tag.hstDec = p.hstDec) (hVP : ValidAuthM5 S P { hyb := p.hstDec })
    (hSp : PreparedAuthM5RecvSpec P s.mst p) :
    let proj := setSlotMkSeed P idx mkSeedChal
    let fId : List (IdealAuthSession S) → List (IdealAuthSession S) :=
      List.map (fun x => if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x)
    let p' : PreparedAuthM5Recv S :=
      { p with
        matchedSess? := p.matchedSess?.map (fun x =>
          if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x)
        hstDec := { p.hstDec with idealSessions := fId p.hstDec.idealSessions }
        tag := p.tag.mapHst (fun h => { h with idealSessions := fId h.idealSessions }) }
    let lhs := simulateQ (primBaseImpl P + mkRealChal P mkSeedChal)
      (evalAuthM5RecvScheduleMkChal idx s p >>= fun schedRes =>
        embedPrim (p.tag.finishPrim true schedRes) >>= fun r => pure (r.1, { s with mst := r.2 }))
    let rhs := Prod.map id (projMkCache P) <$>
      (evalAuthM5RecvScheduleMkPure P idx (proj s) p' >>= fun schedRes =>
        let (resp, mst') := p'.tag.finishPure true P schedRes
        pure (resp, { proj s with mst := mst' }))
    (rhs = Prod.map id proj <$> lhs) ∧
    (∀ x ∈ support lhs, ValidAuthM5 S P x.2.mst ∧ ValidAdvKeysPow8 P x.2.mst.hyb.base.advKeys ∧ MkSlotInv x.2) := by
  intro proj fId p'
  have ⟨hBase, hIdeal, hHst, hMatch, hSameEph, hDhR, hAd⟩ := hSp
  have hCacheSelf := cacheAuthAdvKeysM5_eq_self_of_valid P s.mst hAdv
  have hSchedSim : simulateQ (primBaseImpl P + mkRealChal P mkSeedChal) (evalAuthM5RecvScheduleMkChal idx s p) =
      evalAuthM5RecvScheduleMkPure P idx (proj s) p' := by
    unfold evalAuthM5RecvScheduleMkChal evalAuthM5RecvScheduleMkPure
    dsimp only [p', fId, proj, setSlotMkSeed]; rw [hCacheSelf]
    cases hm : p.matchedSess? with
    | none =>
      dsimp only [Option.map_none]
      rw [simulateQ_embedPrim, simulateQ_evalAuthM5RecvScheduleG3_7Prim P _ p (by rw [hHst, hIdeal, hMatch]) hSameEph hDhR hAd]
      exact (evalAuthM5RecvSchedule_g3_7_setSlotMkSeed P idx mkSeedChal s.slotOfSid
        { s.mst with hyb := p.hstDec } p.kEntry p.bEntry p.opkPk? p.secrets p.msg
        (fun _ h => by rw [hHst, hIdeal, ← hMatch, hm] at h; cases h)).symm
    | some sess =>
      dsimp only [Option.map_some]
      cases heph : p.sameEph
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [simulateQ_embedPrim, simulateQ_evalAuthM5RecvScheduleG3_7Prim P _ p (by rw [hHst, hIdeal, hMatch]) hSameEph hDhR hAd]
        exact (evalAuthM5RecvSchedule_g3_7_setSlotMkSeed P idx mkSeedChal s.slotOfSid
          { s.mst with hyb := p.hstDec } p.kEntry p.bEntry p.opkPk? p.secrets p.msg
          (fun _ h => by rw [hHst, hIdeal, ← hMatch, hm] at h; injection h with hEq; subst hEq; rw [hm, heph] at hSameEph; exact hSameEph.symm)).symm
      · simp only [↓reduceIte]; unfold evalTypeARecvMkChal
        rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
        have hFlds : (if lookupMkSlot s.slotOfSid sess.sid == some idx then { sess with mkSeed := mkSeedChal } else sess).drKey = sess.drKey ∧
            (if lookupMkSlot s.slotOfSid sess.sid == some idx then { sess with mkSeed := mkSeedChal } else sess).rk1 = sess.rk1 ∧
            (if lookupMkSlot s.slotOfSid sess.sid == some idx then { sess with mkSeed := mkSeedChal } else sess).ck1_1 = sess.ck1_1 ∧
            (if lookupMkSlot s.slotOfSid sess.sid == some idx then { sess with mkSeed := mkSeedChal } else sess).sid = sess.sid := by
          split <;> exact ⟨rfl, rfl, rfl, rfl⟩
        rw [hFlds.1, hFlds.2.1, hFlds.2.2.1]
        cases hSpqr : P.spqrInitRecv sess.drKey.pqrKey p.msg.pqRatchetMsg with
        | none => simp
        | some sp =>
          rcases sp with ⟨_, spqrSalt?⟩; dsimp only; rw [simulateQ_bind]
          have hTypeA : simulateQ (primBaseImpl P + mkRealChal P mkSeedChal) (evalTypeAMkChal idx s sess spqrSalt?) =
              evalTypeAMkPure P idx { s with mst := { s.mst with hyb := { s.mst.hyb with idealSessions := fId s.mst.hyb.idealSessions } } }
                (if lookupMkSlot s.slotOfSid sess.sid == some idx then { sess with mkSeed := mkSeedChal } else sess) spqrSalt? := by
            unfold evalTypeAMkChal evalTypeAMkPure; rw [hFlds.2.2.2]
            cases hSl : lookupMkSlot s.slotOfSid sess.sid with
            | none =>
              simp only [simulateQ_bind, simulateQ_embedPrim, simulateQ_pure, Option.none_beq_some, Bool.false_eq_true, ↓reduceIte]
              rw [simulateQ_primQ_deriveMsgKeys_m5, pure_bind]
            | some c =>
              by_cases hLt : c < idx
              · simp only [hLt, ↓reduceIte, show (some c == some idx) = false by simp [Nat.ne_of_lt hLt], Bool.false_eq_true]
                split
                · simp
                · simp only [simulateQ_embedPrim, simulateQ_embedUnif]
              · by_cases hEq : c = idx
                · subst hEq
                  simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, simulateQ_bind, simulateQ_pure,
                    mkChalQ, simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def,
                    OracleQuery.cont_mk, OracleQuery.input_mk, id_map, mkRealChal, pure_bind]
                  exact congrArg pure (Prod.ext (deriveMsgKeysEff_eq hWF mkSeedChal (saltOK_of_spqrInitRecv hWF hSpqr)) rfl)
                · simp only [hLt, beq_false_of_ne hEq, show (some c == some idx) = false by simp [hEq],
                    Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedPrim, simulateQ_pure]
                  rw [simulateQ_primQ_deriveMsgKeys_m5, pure_bind]
          rw [hTypeA]; refine bind_congr fun mkPair => ?_
          rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_primQ_aeadDec_m5, pure_bind]
          cases P.aeadDec mkPair.1 p.ad p.msg.aeadCt <;> simp
  have hLhsEq : simulateQ (primBaseImpl P + mkRealChal P mkSeedChal)
      (evalAuthM5RecvScheduleMkChal idx s p >>= fun schedRes =>
        embedPrim (p.tag.finishPrim true schedRes) >>= fun r => pure (r.1, { s with mst := r.2 })) =
      (evalAuthM5RecvScheduleMkPure P idx (proj s) p' >>= fun schedRes =>
        let r := p.tag.finishPure true P schedRes; pure (r.1, { s with mst := r.2 })) := by
    rw [simulateQ_bind, hSchedSim]; refine bind_congr fun schedRes => ?_
    have hVTag : ValidAuthM5 S P { hyb := p.tag.hstDec } := hTag ▸ hVP; have hSum := hVTag.sum_lengths_le
    rw [simulateQ_bind, simulateQ_embedPrim,
      simulateQ_authM5RecvTag_finishPrim true P p.tag schedRes
        hVTag.principals_le (Nat.le_trans hVTag.sentOPK_le (by omega))
        (Nat.le_trans hVTag.sentNoOPK_le (by omega)), pure_bind, simulateQ_pure]
  dsimp only; rw [hLhsEq]
  constructor
  · rw [map_bind, map_bind]; refine bind_congr fun schedRes => ?_
    obtain ⟨hR1, hR2⟩ := authM5RecvTag_mapHst_ideal_finishPure P fId p.tag schedRes
    obtain ⟨_, hAdvEq, _, _⟩ := authM5RecvTag_finishPure_fields P p.tag schedRes
    have hAdv' : ValidAdvKeysPow8 P (p.tag.finishPure true P schedRes).2.hyb.base.advKeys := by rw [hAdvEq, hBase]; exact hAdv
    simp only [map_pure, Prod.map, id_eq, p', proj, projMkCache, setSlotMkSeed]
    dsimp only at hR1 hR2; rw [hR1, hR2, cacheAuthAdvKeysM5_eq_self_of_valid P _ hAdv']
    unfold cacheAuthAdvKeysM5; dsimp only; rw [advKeys_map_eq_self_of_valid P _ hAdv']
  · intro x hx
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨schedRes, hSched, rfl⟩
    obtain ⟨_, hAdvEq, _, _⟩ := authM5RecvTag_finishPure_fields P p.tag schedRes
    refine ⟨authM5RecvTag_finishPure_preserves_valid true P p.tag schedRes (hTag ▸ hVP),
      by rw [hAdvEq, hBase]; exact hAdv, mkSlotInv_recvFinish hSlot P p.tag schedRes (by rw [hBase]) hIdeal ?_⟩
    exact evalAuthM5RecvScheduleMkPure_mkc_used P idx (proj s) p' hSlot.mkc_used
      (fun sess' hm' => by
        dsimp only [p'] at hm'
        cases hm0 : p.matchedSess? with
        | none => rw [hm0] at hm'; cases hm'
        | some sess0 =>
          rw [hm0] at hm' hMatch; injection hm' with hEqS; subst hEqS
          rw [show (if (lookupMkSlot s.slotOfSid sess0.sid == some idx) = true
              then { sess0 with mkSeed := mkSeedChal } else sess0).sid = sess0.sid by split <;> rfl]
          exact hSlot.ideal_used sess0 (List.mem_of_find?_eq_some hMatch.symm)) hSched

private theorem authM5MkStepCore_strip_cache (S : Setup) (P : Primitives) (idx : Nat)
    (ms? : Option Bytes) (A : AuthAdversary S) (secb : Bool) :
    ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
         (fun q => StateT.mk fun s => Prod.map id (projMkCache P) <$> authM5MkStepCore S P idx ms? q s))
        A.run).run (AuthM5MkState.empty S secb) >>= fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) =
    ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
         (fun q => StateT.mk fun s => authM5MkStepCore S P idx ms? q s))
        A.run).run (AuthM5MkState.empty S secb) >>= fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) := by
  refine simulateQ_proj_inv_obs_m5 (projMkCache P) (fun _ => True)
    (fun q => StateT.mk fun s => authM5MkStepCore S P idx ms? q s)
    (fun q => StateT.mk fun s => Prod.map id (projMkCache P) <$> authM5MkStepCore S P idx ms? q s)
    (fun gq s _ => ⟨?_, fun _ _ => trivial⟩) A.run (AuthM5MkState.empty S secb) trivial
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)
    (fun _ _ => by unfold finalizeAuthM5 projMkCache cacheAuthAdvKeysM5; rfl)
  change Prod.map id (projMkCache P) <$> authM5MkStepCore S P idx ms? gq (projMkCache P s) =
    Prod.map id (projMkCache P) <$> authM5MkStepCore S P idx ms? gq s
  have hRecvC : ∀ (p : PreparedAuthM5Recv S),
      let pC := { p with
        hstDec := { p.hstDec with base := { p.hstDec.base with
          advKeys := p.hstDec.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
        tag := p.tag.mapHst (fun h => { h with base := { h.base with
          advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }) }
      Prod.map id (projMkCache P) <$>
        (evalAuthM5RecvScheduleMkPure P idx { s with mst := cacheAuthAdvKeysM5 P s.mst } pC >>= fun schedRes =>
          let (resp, mst') := pC.tag.finishPure true P schedRes; pure (resp, { s with mst := mst' })) =
      Prod.map id (projMkCache P) <$>
        (evalAuthM5RecvScheduleMkPure P idx s p >>= fun schedRes =>
          let (resp, mst') := p.tag.finishPure true P schedRes; pure (resp, { s with mst := mst' })) := by
    intro p pC
    have hSchedC : evalAuthM5RecvScheduleMkPure P idx { s with mst := cacheAuthAdvKeysM5 P s.mst } pC =
        evalAuthM5RecvScheduleMkPure P idx s p := by
      unfold evalAuthM5RecvScheduleMkPure evalAuthM5RecvSchedule evalTypeAMkPure cacheAuthAdvKeysM5
      cases p.matchedSess? <;> rfl
    rw [hSchedC, map_bind, map_bind]; refine bind_congr fun schedRes => ?_
    obtain ⟨hR1, hR2, _⟩ := authM5RecvTag_mapHst_advKeys_finishPure P p.tag schedRes
    simp only [map_pure, Prod.map, id_eq, projMkCache, pC]; dsimp only at hR1 hR2; rw [hR1, hR2]
  cases gq with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    unfold authM5MkStepCore; dsimp only [projMkCache]; split
    · simp only [map_pure, Prod.map, id_eq, projMkCache, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
    · rw [prepareAuthM5SendPure_cache, map_bind, map_bind]; refine bind_congr fun p? => ?_
      cases p? with
      | none => simp [map_pure, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
      | some p =>
        rw [map_bind, map_bind]; refine bind_congr fun ckPair => ?_
        unfold finishPreparedSendMkPure
        cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none => simp [map_pure, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
        | some _ =>
          dsimp only; rw [map_bind, map_bind]; refine bind_congr fun _ => ?_
          simp only [map_pure, Prod.map, id_eq, finishAuthM5SendNoP]
          cases p.peerPrincipal?.isSome <;> simp [cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    unfold authM5MkStepCore; dsimp only [projMkCache]
    first
    | (rw [prepareAuthM5RecvOPKPure_cache]
       cases prepareAuthM5RecvOPKPure true P k j o msg s.mst with
       | none => simp [map_pure, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
       | some p => exact hRecvC p)
    | (rw [prepareAuthM5RecvNoOPKPure_cache]
       cases prepareAuthM5RecvNoOPKPure true P k j l msg s.mst with
       | none => simp [map_pure, cacheAuthAdvKeysM5, List.map_map, Function.comp_def]
       | some p => exact hRecvC p)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    have hO : ∀ q : AuthQuery S, ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q) →
        Prod.map id (projMkCache P) <$> authM5MkStepCore S P idx ms? q (projMkCache P s) =
          Prod.map id (projMkCache P) <$> authM5MkStepCore S P idx ms? q s := fun q hOq => by
      rw [authM5MkStepCore_other_eq P idx ms? q hOq (projMkCache P s), authM5MkStepCore_other_eq P idx ms? q hOq s]
      have hWrap : ∀ t : AuthM5State S, (Prod.map id (projMkCache P) <$>
          (authM5Step .g3_7_send true S P q t >>= fun r => pure (r.1, { s with mst := r.2 }))) =
          (fun r => (r.1, { s with mst := r.2 })) <$> (Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step .g3_7_send true S P q t) :=
        fun _ => by simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq, projMkCache]
      exact (by simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq, projMkCache] :
          (Prod.map id (projMkCache P) <$> (authM5Step .g3_7_send true S P q (cacheAuthAdvKeysM5 P s.mst) >>= fun r => pure (r.1, { projMkCache P s with mst := r.2 }))) =
          (fun r => (r.1, { s with mst := r.2 })) <$> (Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step .g3_7_send true S P q (cacheAuthAdvKeysM5 P s.mst))).trans
        ((congrArg _ (authM5Step_other_cache .g3_7_send P q s.mst hOq)).trans (hWrap s.mst).symm)
    exact hO _ ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩

private theorem prfMkSend_real_branch_step1 (S : Setup) (P : Primitives)
    (hWF : WellFormedPrimitivesδ P) (idx : Nat) (A : AuthAdversary S)
    (secb : Bool) (mkSeedChal : Bytes) :
    (do
      let (b', finalSt) ← simulateQ (primBaseImpl P + mkRealChal P mkSeedChal)
        (runWithChalStepM5 (prfMkSendStepChal S idx) A.run (AuthM5MkState.empty S secb))
      simulateQ (primBaseImpl P) (finalizeAuthM5Prim S true secb b' finalSt.mst)) =
    ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkState S) ProbComp) +
         (fun q => StateT.mk fun s => authM5MkEagerRealStep S P idx mkSeedChal q s))
        A.run).run (AuthM5MkState.empty S secb) >>=
      fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) := by
  rw [simulateQ_runWithChalStepM5_stateless P (mkRealChal P mkSeedChal)]
  refine Eq.trans ?_ (authM5MkStepCore_strip_cache S P idx (some mkSeedChal) A secb)
  symm
  refine simulateQ_proj_inv_obs_m5 (setSlotMkSeed P idx mkSeedChal)
    (fun s => ValidAuthM5 S P s.mst ∧ ValidAdvKeysPow8 P s.mst.hyb.base.advKeys ∧ MkSlotInv s)
    (fun q => StateT.mk fun s => simulateQ (primBaseImpl P + mkRealChal P mkSeedChal) (prfMkSendStepChal S idx q s))
    (fun q => StateT.mk fun s => Prod.map id (projMkCache P) <$> authM5MkEagerRealStep S P idx mkSeedChal q s)
    (fun gq s ⟨hV, hAdv, hSlot⟩ => ?_) A.run (AuthM5MkState.empty S secb)
    ⟨validAuthM5_empty S P secb, (fun _ h => by cases h), mkSlotInv_empty S secb⟩
    (fun x => simulateQ (primBaseImpl P) (finalizeAuthM5Prim S true secb x.1 x.2.mst))
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)
    (fun r hInv => by
      rw [simulateQ_finalizeAuthM5Prim S P true secb r.1 r.2.mst hInv.1]
      unfold finalizeAuthM5 setSlotMkSeed cacheAuthAdvKeysM5; rfl)
  simp only [StateT.run_mk]
  have hCacheSelf := cacheAuthAdvKeysM5_eq_self_of_valid P s.mst hAdv
  have hMapAdvSelf := advKeys_map_eq_self_of_valid P s.mst.hyb.base.advKeys hAdv
  have hProjMst : (setSlotMkSeed P idx mkSeedChal s).mst = { s.mst with hyb := { s.mst.hyb with
      idealSessions := s.mst.hyb.idealSessions.map (fun x =>
        if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x) } } := by
    dsimp only [setSlotMkSeed]; rw [hCacheSelf]
  cases gq with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [authM5MkEagerRealStep, authM5MkStepCore, prfMkSendStepChal]
    split
    · exact ⟨by simp [map_pure, projMkCache, setSlotMkSeed, cacheAuthAdvKeysM5, hMapAdvSelf],
        fun x hx => by simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx
                       exact ⟨hV, hAdv, mkSlotInv_incSend hSlot s.mst rfl rfl rfl⟩⟩
    · exact prfMkSend_real_step_send P hWF idx mkSeedChal s hV hAdv hSlot _ (by trivial) u bundle m0 m1
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    dsimp only [authM5MkEagerRealStep, authM5MkStepCore, prfMkSendStepChal]
    rw [simulateQ_bind, simulateQ_embedPrim, hProjMst]
    have hRecvOpt : ∀ (p? : Option (PreparedAuthM5Recv S)),
        (∀ p, p? = some p → (p.tag.hstDec = p.hstDec ∧ ValidAuthM5 S P { hyb := p.hstDec }) ∧ PreparedAuthM5RecvSpec P s.mst p) →
        let fId := fun x : IdealAuthSession S => if lookupMkSlot s.slotOfSid x.sid == some idx then { x with mkSeed := mkSeedChal } else x
        let p'? := p?.map fun p => { p with matchedSess? := p.matchedSess?.map fId, hstDec := { p.hstDec with idealSessions := p.hstDec.idealSessions.map fId }, tag := p.tag.mapHst fun h => { h with idealSessions := h.idealSessions.map fId } }
        let lhs := simulateQ (primBaseImpl P + mkRealChal P mkSeedChal) (match p? with | none => pure (.noneResp, s) | some p => evalAuthM5RecvScheduleMkChal idx s p >>= fun sr => embedPrim (p.tag.finishPrim true sr) >>= fun r => pure (r.1, { s with mst := r.2 }))
        let rhs := Prod.map id (projMkCache P) <$> (match p'? with | none => pure (.noneResp, setSlotMkSeed P idx mkSeedChal s) | some p => evalAuthM5RecvScheduleMkPure P idx (setSlotMkSeed P idx mkSeedChal s) p >>= fun sr => let (resp, mst') := p.tag.finishPure true P sr; pure (resp, { setSlotMkSeed P idx mkSeedChal s with mst := mst' }))
        (rhs = Prod.map id (setSlotMkSeed P idx mkSeedChal) <$> lhs) ∧ (∀ x ∈ support lhs, ValidAuthM5 S P x.2.mst ∧ ValidAdvKeysPow8 P x.2.mst.hyb.base.advKeys ∧ MkSlotInv x.2) := fun p? hP => by
      cases p? with
      | none => exact ⟨by simp [map_pure, projMkCache, setSlotMkSeed, cacheAuthAdvKeysM5, hMapAdvSelf], fun x hx => by simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hV, hAdv, hSlot⟩⟩
      | some p => obtain ⟨⟨hT, hVP⟩, hSp⟩ := hP p rfl; exact prfMkSend_real_step_recv P hWF idx mkSeedChal s hAdv hSlot p hT hVP hSp
    first
    | (rw [simulateQ_prepareAuthM5RecvOPKPrim true S P k j o msg s.mst hV hAdv, pure_bind,
          prepareAuthM5RecvOPKPure_map_ideal true P _ (fun _ _ _ _ _ _ => by split <;> rfl) (fun _ => by split <;> rfl)]
       exact hRecvOpt _ fun p hp => ⟨prepareAuthM5RecvOPKPure_valid true P k j o msg s.mst hV hp, prepareAuthM5RecvOPKPure_spec true P k j o msg s.mst hp⟩)
    | (rw [simulateQ_prepareAuthM5RecvNoOPKPrim true S P k j l msg s.mst hV hAdv, pure_bind,
          prepareAuthM5RecvNoOPKPure_map_ideal true P _ (fun _ _ _ _ _ _ => by split <;> rfl) (fun _ => by split <;> rfl)]
       exact hRecvOpt _ fun p hp => ⟨prepareAuthM5RecvNoOPKPure_valid true P k j l msg s.mst hV hp, prepareAuthM5RecvNoOPKPure_spec true P k j l msg s.mst hp⟩)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact prfMkSend_real_step_other P idx mkSeedChal s hV hAdv hSlot _ ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩

private theorem prfMkSend_real_branch_eq (S : Setup) (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (idx : Nat) (A : AuthAdversary S) :
    𝒟[do
        let mkSeedChal ← sampleBytes32
        let secb ← $ᵗ Bool
        let (b', finalSt) ← simulateQ (primBaseImpl P + mkRealChal P mkSeedChal)
          (runWithChalStepM5 (prfMkSendStepChal S idx) A.run (AuthM5MkState.empty S secb))
        simulateQ (primBaseImpl P) (finalizeAuthM5Prim S true secb b' finalSt.mst)] =
      𝒟[authM5MkCutExp S P idx A] := by
  unfold authM5MkCutExp
  rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 ($ᵗ Bool)]
  apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool); intro secb _
  rw [bind_congr (prfMkSend_real_branch_step1 S P hWF idx A secb)]
  refine evalDist_defer_once_sendCount_m5 sampleBytes32 AuthM5MkState.sendCount idx
    (fun mkSeedChal q => StateT.mk fun s => authM5MkEagerRealStep S P idx mkSeedChal q s)
    (authM5MkCutImpl S P idx)
    (fun c q s => authM5MkStepCore_sendCount_eq S P idx (some c) q s)
    (fun q s => authM5MkStepCore_sendCount_eq S P idx none q s)
    (fun c gq s hNe => by
      cases gq with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        dsimp only [authM5MkCutImpl, StateT.run, StateT.mk, authM5MkEagerRealStep, authM5MkCutStep, authM5MkStepCore]
        simp only [beq_false_of_ne (hNe trivial), Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      | _ => rfl)
    (fun gq s hSend hEq cont => by
      cases gq with
      | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
        subst hEq
        dsimp only [authM5MkCutImpl, StateT.run, StateT.mk, authM5MkEagerRealStep, authM5MkCutStep, authM5MkStepCore]
        split
        · simp only [pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
        simp only [bind_assoc]
        rw [OracleComp.evalDist_bind_bind_swap sampleBytes32]
        apply OracleComp.evalDist_bind_congr_of_support; intro p? _
        cases p? with
        | none => simp only [pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
        | some p =>
          unfold sampleCkG3_7Pure; cases hId : p.isIdealSend
          · simp only [hId, Bool.false_eq_true, Bool.false_and, ↓reduceIte, pure_bind]
            exact OracleComp.evalDist_bind_const sampleBytes32 _
          · simp only [hId, ↓reduceIte, Bool.true_and, beq_self_eq_true, bind_assoc, pure_bind]
            rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 sampleBytes32]
            exact OracleComp.evalDist_bind_const sampleBytes32 _
      | _ => exact False.elim hSend)
    A.run (AuthM5MkState.empty S secb) rfl (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)

/-! ## Random-oracle branch (`b = false`): equals `authM5MkCutExp (idx + 1)` -/

private def listToMkSaltFn {S : Setup} (mkc : MkSaltCache S) :
    (SessionId S × List.Vector UInt8 32) → Option MessageKeys :=
  fun k => (mkc.find? (fun e => e.1 == k)).map Prod.snd

private def randMkSaltFn {S : Setup} (idx : Nat) (s : AuthM5MkState S) (prfCache : MkPrfCache) :
    (SessionId S × List.Vector UInt8 32) → Option MessageKeys := fun k =>
  match s.mst.hyb.idealSessions.find? (fun sess => lookupMkSlot s.slotOfSid sess.sid == some idx) with
  | some sStar =>
    if k.1 == sStar.sid && (k.2 != effectiveHkdfSaltBytes sStar.spqrSalt?) then
      (prfCache.find? (fun e => e.1 == k.2)).map Prod.snd
    else listToMkSaltFn s.mst.mkSaltCache k
  | none => listToMkSaltFn s.mst.mkSaltCache k

/-- Invariant for the `b = false` random-oracle execution `(s, prfCache)`. -/
private structure MkRandCacheInv {S : Setup} (P : Primitives) (idx : Nat)
    (s : AuthM5MkState S) (prfCache : MkPrfCache) : Prop where
  valid      : ValidAuthM5 S P s.mst
  advPow8    : ValidAdvKeysPow8 P s.mst.hyb.base.advKeys
  slotInv    : MkSlotInv s
  empty_if   : (∀ sess ∈ s.mst.hyb.idealSessions, lookupMkSlot s.slotOfSid sess.sid ≠ some idx) → prfCache = []
  has_salt0  : ∀ sess ∈ s.mst.hyb.idealSessions, lookupMkSlot s.slotOfSid sess.sid = some idx →
                 prfCache.find? (fun e => e.1 == effectiveHkdfSaltBytes sess.spqrSalt?) =
                   some (effectiveHkdfSaltBytes sess.spqrSalt?, sess.deriveMessageKeys)
  no_mkc_idx : ∀ sess ∈ s.mst.hyb.idealSessions, lookupMkSlot s.slotOfSid sess.sid = some idx →
                 ∀ e ∈ s.mst.mkSaltCache, e.1.1 ≠ sess.sid

/-- Direct relational bisimulation coupling `(s, prfCache)` (random PRF oracle) with `t`
    (cutoff `idx + 1` with cached `advKeys`). -/
private structure MkRandRel {S : Setup} (P : Primitives) (idx : Nat)
    (pair : AuthM5MkState S × MkPrfCache) (t : AuthM5MkState S) : Prop where
  inv     : MkRandCacheInv P idx pair.1 pair.2
  hyb_eq  : t.mst.hyb = pair.1.mst.hyb
  irc_eq  : t.mst.idealRootCache = pair.1.mst.idealRootCache
  sc_eq   : t.sendCount = pair.1.sendCount
  slot_eq : t.slotOfSid = pair.1.slotOfSid
  fn_eq   : listToMkSaltFn t.mst.mkSaltCache = randMkSaltFn idx pair.1 pair.2

private theorem MkRandRel.t_eq_mkc {S : Setup} {P : Primitives} {idx : Nat}
    {s : AuthM5MkState S} {prfCache : MkPrfCache} {t : AuthM5MkState S}
    (hR : MkRandRel P idx (s, prfCache) t) :
    t = { s with mst := { s.mst with mkSaltCache := t.mst.mkSaltCache } } := by
  cases t with | mk tmst tsc tsl =>
  cases tmst; cases s with | mk smst ssc ssl =>
  cases smst; cases hR.hyb_eq; cases hR.irc_eq; cases hR.sc_eq; cases hR.slot_eq; rfl

private def prfMkRandChal : QueryImpl prfMsgKeysSpec (StateT MkPrfCache ProbComp) :=
  fun (.derive salt) => do
    let cache ← get
    match cache.find? (fun (s, _) => s == salt) with
    | some (_, out) => return out
    | none =>
      let out ← liftM sampleMessageKeys80
      set ((salt, out) :: cache)
      return out

private abbrev mkRandImpl (P : Primitives) :=
  (primBaseImpl P).liftTarget (StateT MkPrfCache ProbComp) + prfMkRandChal

private theorem prfMkSend_rand_branch_recv {S : Setup} (P : Primitives) (idx : Nat)
    (s : AuthM5MkState S) (prfCache : MkPrfCache)
    (t : AuthM5MkState S) (hR : MkRandRel P idx (s, prfCache) t) (p : PreparedAuthM5Recv S)
    (hTag : p.tag.hstDec = p.hstDec) (hVP : ValidAuthM5 S P { hyb := p.hstDec })
    (hSp : PreparedAuthM5RecvSpec P s.mst p)
    (f1 : AuthResponse × (AuthM5MkState S × MkPrfCache) → ProbComp Bool)
    (f2 : AuthResponse × AuthM5MkState S → ProbComp Bool)
    (hCont : ∀ r a b, MkRandRel P idx a b → f1 (r, a) = f2 (r, b)) :
    (((fun y => (y.1.1, (y.1.2, y.2))) <$>
      (simulateQ (mkRandImpl P) (evalAuthM5RecvScheduleMkChal idx s p >>= fun schedRes =>
        embedPrim (p.tag.finishPrim true schedRes) >>= fun r => pure (r.1, { s with mst := r.2 }))).run prfCache) >>= f1) =
    ((Prod.map id (projMkCache P) <$>
      (evalAuthM5RecvScheduleMkPure P (idx + 1) t p >>= fun schedRes =>
        let (resp, mst') := p.tag.finishPure true P schedRes; pure (resp, { t with mst := mst' }))) >>= f2) := by
  have ⟨hBase, hIdeal, hHst, hMatch, hSameEph, hDhR, hAd⟩ := hSp
  have hInv : MkRandCacheInv P idx s prfCache := hR.inv
  set tMkc := t.mst.mkSaltCache
  have hTeq : t = { s with mst := { s.mst with mkSaltCache := tMkc } } := hR.t_eq_mkc
  set rc0 := s.mst.hyb.base.roCache; set rrc0 := s.mst.hyb.base.rootRoCache
  set irc0 := s.mst.idealRootCache; set mkc0 := s.mst.mkSaltCache
  have hUniqueTarget := mkSlotInv_unique_target hInv.slotInv idx
  have hCloseRes : ∀ res? rc' rrc' irc' sMkc' tMkc' c',
      MkRandCacheInv P idx { s with mst := { s.mst with mkSaltCache := sMkc' } } c' →
      listToMkSaltFn tMkc' = randMkSaltFn idx { s with mst := { s.mst with mkSaltCache := sMkc' } } c' →
      let rS := p.tag.finishPure true P (res?, rc', rrc', irc', sMkc')
      let rT := p.tag.finishPure true P (res?, rc', rrc', irc', tMkc')
      f1 (rS.1, ({ s with mst := rS.2 }, c')) = f2 (rT.1, projMkCache P { t with mst := rT.2 }) := by
    intro res? rc' rrc' irc' sMkc' tMkc' c' hI' hFn rS rT
    obtain ⟨hM1, hM2, hM3⟩ := authM5RecvTag_finishPure_mkc_irrel P p.tag res? rc' rrc' irc' sMkc' tMkc'
    obtain ⟨_, hAdvS, hIdS, hMkS⟩ := authM5RecvTag_finishPure_fields P p.tag (res?, rc', rrc', irc', sMkc')
    obtain ⟨_, hAdvT, _, hMkT⟩ := authM5RecvTag_finishPure_fields P p.tag (res?, rc', rrc', irc', tMkc')
    rw [hBase] at hAdvS hAdvT; rw [hIdeal] at hIdS; dsimp only at hMkS hMkT
    have hCacheT : cacheAuthAdvKeysM5 P rT.2 = rT.2 := cacheAuthAdvKeysM5_eq_self_of_valid P rT.2 (hAdvT ▸ hInv.advPow8)
    rw [hM1]
    refine hCont rT.1 ({ s with mst := rS.2 }, c') (projMkCache P { t with mst := rT.2 })
      ⟨⟨authM5RecvTag_finishPure_preserves_valid true P p.tag _ (hTag ▸ hVP), hAdvS ▸ hInv.advPow8,
        mkSlotInv_recvFinish hInv.slotInv P p.tag _ (by rw [hBase]) hIdeal hI'.slotInv.mkc_used,
        fun hNo => hI'.empty_if (fun sess' hs => hNo sess' (hIdS.symm ▸ hs)),
        fun sess' hs hSl => hI'.has_salt0 sess' (hIdS ▸ hs) hSl,
        fun sess' hs hSl e he => hI'.no_mkc_idx sess' (hIdS ▸ hs) hSl e (hMkS ▸ he)⟩,
        by dsimp only [projMkCache]; rw [hCacheT]; exact hM2.symm,
        by dsimp only [projMkCache]; rw [hCacheT]; exact hM3.symm,
        hR.sc_eq, hR.slot_eq,
        by dsimp only [projMkCache]; rw [hCacheT, hMkT, hFn]; unfold randMkSaltFn; dsimp only; rw [hIdS, hMkS]⟩
  rw [simulateQ_bind, StateT.run_bind, bind_map_left, bind_map_left]
  have hContSim : ∀ sr c',
      (simulateQ (mkRandImpl P) (embedPrim (p.tag.finishPrim true sr) >>= fun r => pure (r.1, { s with mst := r.2 }))).run c' =
      pure (((p.tag.finishPure true P sr).1, { s with mst := (p.tag.finishPure true P sr).2 }), c') := by
    intro sr c'; have hVTag : ValidAuthM5 S P { hyb := p.tag.hstDec } := hTag ▸ hVP; have hSum := hVTag.sum_lengths_le
    rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P prfMkRandChal,
      simulateQ_authM5RecvTag_finishPrim true P p.tag sr hVTag.principals_le
        (Nat.le_trans hVTag.sentOPK_le (by omega)) (Nat.le_trans hVTag.sentNoOPK_le (by omega)),
      map_pure, pure_bind, simulateQ_pure, StateT.run_pure]
  simp_rw [hContSim, bind_assoc, pure_bind]
  have hNonTypeA :
      ((simulateQ (mkRandImpl P) (embedPrim (evalAuthM5RecvScheduleG3_7Prim { s.mst with hyb := p.hstDec } p))).run prfCache >>=
          fun x => f1 ((p.tag.finishPure true P x.1).1, ({ s with mst := (p.tag.finishPure true P x.1).2 }, x.2))) =
      (evalAuthM5RecvSchedule .g3_7_send P { t.mst with hyb := p.hstDec } p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>=
          fun sr => f2 ((p.tag.finishPure true P sr).1, projMkCache P { t with mst := (p.tag.finishPure true P sr).2 })) := by
    rw [simulateQ_embedPrim_stateT P prfMkRandChal,
      simulateQ_evalAuthM5RecvScheduleG3_7Prim P _ p (by rw [hHst, hIdeal, hMatch]) hSameEph hDhR hAd, bind_map_left]
    have hTMst : { t.mst with hyb := p.hstDec } = { s.mst with hyb := p.hstDec, mkSaltCache := tMkc } := by rw [hTeq]
    rw [hTMst, evalAuthM5RecvSchedule_g3_7_mkc_set P s.mst p.hstDec tMkc, bind_map_left]
    refine bind_congr_of_support _ _ _ (fun sr hsr => ?_)
    have hMkcEq := evalAuthM5RecvSchedule_g3_7_mkc_eq P _ _ _ _ _ _ hsr
    rcases sr with ⟨res?, rc', rrc', irc', mkc'⟩; dsimp only at hMkcEq; subst hMkcEq
    exact hCloseRes res? rc' rrc' irc' mkc0 tMkc prfCache hInv hR.fn_eq
  unfold evalAuthM5RecvScheduleMkChal evalAuthM5RecvScheduleMkPure
  cases hm : p.matchedSess? with
  | none => exact hNonTypeA
  | some sess =>
    rw [hm] at hMatch
    have hsMem : sess ∈ s.mst.hyb.idealSessions := List.mem_of_find?_eq_some hMatch.symm
    cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hNonTypeA
    · simp only [↓reduceIte]; unfold evalTypeARecvMkChal
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P prfMkRandChal,
        simulateQ_primQ_spqrInitRecv_m5, map_pure, pure_bind]
      cases P.spqrInitRecv sess.drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        rw [show t.mst.hyb.base = s.mst.hyb.base by rw [hTeq], show t.mst.idealRootCache = irc0 by rw [hTeq]]
        exact hCloseRes none rc0 rrc0 irc0 mkc0 tMkc prfCache hInv hR.fn_eq
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only; rw [simulateQ_bind, StateT.run_bind, bind_assoc]
        let srOf (mk : MessageKeys) (mkc' : MkSaltCache S) : AuthM5RecvScheduleRes S :=
          match P.aeadDec mk p.ad p.msg.aeadCt with
          | none => (none, rc0, rrc0, irc0, mkc')
          | some pt => (some (sess.drKey, sess.rk1, sess.ck1_1, pt), rc0, rrc0, irc0, mkc')
        refine Eq.trans
          (b := (simulateQ (mkRandImpl P) (evalTypeAMkChal idx s sess spqrSalt?)).run prfCache >>= fun x =>
            f1 ((p.tag.finishPure true P (srOf x.1.1 x.1.2)).1, ({ s with mst := (p.tag.finishPure true P (srOf x.1.1 x.1.2)).2 }, x.2)))
          (bind_congr fun ⟨⟨mk, mkc'⟩, c'⟩ => by
            dsimp only; rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P prfMkRandChal,
              simulateQ_primQ_aeadDec_m5, map_pure, pure_bind]
            cases hD : P.aeadDec mk p.ad p.msg.aeadCt <;> (simp [srOf, hD, simulateQ_pure, StateT.run_pure]; rfl)) ?_
        have hCloseDec : ∀ mk sMkc' tMkc' c',
            MkRandCacheInv P idx { s with mst := { s.mst with mkSaltCache := sMkc' } } c' →
            listToMkSaltFn tMkc' = randMkSaltFn idx { s with mst := { s.mst with mkSaltCache := sMkc' } } c' →
            f1 ((p.tag.finishPure true P (srOf mk sMkc')).1, ({ s with mst := (p.tag.finishPure true P (srOf mk sMkc')).2 }, c')) =
            ((match P.aeadDec mk p.ad p.msg.aeadCt with
              | none => pure (none, t.mst.hyb.base.roCache, t.mst.hyb.base.rootRoCache, t.mst.idealRootCache, tMkc')
              | some pt => pure (some (sess.drKey, sess.rk1, sess.ck1_1, pt), t.mst.hyb.base.roCache, t.mst.hyb.base.rootRoCache, t.mst.idealRootCache, tMkc')) >>=
              fun sr => f2 ((p.tag.finishPure true P sr).1, projMkCache P { t with mst := (p.tag.finishPure true P sr).2 })) := by
          intro mk sMkc' tMkc' c' hI' hFn
          rw [show t.mst.hyb.base = s.mst.hyb.base by rw [hTeq], show t.mst.idealRootCache = irc0 by rw [hTeq]]
          cases hDec : P.aeadDec mk p.ad p.msg.aeadCt <;>
            (simp only [srOf, hDec, pure_bind]; exact hCloseRes _ rc0 rrc0 irc0 sMkc' tMkc' c' hI' hFn)
        obtain ⟨c, hcSlot, _⟩ := hInv.slotInv.ideal_has_slot sess hsMem
        unfold evalTypeAMkChal evalTypeAMkPure
        rw [hcSlot, show lookupMkSlot t.slotOfSid sess.sid = some c by rw [hR.slot_eq, hcSlot]]
        set salt := effectiveHkdfSaltBytes spqrSalt?
        by_cases hLt : c < idx
        · simp only [hLt, Nat.lt_succ_of_lt hLt, ↓reduceIte]
          cases sameSaltKey spqrSalt? sess.spqrSalt?
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [simulateQ_embedPrim_stateT P prfMkRandChal, simulateQ_embedUnif, bind_map_left]
            have hNotTgt : ∀ sStar, s.mst.hyb.idealSessions.find?
                (fun x => lookupMkSlot s.slotOfSid x.sid == some idx) = some sStar → (sess.sid == sStar.sid) = false := fun sStar hF =>
              beq_false_of_ne fun hEqSid => by have hSl := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hF).1; rw [hEqSid, hSl] at hcSlot; injection hcSlot with hC; omega
            have hLookupEq : (tMkc.find? (fun e => e.1 == (sess.sid, salt))).map Prod.snd =
                (mkc0.find? (fun e => e.1 == (sess.sid, salt))).map Prod.snd := by
              have hF := congrFun hR.fn_eq (sess.sid, salt); unfold listToMkSaltFn randMkSaltFn at hF; dsimp only at hF
              cases hFind : s.mst.hyb.idealSessions.find? (fun x => lookupMkSlot s.slotOfSid x.sid == some idx) with
              | none => rw [hFind] at hF; exact hF
              | some sStar => rw [hFind] at hF; dsimp only at hF; rw [hNotTgt sStar hFind] at hF; simpa only [listToMkSaltFn, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hF
            unfold evalMkSaltCache
            cases hFs : mkc0.find? (fun k => k.1 == (sess.sid, salt)) <;> cases hFt : tMkc.find? (fun k => k.1 == (sess.sid, salt))
            · simp only [bind_assoc, pure_bind]
              refine bind_congr fun out => hCloseDec out (((sess.sid, salt), out) :: mkc0) (((sess.sid, salt), out) :: tMkc) prfCache
                ⟨hInv.valid.withCaches _ _ _ _, hInv.advPow8,
                  { hInv.slotInv with mkc_used := fun e he => by rcases List.mem_cons.mp he with rfl | he'; exact hInv.slotInv.ideal_used sess hsMem; exact hInv.slotInv.mkc_used e he' },
                  hInv.empty_if, hInv.has_salt0, fun sess' hs hSl e he => by
                    rcases List.mem_cons.mp he with rfl | he'
                    · intro hEq; dsimp only at hEq; rw [hEq, hSl] at hcSlot; injection hcSlot with hC; omega
                    · exact hInv.no_mkc_idx sess' hs hSl e he'⟩
                (funext fun k => by
                  by_cases hK : k = (sess.sid, salt)
                  · subst hK; unfold listToMkSaltFn randMkSaltFn; dsimp only
                    cases hFind : s.mst.hyb.idealSessions.find? (fun x => lookupMkSlot s.slotOfSid x.sid == some idx) with
                    | none => simp [listToMkSaltFn] | some sStar => simp [hNotTgt sStar hFind, listToMkSaltFn]
                  · have hPrev := congrFun hR.fn_eq k; unfold listToMkSaltFn randMkSaltFn at hPrev ⊢; dsimp only at hPrev ⊢
                    simp only [listToMkSaltFn, List.find?_cons, beq_false_of_ne (Ne.symm hK)] at hPrev ⊢; exact hPrev)
            · rw [hFs, hFt] at hLookupEq; cases hLookupEq
            · rw [hFs, hFt] at hLookupEq; cases hLookupEq
            · rw [hFs, hFt] at hLookupEq; injection hLookupEq with hVal; simp only [pure_bind, hVal]; exact hCloseDec _ mkc0 tMkc prfCache hInv hR.fn_eq
          · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]; exact hCloseDec sess.deriveMessageKeys mkc0 tMkc prfCache hInv hR.fn_eq
        · by_cases hEq : c = idx
          · subst hEq
            have hFindSess : s.mst.hyb.idealSessions.find? (fun x => lookupMkSlot s.slotOfSid x.sid == some c) = some sess := by
              cases hf : s.mst.hyb.idealSessions.find? (fun x => lookupMkSlot s.slotOfSid x.sid == some c) with
              | none => have hNo := (List.find?_eq_none.mp hf) sess hsMem; simp [hcSlot] at hNo
              | some sStar => exact congrArg some (hUniqueTarget sStar sess (List.mem_of_find?_eq_some hf) hsMem (beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hf).1) hcSlot)
            simp only [Nat.lt_irrefl, Nat.lt_succ_self, beq_self_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
            rw [simulateQ_mkChalQ_stateT P prfMkRandChal]
            cases hSame : sameSaltKey spqrSalt? sess.spqrSalt?
            · have hNeSalt : (salt != effectiveHkdfSaltBytes sess.spqrSalt?) = true := by
                simp only [sameSaltKey, beq_eq_false_iff_ne] at hSame; exact bne_iff_ne.mpr hSame
              simp only [Bool.false_eq_true, ↓reduceIte, prfMkRandChal, StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure, bind_assoc, pure_bind]
              have hLookupEq : (tMkc.find? (fun e => e.1 == (sess.sid, salt))).map Prod.snd =
                  (prfCache.find? (fun e => e.1 == salt)).map Prod.snd := by
                have hF := congrFun hR.fn_eq (sess.sid, salt); unfold listToMkSaltFn randMkSaltFn at hF
                simpa only [hFindSess, beq_self_eq_true, hNeSalt, Bool.and_self, ↓reduceIte] using hF
              unfold evalMkSaltCache
              cases hFp : prfCache.find? (fun e => e.1 == salt) <;> cases hFt : tMkc.find? (fun e => e.1 == (sess.sid, salt))
              · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
                refine bind_congr fun out => hCloseDec out mkc0 (((sess.sid, salt), out) :: tMkc) ((salt, out) :: prfCache)
                  ⟨hInv.valid, hInv.advPow8, hInv.slotInv, fun hNo => False.elim (hNo sess hsMem hcSlot),
                    fun sess' hs hSl => by
                      rw [hUniqueTarget sess' sess hs hsMem hSl hcSlot]
                      simp only [List.find?_cons, show (salt == effectiveHkdfSaltBytes sess.spqrSalt?) = false from hSame]
                      exact hInv.has_salt0 sess hsMem hcSlot, hInv.no_mkc_idx⟩
                  (funext fun k => by
                    by_cases hK : k = (sess.sid, salt)
                    · subst hK; unfold listToMkSaltFn randMkSaltFn; simp [hFindSess, hNeSalt]
                    · have hPrev := congrFun hR.fn_eq k; unfold listToMkSaltFn randMkSaltFn at hPrev ⊢; dsimp only at hPrev ⊢
                      simp only [List.find?_cons, beq_false_of_ne (Ne.symm hK), hFindSess] at hPrev ⊢
                      by_cases hB : (k.1 == sess.sid && (k.2 != effectiveHkdfSaltBytes sess.spqrSalt?)) = true
                      · have hK2 : salt ≠ k.2 := fun h => hK (Prod.ext (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hB).1) h.symm)
                        simp only [hB, ↓reduceIte, beq_false_of_ne hK2] at hPrev ⊢; exact hPrev
                      · simp only [Bool.eq_false_iff.mpr hB, Bool.false_eq_true, ↓reduceIte] at hPrev ⊢; exact hPrev)
              · rw [hFp, hFt] at hLookupEq; cases hLookupEq
              · rw [hFp, hFt] at hLookupEq; cases hLookupEq
              · rw [hFp, hFt] at hLookupEq; injection hLookupEq with hVal; simp only [StateT.run_pure, pure_bind, hVal]; exact hCloseDec _ mkc0 tMkc prfCache hInv hR.fn_eq
            · have hHit := hInv.has_salt0 sess hsMem hcSlot; rw [← beq_iff_eq.mp hSame] at hHit
              change prfCache.find? (fun e => e.1 == salt) = some (salt, sess.deriveMessageKeys) at hHit
              simp only [↓reduceIte, prfMkRandChal, StateT.run_bind, StateT.run_get, StateT.run_pure, hHit, simulateQ_pure, pure_bind]
              exact hCloseDec sess.deriveMessageKeys mkc0 tMkc prfCache hInv hR.fn_eq
          · simp only [hLt, show ¬ c < idx + 1 by omega, beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
            rw [simulateQ_embedPrim_stateT P prfMkRandChal, simulateQ_primQ_deriveMsgKeys_m5, map_pure]
            simp only [pure_bind, simulateQ_pure, StateT.run_pure]; exact hCloseDec (P.deriveMsgKeys sess.mkSeed spqrSalt?) mkc0 tMkc prfCache hInv hR.fn_eq

private theorem prfMkSend_rand_step_send {S : Setup} (P : Primitives) (idx : Nat)
    (s : AuthM5MkState S) (prfCache : MkPrfCache)
    (t : AuthM5MkState S) (hR : MkRandRel P idx (s, prfCache) t)
    (sid : SessionId S) (hIsSid : IsSendSessionId S sid)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (f1 : AuthResponse × (AuthM5MkState S × MkPrfCache) → ProbComp Bool)
    (f2 : AuthResponse × AuthM5MkState S → ProbComp Bool)
    (hCont : ∀ r a b, MkRandRel P idx a b → f1 (r, a) = f2 (r, b)) :
    (((fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ (mkRandImpl P) (
      embedPrim (prepareAuthM5SendPrim true false S sid u bundle m0 m1 s.mst) >>= fun p? =>
        match p? with
        | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
        | some p =>
          embedPrim (sampleCkG3_7Prim p.isIdealSend p.ck1_0) >>= fun ckPair =>
            finishPreparedSendMkChal idx s.sendCount p ckPair.1 ckPair.2 s)).run prfCache) >>= f1) =
    ((Prod.map id (projMkCache P) <$> (
      prepareAuthM5SendPure true false P sid u bundle m0 m1 t.mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, { t with sendCount := t.sendCount + 1 })
        | some p =>
          sampleCkG3_7Pure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
            finishPreparedSendMkPure P (idx + 1) t.sendCount p ckPair.1 ckPair.2 t)) >>= f2) := by
  have hInv : MkRandCacheInv P idx s prfCache := hR.inv
  set tMkc := t.mst.mkSaltCache
  have hTeq : t = { s with mst := { s.mst with mkSaltCache := tMkc } } := hR.t_eq_mkc
  have hMapAdvSelf := advKeys_map_eq_self_of_valid P s.mst.hyb.base.advKeys hInv.advPow8
  rw [simulateQ_prfMkSend_send_stateT P prfMkRandChal idx s prfCache hInv.valid hInv.advPow8 sid u bundle m0 m1,
    bind_map_left, hTeq, show prepareAuthM5SendPure true false P sid u bundle m0 m1 { s.mst with mkSaltCache := tMkc } =
      prepareAuthM5SendPure true false P sid u bundle m0 m1 s.mst from rfl, bind_assoc, bind_assoc]
  refine bind_congr_of_support _ _ _ (fun p? hp? => ?_)
  cases p? with
  | none =>
    simp only [pure_bind, Prod.map, id_eq]
    exact hCont .noneResp _ _ ⟨⟨hInv.valid, hInv.advPow8, mkSlotInv_incSend hInv.slotInv s.mst rfl rfl rfl,
      hInv.empty_if, hInv.has_salt0, hInv.no_mkc_idx⟩,
      by dsimp only [projMkCache, cacheAuthAdvKeysM5]; rw [hMapAdvSelf], rfl, rfl, rfl, hR.fn_eq⟩
  | some p =>
    obtain ⟨hSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed true false P sid u bundle m0 m1 s.mst hp?
    simp only [bind_assoc]; refine bind_congr fun ckPair => ?_
    unfold finishPreparedSendMkPure
    cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none =>
      simp only [pure_bind, Prod.map, id_eq]
      exact hCont .noneResp _ _ ⟨⟨hInv.valid.withCaches _ _ _ _, hInv.advPow8, mkSlotInv_incSend hInv.slotInv _ rfl rfl rfl,
        hInv.empty_if, hInv.has_salt0, hInv.no_mkc_idx⟩,
        by dsimp only [projMkCache, cacheAuthAdvKeysM5]; rw [hMapAdvSelf], rfl, rfl, rfl, hR.fn_eq⟩
    | some sp =>
      rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
      set ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
      have hOldSlot := lookupMkSlot_cons_old hInv.slotInv hSid hNotUsed
      have hCloseMk : ∀ mk c',
          let rS := p.finish ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad p.msgPlain) s.mst
          let rT := p.finish ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad p.msgPlain) { s.mst with mkSaltCache := tMkc }
          let sl' := if p.isIdealSend then (p.sid, s.sendCount) :: s.slotOfSid else s.slotOfSid
          ((∀ sess ∈ rS.2.hyb.idealSessions, lookupMkSlot sl' sess.sid ≠ some idx) → c' = []) →
          (∀ sess ∈ rS.2.hyb.idealSessions, lookupMkSlot sl' sess.sid = some idx →
            c'.find? (fun e => e.1 == effectiveHkdfSaltBytes sess.spqrSalt?) =
              some (effectiveHkdfSaltBytes sess.spqrSalt?, sess.deriveMessageKeys)) →
          (∀ sess ∈ rS.2.hyb.idealSessions, lookupMkSlot sl' sess.sid = some idx →
            ∀ e ∈ rS.2.mkSaltCache, e.1.1 ≠ sess.sid) →
          listToMkSaltFn tMkc = randMkSaltFn idx { mst := rS.2, sendCount := s.sendCount + 1, slotOfSid := sl' } c' →
          f1 (rS.1, ({ mst := rS.2, sendCount := s.sendCount + 1, slotOfSid := sl' }, c')) =
          f2 (rT.1, projMkCache P { mst := rT.2, sendCount := s.sendCount + 1, slotOfSid := sl' }) := by
        intro mk c' rS rT sl' hE hS hN hFn
        obtain ⟨hV', hSl'⟩ := finishSend_valid_slot P hInv.valid hInv.slotInv hIsSid hSid hNotUsed ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad p.msgPlain)
        obtain ⟨_, hAdvEq, _, _, _⟩ := finishAuthM5SendNoP_prep_fields p ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad p.msgPlain) s.mst
        have hFinMkc : rT.1 = rS.1 ∧ rT.2 = { rS.2 with mkSaltCache := tMkc } := by
          unfold rS rT PreparedAuthM5Send.finish finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> exact ⟨rfl, rfl⟩
        have hCacheT : cacheAuthAdvKeysM5 P rT.2 = { rS.2 with mkSaltCache := tMkc } := by
          rw [hFinMkc.2]; exact cacheAuthAdvKeysM5_eq_self_of_valid P _ (hAdvEq ▸ hInv.advPow8)
        rw [hFinMkc.1]
        exact hCont rS.1 _ _ ⟨⟨hV', hAdvEq ▸ hInv.advPow8, hSl', hE, hS, hN⟩,
          by dsimp only [projMkCache]; rw [hCacheT], by dsimp only [projMkCache]; rw [hCacheT],
          rfl, rfl, by dsimp only [projMkCache]; rw [hCacheT]; exact hFn⟩
      have hCloseOther : ∀ mk, (p.isIdealSend = true → s.sendCount ≠ idx) →
          let rS := p.finish ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad p.msgPlain) s.mst
          let rT := p.finish ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad p.msgPlain) { s.mst with mkSaltCache := tMkc }
          let sl' := if p.isIdealSend then (p.sid, s.sendCount) :: s.slotOfSid else s.slotOfSid
          f1 (rS.1, ({ mst := rS.2, sendCount := s.sendCount + 1, slotOfSid := sl' }, prfCache)) =
          f2 (rT.1, projMkCache P { mst := rT.2, sendCount := s.sendCount + 1, slotOfSid := sl' }) := fun mk hNotHit => by
        obtain ⟨_, _, _, hMkcEq, hIdAll⟩ := finishAuthM5SendNoP_prep_fields p ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad p.msgPlain) s.mst
        cases hId : p.isIdealSend
        · simp only [hId, Bool.false_eq_true, ↓reduceIte] at hIdAll ⊢
          simpa only [hId, Bool.false_eq_true, ↓reduceIte] using hCloseMk mk prfCache
            (fun hNo => hInv.empty_if fun sess hs => by simpa only [hId, Bool.false_eq_true, ↓reduceIte] using hNo sess (hIdAll ▸ hs))
            (fun sess hs hSl => by simp only [hId, Bool.false_eq_true, ↓reduceIte] at hSl; exact hInv.has_salt0 sess (hIdAll ▸ hs) hSl)
            (fun sess hs hSl e he => by simp only [hId, Bool.false_eq_true, ↓reduceIte] at hSl; exact hInv.no_mkc_idx sess (hIdAll ▸ hs) hSl e (hMkcEq ▸ he))
            (by rw [hR.fn_eq]; unfold randMkSaltFn; dsimp only; simp only [hId, Bool.false_eq_true, ↓reduceIte, hIdAll, hMkcEq])
        · have hEq := hNotHit hId; simp only [hId, ↓reduceIte] at hIdAll ⊢
          simpa only [hId, ↓reduceIte] using hCloseMk mk prfCache
            (fun hNo => hInv.empty_if fun sess hs hSl => by
              have h := hNo sess (hIdAll ▸ List.mem_cons_of_mem _ hs); simp only [hId, ↓reduceIte, hOldSlot sess hs] at h; exact h hSl)
            (fun sess hs hSl => by
              simp only [hId, ↓reduceIte] at hSl; rw [hIdAll] at hs; rcases List.mem_cons.mp hs with rfl | hs'
              · simp [lookupMkSlot] at hSl; exact False.elim (hEq hSl)
              · rw [hOldSlot sess hs'] at hSl; exact hInv.has_salt0 sess hs' hSl)
            (fun sess hs hSl e he => by
              simp only [hId, ↓reduceIte] at hSl; rw [hMkcEq] at he; rw [hIdAll] at hs; rcases List.mem_cons.mp hs with rfl | hs'
              · simp [lookupMkSlot] at hSl; exact False.elim (hEq hSl)
              · rw [hOldSlot sess hs'] at hSl; exact hInv.no_mkc_idx sess hs' hSl e he)
            (by
              rw [hR.fn_eq]; unfold randMkSaltFn; dsimp only
              simp only [hId, ↓reduceIte, hIdAll, hMkcEq, List.find?_cons]
              rw [show lookupMkSlot ((p.sid, s.sendCount) :: s.slotOfSid) p.sid = some s.sendCount by simp [lookupMkSlot],
                show (some s.sendCount == some idx) = false by simp [hEq]]; dsimp only
              rw [List.find?_congr (fun x hx => congrArg (· == some idx) (hOldSlot x hx).symm)])
      by_cases hId : p.isIdealSend = true
      · by_cases hEq : s.sendCount = idx
        · subst hEq
          have hNoTarget : ∀ sess ∈ s.mst.hyb.idealSessions, lookupMkSlot s.slotOfSid sess.sid ≠ some s.sendCount :=
            fun sess hsess hEqS => by obtain ⟨c, hc, hlt⟩ := hInv.slotInv.ideal_has_slot sess hsess; rw [hc] at hEqS; injection hEqS with hC; omega
          have hFindNone : s.mst.hyb.idealSessions.find? (fun sess => lookupMkSlot s.slotOfSid sess.sid == some s.sendCount) = none :=
            List.find?_eq_none.mpr (fun sess hsess hEqB => hNoTarget sess hsess (beq_iff_eq.mp hEqB))
          simp only [hId, Nat.lt_irrefl, Nat.lt_succ_self, decide_true, Bool.true_and, beq_self_eq_true, ↓reduceIte,
            sampleMkSendPure, hInv.empty_if hNoTarget, prfMkRandChal, StateT.run_bind, StateT.run_get, StateT.run_set,
            StateT.run_monadLift, monadLift_self, StateT.run_pure, List.find?_nil, bind_assoc, pure_bind, Prod.map, id_eq]
          refine bind_congr fun mk => ?_
          obtain ⟨_, _, _, hMkcEq, hIdAll⟩ := finishAuthM5SendNoP_prep_fields p ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad p.msgPlain) s.mst
          rw [hId] at hIdAll; simp only [↓reduceIte] at hIdAll
          simpa only [PreparedAuthM5Send.finish, hId, ↓reduceIte] using hCloseMk mk [(effectiveHkdfSaltBytes spqrSalt?, mk)]
            (fun hNo => False.elim (hNo _ (hIdAll ▸ List.mem_cons_self ..) (by simp [hId, lookupMkSlot])))
            (fun sess hs hSl => by
              simp only [hId, ↓reduceIte] at hSl; rw [hIdAll] at hs; rcases List.mem_cons.mp hs with rfl | hs'
              · simp
              · rw [hOldSlot sess hs'] at hSl; exact False.elim (hNoTarget sess hs' hSl))
            (fun sess hs hSl e he => by
              simp only [hId, ↓reduceIte] at hSl; rw [hMkcEq] at he; rw [hIdAll] at hs; rcases List.mem_cons.mp hs with rfl | hs'
              · intro hEqE; have hU := hInv.slotInv.mkc_used e he; rw [hEqE, hSid, hNotUsed] at hU; cases hU
              · rw [hOldSlot sess hs'] at hSl; exact False.elim (hNoTarget sess hs' hSl))
            (by
              rw [hR.fn_eq]; funext k; unfold randMkSaltFn; dsimp only
              simp only [hId, ↓reduceIte, hIdAll, hMkcEq, hFindNone, List.find?_cons]
              rw [show lookupMkSlot ((p.sid, s.sendCount) :: s.slotOfSid) p.sid = some s.sendCount by simp [lookupMkSlot], beq_self_eq_true]
              by_cases hK1 : k.1 = p.sid
              · by_cases hK2 : (k.2 != effectiveHkdfSaltBytes spqrSalt?) = true
                · simp only [hK1, beq_self_eq_true, hK2, Bool.and_self, ↓reduceIte, beq_false_of_ne (Ne.symm (bne_iff_ne.mp hK2)), List.find?_nil, Option.map_none]
                  unfold listToMkSaltFn
                  rw [List.find?_eq_none.mpr fun e he hEqE => by have hU := hInv.slotInv.mkc_used e he; rw [beq_iff_eq.mp hEqE, hK1, hSid, hNotUsed] at hU; cases hU]; rfl
                · simp [hK1, Bool.eq_false_iff.mpr hK2]
              · simp [beq_false_of_ne hK1])
        · by_cases hLt : s.sendCount < idx
          · simp only [hId, hLt, Nat.lt_succ_of_lt hLt, decide_true, Bool.true_and, ↓reduceIte, sampleMkSendPure, bind_assoc, bind_map_left, pure_bind, Prod.map, id_eq]
            exact bind_congr fun mk => by simpa only [PreparedAuthM5Send.finish, hId, ↓reduceIte] using hCloseOther mk (fun _ => hEq)
          · simp only [hId, hLt, show ¬ s.sendCount < idx + 1 by omega, beq_false_of_ne hEq, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, sampleMkSendPure, pure_bind, Prod.map, id_eq]
            simpa only [PreparedAuthM5Send.finish, hId, ↓reduceIte] using hCloseOther (P.deriveMsgKeys ckPair.1 spqrSalt?) (fun _ => hEq)
      · have hIdF := Bool.eq_false_iff.mpr hId
        simp only [hIdF, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sampleMkSendPure, pure_bind, Prod.map, id_eq]
        simpa only [PreparedAuthM5Send.finish, hIdF, Bool.false_eq_true, ↓reduceIte] using hCloseOther (P.deriveMsgKeys ckPair.1 spqrSalt?) (fun h => by rw [hIdF] at h; cases h)

private theorem prfMkSend_rand_step_other {S : Setup} (P : Primitives) (idx : Nat)
    (s : AuthM5MkState S) (prfCache : MkPrfCache)
    (t : AuthM5MkState S) (hR : MkRandRel P idx (s, prfCache) t) (q : AuthQuery S)
    (hOtherP : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q))
    (f1 : AuthResponse × (AuthM5MkState S × MkPrfCache) → ProbComp Bool)
    (f2 : AuthResponse × AuthM5MkState S → ProbComp Bool)
    (hCont : ∀ r a b, MkRandRel P idx a b → f1 (r, a) = f2 (r, b)) :
    (((fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ (mkRandImpl P) (prfMkSendStepChal S idx q s)).run prfCache) >>= f1) =
    ((Prod.map id (projMkCache P) <$> authM5MkCutStep S P (idx + 1) q t) >>= f2) := by
  have hInv := hR.inv; set tMkc := t.mst.mkSaltCache
  have hCacheSelf := cacheAuthAdvKeysM5_eq_self_of_valid P s.mst hInv.advPow8
  rw [show authM5MkCutStep S P (idx + 1) q t = authM5MkStepCore S P (idx + 1) none q t from rfl,
    authM5MkStepCore_other_eq P (idx + 1) none q hOtherP, prfMkSendStepChal_other_eq idx q hOtherP,
    hR.t_eq_mkc, authM5Step_other_mkc_set .g3_7_send P q s.mst tMkc hOtherP]
  have hStepPrim : simulateQ (primBaseImpl P) (stepAuthM5OtherPrim true S q s.mst) =
      Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step .g3_7_send true S P q s.mst := by
    rw [← hCacheSelf, simulateQ_stepAuthM5OtherPrim true P .g3_7_send q s.mst hOtherP, hCacheSelf]
  rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P prfMkRandChal, hStepPrim]
  simp only [bind_map_left, bind_assoc, simulateQ_pure, StateT.run_pure, pure_bind, Prod.map, id_eq]
  refine bind_congr_of_support _ _ _ (fun z hz => ?_)
  obtain ⟨hId, hMkc⟩ := authM5Step_other_id_mkc_support .g3_7_send P q s.mst hOtherP z hz
  have hSlot' := mkSlotInv_other hInv.slotInv q hOtherP z hz
  exact hCont z.1 _ _
    ⟨⟨validAuthM5_cacheAuthAdvKeysM5 P _ (authM5Step_other_preserves_valid .g3_7_send true P q s.mst hOtherP hInv.valid z hz),
      validAdvKeysPow8_cacheAuthAdvKeysM5 P z.2,
      ⟨hSlot'.ideal_used, hSlot'.slot_used, hSlot'.slot_lt, hSlot'.slot_inj,
       hSlot'.ideal_has_slot, hSlot'.ideal_sid_inj, hSlot'.mkc_used⟩,
      fun hNo => hInv.empty_if fun sess hs => hNo sess (by unfold cacheAuthAdvKeysM5; rw [hId]; exact hs),
      fun sess hs hSl => hInv.has_salt0 sess (by unfold cacheAuthAdvKeysM5 at hs; rw [← hId]; exact hs) hSl,
      fun sess hs hSl e he => by unfold cacheAuthAdvKeysM5 at hs he; rw [hMkc] at he; rw [hId] at hs; exact hInv.no_mkc_idx sess hs hSl e he⟩,
      rfl, rfl, rfl, rfl,
      by dsimp only [projMkCache, cacheAuthAdvKeysM5]; rw [hR.fn_eq]; unfold randMkSaltFn; dsimp only; rw [hId, hMkc]⟩

private theorem prfMkSend_rand_branch_eq (S : Setup) (P : Primitives) (idx : Nat) (A : AuthAdversary S) :
    (do
      let secb ← $ᵗ Bool
      let ((b', finalSt), _) ←
        (simulateQ (mkRandImpl P) (runWithChalStepM5 (prfMkSendStepChal S idx) A.run (AuthM5MkState.empty S secb))).run []
      let (res, _) ← (simulateQ (mkRandImpl P) (embedPrim (finalizeAuthM5Prim S true secb b' finalSt.mst))).run []
      pure res) =
    authM5MkCutExp S P (idx + 1) A := by
  unfold authM5MkCutExp; refine bind_congr fun secb => ?_
  unfold authM5MkCutImpl; dsimp only
  rw [simulateQ_runWithChalStepM5_stateT P prfMkRandChal (prfMkSendStepChal S idx) A.run (AuthM5MkState.empty S secb) [],
    bind_map_left, ← authM5MkStepCore_strip_cache S P (idx + 1) none A secb]
  refine simulateQ_rel_obs_m5 (MkRandRel P idx)
    (fun q => StateT.mk fun pair => (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ (mkRandImpl P) (prfMkSendStepChal S idx q pair.1)).run pair.2)
    (fun q => StateT.mk fun t => Prod.map id (projMkCache P) <$> authM5MkCutStep S P (idx + 1) q t)
    (fun gq ⟨s, prfCache⟩ t hR f1 f2 hCont => ?_)
    A.run (AuthM5MkState.empty S secb, []) (AuthM5MkState.empty S secb)
    ⟨⟨validAuthM5_empty S P secb, (fun _ h => by cases h), mkSlotInv_empty S secb,
      fun _ => rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩, rfl, rfl, rfl, rfl, rfl⟩
    (fun x => (simulateQ (mkRandImpl P) (embedPrim (finalizeAuthM5Prim S true secb x.1 x.2.1.mst))).run [] >>= fun y => pure y.1)
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst)
    (fun b' pair t hR => by
      rw [simulateQ_embedPrim_stateT P prfMkRandChal, bind_map_left,
        simulateQ_finalizeAuthM5Prim S P true secb b' pair.1.mst hR.inv.valid]
      simp only [finalizeAuthM5, hR.hyb_eq, bind_pure])
  have hInv := hR.inv
  have hMapAdvSelf := advKeys_map_eq_self_of_valid P s.mst.hyb.base.advKeys hInv.advPow8
  have hTeq : t = { s with mst := { s.mst with mkSaltCache := t.mst.mkSaltCache } } := hR.t_eq_mkc
  simp only [StateT.run_mk]
  cases gq with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [authM5MkCutStep, authM5MkStepCore, prfMkSendStepChal]; split
    · simp only [simulateQ_pure, StateT.run_pure, map_pure, pure_bind, Prod.map, id_eq]
      exact hCont .noneResp _ _ ⟨⟨hInv.valid, hInv.advPow8, mkSlotInv_incSend hInv.slotInv s.mst rfl rfl rfl,
        hInv.empty_if, hInv.has_salt0, hInv.no_mkc_idx⟩,
        by dsimp only [projMkCache, cacheAuthAdvKeysM5]; rw [hR.hyb_eq, hMapAdvSelf], hR.irc_eq, by rw [hR.sc_eq], hR.slot_eq, hR.fn_eq⟩
    · exact prfMkSend_rand_step_send P idx s prfCache t hR _ (by trivial) u bundle m0 m1 f1 f2 hCont
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    dsimp only [authM5MkCutStep, authM5MkStepCore, prfMkSendStepChal]
    rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P prfMkRandChal]
    have hRecvOpt : ∀ (p? : Option (PreparedAuthM5Recv S)),
        (∀ p, p? = some p → (p.tag.hstDec = p.hstDec ∧ ValidAuthM5 S P { hyb := p.hstDec }) ∧ PreparedAuthM5RecvSpec P s.mst p) →
        (((fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ (mkRandImpl P) (match p? with | none => pure (.noneResp, s) | some p => evalAuthM5RecvScheduleMkChal idx s p >>= fun sr => embedPrim (p.tag.finishPrim true sr) >>= fun r => pure (r.1, { s with mst := r.2 }))).run prfCache) >>= f1) =
        ((Prod.map id (projMkCache P) <$> (match p? with | none => pure (.noneResp, t) | some p => evalAuthM5RecvScheduleMkPure P (idx + 1) t p >>= fun sr => let (resp, mst') := p.tag.finishPure true P sr; pure (resp, { t with mst := mst' }))) >>= f2) := fun p? hP => by
      cases p? with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, map_pure, pure_bind, Prod.map, id_eq]
        exact hCont .noneResp _ _ ⟨hInv, by dsimp only [projMkCache, cacheAuthAdvKeysM5]; rw [hR.hyb_eq, hMapAdvSelf], hR.irc_eq, hR.sc_eq, hR.slot_eq, hR.fn_eq⟩
      | some p => obtain ⟨⟨hT, hVP⟩, hSp⟩ := hP p rfl; exact prfMkSend_rand_branch_recv P idx s prfCache t hR p hT hVP hSp f1 f2 hCont
    first
    | (rw [simulateQ_prepareAuthM5RecvOPKPrim true S P k j o msg s.mst hInv.valid hInv.advPow8, map_pure, pure_bind,
          show prepareAuthM5RecvOPKPure true P k j o msg t.mst = prepareAuthM5RecvOPKPure true P k j o msg s.mst by rw [hTeq]; rfl]
       exact hRecvOpt _ fun p hp => ⟨prepareAuthM5RecvOPKPure_valid true P k j o msg s.mst hInv.valid hp, prepareAuthM5RecvOPKPure_spec true P k j o msg s.mst hp⟩)
    | (rw [simulateQ_prepareAuthM5RecvNoOPKPrim true S P k j l msg s.mst hInv.valid hInv.advPow8, map_pure, pure_bind,
          show prepareAuthM5RecvNoOPKPure true P k j l msg t.mst = prepareAuthM5RecvNoOPKPure true P k j l msg s.mst by rw [hTeq]; rfl]
       exact hRecvOpt _ fun p hp => ⟨prepareAuthM5RecvNoOPKPure_valid true P k j l msg s.mst hInv.valid hp, prepareAuthM5RecvNoOPKPure_spec true P k j l msg s.mst hp⟩)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact prfMkSend_rand_step_other P idx s prfCache t hR _ ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ f1 f2 hCont

/-! ## Main Theorem: `authM5_hop_G3_7_G3_8_le` -/

/-- `PrfMsgKeys` hybrid hop on M5 persisted-RO states:
    `|authM5Adv .g3_7_send - authM5Adv .g3_8_send| ≤
      2 * S.N_send_tot * (PrfMsgKeys P (prfMkSendReductionAuth1Key S b A)).toReal`. -/
theorem authM5_hop_G3_7_G3_8_le (S : Setup) (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    |authM5Adv .g3_7_send S P A.1 - authM5Adv .g3_8_send S P A.1| ≤
      2 * (S.N_send_tot : ℝ) * (PrfMsgKeys P (prfMkSendReductionAuth1Key S b A)).toReal := by
  unfold authM5Adv
  rw [← authM5MkCutExp_zero_eq_g3_7 S P A.1, ← authM5MkCutExp_end_eq_g3_8 S P b A]
  by_cases hN : S.N_send_tot = 0
  · simp [hN]
  · have hNPos : 0 < S.N_send_tot := Nat.pos_of_ne_zero hN
    refine abs_sub_boolBias_le_two_mul_of_avg_diff S.N_send_tot (fun i => authM5MkCutExp S P i A.1) _ ?_
    let M := StateT MkPrfCache ProbComp
    let fBranch : Bool → ProbComp Bool := fun coin =>
      if coin then
        sampleBytes32 >>= fun mkSeed =>
          (simulateQ ((primBaseImpl P).liftTarget M + (mkRealChal P mkSeed).liftTarget M)
            (prfMkSendReductionAuth1Key S b A).run).run [] >>= fun x => pure x.1
      else
        sampleBytes32 >>= fun _ =>
          (simulateQ (mkRandImpl P) (prfMkSendReductionAuth1Key S b A).run).run [] >>= fun x => pure x.1
    have hExp : prfMsgKeysExp P (prfMkSendReductionAuth1Key S b A) = (($ᵗ Bool) >>= fun coin => fBranch coin >>= fun b' => pure (b' == coin)) := by
      unfold prfMsgKeysExp; refine bind_congr fun coin => ?_
      cases coin
      · simp only [fBranch, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]; rfl
      · simp only [fBranch, ↓reduceIte, bind_assoc, pure_bind]
        refine bind_congr fun mkSeed => ?_
        rw [show (fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList)) : QueryImpl prfMsgKeysSpec M) =
            (mkRealChal P mkSeed).liftTarget M from funext fun q => by cases q; simp [QueryImpl.liftTarget, mkRealChal]]
    have hT : 𝒟[fBranch true] = 𝒟[sampleIndexRange S.N_send_tot >>= fun idx => authM5MkCutExp S P idx A.1] := by
      simp only [fBranch, ↓reduceIte]
      have h1 : ∀ mkSeed : Bytes,
          ((simulateQ ((primBaseImpl P).liftTarget M + (mkRealChal P mkSeed).liftTarget M)
            (prfMkSendReductionAuth1Key S b A).run).run [] >>= fun x => pure x.1) =
          (sampleIndexRange S.N_send_tot >>= fun idx => ($ᵗ Bool) >>= fun secb =>
            simulateQ (primBaseImpl P + mkRealChal P mkSeed) (runWithChalStepM5 (prfMkSendStepChal S idx) A.1.run (AuthM5MkState.empty S secb)) >>=
              fun res => simulateQ (primBaseImpl P) (finalizeAuthM5Prim S true secb res.1 res.2.mst)) := fun mkSeed => by
        rw [simulateQ_liftTarget_stateless_m5 P (mkRealChal P mkSeed), bind_map_left, bind_pure]
        unfold prfMkSendReductionAuth1Key; dsimp only
        rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_embedUnif]; refine bind_congr fun idx => ?_
        rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_embedUnif]; refine bind_congr fun secb => ?_
        rw [simulateQ_bind]; exact bind_congr fun _ => simulateQ_embedPrim P (mkRealChal P mkSeed) _
      rw [bind_congr h1, OracleComp.evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange S.N_send_tot)]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ (fun idx _ => prfMkSend_real_branch_eq S P hWF idx A.1)
    have hF : 𝒟[fBranch false] = 𝒟[sampleIndexRange S.N_send_tot >>= fun idx => authM5MkCutExp S P (idx + 1) A.1] := by
      simp only [fBranch, Bool.false_eq_true, ↓reduceIte]; rw [OracleComp.evalDist_bind_const sampleBytes32]; congr 1
      unfold prfMkSendReductionAuth1Key; dsimp only
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P prfMkRandChal, simulateQ_embedUnif, bind_map_left, bind_assoc]
      refine bind_congr fun idx => ?_
      rw [← prfMkSend_rand_branch_eq S P idx A.1, simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P prfMkRandChal, simulateQ_embedUnif, bind_map_left, bind_assoc]
      refine bind_congr fun secb => ?_; rw [simulateQ_bind, StateT.run_bind, bind_assoc]
      refine bind_congr fun ⟨⟨_, _⟩, _⟩ => by dsimp only; rw [simulateQ_embedPrim_stateT P prfMkRandChal, simulateQ_embedPrim_stateT P prfMkRandChal]; simp only [bind_map_left, bind_pure]
    unfold PrfMsgKeys
    have hSampEq : sampleIndexRange S.N_send_tot = RoKem.sampleIndexRange S.N_send_tot := rfl
    rw [hExp, evalDist_bool_coin_eq_abs_sub fBranch, hT, hF, hSampEq,
      evalDist_sampleIndexRange_bind_true S.N_send_tot hNPos, evalDist_sampleIndexRange_bind_true S.N_send_tot hNPos]

end Proofs.SignalPqxdh.Security

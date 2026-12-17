/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Mon -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHB -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5MkSend
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5: `PrfHmac` ideal-send tag switch (`runAuthM5MonB 0 → runAuthM5MonB S.N_send_tot`)

Switches the ideal-send AEAD tags in `runAuthM5MonB` from real `P.aeadEnc` tags to uniform 8-byte
tags across all `S.N_send_tot` send slots via `S.N_send_tot` single-query `PrfHmac` arms:

- `prfHmacSendTagArm S sIdx oa`: `OracleComp PrfHmacSimSpec Bool` using at most `1` `prfHmacSpec`
  query and at most `b.q_total * (S.N_dh * 26 + 18)` primitive queries.
- `evalDist_prfHmacSendTagArm_real`: real HMAC challenger reproduces `runAuthM5MonB sIdx`.
- `evalDist_prfHmacSendTagArm_ideal`: lazy RF challenger reproduces `runAuthM5MonB (sIdx + 1)`.
- `authM5_monB_to_unifSend_eq`: telescoping identity from `runAuthM5MonB 0` to
  `runAuthM5MonB S.N_send_tot` (`G4_unifSend`).
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh hiding primQ embedUnif embedPrim

namespace Proofs.SignalPqxdh.Security

/-! ## Section 1: Reusable `PrimBaseSpec` & `PrfHmacSimSpec` helpers for `MonB` -/

/-- `PrimBaseSpec` version of `evalAuthM5MonBRecvSchedule` (uses ≤ 5 primitive queries). -/
@[expose] def evalAuthM5MonBRecvSchedulePrim {S : Setup} (bSt : AuthM5MonBState S)
    (p : PreparedAuthM5Recv S) :
    OracleComp PrimBaseSpec (AuthM5RecvScheduleRes S × List Bytes × Bool) :=
  let mst := { bSt.mst with hyb := p.hstDec }
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
      match sp? with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          bSt.nonB2RootKeys, false)
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
              st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, false)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, false)
    else
      embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun ((_, ck1_0), irc') =>
      (primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
        match sp? with
        | none => pure false
        | some (_pqrStB, spqrSalt?) =>
          primQ (.chainKdfSeed ck1_0) >>= fun mkSeed =>
          primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun mk =>
          primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun dec =>
          pure dec.isSome) >>= fun fB =>
      pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
        bSt.nonB2RootKeys, fB)
  | none =>
    embedUnif (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets) >>= fun (drKey, roCache') =>
    embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      (if bSt.nonB2RootKeys.contains drKey.rootKey then pure false
        else
          primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
          match sp? with
          | none => pure false
          | some (_pqrStB, spqrSalt?) =>
            primQ (.chainKdfSeed ck1_0) >>= fun mkSeed =>
            primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun mk =>
            primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun dec =>
            pure dec.isSome) >>= fun fB =>
      pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
        bSt.nonB2RootKeys, fB)
    else
      let nonB2' := drKey.rootKey :: bSt.nonB2RootKeys
      primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun (sp? : Option (Bytes × Option Bytes)) =>
      match sp? with
      | none =>
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), nonB2', false)
      | some (_pqrStB, spqrSalt?) =>
        primQ (.chainKdfSeed ck1_0) >>= fun (mkSeed : Bytes) =>
        primQ (.chainKdfNext ck1_0) >>= fun (ck1_1 : Bytes) =>
        primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun (mk : MessageKeys) =>
        primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun (dec? : Option Bytes) =>
        match dec? with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), nonB2', false)
        | some pt =>
          pure ((some (drKey, rk1, ck1_1, pt), roCache', rootRoCache',
              mst.idealRootCache, mst.mkSaltCache), nonB2', false)

private theorem primBounded_evalAuthM5MonBRecvSchedulePrim {S : Setup} (bSt : AuthM5MonBState S)
    (p : PreparedAuthM5Recv S) :
    PrimBounded (evalAuthM5MonBRecvSchedulePrim bSt p) 5 := by
  have hDec : ∀ (ck1_0 : Bytes) (spqrSalt? : Option Bytes), PrimBounded
      (primQ (.chainKdfSeed ck1_0) >>= fun mkSeed =>
       primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun mk =>
       primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun dec => pure dec.isSome) 3 := fun _ _ =>
    primBounded_bind_le 2 (primBounded_primQ _) (fun _ =>
      primBounded_bind_le 1 (primBounded_primQ _) (fun _ =>
        primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure') (by omega))
        (by omega)) (by omega)
  unfold evalAuthM5MonBRecvSchedulePrim; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only; cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun x =>
        primBounded_bind_le 0 (m := 4)
          (primBounded_bind_le 3 (primBounded_primQ _) (fun sp? => by
            cases sp? with | none => exact primBounded_pure' | some sp => exact hDec x.1.2 sp.2) (by omega))
          (fun _ => primBounded_pure') (by omega)) (by omega)
    · simp only [↓reduceIte]
      exact primBounded_bind_le 4 (primBounded_primQ _) (fun sp? => by
        cases sp? with | none => exact primBounded_pure' | some _ => dsimp only; split_ifs <;> exact primBounded_pure') (by omega)
  | none =>
    refine primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun ⟨drKey, _⟩ =>
      primBounded_bind_le 5 (primBounded_embedUnif _ 0) (fun ⟨⟨_, ck1_0⟩, _⟩ => ?_) (by omega)) (by omega)
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact primBounded_bind_le 4 (primBounded_primQ _) (fun sp? => by
        cases sp? with
        | none => exact primBounded_pure'
        | some _ =>
          exact primBounded_bind_le 3 (primBounded_primQ _) (fun _ =>
            primBounded_bind_le 2 (primBounded_primQ _) (fun _ =>
              primBounded_bind_le 1 (primBounded_primQ _) (fun _ =>
                primBounded_bind_le 0 (primBounded_primQ _)
                  (fun dec? => by cases dec? <;> exact primBounded_pure') (by omega))
                (by omega)) (by omega)) (by omega)) (by omega)
    · simp only [↓reduceIte]; cases bSt.nonB2RootKeys.contains drKey.rootKey
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact primBounded_bind_le 0 (m := 4)
          (primBounded_bind_le 3 (primBounded_primQ _) (fun sp? => by
            cases sp? with | none => exact primBounded_pure' | some sp => exact hDec ck1_0 sp.2) (by omega))
          (fun _ => primBounded_pure') (by omega)
      · simp only [↓reduceIte]
        exact primBounded_bind_le 0 (primBounded_pure false 5) (fun _ => primBounded_pure') (by omega)

private theorem simulateQ_evalAuthM5MonBRecvSchedulePrim {S : Setup} (P : Primitives)
    (bSt : AuthM5MonBState S) (p : PreparedAuthM5Recv S)
    (hSpec : PreparedAuthM5RecvSpec P { bSt.mst with hyb := p.hstDec } p)
    (hHon : p.isUncorruptedHonestSender =
      match findHonestPrincipal P p.hstDec.base.principals p.msg.hdr.ikAPk with
      | some (_, sEntry) => !sEntry.corrupted | none => false) :
    simulateQ (primBaseImpl P) (evalAuthM5MonBRecvSchedulePrim bSt p) =
      evalAuthM5MonBRecvSchedule P { bSt with mst := { bSt.mst with hyb := p.hstDec } }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg := by
  have hDec : ∀ (ck1_0 : Bytes) (spqrSalt? : Option Bytes),
      simulateQ (primBaseImpl P)
        (primQ (.chainKdfSeed ck1_0) >>= fun mkSeed =>
         primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun mk =>
         primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun dec => pure dec.isSome) =
      pure (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt).isSome := fun _ _ => by
    rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_aeadDec_m5, pure_bind, simulateQ_pure]
  unfold evalAuthM5MonBRecvSchedulePrim evalAuthM5MonBRecvSchedule; dsimp only
  rw [← hSpec.matched, ← hSpec.dhR, ← hSpec.ad]
  cases hM : p.matchedSess? with
  | some s =>
    have hEph := hSpec.sameEph; rw [hM] at hEph; dsimp only at hEph; rw [hEph]
    by_cases hEphEq : P.pow8 p.msg.ephAPk = P.pow8 s.ephAPk
    · simp only [hEphEq, beq_self_eq_true, ↓reduceIte]
      rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    · simp only [beq_false_of_ne hEphEq, Bool.false_eq_true, ↓reduceIte]
      rw [simulateQ_bind, simulateQ_embedUnif]
      refine bind_congr fun ⟨⟨_, ck1_0⟩, _⟩ => ?_
      rw [simulateQ_bind, simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => simp [simulateQ_pure]
      | some sp => dsimp only; rw [hDec ck1_0 sp.2, pure_bind, simulateQ_pure]
  | none =>
    simp only [evalHkdfOrRo, evalRootKdfOrRo, AuthSubHops1to3.evalHkdfRoPure,
      AuthSubHops1to3.evalRootKdfRoPure, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      simulateQ_bind, simulateQ_embedUnif]
    refine bind_congr fun ⟨drKey, roCache'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ => ?_
    rw [hHon]
    cases hF : findHonestPrincipal P p.hstDec.base.principals p.msg.hdr.ikAPk with
    | none =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
      cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none => exact simulateQ_pure _ _
      | some _ =>
        dsimp only; rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
          simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind, simulateQ_bind,
          simulateQ_primQ_deriveMsgKeys_m5, pure_bind, simulateQ_bind, simulateQ_primQ_aeadDec_m5, pure_bind]
        cases P.aeadDec _ _ _ <;> exact simulateQ_pure _ _
    | some ps =>
      rcases ps with ⟨_, ⟨_, _, _, _, corr⟩⟩; dsimp only; cases corr
      · simp only [Bool.not_false, ↓reduceIte, simulateQ_bind]
        cases bSt.nonB2RootKeys.contains drKey.rootKey
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
          cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp [simulateQ_pure]
          | some sp => dsimp only; rw [hDec ck1_0 sp.2, pure_bind, simulateQ_pure]
        · simp only [↓reduceIte, simulateQ_pure, pure_bind]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
        cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none => exact simulateQ_pure _ _
        | some _ =>
          dsimp only; rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
            simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind, simulateQ_bind,
            simulateQ_primQ_deriveMsgKeys_m5, pure_bind, simulateQ_bind, simulateQ_primQ_aeadDec_m5, pure_bind]
          cases P.aeadDec _ _ _ <;> exact simulateQ_pure _ _

private abbrev cacheAuthAdvKeysMonB {S : Setup} (P : Primitives) (bSt : AuthM5MonBState S) :
    AuthM5MonBState S :=
  { bSt with mst := cacheAuthAdvKeysM5 P bSt.mst }

private def eraseMkIdeal {S : Setup} (s : IdealAuthSession S) : IdealAuthSession S :=
  { s with deriveMessageKeys := { cipherKey := [], macKey := [], iv := [] } }

private abbrev eraseMkM5 {S : Setup} (mst : AuthM5State S) : AuthM5State S :=
  { mst with hyb := { mst.hyb with idealSessions := mst.hyb.idealSessions.map eraseMkIdeal } }

private abbrev eraseMkMonB {S : Setup} (bSt : AuthM5MonBState S) : AuthM5MonBState S :=
  { bSt with mst := eraseMkM5 bSt.mst }

private theorem finishAuthM5SendNoP_cache {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (mkSeed ck1_1 : Bytes) (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes)
    (mk : MessageKeys) (ad aeadCt : Bytes) (mst : AuthM5State S) :
    p.finish mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt (cacheAuthAdvKeysM5 P mst) =
      Prod.map id (cacheAuthAdvKeysM5 P)
        (p.finish mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt mst) := by
  unfold PreparedAuthM5Send.finish finishAuthM5SendNoP cacheAuthAdvKeysM5
  cases p.peerPrincipal?.isSome <;> rfl

/-! ## Section 2: Single-slot `PrfHmac` send-tag arm (`prfHmacSendTagArm`) -/

/-- Completes a prepared M5 send inside `PrfHmacSimSpec`, querying the `PrfHmac` challenger once
    when `p.isIdealSend` and `sendCount == sIdx`, using uniform tags for `sendCount < sIdx`, and
    real `aeadEnc` tags for `sIdx < sendCount`. -/
@[expose] def finishSendTagChal {S : Setup} (sIdx : Nat) (p : PreparedAuthM5Send S)
    (bSt : AuthM5MonBState S) :
    OracleComp PrfHmacSimSpec (AuthResponse × AuthM5MonBState S) :=
  let mst := bSt.mst
  let nonB2' := if p.isIdealSend then bSt.nonB2RootKeys else p.drKey.rootKey :: bSt.nonB2RootKeys
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { mst.hyb with base := { mst.hyb.base with
        roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
  (if p.isIdealSend then do
      let ms ← prfHmacUnif sampleBytes32
      let cn ← prfHmacUnif sampleBytes32
      pure (ms, cn)
    else do
      let ms ← prfHmacPrimQ (.chainKdfSeed p.ck1_0)
      let cn ← prfHmacPrimQ (.chainKdfNext p.ck1_0)
      pure (ms, cn)) >>= fun (mkSeed, ck1_1) =>
  prfHmacPrimQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
  match sp? with
  | none =>
    pure (.noneResp,
      { bSt with mst := mstPersisted, sendCount := bSt.sendCount + 1, nonB2RootKeys := nonB2' })
  | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
    let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
    if p.isIdealSend then
      prfHmacUnif sampleMessageKeys80 >>= fun mk =>
      prfHmacPrimQ (.aeadEnc mk ad p.msgPlain) >>= fun ct0 =>
      (if bSt.sendCount < sIdx then do
          let t ← prfHmacUnif sampleBytes32
          pure (etmBody ct0 ++ t.take 8)
        else if bSt.sendCount == sIdx then do
          let t ← prfHmacEvalQ (aeadMacInput ad (etmBody ct0))
          pure (etmBody ct0 ++ t.take 8)
        else
          pure ct0) >>= fun aeadCt =>
      let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
        p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
        p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
        p.roCache' p.rootRoCache' mst
      pure (r.1, { bSt with mst := r.2, sendCount := bSt.sendCount + 1, nonB2RootKeys := nonB2' })
    else
      prfHmacPrimQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun mk =>
      prfHmacPrimQ (.aeadEnc mk ad p.msgPlain) >>= fun aeadCt =>
      let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
        p.isFreshPeer p.isIdealSend p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
        p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
        mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
        p.roCache' p.rootRoCache' mst
      pure (r.1, { bSt with mst := r.2, sendCount := bSt.sendCount + 1, nonB2RootKeys := nonB2' })

/-- Step function for `prfHmacSendTagArm S sIdx`. -/
@[expose] def prfHmacSendTagStep (S : Setup) (sIdx : Nat) (q : AuthQuery S)
    (bSt : AuthM5MonBState S) :
    OracleComp PrfHmacSimSpec (AuthResponse × AuthM5MonBState S) := do
  match q with
  | .sendOPK u i bundle m0 m1 =>
    let bBump := { bSt with sendCount := bSt.sendCount + 1 }
    if bundle.opkB?.isNone then return (.noneResp, bBump)
    else
      match ← embedPrim (prepareAuthM5SendPrim false false S (.sendOPK u i) u bundle m0 m1 bSt.mst) with
      | none => return (.noneResp, bBump)
      | some p => finishSendTagChal sIdx p bSt
  | .sendNoOPK u i bundle m0 m1 =>
    let bBump := { bSt with sendCount := bSt.sendCount + 1 }
    if bundle.opkB?.isSome then return (.noneResp, bBump)
    else
      match ← embedPrim (prepareAuthM5SendPrim false false S (.sendNoOPK u i) u bundle m0 m1 bSt.mst) with
      | none => return (.noneResp, bBump)
      | some p => finishSendTagChal sIdx p bSt
  | .recvOPK k j o msg =>
    match ← embedPrim (prepareAuthM5RecvOPKPrim false S k j o msg bSt.mst) with
    | none => return (.noneResp, { bSt with recvCount := bSt.recvCount + 1 })
    | some p =>
      let (schedRes, nonB2', fB) ← embedPrim (evalAuthM5MonBRecvSchedulePrim bSt p)
      let (resp, mst') ← embedPrim (p.tag.finishPrim false schedRes)
      return (resp, {
        mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
        nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })
  | .recvNoOPK k j l msg =>
    match ← embedPrim (prepareAuthM5RecvNoOPKPrim false S k j l msg bSt.mst) with
    | none => return (.noneResp, { bSt with recvCount := bSt.recvCount + 1 })
    | some p =>
      let (schedRes, nonB2', fB) ← embedPrim (evalAuthM5MonBRecvSchedulePrim bSt p)
      let (resp, mst') ← embedPrim (p.tag.finishPrim false schedRes)
      return (resp, {
        mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
        nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })
  | .roRootQuery rk dh =>
    let (resp, mst') ← embedPrim (stepAuthM5OtherPrim false S (.roRootQuery rk dh) bSt.mst)
    return (resp, { bSt with mst := mst', nonB2RootKeys := rk :: bSt.nonB2RootKeys })
  | q_other =>
    let (resp, mst') ← embedPrim (stepAuthM5OtherPrim false S q_other bSt.mst)
    return (resp, { bSt with mst := mst' })

/-- Single-slot `PrfHmac` arm switching ideal send `sIdx` from real AEAD tag to uniform 8-byte tag. -/
@[expose] def prfHmacSendTagArm (S : Setup) (sIdx : Nat) (A : AuthAdversary S) :
    OracleComp PrfHmacSimSpec Bool := do
  let secb ← prfHmacUnif ($ᵗ Bool)
  let (_, finalSt) ← runWithChalStepM5 (prfHmacSendTagStep S sIdx) A.run (AuthM5MonBState.empty S secb)
  return finalSt.forgedBNoHit

/-- `ProbComp` execution of `prfHmacSendTagArm` against `PrfHmac` oracle bit `bit`. -/
@[expose] def prfHmacSendTagExp (bit : Bool) (S : Setup) (P : Primitives) (sIdx : Nat)
    (A : AuthAdversary S) : ProbComp Bool := do
  let k ← sampleBytes32
  let (z, _) ← (simulateQ (prfFullImpl P bit k) (prfHmacSendTagArm S sIdx A)).run []
  return z

/-! ## Section 3: Shared `PrfHmacSimSpec` query bounds & simulation helpers -/

theorem isQueryBoundP_prfHmacPrimQ_prim (op : PrimQuery) :
    OracleComp.IsQueryBoundP (prfHmacPrimQ op) (fun q => isPrimQuery q = true) 1 :=
  isQueryBoundP_embedPrim_prim (primBounded_primQ op)

theorem isQueryBoundP_prfHmacUnif_prim {α : Type} (mx : ProbComp α) :
    OracleComp.IsQueryBoundP (prfHmacUnif mx) (fun q => isPrimQuery q = true) 0 :=
  isQueryBoundP_embedPrim_prim (primBounded_embedUnif mx 0)

theorem isQueryBoundP_prfHmacEvalQ_prim (x : Bytes) :
    OracleComp.IsQueryBoundP (prfHmacEvalQ x) (fun q => isPrimQuery q = true) 0 := by
  unfold prfHmacEvalQ
  rw [← bind_pure (liftM (OracleSpec.query (spec := PrfHmacSimSpec) (Sum.inr (.eval x)))),
    isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp [isPrimQuery]), fun _ => by
    simp only [isPrimQuery, Bool.false_eq_true, ↓reduceIte]; exact isQueryBoundP_pure _ _ 0⟩

theorem isQueryBoundP_prfHmacEvalQ_right (x : Bytes) :
    OracleComp.IsQueryBoundP (prfHmacEvalQ x) (fun q => q.isRight = true) 1 := by
  unfold prfHmacEvalQ
  rw [← bind_pure (liftM (OracleSpec.query (spec := PrfHmacSimSpec) (Sum.inr (.eval x)))),
    isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (by omega), fun _ => by
    simp only [Sum.isRight_inr, ↓reduceIte]; exact isQueryBoundP_pure _ _ 0⟩

theorem sim_prfFull_embedPrim {α : Type} (P : Primitives) (bit : Bool) (k : Bytes)
    (mx : OracleComp PrimBaseSpec α) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k) (embedPrim mx)).run c =
      (·, c) <$> simulateQ (primBaseImpl P) mx :=
  simulateQ_embedPrim_run P (prfEvalImpl P bit k) mx c

theorem sim_prfFull_unif {α : Type} (P : Primitives) (bit : Bool) (k : Bytes)
    (mx : ProbComp α) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k) (prfHmacUnif mx)).run c = (·, c) <$> mx := by
  unfold prfHmacUnif; rw [sim_prfFull_embedPrim, simulateQ_embedUnif]

theorem sim_prfFull_primQ (P : Primitives) (bit : Bool) (k : Bytes) (op : PrimQuery)
    {res : primSpec.Range op} (h : simulateQ (primBaseImpl P) (primQ op) = pure res)
    (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k) (prfHmacPrimQ op)).run c = pure (res, c) := by
  unfold prfHmacPrimQ; rw [sim_prfFull_embedPrim, h, map_pure]

theorem sim_prfHmac_evalQ_true (P : Primitives) (k x : Bytes) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P true k) (prfHmacEvalQ x)).run c =
      pure (hmacSha256Ref P k x, c) := by
  unfold prfHmacEvalQ prfFullImpl prfEvalImpl; simp [simulateQ_query]

theorem sim_prfHmac_evalQ_false (P : Primitives) (k x : Bytes) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P false k) (prfHmacEvalQ x)).run c =
      match c.find? (fun (m, _) => m == x) with
      | some (_, t) => pure (t, c)
      | none => sampleBytes32 >>= fun t => pure (t, (x, t) :: c) := by
  unfold prfHmacEvalQ prfFullImpl prfEvalImpl
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    QueryImpl.add_apply_inr, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
    pure_bind]
  cases c.find? (fun (m, _) => m == x) with
  | none => simp [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set]
  | some _ => simp [StateT.run_pure]

private theorem isQueryBoundP_finishSendTagChal_gen {S : Setup} (sIdx : Nat)
    (p : PreparedAuthM5Send S) (bSt : AuthM5MonBState S)
    (pred : PrfHmacSimSpec.Domain → Prop) [DecidablePred pred]
    (kPrim kEval kTot : Nat)
    (hUnif : ∀ {α : Type} (u : ProbComp α), OracleComp.IsQueryBoundP (prfHmacUnif u) pred 0)
    (hPrim : ∀ op, OracleComp.IsQueryBoundP (prfHmacPrimQ op) pred kPrim)
    (hEval : ∀ x, OracleComp.IsQueryBoundP (prfHmacEvalQ x) pred kEval)
    (hTot1 : 5 * kPrim ≤ kTot)
    (hTot2 : 2 * kPrim + (if bSt.sendCount == sIdx then kEval else 0) ≤ kTot) :
    OracleComp.IsQueryBoundP (finishSendTagChal sIdx p bSt) pred kTot := by
  have hPure : ∀ {α : Type} (a : α) (n : Nat),
      OracleComp.IsQueryBoundP (pure a : OracleComp PrfHmacSimSpec α) pred n :=
    fun _ _ => (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  unfold finishSendTagChal; dsimp only
  cases p.isIdealSend
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hCk : OracleComp.IsQueryBoundP
        (prfHmacPrimQ (.chainKdfSeed p.ck1_0) >>= fun ms => prfHmacPrimQ (.chainKdfNext p.ck1_0) >>= fun cn => pure (ms, cn))
        pred (2 * kPrim) :=
      isQueryBoundP_bind_le kPrim (hPrim _) (fun _ => isQueryBoundP_bind_le 0 (hPrim _) (fun _ => hPure _ 0) (by omega)) (by omega)
    refine isQueryBoundP_bind_le (3 * kPrim) hCk
      (fun _ => isQueryBoundP_bind_le (2 * kPrim) (hPrim _) (fun sp? => by
        cases sp? with
        | none => exact hPure _ _
        | some _ => exact isQueryBoundP_bind_le kPrim (hPrim _) (fun _ =>
            isQueryBoundP_bind_le 0 (hPrim _) (fun _ => hPure _ 0) (by omega)) (by omega)) (by omega))
      (by omega)
  · simp only [↓reduceIte]
    have hCk : OracleComp.IsQueryBoundP
        (prfHmacUnif sampleBytes32 >>= fun ms => prfHmacUnif sampleBytes32 >>= fun cn => pure (ms, cn))
        pred 0 :=
      isQueryBoundP_bind_le 0 (hUnif _) (fun _ => isQueryBoundP_bind_le 0 (hUnif _) (fun _ => hPure _ 0) (by omega)) (by omega)
    refine isQueryBoundP_bind_le kTot hCk
      (fun _ => isQueryBoundP_bind_le (kTot - kPrim) (hPrim _) (fun sp? => by
        cases sp? with
        | none => exact hPure _ _
        | some _ =>
          refine isQueryBoundP_bind_le (kTot - kPrim) (hUnif _) (fun _ =>
            isQueryBoundP_bind_le (kTot - 2 * kPrim) (hPrim _) (fun ct0 => ?_) (by omega)) (by omega)
          by_cases hLt : bSt.sendCount < sIdx
          · simp only [hLt, ↓reduceIte]
            exact isQueryBoundP_bind_le 0 (isQueryBoundP_bind_le (n := 0) 0 (hUnif _) (fun _ => hPure _ 0) (by omega))
              (fun _ => hPure _ 0) (by omega)
          · simp only [hLt, ↓reduceIte]; cases hEq : (bSt.sendCount == sIdx)
            · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]; exact hPure _ _
            · simp only [↓reduceIte]
              exact isQueryBoundP_bind_le 0 (isQueryBoundP_bind_le (n := kEval) 0 (hEval _) (fun _ => hPure _ 0) (by omega))
                (fun _ => hPure _ 0) (by simp only [hEq, ↓reduceIte] at hTot2; omega)) (by omega))
      (by omega)

private theorem prfHmacSendTagStep_sendCount {S : Setup} (sIdx : Nat)
    (q : AuthQuery S) (bSt : AuthM5MonBState S) :
    ∀ x ∈ support (prfHmacSendTagStep S sIdx q bSt),
      x.2.sendCount = if isAuthSendQuery (.inr q) then bSt.sendCount + 1 else bSt.sendCount := by
  intro x hx; unfold prfHmacSendTagStep at hx
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    simp only [isAuthSendQuery, ↓reduceIte]; dsimp only at hx; split_ifs at hx
    · rw [mem_support_pure_iff] at hx; rw [hx]
    · rcases MonadAttach.mem_support_bind.mp hx with ⟨p?, _, hx⟩
      cases p? with
      | none => rw [mem_support_pure_iff] at hx; rw [hx]
      | some p =>
        unfold finishSendTagChal at hx; dsimp only at hx
        rcases MonadAttach.mem_support_bind.mp hx with ⟨_, _, hx⟩
        rcases MonadAttach.mem_support_bind.mp hx with ⟨sp?, _, hx⟩
        cases sp? with
        | none => rw [mem_support_pure_iff] at hx; rw [hx]
        | some _ =>
          dsimp only at hx; cases hId : p.isIdealSend
          · simp only [hId, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
            rcases hx with ⟨_, _, _, _, rfl⟩; rfl
          · simp only [hId, ↓reduceIte, MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
            rcases hx with ⟨_, _, _, _, _, _, rfl⟩; rfl
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    simp only [isAuthSendQuery, ↓reduceIte]
    rcases MonadAttach.mem_support_bind.mp hx with ⟨p?, _, hx⟩
    cases p? with
    | none => rw [mem_support_pure_iff] at hx; rw [hx]
    | some _ =>
      simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
      rcases hx with ⟨_, _, _, _, rfl⟩; rfl
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    simp only [isAuthSendQuery]
    simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl

private theorem isQueryBoundP_prfHmacSendTagStep_gen {S : Setup} (sIdx : Nat)
    (q : AuthQuery S) (bSt : AuthM5MonBState S)
    (pred : PrfHmacSimSpec.Domain → Prop) [DecidablePred pred]
    (kPrim kEval : Nat)
    (hUnif : ∀ {α : Type} (u : ProbComp α), OracleComp.IsQueryBoundP (prfHmacUnif u) pred 0)
    (hPrim : ∀ op, OracleComp.IsQueryBoundP (prfHmacPrimQ op) pred kPrim)
    (hEval : ∀ x, OracleComp.IsQueryBoundP (prfHmacEvalQ x) pred kEval)
    (hEmb : ∀ {α : Type} (oa : OracleComp PrimBaseSpec α) n,
      PrimBounded oa n → OracleComp.IsQueryBoundP (embedPrim (spec := prfHmacSpec) oa) pred (kPrim * n)) :
    OracleComp.IsQueryBoundP (prfHmacSendTagStep S sIdx q bSt) pred
      (kPrim * (S.N_dh * 26 + 18) + if isAuthSendQuery (.inr q) && (bSt.sendCount == sIdx) then kEval else 0) := by
  have hPure : ∀ {α : Type} (a : α) (n : Nat),
      OracleComp.IsQueryBoundP (pure a : OracleComp PrfHmacSimSpec α) pred n :=
    fun _ _ => (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _)
  have hRecvCont : ∀ p? : Option (PreparedAuthM5Recv S),
      OracleComp.IsQueryBoundP ((match p? with
        | none => pure (.noneResp, { bSt with recvCount := bSt.recvCount + 1 })
        | some p =>
          embedPrim (evalAuthM5MonBRecvSchedulePrim bSt p) >>= fun (sr, nb, fB) =>
          embedPrim (p.tag.finishPrim false sr) >>= fun (resp, mst') =>
          pure (resp, { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
                        nonB2RootKeys := nb, forgedBNoHit := bSt.forgedBNoHit || fB })) :
          OracleComp PrfHmacSimSpec (AuthResponse × AuthM5MonBState S))
        pred (kPrim * (5 + S.N_dh * 12)) := fun p? => by
    cases p? with
    | none => exact hPure _ _
    | some p =>
      exact (isQueryBoundP_bind (hEmb _ _ (primBounded_evalAuthM5MonBRecvSchedulePrim bSt p)) fun res _ =>
        isQueryBoundP_bind (hEmb _ _ (primBounded_authM5RecvTag_finishPrim false p.tag res.1))
          fun _ _ => hPure _ 0).mono (by simp only [Nat.add_zero, ← Nat.mul_add]; exact Nat.mul_le_mul_left kPrim (by omega))
  unfold prfHmacSendTagStep
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    simp only [isAuthSendQuery, decide_true, Bool.true_and]; split
    · exact hPure _ _
    · refine isQueryBoundP_bind_le (kPrim * 5 + if (bSt.sendCount == sIdx) = true then kEval else 0)
        (hEmb _ _ (primBounded_prepareAuthM5SendPrim false false S _ _ _ _ _ bSt.mst)) (fun p? => ?_)
        (by have hM : kPrim * (S.N_dh * 18 + 13) + kPrim * 5 ≤ kPrim * (S.N_dh * 26 + 18) := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left kPrim (by omega)
            omega)
      cases p? with
      | none => exact hPure _ _
      | some p =>
        exact isQueryBoundP_finishSendTagChal_gen sIdx p bSt pred kPrim kEval _
          hUnif hPrim hEval (by omega) (by split_ifs <;> omega)
  | recvOPK k j ol msg | recvNoOPK k j ol msg =>
    simp only [isAuthSendQuery, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact isQueryBoundP_bind_le (kPrim * (5 + S.N_dh * 12))
      (by first
          | exact hEmb _ _ (primBounded_prepareAuthM5RecvOPKPrim false S k j ol msg bSt.mst)
          | exact hEmb _ _ (primBounded_prepareAuthM5RecvNoOPKPrim false S k j ol msg bSt.mst))
      hRecvCont (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left kPrim (by omega))
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    simp only [isAuthSendQuery, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact (isQueryBoundP_bind (hEmb _ _ (primBounded_stepAuthM5OtherPrim false S _ bSt.mst))
      fun _ _ => hPure _ 0).mono (by simp only [add_zero]; exact Nat.mul_le_mul_left kPrim (by omega))

theorem isQueryBoundP_prfHmacSendTagArm_right (S : Setup) (sIdx : Nat) (A : AuthAdversary S) :
    OracleComp.IsQueryBoundP (prfHmacSendTagArm S sIdx A)
      (fun q => q.isRight = true) 1 := by
  have hStepRight : ∀ q st, OracleComp.IsQueryBoundP (prfHmacSendTagStep S sIdx q st)
      (fun q => q.isRight = true) (if isAuthSendQuery (.inr q) && (st.sendCount == sIdx) then 1 else 0) := fun q st => by
    simpa only [Nat.zero_mul, Nat.zero_add] using
      isQueryBoundP_prfHmacSendTagStep_gen sIdx q st _ 0 1
        (fun _ => isQueryBoundP_embedPrim_right _) (fun _ => isQueryBoundP_embedPrim_right _)
        isQueryBoundP_prfHmacEvalQ_right (fun _ _ _ => by simpa only [Nat.zero_mul] using isQueryBoundP_embedPrim_right _)
  unfold prfHmacSendTagArm
  refine isQueryBoundP_bind_le 1 (isQueryBoundP_embedPrim_right _) (fun secb => ?_) (by omega)
  have hRun := isQueryBoundP_runWithChalStepM5_once_plus_pred
    (prfHmacSendTagStep S sIdx) (fun _ => False) (fun st => decide (sIdx < st.sendCount))
    (fun _ _ h => False.elim h)
    (fun q st _ hF => by
      have hGt : sIdx < st.sendCount := of_decide_eq_true hF
      refine ⟨by simpa [beq_false_of_ne (by omega : st.sendCount ≠ sIdx)] using hStepRight q st,
        fun x hx => decide_eq_true_eq.mpr (by
          have hC := prfHmacSendTagStep_sendCount sIdx q st x hx; split_ifs at hC <;> omega)⟩)
    (fun q st _ _ => by
      by_cases hSend : isAuthSendQuery (.inr q)
      · by_cases hEq : st.sendCount = sIdx
        · right
          refine ⟨by simpa [hSend, beq_iff_eq.mpr hEq] using hStepRight q st,
            fun x hx => decide_eq_true_eq.mpr (by
              have hC := prfHmacSendTagStep_sendCount sIdx q st x hx; simp only [hSend, ↓reduceIte] at hC; omega)⟩
        · left; simpa [beq_false_of_ne hEq] using hStepRight q st
      · left; simpa [hSend] using hStepRight q st)
    A.run 0 (by
      have hZ : ∀ oa : OracleComp (unifSpec + authSpec S) Bool, OracleComp.IsQueryBoundP oa (fun _ => False) 0 := fun oa => by
        induction oa using OracleComp.inductionOn with
        | pure a => exact isQueryBoundP_pure _ a 0
        | query_bind q k ih => rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl id, fun u => by simp only [↓reduceIte]; exact ih u⟩
      exact hZ A.run)
    (AuthM5MonBState.empty S secb)
  have hInit : decide (sIdx < (AuthM5MonBState.empty S secb).sendCount) = false := by simp [AuthM5MonBState.empty]
  rw [hInit] at hRun; simp only [Bool.false_eq_true, ↓reduceIte] at hRun
  exact (isQueryBoundP_bind hRun (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)

theorem isQueryBoundP_prfHmacSendTagArm_prim (S : Setup) (b : QueryBudget) (sIdx : Nat)
    (A : BoundedAdv (AuthAdversary S) b) :
    OracleComp.IsQueryBoundP (prfHmacSendTagArm S sIdx A.1)
      (fun q => isPrimQuery q = true) (primQueryBudget S b) := by
  have hStep : ∀ q bSt, OracleComp.IsQueryBoundP (prfHmacSendTagStep S sIdx q bSt)
      (fun q => isPrimQuery q = true) (S.N_dh * 26 + 18) := fun q bSt => by
    simpa only [Nat.one_mul, ite_self, Nat.add_zero] using
      isQueryBoundP_prfHmacSendTagStep_gen sIdx q bSt _ 1 0
        isQueryBoundP_prfHmacUnif_prim isQueryBoundP_prfHmacPrimQ_prim
        isQueryBoundP_prfHmacEvalQ_prim (fun _ _ h => by simpa only [Nat.one_mul] using isQueryBoundP_embedPrim_prim h)
  unfold prfHmacSendTagArm
  refine isQueryBoundP_bind_le (primQueryBudget S b) (isQueryBoundP_prfHmacUnif_prim _) (fun secb => ?_) (by omega)
  have hB := primQueryBudget_ge_m5 S b
  exact (isQueryBoundP_bind
    (isQueryBoundP_runWithChalStepM5_prim (prfHmacSendTagStep S sIdx) (S.N_dh * 26 + 18) hStep
      A.1.run b.q_total A.2.2.2.2.2.1 (AuthM5MonBState.empty S secb))
    (fun _ _ => isQueryBoundP_pure _ _ 0)).mono (by omega)

/-! ## Section 4: Pure simulation & exactness of `prfHmacSendTagArm` -/

private def finishMonBSendTagPure {S : Setup} (P : Primitives) (unifCutoff : Nat)
    (kAt? : Option (Nat × Bytes)) (p : PreparedAuthM5Send S) (bSt : AuthM5MonBState S) :
    ProbComp (AuthResponse × AuthM5MonBState S) :=
  let nonB2' := if p.isIdealSend then bSt.nonB2RootKeys else p.drKey.rootKey :: bSt.nonB2RootKeys
  let mstPersisted : AuthM5State S :=
    { bSt.mst with hyb := { bSt.mst.hyb with base := { bSt.mst.hyb.base with
        roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
  (if p.isIdealSend then do let ms ← sampleBytes32; let cn ← sampleBytes32; pure (ms, cn)
   else pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0)) >>= fun (mkSeed, ck1_1) =>
  match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none => pure (.noneResp,
      { bSt with mst := mstPersisted, sendCount := bSt.sendCount + 1, nonB2RootKeys := nonB2' })
  | some (_, spqrSalt?, pqRatchetMsg) =>
    let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
    if p.isIdealSend then
      sampleMessageKeys80 >>= fun mk =>
      let ct0 := P.aeadEnc mk ad p.msgPlain
      (if bSt.sendCount < unifCutoff then do
          let t ← sampleBytes32; pure (etmBody ct0 ++ t.take 8)
        else match kAt? with
        | some (sIdx, k) =>
          if bSt.sendCount == sIdx then
            pure (etmBody ct0 ++ (hmacSha256Ref P k (aeadMacInput ad (etmBody ct0))).take 8)
          else pure ct0
        | none => pure ct0) >>= fun aeadCt =>
      let r := p.finish mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt bSt.mst
      pure (r.1, { bSt with mst := r.2, sendCount := bSt.sendCount + 1, nonB2RootKeys := nonB2' })
    else
      let mk := P.deriveMsgKeys mkSeed spqrSalt?
      let aeadCt := P.aeadEnc mk ad p.msgPlain
      let r := p.finish mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt bSt.mst
      pure (r.1, { bSt with mst := r.2, sendCount := bSt.sendCount + 1, nonB2RootKeys := nonB2' })

private def monBSendTagPureStep (S : Setup) (P : Primitives) (unifCutoff : Nat)
    (kAt? : Option (Nat × Bytes)) (q : AuthQuery S) (bSt : AuthM5MonBState S) :
    ProbComp (AuthResponse × AuthM5MonBState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
    else
      prepareAuthM5SendPure false false P (.sendOPK u i) u bundle m0 m1 bSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
      | some p => finishMonBSendTagPure P unifCutoff kAt? p bSt
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
    else
      prepareAuthM5SendPure false false P (.sendNoOPK u i) u bundle m0 m1 bSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
      | some p => finishMonBSendTagPure P unifCutoff kAt? p bSt
  | q_rest => authM5MonBStep unifCutoff S P q_rest bSt

private theorem authM5MonBSendStep_eq_prep (unifCutoff : Nat) {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bSt : AuthM5MonBState S) :
    authM5MonBSendStep unifCutoff S P sid u bundle m0 m1 bSt =
    (prepareAuthM5SendPure false false P sid u bundle m0 m1 bSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
      | some p => finishMonBSendTagPure P unifCutoff none p bSt) := by
  unfold prepareAuthM5SendPure authM5MonBSendStep finishMonBSendTagPure; dsimp only
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases m0.length != m1.length
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases bSt.mst.hyb.base.usedSendSessions.contains sid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [pure_bind]
      | some _ =>
        dsimp only
        cases findHonestPrincipal P bSt.mst.hyb.base.principals bundle.ikB
        on_goal 1 => dsimp only
        on_goal 2 =>
          rename_i fp; rcases fp with ⟨_, pE⟩; dsimp only
          rcases Bool.eq_false_or_eq_true pE.corrupted with hC | hC <;> simp only [hC]
        all_goals (
          cases m0 != m1 <;> (
            simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, pure_bind]
            all_goals (
              cases koskBundleOk P bSt.mst.hyb.base.principals bSt.mst.hyb.base.spkBundles
                bSt.mst.hyb.base.opkEntries bSt.mst.hyb.base.advKeys bundle
              · simp only [Bool.not_false, ↓reduceIte, pure_bind]
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
                cases P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB)
                    (encodeEC bundle.spkB) bundle.spkSig &&
                  P.sigVerify (resolveSigPk P bSt.mst.hyb.base.principals bundle.ikB)
                    (encodeKEM bundle.pqspkB) bundle.pqspkSig
                · simp only [Bool.not_false, ↓reduceIte, pure_bind]
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases P.kemEncaps bundle.pqspkB _ with
                  | none => simp only [pure_bind]
                  | some _ =>
                    simp only [Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.true_and,
                      Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
                    try cases (checkBundleSpkHonIdeal P bSt.mst.hyb.base.principals
                        bSt.mst.hyb.base.spkBundles bundle &&
                      (checkBundleProvenanceExact P bSt.mst.hyb.base.principals
                        bSt.mst.hyb.base.spkBundles bSt.mst.hyb.base.opkEntries bundle).2.2)
                    all_goals (
                      simp only [Bool.false_eq_true, ↓reduceIte, sampleSendDrKeyPure,
                        sampleSendRkPure, PreparedAuthM5Send.finish, bind_assoc, pure_bind]
                      repeat' (refine bind_congr fun _ => ?_)
                      cases P.spqrInitSend _ _ with
                      | none => rfl
                      | some _ =>
                        dsimp only
                        try (refine bind_congr fun _ => ?_)
                        try (by_cases hLt : bSt.sendCount < unifCutoff <;>
                          simp only [hLt, decide_true, decide_false, Bool.false_and, Bool.true_and,
                            Bool.and_false, Bool.false_eq_true, ↓reduceIte, finishAuthM5SendNoP_eq P,
                            bind_assoc, pure_bind])
                        try simp only [finishAuthM5SendNoP_eq P]
                        try rfl))))
    · simp only [↓reduceIte, pure_bind]
  · simp only [↓reduceIte, pure_bind]

private theorem monBSendTagPureStep_none_eq (unifCutoff : Nat) (S : Setup) (P : Primitives)
    (q : AuthQuery S) (bSt : AuthM5MonBState S) :
    monBSendTagPureStep S P unifCutoff none q bSt = authM5MonBStep unifCutoff S P q bSt := by
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    unfold monBSendTagPureStep authM5MonBStep; dsimp only
    split; · rfl
    · exact (authM5MonBSendStep_eq_prep unifCutoff P _ u bundle m0 m1 bSt).symm
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
  | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl

private theorem authM5MonBStep_recv_eq_prep (unifCutoff : Nat) {S : Setup} (P : Primitives)
    (q : AuthQuery S) (bSt : AuthM5MonBState S) (hRecv : isAuthRecvQuery (.inr q)) :
    let prep? := match q with
      | .recvOPK k j o msg => prepareAuthM5RecvOPKPure false P k j o msg bSt.mst
      | .recvNoOPK k j l msg => prepareAuthM5RecvNoOPKPure false P k j l msg bSt.mst
      | _ => none
    authM5MonBStep unifCutoff S P q bSt =
      match prep? with
      | none => pure (.noneResp, { bSt with recvCount := bSt.recvCount + 1 })
      | some p =>
        evalAuthM5MonBRecvSchedule P { bSt with mst := { bSt.mst with hyb := p.hstDec } }
          p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun (schedRes, nonB2', fB) =>
        let (resp, mst') := p.tag.finishPure false P schedRes
        pure (resp, { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
                      nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB }) := by
  cases q with
  | recvOPK k j ol msg | recvNoOPK k j ol msg =>
    unfold authM5MonBStep; dsimp only
    first | unfold prepareAuthM5RecvOPKPure | unfold prepareAuthM5RecvNoOPKPure
    dsimp only; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    iterate 3 (split; · rfl)
    cases bSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with | none => rfl | some pk =>
    rcases pk with ⟨_, _⟩
    cases bSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with | none => rfl | some pb =>
    rcases pb with ⟨_, bE⟩
    try (
      cases bSt.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, ol.val))
      · rfl
      rename_i po; rcases po with ⟨_, oE⟩; dsimp only
      cases oE.consumed
      swap
      · rfl
      simp only [Bool.false_eq_true, ↓reduceIte])
    try dsimp only
    split; · rfl
    cases P.kemDecaps bE.pqspkSk msg.hdr.kemCt <;> rfl
  | _ => exact False.elim hRecv

private theorem monBSendTagPureStep_support_spec (S : Setup) (P : Primitives) (unifCutoff : Nat)
    (kAt? : Option (Nat × Bytes)) (q : AuthQuery S) (bSt : AuthM5MonBState S) :
    ∀ x ∈ support (monBSendTagPureStep S P unifCutoff kAt? q bSt),
      (ValidAuthM5 S P bSt.mst → ValidAuthM5 S P x.2.mst) ∧
      x.2.sendCount = if isAuthSendQuery (.inr q) then bSt.sendCount + 1 else bSt.sendCount := by
  intro x hx
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    simp only [isAuthSendQuery, ↓reduceIte]
    unfold monBSendTagPureStep at hx; dsimp only at hx; split_ifs at hx
    · rw [mem_support_pure_iff] at hx; rw [hx]; exact ⟨id, rfl⟩
    · rcases MonadAttach.mem_support_bind.mp hx with ⟨p?, hp?, hx⟩
      cases p? with
      | none => rw [mem_support_pure_iff] at hx; rw [hx]; exact ⟨id, rfl⟩
      | some p =>
        obtain ⟨hSid, hFresh⟩ := prepareAuthM5SendPure_notUsed false false P _ u bundle m0 m1 bSt.mst hp?
        have hIsP : IsSendSessionId S p.sid := by rw [hSid]; trivial
        unfold finishMonBSendTagPure at hx; dsimp only at hx
        rcases MonadAttach.mem_support_bind.mp hx with ⟨_, _, hx⟩
        cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none => rw [hSp, mem_support_pure_iff] at hx; rw [hx]; exact ⟨fun hV => hV.withCaches _ _ _ _, rfl⟩
        | some _ =>
          rw [hSp] at hx; dsimp only at hx
          cases hId : p.isIdealSend
          · simp only [hId, Bool.false_eq_true, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]
            exact ⟨fun hV => hV.finishSend p.sid hIsP (hSid ▸ hFresh) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, rfl⟩
          · simp only [hId, ↓reduceIte, MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
            rcases hx with ⟨_, _, _, _, rfl⟩
            exact ⟨fun hV => hV.finishSend p.sid hIsP (hSid ▸ hFresh) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, rfl⟩
  | recvOPK k j ol msg | recvNoOPK k j ol msg =>
    simp only [isAuthSendQuery, ↓reduceIte]; dsimp only [monBSendTagPureStep] at hx
    rw [authM5MonBStep_recv_eq_prep unifCutoff P _ bSt (by simp [isAuthRecvQuery])] at hx; dsimp only at hx
    split at hx
    · rw [mem_support_pure_iff] at hx; rw [hx]; exact ⟨id, rfl⟩
    · rename_i p hP; simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
      rcases hx with ⟨⟨sr, _, _⟩, _, rfl⟩
      exact ⟨fun hV => by
        first
        | exact let ⟨hT, hVp⟩ := prepareAuthM5RecvOPKPure_valid false P k j ol msg bSt.mst hV hP
                authM5RecvTag_finishPure_preserves_valid false P p.tag sr (hT ▸ hVp)
        | exact let ⟨hT, hVp⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j ol msg bSt.mst hV hP
                authM5RecvTag_finishPure_preserves_valid false P p.tag sr (hT ▸ hVp), rfl⟩
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    simp only [isAuthSendQuery, ↓reduceIte]
    unfold monBSendTagPureStep authM5MonBStep at hx
    simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
    rcases hx with ⟨r, hr, rfl⟩
    exact ⟨fun hV => authM5Step_other_preserves_valid .g4_fn false P _ bSt.mst
      ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hV r hr, rfl⟩

private theorem eraseMkIdeal_idem {S : Setup} (s : IdealAuthSession S) :
    eraseMkIdeal (eraseMkIdeal s) = eraseMkIdeal s := rfl

private theorem monBSendTagPureStep_eraseMk (S : Setup) (P : Primitives) (unifCutoff : Nat)
    (kAt? : Option (Nat × Bytes)) (q : AuthQuery S) (bSt : AuthM5MonBState S) :
    Prod.map id eraseMkMonB <$> monBSendTagPureStep S P unifCutoff kAt? q (eraseMkMonB bSt) =
      Prod.map id eraseMkMonB <$> monBSendTagPureStep S P unifCutoff kAt? q bSt := by
  have hRecvErase : ∀ p : PreparedAuthM5Recv S,
      let eraseH : AuthHybridState S → AuthHybridState S := fun h =>
        { h with idealSessions := h.idealSessions.map eraseMkIdeal }
      Prod.map id eraseMkMonB <$>
        (evalAuthM5MonBRecvSchedule P { eraseMkMonB bSt with mst := { (eraseMkMonB bSt).mst with hyb := eraseH p.hstDec } }
            p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun (schedRes, nonB2', fB) =>
          let (resp, mst') := (p.tag.mapHst eraseH).finishPure false P schedRes
          pure (resp, { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
                        nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })) =
      Prod.map id eraseMkMonB <$>
        (evalAuthM5MonBRecvSchedule P { bSt with mst := { bSt.mst with hyb := p.hstDec } }
            p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun (schedRes, nonB2', fB) =>
          let (resp, mst') := p.tag.finishPure false P schedRes
          pure (resp, { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
                        nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })) := by
    intro p eraseH
    have hSched : evalAuthM5MonBRecvSchedule P { eraseMkMonB bSt with mst := { (eraseMkMonB bSt).mst with hyb := eraseH p.hstDec } }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg =
        evalAuthM5MonBRecvSchedule P { bSt with mst := { bSt.mst with hyb := p.hstDec } }
        p.kEntry p.bEntry p.opkPk? p.secrets p.msg := by
      unfold evalAuthM5MonBRecvSchedule; dsimp only [eraseH]
      rw [list_find?_map_of_pred eraseMkIdeal _ (fun _ => rfl)]
      cases p.hstDec.idealSessions.find? _ <;> rfl
    rw [hSched, map_bind, map_bind]; refine bind_congr fun ⟨⟨res?, _, _, _, _⟩, _, _⟩ => ?_
    rw [map_pure, map_pure]
    cases p.tag <;> (
      unfold AuthM5RecvTag.mapHst AuthM5RecvTag.finishPure finishAuthM5RecvOPK finishAuthM5RecvNoOPK
      dsimp only [eraseH]
      cases res? with
      | none => simp [eraseMkIdeal_idem]
      | some _ =>
        dsimp only; cases findHonestPrincipal P _ _ with
        | none => simp [eraseMkIdeal_idem]
        | some sp => cases hC : sp.2.corrupted <;> simp [hC, eraseMkIdeal_idem])
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    unfold monBSendTagPureStep; dsimp only; split
    · simp [eraseMkIdeal_idem]
    · rw [show ∀ sid, prepareAuthM5SendPure false false P sid u bundle m0 m1 (eraseMkM5 bSt.mst) =
          prepareAuthM5SendPure false false P sid u bundle m0 m1 bSt.mst from fun _ => rfl,
        map_bind, map_bind]; refine bind_congr fun p? => ?_
      cases p? with
      | none => simp [eraseMkIdeal_idem]
      | some p =>
        unfold finishMonBSendTagPure; dsimp only; rw [map_bind, map_bind]; refine bind_congr fun _ => ?_
        cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none => simp [eraseMkIdeal_idem]
        | some _ =>
          dsimp only; cases hId : p.isIdealSend <;> (
            simp only [Bool.false_eq_true, ↓reduceIte, map_bind, map_pure]
            repeat' (refine bind_congr fun _ => ?_)
            try rw [map_pure, map_pure]
            unfold PreparedAuthM5Send.finish finishAuthM5SendNoP
            cases p.peerPrincipal? <;> cases p.bundle.opkB? <;> simp [hId, eraseMkMonB, eraseMkM5, eraseMkIdeal_idem])
  | recvOPK k j ol msg | recvNoOPK k j ol msg =>
    dsimp only [monBSendTagPureStep]
    rw [authM5MonBStep_recv_eq_prep unifCutoff P _ _ (by simp [isAuthRecvQuery]),
      authM5MonBStep_recv_eq_prep unifCutoff P _ _ (by simp [isAuthRecvQuery])]; dsimp only
    first
    | (rw [prepareAuthM5RecvOPKPure_map_ideal false P eraseMkIdeal (fun _ _ _ _ _ _ => rfl) (fun _ => rfl)]
       cases prepareAuthM5RecvOPKPure false P k j ol msg bSt.mst with
       | none => simp [eraseMkIdeal_idem]
       | some p => exact hRecvErase p)
    | (rw [prepareAuthM5RecvNoOPKPure_map_ideal false P eraseMkIdeal (fun _ _ _ _ _ _ => rfl) (fun _ => rfl)]
       cases prepareAuthM5RecvNoOPKPure false P k j ol msg bSt.mst with
       | none => simp [eraseMkIdeal_idem]
       | some p => exact hRecvErase p)
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    unfold monBSendTagPureStep authM5MonBStep authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, map_bind, bind_assoc, pure_bind, map_pure]
    exact bind_congr fun _ => by simp [Prod.map, eraseMkIdeal_idem]

private theorem sim_prfHmac_ckPair (P : Primitives) (bit : Bool) (k : Bytes)
    {S : Setup} (p : PreparedAuthM5Send S) (c : List (Bytes × Bytes)) :
    (simulateQ (prfFullImpl P bit k)
      (if p.isIdealSend then do let ms ← prfHmacUnif sampleBytes32; let cn ← prfHmacUnif sampleBytes32; pure (ms, cn)
       else do let ms ← prfHmacPrimQ (.chainKdfSeed p.ck1_0); let cn ← prfHmacPrimQ (.chainKdfNext p.ck1_0); pure (ms, cn))).run c =
      (·, c) <$> (if p.isIdealSend then do let ms ← sampleBytes32; let cn ← sampleBytes32; pure (ms, cn)
       else pure (P.chainKdfSeed p.ck1_0, P.chainKdfNext p.ck1_0)) := by
  cases p.isIdealSend
  · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
    rw [sim_prfFull_primQ P bit k _ (simulateQ_primQ_chainKdfSeed_m5 P _), pure_bind,
      sim_prfFull_primQ P bit k _ (simulateQ_primQ_chainKdfNext_m5 P _), pure_bind]
    simp only [simulateQ_pure, StateT.run_pure, map_pure]
  · simp only [↓reduceIte, simulateQ_bind, StateT.run_bind, sim_prfFull_unif, bind_map_left,
      map_bind, simulateQ_pure, StateT.run_pure, map_pure]

private def SendTagRel {S : Setup} (bit : Bool) (P : Primitives) (sIdx : Nat)
    (a : AuthM5MonBState S × List (Bytes × Bytes)) (b : AuthM5MonBState S) : Prop :=
  a.1 = cacheAuthAdvKeysMonB P b ∧ ValidAuthM5 S P b.mst ∧
  (bit = false → b.sendCount ≤ sIdx → a.2 = [])

/-- Unified single-step simulation of `prfHmacSendTagStep` for both `bit = true` (real HMAC) and
    `bit = false` (lazy RF), matching `monBSendTagPureStep` for the corresponding cutoff/key. -/
private theorem cpl_prfHmacSendTagStep_gen (bit : Bool) (S : Setup) (P : Primitives) (sIdx : Nat)
    (k : Bytes) (q : AuthQuery S) (a : AuthM5MonBState S × List (Bytes × Bytes))
    (bSt : AuthM5MonBState S) (hRel : SendTagRel bit P sIdx a bSt)
    (FL : AuthResponse × (AuthM5MonBState S × List (Bytes × Bytes)) → ProbComp Bool)
    (FR : AuthResponse × AuthM5MonBState S → ProbComp Bool)
    (hF : ∀ r x y, SendTagRel bit P sIdx x y → FL (r, x) = FR (r, y)) :
    ((simulateQ (prfFullImpl P bit k) (prfHmacSendTagStep S sIdx q a.1)).run a.2 >>= fun z =>
        FL (z.1.1, (z.1.2, z.2))) =
      (monBSendTagPureStep S P (if bit then sIdx else sIdx + 1)
          (if bit then some (sIdx, k) else none) q bSt >>= FR) := by
  rcases a with ⟨aSt, c⟩; rcases hRel with ⟨rfl, hV, hEmpty⟩
  let fAdv : AuthHybridState S → AuthHybridState S := fun h =>
    { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
  have hRecv : ∀ (prepPrim : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)))
      (prepPure : Option (PreparedAuthM5Recv S)),
      simulateQ (primBaseImpl P) prepPrim = pure (prepPure.map fun p => { p with hstDec := fAdv p.hstDec, tag := p.tag.mapHst fAdv }) →
      (∀ p, prepPure = some p → PreparedAuthM5RecvSpec P bSt.mst p ∧
        (p.isUncorruptedHonestSender = match findHonestPrincipal P p.hstDec.base.principals p.msg.hdr.ikAPk with
          | some (_, sEntry) => !sEntry.corrupted | none => false) ∧
        ValidAuthM5 S P { hyb := p.hstDec }) →
      ((simulateQ (prfFullImpl P bit k) (do
          match ← embedPrim prepPrim with
          | none => pure (.noneResp, { cacheAuthAdvKeysMonB P bSt with recvCount := bSt.recvCount + 1 })
          | some p =>
            let (schedRes, nonB2', fB) ← embedPrim (evalAuthM5MonBRecvSchedulePrim (cacheAuthAdvKeysMonB P bSt) p)
            let (resp, mst') ← embedPrim (p.tag.finishPrim false schedRes)
            pure (resp, { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
                          nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB }))).run c >>=
        fun z => FL (z.1.1, (z.1.2, z.2))) =
      ((match prepPure with
        | none => pure (.noneResp, { bSt with recvCount := bSt.recvCount + 1 })
        | some p =>
          evalAuthM5MonBRecvSchedule P { bSt with mst := { bSt.mst with hyb := p.hstDec } }
            p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun (schedRes, nonB2', fB) =>
          let (resp, mst') := p.tag.finishPure false P schedRes
          pure (resp, { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
                        nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })) >>= FR) := fun prepPrim prepPure hSim hInfo => by
    rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim, hSim, map_pure, pure_bind]
    cases hP : prepPure with
    | none => simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]; exact hF _ _ _ ⟨rfl, hV, hEmpty⟩
    | some p =>
      obtain ⟨hSpec, hHon, hVP⟩ := hInfo p hP
      let pC : PreparedAuthM5Recv S := { p with hstDec := fAdv p.hstDec, tag := p.tag.mapHst fAdv }
      have hTagHst : pC.hstDec = pC.tag.hstDec := by dsimp only [pC]; rw [hSpec.hst]; cases p.tag <;> rfl
      have hSpecC : PreparedAuthM5RecvSpec P { (cacheAuthAdvKeysMonB P bSt).mst with hyb := pC.hstDec } pC :=
        { base := congrArg (fun h => h.base) hTagHst.symm, ideal := congrArg (fun h => h.idealSessions) hTagHst.symm,
          hst := hTagHst, matched := by dsimp only [pC, fAdv]; rw [hSpec.matched, ← hSpec.ideal, ← hSpec.hst],
          sameEph := hSpec.sameEph, dhR := hSpec.dhR, ad := hSpec.ad }
      have hLen := authM5RecvTag_mapHst_lengths_m5 fAdv (fun _ => ⟨rfl, rfl, rfl⟩) p.tag hSpec.base hV
      dsimp only [Option.map_some]
      rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim,
        simulateQ_evalAuthM5MonBRecvSchedulePrim P (cacheAuthAdvKeysMonB P bSt) pC hSpecC hHon,
        bind_map_left, bind_assoc, bind_assoc]
      refine bind_congr fun ⟨sr, nb, fB⟩ => ?_
      rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim,
        simulateQ_authM5RecvTag_finishPrim false P _ sr hLen.1 hLen.2.1 hLen.2.2,
        authM5RecvTag_finishPure_cache, map_pure, pure_bind, simulateQ_pure, StateT.run_pure, pure_bind]
      exact hF _ _ _ ⟨rfl, authM5RecvTag_finishPure_preserves_valid false P p.tag sr (hSpec.hst ▸ hVP), hEmpty⟩
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    unfold prfHmacSendTagStep monBSendTagPureStep; dsimp only
    split
    · simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact hF _ _ _ ⟨rfl, hV, fun hB hLe => hEmpty hB (by dsimp only at hLe; omega)⟩
    · rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim,
        simulateQ_prepareAuthM5SendPrim false false S P _ u bundle m0 m1 (cacheAuthAdvKeysM5 P bSt.mst)
          ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
          (validAdvKeysPow8_cacheAuthAdvKeysM5 P bSt.mst),
        prepareAuthM5SendPure_cache, bind_map_left, bind_assoc, bind_assoc]
      refine bind_congr_of_support _ _ _ fun p? hp? => ?_
      cases p? with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact hF _ _ _ ⟨rfl, hV, fun hB hLe => hEmpty hB (by dsimp only at hLe; omega)⟩
      | some p =>
        obtain ⟨hSid, hFresh⟩ := prepareAuthM5SendPure_notUsed false false P _ u bundle m0 m1 bSt.mst hp?
        have hIsP : IsSendSessionId S p.sid := by rw [hSid]; trivial
        unfold finishSendTagChal finishMonBSendTagPure; dsimp only
        rw [simulateQ_bind, StateT.run_bind, sim_prfHmac_ckPair, bind_map_left, bind_assoc, bind_assoc]
        refine bind_congr fun ⟨mkSeed, ck1_1⟩ => ?_
        rw [simulateQ_bind, StateT.run_bind,
          sim_prfFull_primQ P bit k _ (simulateQ_primQ_spqrInitSend_m5 P _ _), pure_bind]
        cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none =>
          simp only [simulateQ_pure, StateT.run_pure, pure_bind]
          exact hF _ _ _ ⟨rfl, hV.withCaches _ _ _ _, fun hB hLe => hEmpty hB (by dsimp only at hLe; omega)⟩
        | some sp =>
          rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
          have hFin : ∀ mk aeadCt c', (bit = false → bSt.sendCount + 1 ≤ sIdx → c' = []) →
              let rL := p.finish mkSeed ck1_1 spqrSalt? pqRatchetMsg mk (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) aeadCt (cacheAuthAdvKeysM5 P bSt.mst)
              let rR := p.finish mkSeed ck1_1 spqrSalt? pqRatchetMsg mk (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg) aeadCt bSt.mst
              FL (rL.1, ({ bSt with
                mst := rL.2, sendCount := bSt.sendCount + 1,
                nonB2RootKeys := if p.isIdealSend then bSt.nonB2RootKeys else p.drKey.rootKey :: bSt.nonB2RootKeys }, c')) =
              FR (rR.1, { bSt with
                mst := rR.2, sendCount := bSt.sendCount + 1,
                nonB2RootKeys := if p.isIdealSend then bSt.nonB2RootKeys else p.drKey.rootKey :: bSt.nonB2RootKeys }) := fun mk aeadCt c' hc' => by
            rw [finishAuthM5SendNoP_cache P p mkSeed ck1_1 spqrSalt? pqRatchetMsg mk _ aeadCt bSt.mst]
            exact hF _ _ _ ⟨rfl, by unfold PreparedAuthM5Send.finish; rw [finishAuthM5SendNoP_eq P]; exact hV.finishSend p.sid hIsP (hSid ▸ hFresh) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, hc'⟩
          cases hId : p.isIdealSend
          · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind]
            rw [sim_prfFull_primQ P bit k _ (simulateQ_primQ_deriveMsgKeys_m5 P _ _), pure_bind,
              sim_prfFull_primQ P bit k _ (simulateQ_primQ_aeadEnc_m5 P _ _ _), pure_bind]
            simpa only [simulateQ_pure, StateT.run_pure, pure_bind, PreparedAuthM5Send.finish, hId, Bool.false_eq_true, ↓reduceIte] using
              hFin _ _ c (fun hB hLe => hEmpty hB (by omega))
          · simp only [↓reduceIte, simulateQ_bind, StateT.run_bind, sim_prfFull_unif, bind_map_left, bind_assoc]
            refine bind_congr fun mk => ?_
            rw [sim_prfFull_primQ P bit k _ (simulateQ_primQ_aeadEnc_m5 P _ _ _), pure_bind]
            by_cases hLt : bSt.sendCount < sIdx
            · have hLtB : bSt.sendCount < (if bit then sIdx else sIdx + 1) := by cases bit <;> simp <;> omega
              simp only [hLt, hLtB, ↓reduceIte, simulateQ_bind, StateT.run_bind, sim_prfFull_unif,
                bind_map_left, bind_assoc, simulateQ_pure, StateT.run_pure, pure_bind]
              exact bind_congr fun _ => by simpa only [PreparedAuthM5Send.finish, hId, ↓reduceIte] using hFin mk _ c (fun hB hLe => hEmpty hB (by omega))
            · simp only [hLt, ↓reduceIte]; cases hEq : (bSt.sendCount == sIdx)
              · have hNe : bSt.sendCount ≠ sIdx := beq_eq_false_iff_ne.mp hEq
                cases bit
                · have hNLtB : ¬ (bSt.sendCount < sIdx + 1) := by omega
                  simp only [hNLtB, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
                  simpa only [PreparedAuthM5Send.finish, hId, ↓reduceIte] using hFin mk _ c (fun hB hLe => hEmpty hB (by omega))
                · simp only [hLt, hEq, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
                  simpa only [PreparedAuthM5Send.finish, hId, ↓reduceIte] using hFin mk _ c (fun hB => by cases hB)
              · have hEqN := beq_iff_eq.mp hEq; cases bit
                · have hLtS : bSt.sendCount < sIdx + 1 := by omega
                  have hcNil : c = [] := hEmpty rfl (by omega); subst hcNil
                  simp only [Bool.false_eq_true, hLtS, ↓reduceIte, simulateQ_bind, StateT.run_bind,
                    sim_prfHmac_evalQ_false, List.find?_nil, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
                  exact bind_congr fun _ => by simpa only [PreparedAuthM5Send.finish, hId, ↓reduceIte] using hFin mk _ _ (fun _ hLe => absurd hLe (by omega))
                · simp only [hLt, hEq, ↓reduceIte, simulateQ_bind, StateT.run_bind,
                    sim_prfHmac_evalQ_true, pure_bind, simulateQ_pure, StateT.run_pure]
                  simpa only [PreparedAuthM5Send.finish, hId, ↓reduceIte] using hFin mk _ c (fun hB => by cases hB)
  | recvOPK kId j ol msg | recvNoOPK kId j ol msg =>
    dsimp only [prfHmacSendTagStep, monBSendTagPureStep]
    rw [authM5MonBStep_recv_eq_prep _ P _ bSt (by simp [isAuthRecvQuery])]; dsimp only
    refine hRecv _ _ (by
      first
      | rw [simulateQ_prepareAuthM5RecvOPKPrim false S P kId j ol msg (cacheAuthAdvKeysM5 P bSt.mst)
          ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
          (validAdvKeysPow8_cacheAuthAdvKeysM5 P bSt.mst), prepareAuthM5RecvOPKPure_cache]
      | rw [simulateQ_prepareAuthM5RecvNoOPKPrim false S P kId j ol msg (cacheAuthAdvKeysM5 P bSt.mst)
          ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
          (validAdvKeysPow8_cacheAuthAdvKeysM5 P bSt.mst), prepareAuthM5RecvNoOPKPure_cache]) fun p hP => by
      first
      | exact let hF := prepareAuthM5RecvOPKPure_fields_m5 false P kId j ol msg bSt.mst hP
          ⟨prepareAuthM5RecvOPKPure_spec false P kId j ol msg bSt.mst hP,
           hF.hstBase.symm ▸ hF.uncEq, (prepareAuthM5RecvOPKPure_valid false P kId j ol msg bSt.mst hV hP).2⟩
      | exact let hF := prepareAuthM5RecvNoOPKPure_fields_m5 false P kId j ol msg bSt.mst hP
          ⟨prepareAuthM5RecvNoOPKPure_spec false P kId j ol msg bSt.mst hP,
           hF.hstBase.symm ▸ hF.uncEq, (prepareAuthM5RecvNoOPKPure_valid false P kId j ol msg bSt.mst hV hP).2⟩
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    unfold prfHmacSendTagStep monBSendTagPureStep authM5MonBStep; dsimp only
    rw [simulateQ_bind, StateT.run_bind, sim_prfFull_embedPrim,
      simulateQ_stepAuthM5OtherPrim false P .g4_fn _ bSt.mst ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩,
      bind_map_left, bind_map_left, bind_assoc, bind_assoc]
    refine bind_congr_of_support _ _ _ fun x hx => ?_
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact hF _ _ _ ⟨rfl, authM5Step_other_preserves_valid .g4_fn false P _ bSt.mst
      ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hV x hx, hEmpty⟩

private theorem prfHmacSendTagArm_sim_pure (bit : Bool) (S : Setup) (P : Primitives) (sIdx : Nat)
    (k : Bytes) (A : AuthAdversary S) :
    ((simulateQ (prfFullImpl P bit k) (prfHmacSendTagArm S sIdx A)).run [] >>= fun z => pure z.1) =
      (($ᵗ Bool) >>= fun secb =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
          (fun q => StateT.mk (monBSendTagPureStep S P (if bit then sIdx else sIdx + 1)
            (if bit then some (sIdx, k) else none) q))) A.run).run
            (AuthM5MonBState.empty S secb) >>= fun x => pure x.2.forgedBNoHit) := by
  unfold prfHmacSendTagArm
  rw [simulateQ_bind, StateT.run_bind, sim_prfFull_unif, bind_map_left, bind_assoc]
  refine bind_congr fun secb => ?_
  rw [simulateQ_bind, StateT.run_bind, prfFullImpl,
    simulateQ_runWithChalStepM5 P (prfEvalImpl P bit k) (prfHmacSendTagStep S sIdx) A.run
      (AuthM5MonBState.empty S secb) []]
  simp only [bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
  exact simulateQ_rel_obs_m5 (SendTagRel bit P sIdx)
    (fun gq => StateT.mk fun (s, cs) => do
      let ((r, s'), cs') ← (simulateQ (prfFullImpl P bit k) (prfHmacSendTagStep S sIdx gq s)).run cs
      pure (r, (s', cs')))
    (fun q => StateT.mk (monBSendTagPureStep S P (if bit then sIdx else sIdx + 1)
      (if bit then some (sIdx, k) else none) q))
    (fun gq a b hRel f1 f2 hF => by
      simp only [StateT.run_mk, bind_assoc, pure_bind]
      exact cpl_prfHmacSendTagStep_gen bit S P sIdx k gq a b hRel f1 f2 hF)
    A.run (AuthM5MonBState.empty S secb, []) (AuthM5MonBState.empty S secb)
    ⟨rfl, validAuthM5_empty S P secb, fun _ _ => rfl⟩
    (fun x => pure x.2.1.forgedBNoHit) (fun x => pure x.2.forgedBNoHit)
    (fun _ _ _ hRel => by rw [hRel.1])

private theorem finishMonBSendTagPure_at_eq_resample {S : Setup} (P : Primitives)
    (hWF : WellFormedPrimitivesδ P) (sIdx : Nat) (p : PreparedAuthM5Send S)
    (bSt : AuthM5MonBState S) (cont : AuthResponse × AuthM5MonBState S → ProbComp Bool)
    (hEq : bSt.sendCount = sIdx) :
    𝒟[sampleBytes32 >>= fun k =>
        (Prod.map id eraseMkMonB <$> finishMonBSendTagPure P sIdx (some (sIdx, k)) p bSt) >>= cont] =
    𝒟[(Prod.map id eraseMkMonB <$> finishMonBSendTagPure P sIdx none p bSt) >>= cont] := by
  have hNLt : ¬ (bSt.sendCount < sIdx) := by omega
  have hBeq : (bSt.sendCount == sIdx) = true := beq_iff_eq.mpr hEq
  unfold finishMonBSendTagPure
  simp only [bind_map_left, bind_assoc]
  rw [OracleComp.evalDist_bind_bind_swap sampleBytes32]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ⟨mkSeed, ck1_1⟩ _ => ?_
  cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none => exact OracleComp.evalDist_bind_const sampleBytes32 _
  | some sp =>
    rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
    cases hId : p.isIdealSend
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact OracleComp.evalDist_bind_const sampleBytes32 _
    · simp only [↓reduceIte, hNLt, hBeq, pure_bind, bind_assoc]
      let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
      let H : MessageKeys → ProbComp Bool := fun mk =>
        let r := p.finish mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad p.msgPlain) bSt.mst
        cont (Prod.map id eraseMkMonB (r.1, { bSt with mst := r.2, sendCount := bSt.sendCount + 1 }))
      have hL : (sampleBytes32 >>= fun k => sampleMessageKeys80 >>= fun mk =>
          let ct0 := P.aeadEnc mk ad p.msgPlain
          let aeadCt := etmBody ct0 ++ (hmacSha256Ref P k (aeadMacInput ad (etmBody ct0))).take 8
          let r := p.finish mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt bSt.mst
          cont (Prod.map id eraseMkMonB (r.1, { bSt with mst := r.2, sendCount := bSt.sendCount + 1 }))) =
          (sampleBytes32 >>= fun k => sampleMessageKeys80 >>= fun mk => H { mk with macKey := k }) := by
        refine bind_congr fun k => bind_congr fun mk => ?_
        dsimp only [H]
        rw [← enc_eq P hWF mk k ad p.msgPlain]
        congr 1; apply Prod.ext
        · unfold PreparedAuthM5Send.finish finishAuthM5SendNoP; cases p.peerPrincipal?.isSome <;> rfl
        · unfold PreparedAuthM5Send.finish finishAuthM5SendNoP eraseMkMonB eraseMkM5 eraseMkIdeal
          cases p.peerPrincipal?.isSome <;> simp [hId]
      rw [hL]; exact resample_macKey H

/-- Real HMAC branch of `prfHmacSendTagArm` equals `runAuthM5MonB sIdx`. -/
theorem evalDist_prfHmacSendTagArm_real (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx : Nat) (A : AuthAdversary S) :
    𝒟[prfHmacSendTagExp true S P sIdx A] = 𝒟[runAuthM5MonB sIdx S P A] := by
  have hWF := hP.toWellFormedPrimitivesδ
  unfold prfHmacSendTagExp runAuthM5MonB
  conv_lhs => arg 1; arg 2; ext k; rw [prfHmacSendTagArm_sim_pure true S P sIdx k A]
  simp only [↓reduceIte]
  rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 ($ᵗ Bool)]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  have hWrap : ∀ (kAt? : Option (Nat × Bytes)),
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
          (fun q => StateT.mk (monBSendTagPureStep S P sIdx kAt? q))) A.run).run
            (AuthM5MonBState.empty S secb) >>= fun x => pure x.2.forgedBNoHit) =
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
          (fun q => StateT.mk fun s => Prod.map id eraseMkMonB <$> monBSendTagPureStep S P sIdx kAt? q s)) A.run).run
            (eraseMkMonB (AuthM5MonBState.empty S secb)) >>= fun x => pure x.2.forgedBNoHit) := fun kAt? =>
    (simulateQ_proj_inv_obs_m5 (proj := eraseMkMonB) (Inv := fun _ => True)
      (impl1 := fun q => StateT.mk (monBSendTagPureStep S P sIdx kAt? q))
      (impl2 := fun q => StateT.mk fun s => Prod.map id eraseMkMonB <$> monBSendTagPureStep S P sIdx kAt? q s)
      (fun gq st _ => ⟨by simp only [StateT.run_mk]; exact monBSendTagPureStep_eraseMk S P sIdx kAt? gq st,
        fun _ _ => trivial⟩)
      A.run (AuthM5MonBState.empty S secb) trivial
      (fun x => pure x.2.forgedBNoHit) (fun x => pure x.2.forgedBNoHit) (fun _ _ => rfl)).symm
  have hSendCntMap : ∀ (kAt? : Option (Nat × Bytes)) (gq : AuthQuery S) (st : AuthM5MonBState S),
      ∀ x ∈ support (Prod.map id eraseMkMonB <$> monBSendTagPureStep S P sIdx kAt? gq st),
        x.2.sendCount = if isAuthSendQuery (.inr gq) then st.sendCount + 1 else st.sendCount :=
    fun kAt? gq st x hx => by
      rw [support_map] at hx; rcases hx with ⟨y, hy, rfl⟩
      exact (monBSendTagPureStep_support_spec S P sIdx kAt? gq st y hy).2
  conv_lhs => arg 1; arg 2; ext k; rw [hWrap (some (sIdx, k))]
  have hMonBEq : pqxdhAuthM5MonBImpl sIdx S P = fun q => StateT.mk (monBSendTagPureStep S P sIdx none q) := by
    funext q; apply StateT.ext; intro s; exact (monBSendTagPureStep_none_eq sIdx S P q s).symm
  rw [hMonBEq, hWrap none]
  refine evalDist_defer_once_sendCount_m5 sampleBytes32 (fun st : AuthM5MonBState S => st.sendCount) sIdx
    (fun k q => StateT.mk fun s => Prod.map id eraseMkMonB <$> monBSendTagPureStep S P sIdx (some (sIdx, k)) q s)
    (fun q => StateT.mk fun s => Prod.map id eraseMkMonB <$> monBSendTagPureStep S P sIdx none q s)
    (fun k q s => hSendCntMap (some (sIdx, k)) q s) (hSendCntMap none)
    (fun k q s hNe => by
      simp only [StateT.run_mk]; congr 1
      cases q with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        have hBeq := beq_false_of_ne (hNe trivial)
        unfold monBSendTagPureStep; dsimp only; split; · rfl
        refine bind_congr fun p? => ?_
        cases p? with
        | none => rfl
        | some p =>
          unfold finishMonBSendTagPure; dsimp only; refine bind_congr fun _ => ?_
          cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
          | none => rfl
          | some _ =>
            dsimp only; cases p.isIdealSend; · rfl
            simp only [↓reduceIte]; refine bind_congr fun _ => ?_
            by_cases hLt : s.sendCount < sIdx <;> simp only [hLt, hBeq, Bool.false_eq_true, ↓reduceIte]
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
      | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl)
    (fun q s hSend hEq cont => by
      cases q with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        simp only [StateT.run_mk]; unfold monBSendTagPureStep; dsimp only; split
        · simp only [map_pure]; exact OracleComp.evalDist_bind_const sampleBytes32 _
        · simp only [map_bind, bind_assoc]
          rw [OracleComp.evalDist_bind_bind_swap sampleBytes32]
          refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun p? _ => ?_
          cases p? with
          | none => exact OracleComp.evalDist_bind_const sampleBytes32 _
          | some p => exact finishMonBSendTagPure_at_eq_resample P hWF sIdx p s cont hEq
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
      | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
        exact False.elim hSend)
    A.run (eraseMkMonB (AuthM5MonBState.empty S secb)) rfl (fun x => pure x.2.forgedBNoHit)

/-- Ideal lazy-RF branch of `prfHmacSendTagArm` equals `runAuthM5MonB (sIdx + 1)`. -/
theorem evalDist_prfHmacSendTagArm_ideal (S : Setup) (P : Primitives) (sIdx : Nat)
    (A : AuthAdversary S) :
    𝒟[prfHmacSendTagExp false S P sIdx A] = 𝒟[runAuthM5MonB (sIdx + 1) S P A] := by
  unfold prfHmacSendTagExp runAuthM5MonB
  conv_lhs => arg 1; arg 2; ext k; rw [prfHmacSendTagArm_sim_pure false S P sIdx k A]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hMonBEq : pqxdhAuthM5MonBImpl (sIdx + 1) S P =
      fun q => StateT.mk (monBSendTagPureStep S P (sIdx + 1) none q) := by
    funext q; apply StateT.ext; intro s; exact (monBSendTagPureStep_none_eq (sIdx + 1) S P q s).symm
  rw [hMonBEq]
  exact OracleComp.evalDist_bind_const sampleBytes32 _

/-- **Telescoping identity (`runAuthM5MonB 0 → runAuthM5MonB S.N_send_tot`):**
    The difference in `forgedBNoHit` probability between real ideal-send AEAD tags (`unifCutoff = 0`)
    and uniform ideal-send AEAD tags (`unifCutoff = S.N_send_tot`, `G4_unifSend`) equals the exact
    sum over `sIdx < S.N_send_tot` of the `PrfHmac` distinguisher gaps of `prfHmacSendTagArm`. -/
theorem authM5_monB_to_unifSend_eq (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : AuthAdversary S) :
    (𝒟[runAuthM5MonB 0 S P A] {true}).toReal -
      (𝒟[runAuthM5MonB S.N_send_tot S P A] {true}).toReal =
    ∑ sIdx ∈ Finset.range S.N_send_tot,
      ((𝒟[prfHmacSendTagExp true S P sIdx A] {true}).toReal -
       (𝒟[prfHmacSendTagExp false S P sIdx A] {true}).toReal) := by
  have hTerm : ∀ sIdx,
      (𝒟[prfHmacSendTagExp true S P sIdx A] {true}).toReal -
        (𝒟[prfHmacSendTagExp false S P sIdx A] {true}).toReal =
      (𝒟[runAuthM5MonB sIdx S P A] {true}).toReal -
        (𝒟[runAuthM5MonB (sIdx + 1) S P A] {true}).toReal := fun sIdx => by
    rw [evalDist_prfHmacSendTagArm_real S P hP sIdx A, evalDist_prfHmacSendTagArm_ideal S P sIdx A]
  simp_rw [hTerm]
  exact (sum_range_sub_eq_first_sub_last S.N_send_tot (fun i => (𝒟[runAuthM5MonB i S P A] {true}).toReal)).symm

end Proofs.SignalPqxdh.Security

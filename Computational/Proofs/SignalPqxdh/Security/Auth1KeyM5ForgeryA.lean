/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Mon -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5CkSend -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacD -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHA2Base -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthMuBounded -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacA
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHB
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHC
import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHD
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5: Branch-A Multi-User AEAD INT-CTXT Reduction (`runAuthM5MonA`)

Reduces the Branch-A forgery monitor `runAuthM5MonA` (`Auth1KeyM5Mon.lean`) to the multi-user
AEAD INT-CTXT game `AeadMuIntCtxt`, proves query bounds (`q_enc = S.N_send_tot`,
`q_dec = S.N_recv_tot`, `q_prim = b.q_total * (S.N_dh * 26 + 18)`) and semantic MAC-input
discipline (`MacInputDisciplined'`), and telescopes through `prfW` (`AuthPrfHmacHB`/`HC`) up to
the all-random last hybrid `gProb P false (· ≤ S.N_sess_tot - 1) unifTag`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh hiding primQ embedUnif embedPrim

namespace Proofs.SignalPqxdh.Security

/-! ## Section 1: `AuthM5MuAState` and `aeadMuIntReductionAuthM5_A` -/

/-- Placeholder `MessageKeys` stored in `IdealAuthSession.deriveMessageKeys` inside
    `aeadMuIntReductionAuthM5_A` (never read because Case A1/A2 forgeries query `tryForgeMuQ`). -/
@[expose] def dummyMsgKeysA : MessageKeys := ⟨[], [], []⟩

/-- Simulator state for `aeadMuIntReductionAuthM5_A`. -/
structure AuthM5MuAState (S : Setup) where
  mst      : AuthM5State S
  sendKeys : List (SessionId S × Nat) := []
  saltKeys : List ((SessionId S × List.Vector UInt8 32) × Nat) := []
  nextKey  : Nat := 0

@[expose] def AuthM5MuAState.empty (S : Setup) (secb : Bool) : AuthM5MuAState S :=
  { mst := AuthM5State.empty S secb }

/-- Non-ideal send completion in `PrimBaseSpec` (uses ≤ 5 primitive queries). -/
@[expose] def finishNonIdealSendPrim {S : Setup} (p : PreparedAuthM5Send S) (mst : AuthM5State S) :
    OracleComp PrimBaseSpec (AuthResponse × AuthM5State S) := do
  let mstPersisted : AuthM5State S :=
    { mst with
      hyb := { mst.hyb with
        base := { mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
  let mkSeed ← primQ (.chainKdfSeed p.ck1_0)
  let ck1_1 ← primQ (.chainKdfNext p.ck1_0)
  match ← primQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) with
  | none => return (.noneResp, mstPersisted)
  | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
    let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
    let mk ← primQ (.deriveMsgKeys mkSeed spqrSalt?)
    let aeadCt ← primQ (.aeadEnc mk ad p.msgPlain)
    return finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
      p.isFreshPeer false p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
      p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
      mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
      p.roCache' p.rootRoCache' mst

private theorem primBounded_finishNonIdealSendPrim {S : Setup} (p : PreparedAuthM5Send S)
    (mst : AuthM5State S) :
    PrimBounded (finishNonIdealSendPrim p mst) 5 := by
  unfold finishNonIdealSendPrim
  refine primBounded_bind_le 4 (primBounded_primQ _) (fun _ =>
    primBounded_bind_le 3 (primBounded_primQ _) (fun _ =>
      primBounded_bind_le 2 (primBounded_primQ _) (fun sp? => ?_) (by omega)) (by omega)) (by omega)
  cases sp? with
  | none => exact primBounded_pure'
  | some _ => exact primBounded_bind_le 1 (primBounded_primQ _) (fun _ => primBounded_bind_le 0 (primBounded_primQ _) fun _ => primBounded_pure') (by omega)

theorem simulateQ_finishNonIdealSendPrim {S : Setup} (P : Primitives)
    (p : PreparedAuthM5Send S) (mst : AuthM5State S) :
    simulateQ (primBaseImpl P) (finishNonIdealSendPrim p mst) =
      let mstPersisted : AuthM5State S :=
        { mst with
          hyb := { mst.hyb with
            base := { mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
      let mkSeed := P.chainKdfSeed p.ck1_0
      let ck1_1 := P.chainKdfNext p.ck1_0
      match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => pure (.noneResp, mstPersisted)
      | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
        let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        let aeadCt := P.aeadEnc mk ad p.msgPlain
        pure (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
          p.isFreshPeer false p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
          p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
          mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt p.msgPlain
          p.roCache' p.rootRoCache' mst) := by
  unfold finishNonIdealSendPrim
  rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
    simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind,
    simulateQ_bind, simulateQ_primQ_spqrInitSend_m5, pure_bind]
  cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
  | none => exact simulateQ_pure _ _
  | some _ =>
    dsimp only; rw [simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_aeadEnc_m5, pure_bind]; exact simulateQ_pure _ _

/-- Corrupted-sender receive tail in `PrimBaseSpec` (uses ≤ 5 primitive queries). -/
@[expose] def evalCorruptedTailMuPrim {S : Setup} (drKey : DRKey) (rk1 ck1_0 : Bytes)
    (p : PreparedAuthM5Recv S) :
    OracleComp PrimBaseSpec (Option (DRKey × Bytes × Bytes × Bytes)) :=
  primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun (sp? : Option (Bytes × Option Bytes)) =>
  match sp? with
  | none => pure none
  | some (_pqrStB, spqrSalt?) =>
    primQ (.chainKdfSeed ck1_0) >>= fun (mkSeed : Bytes) =>
    primQ (.chainKdfNext ck1_0) >>= fun (ck1_1 : Bytes) =>
    primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun (mk : MessageKeys) =>
    primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun (dec? : Option Bytes) =>
    match dec? with
    | none => pure none
    | some pt => pure (some (drKey, rk1, ck1_1, pt))

theorem primBounded_evalCorruptedTailMuPrim {S : Setup} (drKey : DRKey) (rk1 ck1_0 : Bytes)
    (p : PreparedAuthM5Recv S) :
    PrimBounded (evalCorruptedTailMuPrim drKey rk1 ck1_0 p) 5 := by
  unfold evalCorruptedTailMuPrim
  refine primBounded_bind_le 4 (primBounded_primQ _) (fun sp? => ?_) (by omega)
  cases sp? with
  | none => exact primBounded_pure'
  | some _ =>
    exact primBounded_bind_le 3 (primBounded_primQ _) (fun _ =>
      primBounded_bind_le 2 (primBounded_primQ _) (fun _ =>
        primBounded_bind_le 1 (primBounded_primQ _) (fun _ =>
          primBounded_bind_le 0 (primBounded_primQ _) (fun d? => by cases d? <;> exact primBounded_pure') (by omega))
        (by omega)) (by omega)) (by omega)

theorem simulateQ_evalCorruptedTailMuPrim {S : Setup} (P : Primitives)
    (drKey : DRKey) (rk1 ck1_0 : Bytes) (p : PreparedAuthM5Recv S) :
    simulateQ (primBaseImpl P) (evalCorruptedTailMuPrim drKey rk1 ck1_0 p) =
      pure (match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none => none
        | some (_pqrStB, spqrSalt?) =>
          match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt with
          | none => none
          | some pt => some (drKey, rk1, P.chainKdfNext ck1_0, pt)) := by
  unfold evalCorruptedTailMuPrim
  rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
  cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
  | none => exact simulateQ_pure _ _
  | some _ =>
    dsimp only; rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_aeadDec_m5, pure_bind]
    cases P.aeadDec _ _ _ <;> exact simulateQ_pure _ _

/-- Receive schedule for `aeadMuIntReductionAuthM5_A` (≤ 0 enc, ≤ 1 forge, ≤ 5 prim queries). -/
@[expose] def evalAuthM5MonARecvScheduleMuPrim {S : Setup} (muSt : AuthM5MuAState S)
    (p : PreparedAuthM5Recv S) :
    OracleComp AeadMuIntSimSpec
      (AuthM5RecvScheduleRes S × List ((SessionId S × List.Vector UInt8 32) × Nat) × Nat) :=
  let mst := { muSt.mst with hyb := p.hstDec }
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      primMuQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
      match sp? with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          muSt.saltKeys, muSt.nextKey)
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? then
          if p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
            pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
                st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
              muSt.saltKeys, muSt.nextKey)
          else
            match muSt.sendKeys.lookup s.sid with
            | some idx =>
              tryForgeMuQ idx p.ad p.msg.aeadCt >>= fun _ =>
              pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
                muSt.saltKeys, muSt.nextKey)
            | none =>
              pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
                muSt.saltKeys, muSt.nextKey)
        else
          let effSalt := effectiveHkdfSaltBytes spqrSalt?
          match muSt.saltKeys.lookup (s.sid, effSalt) with
          | some idx =>
            tryForgeMuQ idx p.ad p.msg.aeadCt >>= fun _ =>
            pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
              muSt.saltKeys, muSt.nextKey)
          | none =>
            let idx := muSt.nextKey
            tryForgeMuQ idx p.ad p.msg.aeadCt >>= fun _ =>
            pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
              ((s.sid, effSalt), idx) :: muSt.saltKeys, idx + 1)
    else
      unifMu (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun (_, irc') =>
      pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
        muSt.saltKeys, muSt.nextKey)
  | none =>
    unifMu (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets) >>= fun (drKey, roCache') =>
    unifMu (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
        muSt.saltKeys, muSt.nextKey)
    else
      embedPrimMu (evalCorruptedTailMuPrim drKey rk1 ck1_0 p) >>= fun opt =>
      pure ((opt, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
        muSt.saltKeys, muSt.nextKey)

/-- Single-query step of `aeadMuIntReductionAuthM5_A`. -/
@[expose] def stepAuthM5MuAPrim (S : Setup) (q : AuthQuery S) (muSt : AuthM5MuAState S) :
    OracleComp AeadMuIntSimSpec (AuthResponse × AuthM5MuAState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, muSt)
    else
      embedPrimMu (prepareAuthM5SendPrim false false S (.sendOPK u i) u bundle m0 m1 muSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, muSt)
      | some p =>
        if p.isIdealSend then
          let mstPersisted : AuthM5State S :=
            { muSt.mst with
              hyb := { muSt.mst.hyb with
                base := { muSt.mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
          unifMu sampleBytes32 >>= fun mkSeed =>
          unifMu sampleBytes32 >>= fun ck1_1 =>
          primMuQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
          match sp? with
          | none => pure (.noneResp, { muSt with mst := mstPersisted })
          | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
            let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
            let idx := muSt.nextKey
            encOnceMuQ idx ad p.msgPlain >>= fun ct? =>
            match ct? with
            | none => pure (.noneResp, { muSt with mst := mstPersisted })
            | some aeadCt =>
              let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
                p.isFreshPeer true p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
                p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
                mkSeed ck1_1 spqrSalt? pqRatchetMsg dummyMsgKeysA ad aeadCt p.msgPlain
                p.roCache' p.rootRoCache' muSt.mst
              pure (r.1, {
                mst := r.2, sendKeys := (p.sid, idx) :: muSt.sendKeys,
                saltKeys := muSt.saltKeys, nextKey := idx + 1 })
        else
          embedPrimMu (finishNonIdealSendPrim p muSt.mst) >>= fun (resp, mst') =>
          pure (resp, { muSt with mst := mst' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, muSt)
    else
      embedPrimMu (prepareAuthM5SendPrim false false S (.sendNoOPK u i) u bundle m0 m1 muSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, muSt)
      | some p =>
        if p.isIdealSend then
          let mstPersisted : AuthM5State S :=
            { muSt.mst with
              hyb := { muSt.mst.hyb with
                base := { muSt.mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
          unifMu sampleBytes32 >>= fun mkSeed =>
          unifMu sampleBytes32 >>= fun ck1_1 =>
          primMuQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
          match sp? with
          | none => pure (.noneResp, { muSt with mst := mstPersisted })
          | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
            let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
            let idx := muSt.nextKey
            encOnceMuQ idx ad p.msgPlain >>= fun ct? =>
            match ct? with
            | none => pure (.noneResp, { muSt with mst := mstPersisted })
            | some aeadCt =>
              let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
                p.isFreshPeer true p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
                p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
                mkSeed ck1_1 spqrSalt? pqRatchetMsg dummyMsgKeysA ad aeadCt p.msgPlain
                p.roCache' p.rootRoCache' muSt.mst
              pure (r.1, {
                mst := r.2, sendKeys := (p.sid, idx) :: muSt.sendKeys,
                saltKeys := muSt.saltKeys, nextKey := idx + 1 })
        else
          embedPrimMu (finishNonIdealSendPrim p muSt.mst) >>= fun (resp, mst') =>
          pure (resp, { muSt with mst := mst' })
  | .recvOPK k j o msg =>
    embedPrimMu (prepareAuthM5RecvOPKPrim false S k j o msg muSt.mst) >>= fun p? =>
    match p? with
    | none => pure (.noneResp, muSt)
    | some p =>
      evalAuthM5MonARecvScheduleMuPrim muSt p >>= fun (schedRes, saltKeys', nextKey') =>
      embedPrimMu (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
      pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' })
  | .recvNoOPK k j l msg =>
    embedPrimMu (prepareAuthM5RecvNoOPKPrim false S k j l msg muSt.mst) >>= fun p? =>
    match p? with
    | none => pure (.noneResp, muSt)
    | some p =>
      evalAuthM5MonARecvScheduleMuPrim muSt p >>= fun (schedRes, saltKeys', nextKey') =>
      embedPrimMu (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
      pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' })
  | .initPrin _ | .corruptIK _ | .genSPK _ _ | .genOPK _ _ _ | .registerKey _
  | .roQuery _ | .roRootQuery _ _ | .revealDhSecrets =>
    embedPrimMu (stepAuthM5OtherPrim false S q muSt.mst) >>= fun (resp, mst') =>
    pure (resp, { muSt with mst := mst' })

/-- Branch-A multi-user AEAD INT-CTXT reduction (`q_enc = S.N_send_tot`, `q_dec = S.N_recv_tot`,
    `q_prim = b.q_total * (S.N_dh * 26 + 18)`). -/
@[expose] def aeadMuIntReductionAuthM5_A (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : AeadMuIntCtxtAdv where
  run :=
    unifMu ($ᵗ Bool) >>= fun secb =>
    runWithMuStep (stepAuthM5MuAPrim S) A.1.run (AuthM5MuAState.empty S secb) >>= fun _ =>
    pure ()
  q_enc := S.N_send_tot
  q_dec := S.N_recv_tot
  q_prim := b.q_total * (S.N_dh * 26 + 18)

/-! ## Section 2: Query bounds for `aeadMuIntReductionAuthM5_A` and `prfAfterRun` -/

private theorem muBounded_evalAuthM5MonARecvScheduleMuPrim {S : Setup} (muSt : AuthM5MuAState S)
    (p : PreparedAuthM5Recv S) :
    MuBounded (evalAuthM5MonARecvScheduleMuPrim muSt p) 0 1 5 := by
  unfold evalAuthM5MonARecvScheduleMuPrim; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only; cases p.sameEph
    · exact muBounded_bind_le 0 1 5 (muBounded_unifMu _ 0 0 0) (fun _ => muBounded_pure')
    · refine muBounded_bind_le 0 1 4 (muBounded_primMuQ _) fun sp? => ?_
      cases sp? with
      | none => exact muBounded_pure'
      | some sp =>
        dsimp only; split_ifs
        · exact muBounded_pure'
        · cases muSt.sendKeys.lookup s.sid with
          | none => exact muBounded_pure'
          | some idx => exact muBounded_bind_le 0 0 4 (muBounded_tryForgeMuQ idx _ _) (fun _ => muBounded_pure')
        · cases muSt.saltKeys.lookup (s.sid, effectiveHkdfSaltBytes sp.2) <;>
            exact muBounded_bind_le 0 0 4 (muBounded_tryForgeMuQ _ _ _) (fun _ => muBounded_pure')
  | none =>
    refine muBounded_bind_le 0 1 5 (muBounded_unifMu _ 0 0 0) fun ⟨drKey, _⟩ =>
      muBounded_bind_le 0 1 5 (muBounded_unifMu _ 0 0 0) fun ⟨⟨rk1, ck1_0⟩, _⟩ => ?_
    cases p.isUncorruptedHonestSender
    · exact muBounded_bind_le 0 1 0
        (muBounded_embedPrimMu _ 0 0 5 (primBounded_evalCorruptedTailMuPrim drKey rk1 ck1_0 p))
        (fun _ => muBounded_pure')
    · exact muBounded_pure'

abbrev sendMuABody (S : Setup) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (muSt : AuthM5MuAState S) :
    OracleComp AeadMuIntSimSpec (AuthResponse × AuthM5MuAState S) :=
  embedPrimMu (prepareAuthM5SendPrim false false S sid u bundle m0 m1 muSt.mst) >>= fun p? =>
  match p? with
  | none => pure (.noneResp, muSt)
  | some p =>
    if p.isIdealSend then
      let mstPersisted : AuthM5State S :=
        { muSt.mst with
          hyb := { muSt.mst.hyb with
            base := { muSt.mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
      unifMu sampleBytes32 >>= fun mkSeed =>
      unifMu sampleBytes32 >>= fun ck1_1 =>
      primMuQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
      match sp? with
      | none => pure (.noneResp, { muSt with mst := mstPersisted })
      | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
        let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
        let idx := muSt.nextKey
        encOnceMuQ idx ad p.msgPlain >>= fun ct? =>
        match ct? with
        | none => pure (.noneResp, { muSt with mst := mstPersisted })
        | some aeadCt =>
          let r := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal?
            p.isFreshPeer true p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt
            p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0
            mkSeed ck1_1 spqrSalt? pqRatchetMsg dummyMsgKeysA ad aeadCt p.msgPlain
            p.roCache' p.rootRoCache' muSt.mst
          pure (r.1, {
            mst := r.2, sendKeys := (p.sid, idx) :: muSt.sendKeys,
            saltKeys := muSt.saltKeys, nextKey := idx + 1 })
    else
      embedPrimMu (finishNonIdealSendPrim p muSt.mst) >>= fun (resp, mst') =>
      pure (resp, { muSt with mst := mst' })

theorem muBounded_stepAuthM5MuAPrim (S : Setup) (q : AuthQuery S) (muSt : AuthM5MuAState S) :
    MuBounded (stepAuthM5MuAPrim S q muSt)
      (if isAuthSendQuery (.inr q) then 1 else 0)
      (if isAuthRecvQuery (.inr q) then 1 else 0)
      (S.N_dh * 26 + 18) := by
  unfold stepAuthM5MuAPrim
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
    split_ifs; · exact muBounded_pure'
    refine muBounded_bind_le 1 0 5
      (muBounded_embedPrimMu _ 0 0 (S.N_dh * 26 + 13)
        ((primBounded_prepareAuthM5SendPrim false false S _ u bundle m0 m1 muSt.mst).mono (by omega)))
      fun p? => ?_
    cases p? with
    | none => exact muBounded_pure'
    | some p =>
      dsimp only; cases p.isIdealSend
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact muBounded_bind_le 1 0 0 (muBounded_embedPrimMu _ 0 0 5 (primBounded_finishNonIdealSendPrim p muSt.mst)) fun _ => muBounded_pure'
      · simp only [↓reduceIte]
        refine muBounded_bind_le 1 0 5 (muBounded_unifMu _ 0 0 0) fun _ =>
          muBounded_bind_le 1 0 5 (muBounded_unifMu _ 0 0 0) fun _ =>
          muBounded_bind_le 1 0 4 (muBounded_primMuQ _) fun sp? => ?_
        cases sp? with
        | none => exact muBounded_pure'
        | some _ => exact muBounded_bind_le 0 0 4 (muBounded_encOnceMuQ _ _ _) fun ct? => by cases ct? <;> exact muBounded_pure'
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
    refine muBounded_bind_le 0 1 (S.N_dh * 12 + 5) (muBounded_embedPrimMu _ 0 0 (S.N_dh * 14 + 13) ?_) fun p? => ?_
    · first
      | exact (primBounded_prepareAuthM5RecvOPKPrim false S k j o msg muSt.mst).mono (by omega)
      | exact (primBounded_prepareAuthM5RecvNoOPKPrim false S k j l msg muSt.mst).mono (by omega)
    · cases p? with
      | none => exact muBounded_pure'
      | some p =>
        exact muBounded_bind_le 0 0 (S.N_dh * 12) (muBounded_evalAuthM5MonARecvScheduleMuPrim muSt p)
          fun ⟨schedRes, _, _⟩ => muBounded_bind_le 0 0 0
            (muBounded_embedPrimMu _ 0 0 (S.N_dh * 12) ((primBounded_authM5RecvTag_finishPrim false p.tag schedRes).mono (by omega)))
            fun _ => muBounded_pure'
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
    exact muBounded_bind_le 0 0 0
      (muBounded_embedPrimMu _ 0 0 (S.N_dh * 26 + 18) ((primBounded_stepAuthM5OtherPrim false S _ muSt.mst).mono (by omega)))
      fun _ => muBounded_pure'

theorem aeadMuIntReductionAuthM5_A_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (aeadMuIntReductionAuthM5_A S b A).Bounded := by
  change MuBounded (aeadMuIntReductionAuthM5_A S b A).run
    S.N_send_tot S.N_recv_tot (b.q_total * (S.N_dh * 26 + 18))
  unfold aeadMuIntReductionAuthM5_A; dsimp only
  refine muBounded_bind_le S.N_send_tot S.N_recv_tot (b.q_total * (S.N_dh * 26 + 18))
    (muBounded_unifMu _ 0 0 0) (fun secb => ?_)
  exact muBounded_bind_le 0 0 0
    ⟨isQueryBoundP_runWithMuStep_counted isMuEncQuery (fun _ h => by cases h)
      isAuthSendQuery (fun _ h => by cases h) (stepAuthM5MuAPrim S)
      (fun gq st => (muBounded_stepAuthM5MuAPrim S gq st).1)
      A.1.run S.N_send_tot A.2.2.1 (AuthM5MuAState.empty S secb),
     isQueryBoundP_runWithMuStep_counted isMuForgeQuery (fun _ h => by cases h)
      isAuthRecvQuery (fun _ h => by cases h) (stepAuthM5MuAPrim S)
      (fun gq st => (muBounded_stepAuthM5MuAPrim S gq st).2.1)
      A.1.run S.N_recv_tot A.2.2.2.1 (AuthM5MuAState.empty S secb),
     isQueryBoundP_runWithMuStep_prim (stepAuthM5MuAPrim S) (S.N_dh * 26 + 18)
      (fun gq st => (muBounded_stepAuthM5MuAPrim S gq st).2.2)
      A.1.run b.q_total A.2.2.2.2.2.1 (AuthM5MuAState.empty S secb)⟩
    (fun _ => muBounded_pure')

/-- Per-rank `prfHmacSpec` query bound for `prfAfterRun j B` (`j < B.q_enc + B.q_dec`). -/
theorem isQueryBoundP_prfAfterRun_prf (j : ℕ) (B : AeadMuIntCtxtAdv) (hB : B.Bounded)
    (hj : j < B.q_enc + B.q_dec) :
    IsQueryBoundP (prfAfterRun j B) (fun q => q.isRight = true) (B.q_dec + 1) := by
  have hStep : ∀ (oa : ProbComp ℕ) (f : ℕ → OracleComp PrfHmacSimSpec Bool) (n : ℕ),
      IsQueryBoundP (prfHmacUnif oa >>= f) (fun q => q.isRight = true) n →
      ∀ r ∈ support oa, IsQueryBoundP (f r) (fun q => q.isRight = true) n := fun oa f n => by
    induction oa using OracleComp.inductionOn with
    | pure a => intro h r hr; simp at hr; subst hr; simpa [prfHmacUnif, embedPrim, embedUnif, pure_bind] using h
    | query_bind t k ih =>
      intro h r hr; simp only [support_bind, support_query, Set.mem_iUnion] at hr
      rcases hr with ⟨u, _, hru⟩
      change IsQueryBoundP ((liftM (OracleSpec.query (spec := PrfHmacSimSpec) (.inl (.inl t))) >>=
          fun u => prfHmacUnif (k u)) >>= f) _ n at h
      rw [bind_assoc, isQueryBoundP_query_bind_iff] at h; exact ih u (by simpa using h.2 u) r hru
  refine hStep _ _ _ (prfHmacOfMu_prf B hB) j ?_
  unfold sampleIndexRange
  simp only [Nat.lt_of_le_of_lt (Nat.zero_le _) hj, ↓reduceDIte, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨⟨j, hj⟩, by simp, rfl⟩

/-- Per-rank primitive query bound for `prfAfterRun j B`. -/
theorem isQueryBoundP_prfAfterRun_prim (j : ℕ) (B : AeadMuIntCtxtAdv) (hB : B.Bounded) :
    IsQueryBoundP (prfAfterRun j B) (fun q => isPrimQuery q = true) (B.q_prim + B.q_enc + B.q_dec) := by
  unfold prfAfterRun; rw [prfHmacOfMuRunAt_eq]
  exact (isQueryBoundP_bind (m := 0) (prfMuRun_prim j B.run B.q_prim B.q_enc B.q_dec hB.2.2 hB.1 hB.2.1 {})
    (fun _ _ => isQueryBoundP_bind (m := 0) (prfHmacFinish_prim j _ _ 0)
      (fun _ _ => isQueryBoundP_pure _ _ 0))).mono (by omega)

/-! ## Section 3: Semantic MAC-input discipline (`MacInputDisciplined'`) -/

private def PrinInvM5 {S : Setup} (P : Primitives) (mst : AuthM5State S) : Prop :=
  ∀ e ∈ mst.hyb.base.principals, ∃ sk, e.2.ikAPk = P.x25519Base sk

private def MuAInv {S : Setup} (P : Primitives) (muSt : AuthM5MuAState S) : Prop :=
  ValidAuthM5 S P muSt.mst ∧ ValidAdvKeysPow8 P muSt.mst.hyb.base.advKeys ∧ PrinInvM5 P muSt.mst

private theorem authM5Step_other_fields {S : Setup} (P : Primitives) (q : AuthQuery S)
    (mst : AuthM5State S) (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q))
    (hPrin : PrinInvM5 P mst) :
    ∀ x ∈ support (authM5Step .g4_fn false S P q mst),
      PrinInvM5 P x.2 ∧
      x.2.hyb.base.usedSendSessions = mst.hyb.base.usedSendSessions ∧
      x.2.hyb.idealSessions = mst.hyb.idealSessions ∧
      x.2.mkSaltCache = mst.mkSaltCache := fun x hx => by
  obtain ⟨_, hP', hU, hI, hM⟩ := authM5Step_other_support_spec .g4_fn false P q mst hOther x hx
  exact ⟨fun e he => (hP' e he).elim id (fun ⟨e0, he0, hEq⟩ => hEq ▸ hPrin e0 he0), hU, hI, hM⟩

theorem validAuthM5_cacheAuthAdvKeysM5 {S : Setup} (P : Primitives) (mst : AuthM5State S)
    (hV : ValidAuthM5 S P mst) : ValidAuthM5 S P (cacheAuthAdvKeysM5 P mst) :=
  ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩

private theorem PrepRecvFields.goodAd {S : Setup} {P : Primitives} {mst : AuthM5State S}
    {p : PreparedAuthM5Recv S} (hF : PrepRecvFields P mst p) (hP : WellFormedPrimitivesδ P)
    (hPrin : PrinInvM5 P mst) : goodFirstMsgAD p.ad = true := by
  obtain ⟨idx, hMem⟩ := hF.kEntryMem
  obtain ⟨sk, hSk⟩ := hPrin (idx, p.kEntry) hMem
  rw [hF.adEq]; exact goodFirstMsgAD_of _ _ _ _ hF.ikALen (hSk ▸ hP.x25519Base_len sk) hF.ephLen

private theorem prepareAuthM5SendPure_goodAd {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) (hPrin : PrinInvM5 P mst) :
    ∀ p? ∈ support (prepareAuthM5SendPure false false P sid u bundle m0 m1 mst),
      ∀ p, p? = some p →
        p.sid = sid ∧
        mst.hyb.base.usedSendSessions.contains sid = false ∧
        (p.isIdealSend = true →
          ∀ pqMsg : Bytes, goodFirstMsgAD (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqMsg) = true) := by
  intro p? hp? p hEq; subst hEq
  have hNU := prepareAuthM5SendPure_notUsed false false P sid u bundle m0 m1 mst hp?
  refine ⟨hNU.1, hNU.2, fun hIdeal pqMsg => ?_⟩
  unfold prepareAuthM5SendPure at hp?; dsimp only at hp?
  simp only [Bool.false_and, hNU.2, Bool.false_eq_true, ↓reduceIte] at hp?
  split at hp?; · simp at hp?
  cases hU : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) <;> rw [hU] at hp?; · simp at hp?
  rename_i up; rcases up with ⟨_, uEntry⟩; dsimp only at hp?
  have hULen : uEntry.ikAPk.length = 32 := by
    obtain ⟨sk, hsk⟩ := hPrin _ (List.mem_of_find?_eq_some hU); rw [hsk]; exact hP.x25519Base_len sk
  cases hFP : findHonestPrincipal P mst.hyb.base.principals bundle.ikB <;> rw [hFP] at hp?
  on_goal 2 => rename_i pp; rcases pp with ⟨_, pEntry⟩
  all_goals (
    dsimp only at hp?
    iterate 2 (split at hp?; · simp at hp?)
    simp only [MonadAttach.mem_support_bind] at hp?
    rcases hp? with ⟨_, _, kemCoins, _, ephASk, _, _, _, hp?⟩
    split at hp?; · simp at hp?
    cases hKem : P.kemEncaps bundle.pqspkB kemCoins <;> rw [hKem] at hp?; · simp at hp?
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hp?
    rcases hp? with ⟨_, _, _, _, hpEq⟩; subst hpEq; dsimp only at hIdeal ⊢
    first
    | (simp [Option.isSome] at hIdeal; done)
    | (unfold findHonestPrincipal at hFP
       have hPow8 : P.pow8 bundle.ikB = P.pow8 pEntry.ikAPk := beq_iff_eq.mp (by simpa using List.find?_some hFP)
       obtain ⟨skB, hSkB⟩ := hPrin _ (List.mem_of_find?_eq_some hFP)
       exact goodFirstMsgAD_of _ _ _ _ hULen
         (hP.pow8_base_len bundle.ikB skB (by rw [← hSkB, hPow8])) (hP.x25519Base_len ephASk)))

private theorem muOK_unifMu (P : Primitives) {α : Type} (oa : ProbComp α) :
    MuOK P (unifMu oa) (fun _ => True) :=
  muOK_embedPrimMu P _ _ (fun _ _ => trivial)

private theorem muOK_evalAuthM5MonARecvScheduleMuPrim {S : Setup} (P : Primitives)
    (muSt : AuthM5MuAState S) (p : PreparedAuthM5Recv S) (hAd : goodFirstMsgAD p.ad = true) :
    MuOK P (evalAuthM5MonARecvScheduleMuPrim muSt p) (fun _ => True) := by
  have hTry : ∀ (idx : ℕ) {α : Type} (f : Bool → α),
      MuOK P (tryForgeMuQ idx p.ad p.msg.aeadCt >>= fun b => pure (f b)) (fun _ => True) := fun idx _ f =>
    muOK_bind_any P _ _ _ (muOK_tryForgeMuQ P idx p.ad p.msg.aeadCt hAd) fun b => muOK_pure P (f b) _ trivial
  unfold evalAuthM5MonARecvScheduleMuPrim; dsimp only
  cases p.matchedSess? with
  | some s =>
    dsimp only; cases p.sameEph
    · exact muOK_bind_any P _ _ _ (muOK_unifMu P _) fun _ => muOK_pure P _ _ trivial
    · refine muOK_bind_any P _ _ _ (muOK_primMuQ P _) fun sp? => ?_
      cases sp? with
      | none => exact muOK_pure P _ _ trivial
      | some sp =>
        dsimp only; split_ifs
        · exact muOK_pure P _ _ trivial
        · cases muSt.sendKeys.lookup s.sid with
          | none => exact muOK_pure P _ _ trivial | some idx => exact hTry idx _
        · cases muSt.saltKeys.lookup (s.sid, effectiveHkdfSaltBytes sp.2) <;> exact hTry _ _
  | none =>
    refine muOK_bind_any P _ _ _ (muOK_unifMu P _) fun _ => muOK_bind_any P _ _ _ (muOK_unifMu P _) fun _ => ?_
    cases p.isUncorruptedHonestSender
    · exact muOK_bind_any P _ _ _ (muOK_embedPrimMu P _ _ fun _ _ => trivial) fun _ => muOK_pure P _ _ trivial
    · exact muOK_pure P _ _ trivial

private theorem muOK_stepAuthM5MuAPrim {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (q : AuthQuery S) (muSt : AuthM5MuAState S)
    (hInv : MuAInv P muSt) :
    MuOK P (stepAuthM5MuAPrim S q muSt) (fun r => MuAInv P r.2) := by
  rcases hInv with ⟨hV, hAdv, hPrin⟩
  have hSendFin : ∀ (p : PreparedAuthM5Send S) (_ : IsSendSessionId S p.sid)
      (_ : muSt.mst.hyb.base.usedSendSessions.contains p.sid = false) isId mkSeed ck1_1 s? pq mk ad ct,
      MuAInv P { muSt with mst := (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer isId
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon
        p.drKey p.rk1 p.ck1_0 mkSeed ck1_1 s? pq mk ad ct p.msgPlain p.roCache' p.rootRoCache' muSt.mst).2 } :=
    fun p hSid hNU _ _ _ _ _ _ _ _ =>
      ⟨by dsimp only; rw [finishAuthM5SendNoP_eq P]; apply ValidAuthM5.finishSend hV p.sid hSid hNU,
       by dsimp only [finishAuthM5SendNoP]; split_ifs <;> exact hAdv,
       by dsimp only [finishAuthM5SendNoP]; split_ifs <;> exact hPrin⟩
  unfold stepAuthM5MuAPrim
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split_ifs; · exact muOK_pure P _ _ ⟨hV, hAdv, hPrin⟩
    refine muOK_bind P _ _
      (fun p? => ∀ p, p? = some p → p.sid = _ ∧ muSt.mst.hyb.base.usedSendSessions.contains _ = false ∧
        (p.isIdealSend = true → ∀ pqMsg, goodFirstMsgAD (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqMsg) = true))
      _ (muOK_embedPrimMu P _ _ fun p? hp? => by
        rw [simulateQ_prepareAuthM5SendPrim false false S P _ u bundle m0 m1 muSt.mst hV hAdv] at hp?
        exact prepareAuthM5SendPure_goodAd P hP _ u bundle m0 m1 muSt.mst hPrin p? hp?)
      fun p? hp? => ?_
    cases p? with
    | none => exact muOK_pure P _ _ ⟨hV, hAdv, hPrin⟩
    | some p =>
      dsimp only; obtain ⟨hPSid, hNU, hGood⟩ := hp? p rfl
      have hSid : IsSendSessionId S p.sid := by rw [hPSid]; trivial
      cases hId : p.isIdealSend
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine muOK_bind P _ _ (fun (r : AuthResponse × AuthM5State S) => MuAInv P { muSt with mst := r.2 }) _
          (muOK_embedPrimMu P _ _ fun r hr => ?_) (fun _ hr => muOK_pure P _ _ hr)
        rw [simulateQ_finishNonIdealSendPrim] at hr
        cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins <;> rw [hSp, mem_support_pure_iff] at hr <;> subst hr
        · exact ⟨hV.withCaches _ _ _ _, hAdv, hPrin⟩
        · exact hSendFin p hSid (hPSid ▸ hNU) false ..
      · simp only [↓reduceIte]
        refine muOK_bind_any P _ _ _ (muOK_unifMu P _) fun _ =>
          muOK_bind_any P _ _ _ (muOK_unifMu P _) fun _ => muOK_bind_any P _ _ _ (muOK_primMuQ P _) fun sp? => ?_
        cases sp? with
        | none => exact muOK_pure P _ _ ⟨hV.withCaches _ _ _ _, hAdv, hPrin⟩
        | some sp =>
          refine muOK_bind_any P _ _ _ (muOK_encOnceMuQ P _ _ _ (hGood hId sp.2.2)) fun ct? => ?_
          cases ct? with
          | none => exact muOK_pure P _ _ ⟨hV.withCaches _ _ _ _, hAdv, hPrin⟩
          | some _ => exact muOK_pure P _ _ (hSendFin p hSid (hPSid ▸ hNU) true ..)
  | recvOPK k j ol msg | recvNoOPK k j ol msg =>
    dsimp only
    let prep? : Option (PreparedAuthM5Recv S) := by
      first
      | exact prepareAuthM5RecvOPKPure false P k j ol msg muSt.mst
      | exact prepareAuthM5RecvNoOPKPure false P k j ol msg muSt.mst
    refine muOK_bind P _ _ (fun p? => p? = prep?) _ (muOK_embedPrimMu P _ _ fun x hx => ?_) fun p? hp? => ?_
    · first
      | rw [simulateQ_prepareAuthM5RecvOPKPrim false S P k j ol msg muSt.mst hV hAdv, mem_support_pure_iff] at hx
      | rw [simulateQ_prepareAuthM5RecvNoOPKPrim false S P k j ol msg muSt.mst hV hAdv, mem_support_pure_iff] at hx
      exact hx
    · cases p? with
      | none => exact muOK_pure P _ _ ⟨hV, hAdv, hPrin⟩
      | some p =>
        have hSpec : p.tag.hstDec = p.hstDec ∧ ValidAuthM5 S P { hyb := p.hstDec } ∧ PrepRecvFields P muSt.mst p := by
          first
          | exact let ⟨hT, hVP⟩ := prepareAuthM5RecvOPKPure_valid false P k j ol msg muSt.mst hV hp?.symm
                  ⟨hT, hVP, prepareAuthM5RecvOPKPure_fields_m5 false P k j ol msg muSt.mst hp?.symm⟩
          | exact let ⟨hT, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j ol msg muSt.mst hV hp?.symm
                  ⟨hT, hVP, prepareAuthM5RecvNoOPKPure_fields_m5 false P k j ol msg muSt.mst hp?.symm⟩
        obtain ⟨hTagHst, hVP, hFlds⟩ := hSpec
        refine muOK_bind_any P _ _ _ (muOK_evalAuthM5MonARecvScheduleMuPrim P muSt p (hFlds.goodAd hP.toWellFormedPrimitivesδ hPrin)) fun ⟨sr, _, _⟩ =>
          muOK_bind P _ _ (fun x => x = p.tag.finishPure false P sr) _
            (muOK_embedPrimMu P _ _ fun x hx => by
              rw [simulateQ_authM5RecvTag_finishPrim false P p.tag sr (hFlds.tagBase ▸ hV.principals_le)
                (hFlds.tagBase ▸ hV.sentOPKEvents_le) (hFlds.tagBase ▸ hV.sentNoOPKEvents_le), mem_support_pure_iff] at hx
              exact hx) fun x hx => ?_
        have hF := authM5RecvTag_finishPure_fields_m5 P p.tag sr
        rw [hx]
        exact muOK_pure P _ _ ⟨authM5RecvTag_finishPure_preserves_valid false P p.tag sr (hTagHst ▸ hVP),
          by unfold ValidAdvKeysPow8; rw [hF.2.1, hFlds.tagBase]; exact hAdv,
          fun e he => by rw [hF.1, hFlds.tagBase] at he; exact hPrin e he⟩
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    dsimp only
    refine muOK_bind P _ _ (fun x => MuAInv P { muSt with mst := x.2 }) _
      (muOK_embedPrimMu P _ _ fun x hx => ?_) (fun _ hx => muOK_pure P _ _ hx)
    rw [← cacheAuthAdvKeysM5_eq_self P muSt.mst hAdv,
      simulateQ_stepAuthM5OtherPrim false P .g4_fn _ muSt.mst
        ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩,
      support_map, Set.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨validAuthM5_cacheAuthAdvKeysM5 P _ (authM5Step_other_preserves_valid .g4_fn false P _ muSt.mst
        ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hV y hy),
      validAdvKeysPow8_cacheAuthAdvKeysM5 P _,
      (authM5Step_other_fields P _ muSt.mst
        ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hPrin y hy).1⟩

private theorem aeadMuIntReductionAuthM5_A_disciplined (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    MacInputDisciplined' P goodFirstMsgAD (aeadMuIntReductionAuthM5_A S b A) := by
  have hRun : ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (muSt : AuthM5MuAState S),
      MuAInv P muSt → MuOK P (runWithMuStep (stepAuthM5MuAPrim S) oa muSt) (fun _ => True) := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _; exact muOK_pure P _ _ trivial
    | query_bind t k ih =>
      intro muSt hInv; rcases t with n | gq
      · rw [runWithMuStep_query_inl]
        exact muOK_bind_any P _ _ _ ⟨by simp [primDetImpl, badAdQuery], fun _ _ => trivial⟩
          (fun u => ih u muSt hInv)
      · rw [runWithMuStep_query_inr]
        exact muOK_bind P _ _ _ _ (muOK_stepAuthM5MuAPrim P hP gq muSt hInv) (fun p hp => ih p.1 p.2 hp)
  unfold MacInputDisciplined' aeadMuIntReductionAuthM5_A; dsimp only
  exact (muOK_bind_any P _ _ (fun _ => True) (muOK_unifMu P _) (fun secb =>
    muOK_bind_any P _ _ (fun _ => True)
      (hRun A.1.run (AuthM5MuAState.empty S secb)
        ⟨validAuthM5_empty S P secb, fun _ h => (by cases h), fun _ h => (by cases h)⟩)
      (fun _ => muOK_pure P _ _ trivial))).1

/-! ## Section 4: Shared `stripMonA` / `MuAKeyInv` / `stepAuthM5MuAPrim` Coupling & `MonA` Equivalence -/

/-- Erases `deriveMessageKeys` on an `IdealAuthSession`. -/
@[expose] def eraseIdealSessionMk {S : Setup} (s : IdealAuthSession S) : IdealAuthSession S :=
  { s with deriveMessageKeys := dummyMsgKeysA }

/-- Strips `deriveMessageKeys` on `idealSessions`, clears `mkSaltCache`, and caches `advKeys`. -/
@[expose] def stripMonAMst {S : Setup} (P : Primitives) (mst : AuthM5State S) : AuthM5State S :=
  let mstC := cacheAuthAdvKeysM5 P mst
  { mstC with
    hyb := { mstC.hyb with idealSessions := mstC.hyb.idealSessions.map eraseIdealSessionMk },
    mkSaltCache := [] }

theorem stripMonAMst_valid {S : Setup} (P : Primitives) (mst : AuthM5State S)
    (hV : ValidAuthM5 S P mst) : ValidAuthM5 S P (stripMonAMst P mst) :=
  ⟨hV.validEc, hV.sess_le, by simp only [stripMonAMst, cacheAuthAdvKeysM5, List.length_map]; exact hV.ideal_le,
    hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩

theorem stripMonAMst_adv {S : Setup} (P : Primitives) (mst : AuthM5State S) :
    ValidAdvKeysPow8 P (stripMonAMst P mst).hyb.base.advKeys :=
  validAdvKeysPow8_cacheAuthAdvKeysM5 P mst

theorem stripMonAMst_cache {S : Setup} (P : Primitives) (mst : AuthM5State S) :
    cacheAuthAdvKeysM5 P (stripMonAMst P mst) = stripMonAMst P mst :=
  cacheAuthAdvKeysM5_eq_self P _ (stripMonAMst_adv P mst)

theorem prepareAuthM5SendPure_strip {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) :
    prepareAuthM5SendPure false false P sid u bundle m0 m1 (stripMonAMst P mst) =
      prepareAuthM5SendPure false false P sid u bundle m0 m1 mst := by
  unfold prepareAuthM5SendPure stripMonAMst cacheAuthAdvKeysM5; dsimp only
  rw [koskBundleOk_cacheM5]

@[expose] def stripMonAHyb {S : Setup} (P : Primitives) (hst : AuthHybridState S) : AuthHybridState S :=
  { hst with
    base := { hst.base with advKeys := hst.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) },
    idealSessions := hst.idealSessions.map eraseIdealSessionMk }

@[expose] def stripMonAPrep {S : Setup} (P : Primitives) (p : PreparedAuthM5Recv S) : PreparedAuthM5Recv S :=
  { p with
    matchedSess? := p.matchedSess?.map eraseIdealSessionMk,
    hstDec := stripMonAHyb P p.hstDec,
    tag := p.tag.mapHst (stripMonAHyb P) }

private theorem prepareAuthM5RecvPure_strip_aux {S : Setup} (P : Primitives)
    (o : Option (PreparedAuthM5Recv S)) :
    (o.map (fun p => { p with
        hstDec := { p.hstDec with base := { p.hstDec.base with advKeys := p.hstDec.base.advKeys.map (fun (e : Bytes × Bytes) => (P.pow8 e.2, e.2)) } },
        tag := p.tag.mapHst (fun h => { h with base := { h.base with advKeys := h.base.advKeys.map (fun (e : Bytes × Bytes) => (P.pow8 e.2, e.2)) } }) })).map
      (fun p => { p with
        matchedSess? := p.matchedSess?.map eraseIdealSessionMk,
        hstDec := { p.hstDec with idealSessions := p.hstDec.idealSessions.map eraseIdealSessionMk },
        tag := p.tag.mapHst (fun h => { h with idealSessions := h.idealSessions.map eraseIdealSessionMk }) }) =
    o.map (stripMonAPrep P) := by
  rw [Option.map_map]; cases o with
  | none => rfl
  | some p => simp only [Option.map_some, Function.comp_apply, stripMonAPrep, stripMonAHyb]; cases p.tag <;> rfl

theorem prepareAuthM5RecvOPKPure_strip {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg) (mst : AuthM5State S) :
    prepareAuthM5RecvOPKPure false P k j o msg (stripMonAMst P mst) =
      (prepareAuthM5RecvOPKPure false P k j o msg mst).map (stripMonAPrep P) := by
  change prepareAuthM5RecvOPKPure false P k j o msg
      { cacheAuthAdvKeysM5 P mst with hyb := { (cacheAuthAdvKeysM5 P mst).hyb with
        idealSessions := (cacheAuthAdvKeysM5 P mst).hyb.idealSessions.map eraseIdealSessionMk } } = _
  rw [prepareAuthM5RecvOPKPure_map_ideal false P eraseIdealSessionMk (fun _ _ _ _ _ _ => rfl) (fun _ => rfl),
    prepareAuthM5RecvOPKPure_cache]; exact prepareAuthM5RecvPure_strip_aux P _

theorem prepareAuthM5RecvNoOPKPure_strip {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg) (mst : AuthM5State S) :
    prepareAuthM5RecvNoOPKPure false P k j l msg (stripMonAMst P mst) =
      (prepareAuthM5RecvNoOPKPure false P k j l msg mst).map (stripMonAPrep P) := by
  change prepareAuthM5RecvNoOPKPure false P k j l msg
      { cacheAuthAdvKeysM5 P mst with hyb := { (cacheAuthAdvKeysM5 P mst).hyb with
        idealSessions := (cacheAuthAdvKeysM5 P mst).hyb.idealSessions.map eraseIdealSessionMk } } = _
  rw [prepareAuthM5RecvNoOPKPure_map_ideal false P eraseIdealSessionMk (fun _ _ _ _ _ _ => rfl) (fun _ => rfl),
    prepareAuthM5RecvNoOPKPure_cache]; exact prepareAuthM5RecvPure_strip_aux P _

theorem authM5RecvTag_finishPure_strip {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (opt : Option (DRKey × Bytes × Bytes × Bytes))
    (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × Bytes × Bytes))
    (irc : List ((SessionId S × Bytes) × Bytes × Bytes))
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    (tag.mapHst (stripMonAHyb P)).finishPure false P (opt, rc, rrc, irc, []) =
      Prod.map id (stripMonAMst P) (tag.finishPure false P (opt, rc, rrc, irc, mkc)) := by
  cases tag with
  | opk _ _ _ _ _ _ _ msg hstDec | noOpk _ _ _ _ _ _ msg hstDec =>
    unfold AuthM5RecvTag.mapHst AuthM5RecvTag.finishPure finishAuthM5RecvOPK finishAuthM5RecvNoOPK
      stripMonAMst cacheAuthAdvKeysM5 stripMonAHyb
    cases opt with
    | none => simp
    | some _ =>
      cases hF : findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
      | none => simp [hF]
      | some sp => cases hC : sp.2.corrupted <;> simp [hF, hC]

/-- Commutation of `finishAuthM5SendNoP` with `stripMonAMst` (for both ideal and non-ideal sends). -/
theorem finishAuthM5SendNoP_stripMonA {S : Setup} (P : Primitives) (p : PreparedAuthM5Send S)
    (isId : Bool) (mkSeed ck1_1 : Bytes) (spqrSalt? : Option Bytes) (pqMsg : Bytes)
    (mkL mkR : MessageKeys) (ad ct : Bytes) (mst : AuthM5State S)
    (hMkT : isId = true → mkL = dummyMsgKeysA)
    (hMkF : isId = false → mkL = mkR) :
    finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer isId p.bundle p.m0 p.m1
        p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey
        p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt? pqMsg mkL ad ct p.msgPlain p.roCache' p.rootRoCache'
        (stripMonAMst P mst) =
      Prod.map id (stripMonAMst P)
        (finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer isId p.bundle p.m0 p.m1
          p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon p.drKey
          p.rk1 p.ck1_0 mkSeed ck1_1 spqrSalt? pqMsg mkR ad ct p.msgPlain p.roCache' p.rootRoCache'
          mst) := by
  cases isId
  · rw [hMkF rfl]; unfold finishAuthM5SendNoP stripMonAMst cacheAuthAdvKeysM5
    cases p.peerPrincipal? <;> cases p.bundle.opkB? <;> rfl
  · rw [hMkT rfl]; unfold finishAuthM5SendNoP stripMonAMst cacheAuthAdvKeysM5 eraseIdealSessionMk
    cases p.peerPrincipal? <;> cases p.bundle.opkB? <;> rfl

theorem evalAuthM5Other_stripMonA {S : Setup} (P : Primitives) (q : AuthQuery S)
    (mst : AuthM5State S) (hOther : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q)) :
    Prod.map id (cacheAuthAdvKeysM5 P) <$> authM5Step .g4_fn false S P q (stripMonAMst P mst) =
      Prod.map id (stripMonAMst P) <$> authM5Step .g4_fn false S P q mst :=
  authM5Step_other_map_ideal_adv P eraseIdealSessionMk (fun _ => []) q mst hOther

theorem lookup_cons_ne_m5 {α β : Type} [BEq α] [LawfulBEq α] {k k' : α} (hNe : k ≠ k')
    (v : β) (l : List (α × β)) : ((k', v) :: l).lookup k = l.lookup k := by
  simp only [List.lookup_cons, beq_false_of_ne hNe]

theorem mem_of_lookup_eq_some_m5 {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β}
    {l : List (α × β)} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons e es ih =>
    rcases e with ⟨a, b⟩; simp only [List.lookup_cons] at h
    cases hEq : (k == a)
    · rw [hEq] at h; exact List.mem_cons_of_mem _ (ih h)
    · rw [hEq] at h; cases h; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self

/-- Shared key/challenge lookup invariant linking `AuthM5State` and `AuthM5MuAState` against any
    key-table value type `V` (`MessageKeys` in `MonA`; `Nat × MessageKeys` in `JointA`). -/
structure MuAKeyInv {S : Setup} {V : Type} (mst : AuthM5State S) (muSt : AuthM5MuAState S)
    (keys : List (Nat × V)) (chal : List (Nat × Bytes × Bytes))
    (PId : IdealAuthSession S → V → Prop)
    (PSk : (SessionId S × List.Vector UInt8 32) → Option V → Prop) : Prop where
  send_lt   : ∀ e ∈ muSt.sendKeys, e.2 < muSt.nextKey ∧ mst.hyb.base.usedSendSessions.contains e.1 = true
  salt_lt   : ∀ e ∈ muSt.saltKeys, e.2 < muSt.nextKey
  fresh_ge  : ∀ idx, muSt.nextKey ≤ idx → keys.lookup idx = none ∧ chal.lookup idx = none
  ideal_map : ∀ s ∈ mst.hyb.idealSessions, ∃ idx v,
    muSt.sendKeys.lookup s.sid = some idx ∧ keys.lookup idx = some v ∧
    chal.lookup idx = some (s.ad, s.aeadCt) ∧ PId s v
  salt_map  : ∀ k, match muSt.saltKeys.lookup k with
    | some idx => chal.lookup idx = none ∧ ∃ v, keys.lookup idx = some v ∧ PSk k (some v)
    | none     => PSk k none

section MuAKeyInvOps

variable {S : Setup} {V : Type}
  {mst : AuthM5State S} {muSt : AuthM5MuAState S}
  {keys : List (Nat × V)} {chal : List (Nat × Bytes × Bytes)}
  {PId : IdealAuthSession S → V → Prop}
  {PSk : (SessionId S × List.Vector UInt8 32) → Option V → Prop}

theorem MuAKeyInv.of_eq {mst' muMst' : AuthM5State S}
    {PSk' : (SessionId S × List.Vector UInt8 32) → Option V → Prop}
    (h : MuAKeyInv mst muSt keys chal PId PSk)
    (hUsed : mst'.hyb.base.usedSendSessions = mst.hyb.base.usedSendSessions)
    (hIdeal : mst'.hyb.idealSessions = mst.hyb.idealSessions)
    (hSk : ∀ k ov, PSk k ov → PSk' k ov) :
    MuAKeyInv mst' { muSt with mst := muMst' } keys chal PId PSk' :=
  { send_lt := fun e he => by rw [hUsed]; exact h.send_lt e he
    salt_lt := h.salt_lt, fresh_ge := h.fresh_ge
    ideal_map := fun s hs => h.ideal_map s (hIdeal ▸ hs)
    salt_map := fun k => by
      have hOld := h.salt_map k
      cases hLk : muSt.saltKeys.lookup k with
      | none => rw [hLk] at hOld; exact hSk k none hOld
      | some idx =>
        rw [hLk] at hOld; rcases hOld with ⟨hC, v, hK, hP0⟩
        exact ⟨hC, v, hK, hSk k (some v) hP0⟩ }

theorem MuAKeyInv.finishNonIdealSend
    (h : MuAKeyInv mst muSt keys chal PId PSk) (p : PreparedAuthM5Send S)
    (hId : p.isIdealSend = false) (mkSeed ck1_1 : Bytes) (spqrSalt? : Option Bytes) (pqMsg : Bytes)
    (mk : MessageKeys) (ad ct : Bytes) (muMst' : AuthM5State S) :
    MuAKeyInv (p.finish mkSeed ck1_1 spqrSalt? pqMsg mk ad ct mst).2
      { muSt with mst := muMst' } keys chal PId PSk :=
  { send_lt := fun e he => ⟨(h.send_lt e he).1, by
      unfold PreparedAuthM5Send.finish finishAuthM5SendNoP; dsimp only; split_ifs <;>
        exact List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp (h.send_lt e he).2))⟩
    salt_lt := h.salt_lt, fresh_ge := h.fresh_ge
    ideal_map := by unfold PreparedAuthM5Send.finish finishAuthM5SendNoP; simp only [hId, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> exact h.ideal_map
    salt_map := h.salt_map }

theorem MuAKeyInv.finishIdealSend
    (h : MuAKeyInv mst muSt keys chal PId PSk) (p : PreparedAuthM5Send S)
    (hId : p.isIdealSend = true) (hNotUsed : mst.hyb.base.usedSendSessions.contains p.sid = false)
    (mkSeed ck1_1 : Bytes) (spqrSalt? : Option Bytes) (pqMsg : Bytes)
    (mk : MessageKeys) (ad ct : Bytes) (vNew : V) (muMst' : AuthM5State S)
    (hPIdNew : ∀ s : IdealAuthSession S, s.sid = p.sid → s.deriveMessageKeys = mk → PId s vNew) :
    MuAKeyInv (p.finish mkSeed ck1_1 spqrSalt? pqMsg mk ad ct mst).2
      { mst := muMst', sendKeys := (p.sid, muSt.nextKey) :: muSt.sendKeys,
        saltKeys := muSt.saltKeys, nextKey := muSt.nextKey + 1 }
      ((muSt.nextKey, vNew) :: keys) ((muSt.nextKey, (ad, ct)) :: chal) PId PSk :=
  { send_lt := fun e he => by
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨Nat.lt_succ_self _, by unfold PreparedAuthM5Send.finish finishAuthM5SendNoP; dsimp only; split_ifs <;> exact List.contains_iff_mem.mpr List.mem_cons_self⟩
      · exact ⟨Nat.lt_succ_of_lt (h.send_lt e he').1, by unfold PreparedAuthM5Send.finish finishAuthM5SendNoP; dsimp only; split_ifs <;> exact List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp (h.send_lt e he').2))⟩
    salt_lt := fun e he => Nat.lt_succ_of_lt (h.salt_lt e he)
    fresh_ge := fun idx hGe => by
      dsimp only at hGe
      exact ⟨by rw [lookup_cons_ne_m5 (by omega)]; exact (h.fresh_ge idx (by omega)).1,
        by rw [lookup_cons_ne_m5 (by omega)]; exact (h.fresh_ge idx (by omega)).2⟩
    ideal_map := fun s hs => by
      unfold PreparedAuthM5Send.finish finishAuthM5SendNoP at hs; simp only [hId, ↓reduceIte] at hs
      cases hP : p.peerPrincipal?.isSome <;> simp only [hP, Bool.false_eq_true, ↓reduceIte] at hs <;>
        (rcases List.mem_cons.mp hs with rfl | hs''
         · exact ⟨muSt.nextKey, vNew, by simp, by simp, by simp, hPIdNew _ rfl rfl⟩
         · obtain ⟨idx, v, hL1, hL2, hL3, hPv⟩ := h.ideal_map s hs''
           have hM1 := mem_of_lookup_eq_some_m5 hL1; have hNe := Nat.ne_of_lt (h.send_lt _ hM1).1
           have hSNe : s.sid ≠ p.sid := fun e => by rw [e] at hM1; have := (h.send_lt _ hM1).2; rw [hNotUsed] at this; cases this
           exact ⟨idx, v, by rw [lookup_cons_ne_m5 hSNe]; exact hL1, by rw [lookup_cons_ne_m5 hNe]; exact hL2, by rw [lookup_cons_ne_m5 hNe]; exact hL3, hPv⟩)
    salt_map := fun k => by
      have hOld := h.salt_map k; cases hLk : muSt.saltKeys.lookup k with
      | none => rw [hLk] at hOld; exact hOld
      | some idx =>
        rw [hLk] at hOld; rcases hOld with ⟨hC, v, hK, hP0⟩
        have hNe := Nat.ne_of_lt (h.salt_lt _ (mem_of_lookup_eq_some_m5 hLk))
        exact ⟨by rw [lookup_cons_ne_m5 hNe]; exact hC, v, by rw [lookup_cons_ne_m5 hNe]; exact hK, hP0⟩ }

theorem MuAKeyInv.addSaltKey {mst' : AuthM5State S}
    {PSk' : (SessionId S × List.Vector UInt8 32) → Option V → Prop}
    (h : MuAKeyInv mst muSt keys chal PId PSk)
    (hUsed : mst'.hyb.base.usedSendSessions = mst.hyb.base.usedSendSessions)
    (hIdeal : mst'.hyb.idealSessions = mst.hyb.idealSessions)
    (kNew : SessionId S × List.Vector UInt8 32) (vNew : V) (muMst' : AuthM5State S)
    (hNew : PSk' kNew (some vNew))
    (hOther : ∀ k, k ≠ kNew → ∀ ov, PSk k ov → PSk' k ov) :
    MuAKeyInv mst'
      { mst := muMst', sendKeys := muSt.sendKeys,
        saltKeys := (kNew, muSt.nextKey) :: muSt.saltKeys, nextKey := muSt.nextKey + 1 }
      ((muSt.nextKey, vNew) :: keys) chal PId PSk' :=
  { send_lt := fun e he => ⟨Nat.lt_succ_of_lt (h.send_lt e he).1, by rw [hUsed]; exact (h.send_lt e he).2⟩
    salt_lt := fun e he => (List.mem_cons.mp he).elim (fun h => by subst h; exact Nat.lt_succ_self _) (fun h' => Nat.lt_succ_of_lt (h.salt_lt e h'))
    fresh_ge := fun idx hGe => by
      dsimp only at hGe
      exact ⟨by rw [lookup_cons_ne_m5 (by omega)]; exact (h.fresh_ge idx (by omega)).1, (h.fresh_ge idx (by omega)).2⟩
    ideal_map := fun s hs => by
      obtain ⟨i0, v0, h1, h2, h3, hPv⟩ := h.ideal_map s (hIdeal ▸ hs)
      exact ⟨i0, v0, h1, by rw [lookup_cons_ne_m5 (Nat.ne_of_lt (h.send_lt _ (mem_of_lookup_eq_some_m5 h1)).1)]; exact h2, h3, hPv⟩
    salt_map := fun k0 => by
      by_cases hkEq : k0 = kNew
      · subst hkEq; simp only [List.lookup_cons, beq_self_eq_true]; exact ⟨(h.fresh_ge muSt.nextKey le_rfl).2, vNew, by simp, hNew⟩
      · rw [lookup_cons_ne_m5 hkEq]; have hOld := h.salt_map k0
        cases hLk0 : muSt.saltKeys.lookup k0 with
        | none => rw [hLk0] at hOld; exact hOther k0 hkEq none hOld
        | some i0 =>
          rw [hLk0] at hOld; rcases hOld with ⟨hC, v, hK, hP0⟩
          exact ⟨hC, v, by rw [lookup_cons_ne_m5 (Nat.ne_of_lt (h.salt_lt _ (mem_of_lookup_eq_some_m5 hLk0)))]; exact hK,
            hOther k0 hkEq (some v) hP0⟩ }

end MuAKeyInvOps

section CImplOps

variable {S : Setup} {CSt : Type} (P : Primitives)
  (cImpl : QueryImpl AeadMuIntSimSpec (StateT CSt ProbComp))
  (hInl : ∀ (q : PrimBaseSpec.Domain) (st : CSt),
    (cImpl (.inl q)).run st = (fun a => (a, st)) <$> primBaseImpl P q)
include P hInl

theorem simulateQ_runWithMuStep_gen {α : Type}
    (step : (q : AuthQuery S) → AuthM5MuAState S → OracleComp AeadMuIntSimSpec ((authSpec S).Range q × AuthM5MuAState S))
    (oa : OracleComp (unifSpec + authSpec S) α) (muSt : AuthM5MuAState S) (cst : CSt) :
    (simulateQ cImpl (runWithMuStep step oa muSt)).run cst =
      (fun p => ((p.1, p.2.1), p.2.2)) <$>
        (simulateQ
          ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MuAState S × CSt) ProbComp) +
            (fun q => StateT.mk fun s =>
              (simulateQ cImpl (step q s.1)).run s.2 >>= fun z =>
                pure (z.1.1, (z.1.2, z.2)))) oa).run (muSt, cst) := by
  induction oa using OracleComp.inductionOn generalizing muSt cst with
  | pure a => simp only [runWithMuStep_pure, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind t k ih =>
    rcases t with n | gq
    · rw [runWithMuStep_query_inl]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, hInl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
        primBaseImpl, QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self,
        bind_map_left, map_bind]
      exact bind_congr fun u => ih u muSt cst
    · rw [runWithMuStep_query_inr]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, QueryImpl.add_apply_inr, map_bind]
      change ((simulateQ cImpl (step gq muSt)).run cst >>= fun p =>
          (simulateQ cImpl (runWithMuStep step (k p.1.1) p.1.2)).run p.2) =
        (((simulateQ cImpl (step gq muSt)).run cst >>= fun z => pure (z.1.1, (z.1.2, z.2))) >>= fun a => _)
      rw [bind_assoc]
      exact bind_congr fun z => by simp only [pure_bind]; exact ih z.1.1 z.1.2 z.2

theorem cImpl_embedPrimMu_run {α : Type} (oa : OracleComp PrimBaseSpec α) (cst : CSt) :
    (simulateQ cImpl (embedPrimMu oa)).run cst =
      (fun a => (a, cst)) <$> simulateQ (primBaseImpl P) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [embedPrimMu, simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    change (simulateQ cImpl (liftM (OracleSpec.query (spec := AeadMuIntSimSpec) (.inl q)) >>=
      fun u => embedPrimMu (k u))).run cst = _
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, hInl, bind_map_left, map_bind]
    exact bind_congr fun u => ih u

theorem cImpl_unifMu_run {α : Type} (oa : ProbComp α) (cst : CSt) :
    (simulateQ cImpl (unifMu oa)).run cst = (fun a => (a, cst)) <$> oa := by
  unfold unifMu; rw [cImpl_embedPrimMu_run P cImpl hInl, simulateQ_embedUnif]

theorem cImpl_primMuQ_run (op : PrimQuery) (cst : CSt) :
    (simulateQ cImpl (primMuQ op)).run cst = pure (primAns P op, cst) := by
  unfold primMuQ; rw [cImpl_embedPrimMu_run P cImpl hInl, simulateQ_primQ, primImpl_eq_pure, map_pure]

/-- Exact simulation reduction of `sendMuABody` for any `cImpl` delegating `.inl` to `primBaseImpl P`. -/
theorem simulateQ_sendMuABody_eq (muSt : AuthM5MuAState S) (cst : CSt) (mst : AuthM5State S)
    (hMst : muSt.mst = stripMonAMst P mst) (hV : ValidAuthM5 S P mst)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) :
    ((simulateQ cImpl (sendMuABody S sid u bundle m0 m1 muSt)).run cst >>= fun z =>
        pure (z.1.1, (z.1.2, z.2))) =
      (prepareAuthM5SendPure false false P sid u bundle m0 m1 mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, (muSt, cst))
        | some p =>
          let mstPers : AuthM5State S :=
            { mst with hyb := { mst.hyb with base :=
                { mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
          if p.isIdealSend then
            sampleBytes32 >>= fun mkSeed => sampleBytes32 >>= fun ck1_1 =>
            match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
            | none => pure (.noneResp, ({ muSt with mst := stripMonAMst P mstPers }, cst))
            | some (_, spqrSalt?, pqMsg) =>
              let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqMsg
              (simulateQ cImpl (encOnceMuQ muSt.nextKey ad p.msgPlain)).run cst >>= fun z =>
              match z.1 with
              | none => pure (.noneResp, ({ muSt with mst := stripMonAMst P mstPers }, z.2))
              | some ct =>
                let r := p.finish mkSeed ck1_1 spqrSalt? pqMsg dummyMsgKeysA ad ct (stripMonAMst P mst)
                pure (r.1, ({
                  mst := r.2, sendKeys := (p.sid, muSt.nextKey) :: muSt.sendKeys,
                  saltKeys := muSt.saltKeys, nextKey := muSt.nextKey + 1 }, z.2))
          else
            match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
            | none => pure (.noneResp, ({ muSt with mst := stripMonAMst P mstPers }, cst))
            | some (_, spqrSalt?, pqMsg) =>
              let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqMsg
              let mk := P.deriveMsgKeys (P.chainKdfSeed p.ck1_0) spqrSalt?
              let r := p.finish (P.chainKdfSeed p.ck1_0) (P.chainKdfNext p.ck1_0) spqrSalt? pqMsg
                mk ad (P.aeadEnc mk ad p.msgPlain) mst
              pure (r.1, ({ muSt with mst := stripMonAMst P r.2 }, cst))) := by
  unfold sendMuABody
  rw [simulateQ_bind, StateT.run_bind, cImpl_embedPrimMu_run P cImpl hInl, hMst,
    simulateQ_prepareAuthM5SendPrim false false S P sid u bundle m0 m1 (stripMonAMst P mst)
      (stripMonAMst_valid P mst hV) (stripMonAMst_adv P mst),
    prepareAuthM5SendPure_strip, bind_map_left, bind_assoc]
  refine bind_congr fun p? => ?_
  cases p? with
  | none => simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | some p =>
    dsimp only; cases hId : p.isIdealSend
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
        cImpl_embedPrimMu_run P cImpl hInl, simulateQ_finishNonIdealSendPrim, bind_map_left, bind_assoc]
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => simp only [pure_bind, simulateQ_pure, StateT.run_pure]; rfl
      | some sp =>
        simp only [pure_bind, simulateQ_pure, StateT.run_pure, PreparedAuthM5Send.finish, hId]
        rw [finishAuthM5SendNoP_stripMonA P p false _ _ sp.2.1 sp.2.2 _ _ _ _ mst (by simp) (fun _ => rfl)]; rfl
    · simp only [↓reduceIte, bind_assoc, simulateQ_bind, StateT.run_bind,
        cImpl_unifMu_run P cImpl hInl, bind_map_left]
      refine bind_congr fun mkSeed => bind_congr fun ck1_1 => ?_
      rw [cImpl_primMuQ_run P cImpl hInl, pure_bind]; dsimp only [primAns]
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => simp only [pure_bind, simulateQ_pure, StateT.run_pure]; rfl
      | some sp =>
        rw [simulateQ_bind, StateT.run_bind, bind_assoc]
        exact bind_congr fun ⟨ct?, cst'⟩ => by
          cases ct? with
          | none => simp only [simulateQ_pure, StateT.run_pure]; rfl
          | some _ => simp only [pure_bind, simulateQ_pure, StateT.run_pure, PreparedAuthM5Send.finish, hId]

/-- Exact simulation reduction of `evalAuthM5MonARecvScheduleMuPrim` + `finishPrim` for any `cImpl`. -/
theorem simulateQ_recvMuABody_eq (muSt : AuthM5MuAState S) (cst : CSt) (mst : AuthM5State S)
    (hMst : muSt.mst = stripMonAMst P mst) (hV : ValidAuthM5 S P mst)
    (p : PreparedAuthM5Recv S) (hFlds : PrepRecvFields P mst p) :
    ((simulateQ cImpl
        (evalAuthM5MonARecvScheduleMuPrim muSt (stripMonAPrep P p) >>= fun (schedRes, saltKeys', nextKey') =>
          embedPrimMu ((stripMonAPrep P p).tag.finishPrim false schedRes) >>= fun (resp, mst') =>
          pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' }))).run cst >>=
        fun z => pure (z.1.1, (z.1.2, z.2))) =
      let ret (opt : Option (DRKey × Bytes × Bytes × Bytes)) rc rrc irc sk' nk' cst' :
          ProbComp (AuthResponse × (AuthM5MuAState S × CSt)) :=
        let r := p.tag.finishPure false P (opt, rc, rrc, irc, mst.mkSaltCache)
        pure (r.1, ({ mst := stripMonAMst P r.2, sendKeys := muSt.sendKeys, saltKeys := sk', nextKey := nk' }, cst'))
      let ret0 (cst' : CSt) := ret none p.hstDec.base.roCache p.hstDec.base.rootRoCache mst.idealRootCache muSt.saltKeys muSt.nextKey cst'
      match p.matchedSess? with
      | some s =>
        if p.sameEph then
          match P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
          | none => ret0 cst
          | some (_, spqrSalt?) =>
            if sameSaltKey spqrSalt? s.spqrSalt? then
              if p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
                ret (some (s.drKey, s.rk1, s.ck1_1, s.msgPlain))
                  p.hstDec.base.roCache p.hstDec.base.rootRoCache mst.idealRootCache muSt.saltKeys muSt.nextKey cst
              else
                match muSt.sendKeys.lookup s.sid with
                | some idx => (simulateQ cImpl (tryForgeMuQ idx p.ad p.msg.aeadCt)).run cst >>= fun x => ret0 x.2
                | none => ret0 cst
            else
              let effSalt := effectiveHkdfSaltBytes spqrSalt?
              match muSt.saltKeys.lookup (s.sid, effSalt) with
              | some idx => (simulateQ cImpl (tryForgeMuQ idx p.ad p.msg.aeadCt)).run cst >>= fun x => ret0 x.2
              | none =>
                (simulateQ cImpl (tryForgeMuQ muSt.nextKey p.ad p.msg.aeadCt)).run cst >>= fun x =>
                ret none p.hstDec.base.roCache p.hstDec.base.rootRoCache mst.idealRootCache
                  (((s.sid, effSalt), muSt.nextKey) :: muSt.saltKeys) (muSt.nextKey + 1) x.2
        else
          evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet >>= fun x =>
          ret none p.hstDec.base.roCache p.hstDec.base.rootRoCache x.2 muSt.saltKeys muSt.nextKey cst
      | none =>
        AuthSubHops1to3.evalHkdfRoPure p.hstDec.base.roCache p.secrets >>= fun (drKey, roCache') =>
        AuthSubHops1to3.evalRootKdfRoPure p.hstDec.base.rootRoCache drKey.rootKey p.dhRatchet >>= fun ((rk1, ck1_0), rootRoCache') =>
        let opt := if p.isUncorruptedHonestSender then none else
          match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => none
          | some (_, spqrSalt?) =>
            match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt with
            | none => none
            | some pt => some (drKey, rk1, P.chainKdfNext ck1_0, pt)
        ret opt roCache' rootRoCache' mst.idealRootCache muSt.saltKeys muSt.nextKey cst := by
  have hTagLen := authM5RecvTag_mapHst_lengths_m5 (stripMonAHyb P) (fun _ => ⟨rfl, rfl, rfl⟩) p.tag hFlds.tagBase hV
  have hFinEq : ∀ (opt : Option (DRKey × Bytes × Bytes × Bytes)) rc rrc irc sk' nk' cst',
      ((simulateQ cImpl (embedPrimMu ((p.tag.mapHst (stripMonAHyb P)).finishPrim false (opt, rc, rrc, irc, [])))).run cst' >>= fun x =>
        pure (x.1.1, ({ mst := x.1.2, sendKeys := muSt.sendKeys, saltKeys := sk', nextKey := nk' } : AuthM5MuAState S), x.2)) =
      pure ((p.tag.finishPure false P (opt, rc, rrc, irc, mst.mkSaltCache)).1,
        ({ mst := stripMonAMst P (p.tag.finishPure false P (opt, rc, rrc, irc, mst.mkSaltCache)).2,
           sendKeys := muSt.sendKeys, saltKeys := sk', nextKey := nk' } : AuthM5MuAState S), cst') := fun opt rc rrc irc sk' nk' cst' => by
    rw [cImpl_embedPrimMu_run P cImpl hInl, bind_map_left,
      simulateQ_authM5RecvTag_finishPrim false P _ _ hTagLen.1 hTagLen.2.1 hTagLen.2.2,
      authM5RecvTag_finishPure_strip P p.tag opt rc rrc irc mst.mkSaltCache, pure_bind]; rfl
  have hIrcStrip : muSt.mst.idealRootCache = mst.idealRootCache := by rw [hMst]; rfl
  have hMkcStrip : muSt.mst.mkSaltCache = [] := by rw [hMst]; rfl
  unfold evalAuthM5MonARecvScheduleMuPrim stripMonAPrep; dsimp only [stripMonAHyb]
  rw [hIrcStrip, hMkcStrip]
  cases p.matchedSess? with
  | some s =>
    dsimp only [Option.map_some, eraseIdealSessionMk]
    cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
        cImpl_unifMu_run P cImpl hInl, bind_map_left, bind_assoc, simulateQ_pure, StateT.run_pure, pure_bind]
      exact bind_congr fun _ => hFinEq ..
    · simp only [↓reduceIte, simulateQ_bind, StateT.run_bind, bind_assoc]
      rw [cImpl_primMuQ_run P cImpl hInl, pure_bind]; dsimp only [primAns]
      cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hFinEq ..
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only; cases sameSaltKey spqrSalt? s.spqrSalt?
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases muSt.saltKeys.lookup (s.sid, effectiveHkdfSaltBytes spqrSalt?) <;>
            (simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc]
             exact bind_congr fun _ => hFinEq ..)
        · simp only [↓reduceIte]; cases (p.ad == s.ad && p.msg.aeadCt == s.aeadCt)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases muSt.sendKeys.lookup s.sid with
            | none => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hFinEq ..
            | some _ =>
              simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, pure_bind, bind_assoc]
              exact bind_congr fun _ => hFinEq ..
          · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]; exact hFinEq ..
  | none =>
    simp only [Option.map_none, simulateQ_bind, StateT.run_bind, cImpl_unifMu_run P cImpl hInl, bind_map_left, bind_assoc]
    refine bind_congr fun ⟨drKey, _⟩ => bind_congr fun ⟨⟨_, ck1_0⟩, _⟩ => ?_
    cases p.isUncorruptedHonestSender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [simulateQ_bind, StateT.run_bind, cImpl_embedPrimMu_run P cImpl hInl, simulateQ_evalCorruptedTailMuPrim,
        map_pure, pure_bind, simulateQ_pure, StateT.run_pure, pure_bind]
      cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none => exact hFinEq ..
      | some _ => dsimp only; cases P.aeadDec _ p.ad p.msg.aeadCt <;> exact hFinEq ..
    · simp only [↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]; exact hFinEq ..

theorem simulateQ_stepAuthM5MuAPrim_recv_aux (muSt : AuthM5MuAState S) (cst : CSt)
    (prepPrim : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S)))
    (prepPure : Option (PreparedAuthM5Recv S)) :
    simulateQ (primBaseImpl P) prepPrim = pure (prepPure.map (stripMonAPrep P)) →
    ((simulateQ cImpl (embedPrimMu prepPrim >>= fun p? =>
      match p? with
      | none => pure (.noneResp, muSt)
      | some p =>
        evalAuthM5MonARecvScheduleMuPrim muSt p >>= fun (schedRes, saltKeys', nextKey') =>
        embedPrimMu (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
        pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' }))).run cst >>=
      fun z => pure (z.1.1, (z.1.2, z.2))) =
    match prepPure with
    | none => pure (.noneResp, (muSt, cst))
    | some p =>
      (simulateQ cImpl
        (evalAuthM5MonARecvScheduleMuPrim muSt (stripMonAPrep P p) >>= fun (schedRes, saltKeys', nextKey') =>
          embedPrimMu ((stripMonAPrep P p).tag.finishPrim false schedRes) >>= fun (resp, mst') =>
          pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' }))).run cst >>=
      fun z => pure (z.1.1, (z.1.2, z.2)) := by
  intro hSim
  rw [simulateQ_bind, StateT.run_bind, cImpl_embedPrimMu_run P cImpl hInl, hSim, map_pure, pure_bind]
  cases prepPure with
  | none => simp only [Option.map_none, simulateQ_pure, StateT.run_pure, pure_bind]
  | some _ => rfl

theorem simulateQ_stepAuthM5MuAPrim_other (muSt : AuthM5MuAState S) (cst : CSt) (mst : AuthM5State S)
    (hMst : muSt.mst = stripMonAMst P mst) (q : AuthQuery S)
    (hOth : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q)) :
    ((simulateQ cImpl (stepAuthM5MuAPrim S q muSt)).run cst >>= fun z => pure (z.1.1, (z.1.2, z.2))) =
    (authM5Step .g4_fn false S P q mst >>= fun x =>
      pure (x.1, ({ muSt with mst := stripMonAMst P x.2 }, cst))) := by
  have hDef : stepAuthM5MuAPrim S q muSt =
      embedPrimMu (stepAuthM5OtherPrim false S q muSt.mst) >>= fun (resp, mst') =>
      pure (resp, { muSt with mst := mst' }) := by
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOth.1 trivial)
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOth.2 trivial)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets => rfl
  rw [hDef, simulateQ_bind, StateT.run_bind, cImpl_embedPrimMu_run P cImpl hInl, hMst,
    ← stripMonAMst_cache P mst, simulateQ_stepAuthM5OtherPrim false P .g4_fn q (stripMonAMst P mst) hOth,
    evalAuthM5Other_stripMonA P q mst hOth, bind_map_left, bind_map_left, bind_assoc]
  exact bind_congr fun _ => by simp only [pure_bind, simulateQ_pure, StateT.run_pure]; rfl

end CImplOps

private theorem haMuFull_inl (P : Primitives) (q : PrimBaseSpec.Domain) (st : AeadMuIntState) :
    (haMuFull P (.inl q)).run st = (fun a => (a, st)) <$> primBaseImpl P q := by
  simp [haMuFull, QueryImpl.add_apply_inl, StateT.run_monadLift, monadLift_self]

private theorem haMuFull_tryForgeMuQ_some_run (P : Primitives) (idx : ℕ) (ad ct : Bytes)
    (chalSt : AeadMuIntState) (mk : MessageKeys) (hAd : goodFirstMsgAD ad = true)
    (hNotChal : (chalSt.2.1.lookup idx == some (ad, ct)) = false)
    (hKey : chalSt.1.lookup idx = some mk) :
    (simulateQ (haMuFull P) (tryForgeMuQ idx ad ct)).run chalSt =
      let fA := (P.aeadDec mk ad ct).isSome
      pure (fA, (chalSt.1, chalSt.2.1, chalSt.2.2 || fA)) := by
  rcases chalSt with ⟨keys, chal, w⟩; dsimp only at hKey hNotChal
  unfold tryForgeMuQ haMuFull haMuImpl aeadMuIntKey
  simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
    QueryImpl.add_apply_inr, hAd, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_get, StateT.run_pure, hNotChal, hKey, pure_bind]
  cases P.aeadDec mk ad ct <;> simp

private structure MonAMuRel {S : Setup} (P : Primitives)
    (mSt : AuthM5MonAState S) (muSt : AuthM5MuAState S) (chalSt : AeadMuIntState) : Prop where
  mst_eq    : muSt.mst = stripMonAMst P mSt.mst
  forged_eq : mSt.forgedA = chalSt.2.2
  valid     : ValidAuthM5 S P mSt.mst
  prin      : PrinInvM5 P mSt.mst
  keyInv    : MuAKeyInv mSt.mst muSt chalSt.1 chalSt.2.1
    (fun s mk => mk = s.deriveMessageKeys)
    (fun k omk => match omk with
      | some mk => mSt.mst.mkSaltCache.find? (fun e => e.1 == k) = some (k, mk)
      | none    => mSt.mst.mkSaltCache.find? (fun e => e.1 == k) = none)

private theorem authM5SendStep_g4_eq_prepare {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) :
    authM5SendStep .g4_fn S P sid u bundle m0 m1 mst =
      (prepareAuthM5SendPure false false P sid u bundle m0 m1 mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, mst)
        | some p =>
          let mstPers : AuthM5State S :=
            { mst with hyb := { mst.hyb with base :=
                { mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } }
          if p.isIdealSend then
            sampleBytes32 >>= fun mkSeed => sampleBytes32 >>= fun ck1_1 =>
            match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
            | none => pure (.noneResp, mstPers)
            | some (_, spqrSalt?, pqMsg) =>
              let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqMsg
              sampleMessageKeys80 >>= fun mk =>
              pure (p.finish mkSeed ck1_1 spqrSalt? pqMsg mk ad (P.aeadEnc mk ad p.msgPlain) mst)
          else
            match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
            | none => pure (.noneResp, mstPers)
            | some (_, spqrSalt?, pqMsg) =>
              let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqMsg
              let mk := P.deriveMsgKeys (P.chainKdfSeed p.ck1_0) spqrSalt?
              pure (p.finish (P.chainKdfSeed p.ck1_0) (P.chainKdfNext p.ck1_0) spqrSalt? pqMsg mk ad
                (P.aeadEnc mk ad p.msgPlain) mst)) := by
  unfold authM5SendStep prepareAuthM5SendPure PreparedAuthM5Send.finish
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases (m0.length != m1.length); swap; · simp only [↓reduceIte, pure_bind]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases mst.hyb.base.usedSendSessions.contains sid; swap; · simp only [↓reduceIte, pure_bind]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp only [pure_bind]
  | some _ =>
    dsimp only; cases findHonestPrincipal P mst.hyb.base.principals bundle.ikB
    on_goal 2 => rename_i pp; rcases pp with ⟨_, ⟨_, _, _, _, corr⟩⟩; dsimp only; cases corr
    all_goals (
      cases m0 != m1 <;> (
        simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
        try (
          cases (!koskBundleOk P mst.hyb.base.principals mst.hyb.base.spkBundles mst.hyb.base.opkEntries mst.hyb.base.advKeys bundle)
          swap; · simp only [↓reduceIte, pure_bind]
          simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
          refine bind_congr fun _ => bind_congr fun kemCoins => bind_congr fun _ => bind_congr fun _ => ?_
          cases (!(P.sigVerify (resolveSigPk P mst.hyb.base.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P mst.hyb.base.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig))
          swap; · simp only [↓reduceIte, pure_bind]
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases P.kemEncaps bundle.pqspkB kemCoins with
          | none => simp only [pure_bind]
          | some _ =>
            simp only [Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.true_and,
              Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
            try cases (checkBundleSpkHonIdeal P mst.hyb.base.principals mst.hyb.base.spkBundles bundle &&
              (checkBundleProvenanceExact P mst.hyb.base.principals mst.hyb.base.spkBundles
                mst.hyb.base.opkEntries bundle).2.2)
            all_goals (
              simp only [AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend, AuthM5Stage.idealFreshAead,
                Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                sampleSendDrKeyPure, sampleSendRkPure, bind_assoc, pure_bind]
              repeat' (refine bind_congr fun _ => ?_)
              cases P.spqrInitSend _ _ with
              | none => rfl
              | some _ =>
                dsimp only; try (refine bind_congr fun _ => ?_); try simp only [pure_bind]
                rw [finishAuthM5SendNoP_eq P]))))

private theorem authM5MonAStep_recv_eq_prepare {S : Setup} (P : Primitives)
    (q : AuthQuery S) (mSt : AuthM5MonAState S)
    (hRecv : isAuthRecvQuery (.inr q)) :
    let prep? := match q with
      | .recvOPK k j o msg => prepareAuthM5RecvOPKPure false P k j o msg mSt.mst
      | .recvNoOPK k j l msg => prepareAuthM5RecvNoOPKPure false P k j l msg mSt.mst
      | _ => none
    authM5MonAStep S P q mSt =
      match prep? with
      | none => pure (.noneResp, mSt)
      | some p =>
        evalAuthM5MonARecvSchedule P { mSt.mst with hyb := p.hstDec }
          p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun (schedRes, fA) =>
        let (resp, mst') := p.tag.finishPure false P schedRes
        pure (resp, { mst := mst', forgedA := mSt.forgedA || fA }) := by
  cases q with
  | recvOPK k j ol msg | recvNoOPK k j ol msg =>
    unfold authM5MonAStep; dsimp only
    first | unfold prepareAuthM5RecvOPKPure | unfold prepareAuthM5RecvNoOPKPure
    dsimp only; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    iterate 3 (split; · rfl)
    cases mSt.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with | none => rfl | some pk =>
    rcases pk with ⟨_, _⟩
    cases mSt.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with | none => rfl | some pb =>
    rcases pb with ⟨_, bE⟩
    try (
      cases mSt.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, ol.val))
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

private theorem monAMu_send_cpl {S : Setup} (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (mSt : AuthM5MonAState S) (muSt : AuthM5MuAState S) (chalSt : AeadMuIntState)
    (hR : MonAMuRel P mSt muSt chalSt)
    (sid : SessionId S) (hSid : IsSendSessionId S sid)
    (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) :
    Cpl (fun b a => b.1 = a.1 ∧ MonAMuRel P a.2 b.2.1 b.2.2)
      ((simulateQ (haMuFull P) (sendMuABody S sid u bundle m0 m1 muSt)).run chalSt >>= fun z =>
        pure (z.1.1, (z.1.2, z.2)))
      (authM5SendStep .g4_fn S P sid u bundle m0 m1 mSt.mst >>= fun (resp, mst') =>
        pure (resp, { mSt with mst := mst' })) := by
  rw [simulateQ_sendMuABody_eq P (haMuFull P) (haMuFull_inl P) muSt chalSt mSt.mst hR.mst_eq hR.valid,
    authM5SendStep_g4_eq_prepare, bind_assoc]
  refine Cpl_same _ fun p? hp? => ?_
  cases p? with
  | none => simp only [pure_bind]; exact Cpl_pure ⟨rfl, hR⟩
  | some p =>
    obtain ⟨hPSid, hNotUsed, hGood⟩ := prepareAuthM5SendPure_goodAd P hP sid u bundle m0 m1 mSt.mst hR.prin _ hp? p rfl
    have hPers : MonAMuRel P
        { mSt with mst := { mSt.mst with hyb := { mSt.mst.hyb with base :=
            { mSt.mst.hyb.base with roCache := p.roCache', rootRoCache := p.rootRoCache' } } } }
        { muSt with mst := stripMonAMst P _ } chalSt :=
      ⟨rfl, hR.forged_eq, hR.valid.withCaches _ _ _ _, hR.prin, hR.keyInv.of_eq rfl rfl (fun _ _ h => h)⟩
    have hFinP : ∀ isId mkSeed ck1_1 s? pq mk ad ct,
        let mst' := (p.finish mkSeed ck1_1 s? pq mk ad ct mSt.mst).2
        p.isIdealSend = isId → ValidAuthM5 S P mst' ∧ PrinInvM5 P mst' ∧ mst'.mkSaltCache = mSt.mst.mkSaltCache :=
      fun isId _ _ _ _ _ _ _ hI => by
        unfold PreparedAuthM5Send.finish; rw [hI]
        exact ⟨by rw [finishAuthM5SendNoP_eq P, hPSid]; exact hR.valid.finishSend sid hSid hNotUsed ..,
          by unfold finishAuthM5SendNoP; split_ifs <;> exact hR.prin,
          by unfold finishAuthM5SendNoP; split_ifs <;> rfl⟩
    dsimp only; cases hId : p.isIdealSend
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => simp only [pure_bind]; exact Cpl_pure ⟨rfl, hPers⟩
      | some sp =>
        simp only [pure_bind]; obtain ⟨hV', hP', hM'⟩ := hFinP false _ _ sp.2.1 sp.2.2 _ _ _ hId
        exact Cpl_pure ⟨rfl, ⟨rfl, hR.forged_eq, hV', hP',
          (hR.keyInv.finishNonIdealSend p hId _ _ sp.2.1 sp.2.2 _ _ _ _).of_eq rfl rfl fun _ ov h0 => by
            rw [hM']; cases ov <;> exact h0⟩⟩
    · simp only [↓reduceIte, bind_assoc]
      refine Cpl_same sampleBytes32 fun mkSeed _ => Cpl_same sampleBytes32 fun ck1_1 _ => ?_
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => simp only [pure_bind]; exact Cpl_pure ⟨rfl, hPers⟩
      | some sp =>
        rcases sp with ⟨_, spqrSalt?, pqMsg⟩; dsimp only
        set ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqMsg
        have hAdGood : goodFirstMsgAD ad = true := hGood hId pqMsg
        have hFresh := hR.keyInv.fresh_ge muSt.nextKey le_rfl
        have hEncRun :
            (simulateQ (haMuFull P) (encOnceMuQ muSt.nextKey ad p.msgPlain)).run chalSt = sampleMessageKeys80 >>= fun mk =>
              let ct := P.aeadEnc mk ad p.msgPlain
              pure (some ct, ((muSt.nextKey, mk) :: chalSt.1, (muSt.nextKey, (ad, ct)) :: chalSt.2.1, chalSt.2.2)) := by
          rcases chalSt with ⟨keys, chal, w⟩; dsimp only at hFresh
          unfold encOnceMuQ haMuFull haMuImpl aeadMuIntKey
          simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
            QueryImpl.add_apply_inr, hAdGood, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
            monadLift_self, hFresh.1, hFresh.2, bind_assoc, pure_bind]
        rw [hEncRun]; simp only [bind_assoc]
        refine Cpl_same sampleMessageKeys80 fun mk _ => ?_; simp only [pure_bind]
        obtain ⟨hV', hP', hM'⟩ := hFinP true mkSeed ck1_1 spqrSalt? pqMsg mk ad (P.aeadEnc mk ad p.msgPlain) hId
        have hK := hR.keyInv.finishIdealSend p hId (hPSid ▸ hNotUsed) mkSeed ck1_1 spqrSalt? pqMsg
          mk ad (P.aeadEnc mk ad p.msgPlain) mk (stripMonAMst P (p.finish mkSeed ck1_1 spqrSalt? pqMsg mk ad (P.aeadEnc mk ad p.msgPlain) mSt.mst).2)
          (fun _ _ h => h.symm)
        have hStp := finishAuthM5SendNoP_stripMonA P p true mkSeed ck1_1 spqrSalt? pqMsg dummyMsgKeysA mk ad
          (P.aeadEnc mk ad p.msgPlain) mSt.mst (fun _ => rfl) (by simp)
        simp only [PreparedAuthM5Send.finish, hId] at hV' hP' hM' hK ⊢; rw [hStp]
        exact Cpl_pure ⟨rfl, ⟨rfl, hR.forged_eq, hV', hP', hK.of_eq rfl rfl fun _ ov h0 => by rw [hM']; cases ov <;> exact h0⟩⟩

private theorem monAMu_recv_cpl {S : Setup} (P : Primitives)
    (mSt : AuthM5MonAState S) (muSt : AuthM5MuAState S) (chalSt : AeadMuIntState)
    (hR : MonAMuRel P mSt muSt chalSt)
    (p : PreparedAuthM5Recv S) (hAd : goodFirstMsgAD p.ad = true)
    (hFlds : PrepRecvFields P mSt.mst p)
    (hTagV : ∀ schedRes, ValidAuthM5 S P (p.tag.finishPure false P schedRes).2) :
    Cpl (fun b a => b.1 = a.1 ∧ MonAMuRel P a.2 b.2.1 b.2.2)
      ((simulateQ (haMuFull P)
          (evalAuthM5MonARecvScheduleMuPrim muSt (stripMonAPrep P p) >>= fun (schedRes, saltKeys', nextKey') =>
            embedPrimMu ((stripMonAPrep P p).tag.finishPrim false schedRes) >>= fun (resp, mst') =>
            pure (resp, { mst := mst', sendKeys := muSt.sendKeys, saltKeys := saltKeys', nextKey := nextKey' }))).run chalSt >>= fun z =>
        pure (z.1.1, (z.1.2, z.2)))
      (evalAuthM5MonARecvSchedule P { mSt.mst with hyb := p.hstDec }
          p.kEntry p.bEntry p.opkPk? p.secrets p.msg >>= fun (schedRes, fA) =>
        let (resp, mst') := p.tag.finishPure false P schedRes
        pure (resp, { mst := mst', forgedA := mSt.forgedA || fA })) := by
  have hUnch : ∀ opt rc rrc irc fA (chalSt' : AeadMuIntState),
      chalSt'.1 = chalSt.1 → chalSt'.2.1 = chalSt.2.1 → (mSt.forgedA || fA) = chalSt'.2.2 →
      let r := p.tag.finishPure false P (opt, rc, rrc, irc, mSt.mst.mkSaltCache)
      Cpl (fun b a => b.1 = a.1 ∧ MonAMuRel P a.2 b.2.1 b.2.2)
        (pure (r.1, ({ muSt with mst := stripMonAMst P r.2 }, chalSt')))
        (pure (r.1, { mst := r.2, forgedA := mSt.forgedA || fA })) := fun opt rc rrc irc fA chalSt' hK hC hF =>
    Cpl_pure ⟨rfl,
      { mst_eq := rfl, forged_eq := hF, valid := hTagV _,
        prin := fun e he => by rw [hFlds.tagPrin _] at he; exact hR.prin e he,
        keyInv := by
          rw [hK, hC]
          exact hR.keyInv.of_eq (hFlds.tagUsed _) (hFlds.tagIdeal _)
            (PSk' := fun k omk => match omk with
              | some mk => (p.tag.finishPure false P (opt, rc, rrc, irc, mSt.mst.mkSaltCache)).2.mkSaltCache.find? (fun e => e.1 == k) = some (k, mk)
              | none    => (p.tag.finishPure false P (opt, rc, rrc, irc, mSt.mst.mkSaltCache)).2.mkSaltCache.find? (fun e => e.1 == k) = none)
            fun k ov h0 => by cases ov <;> (rw [hFlds.tagMkc _]; exact h0) }⟩
  have hUnch0 : ∀ opt rc rrc irc,
      let r := p.tag.finishPure false P (opt, rc, rrc, irc, mSt.mst.mkSaltCache)
      Cpl (fun b a => b.1 = a.1 ∧ MonAMuRel P a.2 b.2.1 b.2.2)
        (pure (r.1, ({ muSt with mst := stripMonAMst P r.2 }, chalSt)))
        (pure (r.1, { mst := r.2, forgedA := mSt.forgedA || false })) := fun opt rc rrc irc =>
    hUnch opt rc rrc irc false chalSt rfl rfl (by simpa using hR.forged_eq)
  rw [simulateQ_recvMuABody_eq P (haMuFull P) (haMuFull_inl P) muSt chalSt mSt.mst hR.mst_eq hR.valid p hFlds]
  unfold evalAuthM5MonARecvSchedule; dsimp only
  rw [hFlds.hstBase, hFlds.hstIdeal, ← hFlds.matched, ← hFlds.dhEq, ← hFlds.adEq]
  cases hM : p.matchedSess? with
  | some s =>
    dsimp only; rw [← hFlds.sameEph s hM]; cases p.sameEph
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
      exact Cpl_same _ fun x _ => by simpa only [pure_bind] using hUnch0 none _ _ x.2
    · simp only [↓reduceIte]
      cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => simpa only [pure_bind] using hUnch0 none _ _ _
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only; cases sameSaltKey spqrSalt? s.spqrSalt?
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]
          set effSalt := effectiveHkdfSaltBytes spqrSalt?
          have hSk := hR.keyInv.salt_map (s.sid, effSalt)
          cases hLk : muSt.saltKeys.lookup (s.sid, effSalt) with
          | some idx =>
            rw [hLk] at hSk; rcases hSk with ⟨hChalNone, mk, hKeyEq, hFind⟩
            unfold evalMkSaltCache; rw [hFind]
            simp only [pure_bind, haMuFull_tryForgeMuQ_some_run P idx p.ad p.msg.aeadCt chalSt mk hAd (by rw [hChalNone]; rfl) hKeyEq]
            exact hUnch none _ _ _ _ _ rfl rfl (by rw [hR.forged_eq])
          | none =>
            rw [hLk] at hSk; have hFr := hR.keyInv.fresh_ge muSt.nextKey le_rfl
            have hNeNone : (none == some (p.ad, p.msg.aeadCt)) = false := rfl
            have hTryRun : (simulateQ (haMuFull P) (tryForgeMuQ muSt.nextKey p.ad p.msg.aeadCt)).run chalSt =
                sampleMessageKeys80 >>= fun mk =>
                  let fA := (P.aeadDec mk p.ad p.msg.aeadCt).isSome
                  pure (fA, ((muSt.nextKey, mk) :: chalSt.1, chalSt.2.1, chalSt.2.2 || fA)) := by
              rcases chalSt with ⟨keys, chal, w⟩; dsimp only at hFr
              unfold tryForgeMuQ haMuFull haMuImpl aeadMuIntKey
              simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
                QueryImpl.add_apply_inr, hAd, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, StateT.run_monadLift,
                monadLift_self, hFr.1, hFr.2, hNeNone, bind_assoc, pure_bind]
              exact bind_congr fun mk => by cases P.aeadDec mk p.ad p.msg.aeadCt <;> simp
            unfold evalMkSaltCache; rw [hSk, hTryRun]; simp only [bind_assoc]
            refine Cpl_same sampleMessageKeys80 fun mk _ => ?_; simp only [pure_bind]
            rw [show stripMonAMst P (p.tag.finishPure false P (none, mSt.mst.hyb.base.roCache, mSt.mst.hyb.base.rootRoCache,
                mSt.mst.idealRootCache, mSt.mst.mkSaltCache)).2 = stripMonAMst P (p.tag.finishPure false P (none,
                mSt.mst.hyb.base.roCache, mSt.mst.hyb.base.rootRoCache, mSt.mst.idealRootCache,
                ((s.sid, effSalt), mk) :: mSt.mst.mkSaltCache)).2 by cases p.tag <;> rfl]
            exact Cpl_pure ⟨by cases p.tag <;> rfl, ⟨rfl, by rw [hR.forged_eq], hTagV _,
              fun e he => by rw [hFlds.tagPrin _] at he; exact hR.prin e he,
              hR.keyInv.addSaltKey (hFlds.tagUsed _) (hFlds.tagIdeal _) (s.sid, effSalt) mk _
                (by rw [hFlds.tagMkc _]; simp) (fun k0 hkNe ov h0 => by
                  rw [hFlds.tagMkc _]; dsimp only; simp only [List.find?_cons, beq_false_of_ne (Ne.symm hkNe)]
                  cases ov <;> exact h0)⟩⟩
        · simp only [↓reduceIte]; cases hRep : (p.ad == s.ad && p.msg.aeadCt == s.aeadCt)
          · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
            obtain ⟨idx, mk, hIdxS, hIdxK, hIdxC, rfl⟩ :=
              hR.keyInv.ideal_map s (List.mem_of_find?_eq_some (hFlds.matched.symm.trans hM))
            rw [hIdxS]; dsimp only
            rw [haMuFull_tryForgeMuQ_some_run P idx p.ad p.msg.aeadCt chalSt s.deriveMessageKeys hAd
              (by rw [hIdxC]; exact beq_false_of_ne (fun hEq => by
                injection hEq with hPair; injection hPair with h1 h2; simp [h1, h2] at hRep)) hIdxK, pure_bind]
            exact hUnch none _ _ _ _ _ rfl rfl (by rw [hR.forged_eq])
          · simpa only [↓reduceIte, pure_bind] using hUnch0 _ _ _ _
  | none =>
    simp only [evalHkdfOrRo, evalRootKdfOrRo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
    refine Cpl_same _ fun ⟨_, roCache'⟩ _ => Cpl_same _ fun ⟨⟨_, _⟩, rootRoCache'⟩ _ => ?_
    rw [hFlds.uncEq]
    cases findHonestPrincipal P mSt.mst.hyb.base.principals p.msg.hdr.ikAPk
    on_goal 2 =>
      rename_i ps; rcases ps with ⟨_, ⟨_, _, _, _, corr⟩⟩; dsimp only; cases corr
      · simp only [Bool.not_false, ↓reduceIte]; exact hUnch0 _ roCache' rootRoCache' _
    all_goals (
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases P.spqrInitRecv _ p.msg.pqRatchetMsg with
      | none => exact hUnch0 _ roCache' rootRoCache' _
      | some _ => dsimp only; cases P.aeadDec _ p.ad p.msg.aeadCt <;> exact hUnch0 _ roCache' rootRoCache' _)

private theorem evalDist_monA_eq_aeadMuIntCtxtExp (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[runAuthM5MonA S P A.1] = 𝒟[aeadMuIntCtxtExp P (aeadMuIntReductionAuthM5_A S b A)] := by
  rw [ha_exp_eq]; unfold runAuthM5MonA aeadMuIntReductionAuthM5_A; dsimp only
  rw [simulateQ_bind, StateT.run_bind, cImpl_unifMu_run P (haMuFull P) (haMuFull_inl P), bind_map_left, bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  rw [simulateQ_bind, StateT.run_bind, simulateQ_runWithMuStep_gen P (haMuFull P) (haMuFull_inl P),
    bind_map_left, bind_assoc]
  simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  have hCpl := Cpl_simulateQ
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MuAState S × AeadMuIntState) ProbComp) +
      (fun q => StateT.mk fun s =>
        (simulateQ (haMuFull P) (stepAuthM5MuAPrim S q s.1)).run s.2 >>= fun z =>
          pure (z.1.1, (z.1.2, z.2))))
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonAState S) ProbComp) +
      pqxdhAuthM5MonAImpl S P)
    (fun p mSt => MonAMuRel P mSt p.1 p.2)
    (fun t ⟨muSt, chalSt⟩ mSt hR => by
      rcases t with n | gq
      · simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
          StateT.run_monadLift, monadLift_self]
        exact Cpl_same ($ᵗ Fin (n + 1)) fun _ _ => Cpl_pure ⟨rfl, hR⟩
      · change Cpl (fun b a => b.1 = a.1 ∧ MonAMuRel P a.2 b.2.1 b.2.2)
          ((simulateQ (haMuFull P) (stepAuthM5MuAPrim S gq muSt)).run chalSt >>= fun z => pure (z.1.1, (z.1.2, z.2)))
          (authM5MonAStep S P gq mSt)
        cases gq with
        | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
          unfold authM5MonAStep stepAuthM5MuAPrim authM5Step; dsimp only
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; split
          · simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact Cpl_pure ⟨rfl, hR⟩
          · refine monAMu_send_cpl P hP mSt muSt chalSt hR _ ?_ u bundle m0 m1; trivial
        | recvOPK k j ol msg | recvNoOPK k j ol msg =>
          unfold stepAuthM5MuAPrim; dsimp only
          rw [authM5MonAStep_recv_eq_prepare P]; swap; · simp [isAuthRecvQuery]
          dsimp only
          rw [simulateQ_stepAuthM5MuAPrim_recv_aux P (haMuFull P) (haMuFull_inl P) muSt chalSt _ _ (by
            first
            | rw [hR.mst_eq, simulateQ_prepareAuthM5RecvOPKPrim false S P k j ol msg (stripMonAMst P mSt.mst)
                (stripMonAMst_valid P mSt.mst hR.valid) (stripMonAMst_adv P mSt.mst), prepareAuthM5RecvOPKPure_strip]
            | rw [hR.mst_eq, simulateQ_prepareAuthM5RecvNoOPKPrim false S P k j ol msg (stripMonAMst P mSt.mst)
                (stripMonAMst_valid P mSt.mst hR.valid) (stripMonAMst_adv P mSt.mst), prepareAuthM5RecvNoOPKPure_strip])]
          split; · exact Cpl_pure ⟨rfl, hR⟩
          rename_i p hP'
          have hSpec : p.tag.hstDec = p.hstDec ∧ ValidAuthM5 S P { hyb := p.hstDec } ∧ PrepRecvFields P mSt.mst p := by
            first
            | exact let ⟨hT, hVP⟩ := prepareAuthM5RecvOPKPure_valid false P k j ol msg mSt.mst hR.valid hP'
                    ⟨hT, hVP, prepareAuthM5RecvOPKPure_fields_m5 false P k j ol msg mSt.mst hP'⟩
            | exact let ⟨hT, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j ol msg mSt.mst hR.valid hP'
                    ⟨hT, hVP, prepareAuthM5RecvNoOPKPure_fields_m5 false P k j ol msg mSt.mst hP'⟩
          exact monAMu_recv_cpl P mSt muSt chalSt hR p (hSpec.2.2.goodAd hP.toWellFormedPrimitivesδ hR.prin) hSpec.2.2
            fun r => authM5RecvTag_finishPure_preserves_valid false P p.tag r (hSpec.1 ▸ hSpec.2.1)
        | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
        | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
          unfold authM5MonAStep; dsimp only
          rw [simulateQ_stepAuthM5MuAPrim_other P (haMuFull P) (haMuFull_inl P) muSt chalSt mSt.mst hR.mst_eq _
            ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩]
          refine Cpl_same _ fun x hx => ?_
          have hF := authM5Step_other_fields P _ mSt.mst
            ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hR.prin x hx
          exact Cpl_pure ⟨rfl, ⟨rfl, hR.forged_eq,
            authM5Step_other_preserves_valid .g4_fn false P _ mSt.mst
              ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hR.valid x hx,
            hF.1, hR.keyInv.of_eq hF.2.1 hF.2.2.1 (fun _ ov h0 => by cases ov <;> (rw [hF.2.2.2]; exact h0))⟩⟩)
    A.1.run (AuthM5MuAState.empty S secb, ([], [], false)) (AuthM5MonAState.empty S secb)
    { mst_eq := rfl, forged_eq := rfl, valid := validAuthM5_empty S P secb, prin := fun _ h => (by cases h),
      keyInv := ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ => ⟨rfl, rfl⟩,
        fun _ h => (by cases h), fun _ => rfl⟩ }
  exact (hCpl (fun b => pure b.2.2.2.2) (fun a => pure a.2.forgedA) (fun _ _ h => by rw [h.2.forged_eq])).symm

/-! ## Section 5: Telescoping `runAuthM5MonA` through `prfW` up to the all-random last hybrid -/

theorem aeadMuIntCtxt_monA_le_sum_prfW (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (𝒟[runAuthM5MonA S P A.1] {true}).toReal ≤
      ∑ r ∈ Finset.range S.N_sess_tot,
        ((𝒟[prfW P true (aeadMuIntReductionAuthM5_A S b A) r] {true}).toReal -
         (𝒟[prfW P false (aeadMuIntReductionAuthM5_A S b A) r] {true}).toReal) +
      if 0 < S.N_sess_tot then
        gProb P false (fun r => r ≤ S.N_sess_tot - 1) unifTag (aeadMuIntReductionAuthM5_A S b A)
      else 0 := by
  set B := aeadMuIntReductionAuthM5_A S b A
  rw [show (𝒟[runAuthM5MonA S P A.1] {true}).toReal = AeadMuIntCtxt P B by
    unfold AeadMuIntCtxt; rw [evalDist_monA_eq_aeadMuIntCtxtExp S P hP b A]]
  rcases Nat.eq_zero_or_pos S.N_sess_tot with h0 | hPos
  · simp only [h0, Finset.range_zero, Finset.sum_empty, lt_irrefl, ↓reduceIte, add_zero]
    exact aeadMuIntCtxt_zero P B (aeadMuIntReductionAuthM5_A_bounded S b A) h0
  · simp only [hPos, ↓reduceIte]
    obtain ⟨n, hn⟩ : ∃ n, S.N_sess_tot = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hPos).symm⟩
    have h0' : AeadMuIntCtxt P B ≤ (𝒟[prfW P true B 0] {true}).toReal := by
      rw [prfW_eq_gProb]
      exact (aeadMuIntCtxt_le_gProb_allReal' P hP.toWellFormedPrimitivesδ B goodFirstMsgAD
        macAdGood_goodFirstMsgAD (fun _ h => h) (aeadMuIntReductionAuthM5_A_disciplined S P hP b A)).trans
        (gProb_unif_le_hmac P hP.toWellFormedPrimitivesδ B 0 (fun _ => False) (fun _ => by simp))
    have hTel := prf_telescope (fun j => (𝒟[prfW P true B j] {true}).toReal)
      (fun j => (𝒟[prfW P false B j] {true}).toReal) n fun j _ => by
        rw [prfW_eq_gProb, prfW_eq_gProb, gProb_rf_eq_unif]
        exact gProb_unif_le_hmac P hP.toWellFormedPrimitivesδ B (j + 1) (fun r => r ≤ j) (fun _ => Nat.lt_succ_iff.symm)
    have hLast : (𝒟[prfW P false B n] {true}).toReal = gProb P false (fun r => r ≤ S.N_sess_tot - 1) unifTag B := by
      rw [prfW_eq_gProb, gProb_rf_eq_unif, hn, Nat.add_sub_cancel]
    rw [← hLast, hn]; linarith

end Proofs.SignalPqxdh.Security

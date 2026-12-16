/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5SlotBase -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5MkSend -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.SaltKey
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5: Recv-Side `PrfChainKey`, `PrfMsgKeys`, and Global MK-Table Sum Swap

Completes the recv-side PRF hops on top of `runAuthM5SlotHalt` (`Auth1KeyM5SlotBase.lean`):

- **Section 1 (`PrfChainKey` recv reduction):** `prfCkRecvReductionAuth1Key` and
  `sum_slotHalt_real_sub_idealCk_le`, switching the target slot's `mkSeed` from
  `P.chainKdfSeed ck` (`realCkSeedDist P`) to uniform `sampleBytes32`.
- **Section 2 (`PrfMsgKeys` recv reduction):** `prfMkRecvReductionAuth1Key` and
  `sum_slotHalt_idealCk_sub_idealMk_le`, switching the target slot's message keys
  `P.deriveMsgKeys mkSeed spqrSalt?` to lazy uniform `MessageKeys` indexed by
  `effectiveHkdfSaltBytes spqrSalt?`.
- **Section 3 (Unhalt + Global MK-Table Sum Swap):** `runAuthM5GlobalMk`, `runAuthM5MkBirth`,
  `evalDist_slotHalt_idealMk_eq_globalMk`, `evalDist_mkBirth_eq_globalMk`,
  `sum_slotHalt_idealMk_le_sum_mkBirth`, and the assembled bound `authM5_monB_unifSend_le`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh hiding primQ embedUnif embedPrim

namespace Proofs.SignalPqxdh.Security

/-! ## Section 0: Shared `AuthM5SlotState` caching and validity helpers -/

/-- Caches `P.pow8` in `advKeys` inside `AuthM5SlotState`. -/
@[expose] def cacheAuthAdvKeysSlot {S : Setup} (P : Primitives) (sSt : AuthM5SlotState S) :
    AuthM5SlotState S :=
  { sSt with mst := cacheAuthAdvKeysM5 P sSt.mst }

@[simp] theorem cacheAuthAdvKeysSlot_empty (S : Setup) (P : Primitives) (secb : Bool) :
    cacheAuthAdvKeysSlot P (AuthM5SlotState.empty S secb) = AuthM5SlotState.empty S secb := by
  simp [cacheAuthAdvKeysSlot, AuthM5SlotState.empty, cacheAuthAdvKeysM5, AuthM5State.empty,
    AuthHybridState.empty, AuthState.empty]

private theorem evalRootKdfRoPure_eq_orRo (P : Primitives) :
    AuthSubHops1to3.evalRootKdfRoPure = evalRootKdfOrRo true P := by
  funext c r d
  unfold AuthSubHops1to3.evalRootKdfRoPure evalRootKdfOrRo
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem evalHkdfRoPure_eq_orRo (P : Primitives) :
    AuthSubHops1to3.evalHkdfRoPure = evalHkdfOrRo true P := by
  funext c s
  unfold AuthSubHops1to3.evalHkdfRoPure evalHkdfOrRo
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem authM5RecvTag_mapHst_lengths {S : Setup} (P : Primitives)
    (tag : AuthM5RecvTag S) (hstDec : AuthHybridState S)
    (hTag : tag.hstDec = hstDec) (hVP : ValidAuthM5 S P { hyb := hstDec }) :
    let fH : AuthHybridState S → AuthHybridState S := fun h =>
      { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
    (tag.mapHst fH).hstDec.base.principals.length ≤ S.N_dh ∧
    (tag.mapHst fH).hstDec.base.sentOPKEvents.length ≤ S.N_dh ∧
    (tag.mapHst fH).hstDec.base.sentNoOPKEvents.length ≤ S.N_dh := by
  intro fH
  have h1 : hstDec.base.principals.length ≤ S.N_dh := hVP.principals_le
  have h2 : hstDec.base.sentOPKEvents.length ≤ S.N_dh := le_trans hVP.sentOPK_le hVP.usedSend_le
  have h3 : hstDec.base.sentNoOPKEvents.length ≤ S.N_dh := le_trans hVP.sentNoOPK_le hVP.usedSend_le
  rw [← hTag] at h1 h2 h3
  cases tag <;> exact ⟨h1, h2, h3⟩

private theorem evalAuthM5SlotHaltRecvSchedule_valid {S : Setup} (P : Primitives)
    (mode : SlotTargetMode) (cSlot : Nat) (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S)
    (hTag : p.tag.hstDec = p.hstDec) (hVP : ValidAuthM5 S P { hyb := p.hstDec }) :
    ∀ r? ∈ support (evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p),
      match r? with
      | none => True
      | some (schedRes, _, _, _, _, _, _) => ValidAuthM5 S P (p.tag.finishPure false P schedRes).2 := by
  intro r? hr?
  cases r? with
  | none => trivial
  | some r =>
    rcases r with ⟨schedRes, _, _, _, _, _, _⟩
    exact authM5RecvTag_finishPure_preserves_valid false P p.tag schedRes (by rw [hTag]; exact hVP)

theorem authM5SlotHaltStep_preserves_valid (mode : SlotTargetMode) (S : Setup) (P : Primitives)
    (cSlot : Nat) (q : AuthQuery S) (sSt : AuthM5SlotState S) (hV : ValidAuthM5 S P sSt.mst) :
    ∀ x ∈ support (authM5SlotHaltStep mode S P cSlot q sSt), ValidAuthM5 S P x.2.mst := by
  intro x hx; unfold authM5SlotHaltStep at hx
  split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hV
  have hSend : ∀ sid (_ : IsSendSessionId S sid) u bundle m0 m1,
      x ∈ support (prepareAuthM5SendPure false false P sid u bundle m0 m1 sSt.mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, sSt)
        | some p =>
          if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then pure (.noneResp, { sSt with halted := true })
          else finishUnifSendPure P p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
            pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })) → ValidAuthM5 S P x.2.mst := by
    intro sid hIs u bundle m0 m1 hy; rcases MonadAttach.mem_support_bind.mp hy with ⟨p?, hp?, hy⟩
    cases p? with
    | none => simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact hV
    | some p =>
      dsimp only at hy; split at hy; · simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact hV
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy; rcases hy with ⟨r, hr, rfl⟩
      have ⟨hSid, hFresh⟩ := prepareAuthM5SendPure_notUsed false false P sid u bundle m0 m1 sSt.mst hp?
      exact finishUnifSendPure_valid P p sSt.mst sSt.nonB2RootKeys hV (hSid ▸ hIs) (hSid ▸ hFresh) r hr
  have hRecv : ∀ p? : Option (PreparedAuthM5Recv S),
      (∀ p, p? = some p → p.tag.hstDec = p.hstDec ∧ ValidAuthM5 S P { hyb := p.hstDec }) →
      x ∈ support (match p? with
        | none => pure (AuthResponse.noneResp, sSt)
        | some p => evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p >>= fun res? =>
          match res? with
          | none => pure (AuthResponse.noneResp, { sSt with halted := true })
          | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
            pure ((p.tag.finishPure false P schedRes).1, {
              mst := (p.tag.finishPure false P schedRes).2, nonB2RootKeys := nonB2', bornKeys := born',
              targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
              halted := false, forgedSlot := sSt.forgedSlot || fS })) → ValidAuthM5 S P x.2.mst := by
    intro p? hVP hq; cases p? with
    | none => simp only [support_pure, Set.mem_singleton_iff] at hq; subst hq; exact hV
    | some p =>
      obtain ⟨hTag, hV'⟩ := hVP p rfl; rcases MonadAttach.mem_support_bind.mp hq with ⟨r?, hr?, hq⟩
      have hR := evalAuthM5SlotHaltRecvSchedule_valid P mode cSlot sSt p hTag hV' r? hr?
      cases r? <;> (simp only [support_pure, Set.mem_singleton_iff] at hq; subst hq; first | exact hV | exact hR)
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only at hx; split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hV
    exact hSend _ (by trivial) u bundle m0 m1 hx
  | recvOPK k j o msg => exact hRecv _ (fun _ hp => prepareAuthM5RecvOPKPure_valid false P k j o msg sSt.mst hV hp) hx
  | recvNoOPK k j l msg => exact hRecv _ (fun _ hp => prepareAuthM5RecvNoOPKPure_valid false P k j l msg sSt.mst hV hp) hx
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | revealDhSecrets =>
    dsimp only at hx
    try (split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hV)
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx; rcases hx with ⟨r, hr, rfl⟩
    exact authM5Step_other_preserves_valid .g4_fn false P _ sSt.mst ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩ hV r hr

private theorem simulateQ_liftTarget_unit {ι α : Type} {Spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl Spec ProbComp) (oa : OracleComp Spec α) (st : Unit) :
    (simulateQ (impl.liftTarget (StateT Unit ProbComp)) oa).run st =
      (·, st) <$> simulateQ impl oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp only [simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q mx ih =>
    simp only [simulateQ_bind, StateT.run_bind, map_bind, simulateQ_query, OracleSpec.query_def,
      OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
      StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
    exact bind_congr fun x => ih x

/-- Unified parameterized receive schedule covering both `PrimBaseSpec` (`Ck`) and
    `PrimBaseSpec + prfMsgKeysSpec` (`Mk`) reductions. -/
private def slotHaltBKeyGen {ι : Type} {Spec : OracleSpec.{0, 0} ι} {S : Setup}
    (liftP : ∀ {α : Type}, OracleComp PrimBaseSpec α → OracleComp Spec α)
    (evalHit : AuthM5SlotState S → DRKey → PreparedAuthM5Recv S → OracleComp Spec Bool)
    (evalBirth : DRKey → PreparedAuthM5Recv S → OracleComp Spec Bool)
    (birthMs : Option Bytes) (cSlot : Nat) (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S)
    (bk : BKey S) (drKey : DRKey) (rc : List (Bytes × DRKey)) :
    OracleComp Spec (Option (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) ×
      Option (BKey S) × Option Bytes × List (List.Vector UInt8 32 × MessageKeys) × Bool)) :=
  let mst := sSt.mst; let st := p.hstDec.base
  let evalOther (born' : List (BKey S)) := match bk with
    | .inl (sid, dh) =>
      liftP (embedUnif (evalIdealRootCache mst.idealRootCache sid dh)) >>= fun (_, irc') =>
      pure (some ((none, rc, st.rootRoCache, irc', mst.mkSaltCache),
        sSt.nonB2RootKeys, born', sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
    | .inr (rk, dh) =>
      liftP (embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache rk dh)) >>= fun (_, rrc') =>
      pure (some ((none, rc, rrc', mst.idealRootCache, mst.mkSaltCache),
        sSt.nonB2RootKeys, born', sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
  if sSt.bornKeys.contains bk then
    if sSt.targetKey? == some bk then
      evalHit sSt drKey p >>= fun fS =>
      pure (some ((none, rc, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
        sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, fS))
    else evalOther sSt.bornKeys
  else
    let bornKeys' := bk :: sSt.bornKeys
    if sSt.bornKeys.length == cSlot then
      liftP (embedUnif sampleBytes32) >>= fun r =>
      let (rrc', irc') := match bk with
        | .inl k1 => (st.rootRoCache, (k1, (r, [])) :: mst.idealRootCache)
        | .inr k2 => ((k2, (r, [])) :: st.rootRoCache, mst.idealRootCache)
      evalBirth drKey p >>= fun fS =>
      pure (some ((none, rc, rrc', irc', mst.mkSaltCache),
        sSt.nonB2RootKeys, bornKeys', some bk, birthMs, sSt.targetMkCache, fS))
    else evalOther bornKeys'

private def slotHaltRecvSchedGen {ι : Type} {Spec : OracleSpec.{0, 0} ι} {S : Setup}
    (liftP : ∀ {α : Type}, OracleComp PrimBaseSpec α → OracleComp Spec α)
    (evalHit : AuthM5SlotState S → DRKey → PreparedAuthM5Recv S → OracleComp Spec Bool)
    (evalBirth : DRKey → PreparedAuthM5Recv S → OracleComp Spec Bool)
    (birthMs : Option Bytes) (cSlot : Nat) (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    OracleComp Spec (Option (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) ×
      Option (BKey S) × Option Bytes × List (List.Vector UInt8 32 × MessageKeys) × Bool)) :=
  let mst := sSt.mst; let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      liftP (primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg)) >>= fun sp? =>
      match sp? with
      | none =>
        pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure (some ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        else
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
    else slotHaltBKeyGen liftP evalHit evalBirth birthMs cSlot sSt p (.inl (s.sid, p.dhRatchet)) drKey st.roCache
  | none =>
    liftP (embedUnif (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets)) >>= fun (drKey, roCache') =>
    if p.isUncorruptedHonestSender then
      if sSt.nonB2RootKeys.contains drKey.rootKey then
        liftP (embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet)) >>= fun (_, rrc') =>
        pure (some ((none, roCache', rrc', mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      else slotHaltBKeyGen liftP evalHit evalBirth birthMs cSlot sSt p (.inr (drKey.rootKey, p.dhRatchet)) drKey roCache'
    else
      if isTargetB2RootKey sSt.targetKey? drKey.rootKey then pure none
      else
        liftP (embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet)) >>= fun ((rk1, ck1_0), rootRoCache') =>
        let nonB2' := drKey.rootKey :: sSt.nonB2RootKeys
        liftP (primQ (.chainKdfSeed ck1_0)) >>= fun (mkSeed : Bytes) =>
        liftP (primQ (.chainKdfNext ck1_0)) >>= fun (ck1_1 : Bytes) =>
        liftP (primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg)) >>= fun (sp? : Option (Bytes × Option Bytes)) =>
        match sp? with
        | none =>
          pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        | some (_, spqrSalt?) =>
          liftP (primQ (.deriveMsgKeys mkSeed spqrSalt?)) >>= fun (mk : MessageKeys) =>
          liftP (primQ (.aeadDec mk p.ad p.msg.aeadCt)) >>= fun (dec? : Option Bytes) =>
          match dec? with
          | none =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
          | some pt =>
            pure (some ((some (drKey, rk1, ck1_1, pt),
              roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))

/-- Unified per-query step covering both `prfCkRecvStepPrim` and `prfMkRecvStepChal`. -/
private def slotHaltStepGen {ι : Type} {Spec : OracleSpec.{0, 0} ι} (S : Setup)
    (liftP : ∀ {α : Type}, OracleComp PrimBaseSpec α → OracleComp Spec α)
    (evalHit : AuthM5SlotState S → DRKey → PreparedAuthM5Recv S → OracleComp Spec Bool)
    (evalBirth : DRKey → PreparedAuthM5Recv S → OracleComp Spec Bool)
    (birthMs : Option Bytes) (cSlot : Nat) (q : AuthQuery S) (sSt : AuthM5SlotState S) :
    OracleComp Spec (AuthResponse × AuthM5SlotState S) :=
  if sSt.halted then pure (.noneResp, sSt)
  else
    let sendBody (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) :=
      liftP (prepareAuthM5SendPrim false false S sid u bundle m0 m1 sSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
          pure (.noneResp, { sSt with halted := true })
        else
          liftP (finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
          pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })
    let recvBody (prep : OracleComp PrimBaseSpec (Option (PreparedAuthM5Recv S))) :=
      liftP prep >>= fun p? =>
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        slotHaltRecvSchedGen liftP evalHit evalBirth birthMs cSlot sSt p >>= fun res? =>
        match res? with
        | none => pure (.noneResp, { sSt with halted := true })
        | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
          liftP (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
          pure (resp, {
            mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
            targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
            halted := false, forgedSlot := sSt.forgedSlot || fS })
    match q with
    | .sendOPK u i bundle m0 m1 => if bundle.opkB?.isNone then pure (.noneResp, sSt) else sendBody (.sendOPK u i) u bundle m0 m1
    | .sendNoOPK u i bundle m0 m1 => if bundle.opkB?.isSome then pure (.noneResp, sSt) else sendBody (.sendNoOPK u i) u bundle m0 m1
    | .recvOPK k j o msg => recvBody (prepareAuthM5RecvOPKPrim false S k j o msg sSt.mst)
    | .recvNoOPK k j l msg => recvBody (prepareAuthM5RecvNoOPKPrim false S k j l msg sSt.mst)
    | .roRootQuery rk dh =>
      if isTargetB2RootKey sSt.targetKey? rk then pure (.noneResp, { sSt with halted := true })
      else
        liftP (stepAuthM5OtherPrim false S (.roRootQuery rk dh) sSt.mst) >>= fun (resp, mst') =>
        pure (resp, { sSt with mst := mst', nonB2RootKeys := rk :: sSt.nonB2RootKeys })
    | q_other =>
      liftP (stepAuthM5OtherPrim false S q_other sSt.mst) >>= fun (resp, mst') =>
      pure (resp, { sSt with mst := mst' })

/-- Unified simulation theorem proving BOTH `simulateQ_prfCkRecvStepPrim` and
    `simulateQ_prfMkRecvStepChal_{real,ideal}` in one parameterized sweep. -/
private theorem simulateQ_slotHaltStep_gen {ι : Type} {Spec : OracleSpec.{0, 0} ι} {σ : Type}
    (S : Setup) (P : Primitives) (mode : SlotTargetMode)
    (liftP : ∀ {α : Type}, OracleComp PrimBaseSpec α → OracleComp Spec α)
    (evalHit : AuthM5SlotState S → DRKey → PreparedAuthM5Recv S → OracleComp Spec Bool)
    (evalBirth : DRKey → PreparedAuthM5Recv S → OracleComp Spec Bool)
    (birthMs : Option Bytes) (msMap : Option Bytes → Option Bytes)
    (mkcMap : List (List.Vector UInt8 32 × MessageKeys) → List (List.Vector UInt8 32 × MessageKeys))
    (stOf : List (List.Vector UInt8 32 × MessageKeys) → σ)
    (impl : QueryImpl Spec (StateT σ ProbComp))
    (hLiftP : ∀ {α : Type} (c : OracleComp PrimBaseSpec α) (st : σ),
      (simulateQ impl (liftP c)).run st = (·, st) <$> simulateQ (primBaseImpl P) c)
    (cSlot : Nat) (q : AuthQuery S) (sSt : AuthM5SlotState S) (hV : ValidAuthM5 S P sSt.mst)
    (msBirth : Option Bytes) (hBirthEq : sampleSlotBirthMkSeed mode = pure msBirth)
    (hBirthMs : msMap msBirth = birthMs)
    (hForgedHit : ∀ drKey (p : PreparedAuthM5Recv S),
      let fH : AuthHybridState S → AuthHybridState S := fun h =>
        { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
      sSt.targetKey?.isSome = true →
      (fun r => ((r.1, mkcMap sSt.targetMkCache), r.2)) <$>
        (simulateQ impl (evalHit
          { cacheAuthAdvKeysSlot P sSt with
            targetMkSeed? := msMap sSt.targetMkSeed?,
            targetMkCache := mkcMap sSt.targetMkCache } drKey
          { p with hstDec := fH p.hstDec, tag := p.tag.mapHst fH })).run (stOf sSt.targetMkCache) =
      (fun r => ((r.1, mkcMap r.2), stOf r.2)) <$>
        evalSlotTargetForged P mode drKey p sSt.targetMkSeed? sSt.targetMkCache)
    (hForgedBirth : ∀ drKey (p : PreparedAuthM5Recv S),
      let fH : AuthHybridState S → AuthHybridState S := fun h =>
        { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
      (fun r => ((r.1, mkcMap sSt.targetMkCache), r.2)) <$>
        (simulateQ impl (evalBirth drKey
          { p with hstDec := fH p.hstDec, tag := p.tag.mapHst fH })).run (stOf sSt.targetMkCache) =
      (fun r => ((r.1, mkcMap r.2), stOf r.2)) <$>
        evalSlotTargetForged P mode drKey p msBirth sSt.targetMkCache) :
    let proj : AuthM5SlotState S → AuthM5SlotState S × σ := fun st =>
      ({ cacheAuthAdvKeysSlot P st with
         targetMkSeed? := msMap st.targetMkSeed?,
         targetMkCache := mkcMap st.targetMkCache }, stOf st.targetMkCache)
    (fun y => (y.1.1, (y.1.2, y.2))) <$>
      (simulateQ impl (slotHaltStepGen S liftP evalHit evalBirth birthMs cSlot q (proj sSt).1)).run (proj sSt).2 =
    Prod.map id proj <$> authM5SlotHaltStep mode S P cSlot q sSt := by
  intro proj
  let SchedOut := AuthM5RecvScheduleRes S × List Bytes × List (BKey S) ×
    Option (BKey S) × Option Bytes × List (List.Vector UInt8 32 × MessageKeys) × Bool
  let mapOut : Option SchedOut → Option SchedOut × σ := fun r? =>
    match r? with
    | none => (none, stOf sSt.targetMkCache)
    | some (sr, nb, bk, tk, ms, mkc, fS) => (some (sr, nb, bk, tk, msMap ms, mkcMap mkc, fS), stOf mkc)
  have hUnifSim : ∀ {α : Type} (u : ProbComp α) (k1 k2 : α → Option SchedOut),
      (∀ x, (k1 x, stOf sSt.targetMkCache) = mapOut (k2 x)) →
      (simulateQ impl (liftP (embedUnif u) >>= fun x => pure (k1 x))).run (stOf sSt.targetMkCache) =
      mapOut <$> (u >>= fun x => pure (k2 x)) := by
    intro α u k1 k2 hk
    rw [simulateQ_bind, StateT.run_bind, hLiftP, simulateQ_embedUnif, bind_map_left, map_bind]
    exact bind_congr fun x => by simp [simulateQ_pure, StateT.run_pure, hk x]
  have hForgedLift : ∀ (c : OracleComp Spec Bool) (drKey : DRKey) (p' : PreparedAuthM5Recv S)
      (ms? msOut : Option Bytes) (sr : AuthM5RecvScheduleRes S) (nb : List Bytes)
      (bk : List (BKey S)) (tk : Option (BKey S)),
      (fun r => ((r.1, mkcMap sSt.targetMkCache), r.2)) <$> (simulateQ impl c).run (stOf sSt.targetMkCache) =
      (fun r => ((r.1, mkcMap r.2), stOf r.2)) <$> evalSlotTargetForged P mode drKey p' ms? sSt.targetMkCache →
      (simulateQ impl (c >>= fun fS =>
        pure (some (sr, nb, bk, tk, msMap msOut, mkcMap sSt.targetMkCache, fS)))).run (stOf sSt.targetMkCache) =
      mapOut <$> (evalSlotTargetForged P mode drKey p' ms? sSt.targetMkCache >>= fun (fS, mkc') =>
        pure (some (sr, nb, bk, tk, msOut, mkc', fS))) := by
    intro c drKey p' ms? msOut sr nb bk tk hF
    have hL : (simulateQ impl (c >>= fun fS =>
          pure (some (sr, nb, bk, tk, msMap msOut, mkcMap sSt.targetMkCache, fS)))).run (stOf sSt.targetMkCache) =
        (fun x : (Bool × List (List.Vector UInt8 32 × MessageKeys)) × σ =>
          (some (sr, nb, bk, tk, msMap msOut, x.1.2, x.1.1), x.2)) <$>
          ((fun r => ((r.1, mkcMap sSt.targetMkCache), r.2)) <$> (simulateQ impl c).run (stOf sSt.targetMkCache)) := by
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
    rw [hL, hF]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp, mapOut]
  have hRecvSched : ∀ (p : PreparedAuthM5Recv S),
      let fH : AuthHybridState S → AuthHybridState S := fun h =>
        { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
      let pC : PreparedAuthM5Recv S := { p with hstDec := fH p.hstDec, tag := p.tag.mapHst fH }
      (simulateQ impl (slotHaltRecvSchedGen liftP evalHit evalBirth birthMs cSlot (proj sSt).1 pC)).run (proj sSt).2 =
      mapOut <$> evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p := by
    intro p fH pC
    have hBKeySim : ∀ (bk : BKey S) (drKey : DRKey) (rc : List (Bytes × DRKey)),
        (simulateQ impl (slotHaltBKeyGen liftP evalHit evalBirth birthMs cSlot (proj sSt).1 pC bk drKey rc)).run (stOf sSt.targetMkCache) =
        mapOut <$> evalSlotHaltBKeyStep P mode cSlot sSt p bk drKey rc := by
      intro bk drKey rc; unfold slotHaltBKeyGen evalSlotHaltBKeyStep; dsimp only [proj, pC, fH, cacheAuthAdvKeysSlot, cacheAuthAdvKeysM5]
      by_cases hC : sSt.bornKeys.contains bk = true
      · simp only [hC, ↓reduceIte]
        by_cases hIsTk : (sSt.targetKey? == some bk) = true
        · simp only [hIsTk, ↓reduceIte]
          exact hForgedLift _ drKey p sSt.targetMkSeed? sSt.targetMkSeed? _ _ _ _ (hForgedHit drKey p (by rw [beq_iff_eq.mp hIsTk]; rfl))
        · simp only [Bool.eq_false_iff.mpr hIsTk, Bool.false_eq_true, ↓reduceIte]
          cases bk <;> (simp only [evalRootKdfRoPure_eq_orRo P, bind_assoc, pure_bind]; exact hUnifSim _ _ _ fun _ => rfl)
      · simp only [Bool.eq_false_iff.mpr hC, Bool.false_eq_true, ↓reduceIte]
        by_cases hLen : (sSt.bornKeys.length == cSlot) = true
        · simp only [hLen, ↓reduceIte]; rw [hBirthEq, ← hBirthMs, simulateQ_bind, StateT.run_bind, hLiftP, simulateQ_embedUnif, bind_map_left, map_bind]
          refine bind_congr fun _ => ?_; rw [pure_bind]; exact hForgedLift _ drKey p msBirth msBirth _ _ _ _ (hForgedBirth drKey p)
        · simp only [Bool.eq_false_iff.mpr hLen, Bool.false_eq_true, ↓reduceIte]
          cases bk <;> (simp only [evalRootKdfRoPure_eq_orRo P, bind_assoc, pure_bind]; exact hUnifSim _ _ _ fun _ => rfl)
    unfold slotHaltRecvSchedGen evalAuthM5SlotHaltRecvSchedule
    cases p.matchedSess? with
    | some s =>
      dsimp only; cases p.sameEph
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hBKeySim (.inl (s.sid, p.dhRatchet)) s.drKey p.hstDec.base.roCache
      · dsimp only [proj, pC, fH, cacheAuthAdvKeysSlot, cacheAuthAdvKeysM5]
        simp only [↓reduceIte]
        rw [simulateQ_bind, StateT.run_bind, hLiftP, simulateQ_primQ_spqrInitRecv_m5, map_pure, pure_bind]
        cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with | none => simp [mapOut] | some _ => dsimp only; split_ifs <;> simp [mapOut]
    | none =>
      dsimp only; rw [show pC.hstDec.base.roCache = p.hstDec.base.roCache from rfl,
        evalHkdfRoPure_eq_orRo P, simulateQ_bind, StateT.run_bind, hLiftP, simulateQ_embedUnif, bind_map_left, map_bind]
      refine bind_congr fun ⟨drKey, roCache'⟩ => ?_
      cases p.isUncorruptedHonestSender
      · dsimp only [proj, pC, fH, cacheAuthAdvKeysSlot, cacheAuthAdvKeysM5]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hTk : isTargetB2RootKey sSt.targetKey? drKey.rootKey = true
        · simp [hTk, mapOut]
        · simp only [Bool.eq_false_iff.mpr hTk, Bool.false_eq_true, ↓reduceIte, evalRootKdfRoPure_eq_orRo P]
          rw [simulateQ_bind, StateT.run_bind, hLiftP, simulateQ_embedUnif, bind_map_left, map_bind]
          refine bind_congr fun ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩ => ?_
          rw [simulateQ_bind, StateT.run_bind, hLiftP, simulateQ_primQ_chainKdfSeed_m5, map_pure, pure_bind,
            simulateQ_bind, StateT.run_bind, hLiftP, simulateQ_primQ_chainKdfNext_m5, map_pure, pure_bind,
            simulateQ_bind, StateT.run_bind, hLiftP, simulateQ_primQ_spqrInitRecv_m5, map_pure, pure_bind]
          cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp [mapOut]
          | some sp =>
            rcases sp with ⟨_, spqrSalt?⟩; dsimp only
            rw [simulateQ_bind, StateT.run_bind, hLiftP, simulateQ_primQ_deriveMsgKeys_m5, map_pure, pure_bind,
              simulateQ_bind, StateT.run_bind, hLiftP, simulateQ_primQ_aeadDec_m5, map_pure, pure_bind]
            cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) p.ad p.msg.aeadCt <;> simp [mapOut]
      · simp only [↓reduceIte]
        by_cases hNB : sSt.nonB2RootKeys.contains drKey.rootKey = true
        · dsimp only [proj, pC, fH, cacheAuthAdvKeysSlot, cacheAuthAdvKeysM5]
          simp only [hNB, ↓reduceIte, evalRootKdfRoPure_eq_orRo P]; exact hUnifSim _ _ _ fun _ => rfl
        · have hNBF : (proj sSt).1.nonB2RootKeys.contains drKey.rootKey = false := Bool.eq_false_iff.mpr hNB
          simp only [hNBF, Bool.eq_false_iff.mpr hNB, Bool.false_eq_true, ↓reduceIte]
          exact hBKeySim (.inr (drKey.rootKey, p.dhRatchet)) drKey roCache'
  unfold slotHaltStepGen authM5SlotHaltStep
  have hVC : ValidAuthM5 S P (cacheAuthAdvKeysM5 P sSt.mst) :=
    ⟨hV.validEc, hV.sess_le, hV.ideal_le, hV.sentOPK_le, hV.sentNoOPK_le, hV.validKem⟩
  have hAdvC : ValidAdvKeysPow8 P (cacheAuthAdvKeysM5 P sSt.mst).hyb.base.advKeys :=
    validAdvKeysPow8_cacheAuthAdvKeysM5 P sSt.mst
  have hRecvCont : ∀ (p : PreparedAuthM5Recv S), p.tag.hstDec = p.hstDec → ValidAuthM5 S P { hyb := p.hstDec } →
      let fH : AuthHybridState S → AuthHybridState S := fun h =>
        { h with base := { h.base with advKeys := h.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }
      let pC : PreparedAuthM5Recv S := { p with hstDec := fH p.hstDec, tag := p.tag.mapHst fH }
      (fun y => (y.1.1, (y.1.2, y.2))) <$>
        (simulateQ impl
          (slotHaltRecvSchedGen liftP evalHit evalBirth birthMs cSlot (proj sSt).1 pC >>= fun res? =>
            match res? with
            | none => pure (.noneResp, { (proj sSt).1 with halted := true })
            | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
              liftP (pC.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
              pure (resp, ({
                mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
                targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
                halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S)))).run (stOf sSt.targetMkCache) =
      Prod.map id proj <$>
        (evalAuthM5SlotHaltRecvSchedule P mode cSlot sSt p >>= fun res? =>
          match res? with
          | none => pure (.noneResp, { sSt with halted := true })
          | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
            let (resp, mst') := p.tag.finishPure false P schedRes
            pure (resp, ({
              mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
              targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
              halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S))) := by
    intro p hTag hVP fH pC
    rw [simulateQ_bind, StateT.run_bind, hRecvSched p, bind_map_left, map_bind, map_bind]
    refine bind_congr fun res? => ?_
    cases res? with
    | none => simp [proj, mapOut, cacheAuthAdvKeysSlot]
    | some r =>
      rcases r with ⟨schedRes, nonB2', born', tk', ms', mkc', fS⟩; dsimp only [mapOut]
      obtain ⟨hP', hS1', hS2'⟩ := authM5RecvTag_mapHst_lengths P p.tag p.hstDec hTag hVP
      rw [simulateQ_bind, StateT.run_bind, hLiftP,
        simulateQ_authM5RecvTag_finishPrim false P _ schedRes hP' hS1' hS2',
        map_pure, pure_bind, simulateQ_pure, StateT.run_pure,
        authM5RecvTag_finishPure_cache false P p.tag schedRes]
      simp [proj, cacheAuthAdvKeysSlot]
  by_cases hH : sSt.halted = true
  · simp [proj, cacheAuthAdvKeysSlot, hH]
  · rw [ite_eq_right (by simpa [proj, cacheAuthAdvKeysSlot] using hH), ite_eq_right hH]
    cases q with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      dsimp only; split; · simp [proj, cacheAuthAdvKeysSlot]
      rw [simulateQ_bind, StateT.run_bind, hLiftP,
        show (proj sSt).1.mst = cacheAuthAdvKeysM5 P sSt.mst from rfl,
        simulateQ_prepareAuthM5SendPrim false false S P _ u bundle m0 m1 (cacheAuthAdvKeysM5 P sSt.mst) hVC hAdvC,
        prepareAuthM5SendPure_cache false false P _ u bundle m0 m1 sSt.mst, bind_map_left, map_bind, map_bind]
      refine bind_congr fun p? => ?_
      cases p? with
      | none => simp [proj, cacheAuthAdvKeysSlot]
      | some p =>
        dsimp only
        by_cases hT : (!p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey) = true
        · simp [proj, cacheAuthAdvKeysSlot, hT]
        · simp only [proj, cacheAuthAdvKeysSlot, hT, Bool.false_eq_true, ↓reduceIte]
          rw [simulateQ_bind, StateT.run_bind, hLiftP, simulateQ_finishUnifSendPrim, finishUnifSendPure_cache]
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp, simulateQ_pure, StateT.run_pure]; rfl
    | recvOPK k j o msg =>
      dsimp only; rw [simulateQ_bind, StateT.run_bind, hLiftP, show (proj sSt).1.mst = cacheAuthAdvKeysM5 P sSt.mst from rfl,
        simulateQ_prepareAuthM5RecvOPKPrim false S P k j o msg (cacheAuthAdvKeysM5 P sSt.mst) hVC hAdvC,
        map_pure, pure_bind, prepareAuthM5RecvOPKPure_cache false P k j o msg sSt.mst]
      cases hp : prepareAuthM5RecvOPKPure false P k j o msg sSt.mst with
      | none => simp [proj, cacheAuthAdvKeysSlot]
      | some p =>
        obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvOPKPure_valid false P k j o msg sSt.mst hV hp
        exact hRecvCont p hTag hVP
    | recvNoOPK k j l msg =>
      dsimp only; rw [simulateQ_bind, StateT.run_bind, hLiftP, show (proj sSt).1.mst = cacheAuthAdvKeysM5 P sSt.mst from rfl,
        simulateQ_prepareAuthM5RecvNoOPKPrim false S P k j l msg (cacheAuthAdvKeysM5 P sSt.mst) hVC hAdvC,
        map_pure, pure_bind, prepareAuthM5RecvNoOPKPure_cache false P k j l msg sSt.mst]
      cases hp : prepareAuthM5RecvNoOPKPure false P k j l msg sSt.mst with
      | none => simp [proj, cacheAuthAdvKeysSlot]
      | some p =>
        obtain ⟨hTag, hVP⟩ := prepareAuthM5RecvNoOPKPure_valid false P k j l msg sSt.mst hV hp
        exact hRecvCont p hTag hVP
    | roRootQuery rk _ =>
      dsimp only [proj, cacheAuthAdvKeysSlot]
      by_cases hT : isTargetB2RootKey sSt.targetKey? rk = true
      · simp [hT]
      · simp only [hT, Bool.false_eq_true, ↓reduceIte]
        rw [simulateQ_bind, StateT.run_bind, hLiftP, simulateQ_stepAuthM5OtherPrim false P .g4_fn _ sSt.mst ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp, simulateQ_pure, StateT.run_pure]; rfl
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
      dsimp only [proj, cacheAuthAdvKeysSlot]
      rw [simulateQ_bind, StateT.run_bind, hLiftP, simulateQ_stepAuthM5OtherPrim false P .g4_fn _ sSt.mst ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp, simulateQ_pure, StateT.run_pure]; rfl

/-! ## Section 1: Recv-side `PrfChainKey` reduction (`prfCkRecvReductionAuth1Key`) -/

/-- Evaluates target-slot AEAD forgery over `PrimBaseSpec` given `mkSeed`. -/
@[expose] def evalSlotTargetForgedPrim {S : Setup} (mkSeed : Bytes) (drKey : DRKey)
    (p : PreparedAuthM5Recv S) : OracleComp PrimBaseSpec Bool :=
  primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
  match sp? with
  | none => pure false
  | some (_, spqrSalt?) =>
    primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun mk =>
    primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun dec? =>
    pure dec?.isSome

private theorem simulateQ_evalSlotTargetForgedPrim {S : Setup} (P : Primitives)
    (mkSeed mkSeedChal : Bytes) (drKey : DRKey) (p : PreparedAuthM5Recv S)
    (mkSeed? : Option Bytes) (hEq : mkSeed?.getD [] = mkSeed)
    (mkCache : List (List.Vector UInt8 32 × MessageKeys)) :
    (·, mkCache) <$> simulateQ (primBaseImpl P) (evalSlotTargetForgedPrim mkSeed drKey p) =
      evalSlotTargetForged P (.eagerMkSeed mkSeedChal) drKey p mkSeed? mkCache := by
  unfold evalSlotTargetForgedPrim evalSlotTargetForged
  rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
  cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
  | none => simp
  | some sp =>
    rcases sp with ⟨_, spqrSalt?⟩; dsimp only
    rw [simulateQ_bind, simulateQ_primQ_deriveMsgKeys_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_aeadDec_m5, pure_bind, simulateQ_pure, map_pure, hEq]

/-- `PrimBaseSpec` receive schedule for `prfCkRecvStepPrim`. -/
@[expose] def evalAuthM5SlotHaltRecvSchedulePrim {S : Setup} (cSlot : Nat) (mkSeedChal : Bytes)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    OracleComp PrimBaseSpec (Option (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) ×
      Option (BKey S) × Option Bytes × List (List.Vector UInt8 32 × MessageKeys) × Bool)) :=
  let mst := sSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
      match sp? with
      | none =>
        pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure (some ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        else
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      if sSt.bornKeys.contains bk then
        if sSt.targetKey? == some bk then
          evalSlotTargetForgedPrim (sSt.targetMkSeed?.getD []) drKey p >>= fun fS =>
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, fS))
        else
          embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun (_, irc') =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      else
        let bornKeys' := bk :: sSt.bornKeys
        if sSt.bornKeys.length == cSlot then
          embedUnif sampleBytes32 >>= fun r =>
          let irc' := ((s.sid, p.dhRatchet), (r, [])) :: mst.idealRootCache
          evalSlotTargetForgedPrim mkSeedChal drKey p >>= fun fS =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, bornKeys', some bk, some mkSeedChal, sSt.targetMkCache, fS))
        else
          embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun (_, irc') =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, bornKeys', sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
  | none =>
    embedUnif (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets) >>= fun (drKey, roCache') =>
    if p.isUncorruptedHonestSender then
      if sSt.nonB2RootKeys.contains drKey.rootKey then
        embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun (_, rootRoCache') =>
        pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        if sSt.bornKeys.contains bk then
          if sSt.targetKey? == some bk then
            evalSlotTargetForgedPrim (sSt.targetMkSeed?.getD []) drKey p >>= fun fS =>
            pure (some ((none, roCache', st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, fS))
          else
            embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun (_, rootRoCache') =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        else
          let bornKeys' := bk :: sSt.bornKeys
          if sSt.bornKeys.length == cSlot then
            embedUnif sampleBytes32 >>= fun r =>
            let rootRoCache' := ((drKey.rootKey, p.dhRatchet), (r, [])) :: st.rootRoCache
            evalSlotTargetForgedPrim mkSeedChal drKey p >>= fun fS =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, bornKeys', some bk, some mkSeedChal, sSt.targetMkCache, fS))
          else
            embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun (_, rootRoCache') =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, bornKeys', sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
    else
      if isTargetB2RootKey sSt.targetKey? drKey.rootKey then
        pure none
      else
        embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet) >>= fun ((rk1, ck1_0), rootRoCache') =>
        let nonB2' := drKey.rootKey :: sSt.nonB2RootKeys
        primQ (.chainKdfSeed ck1_0) >>= fun (mkSeed : Bytes) =>
        primQ (.chainKdfNext ck1_0) >>= fun (ck1_1 : Bytes) =>
        primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg) >>= fun (sp? : Option (Bytes × Option Bytes)) =>
        match sp? with
        | none =>
          pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        | some (_, spqrSalt?) =>
          primQ (.deriveMsgKeys mkSeed spqrSalt?) >>= fun (mk : MessageKeys) =>
          primQ (.aeadDec mk p.ad p.msg.aeadCt) >>= fun (dec? : Option Bytes) =>
          match dec? with
          | none =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
          | some pt =>
            pure (some ((some (drKey, rk1, ck1_1, pt),
              roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))

/-- Per-query `PrimBaseSpec` step of `prfCkRecvReductionAuth1Key`. -/
@[expose] def prfCkRecvStepPrim (S : Setup) (cSlot : Nat) (mkSeedChal : Bytes)
    (q : AuthQuery S) (sSt : AuthM5SlotState S) :
    OracleComp PrimBaseSpec (AuthResponse × AuthM5SlotState S) :=
  if sSt.halted then pure (.noneResp, sSt)
  else match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, sSt)
    else
      prepareAuthM5SendPrim false false S (.sendOPK u i) u bundle m0 m1 sSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
          pure (.noneResp, { sSt with halted := true })
        else
          finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
          pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, sSt)
    else
      prepareAuthM5SendPrim false false S (.sendNoOPK u i) u bundle m0 m1 sSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
          pure (.noneResp, { sSt with halted := true })
        else
          finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
          pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    prepareAuthM5RecvOPKPrim false S k j o msg sSt.mst >>= fun p? =>
    match p? with
    | none => pure (.noneResp, sSt)
    | some p =>
      evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal sSt p >>= fun res? =>
      match res? with
      | none => pure (.noneResp, { sSt with halted := true })
      | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
        p.tag.finishPrim false schedRes >>= fun (resp, mst') =>
        pure (resp, {
          mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
          targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
          halted := false, forgedSlot := sSt.forgedSlot || fS })
  | .recvNoOPK k j l msg =>
    prepareAuthM5RecvNoOPKPrim false S k j l msg sSt.mst >>= fun p? =>
    match p? with
    | none => pure (.noneResp, sSt)
    | some p =>
      evalAuthM5SlotHaltRecvSchedulePrim cSlot mkSeedChal sSt p >>= fun res? =>
      match res? with
      | none => pure (.noneResp, { sSt with halted := true })
      | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
        p.tag.finishPrim false schedRes >>= fun (resp, mst') =>
        pure (resp, {
          mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
          targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
          halted := false, forgedSlot := sSt.forgedSlot || fS })
  | .roRootQuery rk dh =>
    if isTargetB2RootKey sSt.targetKey? rk then
      pure (.noneResp, { sSt with halted := true })
    else
      stepAuthM5OtherPrim false S (.roRootQuery rk dh) sSt.mst >>= fun (resp, mst') =>
      pure (resp, { sSt with mst := mst', nonB2RootKeys := rk :: sSt.nonB2RootKeys })
  | q_other =>
    stepAuthM5OtherPrim false S q_other sSt.mst >>= fun (resp, mst') =>
    pure (resp, { sSt with mst := mst' })

/-- Recv-side `PrfChainKey` reduction for Branch-B slots (`q_prf = 1`). -/
@[expose] def prfCkRecvReductionAuth1Key (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfCkAdv where
  dist := fun mkSeedChal _ck1_1Chal => do
    let cSlot ← embedUnif (sampleIndexRange S.N_recv_tot)
    let secb ← embedUnif ($ᵗ Bool)
    let (_, finalSt) ← runWithPrimStepM5
      (prfCkRecvStepPrim S cSlot mkSeedChal) A.1.run (AuthM5SlotState.empty S secb)
    pure finalSt.forgedSlot
  q_prf := 1
  q_prim := primQueryBudget S b

private theorem simulateQ_prfCkRecvStepPrim (S : Setup) (P : Primitives) (cSlot : Nat)
    (mkSeedChal : Bytes) (q : AuthQuery S) (sSt : AuthM5SlotState S)
    (hV : ValidAuthM5 S P sSt.mst) :
    simulateQ (primBaseImpl P)
      (prfCkRecvStepPrim S cSlot mkSeedChal q (cacheAuthAdvKeysSlot P sSt)) =
    Prod.map id (cacheAuthAdvKeysSlot P) <$>
      authM5SlotHaltStep (.eagerMkSeed mkSeedChal) S P cSlot q sSt := by
  have hEq : ∀ st, prfCkRecvStepPrim S cSlot mkSeedChal q st =
      slotHaltStepGen S id (fun st drKey p => evalSlotTargetForgedPrim (st.targetMkSeed?.getD []) drKey p)
        (evalSlotTargetForgedPrim mkSeedChal) (some mkSeedChal) cSlot q st := fun _ => by cases q <;> rfl
  have hG := simulateQ_slotHaltStep_gen S P (.eagerMkSeed mkSeedChal) id
    (fun st drKey p => evalSlotTargetForgedPrim (st.targetMkSeed?.getD []) drKey p)
    (evalSlotTargetForgedPrim mkSeedChal) (some mkSeedChal) id id (fun _ => ())
    ((primBaseImpl P).liftTarget (StateT Unit ProbComp))
    (fun c st => simulateQ_liftTarget_unit (primBaseImpl P) c st)
    cSlot q sSt hV (some mkSeedChal) rfl rfl
    (fun drKey p _ => by
      dsimp only [id_eq]; rw [simulateQ_liftTarget_unit]
      rw [show ∀ (h : AuthHybridState S) (t : AuthM5RecvTag S), evalSlotTargetForgedPrim (sSt.targetMkSeed?.getD []) drKey { p with hstDec := h, tag := t } = evalSlotTargetForgedPrim (sSt.targetMkSeed?.getD []) drKey p by intro _ _; simp only [evalSlotTargetForgedPrim]; congr 1; funext sp?; cases sp? <;> rfl]
      rw [← simulateQ_evalSlotTargetForgedPrim P _ mkSeedChal drKey p sSt.targetMkSeed? rfl sSt.targetMkCache, Functor.map_map, Functor.map_map])
    (fun drKey p => by
      dsimp only [id_eq]; rw [simulateQ_liftTarget_unit]
      rw [show ∀ (h : AuthHybridState S) (t : AuthM5RecvTag S), evalSlotTargetForgedPrim mkSeedChal drKey { p with hstDec := h, tag := t } = evalSlotTargetForgedPrim mkSeedChal drKey p by intro _ _; simp only [evalSlotTargetForgedPrim]; congr 1; funext sp?; cases sp? <;> rfl]
      rw [← simulateQ_evalSlotTargetForgedPrim P mkSeedChal mkSeedChal drKey p (some mkSeedChal) rfl sSt.targetMkCache, Functor.map_map, Functor.map_map])
  dsimp only [id_eq] at hG; rw [← hEq, simulateQ_liftTarget_unit] at hG
  have hProj := congrArg (Prod.map id Prod.fst <$> ·) hG
  simp only [Functor.map_map] at hProj
  change id <$> _ = Prod.map id (cacheAuthAdvKeysSlot P) <$> _ at hProj
  rw [id_map] at hProj; exact hProj

private theorem simulateQ_prfCkRecvReduction_dist (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (mkSeedChal ck1_1Chal : Bytes) :
    𝒟[simulateQ (primBaseImpl P) ((prfCkRecvReductionAuth1Key S b A).dist mkSeedChal ck1_1Chal)] =
      𝒟[sampleIndexRange S.N_recv_tot >>= fun cSlot =>
          runAuthM5SlotHalt (.eagerMkSeed mkSeedChal) S P A.1 cSlot] := by
  unfold prfCkRecvReductionAuth1Key runAuthM5SlotHalt; dsimp only
  rw [simulateQ_bind, simulateQ_embedUnif]
  apply OracleComp.evalDist_bind_congr_of_support; intro cSlot _
  rw [simulateQ_bind, simulateQ_embedUnif]
  apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool); intro secb _
  rw [simulateQ_bind, simulateQ_runWithPrimStepM5 P (prfCkRecvStepPrim S cSlot mkSeedChal)]
  simp only [simulateQ_pure]
  have hProj := evalDist_proj_inv_obs_m5
    (proj := cacheAuthAdvKeysSlot P)
    (Inv := fun sSt : AuthM5SlotState S => ValidAuthM5 S P sSt.mst)
    (impl1 := fun q => StateT.mk (authM5SlotHaltStep (.eagerMkSeed mkSeedChal) S P cSlot q))
    (impl2 := fun q => StateT.mk (fun s => simulateQ (primBaseImpl P) (prfCkRecvStepPrim S cSlot mkSeedChal q s)))
    (fun gq sSt hV => ⟨fun f => by
      simp only [StateT.run_mk, simulateQ_prfCkRecvStepPrim S P cSlot mkSeedChal gq sSt hV, bind_map_left]; rfl,
      authM5SlotHaltStep_preserves_valid (.eagerMkSeed mkSeedChal) S P cSlot gq sSt hV⟩)
    A.1.run (AuthM5SlotState.empty S secb) (validAuthM5_empty S P secb)
    (fun x => pure x.2.forgedSlot) (fun x => pure x.2.forgedSlot)
    (fun _ _ => rfl)
  simpa only [cacheAuthAdvKeysSlot_empty] using hProj

private theorem sum_sub_le_mul_of_div_abs (n : Nat) (hn : 0 < n) (a b : ℝ) :
    a - b ≤ (n : ℝ) * |a / (n : ℝ) - b / (n : ℝ)| := by
  have hNPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMul := mul_le_mul_of_nonneg_left (le_abs_self (a / (n : ℝ) - b / (n : ℝ))) (le_of_lt hNPos)
  have hEq : (n : ℝ) * (a / (n : ℝ) - b / (n : ℝ)) = a - b := by field_simp [ne_of_gt hNPos]
  linarith

/-- **Recv-side `PrfChainKey` bound:** switches the target slot's `mkSeed` from `realCkSeedDist P`
    to uniform `sampleBytes32` across all `S.N_recv_tot` slots. -/
theorem sum_slotHalt_real_sub_idealCk_le (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∑ cSlot ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5SlotHalt (.sampleMkSeed (realCkSeedDist P)) S P A.1 cSlot] {true}).toReal -
      ∑ cSlot ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5SlotHalt (.sampleMkSeed sampleBytes32) S P A.1 cSlot] {true}).toReal ≤
      (S.N_recv_tot : ℝ) * (PrfChainKey P (prfCkRecvReductionAuth1Key S b A)).toReal := by
  by_cases hN : S.N_recv_tot = 0
  · simp [hN]
  · have hPos : 0 < S.N_recv_tot := Nat.pos_of_ne_zero hN
    let fBranch : Bool → ProbComp Bool := fun bit =>
      if bit then do
        let ck ← sampleBytes32
        simulateQ (primBaseImpl P)
          ((prfCkRecvReductionAuth1Key S b A).dist (P.chainKdfSeed ck) (P.chainKdfNext ck))
      else do
        let r1 ← sampleBytes32
        let r2 ← sampleBytes32
        simulateQ (primBaseImpl P) ((prfCkRecvReductionAuth1Key S b A).dist r1 r2)
    have hExp : PrfChainKey P (prfCkRecvReductionAuth1Key S b A) =
        𝒟[do let bit ← $ᵗ Bool; let b' ← fBranch bit; return (b' == bit)].boolBias := by
      unfold PrfChainKey prfCkExp; congr 1
      apply OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool); intro bit _
      cases bit
      · simp only [fBranch, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
        rw [OracleComp.evalDist_bind_const sampleBytes32]
      · simp only [fBranch, ↓reduceIte, bind_assoc, pure_bind]
    have hTrue : 𝒟[fBranch true] =
        𝒟[sampleIndexRange S.N_recv_tot >>= fun cSlot =>
            runAuthM5SlotHalt (.sampleMkSeed (realCkSeedDist P)) S P A.1 cSlot] := by
      simp only [fBranch, ↓reduceIte]
      have h1 : 𝒟[sampleBytes32 >>= fun ck => simulateQ (primBaseImpl P)
            ((prfCkRecvReductionAuth1Key S b A).dist (P.chainKdfSeed ck) (P.chainKdfNext ck))] =
          𝒟[realCkSeedDist P >>= fun ms => sampleIndexRange S.N_recv_tot >>= fun cSlot =>
            runAuthM5SlotHalt (.eagerMkSeed ms) S P A.1 cSlot] := by
        unfold realCkSeedDist; simp only [bind_assoc, pure_bind]
        exact OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ (fun ck _ =>
          simulateQ_prfCkRecvReduction_dist S P b A (P.chainKdfSeed ck) (P.chainKdfNext ck))
      rw [h1, OracleComp.evalDist_bind_bind_swap (realCkSeedDist P) (sampleIndexRange S.N_recv_tot)]
      exact OracleComp.evalDist_bind_congr_of_support (sampleIndexRange S.N_recv_tot) _ _
        (fun cSlot _ => evalDist_slotEager_eq_slotHalt (realCkSeedDist P) S P A.1 cSlot)
    have hFalse : 𝒟[fBranch false] =
        𝒟[sampleIndexRange S.N_recv_tot >>= fun cSlot =>
            runAuthM5SlotHalt (.sampleMkSeed sampleBytes32) S P A.1 cSlot] := by
      simp only [fBranch, Bool.false_eq_true, ↓reduceIte]
      have h1 : 𝒟[sampleBytes32 >>= fun r1 => sampleBytes32 >>= fun r2 =>
            simulateQ (primBaseImpl P) ((prfCkRecvReductionAuth1Key S b A).dist r1 r2)] =
          𝒟[sampleBytes32 >>= fun r1 => sampleIndexRange S.N_recv_tot >>= fun cSlot =>
            runAuthM5SlotHalt (.eagerMkSeed r1) S P A.1 cSlot] := by
        apply OracleComp.evalDist_bind_congr_of_support sampleBytes32; intro r1 _
        rw [OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _
          (fun r2 _ => simulateQ_prfCkRecvReduction_dist S P b A r1 r2)]
        exact OracleComp.evalDist_bind_const sampleBytes32 _
      rw [h1, OracleComp.evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange S.N_recv_tot)]
      exact OracleComp.evalDist_bind_congr_of_support (sampleIndexRange S.N_recv_tot) _ _
        (fun cSlot _ => evalDist_slotEager_eq_slotHalt sampleBytes32 S P A.1 cSlot)
    have hBias := evalDist_bool_coin_eq_abs_sub fBranch
    rw [hTrue, hFalse,
      evalDist_sampleIndexRange_bind_true S.N_recv_tot hPos,
      evalDist_sampleIndexRange_bind_true S.N_recv_tot hPos] at hBias
    rw [hExp, hBias]; exact sum_sub_le_mul_of_div_abs S.N_recv_tot hPos _ _

/-! ## Section 2: Recv-side `PrfMsgKeys` reduction (`prfMkRecvReductionAuth1Key`) -/

/-- Evaluates target-slot AEAD forgery using the `prfMsgKeysSpec` challenger oracle. -/
@[expose] def evalSlotTargetForgedChal {S : Setup} (drKey : DRKey) (p : PreparedAuthM5Recv S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) Bool :=
  embedPrim (primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg)) >>= fun sp? =>
  match sp? with
  | none => pure false
  | some (_, spqrSalt?) =>
    mkChalQ (effectiveHkdfSaltBytes spqrSalt?) >>= fun mk =>
    embedPrim (primQ (.aeadDec mk p.ad p.msg.aeadCt)) >>= fun dec? =>
    pure dec?.isSome

/-- `PrimBaseSpec + prfMsgKeysSpec` receive schedule for `prfMkRecvStepChal`. -/
@[expose] def evalAuthM5SlotHaltRecvScheduleChal {S : Setup} (cSlot : Nat)
    (sSt : AuthM5SlotState S) (p : PreparedAuthM5Recv S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec)
      (Option (AuthM5RecvScheduleRes S × List Bytes × List (BKey S) ×
        Option (BKey S) × Option Bytes × List (List.Vector UInt8 32 × MessageKeys) × Bool)) :=
  let mst := sSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      embedPrim (primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg)) >>= fun sp? =>
      match sp? with
      | none =>
        pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure (some ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        else
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      if sSt.bornKeys.contains bk then
        if sSt.targetKey? == some bk then
          evalSlotTargetForgedChal drKey p >>= fun fS =>
          pure (some ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, fS))
        else
          embedPrim (embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet)) >>= fun (_, irc') =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      else
        let bornKeys' := bk :: sSt.bornKeys
        if sSt.bornKeys.length == cSlot then
          embedPrim (embedUnif sampleBytes32) >>= fun r =>
          let irc' := ((s.sid, p.dhRatchet), (r, [])) :: mst.idealRootCache
          evalSlotTargetForgedChal drKey p >>= fun fS =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, bornKeys', some bk, none, sSt.targetMkCache, fS))
        else
          embedPrim (embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet)) >>= fun (_, irc') =>
          pure (some ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
            sSt.nonB2RootKeys, bornKeys', sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
  | none =>
    embedPrim (embedUnif (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets)) >>= fun (drKey, roCache') =>
    if p.isUncorruptedHonestSender then
      if sSt.nonB2RootKeys.contains drKey.rootKey then
        embedPrim (embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet)) >>= fun (_, rootRoCache') =>
        pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        if sSt.bornKeys.contains bk then
          if sSt.targetKey? == some bk then
            evalSlotTargetForgedChal drKey p >>= fun fS =>
            pure (some ((none, roCache', st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, fS))
          else
            embedPrim (embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet)) >>= fun (_, rootRoCache') =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        else
          let bornKeys' := bk :: sSt.bornKeys
          if sSt.bornKeys.length == cSlot then
            embedPrim (embedUnif sampleBytes32) >>= fun r =>
            let rootRoCache' := ((drKey.rootKey, p.dhRatchet), (r, [])) :: st.rootRoCache
            evalSlotTargetForgedChal drKey p >>= fun fS =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, bornKeys', some bk, none, sSt.targetMkCache, fS))
          else
            embedPrim (embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet)) >>= fun (_, rootRoCache') =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              sSt.nonB2RootKeys, bornKeys', sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
    else
      if isTargetB2RootKey sSt.targetKey? drKey.rootKey then
        pure none
      else
        embedPrim (embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache drKey.rootKey p.dhRatchet)) >>= fun ((rk1, ck1_0), rootRoCache') =>
        let nonB2' := drKey.rootKey :: sSt.nonB2RootKeys
        embedPrim (primQ (.chainKdfSeed ck1_0)) >>= fun (mkSeed : Bytes) =>
        embedPrim (primQ (.chainKdfNext ck1_0)) >>= fun (ck1_1 : Bytes) =>
        embedPrim (primQ (.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg)) >>= fun (sp? : Option (Bytes × Option Bytes)) =>
        match sp? with
        | none =>
          pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
        | some (_, spqrSalt?) =>
          embedPrim (primQ (.deriveMsgKeys mkSeed spqrSalt?)) >>= fun (mk : MessageKeys) =>
          embedPrim (primQ (.aeadDec mk p.ad p.msg.aeadCt)) >>= fun (dec? : Option Bytes) =>
          match dec? with
          | none =>
            pure (some ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))
          | some pt =>
            pure (some ((some (drKey, rk1, ck1_1, pt),
              roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
              nonB2', sSt.bornKeys, sSt.targetKey?, sSt.targetMkSeed?, sSt.targetMkCache, false))

/-- Per-query step of `prfMkRecvReductionAuth1Key`. -/
@[expose] def prfMkRecvStepChal (S : Setup) (cSlot : Nat) (q : AuthQuery S)
    (sSt : AuthM5SlotState S) :
    OracleComp (PrimBaseSpec + prfMsgKeysSpec) (AuthResponse × AuthM5SlotState S) :=
  if sSt.halted then pure (.noneResp, sSt)
  else match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, sSt)
    else
      embedPrim (prepareAuthM5SendPrim false false S (.sendOPK u i) u bundle m0 m1 sSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
          pure (.noneResp, { sSt with halted := true })
        else
          embedPrim (finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
          pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, sSt)
    else
      embedPrim (prepareAuthM5SendPrim false false S (.sendNoOPK u i) u bundle m0 m1 sSt.mst) >>= fun p? =>
      match p? with
      | none => pure (.noneResp, sSt)
      | some p =>
        if !p.isIdealSend && isTargetB2RootKey sSt.targetKey? p.drKey.rootKey then
          pure (.noneResp, { sSt with halted := true })
        else
          embedPrim (finishUnifSendPrim p sSt.mst sSt.nonB2RootKeys) >>= fun (resp, mst', nonB2') =>
          pure (resp, { sSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    embedPrim (prepareAuthM5RecvOPKPrim false S k j o msg sSt.mst) >>= fun p? =>
    match p? with
    | none => pure (.noneResp, sSt)
    | some p =>
      evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p >>= fun res? =>
      match res? with
      | none => pure (.noneResp, { sSt with halted := true })
      | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
        embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
        pure (resp, {
          mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
          targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
          halted := false, forgedSlot := sSt.forgedSlot || fS })
  | .recvNoOPK k j l msg =>
    embedPrim (prepareAuthM5RecvNoOPKPrim false S k j l msg sSt.mst) >>= fun p? =>
    match p? with
    | none => pure (.noneResp, sSt)
    | some p =>
      evalAuthM5SlotHaltRecvScheduleChal cSlot sSt p >>= fun res? =>
      match res? with
      | none => pure (.noneResp, { sSt with halted := true })
      | some (schedRes, nonB2', born', tk', ms', mkc', fS) =>
        embedPrim (p.tag.finishPrim false schedRes) >>= fun (resp, mst') =>
        pure (resp, {
          mst := mst', nonB2RootKeys := nonB2', bornKeys := born',
          targetKey? := tk', targetMkSeed? := ms', targetMkCache := mkc',
          halted := false, forgedSlot := sSt.forgedSlot || fS })
  | .roRootQuery rk dh =>
    if isTargetB2RootKey sSt.targetKey? rk then
      pure (.noneResp, { sSt with halted := true })
    else
      embedPrim (stepAuthM5OtherPrim false S (.roRootQuery rk dh) sSt.mst) >>= fun (resp, mst') =>
      pure (resp, { sSt with mst := mst', nonB2RootKeys := rk :: sSt.nonB2RootKeys })
  | q_other =>
    embedPrim (stepAuthM5OtherPrim false S q_other sSt.mst) >>= fun (resp, mst') =>
    pure (resp, { sSt with mst := mst' })

/-- Recv-side `PrfMsgKeys` reduction for Branch-B slots. -/
@[expose] def prfMkRecvReductionAuth1Key (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : PrfMsgKeysAdv where
  run := do
    let cSlot ← embedPrim (embedUnif (sampleIndexRange S.N_recv_tot))
    let secb ← embedPrim (embedUnif ($ᵗ Bool))
    let (_, finalSt) ← runWithChalStepM5 (prfMkRecvStepChal S cSlot) A.1.run
      (AuthM5SlotState.empty S secb)
    pure finalSt.forgedSlot
  q_prf := S.N_recv_tot + 1
  q_prim := primQueryBudget S b

private theorem simulateQ_prfMkRecvStepChal_gen (S : Setup) (P : Primitives)
    (mode : SlotTargetMode) (mkcMap : List (List.Vector UInt8 32 × MessageKeys) → List
        (List.Vector UInt8 32 × MessageKeys))
    (chal : QueryImpl prfMsgKeysSpec (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp))
    (cSlot : Nat) (q : AuthQuery S) (sSt : AuthM5SlotState S) (hV : ValidAuthM5 S P sSt.mst)
    (msBirth : Option Bytes) (hBirthEq : sampleSlotBirthMkSeed mode = pure msBirth)
    (hForgedHit : ∀ drKey (p : PreparedAuthM5Recv S), sSt.targetKey?.isSome = true →
      (fun r => ((r.1, mkcMap sSt.targetMkCache), r.2)) <$>
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + chal)
          (evalSlotTargetForgedChal drKey p)).run sSt.targetMkCache =
      (fun r => ((r.1, mkcMap r.2), r.2)) <$>
        evalSlotTargetForged P mode drKey p sSt.targetMkSeed? sSt.targetMkCache)
    (hForgedBirth : ∀ drKey (p : PreparedAuthM5Recv S),
      (fun r => ((r.1, mkcMap sSt.targetMkCache), r.2)) <$>
        (simulateQ ((primBaseImpl P).liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + chal)
          (evalSlotTargetForgedChal drKey p)).run sSt.targetMkCache =
      (fun r => ((r.1, mkcMap r.2), r.2)) <$>
        evalSlotTargetForged P mode drKey p msBirth sSt.targetMkCache) :
    let fullImpl := (primBaseImpl P).liftTarget
        (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + chal
    let proj : AuthM5SlotState S → AuthM5SlotState S × List (List.Vector UInt8 32 × MessageKeys) :=
      fun st => ({ cacheAuthAdvKeysSlot P st with targetMkSeed? := none, targetMkCache := mkcMap st.targetMkCache },
                 st.targetMkCache)
    (fun y => (y.1.1, (y.1.2, y.2))) <$>
      (simulateQ fullImpl (prfMkRecvStepChal S cSlot q (proj sSt).1)).run (proj sSt).2 =
    Prod.map id proj <$> authM5SlotHaltStep mode S P cSlot q sSt := by
  have hEq : ∀ st, prfMkRecvStepChal S cSlot q st =
      slotHaltStepGen S embedPrim (fun _ => evalSlotTargetForgedChal) evalSlotTargetForgedChal none cSlot q st :=
    fun _ => by cases q <;> rfl
  have hG := simulateQ_slotHaltStep_gen S P mode embedPrim
    (fun _ => evalSlotTargetForgedChal) evalSlotTargetForgedChal none (fun _ => none) mkcMap id
    ((primBaseImpl P).liftTarget (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) + chal)
    (fun c st => simulateQ_embedPrim_stateT P chal c st)
    cSlot q sSt hV msBirth hBirthEq rfl
    (fun drKey p hSome => by
      dsimp only [id_eq]
      rw [show ∀ (h : AuthHybridState S) (t : AuthM5RecvTag S), evalSlotTargetForgedChal drKey { p with hstDec := h, tag := t } = evalSlotTargetForgedChal drKey p by intro _ _; simp only [evalSlotTargetForgedChal]; congr 1; funext sp?; cases sp? <;> rfl]
      exact hForgedHit drKey p hSome)
    (fun drKey p => by
      dsimp only [id_eq]
      rw [show ∀ (h : AuthHybridState S) (t : AuthM5RecvTag S), evalSlotTargetForgedChal drKey { p with hstDec := h, tag := t } = evalSlotTargetForgedChal drKey p by intro _ _; simp only [evalSlotTargetForgedChal]; congr 1; funext sp?; cases sp? <;> rfl]
      exact hForgedBirth drKey p)
  simpa only [← hEq, id_eq] using hG

private theorem authM5SlotHaltStep_eager_preserves_seed (S : Setup) (P : Primitives)
    (cSlot : Nat) (mkSeed : Bytes) (q : AuthQuery S) (sSt : AuthM5SlotState S)
    (hSeed : sSt.targetKey?.isSome = true → sSt.targetMkSeed? = some mkSeed) :
    ∀ x ∈ support (authM5SlotHaltStep (.eagerMkSeed mkSeed) S P cSlot q sSt),
      x.2.targetKey?.isSome = true → x.2.targetMkSeed? = some mkSeed := by
  intro x hx; unfold authM5SlotHaltStep at hx
  have hPure : ∀ r (s' : AuthM5SlotState S), s'.targetKey? = sSt.targetKey? → s'.targetMkSeed? = sSt.targetMkSeed? →
      x ∈ support (pure (r, s') : ProbComp _) → x.2.targetKey?.isSome = true → x.2.targetMkSeed? = some mkSeed := by
    intro _ _ h1 h2 hp; simp only [support_pure, Set.mem_singleton_iff] at hp; subst hp; rw [h1, h2]; exact hSeed
  have hBindPure : ∀ {α : Type} (m : ProbComp α) (f : α → AuthResponse × AuthM5SlotState S),
      (∀ a, (f a).2.targetKey? = sSt.targetKey? ∧ (f a).2.targetMkSeed? = sSt.targetMkSeed?) →
      x ∈ support (m >>= fun a => pure (f a)) → x.2.targetKey?.isSome = true → x.2.targetMkSeed? = some mkSeed := by
    intro _ _ _ hf hm; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hm
    rcases hm with ⟨a, _, rfl⟩; rw [(hf a).1, (hf a).2]; exact hSeed
  cases hH : sSt.halted
  · rw [hH] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
    have hRecvQ : ∀ p? : Option (PreparedAuthM5Recv S),
        x ∈ support (match p? with
          | none => pure (AuthResponse.noneResp, sSt)
          | some p => evalAuthM5SlotHaltRecvSchedule P (.eagerMkSeed mkSeed) cSlot sSt p >>= fun res? =>
            match res? with
            | none => pure (AuthResponse.noneResp, { sSt with halted := true })
            | some (sr, nb', born', tk', ms', mkc', fS) =>
              let (resp, mst') := p.tag.finishPure false P sr
              pure (resp, ({
                mst := mst', nonB2RootKeys := nb', bornKeys := born', targetKey? := tk',
                targetMkSeed? := ms', targetMkCache := mkc', halted := false, forgedSlot := sSt.forgedSlot || fS } : AuthM5SlotState S))) →
        x.2.targetKey?.isSome = true → x.2.targetMkSeed? = some mkSeed := by
      intro p? hq; cases p? with
      | none => exact hPure _ _ rfl rfl hq
      | some p =>
        rcases MonadAttach.mem_support_bind.mp hq with ⟨r?, hr?, hq⟩
        cases r? with
        | none => exact hPure _ { sSt with halted := true } rfl rfl hq
        | some r =>
          simp only [support_pure, Set.mem_singleton_iff] at hq; subst hq
          have hBKey : ∀ bk dk rc, some r ∈ support (evalSlotHaltBKeyStep P (.eagerMkSeed mkSeed) cSlot sSt p bk dk rc) →
              r.2.2.2.1.isSome = true → r.2.2.2.2.1 = some mkSeed := by
            intro bk dk rc h; unfold evalSlotHaltBKeyStep at h; dsimp only at h
            split_ifs at h <;> simp only [MonadAttach.mem_support_bind, sampleSlotBirthMkSeed, support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
            · rcases h with ⟨_, _, rfl⟩; exact hSeed
            · rcases h with ⟨_, _, rfl⟩; exact hSeed
            · rcases h with ⟨_, _, _, rfl, _, _, rfl⟩; intro _; rfl
            · rcases h with ⟨_, _, rfl⟩; exact hSeed
          unfold evalAuthM5SlotHaltRecvSchedule at hr?; dsimp only at hr?
          cases hM : p.matchedSess? with
          | some s =>
            rw [hM] at hr?; dsimp only at hr?; cases hSE : p.sameEph <;> rw [hSE] at hr?
            · simp only [Bool.false_eq_true, ↓reduceIte] at hr?; exact hBKey _ _ _ hr?
            · simp only [↓reduceIte] at hr?; split at hr? <;> try split at hr?
              all_goals (simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr?; subst hr?; exact hSeed)
          | none =>
            rw [hM] at hr?; dsimp only at hr?; rcases MonadAttach.mem_support_bind.mp hr? with ⟨⟨drKey, _⟩, _, hr?⟩
            cases hU : p.isUncorruptedHonestSender <;> rw [hU] at hr?
            · simp only [Bool.false_eq_true, ↓reduceIte] at hr?; split at hr?
              · simp only [support_pure, Set.mem_singleton_iff] at hr?; cases hr?
              · rcases MonadAttach.mem_support_bind.mp hr? with ⟨_, _, hr?⟩; split at hr? <;> try split at hr?
                all_goals (simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr?; subst hr?; exact hSeed)
            · simp only [↓reduceIte] at hr?; split at hr?
              · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hr?; rcases hr? with ⟨_, _, rfl⟩; exact hSeed
              · exact hBKey _ _ _ hr?
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      dsimp only at hx; split at hx; · exact hPure _ _ rfl rfl hx
      rcases MonadAttach.mem_support_bind.mp hx with ⟨p?, _, hx⟩
      cases p? with | none => exact hPure _ _ rfl rfl hx | some _ =>
        dsimp only at hx; split at hx; · exact hPure _ { sSt with halted := true } rfl rfl hx
        exact hBindPure _ _ (fun _ => ⟨rfl, rfl⟩) hx
    | recvOPK k j o msg => exact hRecvQ (prepareAuthM5RecvOPKPure false P k j o msg sSt.mst) hx
    | recvNoOPK k j l msg => exact hRecvQ (prepareAuthM5RecvNoOPKPure false P k j l msg sSt.mst) hx
    | roRootQuery _ _ =>
      dsimp only at hx; split at hx; · exact hPure _ { sSt with halted := true } rfl rfl hx
      exact hBindPure _ _ (fun _ => ⟨rfl, rfl⟩) hx
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
      exact hBindPure _ _ (fun _ => ⟨rfl, rfl⟩) hx
  · rw [hH] at hx; simp only [↓reduceIte] at hx; exact hPure _ _ rfl rfl hx

private def slotPrfRandChal :
    QueryImpl prfMsgKeysSpec (StateT (List (List.Vector UInt8 32 × MessageKeys)) ProbComp) :=
  fun (.derive salt) => do
    let cache ← get
    match cache.find? (fun (s, _) => s == salt) with
    | some (_, out) => return out
    | none => let out ← liftM sampleMessageKeys80; set ((salt, out) :: cache); return out

/-- **Recv-side `PrfMsgKeys` bound:** switches the target slot's message keys from
    `P.deriveMsgKeys mkSeed spqrSalt?` (uniform `mkSeed`) to lazy uniform `MessageKeys`. -/
theorem sum_slotHalt_idealCk_sub_idealMk_le (S : Setup) (P : Primitives)
    (hWF : WellFormedPrimitivesδ P) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    ∑ cSlot ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5SlotHalt (.sampleMkSeed sampleBytes32) S P A.1 cSlot] {true}).toReal -
      ∑ cSlot ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5SlotHalt .idealMk S P A.1 cSlot] {true}).toReal ≤
      (S.N_recv_tot : ℝ) * (PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A)).toReal := by
  by_cases hN : S.N_recv_tot = 0
  · simp [hN]
  · have hPos : 0 < S.N_recv_tot := Nat.pos_of_ne_zero hN
    let MkC := List (List.Vector UInt8 32 × MessageKeys)
    let M := StateT MkC ProbComp
    let fBranch : Bool → ProbComp Bool := fun coin =>
      if coin then
        sampleBytes32 >>= fun mkSeed =>
          let impl : QueryImpl prfMsgKeysSpec M := fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
          (simulateQ ((primBaseImpl P).liftTarget M + impl) (prfMkRecvReductionAuth1Key S b A).run).run [] >>= fun x => pure x.1
      else
        sampleBytes32 >>= fun _ =>
          (simulateQ ((primBaseImpl P).liftTarget M + slotPrfRandChal) (prfMkRecvReductionAuth1Key S b A).run).run [] >>= fun x => pure x.1
    have hExp : prfMsgKeysExp P (prfMkRecvReductionAuth1Key S b A) =
        (($ᵗ Bool) >>= fun coin => fBranch coin >>= fun b' => pure (b' == coin)) := by
      unfold prfMsgKeysExp; refine bind_congr fun coin => ?_
      cases coin <;> (simp only [fBranch, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]; rfl)
    have hRunChal : ∀ (mode : SlotTargetMode) (mkcMap : MkC → MkC) (chal : QueryImpl prfMsgKeysSpec M)
        (msBirth : Option Bytes) (Inv : AuthM5SlotState S → Prop),
        mkcMap [] = [] → sampleSlotBirthMkSeed mode = pure msBirth →
        (∀ secb, Inv (AuthM5SlotState.empty S secb)) →
        (∀ cSlot gq sSt, ValidAuthM5 S P sSt.mst → Inv sSt →
          ∀ x ∈ support (authM5SlotHaltStep mode S P cSlot gq sSt), Inv x.2) →
        (∀ sSt drKey (p : PreparedAuthM5Recv S), Inv sSt → sSt.targetKey?.isSome = true →
          (fun r => ((r.1, mkcMap sSt.targetMkCache), r.2)) <$>
            (simulateQ ((primBaseImpl P).liftTarget M + chal) (evalSlotTargetForgedChal drKey p)).run sSt.targetMkCache =
          (fun r => ((r.1, mkcMap r.2), r.2)) <$> evalSlotTargetForged P mode drKey p sSt.targetMkSeed? sSt.targetMkCache) →
        (∀ sSt drKey (p : PreparedAuthM5Recv S), Inv sSt →
          (fun r => ((r.1, mkcMap sSt.targetMkCache), r.2)) <$>
            (simulateQ ((primBaseImpl P).liftTarget M + chal) (evalSlotTargetForgedChal drKey p)).run sSt.targetMkCache =
          (fun r => ((r.1, mkcMap r.2), r.2)) <$> evalSlotTargetForged P mode drKey p msBirth sSt.targetMkCache) →
        𝒟[(simulateQ ((primBaseImpl P).liftTarget M + chal) (prfMkRecvReductionAuth1Key S b A).run).run [] >>= fun x => pure x.1] =
        𝒟[sampleIndexRange S.N_recv_tot >>= fun cSlot => runAuthM5SlotHalt mode S P A.1 cSlot] := by
      intro mode mkcMap chal msBirth Inv hMkc0 hBirth hI0 hIStep hHit hBorn
      let fullImpl := (primBaseImpl P).liftTarget M + chal
      unfold prfMkRecvReductionAuth1Key runAuthM5SlotHalt; dsimp only
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal, simulateQ_embedUnif, bind_map_left, bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun cSlot _ => ?_
      rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P chal, simulateQ_embedUnif, bind_map_left, bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
      rw [simulateQ_bind, StateT.run_bind, simulateQ_runWithChalStepM5_stateT P chal (prfMkRecvStepChal S cSlot), bind_map_left, bind_assoc]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      let proj : AuthM5SlotState S → AuthM5SlotState S × MkC :=
        fun st => ({ cacheAuthAdvKeysSlot P st with targetMkSeed? := none, targetMkCache := mkcMap st.targetMkCache }, st.targetMkCache)
      have hProj := evalDist_proj_inv_obs_m5 (proj := proj) (Inv := fun sSt : AuthM5SlotState S => ValidAuthM5 S P sSt.mst ∧ Inv sSt)
        (impl1 := fun q => StateT.mk (authM5SlotHaltStep mode S P cSlot q))
        (impl2 := fun q => StateT.mk fun s => (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ fullImpl (prfMkRecvStepChal S cSlot q s.1)).run s.2)
        (fun gq sSt ⟨hV, hI⟩ => ⟨fun f => by
          have hSim := simulateQ_prfMkRecvStepChal_gen S P mode mkcMap chal cSlot gq sSt hV msBirth hBirth
            (fun dk p hS => hHit sSt dk p hI hS) (fun dk p => hBorn sSt dk p hI)
          dsimp only at hSim; simp only [StateT.run_mk]
          rw [show (fun y => (y.1.1, (y.1.2, y.2))) <$> (simulateQ fullImpl (prfMkRecvStepChal S cSlot gq (proj sSt).1)).run (proj sSt).2 =
            Prod.map id proj <$> authM5SlotHaltStep mode S P cSlot gq sSt from hSim, bind_map_left]; rfl,
          fun x hx => by
            simp only [StateT.run_mk] at hx
            exact ⟨authM5SlotHaltStep_preserves_valid mode S P cSlot gq sSt hV x hx, hIStep cSlot gq sSt hV hI x hx⟩⟩)
        A.1.run (AuthM5SlotState.empty S secb) ⟨validAuthM5_empty S P secb, hI0 secb⟩
        (fun x => pure x.2.forgedSlot) (fun x => pure x.2.1.forgedSlot) (fun _ _ => rfl)
      simpa only [show proj (AuthM5SlotState.empty S secb) = (AuthM5SlotState.empty S secb, []) by
        dsimp only [proj]; rw [cacheAuthAdvKeysSlot_empty]; simp [AuthM5SlotState.empty, hMkc0]] using hProj
    have hTrue : 𝒟[fBranch true] =
        𝒟[sampleIndexRange S.N_recv_tot >>= fun cSlot => runAuthM5SlotHalt (.sampleMkSeed sampleBytes32) S P A.1 cSlot] := by
      simp only [fBranch, ↓reduceIte]
      have h1 : ∀ mkSeed : Bytes,
          𝒟[(let impl : QueryImpl prfMsgKeysSpec M := fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
             (simulateQ ((primBaseImpl P).liftTarget M + impl) (prfMkRecvReductionAuth1Key S b A).run).run [] >>= fun x => pure x.1)] =
          𝒟[sampleIndexRange S.N_recv_tot >>= fun cSlot => runAuthM5SlotHalt (.eagerMkSeed mkSeed) S P A.1 cSlot] := fun mkSeed => by
        let realChal : QueryImpl prfMsgKeysSpec ProbComp := fun (.derive salt) => pure (P.deriveMsgKeys mkSeed (some salt.toList))
        have hLift : (fun (.derive salt) => (pure (P.deriveMsgKeys mkSeed (some salt.toList)) : M MessageKeys)) = realChal.liftTarget M := by
          funext q; cases q; rfl
        have hForged : ∀ (sSt : AuthM5SlotState S) (drKey : DRKey) (p : PreparedAuthM5Recv S) (ms? : Option Bytes), ms? = some mkSeed →
            (fun r : Bool × MkC => ((r.1, sSt.targetMkCache), r.2)) <$>
              (simulateQ ((primBaseImpl P).liftTarget M + realChal.liftTarget M) (evalSlotTargetForgedChal drKey p)).run sSt.targetMkCache =
            (fun r : Bool × MkC => ((r.1, r.2), r.2)) <$> evalSlotTargetForged P (.eagerMkSeed mkSeed) drKey p ms? sSt.targetMkCache := by
          intro sSt drKey p ms? hMs; rw [simulateQ_liftTarget_stateless_m5 P realChal]
          unfold evalSlotTargetForgedChal evalSlotTargetForged
          rw [simulateQ_bind, simulateQ_embedPrim, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
          cases hSp : P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
          | none => simp
          | some sp =>
            rcases sp with ⟨_, spqrSalt?⟩; dsimp only
            have hEff := deriveMsgKeys_saltKeyB hWF mkSeed spqrSalt? (saltOK_of_spqrInitRecv hWF hSp)
            have hQ : simulateQ (primBaseImpl P + realChal) (mkChalQ (effectiveHkdfSaltBytes spqrSalt?)) =
                pure (P.deriveMsgKeys mkSeed (some (effectiveHkdfSaltBytes spqrSalt?).toList)) := by
              simp only [mkChalQ, simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map, realChal]
            rw [simulateQ_bind, hQ, pure_bind, simulateQ_bind, simulateQ_embedPrim, simulateQ_primQ_aeadDec_m5,
              pure_bind, simulateQ_pure, map_pure, map_pure, map_pure, hEff, hMs, Option.getD_some]
        dsimp only; rw [hLift]
        exact hRunChal (.eagerMkSeed mkSeed) id (realChal.liftTarget M) (some mkSeed)
          (fun sSt => sSt.targetKey?.isSome = true → sSt.targetMkSeed? = some mkSeed) rfl rfl
          (fun _ => by simp [AuthM5SlotState.empty])
          (fun cSlot gq sSt _ hSeed x hx => authM5SlotHaltStep_eager_preserves_seed S P cSlot mkSeed gq sSt hSeed x hx)
          (fun sSt dk p hSeed hS => hForged sSt dk p sSt.targetMkSeed? (hSeed hS))
          (fun sSt dk p _ => hForged sSt dk p (some mkSeed) rfl)
      rw [OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ (fun mkSeed _ => h1 mkSeed),
        OracleComp.evalDist_bind_bind_swap sampleBytes32 (sampleIndexRange S.N_recv_tot)]
      exact OracleComp.evalDist_bind_congr_of_support (sampleIndexRange S.N_recv_tot) _ _
        (fun cSlot _ => evalDist_slotEager_eq_slotHalt sampleBytes32 S P A.1 cSlot)
    have hFalse : 𝒟[fBranch false] =
        𝒟[sampleIndexRange S.N_recv_tot >>= fun cSlot => runAuthM5SlotHalt .idealMk S P A.1 cSlot] := by
      simp only [fBranch, Bool.false_eq_true, ↓reduceIte]; rw [OracleComp.evalDist_bind_const sampleBytes32]
      have hForged : ∀ (sSt : AuthM5SlotState S) (drKey : DRKey) (p : PreparedAuthM5Recv S) (ms? : Option Bytes),
          (simulateQ ((primBaseImpl P).liftTarget M + slotPrfRandChal) (evalSlotTargetForgedChal drKey p)).run sSt.targetMkCache =
          evalSlotTargetForged P .idealMk drKey p ms? sSt.targetMkCache := by
        intro sSt drKey p _; unfold evalSlotTargetForgedChal evalSlotTargetForged
        rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P slotPrfRandChal, simulateQ_primQ_spqrInitRecv_m5, map_pure, pure_bind]
        cases P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none => simp
        | some sp =>
          rcases sp with ⟨_, spqrSalt?⟩; dsimp only
          rw [simulateQ_bind, StateT.run_bind, simulateQ_mkChalQ_stateT P slotPrfRandChal]
          dsimp only [slotPrfRandChal, evalTargetMkCache]; rw [StateT.run_bind, StateT.run_get, pure_bind]
          cases sSt.targetMkCache.find? (fun (s, _) => s == effectiveHkdfSaltBytes spqrSalt?) with
          | some _ =>
            rw [StateT.run_pure, pure_bind, simulateQ_bind, StateT.run_bind,
              simulateQ_embedPrim_stateT P slotPrfRandChal, simulateQ_primQ_aeadDec_m5, map_pure, pure_bind,
              simulateQ_pure, StateT.run_pure]; simp
          | none =>
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
            exact bind_congr fun _ => by rw [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_stateT P slotPrfRandChal,
              simulateQ_primQ_aeadDec_m5, map_pure, pure_bind, simulateQ_pure, StateT.run_pure]
      exact hRunChal .idealMk (fun _ => []) slotPrfRandChal none (fun _ => True) rfl rfl (fun _ => trivial)
        (fun _ _ _ _ _ _ _ => trivial)
        (fun sSt dk p _ _ => congrArg ((fun r => ((r.1, []), r.2)) <$> ·) (hForged sSt dk p sSt.targetMkSeed?))
        (fun sSt dk p _ => congrArg ((fun r => ((r.1, []), r.2)) <$> ·) (hForged sSt dk p none))
    have hBias := evalDist_bool_coin_eq_abs_sub fBranch
    rw [hTrue, hFalse, evalDist_sampleIndexRange_bind_true S.N_recv_tot hPos, evalDist_sampleIndexRange_bind_true S.N_recv_tot hPos] at hBias
    unfold PrfMsgKeys; rw [hExp, hBias]; exact sum_sub_le_mul_of_div_abs S.N_recv_tot hPos _ _

/-! ## Section 3: Global MK-table (`runAuthM5GlobalMk`), single-MK-birth game (`runAuthM5MkBirth`), and sum swap -/

/-- Records `mkKey` in `bornMkKeys` (assigning birth index `bornMkKeys.length` if new) and returns its index. -/
@[expose] def recordMkKey {S : Setup} (bornMkKeys : List (MkKey S × Nat)) (mkKey : MkKey S) :
    Nat × List (MkKey S × Nat) :=
  match bornMkKeys.find? (fun p => p.1 == mkKey) with
  | some (_, idx) => (idx, bornMkKeys)
  | none => (bornMkKeys.length, (mkKey, bornMkKeys.length) :: bornMkKeys)

/-- Lazy random table of message keys indexed by `(BKey S, effectiveHkdfSalt)`. -/
@[expose] def evalGlobalMkCache {S : Setup}
    (cache : List (MkKey S × MessageKeys)) (mkKey : MkKey S) :
    ProbComp (MessageKeys × List (MkKey S × MessageKeys)) :=
  match cache.find? (fun (k, _) => k == mkKey) with
  | some (_, mk) => pure (mk, cache)
  | none => do
    let mk ← sampleMessageKeys80
    pure (mk, (mkKey, mk) :: cache)

/-- Extra state for the global Branch-B ideal-MK game (`runAuthM5GlobalMk`). -/
structure GlobalMkExtra (S : Setup) where
  bornKeys        : List (BKey S × Nat) := []
  bornMkKeys      : List (MkKey S × Nat) := []
  globalMkCache   : List (MkKey S × MessageKeys) := []
  forgedSlots     : List Nat := []
  forgedMkIndices : List Nat := []

/-- Branch-B callback for `runAuthM5GlobalMk`. -/
@[expose] def onBKeyGlobalMk {S : Setup} (P : Primitives) (e : GlobalMkExtra S)
    (p : PreparedAuthM5Recv S) (bk : BKey S) (drKey : DRKey) (_ck : Bytes) :
    ProbComp (GlobalMkExtra S) :=
  let (slotIdx, bornKeys') := recordBKey e.bornKeys bk
  match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
  | none => pure { e with bornKeys := bornKeys' }
  | some (_, spqrSalt?) =>
    let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
    let (mkIdx, bornMkKeys') := recordMkKey e.bornMkKeys mkKey
    evalGlobalMkCache e.globalMkCache mkKey >>= fun (mk, mkCache') =>
    let fB := (P.aeadDec mk p.ad p.msg.aeadCt).isSome
    pure {
      bornKeys := bornKeys', bornMkKeys := bornMkKeys', globalMkCache := mkCache',
      forgedSlots := if fB then slotIdx :: e.forgedSlots else e.forgedSlots,
      forgedMkIndices := if fB then mkIdx :: e.forgedMkIndices else e.forgedMkIndices }

@[expose] def runAuthM5GlobalMk (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (AuthM5WrapState S (GlobalMkExtra S)) :=
  runAuthM5Wrap P (onBKeyGlobalMk P) {} A

/-- Single-MK-birth-index Branch-B forgery state on top of `G4_unifSend` (uses ONE fresh
    `sampleMessageKeys80` for MK birth index `j_mk`, never halts). -/
structure AuthM5MkBirthState (S : Setup) where
  mst           : AuthM5State S
  nonB2RootKeys : List Bytes := []
  bornMkKeys    : List (MkKey S) := []
  targetMkKey?  : Option (MkKey S) := none
  targetMk?     : Option MessageKeys := none
  forgedMk      : Bool := false

@[expose] def AuthM5MkBirthState.empty (S : Setup) (secb : Bool) : AuthM5MkBirthState S :=
  { mst := AuthM5State.empty S secb }

@[expose] def evalAuthM5MkBirthRecvSchedule {S : Setup} (P : Primitives) (j_mk : Nat)
    (mSt : AuthM5MkBirthState S) (p : PreparedAuthM5Recv S) :
    ProbComp (AuthM5RecvScheduleRes S × List Bytes × List (MkKey S) ×
      Option (MkKey S) × Option MessageKeys × Bool) :=
  let mst := mSt.mst
  let st := p.hstDec.base
  match p.matchedSess? with
  | some s =>
    let drKey := s.drKey
    if p.sameEph then
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
      | some (_, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
          pure ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
        else
          pure ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
    else
      let bk : BKey S := .inl (s.sid, p.dhRatchet)
      evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet >>= fun (_, irc') =>
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
          mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
      | some (_, spqrSalt?) =>
        let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
        if mSt.bornMkKeys.contains mkKey then
          if mSt.targetMkKey? == some mkKey then
            let fMk := match mSt.targetMk? with
              | some mk => (P.aeadDec mk p.ad p.msg.aeadCt).isSome
              | none => false
            pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
              mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, fMk)
          else
            pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
              mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
        else
          let bornMk' := mkKey :: mSt.bornMkKeys
          if mSt.bornMkKeys.length == j_mk then
            sampleMessageKeys80 >>= fun mk =>
            let fMk := (P.aeadDec mk p.ad p.msg.aeadCt).isSome
            pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
              mSt.nonB2RootKeys, bornMk', some mkKey, some mk, fMk)
          else
            pure ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
              mSt.nonB2RootKeys, bornMk', mSt.targetMkKey?, mSt.targetMk?, false)
  | none =>
    evalHkdfOrRo true P st.roCache p.secrets >>= fun (drKey, roCache') =>
    evalRootKdfOrRo true P st.rootRoCache drKey.rootKey p.dhRatchet >>= fun ((rk1, ck1_0), rootRoCache') =>
    if p.isUncorruptedHonestSender then
      if mSt.nonB2RootKeys.contains drKey.rootKey then
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
      else
        let bk : BKey S := .inr (drKey.rootKey, p.dhRatchet)
        match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
        | some (_, spqrSalt?) =>
          let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
          if mSt.bornMkKeys.contains mkKey then
            if mSt.targetMkKey? == some mkKey then
              let fMk := match mSt.targetMk? with
                | some mk => (P.aeadDec mk p.ad p.msg.aeadCt).isSome
                | none => false
              pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
                mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, fMk)
            else
              pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
                mSt.nonB2RootKeys, mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
          else
            let bornMk' := mkKey :: mSt.bornMkKeys
            if mSt.bornMkKeys.length == j_mk then
              sampleMessageKeys80 >>= fun mk =>
              let fMk := (P.aeadDec mk p.ad p.msg.aeadCt).isSome
              pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
                mSt.nonB2RootKeys, bornMk', some mkKey, some mk, fMk)
            else
              pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
                mSt.nonB2RootKeys, bornMk', mSt.targetMkKey?, mSt.targetMk?, false)
    else
      let nonB2' := drKey.rootKey :: mSt.nonB2RootKeys
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
      | none =>
        pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          nonB2', mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
      | some (_, spqrSalt?) =>
        match P.aeadDec (P.deriveMsgKeys mkSeed spqrSalt?) p.ad p.msg.aeadCt with
        | none =>
          pure ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)
        | some pt =>
          pure ((some (drKey, rk1, ck1_1, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', mSt.bornMkKeys, mSt.targetMkKey?, mSt.targetMk?, false)

@[expose] def authM5MkBirthStep (S : Setup) (P : Primitives) (j_mk : Nat) (q : AuthQuery S)
    (mSt : AuthM5MkBirthState S) : ProbComp (AuthResponse × AuthM5MkBirthState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, mSt)
    else
      prepareAuthM5SendPure false false P (.sendOPK u i) u bundle m0 m1 mSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, mSt)
      | some p =>
        finishUnifSendPure P p mSt.mst mSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { mSt with mst := mst', nonB2RootKeys := nonB2' })
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, mSt)
    else
      prepareAuthM5SendPure false false P (.sendNoOPK u i) u bundle m0 m1 mSt.mst >>= fun p? =>
      match p? with
      | none => pure (.noneResp, mSt)
      | some p =>
        finishUnifSendPure P p mSt.mst mSt.nonB2RootKeys >>= fun (resp, mst', nonB2') =>
        pure (resp, { mSt with mst := mst', nonB2RootKeys := nonB2' })
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure false P k j o msg mSt.mst with
    | none => pure (.noneResp, mSt)
    | some p =>
      evalAuthM5MkBirthRecvSchedule P j_mk mSt p >>= fun (schedRes, nonB2', bornMk', tk', mk', fMk) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
        targetMkKey? := tk', targetMk? := mk', forgedMk := mSt.forgedMk || fMk })
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure false P k j l msg mSt.mst with
    | none => pure (.noneResp, mSt)
    | some p =>
      evalAuthM5MkBirthRecvSchedule P j_mk mSt p >>= fun (schedRes, nonB2', bornMk', tk', mk', fMk) =>
      let (resp, mst') := p.tag.finishPure false P schedRes
      pure (resp, {
        mst := mst', nonB2RootKeys := nonB2', bornMkKeys := bornMk',
        targetMkKey? := tk', targetMk? := mk', forgedMk := mSt.forgedMk || fMk })
  | .roRootQuery rk dh =>
    authM5Step .g4_fn false S P (.roRootQuery rk dh) mSt.mst >>= fun (resp, mst') =>
    pure (resp, { mSt with mst := mst', nonB2RootKeys := rk :: mSt.nonB2RootKeys })
  | q_other =>
    authM5Step .g4_fn false S P q_other mSt.mst >>= fun (resp, mst') =>
    pure (resp, { mSt with mst := mst' })

@[expose] def runAuthM5MkBirth (S : Setup) (P : Primitives) (A : AuthAdversary S)
    (j_mk : Nat) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MkBirthState S) ProbComp) +
    (fun q => StateT.mk (authM5MkBirthStep S P j_mk q))
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5MkBirthState.empty S secb)
  return finalSt.forgedMk

private theorem recordMkKey_eq_recordKey {S : Setup} (born : List (MkKey S × Nat)) (k : MkKey S) :
    recordMkKey born k = recordKey born k := by
  unfold recordMkKey recordKey
  have hF : born.find? (fun p => p.1 == k) = born.find? (fun p => decide (p.1 = k)) :=
    List.find?_congr fun p _ => by by_cases h : p.1 = k <;> simp [h]
  rw [hF]; cases born.find? (fun p => decide (p.1 = k)) <;> rfl

/-- Exact equivalence between `runAuthM5SlotHalt .idealMk` at slot `cSlot` and the `cSlot`-projection
    of `runAuthM5GlobalMk`. -/
theorem evalDist_slotHalt_idealMk_eq_globalMk (S : Setup) (P : Primitives)
    (A : AuthAdversary S) (cSlot : Nat) :
    𝒟[runAuthM5SlotHalt .idealMk S P A cSlot] =
      𝒟[runAuthM5GlobalMk S P A >>= fun gSt => pure (gSt.extra.forgedSlots.contains cSlot)] := by
  symm
  let BInv : List (BKey S × Nat) → Prop := fun b =>
    (∀ p ∈ b, p.2 < b.length) ∧
    (∀ bk1 i1 bk2 i2, (bk1, i1) ∈ b → (bk2, i2) ∈ b → (bk1 = bk2 ↔ i1 = i2))
  let tkOf : List (BKey S × Nat) → Option (BKey S) := fun b => (b.find? (fun p => p.2 == cSlot)).map Prod.fst
  let isBadTk : List Bytes → Option (BKey S) → Prop := fun nb tk? =>
    match tk? with | some (.inr (rk, _)) => nb.contains rk = true | _ => False
  have hBadElim : ∀ {nb tk?}, isBadTk nb tk? → ∃ rk dh, tk? = some (.inr (rk, dh)) ∧ nb.contains rk = true := by
    intro nb tk? h; cases tk? with | none => cases h | some bk => cases bk with | inl _ => cases h | inr p => exact ⟨p.1, p.2, rfl, h⟩
  let frozenG : List Bytes → GlobalMkExtra S → Prop := fun nb e => BInv e.bornKeys ∧ isBadTk nb (tkOf e.bornKeys)
  let ExtraInvG : AuthM5State S → GlobalMkExtra S → Option (BKey S) → Option Bytes →
      List (List.Vector UInt8 32 × MessageKeys) → Prop := fun _ e tk? _ tMkc =>
    BInv e.bornKeys ∧ tk? = tkOf e.bornKeys ∧
    (∀ bk salt, tk? = some bk →
      (tMkc.find? (fun x => x.1 == salt)).map Prod.snd =
        (e.globalMkCache.find? (fun x => x.1 == (bk, salt))).map Prod.snd) ∧
    (∀ x ∈ e.globalMkCache, (e.bornKeys.map Prod.fst).contains x.1.1 = true) ∧
    (tk? = none → tMkc = [])
  have hTkSome : ∀ (e : GlobalMkExtra S) bk, (∀ p ∈ e.bornKeys, p.2 < e.bornKeys.length) →
      tkOf e.bornKeys = some bk → (e.bornKeys.map Prod.fst).contains bk = true ∧ cSlot < e.bornKeys.length := by
    intro e bk hLt hTk; dsimp only [tkOf] at hTk
    cases hG : e.bornKeys.find? (fun p => p.2 == cSlot) with
    | none => rw [hG] at hTk; cases hTk
    | some q0 =>
      rw [hG] at hTk; injection hTk with hEq; subst hEq
      have hMem := List.mem_of_find?_eq_some hG
      have hC : q0.2 = cSlot := beq_iff_eq.mp (by simpa using List.find?_some hG)
      exact ⟨List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q0, hMem, rfl⟩), hC ▸ hLt q0 hMem⟩
  have hSubAndIn : ∀ (e : GlobalMkExtra S) bk, BInv e.bornKeys →
      let born' := (recordBKey e.bornKeys bk).2
      (∀ k0, (e.bornKeys.map Prod.fst).contains k0 = true → (born'.map Prod.fst).contains k0 = true) ∧
      (born'.map Prod.fst).contains bk = true := fun e bk ⟨hLt, hBij⟩ => by
    obtain ⟨_, _, _, _, hMap, _, _, _, _⟩ := recordKey_spec e.bornKeys bk hLt hBij
    refine ⟨fun k0 hk0 => by
        rw [hMap]; cases (e.bornKeys.map Prod.fst).contains bk
        · simp only [Bool.false_eq_true, ↓reduceIte, List.contains_cons, hk0, Bool.or_true]
        · exact hk0,
      by rw [hMap]; cases hC : (e.bornKeys.map Prod.fst).contains bk
         · simp only [Bool.false_eq_true, ↓reduceIte, List.contains_cons, beq_self_eq_true, Bool.true_or]
         · exact hC⟩
  have hTargetMk : ∀ (wSt : AuthM5WrapState S (GlobalMkExtra S)) (hSt : AuthM5SlotState S)
      (p : PreparedAuthM5Recv S) (bk : BKey S) (dk : DRKey) (ms?' : Option Bytes),
      WrapSlotRel (fun e => e.bornKeys.map Prod.fst) (fun e => e.forgedSlots.contains cSlot) frozenG ExtraInvG wSt hSt →
      (recordBKey wSt.extra.bornKeys bk).1 = cSlot → some bk = tkOf (recordBKey wSt.extra.bornKeys bk).2 →
      (∀ rk0 dh0, bk = .inr (rk0, dh0) → wSt.nonB2RootKeys.contains rk0 = false) →
      (∀ salt, (hSt.targetMkCache.find? (fun x => x.1 == salt)).map Prod.snd =
        (wSt.extra.globalMkCache.find? (fun x => x.1 == (bk, salt))).map Prod.snd) →
      ∀ (f1 : GlobalMkExtra S → ProbComp Bool)
        (f2 : List (List.Vector UInt8 32 × MessageKeys) × Bool → ProbComp Bool),
        (∀ e' mkc' fS,
          e'.bornKeys.map Prod.fst = (if (wSt.extra.bornKeys.map Prod.fst).contains bk then wSt.extra.bornKeys.map Prod.fst else bk :: wSt.extra.bornKeys.map Prod.fst) →
          e'.forgedSlots.contains cSlot = (wSt.extra.forgedSlots.contains cSlot || fS) →
          ¬ frozenG wSt.nonB2RootKeys e' → ExtraInvG wSt.mst e' (some bk) ms?' mkc' →
          𝒟[f1 e'] = 𝒟[f2 (mkc', fS)]) →
        𝒟[onBKeyGlobalMk P wSt.extra p bk dk [] >>= f1] =
        𝒟[evalSlotTargetForged P .idealMk dk p ms?' hSt.targetMkCache >>= fun r => f2 (r.2, r.1)] := by
    intro wSt hSt p bk dk ms?' hR hIdxEq hTkNew hSafe hPre f1 f2 hCont
    obtain ⟨⟨hLt, hBij⟩, _, _, hBornMkc, _⟩ := hR.extra_inv
    obtain ⟨_, _, hLt', hBij', hMap', _, _, _, _⟩ := recordKey_spec wSt.extra.bornKeys bk hLt hBij
    obtain ⟨hSub, hBkIn⟩ := hSubAndIn wSt.extra bk ⟨hLt, hBij⟩
    have hNF' : ∀ bMk gMkc fS fMk, ¬ frozenG wSt.nonB2RootKeys
        { bornKeys := (recordBKey wSt.extra.bornKeys bk).2, bornMkKeys := bMk,
          globalMkCache := gMkc, forgedSlots := fS, forgedMkIndices := fMk } :=
      fun _ _ _ _ ⟨_, hM⟩ => by
        dsimp only at hM; rw [← hTkNew] at hM
        cases bk with | inl _ => exact hM | inr p2 => have := hSafe p2.1 p2.2 rfl; dsimp only [isBadTk] at hM; rw [this] at hM; cases hM
    unfold onBKeyGlobalMk evalSlotTargetForged; dsimp only; rw [hIdxEq]
    cases P.spqrInitRecv dk.pqrKey p.msg.pqRatchetMsg with
    | none =>
      simp only [pure_bind]
      exact hCont _ hSt.targetMkCache false hMap' (by simp) (hNF' _ _ _ _)
        ⟨⟨hLt', hBij'⟩, hTkNew, (fun _ salt h => by injection h with h'; subst h'; exact hPre salt),
          (fun x hx => hSub x.1.1 (hBornMkc x hx)), (fun h => by cases h)⟩
    | some sp =>
      rcases sp with ⟨_, spqrSalt?⟩; dsimp only; unfold evalGlobalMkCache evalTargetMkCache
      have hP := hPre (effectiveHkdfSaltBytes spqrSalt?)
      cases hG : wSt.extra.globalMkCache.find? (fun (k, _) => k == (bk, effectiveHkdfSaltBytes spqrSalt?)) with
      | some eG =>
        rcases eG with ⟨_, mkG⟩
        cases hS : hSt.targetMkCache.find? (fun (s, _) => s == effectiveHkdfSaltBytes spqrSalt?) with
        | none => rw [hG, hS] at hP; cases hP
        | some eS =>
          rcases eS with ⟨_, mkS⟩; rw [hG, hS] at hP; simp only [Option.map_some, Option.some.injEq] at hP; subst hP
          simp only [pure_bind]
          exact hCont _ hSt.targetMkCache (P.aeadDec mkS p.ad p.msg.aeadCt).isSome hMap'
            (by cases (P.aeadDec mkS p.ad p.msg.aeadCt).isSome <;> simp) (hNF' _ _ _ _)
            ⟨⟨hLt', hBij'⟩, hTkNew, (fun _ salt h => by injection h with h'; subst h'; exact hPre salt),
              (fun x hx => hSub x.1.1 (hBornMkc x hx)), (fun h => by cases h)⟩
      | none =>
        cases hS : hSt.targetMkCache.find? (fun (s, _) => s == effectiveHkdfSaltBytes spqrSalt?) with
        | some _ => rw [hG, hS] at hP; cases hP
        | none =>
          simp only [bind_assoc, pure_bind]
          refine OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80 _ _ fun mk _ => ?_
          exact hCont _ ((effectiveHkdfSaltBytes spqrSalt?, mk) :: hSt.targetMkCache)
            (P.aeadDec mk p.ad p.msg.aeadCt).isSome hMap'
            (by cases (P.aeadDec mk p.ad p.msg.aeadCt).isSome <;> simp) (hNF' _ _ _ _)
            ⟨⟨hLt', hBij'⟩, hTkNew, (fun _ salt0 h => by
                injection h with h'; subst h'
                by_cases hEqS : effectiveHkdfSaltBytes spqrSalt? = salt0
                · subst hEqS; simp
                · have hNeP : (bk, effectiveHkdfSaltBytes spqrSalt?) ≠ (bk, salt0) := fun h0 => hEqS (congrArg Prod.snd h0)
                  simp only [List.find?_cons, beq_false_of_ne hEqS, beq_false_of_ne hNeP]; exact hPre salt0),
              (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hBkIn; exact hSub x.1.1 (hBornMkc x hx')),
              (fun h => by cases h)⟩
  refine evalDist_wrap_eq_slotHalt P .idealMk cSlot (onBKeyGlobalMk P) {}
    (fun e => e.bornKeys.map Prod.fst) (fun e => e.forgedSlots.contains cSlot) frozenG
    (fun gq wSt hF => authM5WrapStep_frozen P (onBKeyGlobalMk P) frozenG (fun e => e.forgedSlots.contains cSlot)
      (fun _ _ e hM ⟨hBI, hKill⟩ => ⟨hBI, by obtain ⟨rk, dh, hTk, hC⟩ := hBadElim hKill; dsimp only [isBadTk]; rw [hTk]; exact hM rk hC⟩)
      (fun nb e p bk dk ck ⟨⟨hLt, hBij⟩, hKill⟩ hSafe e' he' => by
        obtain ⟨rk, dh, hTk, hC⟩ := hBadElim hKill
        have hC0 := (hTkSome e (.inr (rk, dh)) hLt hTk).2
        obtain ⟨_, _, hLt', hBij', _, hTk', hIdx', _, _⟩ := recordKey_spec e.bornKeys bk hLt hBij
        have hTkNew : tkOf (recordBKey e.bornKeys bk).2 = some (.inr (rk, dh)) := by
          dsimp only [tkOf] at hTk ⊢; rw [hTk' cSlot]; cases (e.bornKeys.map Prod.fst).contains bk <;> simp [beq_false_of_ne (by omega : e.bornKeys.length ≠ cSlot), hTk]
        have hNeBk : bk ≠ .inr (rk, dh) := fun h => by have := hSafe rk dh h; rw [hC] at this; cases this
        have hIdxNe : (recordBKey e.bornKeys bk).1 ≠ cSlot := fun hEq => by
          have h1 := hIdx' cSlot; rw [beq_iff_eq.mpr hEq, show ((recordBKey e.bornKeys bk).2.find? _).map Prod.fst = some (.inr (rk, dh)) from hTkNew] at h1
          exact hNeBk (Option.some.inj (beq_iff_eq.mp h1.symm)).symm
        unfold onBKeyGlobalMk at he'; dsimp only at he'
        cases hSp : P.spqrInitRecv dk.pqrKey p.msg.pqRatchetMsg with
        | none => rw [hSp] at he'; simp only [support_pure, Set.mem_singleton_iff] at he'; subst he'; exact ⟨⟨⟨hLt', hBij'⟩, by dsimp only [isBadTk]; rw [hTkNew]; exact hC⟩, rfl⟩
        | some sp =>
          rcases sp with ⟨_, spqrSalt?⟩; rw [hSp] at he'; dsimp only at he'
          simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at he'; rcases he' with ⟨_, _, rfl⟩
          exact ⟨⟨⟨hLt', hBij'⟩, by dsimp only [isBadTk]; rw [hTkNew]; exact hC⟩, by dsimp only; split_ifs <;> [exact Bool.eq_iff_iff.mpr (by simp [Ne.symm hIdxNe]); rfl]⟩)
      gq wSt hF)
    ExtraInvG
    (fun _ => ⟨rfl, rfl, (fun ⟨_, h⟩ => by simp [isBadTk, tkOf] at h),
      ⟨⟨by simp, by simp⟩, rfl, (fun _ _ h => by cases h), by simp, fun _ => rfl⟩⟩)
    (fun _ e tk? _ _ ⟨⟨hLt, _⟩, hTkEq, _, _, _⟩ bk hTk => by
      have h := hTkSome e bk hLt (hTkEq.symm.trans hTk); exact ⟨h.1, by simp [h.2]⟩)
    (fun wSt hSt rk dh hR hTk nb' hC => ⟨hR.extra_inv.1, by dsimp only [isBadTk]; rw [← hR.extra_inv.2.1, hTk]; exact hC⟩)
    (fun wSt hSt rk hR hNotRk ⟨hBI, hM⟩ => by
      obtain ⟨rk0, dh0, hTk, hC⟩ := hBadElim hM; rw [← hR.extra_inv.2.1] at hTk
      rw [hTk] at hNotRk; simp only [isTargetB2RootKey, beq_eq_false_iff_ne] at hNotRk
      simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hC
      exact hC.elim hNotRk fun hOld => hR.not_frozen ⟨hBI, by dsimp only [isBadTk]; rw [← hR.extra_inv.2.1, hTk]; exact hOld⟩)
    (fun _ _ _ _ _ _ _ h => h)
    (fun wSt hSt p bk dk r mstOfCk hR hBorn hLen hTkNone hSafe _ f1 f2 hCont => by
      obtain ⟨⟨hLt, hBij⟩, hTkEq, _, hBornMkc, hNoneMkc⟩ := hR.extra_inv
      obtain ⟨_, _, _, _, _, hTkMap', hIdxMap', _, _⟩ := recordKey_spec wSt.extra.bornKeys bk hLt hBij
      simp only [List.length_map] at hLen
      have hTkNew : some bk = tkOf (recordBKey wSt.extra.bornKeys bk).2 := by
        dsimp only [tkOf]; rw [hTkMap' cSlot, hBorn, beq_iff_eq.mpr hLen]; simp
      have hIdxEq : (recordBKey wSt.extra.bornKeys bk).1 = cSlot :=
        beq_iff_eq.mp (by simpa [show ((recordBKey wSt.extra.bornKeys bk).2.find? _).map Prod.fst = some bk from hTkNew.symm] using hIdxMap' cSlot)
      have hFreshPre : ∀ salt, (hSt.targetMkCache.find? (fun x => x.1 == salt)).map Prod.snd =
          (wSt.extra.globalMkCache.find? (fun x => x.1 == (bk, salt))).map Prod.snd := fun salt => by
        rw [hNoneMkc hTkNone]
        have hNG : wSt.extra.globalMkCache.find? (fun x => x.1 == (bk, salt)) = none :=
          List.find?_eq_none.mpr fun x hx hEq => by have hB := hBornMkc x hx; rw [congrArg Prod.fst (beq_iff_eq.mp hEq), hBorn] at hB; cases hB
        rw [hNG]; rfl
      simp only [sampleSlotBirthMkSeed, pure_bind]
      refine (OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun ck _ => ?_).trans
        (OracleComp.evalDist_bind_const sampleBytes32 _)
      exact hTargetMk wSt hSt p bk dk none hR hIdxEq hTkNew hSafe hFreshPre
        (fun e' => f1 (ck, e')) (fun x => f2 (none, x.1, x.2))
        (fun e' mkc' fS hM hF hNF hEI => hCont ck e' none mkc' fS (by rw [hBorn] at hM; simpa using hM) hF hNF hEI))
    (fun wSt hSt p bk dk ck mst' hR hTkNe hLenNe _ f1 f2 hCont => by
      obtain ⟨⟨hLt, hBij⟩, hTkEq, hMkcEq, hBornMkc, hNoneMkc⟩ := hR.extra_inv
      obtain ⟨_, _, hLt', hBij', hMap', hTkMap', hIdxMap', _, _⟩ := recordKey_spec wSt.extra.bornKeys bk hLt hBij
      obtain ⟨hSub, hBkIn⟩ := hSubAndIn wSt.extra bk ⟨hLt, hBij⟩
      have hTkNew : hSt.targetKey? = tkOf (recordBKey wSt.extra.bornKeys bk).2 := by
        dsimp only [tkOf] at hTkEq ⊢; rw [hTkMap' cSlot]; cases hB : (wSt.extra.bornKeys.map Prod.fst).contains bk
        · have hLNe := hLenNe hB; simp only [List.length_map] at hLNe
          simp only [Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hLNe, hTkEq]
        · simp only [↓reduceIte, hTkEq]
      have hIdxNe : (recordBKey wSt.extra.bornKeys bk).1 ≠ cSlot := fun hEq => by
        have h1 := hIdxMap' cSlot; dsimp only [tkOf] at hTkNew
        rw [beq_iff_eq.mpr hEq, ← hTkNew] at h1; exact hTkNe (beq_iff_eq.mp h1.symm)
      have hNF' : ∀ bMk gMkc fS fMk, ¬ frozenG wSt.nonB2RootKeys
          { bornKeys := (recordBKey wSt.extra.bornKeys bk).2, bornMkKeys := bMk,
            globalMkCache := gMkc, forgedSlots := fS, forgedMkIndices := fMk } :=
        fun _ _ _ _ ⟨_, hM⟩ => by dsimp only at hM; rw [← hTkNew, hTkEq] at hM; exact hR.not_frozen ⟨⟨hLt, hBij⟩, hM⟩
      unfold onBKeyGlobalMk; dsimp only
      cases P.spqrInitRecv dk.pqrKey p.msg.pqRatchetMsg with
      | none =>
        simp only [pure_bind]
        exact hCont _ hMap' rfl (hNF' _ _ _ _) ⟨⟨hLt', hBij'⟩, hTkNew, hMkcEq, (fun x hx => hSub x.1.1 (hBornMkc x hx)), hNoneMkc⟩
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only; simp only [bind_assoc, pure_bind]
        refine (OracleComp.evalDist_bind_congr_of_support _ _ _ fun mkp hmkp => ?_).trans (OracleComp.evalDist_bind_const ..)
        have hMkcShape : mkp.2 = wSt.extra.globalMkCache ∨ ∃ mk, mkp.2 = ((bk, effectiveHkdfSaltBytes spqrSalt?), mk) :: wSt.extra.globalMkCache := by
          unfold evalGlobalMkCache at hmkp
          cases hF : wSt.extra.globalMkCache.find? (fun (k, _) => k == (bk, effectiveHkdfSaltBytes spqrSalt?)) with
          | some _ => rw [hF] at hmkp; simp only [support_pure, Set.mem_singleton_iff] at hmkp; subst hmkp; exact Or.inl rfl
          | none => rw [hF] at hmkp; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hmkp; rcases hmkp with ⟨mk, _, rfl⟩; exact Or.inr ⟨mk, rfl⟩
        exact hCont _ hMap'
          (by dsimp only; split_ifs <;> [exact Bool.eq_iff_iff.mpr (by simp [Ne.symm hIdxNe]); rfl]) (hNF' _ _ _ _)
          ⟨⟨hLt', hBij'⟩, hTkNew,
            (fun bk0 salt0 hTk0 => by
              rcases hMkcShape with hEq | ⟨mk, hEq⟩
              · rw [hEq]; exact hMkcEq bk0 salt0 hTk0
              · have hNeP : (bk, effectiveHkdfSaltBytes spqrSalt?) ≠ (bk0, salt0) := fun h => hTkNe (by cases h; exact hTk0)
                rw [hEq]; simp only [List.find?_cons, beq_false_of_ne hNeP]; exact hMkcEq bk0 salt0 hTk0),
            (fun x hx => by
              rcases hMkcShape with hEq | ⟨mk, hEq⟩
              · rw [hEq] at hx; exact hSub x.1.1 (hBornMkc x hx)
              · rw [hEq] at hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hBkIn; exact hSub x.1.1 (hBornMkc x hx')),
            hNoneMkc⟩)
    (fun wSt hSt p bk dk r0 ck0 mst' hR hBorn hIsTk _ _ f1 f2 hCont => by
      obtain ⟨⟨hLt, hBij⟩, hTkEq, hMkcEq, _, _⟩ := hR.extra_inv
      obtain ⟨_, _, _, _, _, hTkMap', hIdxMap', _, _⟩ := recordKey_spec wSt.extra.bornKeys bk hLt hBij
      have hTkNew : some bk = tkOf (recordBKey wSt.extra.bornKeys bk).2 := by
        dsimp only [tkOf] at hTkEq ⊢; rw [hTkMap' cSlot, hBorn, ← hTkEq, hIsTk]; rfl
      have hIdxEq : (recordBKey wSt.extra.bornKeys bk).1 = cSlot :=
        beq_iff_eq.mp (by simpa [show ((recordBKey wSt.extra.bornKeys bk).2.find? _).map Prod.fst = some bk from hTkNew.symm] using hIdxMap' cSlot)
      have hSafe : ∀ rk0 dh0, bk = .inr (rk0, dh0) → wSt.nonB2RootKeys.contains rk0 = false := fun rk0 dh0 hEq => by
        cases hC : wSt.nonB2RootKeys.contains rk0 with
        | false => rfl
        | true => exact False.elim (hR.not_frozen ⟨⟨hLt, hBij⟩, by rw [← hTkEq, hIsTk, hEq]; exact hC⟩)
      exact hTargetMk wSt hSt p bk dk hSt.targetMkSeed? hR hIdxEq hTkNew hSafe (fun salt => hMkcEq bk salt hIsTk) f1 f2
        (fun e' mkc' fS hM hF hNF hEI => hCont e' mkc' fS (by rw [hBorn] at hM; simpa using hM) hF hNF hEI))
    A

private structure MkBirthExtra (S : Setup) where
  bornMkKeys   : List (MkKey S) := []
  targetMkKey? : Option (MkKey S) := none
  targetMk?    : Option MessageKeys := none
  forgedMk     : Bool := false

private def onBKeyMkBirth {S : Setup} (P : Primitives) (j_mk : Nat) (e : MkBirthExtra S)
    (p : PreparedAuthM5Recv S) (bk : BKey S) (drKey : DRKey) (_ck : Bytes) :
    ProbComp (MkBirthExtra S) :=
  match P.spqrInitRecv drKey.pqrKey p.msg.pqRatchetMsg with
  | none => pure e
  | some (_, spqrSalt?) =>
    let mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
    if e.bornMkKeys.contains mkKey then
      if e.targetMkKey? == some mkKey then
        let fMk := match e.targetMk? with | some mk => (P.aeadDec mk p.ad p.msg.aeadCt).isSome | none => false
        pure { e with forgedMk := e.forgedMk || fMk }
      else pure e
    else
      let bornMk' := mkKey :: e.bornMkKeys
      if e.bornMkKeys.length == j_mk then
        sampleMessageKeys80 >>= fun mk =>
        pure { bornMkKeys := bornMk', targetMkKey? := some mkKey, targetMk? := some mk,
               forgedMk := e.forgedMk || (P.aeadDec mk p.ad p.msg.aeadCt).isSome }
      else pure { e with bornMkKeys := bornMk' }

private theorem runAuthM5MkBirth_eq_wrap (S : Setup) (P : Primitives) (A : AuthAdversary S)
    (j_mk : Nat) :
    runAuthM5MkBirth S P A j_mk =
      (runAuthM5Wrap P (onBKeyMkBirth P j_mk) {} A >>= fun st => pure st.extra.forgedMk) := by
  unfold runAuthM5MkBirth runAuthM5Wrap; simp only [bind_assoc, pure_bind]
  refine bind_congr fun secb => ?_
  let proj : AuthM5WrapState S (MkBirthExtra S) → AuthM5MkBirthState S := fun w =>
    { mst := w.mst, nonB2RootKeys := w.nonB2RootKeys, bornMkKeys := w.extra.bornMkKeys,
      targetMkKey? := w.extra.targetMkKey?, targetMk? := w.extra.targetMk?, forgedMk := w.extra.forgedMk }
  have hRecv : ∀ w p,
      (evalAuthM5MkBirthRecvSchedule P j_mk (proj w) p >>= fun r =>
        pure ((p.tag.finishPure false P r.1).1, ({
          mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1, bornMkKeys := r.2.2.1,
          targetMkKey? := r.2.2.2.1, targetMk? := r.2.2.2.2.1,
          forgedMk := (proj w).forgedMk || r.2.2.2.2.2 } : AuthM5MkBirthState S))) =
      Prod.map id proj <$> (evalAuthM5RecvSkel P (onBKeyMkBirth P j_mk) w p >>= fun r =>
        pure ((p.tag.finishPure false P r.1).1,
          ({ mst := (p.tag.finishPure false P r.1).2, nonB2RootKeys := r.2.1, extra := r.2.2 } : AuthM5WrapState S (MkBirthExtra S)))) := by
    intro w p
    have hOnB : ∀ bk dk ck sr,
        Prod.map id proj <$> (onBKeyMkBirth P j_mk w.extra p bk dk ck >>= fun e' =>
          pure ((p.tag.finishPure false P sr).1,
            ({ mst := (p.tag.finishPure false P sr).2, nonB2RootKeys := w.nonB2RootKeys, extra := e' } : AuthM5WrapState S (MkBirthExtra S)))) =
        (onBKeyMkBirth P j_mk w.extra p bk dk ck >>= fun e' =>
          pure ((p.tag.finishPure false P sr).1,
            ({ mst := (p.tag.finishPure false P sr).2, nonB2RootKeys := w.nonB2RootKeys, bornMkKeys := e'.bornMkKeys,
               targetMkKey? := e'.targetMkKey?, targetMk? := e'.targetMk?, forgedMk := e'.forgedMk } : AuthM5MkBirthState S))) :=
      fun _ _ _ _ => by simp only [map_bind, map_pure, proj, Prod.map, id_eq]
    unfold evalAuthM5MkBirthRecvSchedule evalAuthM5RecvSkel; dsimp only [proj]
    cases p.matchedSess? with
    | some s =>
      dsimp only; cases p.sameEph
      · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, bind_assoc, pure_bind]
        refine bind_congr fun _ => ?_; rw [← map_bind, hOnB]; unfold onBKeyMkBirth
        cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
        | none => simp | some _ => dsimp only; split_ifs <;> simp
      · simp only [↓reduceIte]
        cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with | none => simp | some _ => dsimp only; split_ifs <;> simp
    | none =>
      dsimp only; simp only [map_bind, bind_assoc]
      refine bind_congr fun dkp => bind_congr fun _ => ?_
      cases p.isUncorruptedHonestSender
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases P.spqrInitRecv dkp.1.pqrKey p.msg.pqRatchetMsg with | none => simp | some _ => dsimp only; cases P.aeadDec _ _ _ <;> simp
      · simp only [↓reduceIte]; cases w.nonB2RootKeys.contains dkp.1.rootKey
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]; rw [← map_bind, hOnB]; unfold onBKeyMkBirth
          cases P.spqrInitRecv dkp.1.pqrKey p.msg.pqRatchetMsg with
          | none => simp | some _ => dsimp only; split_ifs <;> simp
        · simp
  exact simulateQ_proj_inv_obs_m5 (proj := proj) (Inv := fun _ => True)
    (impl1 := fun q => StateT.mk (authM5WrapStep P (onBKeyMkBirth P j_mk) q))
    (impl2 := fun q => StateT.mk (authM5MkBirthStep S P j_mk q))
    (fun gq w _ => ⟨by
      simp only [StateT.run_mk]; cases gq with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        unfold authM5MkBirthStep authM5WrapStep; dsimp only [proj]; split; · simp
        simp only [map_bind]; refine bind_congr fun p? => ?_
        cases p? with | none => simp | some _ => simp only [map_bind]; exact bind_congr fun _ => by simp
      | recvOPK k j o msg | recvNoOPK k j l msg =>
        unfold authM5MkBirthStep authM5WrapStep; dsimp only [proj]
        first
        | (cases prepareAuthM5RecvOPKPure false P k j o msg w.mst with | none => simp | some p => exact hRecv w p)
        | (cases prepareAuthM5RecvNoOPKPure false P k j l msg w.mst with | none => simp | some p => exact hRecv w p)
      | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
        unfold authM5MkBirthStep authM5WrapStep; dsimp only [proj]; simp only [map_bind]; exact bind_congr fun _ => by simp,
      fun _ _ => trivial⟩)
    A.run (AuthM5WrapState.empty {} secb) trivial (fun x => pure x.2.extra.forgedMk) (fun x => pure x.2.forgedMk) (fun _ _ => rfl)

/-- Exact equivalence between `runAuthM5MkBirth` at index `j_mk` and the `j_mk`-projection of
    `runAuthM5GlobalMk`. -/
theorem evalDist_mkBirth_eq_globalMk (S : Setup) (P : Primitives) (A : AuthAdversary S)
    (j_mk : Nat) :
    𝒟[runAuthM5MkBirth S P A j_mk] =
      𝒟[runAuthM5GlobalMk S P A >>= fun gSt => pure (gSt.extra.forgedMkIndices.contains j_mk)] := by
  rw [runAuthM5MkBirth_eq_wrap]; symm
  let projE : GlobalMkExtra S → MkBirthExtra S := fun e =>
    let tk? := (e.bornMkKeys.find? (fun p => p.2 == j_mk)).map Prod.fst
    { bornMkKeys := e.bornMkKeys.map Prod.fst, targetMkKey? := tk?,
      targetMk? := tk?.bind (fun k => (e.globalMkCache.find? (fun c => c.1 == k)).map Prod.snd),
      forgedMk := e.forgedMkIndices.contains j_mk }
  let Inv : GlobalMkExtra S → Prop := fun e =>
    (∀ p ∈ e.bornMkKeys, p.2 < e.bornMkKeys.length) ∧
    (∀ k1 i1 k2 i2, (k1, i1) ∈ e.bornMkKeys → (k2, i2) ∈ e.bornMkKeys → (k1 = k2 ↔ i1 = i2)) ∧
    (∀ mkKey, (e.globalMkCache.find? (fun c => c.1 == mkKey)).isSome = (e.bornMkKeys.map Prod.fst).contains mkKey)
  refine runAuthM5Wrap_proj_evalDist P (onBKeyGlobalMk P) (onBKeyMkBirth P j_mk) {} {} projE Inv
    ⟨by simp [projE], by simp, by simp, by simp⟩
    (fun e p bk dk _ ⟨hLt, hBij, hCacheIff⟩ => ?_)
    (fun e => e.forgedMkIndices.contains j_mk) (fun e => e.forgedMk) (fun _ _ => rfl) A
  constructor
  · intro f; unfold onBKeyMkBirth onBKeyGlobalMk; dsimp only [projE]
    cases P.spqrInitRecv dk.pqrKey p.msg.pqRatchetMsg with
    | none => simp
    | some sp =>
      rcases sp with ⟨_, spqrSalt?⟩; dsimp only
      set mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
      set bornL := e.bornMkKeys.map Prod.fst
      set tk0? := (e.bornMkKeys.find? (fun q => q.2 == j_mk)).map Prod.fst
      set rmk := recordMkKey e.bornMkKeys mkKey with hRmk
      obtain ⟨_, _, _, _, hMap', hTk', hIdx', _, _⟩ := recordKey_spec e.bornMkKeys mkKey hLt hBij
      simp only [← recordMkKey_eq_recordKey, ← hRmk] at hMap' hTk' hIdx'
      have hForgEq : ∀ (b : Bool), rmk.1 = j_mk →
          (e.forgedMkIndices.contains j_mk || b) =
          (if b then rmk.1 :: e.forgedMkIndices else e.forgedMkIndices).contains j_mk :=
        fun b h => by rw [h]; cases b <;> simp
      have hForgNe : ∀ (b : Bool), rmk.1 ≠ j_mk →
          (if b then rmk.1 :: e.forgedMkIndices else e.forgedMkIndices).contains j_mk =
          e.forgedMkIndices.contains j_mk :=
        fun b h => by cases b <;> [rfl; exact Bool.eq_iff_iff.mpr (by simp [Ne.symm h])]
      simp only [List.length_map]
      cases hCont : bornL.contains mkKey
      · have hNoneC : e.globalMkCache.find? (fun c => c.1 == mkKey) = none := by
          have h := hCacheIff mkKey; rw [hCont] at h; exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)
        have hMapN : rmk.2.map Prod.fst = mkKey :: bornL := by rw [hMap', hCont]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte, evalGlobalMkCache, hNoneC, bind_assoc, pure_bind]
        by_cases hLen : e.bornMkKeys.length = j_mk
        · have hLenB : (e.bornMkKeys.length == j_mk) = true := beq_iff_eq.mpr hLen
          have hTkN : (rmk.2.find? (fun q => q.2 == j_mk)).map Prod.fst = some mkKey := by rw [hTk' j_mk, hCont, hLenB]; simp
          have hIdxEq : rmk.1 = j_mk := beq_iff_eq.mp (by simpa [hTkN] using hIdx' j_mk)
          simp only [hLenB, ↓reduceIte, bind_assoc, pure_bind]
          refine OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80 _ _ fun mk _ => ?_
          congr 2
          simp only [hTkN, hMapN, hForgEq _ hIdxEq, Option.bind_some, List.find?_cons, beq_self_eq_true, Option.map_some]; rfl
        · have hLenB : (e.bornMkKeys.length == j_mk) = false := beq_false_of_ne hLen
          have hTkN : (rmk.2.find? (fun q => q.2 == j_mk)).map Prod.fst = tk0? := by rw [hTk' j_mk, hCont, hLenB]; simp [tk0?]
          have hIdxNe : rmk.1 ≠ j_mk := fun hEq => by
            have h1 := hIdx' j_mk; rw [beq_iff_eq.mpr hEq, hTkN] at h1
            cases hG : e.bornMkKeys.find? (fun q => q.2 == j_mk) with
            | none => simp [tk0?, hG] at h1
            | some q0 =>
              simp only [tk0?, hG, Option.map_some] at h1
              have hIn : bornL.contains mkKey = true :=
                List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q0, List.mem_of_find?_eq_some hG, Option.some.inj (beq_iff_eq.mp h1.symm)⟩)
              rw [hCont] at hIn; cases hIn
          simp only [hLenB, Bool.false_eq_true, ↓reduceIte, pure_bind]
          refine ((OracleComp.evalDist_bind_congr_of_support sampleMessageKeys80 _ _ fun mk _ => ?_).trans
            (OracleComp.evalDist_bind_const sampleMessageKeys80 _)).symm
          congr 2
          have hTmkEq : tk0?.bind (fun k => (((mkKey, mk) :: e.globalMkCache).find? (fun c => c.1 == k)).map Prod.snd) =
              tk0?.bind (fun k => (e.globalMkCache.find? (fun c => c.1 == k)).map Prod.snd) := by
            dsimp only [tk0?]
            cases hG : e.bornMkKeys.find? (fun q => q.2 == j_mk) with
            | none => rfl
            | some q0 =>
              have hNeK : mkKey ≠ q0.1 := fun h => by
                have hIn : bornL.contains mkKey = true :=
                  List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q0, List.mem_of_find?_eq_some hG, h.symm⟩)
                rw [hCont] at hIn; cases hIn
              simp [beq_false_of_ne hNeK]
          simp only [hTkN, hMapN, hForgNe _ hIdxNe, hTmkEq]; rfl
      · have hIsSome := hCacheIff mkKey; rw [hCont] at hIsSome
        obtain ⟨⟨_, _⟩, hFindC⟩ := Option.isSome_iff_exists.mp hIsSome
        have hTkN : (rmk.2.find? (fun q => q.2 == j_mk)).map Prod.fst = tk0? := by rw [hTk' j_mk, hCont]; rfl
        have hMapN : rmk.2.map Prod.fst = bornL := by rw [hMap', hCont]; rfl
        simp only [↓reduceIte, evalGlobalMkCache, hFindC, pure_bind]
        by_cases hIsTk : tk0? = some mkKey
        · have hIdxEq : rmk.1 = j_mk := beq_iff_eq.mp (by simpa [hTkN, hIsTk] using hIdx' j_mk)
          dsimp only [tk0?] at hIsTk hTkN ⊢
          simp only [hIsTk, beq_self_eq_true, ↓reduceIte, Option.bind_some, hFindC, Option.map_some, pure_bind]
          congr 2
          simp only [hTkN, hMapN, hIsTk, hFindC, Option.bind_some, Option.map_some, hForgEq _ hIdxEq]; rfl
        · have hIdxNe : rmk.1 ≠ j_mk := fun hEq => by
            have h1 := hIdx' j_mk; rw [beq_iff_eq.mpr hEq, hTkN] at h1; exact hIsTk (beq_iff_eq.mp h1.symm)
          dsimp only [tk0?] at hIsTk hTkN ⊢
          simp only [beq_false_of_ne hIsTk, Bool.false_eq_true, ↓reduceIte, pure_bind]
          congr 2
          simp only [hTkN, hMapN, hForgNe _ hIdxNe]; rfl
  · intro e' he'; unfold onBKeyGlobalMk at he'; dsimp only at he'
    cases hSp : P.spqrInitRecv dk.pqrKey p.msg.pqRatchetMsg with
    | none => rw [hSp] at he'; simp only [support_pure, Set.mem_singleton_iff] at he'; rw [he']; exact ⟨hLt, hBij, hCacheIff⟩
    | some sp =>
      rcases sp with ⟨_, spqrSalt?⟩; rw [hSp] at he'; dsimp only at he'
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at he'
      rcases he' with ⟨mkp, hmkp, rfl⟩
      set mkKey : MkKey S := (bk, effectiveHkdfSaltBytes spqrSalt?)
      obtain ⟨_, _, hLt', hBij', hMap', _, _, _, _⟩ := recordKey_spec e.bornMkKeys mkKey hLt hBij
      simp only [← recordMkKey_eq_recordKey] at hLt' hBij' hMap'
      refine ⟨hLt', hBij', fun k0 => ?_⟩; unfold evalGlobalMkCache at hmkp
      cases hF : e.globalMkCache.find? (fun c => c.1 == mkKey) with
      | some _ =>
        rw [hF] at hmkp; simp only [support_pure, Set.mem_singleton_iff] at hmkp; subst hmkp
        rw [hMap', show (e.bornMkKeys.map Prod.fst).contains mkKey = true from by rw [← hCacheIff mkKey, hF]; rfl]
        exact hCacheIff k0
      | none =>
        rw [hF] at hmkp; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hmkp
        rcases hmkp with ⟨_, _, rfl⟩
        rw [hMap', show (e.bornMkKeys.map Prod.fst).contains mkKey = false from by rw [← hCacheIff mkKey, hF]; rfl]; dsimp only
        by_cases hEq : mkKey = k0
        · subst hEq; simp
        · simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons, beq_false_of_ne hEq, List.contains_cons,
            beq_false_of_ne (Ne.symm hEq), Bool.false_or, hCacheIff k0]

/-- Pointwise surjection invariant on `support (runAuthM5GlobalMk S P A.1)`: every forged slot index
    in `forgedSlots` comes from a forged MK birth index `< S.N_recv_tot` via `mkKey ↦ bk`. -/
private theorem support_runAuthM5GlobalMk_card_le {S : Setup} (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∀ gSt ∈ support (runAuthM5GlobalMk S P A.1),
      ∑ cSlot ∈ Finset.range S.N_recv_tot, 𝒟[(pure (gSt.extra.forgedSlots.contains cSlot) : ProbComp Bool)] {true} ≤
      ∑ j_mk ∈ Finset.range S.N_recv_tot, 𝒟[(pure (gSt.extra.forgedMkIndices.contains j_mk) : ProbComp Bool)] {true} := by
  let Inv : Nat → GlobalMkExtra S → Prop := fun k e =>
    e.bornKeys.length + k ≤ S.N_recv_tot ∧ e.bornMkKeys.length + k ≤ S.N_recv_tot ∧
    (∀ p ∈ e.bornKeys, p.2 < e.bornKeys.length) ∧
    (∀ bk1 i1 bk2 i2, (bk1, i1) ∈ e.bornKeys → (bk2, i2) ∈ e.bornKeys → (bk1 = bk2 ↔ i1 = i2)) ∧
    (∀ p ∈ e.bornMkKeys, p.2 < e.bornMkKeys.length) ∧
    (∀ k1 i1 k2 i2, (k1, i1) ∈ e.bornMkKeys → (k2, i2) ∈ e.bornMkKeys → (k1 = k2 ↔ i1 = i2)) ∧
    (∀ c ∈ e.forgedSlots, ∃ bk salt j, (bk, c) ∈ e.bornKeys ∧ ((bk, salt), j) ∈ e.bornMkKeys ∧
      j ∈ e.forgedMkIndices)
  intro gSt hgSt
  have hI0 := runAuthM5Wrap_recvBound_inv P b (onBKeyGlobalMk P) {} Inv
    (fun hk ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨by omega, by omega, h3, h4, h5, h6, h7⟩)
    (fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨by omega, by omega, h3, h4, h5, h6, h7⟩)
    ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
    (fun k e p bk dk _ hk ⟨hLen1, hLen2, hLt1, hBij1, hLt2, hBij2, hPair⟩ e' he' => by
      obtain ⟨_, hL1, hLt1', hBij1', _, _, _, hM1a, hM1b⟩ := recordKey_spec e.bornKeys bk hLt1 hBij1
      unfold onBKeyGlobalMk at he'; dsimp only at he'
      cases hSp : P.spqrInitRecv dk.pqrKey p.msg.pqRatchetMsg with
      | none =>
        rw [hSp] at he'; simp only [support_pure, Set.mem_singleton_iff] at he'; subst he'
        exact ⟨by dsimp only [recordBKey]; rcases hL1 with h | h <;> omega, by dsimp only; omega, hLt1', hBij1', hLt2, hBij2,
          fun c hc => by rcases hPair c hc with ⟨bk0, s0, j0, hb1, hb2, hf⟩; exact ⟨bk0, s0, j0, hM1b _ hb1, hb2, hf⟩⟩
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; rw [hSp] at he'; dsimp only at he'
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at he'
        rcases he' with ⟨⟨mk, _⟩, _, rfl⟩
        obtain ⟨_, hL2, hLt2', hBij2', _, _, _, hM2a, hM2b⟩ := recordKey_spec e.bornMkKeys (bk, effectiveHkdfSaltBytes spqrSalt?) hLt2 hBij2
        simp only [← recordMkKey_eq_recordKey] at hL2 hLt2' hBij2' hM2a hM2b
        refine ⟨by dsimp only [recordBKey]; rcases hL1 with h | h <;> omega,
          by dsimp only; rcases hL2 with h | h <;> omega,
          hLt1', hBij1', hLt2', hBij2', fun c hc => by
            dsimp only at hc ⊢; by_cases hF : (P.aeadDec mk p.ad p.msg.aeadCt).isSome = true
            · simp only [hF, ↓reduceIte] at hc ⊢
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact ⟨bk, effectiveHkdfSaltBytes spqrSalt?, _, hM1a, hM2a, List.mem_cons_self ..⟩
              · rcases hPair c hc' with ⟨bk0, s0, j0, hb1, hb2, hf⟩; exact ⟨bk0, s0, j0, hM1b _ hb1, hM2b _ hb2, List.mem_cons_of_mem _ hf⟩
            · simp only [Bool.eq_false_iff.mpr hF, Bool.false_eq_true, ↓reduceIte] at hc ⊢
              rcases hPair c hc with ⟨bk0, s0, j0, hb1, hb2, hf⟩; exact ⟨bk0, s0, j0, hM1b _ hb1, hM2b _ hb2, hf⟩⟩)
    A gSt hgSt
  rcases hI0 with ⟨_, hLenMk, _, hBij1, hLt2, hBij2, hPair⟩
  have hSumEqCard : ∀ (l : List Nat),
      ∑ i ∈ Finset.range S.N_recv_tot, 𝒟[(pure (l.contains i) : ProbComp Bool)] {true} =
        (((Finset.range S.N_recv_tot).filter (fun i => l.contains i)).card : ℝ≥0∞) := fun l => by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by cases l.contains i <;> simp
  rw [hSumEqCard, hSumEqCard]; norm_cast
  let slotOfMk : Nat → Nat := fun j =>
    match gSt.extra.bornMkKeys.find? (fun p => p.2 == j) with
    | none => 0
    | some ((bk, _), _) => match gSt.extra.bornKeys.find? (fun p => p.1 == bk) with | none => 0 | some (_, c) => c
  have hSub : (Finset.range S.N_recv_tot).filter (fun i => gSt.extra.forgedSlots.contains i) ⊆
      ((Finset.range S.N_recv_tot).filter (fun j => gSt.extra.forgedMkIndices.contains j)).image slotOfMk := by
    intro c hc; simp only [Finset.mem_filter, Finset.mem_range, List.contains_iff_mem] at hc
    rcases hPair c hc.2 with ⟨bk, salt, j, hMem1, hMem2, hMemF⟩
    refine Finset.mem_image.mpr ⟨j, by simp only [Finset.mem_filter, Finset.mem_range, List.contains_iff_mem]; exact ⟨Nat.lt_of_lt_of_le (hLt2 _ hMem2) (by omega), hMemF⟩, ?_⟩
    dsimp only [slotOfMk]
    have hSome2 : (gSt.extra.bornMkKeys.find? (fun p => p.2 == j)).isSome = true :=
      List.find?_isSome.mpr ⟨((bk, salt), j), hMem2, by simp⟩
    rcases Option.isSome_iff_exists.mp hSome2 with ⟨⟨⟨bk', s'⟩, j'⟩, hF2⟩
    have hBkEq : bk' = bk := congrArg Prod.fst ((hBij2 (bk', s') j' (bk, salt) j (List.mem_of_find?_eq_some hF2) hMem2).mpr (beq_iff_eq.mp (by simpa using List.find?_some hF2)))
    rw [hF2, hBkEq]
    have hSome1 : (gSt.extra.bornKeys.find? (fun p => p.1 == bk)).isSome = true :=
      List.find?_isSome.mpr ⟨(bk, c), hMem1, by simp⟩
    rcases Option.isSome_iff_exists.mp hSome1 with ⟨⟨bk1, c1⟩, hF1⟩
    dsimp only; rw [hF1]; exact (hBij1 bk1 c1 bk c (List.mem_of_find?_eq_some hF1) hMem1).mp (beq_iff_eq.mp (by simpa using List.find?_some hF1))
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

/-- **Global MK-table sum swap:**
    `∑ cSlot < N_recv_tot, Pr[SlotHalt .idealMk cSlot] ≤ ∑ j_mk < N_recv_tot, Pr[MkBirth j_mk]`. -/
theorem sum_slotHalt_idealMk_le_sum_mkBirth (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    ∑ cSlot ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5SlotHalt .idealMk S P A.1 cSlot] {true}).toReal ≤
      ∑ j_mk ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5MkBirth S P A.1 j_mk] {true}).toReal := by
  have hENN :
      ∑ cSlot ∈ Finset.range S.N_recv_tot, 𝒟[runAuthM5SlotHalt .idealMk S P A.1 cSlot] {true} ≤
      ∑ j_mk ∈ Finset.range S.N_recv_tot, 𝒟[runAuthM5MkBirth S P A.1 j_mk] {true} := by
    simp_rw [evalDist_slotHalt_idealMk_eq_globalMk, evalDist_mkBirth_eq_globalMk,
      evalDist_bind_true_eq_probExpect]
    rw [← probExpect_finset_sum, ← probExpect_finset_sum]
    exact probExpect_mono_of_support (runAuthM5GlobalMk S P A.1) _ _
      (support_runAuthM5GlobalMk_card_le P b A)
  have hTop : (∑ j_mk ∈ Finset.range S.N_recv_tot,
      𝒟[runAuthM5MkBirth S P A.1 j_mk] {true}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top _ _)
  rw [← ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top _ _),
      ← ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top _ _)]
  exact ENNReal.toReal_mono hTop hENN

/-- **Assembled recv-side PRF + sum-swap bound for `runAuthM5MonB S.N_send_tot` (`G4_unifSend`):**
    Bounds `Pr[runAuthM5MonB S.N_send_tot = true]` by `N_recv_tot * PrfChainKey(ckRecv) +
    N_recv_tot * PrfMsgKeys(mkRecv) + ∑ j_mk < N_recv_tot, Pr[runAuthM5MkBirth j_mk = true]`. -/
theorem authM5_monB_unifSend_le (S : Setup) (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    (𝒟[runAuthM5MonB S.N_send_tot S P A.1] {true}).toReal ≤
      (S.N_recv_tot : ℝ) * (PrfChainKey P (prfCkRecvReductionAuth1Key S b A)).toReal +
      (S.N_recv_tot : ℝ) * (PrfMsgKeys P (prfMkRecvReductionAuth1Key S b A)).toReal +
      ∑ j_mk ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5MkBirth S P A.1 j_mk] {true}).toReal := by
  have h1 : (𝒟[runAuthM5MonB S.N_send_tot S P A.1] {true}).toReal =
      (𝒟[runAuthM5UnifSend S P A.1] {true}).toReal := by
    rw [evalDist_monB_end_eq_unifSend S P b A]
  have h2 := prob_unifSend_le_sum_slotTrack S P b A
  have h3 : ∑ cSlot ∈ Finset.range S.N_recv_tot,
      (𝒟[runAuthM5SlotTrack S P A.1 cSlot] {true}).toReal =
      ∑ cSlot ∈ Finset.range S.N_recv_tot,
        (𝒟[runAuthM5SlotHalt (.sampleMkSeed (realCkSeedDist P)) S P A.1 cSlot] {true}).toReal := by
    refine Finset.sum_congr rfl fun cSlot _ => ?_
    rw [evalDist_slotTrack_eq_slotHalt_real]
  have h4 := sum_slotHalt_real_sub_idealCk_le S P b A
  have h5 := sum_slotHalt_idealCk_sub_idealMk_le S P hWF b A
  have h6 := sum_slotHalt_idealMk_le_sum_mkBirth S P b A
  linarith

end Proofs.SignalPqxdh.Security

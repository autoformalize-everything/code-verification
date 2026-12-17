/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Base -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5CkSend
import Computational.Proofs.SignalPqxdh.Security.AuthSubHops1to3F
import Computational.Proofs.SignalPqxdh.Security.FgGapDhC
import Computational.Proofs.SignalPqxdh.Security.RoKemHopA
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Audit M5 `G3.5_send → G3.6_send` (`RootKdfRO` on ideal send sessions)

Proves `authM5_hop_G3_5_G3_6_le`: replacing `evalRootKdfOrRo` with fresh uniform `(rk1, ck1_0)`
on ideal send sessions (and routing Type (a) recvs to `(s.rk1, s.ck1_0)` and Type (b1) recvs to
`idealRootCache (s.sid, dhRatchet)`) loses at most `2 * N_send_tot * (q_roRoot + N_sess_tot) / 2^256`.

Because Audit M5 persists `rootRoCache'` even on rejected `send*`/`recv*` queries, the bad event
`cacheHasRk rkStar rootRoCache` is directly monotonic without any side-tracking list.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## `sampleBytes32` collision bound (reused by `Auth1KeyM5BadRootRecv`) -/

@[expose] def cacheHasRkM5 (rkStar : Bytes)
    (c : List ((Bytes × Bytes) × (Bytes × Bytes))) : Bool :=
  c.any (fun (inp, _) => inp.1 == rkStar)

@[expose] def filterOutRkM5 (rkStar : Bytes)
    (c : List ((Bytes × Bytes) × (Bytes × Bytes))) : List ((Bytes × Bytes) × (Bytes × Bytes)) :=
  c.filter (fun (inp, _) => inp.1 != rkStar)

theorem evalDist_sampleBytes32_beq_leM5 (target : Bytes) :
    𝒟[sampleBytes32 >>= fun rk => pure (target == rk)] {true} ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ 256) :=
  AuthSubHops1to3.evalDist_sampleBytes32_beq_le target

theorem evalDist_sampleBytes32_any_leM5 :
    ∀ (L : List Bytes),
      𝒟[sampleBytes32 >>= fun rk => pure (L.any (fun x => x == rk))] {true} ≤
        (L.length : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256)
  | [] => by simp
  | t :: ts => by
    have h_le :
        𝒟[sampleBytes32 >>= fun rk => pure ((t :: ts).any (fun x => x == rk))] {true} ≤
        𝒟[sampleBytes32 >>= fun rk => pure (t == rk)] {true} +
        𝒟[sampleBytes32 >>= fun rk => pure (ts.any (fun x => x == rk))] {true} := by
      rw [evalDist_bind_true_eq_probExpect, evalDist_bind_true_eq_probExpect,
          evalDist_bind_true_eq_probExpect]
      let _ : MeasurableSpace Bytes := ⊤
      have _ : DiscreteMeasurableSpace Bytes := ⟨fun _ => trivial⟩
      unfold probExpect
      rw [← MeasureTheory.lintegral_add_left Measurable.of_discrete]
      apply MeasureTheory.lintegral_mono; intro rk
      simp only [List.any_cons]; cases (t == rk) <;> simp
    calc 𝒟[sampleBytes32 >>= fun rk => pure ((t :: ts).any (fun x => x == rk))] {true}
        ≤ 𝒟[sampleBytes32 >>= fun rk => pure (t == rk)] {true} +
          𝒟[sampleBytes32 >>= fun rk => pure (ts.any (fun x => x == rk))] {true} := h_le
      _ ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ 256) +
          (ts.length : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) :=
        add_le_add (evalDist_sampleBytes32_beq_leM5 t) (evalDist_sampleBytes32_any_leM5 ts)
      _ = ((t :: ts).length : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

theorem evalDist_sampleBytes32_cacheHasRkM5_le
    (cache : List ((Bytes × Bytes) × (Bytes × Bytes))) :
    𝒟[sampleBytes32 >>= fun rk => pure (cacheHasRkM5 rk cache)] {true} ≤
      (cache.length : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
  have heq : (sampleBytes32 >>= fun rk => pure (cacheHasRkM5 rk cache)) =
      (sampleBytes32 >>= fun rk => pure ((cache.map (fun e => e.1.1)).any (fun x => x == rk))) := by
    congr 1; funext rk; congr 1; unfold cacheHasRkM5; rw [List.any_map]; rfl
  rw [heq]; simpa using evalDist_sampleBytes32_any_leM5 (cache.map (fun e => e.1.1))

/-! ## Send-counter cutoff hybrid for `G3.5_send → G3.6_send` -/

private structure AuthM5SendRkState (S : Setup) where
  mst       : AuthM5State S
  sendCount : Nat := 0
  slotOfSid : List (SessionId S × Nat) := []

private def AuthM5SendRkState.empty (S : Setup) (secb : Bool) : AuthM5SendRkState S :=
  { mst := AuthM5State.empty S secb }

private def lookupSlotOfSid {S : Setup} (tbl : List (SessionId S × Nat))
    (sid : SessionId S) : Option Nat :=
  (tbl.find? (fun p => p.1 == sid)).map Prod.snd

private theorem lookupSlotOfSid_cons {S : Setup} (sid : SessionId S) (k : Nat)
    (tbl : List (SessionId S × Nat)) (sid' : SessionId S) :
    lookupSlotOfSid ((sid, k) :: tbl) sid' =
      if sid == sid' then some k else lookupSlotOfSid tbl sid' := by
  unfold lookupSlotOfSid; simp only [List.find?_cons]; cases (sid == sid') <;> rfl

/-- Factored send prelude independent of `rootRoCache`, `idealSessions`, and `idealRootCache`. -/
private structure PrepRkSend where
  uIdx           : Nat
  uEntry         : PrincipalEntry
  peerPrincipal? : Option (Nat × PrincipalEntry)
  isFreshPeer    : Bool
  isIdealSend    : Bool
  msgPlain       : Bytes
  ekASk          : Bytes
  ekAPk          : Bytes
  ss             : Bytes
  kemCt          : Bytes
  ephASk         : Bytes
  ephAPk         : Bytes
  spqrCoins      : Bytes
  spkHon         : Bool
  opkHon         : Bool
  pqspkHon       : Bool
  secrets        : Bytes
  dhRatchet      : Bytes

private def prepRkSend (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : AuthState S) : ProbComp (Option PrepRkSend) := do
  if m0.length != m1.length then return none
  if st.usedSendSessions.contains sid then return none
  let some (uIdx, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val) | return none
  let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
  let isFreshPeer : Bool :=
    match peerPrincipal? with | some (_, pEntry) => !pEntry.corrupted | none => false
  if !isFreshPeer && m0 != m1 then return none
  let msgPlain := if isFreshPeer then (if st.secb then m1 else m0) else m0
  if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then return none
  let ekASk ← sampleScalar32
  let kemCoins ← sampleCoins32
  let ephASk ← sampleScalar32
  let spqrCoins ← sampleCoins32
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then return none
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins | return none
  let ekAPk := P.x25519Base ekASk
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle
  let spkHonIdeal := checkBundleSpkHonIdeal P st.principals st.spkBundles bundle
  let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let ephAPk := P.x25519Base ephASk
  let dhRatchet := P.x25519 ephASk bundle.spkB
  return some {
    uIdx, uEntry, peerPrincipal?, isFreshPeer, isIdealSend, msgPlain,
    ekASk, ekAPk, ss, kemCt, ephASk, ephAPk, spqrCoins,
    spkHon, opkHon, pqspkHon, secrets, dhRatchet
  }

private theorem prepRkSend_spec {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : AuthState S) {p : PrepRkSend}
    (hp : some p ∈ support (prepRkSend S P sid u bundle m0 m1 st)) :
    st.usedSendSessions.contains sid = false ∧
    (p.uIdx, p.uEntry) ∈ st.principals ∧
    p.ephAPk = P.x25519Base p.ephASk ∧
    p.dhRatchet = P.x25519 p.ephASk bundle.spkB ∧
    (p.isIdealSend = true → p.peerPrincipal?.isSome = true) := by
  unfold prepRkSend at hp
  split at hp; · simp at hp
  split at hp; · simp at hp
  next hUsed =>
  cases hU : st.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp [hU] at hp
  | some pu =>
    rcases pu with ⟨uIdx, uEntry⟩; simp only [hU] at hp
    cases hP0 : findHonestPrincipal P st.principals bundle.ikB <;> (
      rw [hP0] at hp; dsimp only at hp
      iterate 2 (split at hp; · simp at hp)
      simp only [MonadAttach.mem_support_bind] at hp
      rcases hp with ⟨_, _, kemCoins, _, _, _, _, _, hp⟩
      split at hp; · simp at hp
      cases hK : P.kemEncaps bundle.pqspkB kemCoins with
      | none => simp [hK] at hp
      | some km =>
        simp only [hK, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hp; subst hp
        refine ⟨Bool.eq_false_iff.mpr hUsed, List.mem_of_find?_eq_some hU, rfl, rfl, fun hId => ?_⟩
        simp at hId ⊢)

private def finishRkSend {S : Setup} (P : Primitives) (sid : SessionId S)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (p : PrepRkSend)
    (drKey : DRKey) (roCache' : List (Bytes × DRKey))
    (rk1 ck1_0 : Bytes) (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (rst : AuthM5SendRkState S) : AuthResponse × AuthM5SendRkState S :=
  let mst := rst.mst
  let hst := mst.hyb
  let st := hst.base
  let sendIdx := rst.sendCount
  match P.spqrInitSend drKey.pqrKey p.spqrCoins with
  | none =>
    (.noneResp,
      {
        rst with
        mst := { mst with hyb := { hst with base := { st with roCache := roCache', rootRoCache := rootRoCache' } } }
        sendCount := sendIdx + 1
      })
  | some (_, spqrSalt?, pqRatchetMsg) =>
    let mkSeed := P.chainKdfSeed ck1_0
    let ck1_1 := P.chainKdfNext ck1_0
    let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
    let ad := firstMsgAD p.uEntry.ikAPk bundle.ikB p.ephAPk pqRatchetMsg
    let aeadCt := P.aeadEnc deriveMessageKeys ad p.msgPlain
    let (resp, mst') := finishAuthM5Send P sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
      bundle m0 m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk p.spkHon p.opkHon p.pqspkHon
      drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt p.msgPlain
      roCache' rootRoCache' mst
    let slotOfSid' := if p.isIdealSend then (sid, sendIdx) :: rst.slotOfSid else rst.slotOfSid
    (resp, { mst := mst', sendCount := sendIdx + 1, slotOfSid := slotOfSid' })

private theorem finishRkSend_fields {S : Setup} (P : Primitives) (sid : SessionId S)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (p : PrepRkSend)
    (drKey : DRKey) (roCache' : List (Bytes × DRKey))
    (rk1 ck1_0 : Bytes) (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (rst : AuthM5SendRkState S) :
    (finishRkSend P sid bundle m0 m1 p drKey roCache' rk1 ck1_0 rootRoCache' rst).2.sendCount =
      rst.sendCount + 1 ∧
    (finishRkSend P sid bundle m0 m1 p drKey roCache' rk1 ck1_0 rootRoCache' rst).2.mst.hyb.base.rootRoCache =
      rootRoCache' := by
  unfold finishRkSend
  cases P.spqrInitSend drKey.pqrKey p.spqrCoins with
  | none => exact ⟨rfl, rfl⟩
  | some _ => dsimp only; unfold finishAuthM5Send; dsimp only; cases p.peerPrincipal?.isSome <;> exact ⟨rfl, rfl⟩

/-- Hybrid `send` step parameterised by `sampRkAt : Nat → ProbComp Bytes` and cutoff `cut`. -/
private def authM5RkSendStep (S : Setup) (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (rst : AuthM5SendRkState S) : ProbComp (AuthResponse × AuthM5SendRkState S) := do
  let st := rst.mst.hyb.base
  let sendIdx := rst.sendCount
  let p? ← prepRkSend S P sid u bundle m0 m1 st
  match p? with
  | none => pure (.noneResp, { rst with sendCount := sendIdx + 1 })
  | some p =>
    let drRes ← (if p.isIdealSend then do
        let rk ← sampRkAt sendIdx; let ck ← sampleBytes32; let pk ← sampleBytes32
        pure ({ rootKey := rk, chainKey := ck, pqrKey := pk }, st.roCache)
      else evalHkdfOrRo true P st.roCache p.secrets : ProbComp _)
    let rkRes ← (if p.isIdealSend && decide (sendIdx < cut) then do
        let r ← sampleBytes32; let c ← sampleBytes32; pure ((r, c), st.rootRoCache)
      else evalRootKdfOrRo true P st.rootRoCache drRes.1.rootKey p.dhRatchet : ProbComp _)
    pure (finishRkSend P sid bundle m0 m1 p drRes.1 drRes.2 rkRes.1.1 rkRes.1.2 rkRes.2 rst)

/-- Shared SPQR + AEAD receive tail for `evalAuthM5RkRecvSchedule`. -/
private def spqrFinishRecv {S : Setup} (P : Primitives) (kEntry : PrincipalEntry) (msg : PreKeyMsg)
    (drKey : DRKey) (rk1 ck1_0 : Bytes)
    (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    AuthM5RecvScheduleRes S :=
  let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
  match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
  | none => (none, rc, rrc, irc, mkc)
  | some (_, spqrSalt?) =>
    match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt with
    | none => (none, rc, rrc, irc, mkc)
    | some pt => (some (drKey, rk1, P.chainKdfNext ck1_0, pt), rc, rrc, irc, mkc)

private theorem spqrFinishRecv_caches {S : Setup} (P : Primitives) (kEntry : PrincipalEntry)
    (msg : PreKeyMsg) (drKey : DRKey) (rk1 ck1_0 : Bytes) (rc rrc irc mkc) :
    let z := spqrFinishRecv (S := S) P kEntry msg drKey rk1 ck1_0 rc rrc irc mkc
    z.2.1 = rc ∧ z.2.2.1 = rrc ∧ z.2.2.2.1 = irc ∧ z.2.2.2.2 = mkc := by
  unfold spqrFinishRecv
  cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some _ => dsimp only; cases P.aeadDec _ _ _ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Hybrid receive schedule for `G3.5_send → G3.6_send` at cutoff `cut`. -/
private def evalAuthM5RkRecvSchedule {S : Setup} (P : Primitives) (cut : Nat)
    (rst : AuthM5SendRkState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    ProbComp (AuthM5RecvScheduleRes S) := do
  let mst := rst.mst
  let st := mst.hyb.base
  let matchedSess? :=
    mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr)
  let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
  match matchedSess? with
  | some s =>
    let drKey := s.drKey
    let sameEph : Bool := P.pow8 msg.ephAPk == P.pow8 s.ephAPk
    let useIdealRk : Bool :=
      match lookupSlotOfSid rst.slotOfSid s.sid with
      | some slotIdx => decide (slotIdx < cut) | none => false
    if sameEph then
      let rkRes ← (if useIdealRk then pure ((s.rk1, s.ck1_0), st.rootRoCache)
        else evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet : ProbComp _)
      pure (spqrFinishRecv P kEntry msg drKey rkRes.1.1 rkRes.1.2 st.roCache rkRes.2
        mst.idealRootCache mst.mkSaltCache)
    else
      let rkRes ← (if useIdealRk then do
          let (out, irc') ← evalIdealRootCache mst.idealRootCache s.sid dhRatchet
          pure (out, st.rootRoCache, irc')
        else do
          let (out, rrc') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
          pure (out, rrc', mst.idealRootCache) : ProbComp _)
      pure (spqrFinishRecv P kEntry msg drKey rkRes.1.1 rkRes.1.2 st.roCache rkRes.2.1
        rkRes.2.2 mst.mkSaltCache)
  | none =>
    let (drKey, roCache') ← evalHkdfOrRo true P st.roCache secrets
    let ((rk1, ck1_0), rootRoCache') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
    pure (spqrFinishRecv P kEntry msg drKey rk1 ck1_0 roCache' rootRoCache'
      mst.idealRootCache mst.mkSaltCache)

/-- Unified pure prelude for `recvOPK` and `recvNoOPK` (independent of `rootRoCache`). -/
private structure PrepRkRecv (S : Setup) where
  kEntry  : PrincipalEntry
  bEntry  : SpkBundleEntry
  opkPk?  : Option Bytes
  secrets : Bytes
  msg     : PreKeyMsg
  rRec    : _root_.SignalPqxdh.Security.RecvKemRecord
  finish  : AuthHybridState S → AuthM5RecvScheduleRes S → AuthResponse × AuthM5State S

private def prepRkRecvCore {S : Setup} (P : Primitives) (st : AuthState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (msg : PreKeyMsg) (opkId? : Option KeyId)
    (used : Bool) (opkPk? dh4? : Option Bytes)
    (mkFin : PrincipalEntry → SpkBundleEntry → List (Nat × KeyId × KeyId × Bytes) →
      AuthHybridState S → AuthM5RecvScheduleRes S → AuthResponse × AuthM5State S) :
    Option (PrepRkRecv S) :=
  if !(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == opkId? && msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) then none
  else if used then none
  else if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then none
  else match st.principals.find? (fun (idx, _) => idx == k.val),
             st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | some (_, kEntry), some (_, bEntry) =>
      let (replayOk, usedTriples') :=
        checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
      if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then none
      else match P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => none
        | some ss =>
          let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
            k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk,
            kemCt := msg.hdr.kemCt, kemSs := ss
          }
          let secrets := buildSecrets (P.x25519 bEntry.spkSk msg.hdr.ikAPk)
            (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk) (P.x25519 bEntry.spkSk msg.hdr.ekAPk) dh4? ss
          some {
            kEntry, bEntry, opkPk?, secrets, msg, rRec,
            finish := mkFin kEntry bEntry usedTriples'
          }
    | _, _ => none

private def prepRkRecv {S : Setup} (P : Primitives) (q : AuthQuery S)
    (st : AuthState S) : Option (PrepRkRecv S) :=
  match q with
  | .recvOPK k j o msg =>
    match st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
    | none => none
    | some (_, oEntry) =>
      if oEntry.consumed then none
      else prepRkRecvCore P st k j msg (some (UInt32.ofNat o.val))
        (st.usedRecvOPK.contains (k.val, j.val, o.val))
        (some oEntry.opkPk) (some (P.x25519 oEntry.opkSk msg.hdr.ekAPk))
        (fun kE bE ut => finishAuthM5RecvOPK true P k j o kE bE oEntry ut msg)
  | .recvNoOPK k j l msg =>
    prepRkRecvCore P st k j msg none (st.usedRecvNoOPK.contains (k.val, j.val, l.val))
      none none (fun kE bE ut => finishAuthM5RecvNoOPK true P k j l kE bE ut msg)
  | _ => none

private theorem prepRkRecv_rootRoCache {S : Setup} (P : Primitives) (q : AuthQuery S)
    (st : AuthState S) (c : List ((Bytes × Bytes) × (Bytes × Bytes))) :
    prepRkRecv P q { st with rootRoCache := c } = prepRkRecv P q st := by
  cases q <;> rfl

/-- Direct `ProbComp` hybrid step for `G3.5_send → G3.6_send`. -/
private def authM5RkStep (S : Setup) (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat) (q : AuthQuery S)
    (rst : AuthM5SendRkState S) : ProbComp (AuthResponse × AuthM5SendRkState S) := do
  let mst := rst.mst
  let hst := mst.hyb
  let st := hst.base
  if st.hasWonAuth then
    match q with
    | .sendOPK _ _ _ _ _ | .sendNoOPK _ _ _ _ _ =>
      return (.noneResp, { rst with sendCount := rst.sendCount + 1 })
    | _ => return (.noneResp, rst)
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then return (.noneResp, { rst with sendCount := rst.sendCount + 1 })
    authM5RkSendStep S P sampRkAt cut (.sendOPK u i) u bundle m0 m1 rst
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then return (.noneResp, { rst with sendCount := rst.sendCount + 1 })
    authM5RkSendStep S P sampRkAt cut (.sendNoOPK u i) u bundle m0 m1 rst
  | .recvOPK _ _ _ _ | .recvNoOPK _ _ _ _ =>
    match prepRkRecv P q st with
    | none => return (.noneResp, rst)
    | some pr =>
      let hstDec := { hst with recvKemRecs := pr.rRec :: hst.recvKemRecs }
      let rstDec := { rst with mst := { mst with hyb := hstDec } }
      let schedRes ← evalAuthM5RkRecvSchedule P cut rstDec pr.kEntry pr.bEntry pr.opkPk? pr.secrets pr.msg
      let (resp, mst') := pr.finish hstDec schedRes
      return (resp, { rst with mst := mst' })
  | q_other => do
    let (resp, st') ← (pqxdhAuthImpl1KeyG true true S P q_other).run st
    return (resp, { rst with mst := { mst with hyb := { hst with base := st' } } })

private def authM5RkImpl (S : Setup) (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat) :
    QueryImpl (authSpec S) (StateT (AuthM5SendRkState S) ProbComp) :=
  fun q => StateT.mk (authM5RkStep S P sampRkAt cut q)

private def authM5RkCutExp (cut : Nat) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let initSt := AuthM5SendRkState.empty S secb
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5SendRkState S) ProbComp) +
    authM5RkImpl S P (fun _ => sampleBytes32) cut
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  finalizeAuthM5 S P true secb b' finalSt.mst

private noncomputable def authM5RkCutAdv (cut : Nat) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ℝ :=
  (𝒟[authM5RkCutExp cut S P A].boolBias).toReal

private theorem authM5RkStep_recv_eq {S : Setup} (P : Primitives)
    (samp : Nat → ProbComp Bytes) (cut : Nat) (q : AuthQuery S) (rst : AuthM5SendRkState S)
    (hWon : rst.mst.hyb.base.hasWonAuth = false) (hRecv : isAuthRecvQuery (.inr q)) :
    authM5RkStep S P samp cut q rst =
      match prepRkRecv P q rst.mst.hyb.base with
      | none => pure (.noneResp, rst)
      | some pr => do
        let hstDec := { rst.mst.hyb with recvKemRecs := pr.rRec :: rst.mst.hyb.recvKemRecs }
        let schedRes ← evalAuthM5RkRecvSchedule P cut { rst with mst := { rst.mst with hyb := hstDec } }
          pr.kEntry pr.bEntry pr.opkPk? pr.secrets pr.msg
        let (resp, mst') := pr.finish hstDec schedRes
        return (resp, { rst with mst := mst' }) := by
  unfold authM5RkStep; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => rfl
  | _ => exact False.elim hRecv

/-! ## Boundary equivalences (`cut = 0` ↔ `.g3_5_send`, `cut = S.N_send_tot` ↔ `.g3_6_send`) -/

private theorem map_mst_authM5RkSendStep_aux (S : Setup) (P : Primitives) (cut : Nat)
    (stage : AuthM5Stage)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (rst : AuthM5SendRkState S)
    (hCutEq : decide (rst.sendCount < cut) = stage.idealRkSend)
    (hStFlags : stage.idealFreshAead = false ∧ stage.idealCkSend = false ∧ stage.idealMkSend = false) :
    Prod.map id AuthM5SendRkState.mst <$>
      authM5RkSendStep S P (fun _ => sampleBytes32) cut sid u bundle m0 m1 rst =
    authM5SendStep stage S P sid u bundle m0 m1 rst.mst := by
  unfold authM5RkSendStep prepRkSend finishRkSend authM5SendStep
  simp only [hCutEq, hStFlags.1, hStFlags.2.1, hStFlags.2.2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases (m0.length != m1.length); swap; · simp only [↓reduceIte, pure_bind, map_pure, Prod.map, id_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases rst.mst.hyb.base.usedSendSessions.contains sid; swap; · simp only [↓reduceIte, pure_bind, map_pure, Prod.map, id_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases rst.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp only [pure_bind, map_pure, Prod.map, id_eq]
  | some p =>
    rcases p with ⟨_, uEntry⟩; dsimp only
    cases findHonestPrincipal P rst.mst.hyb.base.principals bundle.ikB
    on_goal 1 => dsimp only
    on_goal 2 =>
      rename_i pe; rcases pe with ⟨_, pE⟩; dsimp only
      rcases Bool.eq_false_or_eq_true pE.corrupted with hC | hC <;> simp only [hC]
    all_goals (
      cases m0 != m1 <;> (
        simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, pure_bind, map_pure, Prod.map, id_eq]
        all_goals (
          cases koskBundleOk P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles
              rst.mst.hyb.base.opkEntries rst.mst.hyb.base.advKeys bundle
          · simp only [Bool.not_false, ↓reduceIte, pure_bind, map_pure, Prod.map, id_eq]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, map_bind]
            refine bind_congr fun _ => bind_congr fun kemCoins => bind_congr fun _ => bind_congr fun spqrCoins => ?_
            cases (P.sigVerify _ _ _ && P.sigVerify _ _ _)
            · simp only [Bool.not_false, ↓reduceIte, pure_bind, map_pure, Prod.map, id_eq]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases P.kemEncaps bundle.pqspkB kemCoins with
              | none => simp only [pure_bind, map_pure, Prod.map, id_eq]
              | some km =>
                rcases km with ⟨_, _⟩
                simp only [Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.true_and,
                  Bool.false_or, Bool.true_or, Bool.false_eq_true, ↓reduceIte, pure_bind]
                try cases (checkBundleSpkHonIdeal P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles bundle &&
                  (checkBundleProvenanceExact P rst.mst.hyb.base.principals rst.mst.hyb.base.spkBundles
                    rst.mst.hyb.base.opkEntries bundle).2.2)
                all_goals (
                  simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                    sampleDRKey96, bind_assoc, pure_bind, map_bind]
                  try cases stage.idealRkSend
                  all_goals (
                    try simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
                    repeat' (refine bind_congr fun _ => ?_)
                    cases P.spqrInitSend _ spqrCoins <;> simp [Prod.map])))))

private theorem authM5Step_recv_eq_prepRkRecv {S : Setup} (stage : AuthM5Stage) (P : Primitives)
    (q : AuthQuery S) (mst : AuthM5State S) (hWon : mst.hyb.base.hasWonAuth = false)
    (hRecv : isAuthRecvQuery (.inr q)) :
    authM5Step stage true S P q mst =
      match prepRkRecv P q mst.hyb.base with
      | none => pure (.noneResp, mst)
      | some pr => do
        let hstDec := { mst.hyb with recvKemRecs := pr.rRec :: mst.hyb.recvKemRecs }
        let schedRes ← evalAuthM5RecvSchedule stage P { mst with hyb := hstDec }
          pr.kEntry pr.bEntry pr.opkPk? pr.secrets pr.msg
        return pr.finish hstDec schedRes := by
  unfold authM5Step prepRkRecv prepRkRecvCore
  simp only [hWon, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | recvOPK k j ol msg | recvNoOPK k j ol msg =>
    dsimp only
    iterate 3 (split; · first | rfl | (cases mst.hyb.base.opkEntries.find? _ with | none => rfl | some po => dsimp only; cases po.2.consumed <;> rfl))
    cases mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => first | rfl | (cases mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, ol.val)) with | none => rfl | some po => rcases po with ⟨_, oE⟩; dsimp only; cases oE.consumed <;> rfl)
    | some pk =>
      rcases pk with ⟨_, _⟩
      cases mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => first | rfl | (cases mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, ol.val)) with | none => rfl | some po => rcases po with ⟨_, oE⟩; dsimp only; cases oE.consumed <;> rfl)
      | some pb =>
        rcases pb with ⟨_, bE⟩
        try (
          cases mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, ol.val))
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

private theorem map_mst_authM5RkStep_eq (S : Setup) (P : Primitives) (cut : Nat) (stage : AuthM5Stage)
    (gq : AuthQuery S) (rst : AuthM5SendRkState S)
    (hSend : isAuthSendQuery (.inr gq) → ∀ sid u bu m0 m1,
      Prod.map id AuthM5SendRkState.mst <$>
        authM5RkSendStep S P (fun _ => sampleBytes32) cut sid u bu m0 m1 rst =
      authM5SendStep stage S P sid u bu m0 m1 rst.mst)
    (hRecv : ∀ kEntry bEntry opkPk? secrets msg rRec,
      evalAuthM5RkRecvSchedule P cut
        { rst with mst := { rst.mst with hyb := { rst.mst.hyb with recvKemRecs := rRec :: rst.mst.hyb.recvKemRecs } } }
        kEntry bEntry opkPk? secrets msg =
      evalAuthM5RecvSchedule stage P
        { rst.mst with hyb := { rst.mst.hyb with recvKemRecs := rRec :: rst.mst.hyb.recvKemRecs } }
        kEntry bEntry opkPk? secrets msg) :
    Prod.map id AuthM5SendRkState.mst <$> authM5RkStep S P (fun _ => sampleBytes32) cut gq rst =
      authM5Step stage true S P gq rst.mst := by
  cases hWon : rst.mst.hyb.base.hasWonAuth with
  | true =>
    unfold authM5RkStep authM5Step
    cases gq <;> simp only [hWon, Bool.true_and, ↓reduceIte, map_pure, Prod.map, id_eq]
  | false =>
    by_cases hIsRecv : isAuthRecvQuery (.inr gq)
    · rw [authM5RkStep_recv_eq P _ cut gq rst hWon hIsRecv, authM5Step_recv_eq_prepRkRecv stage P gq rst.mst hWon hIsRecv]
      cases prepRkRecv P gq rst.mst.hyb.base with
      | none => simp [Prod.map]
      | some pr => dsimp only; rw [hRecv, map_bind]; exact bind_congr fun _ => by simp [Prod.map]
    · unfold authM5RkStep authM5Step; simp only [hWon, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      cases gq with
      | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
        dsimp only; split
        · simp only [map_pure, Prod.map, id_eq]
        · exact hSend trivial _ u bundle m0 m1
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hIsRecv trivial)
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
        rw [map_bind]; exact bind_congr fun _ => by simp [Prod.map]

private theorem spqrFinishRecv_eq_pure_match {S : Setup} (P : Primitives)
    (kEntry : PrincipalEntry) (msg : PreKeyMsg) (drKey : DRKey) (rk1 ck1_0 : Bytes) (rc rrc irc mkc) :
    (pure (spqrFinishRecv (S := S) P kEntry msg drKey rk1 ck1_0 rc rrc irc mkc) : ProbComp _) =
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none => pure (none, rc, rrc, irc, mkc)
      | some (_, spqrSalt?) =>
        match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
            (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
        | none => pure (none, rc, rrc, irc, mkc)
        | some pt => pure (some (drKey, rk1, P.chainKdfNext ck1_0, pt), rc, rrc, irc, mkc) := by
  unfold spqrFinishRecv
  cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
  | none => rfl | some _ => dsimp only; cases P.aeadDec _ _ _ <;> rfl

private theorem evalAuthM5RkRecvSchedule_zero (P : Primitives) {S : Setup}
    (rst : AuthM5SendRkState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    evalAuthM5RkRecvSchedule P 0 rst kEntry bEntry opkPk? secrets msg =
    evalAuthM5RecvSchedule .g3_5_send P rst.mst kEntry bEntry opkPk? secrets msg := by
  unfold evalAuthM5RkRecvSchedule evalAuthM5RecvSchedule
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend, AuthM5Stage.forcedNone]
  simp only [Nat.not_lt_zero, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases rst.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none =>
    exact bind_congr fun _ => bind_congr fun _ => spqrFinishRecv_eq_pure_match P kEntry msg _ _ _ _ _ _ _
  | some s =>
    dsimp only
    cases lookupSlotOfSid rst.slotOfSid s.sid <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind] <;>
      exact bind_congr fun _ => spqrFinishRecv_eq_pure_match P kEntry msg _ _ _ _ _ _ _

private theorem authM5RkCutExp_zero_eq (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    authM5RkCutExp 0 S P A = authM5Exp .g3_5_send S P A := by
  unfold authM5RkCutExp authM5Exp authM5ExpWith
  apply bind_congr; intro secb
  have hsim := _root_.Proofs.SignalPqxdh.Security.map_proj_simulateQ
    AuthM5SendRkState.mst
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5SendRkState S) ProbComp) +
      authM5RkImpl S P (fun _ => sampleBytes32) 0)
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
      pqxdhAuthM5Impl1Key .g3_5_send true S P)
    (fun q rst => by
      cases q with
      | inl _ => simp [QueryImpl.liftTarget, StateT.run_monadLift, Prod.map]
      | inr gq =>
        exact map_mst_authM5RkStep_eq S P 0 .g3_5_send gq rst
          (fun _ sid u bu m0 m1 => map_mst_authM5RkSendStep_aux S P 0 .g3_5_send
            sid u bu m0 m1 rst (by simp [AuthM5Stage.idealRkSend]) ⟨rfl, rfl, rfl⟩)
          (fun kE bE opk sec msg rRec => evalAuthM5RkRecvSchedule_zero P _ kE bE opk sec msg))
    A.run (AuthM5SendRkState.empty S secb)
  dsimp only [AuthM5SendRkState.empty] at hsim ⊢
  rw [← hsim, bind_map_left]; rfl

/-! ## Well-formedness and query invariants -/

private structure AuthM5RkWf {S : Setup} (P : Primitives) (rst : AuthM5SendRkState S) : Prop where
  spk_wf : ∀ p ∈ rst.mst.hyb.base.spkBundles,
    p.2.spkSk.length = 32 ∧ p.2.spkPk = P.x25519Base p.2.spkSk
  slot_lt : ∀ p ∈ rst.slotOfSid, p.2 < rst.sendCount
  slot_unique : ∀ p1 ∈ rst.slotOfSid, ∀ p2 ∈ rst.slotOfSid, p1.2 = p2.2 → p1 = p2
  slot_used : ∀ p ∈ rst.slotOfSid, rst.mst.hyb.base.usedSendSessions.contains p.1 = true
  ideal_has_slot : ∀ s ∈ rst.mst.hyb.idealSessions,
    rst.mst.hyb.base.usedSendSessions.contains s.sid = true ∧
    (∃ k, lookupSlotOfSid rst.slotOfSid s.sid = some k ∧ k < rst.sendCount) ∧
    (∃ ephASk, s.ephAPk = P.x25519Base ephASk)
  ideal_sid_nodup : ∀ s1 ∈ rst.mst.hyb.idealSessions, ∀ s2 ∈ rst.mst.hyb.idealSessions,
    s1.sid = s2.sid → s1 = s2
  ideal_sender_hon : ∀ s ∈ rst.mst.hyb.idealSessions,
    ∃ p ∈ rst.mst.hyb.base.principals, p.2.ikAPk = s.ikAPk
  irc_has_used : ∀ e ∈ rst.mst.idealRootCache,
    rst.mst.hyb.base.usedSendSessions.contains e.1.1 = true

private theorem authM5RkWf_empty (S : Setup) (P : Primitives) (secb : Bool) :
    AuthM5RkWf P (AuthM5SendRkState.empty S secb) :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h),
   (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem AuthM5RkWf.bump {S : Setup} {P : Primitives} {rst : AuthM5SendRkState S}
    (hWf : AuthM5RkWf P rst) : AuthM5RkWf P { rst with sendCount := rst.sendCount + 1 } :=
  ⟨hWf.spk_wf, fun p hp => Nat.lt_succ_of_lt (hWf.slot_lt p hp), hWf.slot_unique, hWf.slot_used,
    fun s hs => let ⟨hu, ⟨k, hk, hlt⟩, he⟩ := hWf.ideal_has_slot s hs
      ⟨hu, ⟨k, hk, Nat.lt_succ_of_lt hlt⟩, he⟩,
    hWf.ideal_sid_nodup, hWf.ideal_sender_hon, hWf.irc_has_used⟩

private theorem AuthM5RkWf.withRecv {S : Setup} {P : Primitives} {rst : AuthM5SendRkState S}
    (hWf : AuthM5RkWf P rst) (rRec : _root_.SignalPqxdh.Security.RecvKemRecord) :
    AuthM5RkWf P { rst with mst := { rst.mst with hyb := { rst.mst.hyb with recvKemRecs := rRec :: rst.mst.hyb.recvKemRecs } } } :=
  ⟨hWf.spk_wf, hWf.slot_lt, hWf.slot_unique, hWf.slot_used, hWf.ideal_has_slot,
   hWf.ideal_sid_nodup, hWf.ideal_sender_hon, hWf.irc_has_used⟩

private theorem AuthM5RkWf.ofRecvFin {S : Setup} {P : Primitives} {rst : AuthM5SendRkState S}
    (hWf : AuthM5RkWf P rst) {mst' : AuthM5State S}
    (h1 : mst'.hyb.base.spkBundles = rst.mst.hyb.base.spkBundles)
    (h2 : mst'.hyb.base.usedSendSessions = rst.mst.hyb.base.usedSendSessions)
    (h3 : mst'.hyb.base.principals = rst.mst.hyb.base.principals)
    (h5 : mst'.hyb.idealSessions = rst.mst.hyb.idealSessions)
    (hIrc : ∀ e ∈ mst'.idealRootCache, rst.mst.hyb.base.usedSendSessions.contains e.1.1 = true) :
    AuthM5RkWf P { rst with mst := mst' } :=
  ⟨fun p hp => hWf.spk_wf p (h1 ▸ hp), hWf.slot_lt, hWf.slot_unique,
   fun p hp => h2 ▸ hWf.slot_used p hp,
   fun s hs => let ⟨hu, hsl, he⟩ := hWf.ideal_has_slot s (h5 ▸ hs); ⟨h2 ▸ hu, hsl, he⟩,
   fun s1 hs1 s2 hs2 => hWf.ideal_sid_nodup s1 (h5 ▸ hs1) s2 (h5 ▸ hs2),
   fun s hs => let ⟨p, hp, hik⟩ := hWf.ideal_sender_hon s (h5 ▸ hs); ⟨p, h3 ▸ hp, hik⟩,
   fun e he => h2 ▸ hIrc e he⟩

private theorem AuthM5RkWf.withBase {S : Setup} {P : Primitives} {rst : AuthM5SendRkState S}
    (hWf : AuthM5RkWf P rst) (st' : AuthState S)
    (hSpk : ∀ p ∈ st'.spkBundles, p.2.spkSk.length = 32 ∧ p.2.spkPk = P.x25519Base p.2.spkSk)
    (hUsed : st'.usedSendSessions = rst.mst.hyb.base.usedSendSessions)
    (hPrin : ∀ s ∈ rst.mst.hyb.idealSessions, ∃ p ∈ st'.principals, p.2.ikAPk = s.ikAPk) :
    AuthM5RkWf P { rst with mst := { rst.mst with hyb := { rst.mst.hyb with base := st' } } } :=
  ⟨hSpk, hWf.slot_lt, hWf.slot_unique,
    fun p hp => hUsed ▸ hWf.slot_used p hp,
    fun s hs => let ⟨hu, hsl, he⟩ := hWf.ideal_has_slot s hs; ⟨hUsed ▸ hu, hsl, he⟩,
    hWf.ideal_sid_nodup, hPrin, fun e he => hUsed ▸ hWf.irc_has_used e he⟩

private theorem AuthM5RkWf.afterFinishRkSend {S : Setup} {P : Primitives} {rst : AuthM5SendRkState S}
    (hWf : AuthM5RkWf P rst) (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (p : PrepRkSend) (drKey : DRKey) (roCache' : List (Bytes × DRKey))
    (rk1 ck1_0 : Bytes) (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (hUsed : rst.mst.hyb.base.usedSendSessions.contains sid = false)
    (hpMem : (p.uIdx, p.uEntry) ∈ rst.mst.hyb.base.principals)
    (hEph : p.ephAPk = P.x25519Base p.ephASk) :
    AuthM5RkWf P (finishRkSend P sid bundle m0 m1 p drKey roCache' rk1 ck1_0 rootRoCache' rst).2 := by
  have hNotMem : ∀ s ∈ rst.mst.hyb.idealSessions, s.sid ≠ sid := fun s hs hEq => by
    have hu := (hWf.ideal_has_slot s hs).1; rw [hEq, hUsed] at hu; cases hu
  have hConsU : ∀ s0, rst.mst.hyb.base.usedSendSessions.contains s0 = true →
      (sid :: rst.mst.hyb.base.usedSendSessions).contains s0 = true := fun _ h => by
    simp only [List.contains_iff_mem, List.mem_cons] at h ⊢; exact Or.inr h
  unfold finishRkSend
  cases P.spqrInitSend drKey.pqrKey p.spqrCoins with
  | none =>
    exact (hWf.withBase { rst.mst.hyb.base with roCache := roCache', rootRoCache := rootRoCache' }
      hWf.spk_wf rfl hWf.ideal_sender_hon).bump
  | some _ =>
    dsimp only; unfold finishAuthM5Send; dsimp only
    cases p.peerPrincipal?.isSome <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases p.isIdealSend
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hWf.spk_wf, fun q hq => Nat.lt_succ_of_lt (hWf.slot_lt q hq), hWf.slot_unique,
          fun q hq => hConsU _ (hWf.slot_used q hq),
          fun s hs => let ⟨hu, ⟨k, hk, hlt⟩, he⟩ := hWf.ideal_has_slot s hs
            ⟨hConsU _ hu, ⟨k, hk, Nat.lt_succ_of_lt hlt⟩, he⟩,
          hWf.ideal_sid_nodup, hWf.ideal_sender_hon, fun e he => hConsU _ (hWf.irc_has_used e he)⟩
      · simp only [↓reduceIte]
        refine ⟨hWf.spk_wf,
          fun q hq => (List.mem_cons.mp hq).elim (fun h => by subst h; exact Nat.lt_succ_self _) (fun h => Nat.lt_succ_of_lt (hWf.slot_lt q h)),
          fun q1 hq1 q2 hq2 hEq => by
            rcases List.mem_cons.mp hq1 with rfl | h1 <;> rcases List.mem_cons.mp hq2 with rfl | h2
            · rfl
            · exact False.elim (Nat.ne_of_lt (hWf.slot_lt q2 h2) hEq.symm)
            · exact False.elim (Nat.ne_of_lt (hWf.slot_lt q1 h1) hEq)
            · exact hWf.slot_unique q1 h1 q2 h2 hEq,
          fun q hq => (List.mem_cons.mp hq).elim (fun h => by rw [h]; simp) (fun h => hConsU _ (hWf.slot_used q h)),
          fun s hs => (List.mem_cons.mp hs).elim
            (fun h => by subst h; exact ⟨by simp, ⟨rst.sendCount, by rw [lookupSlotOfSid_cons]; simp, Nat.lt_succ_self _⟩, ⟨p.ephASk, hEph⟩⟩)
            (fun hs' => let ⟨hu, ⟨k, hk, hlt⟩, he⟩ := hWf.ideal_has_slot s hs'
              ⟨hConsU _ hu, ⟨k, by rw [lookupSlotOfSid_cons, beq_eq_false_iff_ne.mpr (Ne.symm (hNotMem s hs'))]; exact hk, Nat.lt_succ_of_lt hlt⟩, he⟩),
          fun s1 hs1 s2 hs2 hSid => by
            rcases List.mem_cons.mp hs1 with rfl | h1 <;> rcases List.mem_cons.mp hs2 with rfl | h2
            · rfl
            · exact False.elim (hNotMem s2 h2 hSid.symm)
            · exact False.elim (hNotMem s1 h1 hSid)
            · exact hWf.ideal_sid_nodup s1 h1 s2 h2 hSid,
          fun s hs => (List.mem_cons.mp hs).elim (fun h => by subst h; exact ⟨(p.uIdx, p.uEntry), hpMem, rfl⟩) (hWf.ideal_sender_hon s),
          fun e he => hConsU _ (hWf.irc_has_used e he)⟩)

private theorem evalRootKdfOrRo_step (P : Primitives)
    (c : List ((Bytes × Bytes) × (Bytes × Bytes))) (rk dh : Bytes) :
    ∀ y ∈ support (evalRootKdfOrRo true P c rk dh), y.2 = c ∨ ∃ e, y.2 = e :: c := by
  unfold evalRootKdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases c.find? (fun (inp, _) => inp == (rk, dh)) with
  | some _ => intro y hy; simp at hy; subst hy; exact Or.inl rfl
  | none =>
    intro y hy; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
    rcases hy with ⟨r, _, c0, _, rfl⟩; exact Or.inr ⟨((rk, dh), (r, c0)), rfl⟩

private theorem AuthM5RkWf.ofOtherStep {S : Setup} {P : Primitives} {q : AuthQuery S}
    {rst : AuthM5SendRkState S} {st' : AuthState S}
    (hWf : AuthM5RkWf P rst) (hO : OtherQueryStepM5 S P q rst.mst.hyb.base st') :
    AuthM5RkWf P { rst with mst := { rst.mst with hyb := { rst.mst.hyb with base := st' } } } :=
  hWf.withBase st' (fun e he => hO.spkBundles.elim (fun h => hWf.spk_wf e (h ▸ he))
      (fun ⟨_, _, _, _, h, hLen, hPk, _⟩ => (List.mem_cons.mp (h ▸ he)).elim (fun hE => by subst hE; exact ⟨hLen, hPk⟩) (hWf.spk_wf e)))
    hO.usedSend fun s hs =>
      let ⟨p, hp, hik⟩ := hWf.ideal_sender_hon s hs
      hO.principals.elim (fun h => ⟨p, h ▸ hp, hik⟩) (fun h => h.elim
        (fun ⟨_, _, _, _, hC, _, _⟩ => ⟨p, hC ▸ List.mem_cons_of_mem _ hp, hik⟩)
        (fun ⟨_, _, hM⟩ => ⟨_, hM ▸ List.mem_map.mpr ⟨p, hp, rfl⟩, by dsimp only; split_ifs <;> exact hik⟩))

private theorem pqxdhAuthImpl1KeyG_nonRoRoot_map {S : Setup} (P : Primitives)
    (q : AuthQuery S) (st : AuthState S) (c5 : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (hQ : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q) ∧ ¬ isAuthRoRootQuery (.inr q)) :
    (pqxdhAuthImpl1KeyG true true S P q).run { st with rootRoCache := c5 } =
      Prod.map id (fun s => { s with rootRoCache := c5 }) <$>
        (pqxdhAuthImpl1KeyG true true S P q).run st := by
  unfold pqxdhAuthImpl1KeyG
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hQ.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hQ.2.1 trivial)
  | roRootQuery _ _ => exact False.elim (hQ.2.2 trivial)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, map_bind, map_pure]
    repeat' (first | split_ifs | split)
    all_goals (
      try simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind]
      repeat' (refine bind_congr fun _ => ?_)
      simp [Prod.map])

private def RecvFinishOk {S : Setup} (P : Primitives) (msg : PreKeyMsg)
    (fin : AuthHybridState S → AuthM5RecvScheduleRes S → AuthResponse × AuthM5State S) : Prop :=
  (∀ hstDec sr,
    let m' := (fin hstDec sr).2
    m'.hyb.base.spkBundles = hstDec.base.spkBundles ∧
    m'.hyb.base.usedSendSessions = hstDec.base.usedSendSessions ∧
    m'.hyb.base.principals = hstDec.base.principals ∧
    m'.hyb.base.rootRoCache = sr.2.2.1 ∧
    m'.hyb.idealSessions = hstDec.idealSessions ∧
    m'.idealRootCache = sr.2.2.2.1) ∧
  (∀ (hst6 : AuthHybridState S) c5 is5 (sr5 sr6 : AuthM5RecvScheduleRes S),
    (match findHonestPrincipal P hst6.base.principals msg.hdr.ikAPk with
     | some _ =>
       sr5.1.map (fun (_, rk1, ck1_1, pt) => (rk1, ck1_1, pt)) =
       sr6.1.map (fun (_, rk1, ck1_1, pt) => (rk1, ck1_1, pt))
     | none => sr5.1 = sr6.1) →
    sr5.2.1 = sr6.2.1 → sr5.2.2.2.2 = sr6.2.2.2.2 →
    let hst5 := { hst6 with base := { hst6.base with rootRoCache := c5 }, idealSessions := is5 }
    let p5 := fin hst5 sr5
    let p6 := fin hst6 sr6
    p5.1 = p6.1 ∧
    p5.2 =
      {
        hyb := {
          p6.2.hyb with
          base := { p6.2.hyb.base with rootRoCache := sr5.2.2.1 }
          idealSessions := is5
        }
        idealRootCache := sr5.2.2.2.1
        mkSaltCache := p6.2.mkSaltCache
      })

private theorem recvRes_cases (P0 : Option (Nat × PrincipalEntry))
    (r5 r6 : Option (DRKey × Bytes × Bytes × Bytes))
    (h : match P0 with
      | some _ => r5.map (fun (_, rk1, ck1_1, pt) => (rk1, ck1_1, pt)) =
                  r6.map (fun (_, rk1, ck1_1, pt) => (rk1, ck1_1, pt))
      | none => r5 = r6) :
    (P0 = none → r5 = r6) ∧
    (P0.isSome = true → (r5 = none ∧ r6 = none) ∨
      ∃ d5 d6 rk ck pt, r5 = some (d5, rk, ck, pt) ∧ r6 = some (d6, rk, ck, pt)) := by
  cases P0 with
  | none => exact ⟨fun _ => h, (fun hc => by cases hc)⟩
  | some _ =>
    refine ⟨(fun hc => by cases hc), fun _ => ?_⟩
    cases r5 with
    | none => cases r6 with | none => exact Or.inl ⟨rfl, rfl⟩ | some _ => cases h
    | some v5 =>
      rcases v5 with ⟨d5, rk5, ck5, pt5⟩
      cases r6 with
      | none => cases h
      | some v6 =>
        rcases v6 with ⟨d6, rk6, ck6, pt6⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; exact Or.inr ⟨d5, d6, rk5, ck5, pt5, rfl, rfl⟩

private theorem prepRkRecvCore_spec {S : Setup} (P : Primitives) (st : AuthState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (msg : PreKeyMsg) (opkId? : Option KeyId)
    (used : Bool) (opkPk? dh4? : Option Bytes) (mkFin) {pr : PrepRkRecv S}
    (hpr : prepRkRecvCore P st k j msg opkId? used opkPk? dh4? mkFin = some pr)
    (hFinOk : ∀ kE bE ut, RecvFinishOk P msg (mkFin kE bE ut)) :
    pr.msg.ephAPk.length = 32 ∧
    (∃ bIdx, (bIdx, pr.bEntry) ∈ st.spkBundles) ∧
    RecvFinishOk P pr.msg pr.finish := by
  unfold prepRkRecvCore at hpr
  by_cases hHdr : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == opkId? && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · simp [hHdr] at hpr
  simp only [hHdr, Bool.false_eq_true, ↓reduceIte] at hpr
  split at hpr; · cases hpr
  split at hpr; · cases hpr
  cases hP0 : st.principals.find? (fun (idx, _) => idx == k.val) with
  | none => simp [hP0] at hpr
  | some pk =>
    cases hB : st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => simp [hP0, hB] at hpr
    | some pb =>
      simp only [hP0, hB] at hpr
      split at hpr; · cases hpr
      cases hDec : P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
      | none => simp [hDec] at hpr
      | some ss =>
        simp only [hDec, Option.some.injEq] at hpr; subst hpr
        have hEphLen : msg.ephAPk.length = 32 := by
          have hT : (msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
            msg.hdr.opkId? == opkId? && msg.hdr.ikAPk.length == 32 &&
            msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) = true := by simpa using hHdr
          simp only [Bool.and_eq_true, beq_iff_eq] at hT; exact hT.2
        exact ⟨hEphLen, ⟨pb.1, List.mem_of_find?_eq_some hB⟩, hFinOk pk.2 pb.2 _⟩

private theorem prepRkRecv_spec {S : Setup} (P : Primitives) (q : AuthQuery S)
    (st : AuthState S) {pr : PrepRkRecv S} (hpr : prepRkRecv P q st = some pr) :
    pr.msg.ephAPk.length = 32 ∧
    (∃ bIdx, (bIdx, pr.bEntry) ∈ st.spkBundles) ∧
    RecvFinishOk P pr.msg pr.finish := by
  unfold prepRkRecv at hpr
  cases q with
  | recvOPK k j ol msg | recvNoOPK k j ol msg =>
    dsimp only at hpr
    try (split at hpr; · cases hpr)
    try (split at hpr; · cases hpr)
    refine prepRkRecvCore_spec P st k j msg _ _ _ _ _ hpr fun _ _ _ =>
      ⟨fun hstDec ⟨res?, _, _, _, _⟩ => ?_, fun hst6 c5 is5 ⟨res5?, rc5, c5', irc5', mkc5'⟩ ⟨res6?, rc6, c6', irc6', mkc6'⟩ hRes hRc hMk => ?_⟩
    · try dsimp only [finishAuthM5RecvOPK]
      try dsimp only [finishAuthM5RecvNoOPK]
      cases res? with
      | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some _ =>
        dsimp only; cases findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
        | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | some p => dsimp only; cases p.2.corrupted <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · dsimp only at hRes hRc hMk; subst hRc hMk
      have ⟨hNone, hSome⟩ := recvRes_cases _ res5? res6? hRes
      try dsimp only [finishAuthM5RecvOPK]
      try dsimp only [finishAuthM5RecvNoOPK]
      cases hFP : findHonestPrincipal P hst6.base.principals msg.hdr.ikAPk with
      | none => rw [hNone hFP]; cases res6? with | none => exact ⟨rfl, rfl⟩ | some _ => simp
      | some ps =>
        rcases hSome (by rw [hFP]; rfl) with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · dsimp only; cases ps.2.corrupted <;> simp
  | _ => cases hpr

private theorem authM5RkSendStep_preserves_wf {S : Setup} (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (rst : AuthM5SendRkState S) (hWf : AuthM5RkWf P rst) :
    ∀ x ∈ support (authM5RkSendStep S P sampRkAt cut sid u bundle m0 m1 rst),
      AuthM5RkWf P x.2 ∧ x.2.sendCount = rst.sendCount + 1 := by
  unfold authM5RkSendStep; intro x hx
  simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, hp?, hx⟩
  cases p? with
  | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hWf.bump, rfl⟩
  | some p =>
    obtain ⟨hUsed, hpMem, hEph, _, _⟩ := prepRkSend_spec P sid u bundle m0 m1 _ hp?
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨drRes, _, rkRes, _, rfl⟩
    exact ⟨hWf.afterFinishRkSend sid bundle m0 m1 p drRes.1 drRes.2 rkRes.1.1 rkRes.1.2 rkRes.2 hUsed hpMem hEph,
      (finishRkSend_fields P sid bundle m0 m1 p drRes.1 drRes.2 rkRes.1.1 rkRes.1.2 rkRes.2 rst).1⟩

private theorem evalAuthM5RkRecvSchedule_support_step {S : Setup} (P : Primitives) (cut : Nat)
    (rst : AuthM5SendRkState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    ∀ r ∈ support (evalAuthM5RkRecvSchedule P cut rst kEntry bEntry opkPk? secrets msg),
      (r.2.2.1 = rst.mst.hyb.base.rootRoCache ∨ ∃ e, r.2.2.1 = e :: rst.mst.hyb.base.rootRoCache) ∧
      (AuthM5RkWf P rst → ∀ e ∈ r.2.2.2.1, rst.mst.hyb.base.usedSendSessions.contains e.1.1 = true) := by
  unfold evalAuthM5RkRecvSchedule; dsimp only
  cases hFind : rst.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none =>
    intro r hr; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨⟨drKey, rc⟩, _, ⟨⟨rk1, ck1_0⟩, rrc⟩, hr0, rfl⟩
    have hC := spqrFinishRecv_caches (S := S) P kEntry msg drKey rk1 ck1_0 rc rrc rst.mst.idealRootCache rst.mst.mkSaltCache
    rw [hC.2.1, hC.2.2.1]; exact ⟨evalRootKdfOrRo_step P _ _ _ _ hr0, fun hWf => hWf.irc_has_used⟩
  | some s =>
    dsimp only; cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro r hr; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hr
      rcases hr with ⟨rkRes, hRk, rfl⟩
      rw [(spqrFinishRecv_caches (S := S) P kEntry msg s.drKey rkRes.1.1 rkRes.1.2
        rst.mst.hyb.base.roCache _ _ rst.mst.mkSaltCache).2.1,
        (spqrFinishRecv_caches (S := S) P kEntry msg s.drKey rkRes.1.1 rkRes.1.2
        rst.mst.hyb.base.roCache _ _ rst.mst.mkSaltCache).2.2.1]
      cases hUse : (match lookupSlotOfSid rst.slotOfSid s.sid with
          | some slotIdx => decide (slotIdx < cut) | none => false) <;> rw [hUse] at hRk
      · simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hRk
        try rcases hRk with ⟨_, hr0, rfl⟩
        exact ⟨evalRootKdfOrRo_step P _ _ _ _ (by assumption), fun hWf => hWf.irc_has_used⟩
      · simp only [↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hRk
        first
        | (rw [hRk]; exact ⟨Or.inl rfl, fun hWf => hWf.irc_has_used⟩)
        | (rcases hRk with ⟨⟨_, irc'⟩, hEval, rfl⟩
           refine ⟨Or.inl rfl, fun hWf e he => ?_⟩
           have hsUsed := (hWf.ideal_has_slot s (List.mem_of_find?_eq_some hFind)).1
           unfold evalIdealRootCache at hEval; split at hEval
           · simp at hEval; rw [hEval.2] at he; exact hWf.irc_has_used e he
           · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hEval
             rcases hEval with ⟨_, _, _, _, hEq2⟩; rw [(Prod.mk.inj hEq2).2] at he
             exact (List.mem_cons.mp he).elim (fun h => h ▸ hsUsed) (hWf.irc_has_used e)))

private theorem authM5RkStep_preserves_wf {S : Setup} (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat) (q : AuthQuery S)
    (rst : AuthM5SendRkState S) (hWf : AuthM5RkWf P rst) :
    ∀ x ∈ support (authM5RkStep S P sampRkAt cut q rst),
      AuthM5RkWf P x.2 ∧
      x.2.sendCount = rst.sendCount + (if isAuthSendQuery (.inr q) then 1 else 0) := by
  cases hWon : rst.mst.hyb.base.hasWonAuth with
  | true =>
    unfold authM5RkStep
    cases q <;> intro x hx <;>
      (simp only [hWon, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hx; subst hx;
       dsimp only [isAuthSendQuery];
       first | exact ⟨hWf.bump, by simp⟩ | exact ⟨hWf, by simp⟩)
  | false =>
    by_cases hIsR : isAuthRecvQuery (.inr q)
    · have hNS : ¬ isAuthSendQuery (.inr q) := by cases q <;> simp_all [isAuthRecvQuery, isAuthSendQuery]
      rw [authM5RkStep_recv_eq P sampRkAt cut q rst hWon hIsR]; simp only [hNS, ↓reduceIte, Nat.add_zero]
      cases hpr : prepRkRecv P q rst.mst.hyb.base with
      | none => intro x hx; simp at hx; subst hx; exact ⟨hWf, rfl⟩
      | some pr =>
        intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨r, hr, rfl⟩
        have hIrc := (evalAuthM5RkRecvSchedule_support_step P cut _ pr.kEntry pr.bEntry pr.opkPk? _ pr.msg r hr).2
          (hWf.withRecv pr.rRec)
        obtain ⟨h1, h2, h3, _, h4, h5⟩ :=
          (prepRkRecv_spec P q _ hpr).2.2.1 { rst.mst.hyb with recvKemRecs := pr.rRec :: rst.mst.hyb.recvKemRecs } r
        exact ⟨hWf.ofRecvFin h1 h2 h3 h4 (fun e he => hIrc e (h5 ▸ he)), rfl⟩
    · unfold authM5RkStep; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
      cases q with
      | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
        dsimp only [isAuthSendQuery]; simp only [↓reduceIte]; split
        · intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hWf.bump, rfl⟩
        · exact authM5RkSendStep_preserves_wf P sampRkAt cut _ u bundle m0 m1 rst hWf
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hIsR trivial)
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
        dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
        intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
        exact ⟨hWf.ofOtherStep (pqxdhAuthImpl1KeyG_other_support_m5 true P ⟨id, id⟩ hq), rfl⟩

private theorem evalAuthM5RkRecvSchedule_ge (P : Primitives) {S : Setup} (cut : Nat)
    (rst : AuthM5SendRkState S) (hWf : AuthM5RkWf P rst) (hLe : rst.sendCount ≤ cut)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    evalAuthM5RkRecvSchedule P cut rst kEntry bEntry opkPk? secrets msg =
    evalAuthM5RecvSchedule .g3_6_send P rst.mst kEntry bEntry opkPk? secrets msg := by
  unfold evalAuthM5RkRecvSchedule evalAuthM5RecvSchedule
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend, AuthM5Stage.forcedNone]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  cases hFind : rst.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none =>
    exact bind_congr fun _ => bind_congr fun _ => spqrFinishRecv_eq_pure_match P kEntry msg _ _ _ _ _ _ _
  | some s =>
    obtain ⟨_, ⟨k, hk, hlt⟩, _⟩ := hWf.ideal_has_slot s (List.mem_of_find?_eq_some hFind)
    have hkCut : k < cut := Nat.lt_of_lt_of_le hlt hLe
    dsimp only; rw [hk]; simp only [hkCut, decide_true, ↓reduceIte]
    cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      exact bind_congr fun _ => spqrFinishRecv_eq_pure_match P kEntry msg _ _ _ _ _ _ _
    · simp only [↓reduceIte, pure_bind]
      exact spqrFinishRecv_eq_pure_match P kEntry msg _ _ _ _ _ _ _

private theorem authM5RkCutExp_end_eq (S : Setup) (P : Primitives)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    authM5RkCutExp S.N_send_tot S P A.1 = authM5Exp .g3_6_send S P A.1 := by
  unfold authM5RkCutExp authM5Exp authM5ExpWith
  refine bind_congr fun secb => (simulateQ_proj_bound_obs_m5 isAuthSendQuery AuthM5SendRkState.mst
    (fun k rst => AuthM5RkWf P rst ∧ rst.sendCount + k ≤ S.N_send_tot)
    (authM5RkImpl S P (fun _ => sampleBytes32) S.N_send_tot) (pqxdhAuthM5Impl1Key .g3_6_send true S P)
    (fun hle ⟨hWf, hSum⟩ => ⟨hWf, by omega⟩)
    (fun gq k rst ⟨hWf, hSum⟩ hPos => by
      refine ⟨(map_mst_authM5RkStep_eq S P S.N_send_tot .g3_6_send gq rst
        (fun hSend sid u bu m0 m1 => map_mst_authM5RkSendStep_aux S P S.N_send_tot .g3_6_send sid u bu m0 m1 rst
          (by have := hPos hSend; simp [AuthM5Stage.idealRkSend, show rst.sendCount < S.N_send_tot by omega])
          ⟨rfl, rfl, rfl⟩)
        (fun kE bE opk sec msg rRec => evalAuthM5RkRecvSchedule_ge P S.N_send_tot _
          (hWf.withRecv rRec) (by dsimp only; omega) kE bE opk sec msg)).symm, fun x hx => ?_⟩
      obtain ⟨hWf', hCnt'⟩ := authM5RkStep_preserves_wf P (fun _ => sampleBytes32) S.N_send_tot gq rst hWf x hx
      by_cases hSend : isAuthSendQuery (.inr gq)
      · have := hPos hSend; simp only [hSend, ↓reduceIte] at hCnt' ⊢; exact ⟨hWf', by omega⟩
      · simp only [hSend, ↓reduceIte, Nat.add_zero] at hCnt' ⊢; exact ⟨hWf', by omega⟩)
    A.1.run S.N_send_tot A.2.2.1 (AuthM5SendRkState.empty S secb) ⟨authM5RkWf_empty S P secb, by simp [AuthM5SendRkState.empty]⟩
    (fun x => finalizeAuthM5 S P true secb x.1 x.2.mst) (fun x => finalizeAuthM5 S P true secb x.1 x.2)
    (fun _ _ _ => rfl)).symm

/-! ## Pre-sampling `rkStar` for send slot `idx` -/

private theorem authM5RkStep_eq_of_ne {S : Setup} (P : Primitives) (idx cut : Nat)
    (rkStar : Bytes) (q : AuthQuery S) (rst : AuthM5SendRkState S)
    (hNe : rst.sendCount ≠ idx) :
    authM5RkStep S P (fun k => if k == idx then pure rkStar else sampleBytes32) cut q rst =
    authM5RkStep S P (fun _ => sampleBytes32) cut q rst := by
  have hBeq : (rst.sendCount == idx) = false := beq_eq_false_iff_ne.mpr hNe
  unfold authM5RkStep
  cases hWon : rst.mst.hyb.base.hasWonAuth with
  | true => simp only [hWon, ↓reduceIte]
  | false =>
    simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      dsimp only; split; · rfl
      unfold authM5RkSendStep; dsimp only; simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    | _ => rfl

private theorem evalDist_preSample_rkStar_eq {S : Setup} (P : Primitives) (idx cut : Nat)
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
    (secb : Bool) (fin : α × AuthM5SendRkState S → ProbComp Bool) :
    𝒟[sampleBytes32 >>= fun rkStar =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5SendRkState S) ProbComp) +
          authM5RkImpl S P (fun k => if k == idx then pure rkStar else sampleBytes32) cut)
          oa).run (AuthM5SendRkState.empty S secb) >>= fin] =
    𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5SendRkState S) ProbComp) +
          authM5RkImpl S P (fun _ => sampleBytes32) cut) oa).run (AuthM5SendRkState.empty S secb) >>= fin] := by
  have hDef := evalDist_defer_once_m5 sampleBytes32 (fun s : AuthM5SendRkState S => decide (idx < s.sendCount))
    (AuthM5RkWf P)
    (fun rkStar => authM5RkImpl S P (fun k => if k == idx then pure rkStar else sampleBytes32) cut)
    (authM5RkImpl S P (fun _ => sampleBytes32) cut)
    (fun rkStar gq rst hWf hUsed => by
      have hGt : idx < rst.sendCount := decide_eq_true_eq.mp hUsed
      refine ⟨authM5RkStep_eq_of_ne P idx cut rkStar gq rst (Nat.ne_of_gt hGt), fun x hx => ?_⟩
      obtain ⟨hWf', hCnt'⟩ := authM5RkStep_preserves_wf P (fun _ => sampleBytes32) cut gq rst hWf x hx
      exact ⟨hWf', decide_eq_true_eq.mpr (by split at hCnt' <;> omega)⟩)
    (fun gq rst hWf hUnused => by
      have hLe : rst.sendCount ≤ idx := Nat.not_lt.mp (of_decide_eq_false hUnused)
      by_cases hHit : isAuthSendQuery (.inr gq) ∧ rst.sendCount = idx
      · right; rcases hHit with ⟨hS, hEq⟩
        have hPres : ∀ (samp : Nat → ProbComp Bytes) x, x ∈ support (authM5RkStep S P samp cut gq rst) →
            AuthM5RkWf P x.2 ∧ decide (idx < x.2.sendCount) = true := fun samp x hx => by
          obtain ⟨hWf', hCnt'⟩ := authM5RkStep_preserves_wf P samp cut gq rst hWf x hx
          exact ⟨hWf', decide_eq_true_eq.mpr (by simp only [hS, ↓reduceIte] at hCnt'; omega)⟩
        refine ⟨fun cont => ?_, fun rkStar => hPres _, hPres _⟩
        cases gq with
        | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
          unfold authM5RkImpl; simp only [StateT_run_mk]; unfold authM5RkStep
          cases hWon : rst.mst.hyb.base.hasWonAuth with
          | true => simp only [hWon, ↓reduceIte, pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
          | false =>
            simp only [hWon, Bool.false_eq_true, ↓reduceIte]
            split; · simp only [pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
            unfold authM5RkSendStep; simp only [bind_assoc]
            rw [OracleComp.evalDist_bind_bind_swap sampleBytes32 (prepRkSend S P _ u bundle m0 m1 _)]
            refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun p? _ => ?_
            cases p? with
            | none => simp only [pure_bind]; exact OracleComp.evalDist_bind_const sampleBytes32 _
            | some p =>
              dsimp only; cases p.isIdealSend
              · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc]
                exact OracleComp.evalDist_bind_const sampleBytes32 _
              · simp only [↓reduceIte, Bool.true_and, hEq, beq_self_eq_true, pure_bind, bind_assoc]
        | _ => exact False.elim hS
      · left
        refine ⟨fun rkStar => by
          by_cases hEq : rst.sendCount = idx
          · cases gq with
            | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hHit ⟨trivial, hEq⟩)
            | _ => rfl
          · exact authM5RkStep_eq_of_ne P idx cut rkStar gq rst hEq, fun x hx => by
          obtain ⟨hWf', hCnt'⟩ := authM5RkStep_preserves_wf P (fun _ => sampleBytes32) cut gq rst hWf x hx
          exact ⟨hWf', decide_eq_false (by by_cases hS : isAuthSendQuery (.inr gq) <;>
            [have : rst.sendCount ≠ idx := fun h => hHit ⟨hS, h⟩; skip] <;> simp only [hS, ↓reduceIte, Nat.add_zero] at hCnt' <;> omega)⟩⟩)
    oa fin
  exact hDef.2 (AuthM5SendRkState.empty S secb) (authM5RkWf_empty S P secb) (by simp [AuthM5SendRkState.empty])

/-! ## Per-step coupling up to bad (`cacheHasRkM5 rkStar rootRoCache`) -/

private def setSlotRkIdealSessionM5 {S : Setup} (tbl : List (SessionId S × Nat))
    (idx : Nat) (rkStar : Bytes) (s : IdealAuthSession S) : IdealAuthSession S :=
  if lookupSlotOfSid tbl s.sid == some idx then
    { s with drKey := { s.drKey with rootKey := rkStar } }
  else s

private def mkR5State {S : Setup} (rkStar : Bytes) (idx : Nat) (r6 : AuthM5SendRkState S)
    (c5 : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc5 : List ((SessionId S × Bytes) × (Bytes × Bytes))) : AuthM5SendRkState S :=
  {
    mst := {
      hyb := {
        r6.mst.hyb with
        base := { r6.mst.hyb.base with rootRoCache := c5 }
        idealSessions := r6.mst.hyb.idealSessions.map
          (setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar)
      }
      idealRootCache := irc5
      mkSaltCache := r6.mst.mkSaltCache
    }
    sendCount := r6.sendCount
    slotOfSid := r6.slotOfSid
  }

private structure RkCacheInv {S : Setup} (P : Primitives) (rkStar : Bytes) (idx : Nat)
    (r6 : AuthM5SendRkState S)
    (c5 c6 : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc5 irc6 : List ((SessionId S × Bytes) × (Bytes × Bytes))) : Prop where
  noRk6 : cacheHasRkM5 rkStar c6 = false
  filt : filterOutRkM5 rkStar c5 = c6
  pre : r6.sendCount ≤ idx → c5 = c6
  ircAg : ∀ sid dh, lookupSlotOfSid r6.slotOfSid sid ≠ some idx →
    irc5.find? (fun (k, _) => k == (sid, dh)) = irc6.find? (fun (k, _) => k == (sid, dh))
  ircUsed : ∀ e ∈ irc6, r6.mst.hyb.base.usedSendSessions.contains e.1.1 = true
  slotInv : ∀ s ∈ r6.mst.hyb.idealSessions, lookupSlotOfSid r6.slotOfSid s.sid = some idx →
    ∃ ephASk : Bytes, s.ephAPk = P.x25519Base ephASk ∧
      ∀ dh : Bytes, (c5.find? (fun (inp, _) => inp == (rkStar, dh))).map Prod.snd =
        if dh == P.x25519 ephASk s.peerSpkPk then some (s.rk1, s.ck1_0)
        else (irc6.find? (fun (k, _) => k == (s.sid, dh))).map Prod.snd

private def AgreeOffRkM5 {S : Setup} (P : Primitives) (rkStar : Bytes) (idx : Nat)
    (r5 r6 : AuthM5SendRkState S) : Prop :=
  ∃ c5 irc5,
    r5 = mkR5State rkStar idx r6 c5 irc5 ∧
    AuthM5RkWf P r6 ∧
    RkCacheInv P rkStar idx r6 c5 r6.mst.hyb.base.rootRoCache irc5 r6.mst.idealRootCache

private theorem AgreeOffRkM5.empty {S : Setup} (P : Primitives) (rkStar : Bytes) (idx : Nat) (secb : Bool) :
    AgreeOffRkM5 P rkStar idx (AuthM5SendRkState.empty S secb) (AuthM5SendRkState.empty S secb) :=
  ⟨[], [], rfl, authM5RkWf_empty S P secb,
   ⟨rfl, rfl, (fun _ => rfl), (fun _ _ _ => rfl), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩⟩

private theorem find?_matchIdealAuthHandshake_map_setSlotRkM5 {S : Setup} (P : Primitives)
    (tbl : List (SessionId S × Nat)) (idx : Nat) (rkStar : Bytes)
    (ikBPk spkBPk : Bytes) (opkBPk? : Option Bytes) (pqspkBPk : Bytes)
    (hdr : HandshakeHdr) (L : List (IdealAuthSession S)) :
    (L.map (setSlotRkIdealSessionM5 tbl idx rkStar)).find?
      (matchIdealAuthHandshake P ikBPk spkBPk opkBPk? pqspkBPk hdr) =
    (L.find? (matchIdealAuthHandshake P ikBPk spkBPk opkBPk? pqspkBPk hdr)).map
      (setSlotRkIdealSessionM5 tbl idx rkStar) := by
  rw [List.find?_map]; congr 2; funext s
  dsimp only [Function.comp_def, setSlotRkIdealSessionM5]; split_ifs <;> rfl

private theorem dhRatchet_eq_iff_sameEphM5 (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (spkSk spkPk ephASk ephAPk peerSpkPk msgEphAPk : Bytes)
    (hSpkLen : spkSk.length = 32) (hSpkPk : spkPk = P.x25519Base spkSk)
    (hEphPk : ephAPk = P.x25519Base ephASk)
    (hPeerSpk : P.pow8 spkPk = P.pow8 peerSpkPk)
    (hMsgEphLen : msgEphAPk.length = 32) :
    (P.x25519 spkSk msgEphAPk == P.x25519 ephASk peerSpkPk) = (P.pow8 msgEphAPk == P.pow8 ephAPk) := by
  have hComm : P.x25519 spkSk ephAPk = P.x25519 ephASk peerSpkPk := by
    have hPowBase : P.pow8 (P.x25519Base spkSk) = P.pow8 peerSpkPk := hSpkPk ▸ hPeerSpk
    rw [hEphPk, hP.x25519_comm spkSk ephASk]
    exact hP.x25519_pow8_congr ephASk (P.x25519Base spkSk) peerSpkPk
      (hP.x25519Base_len spkSk) (hP.pow8_base_len peerSpkPk spkSk hPowBase.symm) hPowBase
  rw [← hComm]
  exact Bool.eq_iff_iff.mpr (by
    rw [beq_iff_eq, beq_iff_eq]
    exact x25519_eq_iff_pow8_eq P hP spkSk msgEphAPk ephAPk hSpkLen hMsgEphLen
      (hEphPk ▸ hP.x25519Base_len ephASk))

private theorem find?_rk_none_of_cacheHasRk_false (rkStar dh : Bytes) :
    ∀ c : List ((Bytes × Bytes) × (Bytes × Bytes)),
      cacheHasRkM5 rkStar c = false →
      c.find? (fun (inp, _) => inp == (rkStar, dh)) = none
  | [], _ => rfl
  | ((rk', dh'), out) :: rest, h => by
    unfold cacheHasRkM5 at h; simp only [List.any_cons, Bool.or_eq_false_iff] at h
    have hHead : ((rk', dh') == (rkStar, dh)) = false := by
      rw [beq_eq_false_iff_ne]; intro hEq
      have h1 := h.1; rw [(Prod.mk.inj hEq).1] at h1; simp at h1
    simp only [List.find?_cons, hHead]
    exact find?_rk_none_of_cacheHasRk_false rkStar dh rest h.2

private theorem find?_eq_filterOutRkM5_of_ne (rkStar rk dh : Bytes) (hNe : rk ≠ rkStar) :
    ∀ c : List ((Bytes × Bytes) × (Bytes × Bytes)),
      c.find? (fun (inp, _) => inp == (rk, dh)) =
      (filterOutRkM5 rkStar c).find? (fun (inp, _) => inp == (rk, dh))
  | [] => rfl
  | ((rk', dh'), out) :: rest => by
    unfold filterOutRkM5; simp only [List.filter_cons]
    by_cases hRk : (rk' != rkStar) = true
    · simp only [hRk, ↓reduceIte, List.find?_cons]
      split
      · rfl
      · exact find?_eq_filterOutRkM5_of_ne rkStar rk dh hNe rest
    · have hRkEq : rk' = rkStar := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hRk; exact hRk
      have hHead : ((rk', dh') == (rk, dh)) = false := by
        rw [beq_eq_false_iff_ne]; intro hEq; exact hNe ((Prod.mk.inj hEq).1.symm.trans hRkEq)
      simp only [hRk, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hHead]
      exact find?_eq_filterOutRkM5_of_ne rkStar rk dh hNe rest

private theorem relProbUpToBad_evalRootKdfOrRo_m5 (P : Primitives) (rkStar rk dh : Bytes)
    (c5 c6 : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (hFilter : filterOutRkM5 rkStar c5 = c6)
    (hNoRk : cacheHasRkM5 rkStar c6 = false) :
    RelProbUpToBad
      (fun y5 y6 => y5.1 = y6.1 ∧
        filterOutRkM5 rkStar y5.2 = y6.2 ∧
        cacheHasRkM5 rkStar y6.2 = false ∧
        (c5 = c6 → y5.2 = y6.2) ∧
        (∀ dh0, y5.2.find? (fun (inp, _) => inp == (rkStar, dh0)) =
          c5.find? (fun (inp, _) => inp == (rkStar, dh0))))
      (fun y6 => cacheHasRkM5 rkStar y6.2)
      (evalRootKdfOrRo true P c5 rk dh)
      (evalRootKdfOrRo true P c6 rk dh) := by
  unfold evalRootKdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hEq : rk = rkStar
  · subst hEq
    rw [find?_rk_none_of_cacheHasRk_false rk dh c6 hNoRk]
    refine RelProbUpToBad.bad6 _ _ fun y6 hy6 => ?_
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy6
    rcases hy6 with ⟨_, _, _, _, rfl⟩; unfold cacheHasRkM5; simp
  · rw [← hFilter, find?_eq_filterOutRkM5_of_ne rkStar rk dh hEq c5, hFilter]
    cases c6.find? (fun (inp, _) => inp == (rk, dh)) with
    | some _ => exact RelProbUpToBad.of_pure ⟨rfl, hFilter, hNoRk, id, fun _ => rfl⟩
    | none =>
      refine RelProbUpToBad.bind_same sampleBytes32 fun r =>
        RelProbUpToBad.bind_same sampleBytes32 fun c => RelProbUpToBad.of_pure ?_
      have hBne : (rk != rkStar) = true := bne_iff_ne.mpr hEq
      have hBeqF : (rk == rkStar) = false := beq_eq_false_iff_ne.mpr hEq
      refine ⟨rfl, ?_, ?_, fun h => by rw [h], fun dh0 => ?_⟩
      · unfold filterOutRkM5; simp only [List.filter_cons, hBne, ↓reduceIte]; exact congrArg _ hFilter
      · unfold cacheHasRkM5; simp only [List.any_cons, hBeqF, Bool.false_or]; exact hNoRk
      · have hNeP : ((rk, dh) == (rkStar, dh0)) = false := by
          rw [beq_eq_false_iff_ne]; intro h; exact hEq (Prod.mk.inj h).1
        simp only [List.find?_cons, hNeP]

private theorem authM5RkStep_rootRoCache_step {S : Setup} (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat) (q : AuthQuery S)
    (rst : AuthM5SendRkState S) :
    ∀ y ∈ support (authM5RkStep S P sampRkAt cut q rst),
      y.2.mst.hyb.base.rootRoCache = rst.mst.hyb.base.rootRoCache ∨
      ((isAuthSendQuery (.inr q) ∨ isAuthRecvQuery (.inr q) ∨ isAuthRoRootQuery (.inr q)) ∧
        ∃ e, y.2.mst.hyb.base.rootRoCache = e :: rst.mst.hyb.base.rootRoCache) := by
  cases hWon : rst.mst.hyb.base.hasWonAuth with
  | true =>
    unfold authM5RkStep
    cases q <;> intro y hy <;>
      (simp only [hWon, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl)
  | false =>
    by_cases hIsR : isAuthRecvQuery (.inr q)
    · rw [authM5RkStep_recv_eq P sampRkAt cut q rst hWon hIsR]
      cases hpr : prepRkRecv P q rst.mst.hyb.base with
      | none => intro y hy; simp at hy; subst hy; exact Or.inl rfl
      | some pr =>
        intro y hy; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
        rcases hy with ⟨sr, hSch, rfl⟩
        dsimp only; rw [((prepRkRecv_spec P q _ hpr).2.2.1 _ sr).2.2.2.1]
        exact (evalAuthM5RkRecvSchedule_support_step P cut _ pr.kEntry pr.bEntry pr.opkPk? _ pr.msg sr hSch).1.elim
          Or.inl (fun ⟨e, h⟩ => Or.inr ⟨Or.inr (Or.inl hIsR), e, h⟩)
    · unfold authM5RkStep; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
      cases q with
      | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
        dsimp only; split
        · intro y hy; simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
        · unfold authM5RkSendStep; intro y hy
          simp only [MonadAttach.mem_support_bind] at hy; rcases hy with ⟨p?, _, hy⟩
          cases p? with
          | none => simp only [support_pure, Set.mem_singleton_iff] at hy; subst hy; exact Or.inl rfl
          | some p =>
            simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
            rcases hy with ⟨drRes, _, rkRes, hrrc, rfl⟩
            rw [(finishRkSend_fields P _ bundle m0 m1 p drRes.1 drRes.2 rkRes.1.1 rkRes.1.2 rkRes.2 rst).2]
            cases hCond : (p.isIdealSend && decide (rst.sendCount < cut)) <;> rw [hCond] at hrrc
            · simp only [Bool.false_eq_true, ↓reduceIte] at hrrc
              exact (evalRootKdfOrRo_step P _ _ _ _ hrrc).elim Or.inl (fun ⟨e, h⟩ => Or.inr ⟨Or.inl trivial, e, h⟩)
            · simp only [↓reduceIte, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hrrc
              rcases hrrc with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact Or.inl rfl
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hIsR trivial)
      | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
        intro y hy; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hy
        rcases hy with ⟨⟨_, _⟩, hq, rfl⟩
        exact (pqxdhAuthImpl1KeyG_other_support_m5 true P ⟨id, id⟩ hq).rootRoCache.elim Or.inl
          (fun ⟨hRo, e, hE⟩ => Or.inr ⟨Or.inr (Or.inr hRo), e, hE⟩)

private theorem simulateQ_authM5RkImpl_rootRoCache_length_le {S : Setup} (P : Primitives)
    (sampRkAt : Nat → ProbComp Bytes) (cut : Nat) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (nSend nRecv nRoRoot : Nat),
      IsQueryBoundP oa isAuthSendQuery nSend →
      IsQueryBoundP oa isAuthRecvQuery nRecv →
      IsQueryBoundP oa isAuthRoRootQuery nRoRoot →
      ∀ (rst : AuthM5SendRkState S),
      ∀ y ∈ support ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5SendRkState S) ProbComp) + authM5RkImpl S P sampRkAt cut) oa).run rst),
        y.2.mst.hyb.base.rootRoCache.length ≤
          rst.mst.hyb.base.rootRoCache.length + nSend + nRecv + nRoRoot := by
  intro α oa; induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ _ _ _ _ _ _ hy
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; dsimp; omega
  | query_bind t mx ih =>
    intro nSend nRecv nRoRoot hS hR hO rst y hy
    rw [isQueryBoundP_query_bind_iff] at hS hR hO
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl, MonadAttach.mem_support_bind] at hy; rcases hy with ⟨u, _, hy⟩
      exact ih u nSend nRecv nRoRoot (by simpa [isAuthSendQuery] using hS.2 u)
        (by simpa [isAuthRecvQuery] using hR.2 u) (by simpa [isAuthRoRootQuery] using hO.2 u) rst y hy
    · rw [simulateQ_run_query_inr, MonadAttach.mem_support_bind] at hy; rcases hy with ⟨x, hx, hy⟩
      have hRec := ih x.1 _ _ _ (hS.2 x.1) (hR.2 x.1) (hO.2 x.1) x.2 y hy
      rcases authM5RkStep_rootRoCache_step P sampRkAt cut gq rst x hx with hEq | ⟨hKind, _, hCons⟩
      · rw [hEq] at hRec; split_ifs at hRec <;> omega
      · rw [hCons, List.length_cons] at hRec
        cases gq <;> simp_all [isAuthSendQuery, isAuthRecvQuery, isAuthRoRootQuery] <;> omega

private theorem relProbUpToBad_bind_same_support {β α : Type} {R : α → α → Prop} {bad : α → Bool}
    (mx : ProbComp β) {f5 f6 : β → ProbComp α}
    (h : ∀ b ∈ support mx, RelProbUpToBad R bad (f5 b) (f6 b)) :
    RelProbUpToBad R bad (mx >>= f5) (mx >>= f6) :=
  ⟨fun w5 w6 hw5 hw6 hle => by
    rw [probExpect_bind, probExpect_bind]
    exact probExpect_mono_of_support mx _ _ (fun b hb => (h b hb).1 w5 w6 hw5 hw6 hle),
   fun w6 w5 hw6 hle => by
    rw [probExpect_bind, probExpect_bind]
    exact probExpect_mono_of_support mx _ _ (fun b hb => (h b hb).2 w6 w5 hw6 hle)⟩

private theorem relProbUpToBad_bind_right_const {α γ : Type} {R : α → α → Prop} {B : α → Bool}
    {m5 : ProbComp α} (mg : ProbComp γ) {m6 : γ → ProbComp α}
    (h : ∀ g, RelProbUpToBad R B m5 (m6 g)) : RelProbUpToBad R B m5 (mg >>= m6) :=
  ⟨fun f5 f6 hf5 hBad hRel => by
    rw [probExpect_bind]
    calc probExpect m5 f5 = probExpect mg (fun _ => probExpect m5 f5) :=
          (probExpect_eq_const_of_support mg _ _ (fun _ _ => rfl)).symm
      _ ≤ probExpect mg (fun g => probExpect (m6 g) f6) :=
          probExpect_mono_of_support mg _ _ (fun g _ => (h g).1 f5 f6 hf5 hBad hRel),
   fun f5 f6 hBad hRel => by
    rw [probExpect_bind]
    calc probExpect mg (fun g => probExpect (m6 g) f5)
        ≤ probExpect mg (fun _ => probExpect m5 f6) :=
          probExpect_mono_of_support mg _ _ (fun g _ => (h g).2 f5 f6 hBad hRel)
      _ = probExpect m5 f6 := probExpect_eq_const_of_support mg _ _ (fun _ _ => rfl)⟩

private theorem RkCacheInv.bump {S : Setup} {P : Primitives} {rkStar : Bytes} {idx : Nat}
    {r6 : AuthM5SendRkState S} {c5 c6 : List ((Bytes × Bytes) × (Bytes × Bytes))}
    {irc5 irc6 : List ((SessionId S × Bytes) × (Bytes × Bytes))}
    (hCI : RkCacheInv P rkStar idx r6 c5 c6 irc5 irc6) :
    RkCacheInv P rkStar idx { r6 with sendCount := r6.sendCount + 1 } c5 c6 irc5 irc6 :=
  ⟨hCI.noRk6, hCI.filt, fun h => hCI.pre (by dsimp only at h; omega), hCI.ircAg, hCI.ircUsed, hCI.slotInv⟩

private theorem RkCacheInv.withFindRk {S : Setup} {P : Primitives} {rkStar : Bytes} {idx : Nat}
    {r6 : AuthM5SendRkState S} {c5 c6 c5' c6' : List ((Bytes × Bytes) × (Bytes × Bytes))}
    {irc5 irc6 : List ((SessionId S × Bytes) × (Bytes × Bytes))}
    (hCI : RkCacheInv P rkStar idx r6 c5 c6 irc5 irc6)
    (hNoRk' : cacheHasRkM5 rkStar c6' = false) (hFilt' : filterOutRkM5 rkStar c5' = c6')
    (hPre' : c5 = c6 → c5' = c6')
    (hFind : ∀ dh0, c5'.find? (fun (inp, _) => inp == (rkStar, dh0)) = c5.find? (fun (inp, _) => inp == (rkStar, dh0))) :
    RkCacheInv P rkStar idx r6 c5' c6' irc5 irc6 :=
  ⟨hNoRk', hFilt', fun h => hPre' (hCI.pre h), hCI.ircAg, hCI.ircUsed,
   fun s hs hS => let ⟨e, he, hC⟩ := hCI.slotInv s hs hS; ⟨e, he, fun dh => by rw [hFind dh]; exact hC dh⟩⟩

private theorem relProbUpToBad_authM5RkSendStep {S : Setup} (P : Primitives)
    (rkStar : Bytes) (idx : Nat)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (r5 r6 : AuthM5SendRkState S) (hAg : AgreeOffRkM5 P rkStar idx r5 r6) :
    RelProbUpToBad
      (fun y5 y6 => y5.1 = y6.1 ∧ AgreeOffRkM5 P rkStar idx y5.2 y6.2)
      (fun y6 => cacheHasRkM5 rkStar y6.2.mst.hyb.base.rootRoCache)
      (authM5RkSendStep S P (fun k => if k == idx then pure rkStar else sampleBytes32) idx
        sid u bundle m0 m1 r5)
      (authM5RkSendStep S P (fun _ => sampleBytes32) (idx + 1)
        sid u bundle m0 m1 r6) := by
  rcases hAg with ⟨c5, irc5, rfl, hWf6, hCI⟩
  let R5 := RelProbUpToBad (fun y5 y6 : AuthResponse × AuthM5SendRkState S =>
    y5.1 = y6.1 ∧ AgreeOffRkM5 P rkStar idx y5.2 y6.2)
    (fun y6 => cacheHasRkM5 rkStar y6.2.mst.hyb.base.rootRoCache)
  have hBumpAg : AgreeOffRkM5 P rkStar idx
      (mkR5State rkStar idx { r6 with sendCount := r6.sendCount + 1 } c5 irc5)
      { r6 with sendCount := r6.sendCount + 1 } :=
    ⟨c5, irc5, rfl, hWf6.bump, hCI.bump⟩
  unfold authM5RkSendStep; dsimp only [mkR5State]
  refine relProbUpToBad_bind_same_support (prepRkSend S P sid u bundle m0 m1 r6.mst.hyb.base) fun p? hp? => ?_
  cases p? with
  | none => exact RelProbUpToBad.of_pure ⟨rfl, hBumpAg⟩
  | some p =>
    obtain ⟨hUsed, hpMem, hEph, hDhR, hPeerOfId⟩ := prepRkSend_spec P sid u bundle m0 m1 _ hp?
    have hNotMem : ∀ s ∈ r6.mst.hyb.idealSessions, s.sid ≠ sid := fun s hs hEq => by
      have hu := (hWf6.ideal_has_slot s hs).1; rw [hEq, hUsed] at hu; cases hu
    have hSidNotInSlot : lookupSlotOfSid r6.slotOfSid sid = none := by
      unfold lookupSlotOfSid; cases hF : r6.slotOfSid.find? (fun q => q.1 == sid) with | none => rfl | some q =>
        have hqU := hWf6.slot_used q (List.mem_of_find?_eq_some hF)
        rw [beq_iff_eq.mp (List.find?_some (p := fun (q : SessionId S × Nat) => q.1 == sid) hF), hUsed] at hqU; cases hqU
    have hFinishAgree : ∀ (dr5 dr6 : DRKey) rc' rk1 ck1_0 c5' c6', dr5.pqrKey = dr6.pqrKey →
        ((p.isIdealSend = false ∨ r6.sendCount ≠ idx) → dr5 = dr6) →
        (p.isIdealSend = true → r6.sendCount = idx → dr5 = { dr6 with rootKey := rkStar }) →
        RkCacheInv P rkStar idx { r6 with sendCount := r6.sendCount + 1 } c5' c6' irc5 r6.mst.idealRootCache →
        (p.isIdealSend = true → r6.sendCount = idx → ∀ dh : Bytes,
          (c5'.find? (fun (inp, _) => inp == (rkStar, dh))).map Prod.snd =
            if dh == P.x25519 p.ephASk bundle.spkB then some (rk1, ck1_0)
            else (r6.mst.idealRootCache.find? (fun (k, _) => k == (sid, dh))).map Prod.snd) →
        R5 (pure (finishRkSend P sid bundle m0 m1 p dr5 rc' rk1 ck1_0 c5' (mkR5State rkStar idx r6 c5 irc5)))
           (pure (finishRkSend P sid bundle m0 m1 p dr6 rc' rk1 ck1_0 c6' r6)) := by
      intro dr5 dr6 rc' rk1 ck1_0 c5' c6' hPqr hDrEq hDrAt hCI' hNewSlot
      have hWf' := hWf6.afterFinishRkSend sid bundle m0 m1 p dr6 rc' rk1 ck1_0 c6' hUsed hpMem hEph
      unfold finishRkSend at hWf' ⊢; rw [hPqr]
      cases hSp : P.spqrInitSend dr6.pqrKey p.spqrCoins <;> simp only [hSp] at hWf' ⊢
      · exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5, rfl, hWf', ⟨hCI'.noRk6, hCI'.filt, hCI'.pre, hCI'.ircAg, hWf'.irc_has_used, hCI'.slotInv⟩⟩
      · unfold finishAuthM5Send at hWf' ⊢; dsimp only at hWf' ⊢
        cases hId : p.isIdealSend
        · rw [hDrEq (Or.inl hId)]; simp only [hId, Bool.false_eq_true, ↓reduceIte] at hWf' ⊢
          cases hPeer : p.peerPrincipal?.isSome <;> (
            simp only [hPeer, Bool.false_eq_true, ↓reduceIte] at hWf' ⊢
            exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5, rfl, hWf', ⟨hCI'.noRk6, hCI'.filt, hCI'.pre, hCI'.ircAg, hWf'.irc_has_used, hCI'.slotInv⟩⟩)
        · simp only [hPeerOfId hId, hId, ↓reduceIte] at hWf' ⊢
          refine RelProbUpToBad.of_pure ⟨rfl, c5', irc5, ?_, hWf', ⟨hCI'.noRk6, hCI'.filt, hCI'.pre, ?_, hWf'.irc_has_used, ?_⟩⟩
          · dsimp only [mkR5State]; congr 1; congr 1; congr 1; rw [List.map_cons]; congr 1
            · unfold setSlotRkIdealSessionM5; dsimp only; rw [lookupSlotOfSid_cons]; simp only [beq_self_eq_true, ↓reduceIte]
              by_cases hAt : r6.sendCount = idx
              · simp only [hAt, beq_self_eq_true, ↓reduceIte]; rw [hDrAt hId hAt]
              · simp [hAt, hDrEq (Or.inr hAt)]
            · exact List.map_congr_left fun s hs => by
                unfold setSlotRkIdealSessionM5; rw [lookupSlotOfSid_cons, beq_eq_false_iff_ne.mpr (Ne.symm (hNotMem s hs))]; rfl
          · intro sid' dh hNe
            by_cases hSidEq : sid' = sid
            · by_cases hAt : r6.sendCount = idx
              · subst hSidEq; rw [lookupSlotOfSid_cons] at hNe; simp [hAt] at hNe
              · rw [hSidEq]; exact hCI'.ircAg sid dh (by rw [hSidNotInSlot]; simp)
            · rw [lookupSlotOfSid_cons, beq_eq_false_iff_ne.mpr (Ne.symm hSidEq)] at hNe; exact hCI'.ircAg sid' dh hNe
          · intro s hs hS
            rcases List.mem_cons.mp hs with rfl | hs'
            · rw [lookupSlotOfSid_cons] at hS; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hS
              exact ⟨p.ephASk, hEph, hNewSlot hId hS⟩
            · rw [lookupSlotOfSid_cons, beq_eq_false_iff_ne.mpr (Ne.symm (hNotMem s hs'))] at hS
              exact hCI'.slotInv s hs' hS
    have hRealRkSend : ∀ (drKey : DRKey) rc', (p.isIdealSend = false ∨ r6.sendCount ≠ idx) →
        R5 (evalRootKdfOrRo true P c5 drKey.rootKey p.dhRatchet >>= fun r =>
              pure (finishRkSend P sid bundle m0 m1 p drKey rc' r.1.1 r.1.2 r.2 (mkR5State rkStar idx r6 c5 irc5)))
           (evalRootKdfOrRo true P r6.mst.hyb.base.rootRoCache drKey.rootKey p.dhRatchet >>= fun r =>
              pure (finishRkSend P sid bundle m0 m1 p drKey rc' r.1.1 r.1.2 r.2 r6)) := fun drKey rc' hNe =>
      RelProbUpToBad.bind_rel
        (relProbUpToBad_evalRootKdfOrRo_m5 P rkStar drKey.rootKey p.dhRatchet c5 r6.mst.hyb.base.rootRoCache hCI.filt hCI.noRk6)
        (fun y6 hBad z6 hz6 => by
          simp at hz6; subst hz6; rw [(finishRkSend_fields P sid bundle m0 m1 p drKey rc' y6.1.1 y6.1.2 y6.2 r6).2]; exact hBad)
        (fun ⟨⟨rk1, ck1_0⟩, c5'⟩ ⟨⟨_, _⟩, c6'⟩ ⟨hOut, hFilt', hNoRk', hPre', hFindRk⟩ => by
          rcases Prod.mk.inj hOut with ⟨rfl, rfl⟩
          exact hFinishAgree drKey drKey rc' rk1 ck1_0 c5' c6' rfl (fun _ => rfl)
            (fun h1 h2 => by rcases hNe with h | h <;> simp_all)
            (hCI.bump.withFindRk hNoRk' hFilt' hPre' hFindRk)
            (fun h1 h2 => by rcases hNe with h | h <;> simp_all))
    cases hId : p.isIdealSend
    · simp only [hId, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      exact RelProbUpToBad.bind_same (evalHkdfOrRo true P r6.mst.hyb.base.roCache p.secrets) fun ⟨drKey, roCache'⟩ =>
        hRealRkSend drKey roCache' (Or.inl hId)
    · simp only [hId, ↓reduceIte, Bool.true_and]
      by_cases hAt : r6.sendCount = idx
      · have hC5Eq : c5 = r6.mst.hyb.base.rootRoCache := hCI.pre (by omega)
        simp only [beq_iff_eq.mpr hAt, show decide (r6.sendCount < idx) = false by simp [hAt],
          show decide (r6.sendCount < idx + 1) = true by simp [hAt], ↓reduceIte, Bool.false_eq_true, bind_assoc, pure_bind]
        refine relProbUpToBad_bind_right_const sampleBytes32 fun rk6 =>
          RelProbUpToBad.bind_same sampleBytes32 fun ck => RelProbUpToBad.bind_same sampleBytes32 fun pk => ?_
        unfold evalRootKdfOrRo
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hC5Eq,
          find?_rk_none_of_cacheHasRk_false rkStar _ _ hCI.noRk6, bind_assoc, pure_bind]
        refine RelProbUpToBad.bind_same sampleBytes32 fun r => RelProbUpToBad.bind_same sampleBytes32 fun c => ?_
        refine hFinishAgree { rootKey := rkStar, chainKey := ck, pqrKey := pk }
          { rootKey := rk6, chainKey := ck, pqrKey := pk } r6.mst.hyb.base.roCache r c
          (((rkStar, p.dhRatchet), (r, c)) :: r6.mst.hyb.base.rootRoCache) r6.mst.hyb.base.rootRoCache rfl
          (fun h => by rcases h with h | h <;> simp [hId, hAt] at h) (fun _ _ => rfl)
          ⟨hCI.noRk6, (by have hf := hC5Eq ▸ hCI.filt; simpa [filterOutRkM5] using hf),
           (fun h => by dsimp at h; omega), hCI.ircAg, hCI.ircUsed,
           (fun s hs hS => by obtain ⟨_, ⟨k, hk, hlt⟩, _⟩ := hWf6.ideal_has_slot s hs; rw [hS] at hk; injection hk with hEq; omega)⟩
          (fun _ _ dh => by
            have hNoIrcSid : r6.mst.idealRootCache.find? (fun (k, _) => k == (sid, dh)) = none := by
              cases hF : r6.mst.idealRootCache.find? (fun (k, _) => k == (sid, dh)) with | none => rfl | some e =>
                have heUsed := hWf6.irc_has_used e (List.mem_of_find?_eq_some hF)
                have heEq := beq_iff_eq.mp (List.find?_some (p := fun (e : (SessionId S × Bytes) × (Bytes × Bytes)) => e.1 == (sid, dh)) hF)
                rw [(Prod.mk.inj heEq).1, hUsed] at heUsed; cases heUsed
            rw [hDhR]
            by_cases hDh : (dh == P.x25519 p.ephASk bundle.spkB) = true
            · rw [beq_iff_eq.mp hDh]; simp
            · have hNePair : ((rkStar, P.x25519 p.ephASk bundle.spkB) == (rkStar, dh)) = false :=
                beq_eq_false_iff_ne.mpr fun hEq => hDh (beq_iff_eq.mpr (Prod.mk.inj hEq).2.symm)
              simp only [List.find?_cons, hNePair, Bool.eq_false_iff.mpr hDh, Bool.false_eq_true, ↓reduceIte,
                find?_rk_none_of_cacheHasRk_false rkStar dh _ hCI.noRk6, hNoIrcSid, Option.map_none])
      · have hCutEq : decide (r6.sendCount < idx) = decide (r6.sendCount < idx + 1) := decide_eq_decide.mpr (by omega)
        simp only [beq_eq_false_iff_ne.mpr hAt, Bool.false_eq_true, ↓reduceIte, hCutEq, bind_assoc]
        refine RelProbUpToBad.bind_same sampleBytes32 fun rk =>
          RelProbUpToBad.bind_same sampleBytes32 fun ck => RelProbUpToBad.bind_same sampleBytes32 fun pk => ?_
        simp only [pure_bind]
        cases decide (r6.sendCount < idx + 1)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hRealRkSend { rootKey := rk, chainKey := ck, pqrKey := pk } r6.mst.hyb.base.roCache (Or.inr hAt)
        · simp only [↓reduceIte]
          exact RelProbUpToBad.bind_same sampleBytes32 fun r => RelProbUpToBad.bind_same sampleBytes32 fun c =>
            hFinishAgree _ _ _ r c c5 r6.mst.hyb.base.rootRoCache rfl (fun _ => rfl) (fun _ h => absurd h hAt)
              hCI.bump (fun _ h => absurd h hAt)

private theorem findHonestPrincipal_isSome_of_matchIdeal {S : Setup} (P : Primitives)
    (r6 : AuthM5SendRkState S) (hWf : AuthM5RkWf P r6)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkPk? : Option Bytes) (msg : PreKeyMsg)
    (s : IdealAuthSession S) (hsMem : s ∈ r6.mst.hyb.idealSessions)
    (hMatch : matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr s = true) :
    (findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk).isSome = true := by
  unfold matchIdealAuthHandshake at hMatch; simp only [Bool.and_eq_true] at hMatch
  obtain ⟨⟨idxP, eP⟩, hpMem, hpIk⟩ := hWf.ideal_sender_hon s hsMem
  dsimp only at hpIk; unfold findHonestPrincipal; rw [List.find?_isSome]
  exact ⟨(idxP, eP), hpMem, by dsimp only; rw [hpIk]; exact hMatch.1.1.1.1.1.1⟩

private theorem spqrFinishRecv_res_rel {S : Setup} (P : Primitives)
    (kEntry : PrincipalEntry) (msg : PreKeyMsg)
    (dr5 dr6 : DRKey) (rk1 ck1_0 : Bytes) (rc c5' c6' irc5' irc6' mkc)
    (hPqr : dr5.pqrKey = dr6.pqrKey) :
    (spqrFinishRecv (S := S) P kEntry msg dr5 rk1 ck1_0 rc c5' irc5' mkc).1.map
      (fun (_, r, c, pt) => (r, c, pt)) =
    (spqrFinishRecv (S := S) P kEntry msg dr6 rk1 ck1_0 rc c6' irc6' mkc).1.map
      (fun (_, r, c, pt) => (r, c, pt)) ∧
    (dr5 = dr6 →
      (spqrFinishRecv (S := S) P kEntry msg dr5 rk1 ck1_0 rc c5' irc5' mkc).1 =
      (spqrFinishRecv (S := S) P kEntry msg dr6 rk1 ck1_0 rc c6' irc6' mkc).1) := by
  unfold spqrFinishRecv; rw [hPqr]
  cases P.spqrInitRecv dr6.pqrKey msg.pqRatchetMsg with
  | none => exact ⟨rfl, fun _ => rfl⟩
  | some _ =>
    dsimp only; cases P.aeadDec _ _ msg.aeadCt with
    | none => exact ⟨rfl, fun _ => rfl⟩
    | some _ => exact ⟨rfl, fun h => by subst h; rfl⟩

private def RkRecvRel {S : Setup} (P : Primitives) (rkStar : Bytes) (idx : Nat) (msg : PreKeyMsg)
    (r6 : AuthM5SendRkState S) (z5 z6 : AuthM5RecvScheduleRes S) : Prop :=
  (match findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk with
   | some _ => z5.1.map (fun (_, rk1, ck1_1, pt) => (rk1, ck1_1, pt)) = z6.1.map (fun (_, rk1, ck1_1, pt) => (rk1, ck1_1, pt))
   | none => z5.1 = z6.1) ∧
  z5.2.1 = z6.2.1 ∧ z5.2.2.2.2 = z6.2.2.2.2 ∧
  RkCacheInv P rkStar idx r6 z5.2.2.1 z6.2.2.1 z5.2.2.2.1 z6.2.2.2.1

private theorem relProbUpToBad_authM5RkRecvSchedule {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (rkStar : Bytes) (idx : Nat)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkPk? : Option Bytes)
    (secrets : Bytes) (msg : PreKeyMsg)
    (hSpkLen : bEntry.spkSk.length = 32) (hSpkPk : bEntry.spkPk = P.x25519Base bEntry.spkSk)
    (hMsgEphLen : msg.ephAPk.length = 32)
    (r5 r6 : AuthM5SendRkState S) (hAg : AgreeOffRkM5 P rkStar idx r5 r6) :
    RelProbUpToBad (RkRecvRel P rkStar idx msg r6) (fun z6 => cacheHasRkM5 rkStar z6.2.2.1)
      (evalAuthM5RkRecvSchedule P idx r5 kEntry bEntry opkPk? secrets msg)
      (evalAuthM5RkRecvSchedule P (idx + 1) r6 kEntry bEntry opkPk? secrets msg) := by
  rcases hAg with ⟨c5, irc5, rfl, hWf6, hCI⟩
  set dhR := P.x25519 bEntry.spkSk msg.ephAPk
  let Rr := RelProbUpToBad (RkRecvRel P rkStar idx msg r6) (fun z6 => cacheHasRkM5 rkStar z6.2.2.1)
  have hSpqrPure : ∀ (dr5 dr6 : DRKey) (rk1 ck1_0 : Bytes) rc c5' c6' irc5' irc6' mkc,
      dr5.pqrKey = dr6.pqrKey → (findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk = none → dr5 = dr6) →
      RkCacheInv P rkStar idx r6 c5' c6' irc5' irc6' →
      Rr (pure (spqrFinishRecv (S := S) P kEntry msg dr5 rk1 ck1_0 rc c5' irc5' mkc))
         (pure (spqrFinishRecv (S := S) P kEntry msg dr6 rk1 ck1_0 rc c6' irc6' mkc)) := by
    intro dr5 dr6 rk1 ck1_0 rc c5' c6' irc5' irc6' mkc hPqr hDr hInv'
    refine RelProbUpToBad.of_pure ?_
    obtain ⟨h51, h52, h53, h54⟩ := spqrFinishRecv_caches (S := S) P kEntry msg dr5 rk1 ck1_0 rc c5' irc5' mkc
    obtain ⟨h61, h62, h63, h64⟩ := spqrFinishRecv_caches (S := S) P kEntry msg dr6 rk1 ck1_0 rc c6' irc6' mkc
    have hRel := spqrFinishRecv_res_rel (S := S) P kEntry msg dr5 dr6 rk1 ck1_0 rc c5' c6' irc5' irc6' mkc hPqr
    refine ⟨by cases hP0 : findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk with
      | some _ => exact hRel.1 | none => exact hRel.2 (hDr hP0),
      by rw [h51, h61, h52, h62, h53, h63, h54, h64]; exact ⟨rfl, rfl, hInv'⟩⟩
  have hRealRk : ∀ (dr5 dr6 : DRKey) rc, dr5.rootKey = dr6.rootKey → dr5.pqrKey = dr6.pqrKey →
      (findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk = none → dr5 = dr6) →
      Rr (evalRootKdfOrRo true P c5 dr5.rootKey dhR >>= fun r =>
            pure (spqrFinishRecv P kEntry msg dr5 r.1.1 r.1.2 rc r.2 irc5 r6.mst.mkSaltCache))
         (evalRootKdfOrRo true P r6.mst.hyb.base.rootRoCache dr6.rootKey dhR >>= fun r =>
            pure (spqrFinishRecv P kEntry msg dr6 r.1.1 r.1.2 rc r.2 r6.mst.idealRootCache r6.mst.mkSaltCache)) := by
    intro dr5 dr6 rc hRk hPqr hDr; rw [hRk]
    refine RelProbUpToBad.bind_rel
      (relProbUpToBad_evalRootKdfOrRo_m5 P rkStar dr6.rootKey dhR c5 r6.mst.hyb.base.rootRoCache hCI.filt hCI.noRk6)
      (fun y6 hBad z6 hz6 => by simp at hz6; subst hz6; rw [(spqrFinishRecv_caches P kEntry msg _ _ _ _ _ _ _).2.1]; exact hBad)
      (fun ⟨⟨rk1, ck1_0⟩, c5'⟩ ⟨⟨_, _⟩, c6'⟩ ⟨hOut, hFilt', hNoRk', hPre', hFindRk⟩ => by
        rcases Prod.mk.inj hOut with ⟨rfl, rfl⟩
        exact hSpqrPure dr5 dr6 rk1 ck1_0 rc c5' c6' irc5 _ _ hPqr hDr (hCI.withFindRk hNoRk' hFilt' hPre' hFindRk))
  unfold evalAuthM5RkRecvSchedule; dsimp only [mkR5State]; rw [find?_matchIdealAuthHandshake_map_setSlotRkM5]
  cases hFind : r6.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none =>
    exact RelProbUpToBad.bind_same (evalHkdfOrRo true P r6.mst.hyb.base.roCache secrets) fun ⟨drKey, rc'⟩ =>
      hRealRk drKey drKey rc' rfl rfl (fun _ => rfl)
  | some s =>
    have hsMem : s ∈ r6.mst.hyb.idealSessions := List.mem_of_find?_eq_some hFind
    have hMatch := List.find?_some hFind
    have hNotNone : findHonestPrincipal P r6.mst.hyb.base.principals msg.hdr.ikAPk = none → False := fun h => by
      have hSome := findHonestPrincipal_isSome_of_matchIdeal P r6 hWf6 kEntry bEntry opkPk? msg s hsMem hMatch
      rw [h] at hSome; cases hSome
    obtain ⟨hsUsed, ⟨k, hk, hkLt⟩, _⟩ := hWf6.ideal_has_slot s hsMem
    have hPeerSpk : P.pow8 bEntry.spkPk = P.pow8 s.peerSpkPk := by
      unfold matchIdealAuthHandshake at hMatch; simp only [Bool.and_eq_true, beq_iff_eq] at hMatch; exact hMatch.1.1.1.1.2
    let s5 := setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar s
    have hS5F : s5.sid = s.sid ∧ s5.ephAPk = s.ephAPk ∧ s5.drKey.pqrKey = s.drKey.pqrKey ∧
        s5.rk1 = s.rk1 ∧ s5.ck1_0 = s.ck1_0 := by unfold s5 setSlotRkIdealSessionM5; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hSp := fun rk1 ck1_0 c5' c6' irc5' irc6' (hInv' : RkCacheInv P rkStar idx r6 c5' c6' irc5' irc6') =>
      hSpqrPure s5.drKey s.drKey rk1 ck1_0 r6.mst.hyb.base.roCache c5' c6' irc5' irc6' r6.mst.mkSaltCache
        hS5F.2.2.1 (fun h => (hNotNone h).elim) hInv'
    simp only [Option.map_some]; change Rr _ _
    rw [show setSlotRkIdealSessionM5 r6.slotOfSid idx rkStar s = s5 from rfl,
      show P.x25519 bEntry.spkSk msg.ephAPk = dhR from rfl,
      hS5F.1, hS5F.2.1, hS5F.2.2.2.1, hS5F.2.2.2.2, hk]; dsimp only
    by_cases hKAt : k = idx
    · subst hKAt
      have hS5Rk : s5.drKey.rootKey = rkStar := by unfold s5 setSlotRkIdealSessionM5; rw [hk]; simp
      obtain ⟨ephASk, hEphPk, hC5Spec⟩ := hCI.slotInv s hsMem hk
      have hDhEq := dhRatchet_eq_iff_sameEphM5 P hP bEntry.spkSk bEntry.spkPk ephASk s.ephAPk s.peerSpkPk msg.ephAPk
        hSpkLen hSpkPk hEphPk hPeerSpk hMsgEphLen
      change (dhR == P.x25519 ephASk s.peerSpkPk) = _ at hDhEq
      simp only [show decide (k < k) = false by simp, show decide (k < k + 1) = true by simp,
        Bool.false_eq_true, ↓reduceIte, hS5Rk]
      have hSpec := hC5Spec dhR
      cases hSame : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
      · rw [hSame] at hDhEq; rw [hDhEq] at hSpec
        simp only [Bool.false_eq_true, ↓reduceIte] at hSpec ⊢
        unfold evalRootKdfOrRo evalIdealRootCache; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hF6 : r6.mst.idealRootCache.find? (fun (key, _) => key == (s.sid, dhR)) with
        | some _ =>
          rw [hF6, Option.map_some] at hSpec
          cases hF5 : c5.find? (fun (inp, _) => inp == (rkStar, dhR)) with
          | none => simp [hF5] at hSpec
          | some _ => rw [hF5, Option.map_some, Option.some.injEq] at hSpec; simp only [pure_bind, hSpec]; exact hSp _ _ _ _ _ _ hCI
        | none =>
          rw [hF6, Option.map_none] at hSpec
          have hF5 : c5.find? (fun (inp, _) => inp == (rkStar, dhR)) = none := by cases h0 : c5.find? _ <;> simp_all
          rw [hF5]; simp only [bind_assoc, pure_bind]
          refine RelProbUpToBad.bind_same sampleBytes32 fun r => RelProbUpToBad.bind_same sampleBytes32 fun c =>
            hSp r c _ _ _ _ ⟨hCI.noRk6, (by simpa [filterOutRkM5] using hCI.filt), (fun h => absurd h (by omega)),
              (fun sid dh hNe => by
                have hPairNe : (s.sid, dhR) ≠ (sid, dh) := fun h => hNe ((Prod.mk.inj h).1 ▸ hk)
                simpa only [List.find?_cons, beq_eq_false_iff_ne.mpr hPairNe] using hCI.ircAg sid dh hNe),
              (fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hsUsed) (hCI.ircUsed e)),
              (fun s' hs' hS' => by
                unfold lookupSlotOfSid at hk hS'
                rcases Option.map_eq_some_iff.mp hk with ⟨p1, h1, hp1⟩
                rcases Option.map_eq_some_iff.mp hS' with ⟨p2, h2, hp2⟩
                have hpEq := hWf6.slot_unique p1 (List.mem_of_find?_eq_some h1) p2 (List.mem_of_find?_eq_some h2) (hp1.trans hp2.symm)
                rw [hWf6.ideal_sid_nodup s' hs' s hsMem ((beq_iff_eq.mp (by simpa using List.find?_some h2)).symm.trans
                  ((congrArg Prod.fst hpEq).symm.trans (beq_iff_eq.mp (by simpa using List.find?_some h1))))]
                refine ⟨ephASk, hEphPk, fun dh => ?_⟩
                by_cases hDhHit : dh = dhR
                · subst hDhHit; simp only [List.find?_cons, beq_self_eq_true, Option.map_some, hDhEq, Bool.false_eq_true, ↓reduceIte]
                · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr fun hEq => hDhHit (Prod.mk.inj hEq).2.symm]
                  exact hC5Spec dh)⟩
      · rw [hSame] at hDhEq; rw [hDhEq] at hSpec
        simp only [↓reduceIte] at hSpec ⊢; unfold evalRootKdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hF5 : c5.find? (fun (inp, _) => inp == (rkStar, dhR)) with
        | none => simp [hF5] at hSpec
        | some _ => rw [hF5, Option.map_some, Option.some.injEq] at hSpec; simp only [pure_bind, hSpec]; exact hSp _ _ _ _ _ _ hCI
    · have hS5Rk : s5.drKey.rootKey = s.drKey.rootKey := by unfold s5 setSlotRkIdealSessionM5; rw [hk]; simp [hKAt]
      by_cases hLt : k < idx
      · simp only [decide_eq_true hLt, decide_eq_true (Nat.lt_succ_of_lt hLt), ↓reduceIte]
        cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hSlotNe : lookupSlotOfSid r6.slotOfSid s.sid ≠ some idx := by rw [hk]; simp [hKAt]
          unfold evalIdealRootCache; rw [hCI.ircAg s.sid dhR hSlotNe]
          cases r6.mst.idealRootCache.find? (fun (key, _) => key == (s.sid, dhR)) with
          | some _ => simp only [pure_bind]; exact hSp _ _ _ _ _ _ hCI
          | none =>
            simp only [bind_assoc, pure_bind]
            refine RelProbUpToBad.bind_same sampleBytes32 fun r => RelProbUpToBad.bind_same sampleBytes32 fun c =>
              hSp r c _ _ _ _ ⟨hCI.noRk6, hCI.filt, hCI.pre,
                (fun sid dh hNe => by
                  cases hEq : ((s.sid, dhR) == (sid, dh))
                  · simp only [List.find?_cons, hEq]; exact hCI.ircAg sid dh hNe
                  · simp only [List.find?_cons, hEq]),
                (fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hsUsed) (hCI.ircUsed e)),
                (fun s' hs' hS' => let ⟨e, he, hC⟩ := hCI.slotInv s' hs' hS'
                  ⟨e, he, fun dh => by
                    have hPairNe : (s.sid, dhR) ≠ (s'.sid, dh) := fun h => hSlotNe ((Prod.mk.inj h).1 ▸ hS')
                    simpa only [List.find?_cons, beq_eq_false_iff_ne.mpr hPairNe] using hC dh⟩)⟩
        · simp only [↓reduceIte, pure_bind]; exact hSp _ _ _ _ _ _ hCI
      · simp only [decide_eq_false hLt, decide_eq_false (show ¬ k < idx + 1 by omega), Bool.false_eq_true, ↓reduceIte]
        cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) <;>
        · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          exact hRealRk _ _ _ hS5Rk hS5F.2.2.1 (fun h => (hNotNone h).elim)

private theorem relProbUpToBad_authM5RkStep {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (rkStar : Bytes) (idx : Nat)
    (q : AuthQuery S) (r5 r6 : AuthM5SendRkState S) (hAg : AgreeOffRkM5 P rkStar idx r5 r6) :
    RelProbUpToBad
      (fun y5 y6 => y5.1 = y6.1 ∧ AgreeOffRkM5 P rkStar idx y5.2 y6.2)
      (fun y6 => cacheHasRkM5 rkStar y6.2.mst.hyb.base.rootRoCache)
      (authM5RkStep S P (fun k => if k == idx then pure rkStar else sampleBytes32) idx q r5)
      (authM5RkStep S P (fun _ => sampleBytes32) (idx + 1) q r6) := by
  have hAg0 := hAg; rcases hAg with ⟨c5, irc5, hR5, hWf6, hCI⟩
  have hBumpAg : AgreeOffRkM5 P rkStar idx { r5 with sendCount := r5.sendCount + 1 } { r6 with sendCount := r6.sendCount + 1 } :=
    ⟨c5, irc5, by rw [hR5]; rfl, hWf6.bump, hCI.bump⟩
  cases hWon : r6.mst.hyb.base.hasWonAuth with
  | true =>
    unfold authM5RkStep; have hWon5 : r5.mst.hyb.base.hasWonAuth = true := by rw [hR5]; exact hWon
    cases q <;> simp only [hWon, hWon5, ↓reduceIte] <;>
      first | exact RelProbUpToBad.of_pure ⟨rfl, hBumpAg⟩ | exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
  | false =>
    by_cases hIsR : isAuthRecvQuery (.inr q)
    · rw [authM5RkStep_recv_eq P _ idx q r5 (by rw [hR5]; exact hWon) hIsR,
        authM5RkStep_recv_eq P _ (idx + 1) q r6 hWon hIsR]
      subst hR5; dsimp only [mkR5State]; rw [prepRkRecv_rootRoCache]
      cases hpr : prepRkRecv P q r6.mst.hyb.base with
      | none => exact RelProbUpToBad.of_pure ⟨rfl, hAg0⟩
      | some pr =>
        obtain ⟨hMsgEphLen, ⟨bIdx, hbMem⟩, hFinF, hFinCongr⟩ := prepRkRecv_spec P q _ hpr
        obtain ⟨hSpkLen, hSpkPk⟩ := hWf6.spk_wf (bIdx, pr.bEntry) hbMem
        let r6Dec : AuthM5SendRkState S :=
          { r6 with mst := { r6.mst with hyb := { r6.mst.hyb with recvKemRecs := pr.rRec :: r6.mst.hyb.recvKemRecs } } }
        refine RelProbUpToBad.bind_rel
          (relProbUpToBad_authM5RkRecvSchedule P hP rkStar idx pr.kEntry pr.bEntry pr.opkPk?
            pr.secrets pr.msg hSpkLen hSpkPk hMsgEphLen (mkR5State rkStar idx r6Dec c5 irc5) r6Dec
            ⟨c5, irc5, rfl, hWf6.withRecv pr.rRec, ⟨hCI.noRk6, hCI.filt, hCI.pre, hCI.ircAg, hCI.ircUsed, hCI.slotInv⟩⟩)
          (fun z6 hBad y6 hy6 => by simp at hy6; subst hy6; dsimp only; rw [(hFinF _ z6).2.2.2.1]; exact hBad)
          (fun sr5 sr6 ⟨hRes, hRc, hMk, hCI'⟩ => by
            obtain ⟨hRespEq, hMstEq⟩ := hFinCongr r6Dec.mst.hyb c5 _ sr5 sr6 hRes hRc hMk
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hFinF r6Dec.mst.hyb sr6
            refine RelProbUpToBad.of_pure ⟨hRespEq, sr5.2.2.1, sr5.2.2.2.1, by dsimp only [mkR5State]; rw [hMstEq, h5],
              hWf6.ofRecvFin h1 h2 h3 h5 (fun e he => hCI'.ircUsed e (h6 ▸ he)),
              ⟨h4 ▸ hCI'.noRk6, h4 ▸ hCI'.filt, (fun h => h4 ▸ hCI'.pre h), (fun sid dh hNe => h6 ▸ hCI'.ircAg sid dh hNe),
               (fun e he => h2 ▸ hCI'.ircUsed e (h6 ▸ he)),
               (fun s hs hS => let ⟨e, he, hC⟩ := hCI'.slotInv s (h5 ▸ hs) hS; ⟨e, he, fun dh => h6 ▸ hC dh⟩)⟩⟩)
    · cases q with
      | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hIsR trivial)
      | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
        unfold authM5RkStep; have hWon5 : r5.mst.hyb.base.hasWonAuth = false := by rw [hR5]; exact hWon
        simp only [hWon, hWon5, Bool.false_eq_true, ↓reduceIte]
        split; · exact RelProbUpToBad.of_pure ⟨rfl, hBumpAg⟩
        exact relProbUpToBad_authM5RkSendStep P rkStar idx _ u bundle m0 m1 r5 r6 hAg0
      | roRootQuery rk dh =>
        unfold authM5RkStep; subst hR5; have hWon5 : (mkR5State rkStar idx r6 c5 irc5).mst.hyb.base.hasWonAuth = false := hWon
        simp only [hWon, hWon5, Bool.false_eq_true, ↓reduceIte]; dsimp only [mkR5State]
        unfold pqxdhAuthImpl1KeyG; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        refine RelProbUpToBad.bind_rel
          (relProbUpToBad_evalRootKdfOrRo_m5 P rkStar rk dh c5 r6.mst.hyb.base.rootRoCache hCI.filt hCI.noRk6)
          (fun _ hBad _ hz6 => by simp at hz6; subst hz6; exact hBad)
          (fun ⟨⟨_, _⟩, c5'⟩ ⟨⟨_, _⟩, c6'⟩ ⟨hOut, hFilt', hNoRk', hPre', hFindRk⟩ => by
            rcases Prod.mk.inj hOut with ⟨rfl, rfl⟩
            exact RelProbUpToBad.of_pure ⟨rfl, c5', irc5, rfl, hWf6.withBase _ hWf6.spk_wf rfl hWf6.ideal_sender_hon,
              ⟨hNoRk', hFilt', fun h => hPre' (hCI.pre h), hCI.ircAg, hCI.ircUsed,
               fun s hs hS => let ⟨e, he, hC⟩ := hCI.slotInv s hs hS; ⟨e, he, fun dh => by rw [hFindRk]; exact hC dh⟩⟩⟩)
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _ | revealDhSecrets =>
        unfold authM5RkStep; subst hR5; have hWon5 : (mkR5State rkStar idx r6 c5 irc5).mst.hyb.base.hasWonAuth = false := hWon
        simp only [hWon, hWon5, Bool.false_eq_true, ↓reduceIte]; dsimp only [mkR5State]
        rw [pqxdhAuthImpl1KeyG_nonRoRoot_map P _ r6.mst.hyb.base c5 ⟨id, id, id⟩, bind_map_left]
        refine relProbUpToBad_bind_same_support _ fun ⟨_, st'⟩ hq => ?_
        have hO := pqxdhAuthImpl1KeyG_other_support_m5 true P ⟨id, id⟩ hq
        have hRrcEq : st'.rootRoCache = r6.mst.hyb.base.rootRoCache := hO.rootRoCache.elim id (fun h => False.elim h.1)
        exact RelProbUpToBad.of_pure ⟨rfl, c5, irc5, rfl, hWf6.ofOtherStep hO,
          ⟨hRrcEq ▸ hCI.noRk6, hRrcEq ▸ hCI.filt, (fun h => hRrcEq ▸ hCI.pre h), hCI.ircAg,
           (fun e he => hO.usedSend ▸ hCI.ircUsed e he), hCI.slotInv⟩⟩

private theorem authM5RkCutExp_step_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (idx : Nat) :
    |authM5RkCutAdv idx S P A.1 - authM5RkCutAdv (idx + 1) S P A.1| ≤
      2 * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256 := by
  let ε : ℝ≥0∞ := ENNReal.ofReal (((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256)
  let mkFull (cut : Nat) (samp : Nat → ProbComp Bytes) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5SendRkState S) ProbComp) +
      authM5RkImpl S P samp cut
  have hBadBound : ∀ secb : Bool,
      𝒟[sampleBytes32 >>= fun rkStar =>
          (simulateQ (mkFull (idx + 1) (fun _ => sampleBytes32)) A.1.run).run (AuthM5SendRkState.empty S secb) >>= fun x =>
            pure (cacheHasRkM5 rkStar x.2.mst.hyb.base.rootRoCache)] {true} ≤ ε := by
    intro secb
    rw [OracleComp.evalDist_bind_bind_swap sampleBytes32, evalDist_bind_true_eq_probExpect_m5]
    refine probExpect_const_le_of_support _ _ _ fun x hx => ?_
    have hLen := simulateQ_authM5RkImpl_rootRoCache_length_le P (fun _ => sampleBytes32) (idx + 1)
      A.1.run S.N_send_tot S.N_recv_tot b.q_roRoot A.2.2.1 A.2.2.2.1 A.2.2.2.2.1
      (AuthM5SendRkState.empty S secb) x hx
    simp only [AuthM5SendRkState.empty, AuthM5State.empty, AuthHybridState.empty, AuthState.empty,
      List.length_nil] at hLen
    calc 𝒟[sampleBytes32 >>= fun rkStar => pure (cacheHasRkM5 rkStar x.2.mst.hyb.base.rootRoCache)] {true}
        ≤ (x.2.mst.hyb.base.rootRoCache.length : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) :=
          evalDist_sampleBytes32_cacheHasRkM5_le x.2.mst.hyb.base.rootRoCache
      _ ≤ ((b.q_roRoot + S.N_sess_tot : Nat) : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ 256) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show x.2.mst.hyb.base.rootRoCache.length ≤
            b.q_roRoot + S.N_sess_tot by unfold Setup.N_sess_tot; omega)) zero_le
      _ = ε := by
          dsimp only [ε]; rw [Nat.cast_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_add (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  have hDiffSecb : ∀ secb : Bool,
      let fin := fun x : Bool × AuthM5SendRkState S => finalizeAuthM5 S P true secb x.1 x.2.mst
      let m5 := (simulateQ (mkFull idx (fun _ => sampleBytes32)) A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin
      let m6 := (simulateQ (mkFull (idx + 1) (fun _ => sampleBytes32)) A.1.run).run (AuthM5SendRkState.empty S secb) >>= fin
      𝒟[m5] {true} ≤ 𝒟[m6] {true} + ε ∧ 𝒟[m6] {true} ≤ 𝒟[m5] {true} + ε := by
    intro secb fin m5 m6
    have hPre := congrArg (fun μ => μ {true})
      (evalDist_preSample_rkStar_eq P idx idx A.1.run secb fin)
    have hPerRk : ∀ rkStar,
        let m5p := (simulateQ (mkFull idx (fun k => if k == idx then pure rkStar else sampleBytes32)) A.1.run).run
          (AuthM5SendRkState.empty S secb) >>= fin
        let mBad := (simulateQ (mkFull (idx + 1) (fun _ => sampleBytes32)) A.1.run).run
          (AuthM5SendRkState.empty S secb) >>= fun x => pure (cacheHasRkM5 rkStar x.2.mst.hyb.base.rootRoCache)
        𝒟[m5p] {true} ≤ 𝒟[m6] {true} + 𝒟[mBad] {true} ∧ 𝒟[m6] {true} ≤ 𝒟[m5p] {true} + 𝒟[mBad] {true} := by
      intro rkStar
      have hSim := simulateQ_relProbUpToBad
        (authM5RkImpl S P (fun k => if k == idx then pure rkStar else sampleBytes32) idx)
        (authM5RkImpl S P (fun _ => sampleBytes32) (idx + 1))
        (AgreeOffRkM5 P rkStar idx)
        (fun rst => cacheHasRkM5 rkStar rst.mst.hyb.base.rootRoCache)
        (fun q s6 hBad y hy => by
          rcases authM5RkStep_rootRoCache_step P (fun _ => sampleBytes32) (idx + 1) q s6 y hy with hEq | ⟨_, _, hCons⟩
          · rw [hEq]; exact hBad
          · rw [hCons]; unfold cacheHasRkM5 at hBad ⊢; simp [hBad])
        (fun q s5 s6 hAg => relProbUpToBad_authM5RkStep P hP rkStar idx q s5 s6 hAg)
        A.1.run (AuthM5SendRkState.empty S secb) (AuthM5SendRkState.empty S secb)
        (AgreeOffRkM5.empty P rkStar idx secb)
      exact RelProbUpToBad.evalDist_bind_le hSim
        (fun _ x6 hR => by rcases hR.2 with ⟨_, _, _, _, hCI⟩; exact hCI.noRk6) fin fin
        (fun x5 x6 ⟨hB, hAg⟩ => by rcases hAg with ⟨_, _, hEq, _⟩; dsimp only [fin]; rw [hB, hEq]; rfl)
    have hConst := fun c : ℝ≥0∞ => probExpect_eq_const_of_support sampleBytes32 (fun _ => c) c (fun _ _ => rfl)
    constructor
    · rw [← hPre, evalDist_bind_true_eq_probExpect_m5]
      calc _ ≤ probExpect sampleBytes32 (fun _ => _) + probExpect sampleBytes32 _ :=
            probExpect_add_le sampleBytes32 _ _ _ (fun rkStar => (hPerRk rkStar).1)
        _ = _ := by rw [hConst, ← evalDist_bind_true_eq_probExpect_m5]
        _ ≤ _ := add_le_add le_rfl (hBadBound secb)
    · calc _ = probExpect sampleBytes32 (fun _ => _) := (hConst _).symm
        _ ≤ probExpect sampleBytes32 _ + probExpect sampleBytes32 _ :=
            probExpect_add_le sampleBytes32 _ _ _ (fun rkStar => (hPerRk rkStar).2)
        _ = _ := by rw [← evalDist_bind_true_eq_probExpect_m5, hPre, ← evalDist_bind_true_eq_probExpect_m5]
        _ ≤ _ := add_le_add le_rfl (hBadBound secb)
  have hAvg : ∀ (f g : Bool → ProbComp Bool),
      (∀ secb, 𝒟[f secb] {true} ≤ 𝒟[g secb] {true} + ε) →
      (𝒟[($ᵗ Bool) >>= f] {true}).toReal ≤ (𝒟[($ᵗ Bool) >>= g] {true}).toReal + ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256 :=
    fun f g h => by
      have hLe : 𝒟[($ᵗ Bool) >>= f] {true} ≤ 𝒟[($ᵗ Bool) >>= g] {true} + ε := by
        rw [evalDist_bind_true_eq_probExpect_m5]
        calc probExpect ($ᵗ Bool) _ ≤ probExpect ($ᵗ Bool) _ + probExpect ($ᵗ Bool) (fun _ => ε) := probExpect_add_le ($ᵗ Bool) _ _ _ h
          _ = _ := by rw [← evalDist_bind_true_eq_probExpect_m5, probExpect_eq_const_of_support ($ᵗ Bool) _ _ (fun _ _ => rfl)]
      have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hLe
      rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at hR
  have h1 := hAvg _ _ fun secb => (hDiffSecb secb).1
  have h2 := hAvg _ _ fun secb => (hDiffSecb secb).2
  change (𝒟[authM5RkCutExp idx S P A.1] {true}).toReal ≤ (𝒟[authM5RkCutExp (idx + 1) S P A.1] {true}).toReal + _ at h1
  change (𝒟[authM5RkCutExp (idx + 1) S P A.1] {true}).toReal ≤ (𝒟[authM5RkCutExp idx S P A.1] {true}).toReal + _ at h2
  have hAbs : |(𝒟[authM5RkCutExp idx S P A.1] {true}).toReal - (𝒟[authM5RkCutExp (idx + 1) S P A.1] {true}).toReal| ≤
      ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hBias := abs_sub_boolBias_toReal_le_two_mul_abs_sub (authM5RkCutExp idx S P A.1) (authM5RkCutExp (idx + 1) S P A.1)
  unfold authM5RkCutAdv; linarith

/-- Audit M5 hop `G3.5_send → G3.6_send`: replacing `RootKdfRO` on ideal send sessions with
    fresh uniform `(rk1, ck1_0)` (and routing Type (b1) recvs to `idealRootCache`) loses at most
    `2 * N_send_tot * (q_roRoot + N_sess_tot) / 2^256`. -/
theorem authM5_hop_G3_5_G3_6_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    |authM5Adv .g3_5_send S P A.1 - authM5Adv .g3_6_send S P A.1| ≤
      2 * (S.N_send_tot : ℝ) * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256 := by
  have h0 : authM5Adv .g3_5_send S P A.1 = authM5RkCutAdv 0 S P A.1 := by
    unfold authM5Adv authM5RkCutAdv; rw [authM5RkCutExp_zero_eq]
  have hEnd : authM5Adv .g3_6_send S P A.1 = authM5RkCutAdv S.N_send_tot S P A.1 := by
    unfold authM5Adv authM5RkCutAdv; rw [authM5RkCutExp_end_eq S P b A]
  rw [h0, hEnd]
  have hTele : ∀ n : Nat,
      |authM5RkCutAdv 0 S P A.1 - authM5RkCutAdv n S P A.1| ≤
        (n : ℝ) * (2 * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hStep := authM5RkCutExp_step_le S P hP b A n
      have hTri := abs_sub_le (authM5RkCutAdv 0 S P A.1) (authM5RkCutAdv n S P A.1)
        (authM5RkCutAdv (n + 1) S P A.1)
      push_cast; linarith
  have hN := hTele S.N_send_tot; linarith

end Proofs.SignalPqxdh.Security

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Base -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5GapDhRecv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5RootRo -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5 Type-(b2) `RootKdfRO` collision bound (`Auth1KeyM5BadRootRecv`)

Defines the traced `.g4_fn` (`checkAuth = false`) experiment `runAuthM5B2Trace` and its
stop-on-hit variant `runAuthM5B2TraceStop`, proves the trace projection to `runAuthM5G4Trace`,
exact lazy `rootRoCache` discard elimination on Type-(b2) receives, and single-slot pre-sampling
of `rkStar`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security

namespace Proofs.SignalPqxdh.Security

/-! ## Traced `.g4_fn` state and unified step -/

/-- Record of a Type-(b2) receive query that missed `roCache` and sampled a fresh `drKey`. -/
structure AuthM5B2SrcRec where
  srcSlot : ℕ
  uIdx    : ℕ
  bKey    : ℕ × ℕ
  secrets : Bytes
  rkStar  : Bytes
  deriving DecidableEq, Repr

/-- Traced `.g4_fn` (`checkAuth = false`) state augmenting `AuthM5G4TraceState S` with
    Type-(b2) root-key collision tracking. -/
structure AuthM5B2TraceState (S : Setup) where
  tr              : AuthM5G4TraceState S
  recvCount       : ℕ := 0
  nonB2RootKeys   : List Bytes := []
  b2SrcRecs       : List AuthM5B2SrcRec := []
  b2RootHitAtRec  : List ℕ := []
  b2SrcHitLatched : List ℕ := []

@[expose] def AuthM5B2TraceState.empty (S : Setup) (secb : Bool) : AuthM5B2TraceState S :=
  { tr := AuthM5G4TraceState.empty S secb }

/-- Sticky per-source-slot bad event: `srcSlot` was a Type-(b2) `roCache` miss with sender `uIdx`
    and root key `rkStar`, and `rkStar ∈ nonB2RootKeys` occurred before `corruptIK uIdx`. -/
@[expose] def badRootHitB2FromSrc {S : Setup} (srcSlot : ℕ) (bs : AuthM5B2TraceState S) : Bool :=
  bs.b2SrcHitLatched.contains srcSlot ||
  bs.b2SrcRecs.any (fun r =>
    r.srcSlot == srcSlot &&
    (match bs.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) with
     | some (_, uEntry) => !uEntry.corrupted
     | none             => false) &&
    bs.nonB2RootKeys.contains r.rkStar)

/-- Replace only `tr.mst.hyb.base.rootRoCache` in `AuthM5B2TraceState S`. -/
@[expose] def withB2RootCache {S : Setup}
    (c : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (bs : AuthM5B2TraceState S) : AuthM5B2TraceState S :=
  { bs with tr := { bs.tr with mst := { bs.tr.mst with
      hyb := { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with rootRoCache := c } } } } }

/-- Traced `send` step (adds `drKey.rootKey` to `nonB2RootKeys` on non-ideal sends). -/
@[expose] def authM5B2SendStep (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bs : AuthM5B2TraceState S) : ProbComp (AuthResponse × AuthM5B2TraceState S) := do
  let tr := bs.tr
  let mst := tr.mst
  let hst := mst.hyb
  let st := hst.base
  if m0.length != m1.length then return (.noneResp, bs)
  if st.usedSendSessions.contains sid then return (.noneResp, bs)
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val)
    | return (.noneResp, bs)
  let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
  let isFreshPeer : Bool := peerPrincipal?.elim false (fun p => !p.2.corrupted)
  if !isFreshPeer && m0 != m1 then return (.noneResp, bs)
  let msgPlain := if isFreshPeer then (if st.secb then m1 else m0) else m0
  if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return (.noneResp, bs)
  let ekASk ← sampleScalar32
  let kemCoins ← sampleCoins32
  let ephASk ← sampleScalar32
  let spqrCoins ← sampleCoins32
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return (.noneResp, bs)
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins | return (.noneResp, bs)
  let ekAPk := P.x25519Base ekASk
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle
  let spkHonIdeal := checkBundleSpkHonIdeal P st.principals st.spkBundles bundle
  let isIdealSend : Bool := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
  let sendRecs' := if isIdealSend then tr.sendRecs else (u.val, bundle.spkB) :: tr.sendRecs
  let secrets := buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB)
    (P.x25519 ekASk bundle.ikB) (P.x25519 ekASk bundle.spkB)
    (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss
  let (drKey, roCache') ←
    if isIdealSend then do let dk ← sampleDRKey96; pure (dk, st.roCache)
    else evalHkdfOrRo true P st.roCache secrets
  let ephAPk := P.x25519Base ephASk
  let ((rk1, ck1_0), rootRoCache') ←
    if isIdealSend then do
      let r ← sampleBytes32
      let c ← sampleBytes32
      pure ((r, c), st.rootRoCache)
    else
      evalRootKdfOrRo true P st.rootRoCache drKey.rootKey (P.x25519 ephASk bundle.spkB)
  let nonB2' := if isIdealSend then bs.nonB2RootKeys else drKey.rootKey :: bs.nonB2RootKeys
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { hst with base := { st with roCache := roCache', rootRoCache := rootRoCache' } } }
  let (mkSeed, ck1_1) ←
    if isIdealSend then do
      let ms ← sampleBytes32
      let cn ← sampleBytes32
      pure (ms, cn)
    else pure (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)
  let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins
    | return (.noneResp,
        { bs with tr := { tr with mst := mstPersisted, sendRecs := sendRecs' },
                  nonB2RootKeys := nonB2' })
  let deriveMessageKeys ←
    if isIdealSend then sampleMessageKeys80 else pure (P.deriveMsgKeys mkSeed spqrSalt?)
  let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
  let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
  let (resp, mst') := finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
    ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon
    drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain
    roCache' rootRoCache' mst
  return (resp,
    { bs with tr := { tr with mst := mst', sendRecs := sendRecs' },
              nonB2RootKeys := nonB2' })

/-- Output of `evalAuthM5B2RecvSchedule`: standard `AuthM5RecvScheduleRes` plus updated
    `nonB2RootKeys`, `b2SrcRecs`, and `b2RootHitAtRec`. -/
abbrev AuthM5B2RecvSchedRes (S : Setup) :=
  AuthM5RecvScheduleRes S × List Bytes × List AuthM5B2SrcRec × List ℕ

/-- Non-(b2) receive schedule shared by corrupted honest senders and adversarial senders. -/
@[expose] def evalAuthM5B2RecvNonB2 {S : Setup} (P : Primitives)
    (bs : AuthM5B2TraceState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (secrets : Bytes) (msg : PreKeyMsg) : ProbComp (AuthM5B2RecvSchedRes S) := do
  let mst := bs.tr.mst
  let st := mst.hyb.base
  let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
  let (drKey, roCache') ← evalHkdfOrRo true P st.roCache secrets
  let ((rk1, ck1_0), rootRoCache') ←
    evalRootKdfOrRo true P st.rootRoCache drKey.rootKey (P.x25519 bEntry.spkSk msg.ephAPk)
  let res? :=
    match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
    | none => none
    | some (_pqrStB, spqrSalt?) =>
      match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt with
      | none => none
      | some pt => some (drKey, rk1, P.chainKdfNext ck1_0, pt)
  return ((res?, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
    drKey.rootKey :: bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec)

/-- Parameterised `.g4_fn` receive schedule tracking `nonB2RootKeys`, `b2SrcRecs`, and
    `b2RootHitAtRec`. -/
@[expose] def evalAuthM5B2RecvSchedule {S : Setup} (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (P : Primitives)
    (bs : AuthM5B2TraceState S) (kVal jVal : ℕ) (kEntry : PrincipalEntry)
    (bEntry : SpkBundleEntry) (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    ProbComp (AuthM5B2RecvSchedRes S) := do
  let mst := bs.tr.mst
  let st := mst.hyb.base
  let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
  let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
  match mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    if P.pow8 msg.ephAPk == P.pow8 s.ephAPk then
      let res? :=
        match P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
        | none => none
        | some (_pqrStB, spqrSalt?) =>
          if sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt then
            some (s.drKey, s.rk1, s.ck1_1, s.msgPlain)
          else none
      return ((res?, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
        bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec)
    else
      let (_, irc') ← evalIdealRootCache mst.idealRootCache s.sid dhRatchet
      return ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
        bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec)
  | none =>
    match (findHonestPrincipal P st.principals msg.hdr.ikAPk).bind
        (fun (sIdx, sEntry) => if !sEntry.corrupted then some sIdx else none) with
    | some sIdx =>
      let (drKey, roCache', wasMiss) ←
        match st.roCache.find? (fun (inp, _) => inp == secrets) with
        | some (_, dk) => pure (dk, st.roCache, false)
        | none => do
          let dk ←
            if targetSrc == some bs.recvCount then do
              let rk ← sampRk
              let ck ← sampleBytes32
              let pk ← sampleBytes32
              pure { rootKey := rk, chainKey := ck, pqrKey := pk }
            else sampleDRKey96
          pure (dk, (secrets, dk) :: st.roCache, true)
      let rootRoCache' ←
        if lazyB2 then pure st.rootRoCache
        else do
          let (_, rrc') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
          pure rrc'
      let b2SrcRecs' :=
        if wasMiss then
          { srcSlot := bs.recvCount, uIdx := sIdx, bKey := (kVal, jVal),
            secrets := secrets, rkStar := drKey.rootKey } :: bs.b2SrcRecs
        else bs.b2SrcRecs
      let b2Hit' :=
        if bs.nonB2RootKeys.contains drKey.rootKey then bs.recvCount :: bs.b2RootHitAtRec
        else bs.b2RootHitAtRec
      return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
        bs.nonB2RootKeys, b2SrcRecs', b2Hit')
    | none => evalAuthM5B2RecvNonB2 P bs kEntry bEntry secrets msg

/-- Unified traced receive step handling both `recvOPK` (`.inl o`) and `recvNoOPK` (`.inr l`). -/
@[expose] def authM5B2RecvStep {S : Setup} (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (P : Primitives) (k : Fin S.N_id) (j : Fin S.N_recv)
    (slot : Fin S.N_opk ⊕ Fin S.N_no_opk) (msg : PreKeyMsg)
    (bs : AuthM5B2TraceState S) : ProbComp (AuthResponse × AuthM5B2TraceState S) := do
  let tr := bs.tr
  let mst := tr.mst
  let hst := mst.hyb
  let st := hst.base
  let respRecs' :=
    if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: tr.respRecs
    else tr.respRecs
  let bsBump : AuthM5B2TraceState S :=
    { bs with tr := { tr with respRecs := respRecs' }, recvCount := bs.recvCount + 1 }
  let opkHdr? := match slot with | .inl o => some (UInt32.ofNat o.val) | .inr _ => none
  if !(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
       msg.hdr.opkId? == opkHdr? && msg.hdr.ikAPk.length == 32 &&
       msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) then
    return (.noneResp, bsBump)
  let isUsed := match slot with
    | .inl o => st.usedRecvOPK.contains (k.val, j.val, o.val)
    | .inr l => st.usedRecvNoOPK.contains (k.val, j.val, l.val)
  if isUsed then return (.noneResp, bsBump)
  if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, bsBump)
  let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
    | return (.noneResp, bsBump)
  let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
    | return (.noneResp, bsBump)
  let opkRes? : Option (Option Bytes × Option Bytes ×
      (List (ℕ × UInt32 × UInt32 × Bytes) → AuthHybridState S →
        AuthM5RecvScheduleRes S → AuthResponse × AuthM5State S)) :=
    match slot with
    | .inl o =>
      match st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => none
      | some (_, oEntry) =>
        if oEntry.consumed then none
        else some (some oEntry.opkPk, some (P.x25519 oEntry.opkSk msg.hdr.ekAPk),
          fun ut hstD sr => finishAuthM5RecvOPK false P k j o kEntry bEntry oEntry ut msg hstD sr)
    | .inr l =>
      some (none, none, fun ut hstD sr => finishAuthM5RecvNoOPK false P k j l kEntry bEntry ut msg hstD sr)
  let some (opkPk?, dh4?, finFn) := opkRes? | return (.noneResp, bsBump)
  let (replayOk, usedTriples') :=
    checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
  if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
    return (.noneResp, bsBump)
  let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, bsBump)
  let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
    { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
  let hstDec := { hst with recvKemRecs := rKem :: hst.recvKemRecs }
  let bsDec := { bs with tr := { tr with mst := { mst with hyb := hstDec } } }
  let secrets := buildSecrets (P.x25519 bEntry.spkSk msg.hdr.ikAPk)
    (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk) (P.x25519 bEntry.spkSk msg.hdr.ekAPk) dh4? ss
  let (schedRes, nonB2', b2Src', b2Hit') ←
    evalAuthM5B2RecvSchedule lazyB2 targetSrc sampRk P bsDec k.val j.val kEntry bEntry
      opkPk? secrets msg
  let (resp, mst') := finFn usedTriples' hstDec schedRes
  return (resp,
    { bs with
      tr := { tr with mst := mst', respRecs := respRecs' }
      recvCount := bs.recvCount + 1
      nonB2RootKeys := nonB2'
      b2SrcRecs := b2Src'
      b2RootHitAtRec := b2Hit' })

/-- Parameterised traced `.g4_fn` (`checkAuth = false`) step. -/
@[expose] def authM5B2StepCore (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (S : Setup) (P : Primitives) (q : AuthQuery S)
    (bs : AuthM5B2TraceState S) : ProbComp (AuthResponse × AuthM5B2TraceState S) := do
  let tr := bs.tr
  let mst := tr.mst
  let st := mst.hyb.base
  match q with
  | .corruptIK u =>
    let latched' :=
      latchDh1M5ForPrincipal S P u.val st tr.advRoLog tr.sendRecs tr.respRecs tr.latchedDh1
    let b2Latched' :=
      match st.principals.find? (fun (idx, _) => idx == u.val) with
      | some (_, uEntry) =>
        if !uEntry.corrupted then
          ((bs.b2SrcRecs.filter (fun r =>
            r.uIdx == u.val && bs.nonB2RootKeys.contains r.rkStar)).map (·.srcSlot)) ++
          bs.b2SrcHitLatched
        else bs.b2SrcHitLatched
      | none => bs.b2SrcHitLatched
    let (resp, mst') ← authM5Step .g4_fn false S P (.corruptIK u) mst
    return (resp,
      { bs with tr := { tr with mst := mst', latchedDh1 := latched' },
                b2SrcHitLatched := b2Latched' })
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then return (.noneResp, bs)
    authM5B2SendStep S P (.sendOPK u i) u bundle m0 m1 bs
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then return (.noneResp, bs)
    authM5B2SendStep S P (.sendNoOPK u i) u bundle m0 m1 bs
  | .recvOPK k j o msg => authM5B2RecvStep lazyB2 targetSrc sampRk P k j (.inl o) msg bs
  | .recvNoOPK k j l msg => authM5B2RecvStep lazyB2 targetSrc sampRk P k j (.inr l) msg bs
  | .roQuery secrets =>
    let (resp, mst') ← authM5Step .g4_fn false S P (.roQuery secrets) mst
    return (resp, { bs with tr := { tr with mst := mst', advRoLog := secrets :: tr.advRoLog } })
  | .roRootQuery rk dh =>
    let (resp, mst') ← authM5Step .g4_fn false S P (.roRootQuery rk dh) mst
    return (resp, { bs with tr := { tr with mst := mst' }, nonB2RootKeys := rk :: bs.nonB2RootKeys })
  | q_other =>
    let (resp, mst') ← authM5Step .g4_fn false S P q_other mst
    return (resp, { bs with tr := { tr with mst := mst' } })

@[expose] def pqxdhAuthM5B2ImplCore (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5B2TraceState S) ProbComp) :=
  fun q => StateT.mk (authM5B2StepCore lazyB2 targetSrc sampRk S P q)

@[expose] def runAuthM5B2TraceCore (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5B2TraceState S) := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5B2TraceState S) ProbComp) +
    pqxdhAuthM5B2ImplCore lazyB2 targetSrc sampRk S P
  let (b', finalBs) ← (simulateQ impl A.run).run (AuthM5B2TraceState.empty S secb)
  return (secb, b', finalBs)

/-- Live traced `.g4_fn` (`checkAuth = false`) experiment with Type-(b2) root-key tracking. -/
@[expose] def runAuthM5B2Trace (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5B2TraceState S) :=
  runAuthM5B2TraceCore false none sampleBytes32 S P A

/-- Step function that freezes state immediately once `b2RootHitAtRec` becomes non-empty. -/
@[expose] def authM5B2StepStop (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (S : Setup) (P : Primitives) (q : AuthQuery S)
    (bs : AuthM5B2TraceState S) : ProbComp (AuthResponse × AuthM5B2TraceState S) :=
  if !bs.b2RootHitAtRec.isEmpty then pure (.noneResp, bs)
  else authM5B2StepCore lazyB2 targetSrc sampRk S P q bs

@[expose] def pqxdhAuthM5B2ImplStop (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5B2TraceState S) ProbComp) :=
  fun q => StateT.mk (authM5B2StepStop lazyB2 targetSrc sampRk S P q)

@[expose] def runAuthM5B2TraceStopCore (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5B2TraceState S) := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5B2TraceState S) ProbComp) +
    pqxdhAuthM5B2ImplStop lazyB2 targetSrc sampRk S P
  let (b', finalBs) ← (simulateQ impl A.run).run (AuthM5B2TraceState.empty S secb)
  return (secb, b', finalBs)

@[expose] def runAuthM5B2TraceStop (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5B2TraceState S) :=
  runAuthM5B2TraceStopCore false none sampleBytes32 S P A

@[expose] def runAuthM5B2TraceStopLazy (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthM5B2TraceState S) :=
  runAuthM5B2TraceStopCore true none sampleBytes32 S P A

/-! ## Shared structural helpers -/

private abbrev RootCacheEntries := List ((Bytes × Bytes) × (Bytes × Bytes))

private def RootCacheEq (c1 c2 : RootCacheEntries) : Prop :=
  ∀ k, c1.find? (fun p => p.1 == k) = c2.find? (fun p => p.1 == k)

private def sampleRootPairM5 : ProbComp (Bytes × Bytes) := do
  let r ← sampleBytes32
  let c ← sampleBytes32
  pure (r, c)

private theorem withB2RootCache_self {S : Setup} (bs : AuthM5B2TraceState S) :
    withB2RootCache bs.tr.mst.hyb.base.rootRoCache bs = bs := rfl

private theorem withB2RootCache_withB2RootCache {S : Setup}
    (c1 c2 : RootCacheEntries) (bs : AuthM5B2TraceState S) :
    withB2RootCache c1 (withB2RootCache c2 bs) = withB2RootCache c1 bs := rfl

private theorem evalDist_swap_congr {γ α β : Type} [MeasurableSpace β]
    (mu : ProbComp γ) (mx : ProbComp α) (k1 : γ → α → ProbComp β) (k2 : α → ProbComp β)
    (h : ∀ a ∈ support mx, 𝒟[mu >>= fun v => k1 v a] = 𝒟[k2 a]) :
    𝒟[mu >>= fun v => mx >>= k1 v] = 𝒟[mx >>= k2] := by
  rw [OracleComp.evalDist_bind_bind_swap mu mx]
  exact OracleComp.evalDist_bind_congr_of_support mx _ _ h

private theorem finishAuthM5RecvOPK_withRoot {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry : OpkEntry)
    (ut : List (ℕ × UInt32 × UInt32 × Bytes)) (msg : PreKeyMsg) (hst : AuthHybridState S)
    (res? : Option (DRKey × Bytes × Bytes × Bytes)) (roC ca cb : RootCacheEntries)
    (roC' : List (Bytes × DRKey)) (irc : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    let hstA := { hst with base := { hst.base with rootRoCache := ca } }
    let rB := finishAuthM5RecvOPK checkAuth P k j o kEntry bEntry oEntry ut msg
      hst (res?, roC', cb, irc, mkc)
    finishAuthM5RecvOPK checkAuth P k j o kEntry bEntry oEntry ut msg
      hstA (res?, roC', roC, irc, mkc) =
    (rB.1, { rB.2 with hyb := { rB.2.hyb with base := { rB.2.hyb.base with rootRoCache := roC } } }) := by
  unfold finishAuthM5RecvOPK
  cases res? with
  | none => rfl
  | some r =>
    rcases r with ⟨_, _, _, _⟩; dsimp only
    cases findHonestPrincipal P hst.base.principals msg.hdr.ikAPk with
    | none => rfl
    | some _ => dsimp only; split <;> rfl

private theorem finishAuthM5RecvNoOPK_withRoot {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (ut : List (ℕ × UInt32 × UInt32 × Bytes)) (msg : PreKeyMsg) (hst : AuthHybridState S)
    (res? : Option (DRKey × Bytes × Bytes × Bytes)) (roC ca cb : RootCacheEntries)
    (roC' : List (Bytes × DRKey)) (irc : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc : List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :
    let hstA := { hst with base := { hst.base with rootRoCache := ca } }
    let rB := finishAuthM5RecvNoOPK checkAuth P k j l kEntry bEntry ut msg
      hst (res?, roC', cb, irc, mkc)
    finishAuthM5RecvNoOPK checkAuth P k j l kEntry bEntry ut msg
      hstA (res?, roC', roC, irc, mkc) =
    (rB.1, { rB.2 with hyb := { rB.2.hyb with base := { rB.2.hyb.base with rootRoCache := roC } } }) := by
  unfold finishAuthM5RecvNoOPK
  cases res? with
  | none => rfl
  | some r =>
    rcases r with ⟨_, _, _, _⟩; dsimp only
    cases findHonestPrincipal P hst.base.principals msg.hdr.ikAPk with
    | none => rfl
    | some _ => dsimp only; split <;> rfl

/-- Disjunctive characterization of `authM5B2StepCore` on receive queries (early-exit vs schedule). -/
abbrev B2RecvStepCases {S : Setup} (P : Primitives)
    (step : Bool → Option ℕ → ProbComp Bytes → AuthM5B2TraceState S →
      ProbComp (AuthResponse × AuthM5B2TraceState S))
    (bs : AuthM5B2TraceState S) : Prop :=
  (∃ bsBump : AuthM5B2TraceState S,
    bsBump.tr.mst.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
    bsBump.b2SrcHitLatched = bs.b2SrcHitLatched ∧
    bsBump.b2SrcRecs = bs.b2SrcRecs ∧
    bsBump.recvCount = bs.recvCount + 1 ∧
    bsBump.tr.mst.hyb.base.rootRoCache = bs.tr.mst.hyb.base.rootRoCache ∧
    (∀ c lazyB2 targetSrc sampRk,
      step lazyB2 targetSrc sampRk (withB2RootCache c bs) =
        pure (.noneResp, withB2RootCache c bsBump))) ∨
  (∃ (bs0 : AuthM5B2TraceState S) (kVal jVal : ℕ) (kEntry : PrincipalEntry)
      (bEntry : SpkBundleEntry) (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
      (kF : AuthM5B2RecvSchedRes S → AuthResponse × AuthM5B2TraceState S),
    bs0.recvCount = bs.recvCount ∧
    bs0.b2SrcRecs = bs.b2SrcRecs ∧
    bs0.tr.mst.hyb.base.rootRoCache = bs.tr.mst.hyb.base.rootRoCache ∧
    (∀ c lazyB2 targetSrc sampRk,
      step lazyB2 targetSrc sampRk (withB2RootCache c bs) =
        evalAuthM5B2RecvSchedule lazyB2 targetSrc sampRk P (withB2RootCache c bs0)
          kVal jVal kEntry bEntry opkPk? secrets msg >>= fun r => pure (kF r)) ∧
    (∀ r, (kF r).2.recvCount = bs.recvCount + 1 ∧
          (kF r).2.tr.mst.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
          (kF r).2.b2SrcHitLatched = bs.b2SrcHitLatched ∧
          (kF r).2.b2SrcRecs = r.2.2.1) ∧
    (∀ res? roC rrc irc mkc nb b2s b2h,
      (kF ((res?, roC, rrc, irc, mkc), nb, b2s, b2h)).2.tr.mst.hyb.base.rootRoCache = rrc) ∧
    (∀ res? roC ca cb irc mkc nb b2s b2h,
      (kF ((res?, roC, ca, irc, mkc), nb, b2s, b2h)).1 =
        (kF ((res?, roC, cb, irc, mkc), nb, b2s, b2h)).1 ∧
      (kF ((res?, roC, ca, irc, mkc), nb, b2s, b2h)).2 =
        withB2RootCache ca (kF ((res?, roC, cb, irc, mkc), nb, b2s, b2h)).2) ∧
    (∀ roC rrc irc mkc nb b2s b2h,
      kF ((none, roC, rrc, irc, mkc), nb, b2s, b2h) =
        (.noneResp, withB2RootCache rrc
          (kF ((none, roC, bs0.tr.mst.hyb.base.rootRoCache, irc, mkc), nb, b2s, b2h)).2)))

private theorem authM5B2RecvStep_cases {S : Setup} (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (slot : Fin S.N_opk ⊕ Fin S.N_no_opk)
    (msg : PreKeyMsg) (bs : AuthM5B2TraceState S) :
    B2RecvStepCases P (fun lazyB2 targetSrc sampRk =>
      authM5B2RecvStep lazyB2 targetSrc sampRk P k j slot msg) bs := by
  let respRecs' :=
    if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
      { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs.tr.respRecs
    else bs.tr.respRecs
  let bsBump : AuthM5B2TraceState S :=
    { bs with tr := { bs.tr with respRecs := respRecs' }, recvCount := bs.recvCount + 1 }
  have hEarly : (∀ c lazyB2 targetSrc sampRk,
      authM5B2RecvStep lazyB2 targetSrc sampRk P k j slot msg (withB2RootCache c bs) =
        pure (.noneResp, withB2RootCache c bsBump)) →
      B2RecvStepCases P (fun lazyB2 targetSrc sampRk =>
        authM5B2RecvStep lazyB2 targetSrc sampRk P k j slot msg) bs :=
    fun h => Or.inl ⟨bsBump, rfl, rfl, rfl, rfl, rfl, h⟩
  let opkHdr? := match slot with | .inl o => some (UInt32.ofNat o.val) | .inr _ => none
  let isUsed := match slot with
    | .inl o => bs.tr.mst.hyb.base.usedRecvOPK.contains (k.val, j.val, o.val)
    | .inr l => bs.tr.mst.hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val)
  by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == opkHdr? && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · exact hEarly fun _ _ _ _ => by simp only [authM5B2RecvStep, withB2RootCache, opkHdr?, h1, ↓reduceIte]; rfl
  by_cases h2 : isUsed = true
  · exact hEarly fun _ _ _ _ => by
      simp only [authM5B2RecvStep, withB2RootCache, opkHdr?, isUsed, h1, h2, Bool.false_eq_true, ↓reduceIte]; rfl
  by_cases h3 : (!koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk) = true
  · exact hEarly fun _ _ _ _ => by
      simp only [authM5B2RecvStep, withB2RootCache, opkHdr?, isUsed, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]; rfl
  cases hP1 : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none =>
    exact hEarly fun _ _ _ _ => by
      simp only [authM5B2RecvStep, withB2RootCache, opkHdr?, isUsed, h1, h2, h3, hP1, Bool.false_eq_true, ↓reduceIte]; rfl
  | some pk =>
    cases hP2 : bs.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none =>
      exact hEarly fun _ _ _ _ => by
        simp only [authM5B2RecvStep, withB2RootCache, opkHdr?, isUsed, h1, h2, h3, hP1, hP2, Bool.false_eq_true, ↓reduceIte]; rfl
    | some pb =>
      let opkRes? : Option (Option Bytes × Option Bytes ×
          (List (ℕ × UInt32 × UInt32 × Bytes) → AuthHybridState S →
            AuthM5RecvScheduleRes S → AuthResponse × AuthM5State S)) :=
        match slot with
        | .inl o =>
          match bs.tr.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
          | none => none
          | some (_, oEntry) =>
            if oEntry.consumed then none
            else some (some oEntry.opkPk, some (P.x25519 oEntry.opkSk msg.hdr.ekAPk),
              fun ut hstD sr => finishAuthM5RecvOPK false P k j o pk.2 pb.2 oEntry ut msg hstD sr)
        | .inr l =>
          some (none, none, fun ut hstD sr => finishAuthM5RecvNoOPK false P k j l pk.2 pb.2 ut msg hstD sr)
      cases hOpk : opkRes? with
      | none =>
        exact hEarly fun _ _ _ _ => by
          cases slot with
          | inl o =>
            simp only [authM5B2RecvStep, withB2RootCache, opkHdr?, isUsed, h1, h2, h3, hP1, hP2, Bool.false_eq_true, ↓reduceIte]
            dsimp only [opkRes?] at hOpk; rw [hOpk]
          | inr _ => dsimp only [opkRes?] at hOpk; cases hOpk
      | some triple =>
        rcases triple with ⟨opkPk?, dh4?, finFn⟩
        have hFinProps :
            (∀ ut hst res? roC ca cb roC' irc mkc,
              let hstA := { hst with base := { hst.base with rootRoCache := ca } }
              let rB := finFn ut hst (res?, roC', cb, irc, mkc)
              finFn ut hstA (res?, roC', roC, irc, mkc) =
                (rB.1, { rB.2 with hyb := { rB.2.hyb with base := { rB.2.hyb.base with rootRoCache := roC } } })) ∧
            (∀ ut hst sr, (finFn ut hst sr).2.hyb.base.principals = hst.base.principals) ∧
            (∀ ut hst roC rrc irc mkc, (finFn ut hst (none, roC, rrc, irc, mkc)).1 = .noneResp) := by
          cases slot with
          | inl o =>
            dsimp only [opkRes?] at hOpk
            cases hFO : bs.tr.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
            | none => rw [hFO] at hOpk; cases hOpk
            | some po =>
              rw [hFO] at hOpk; dsimp only at hOpk; split_ifs at hOpk
              injection hOpk with hT; injection hT with _ hT2; injection hT2 with _ hFn; subst hFn
              refine ⟨fun ut hst res? roC ca cb roC' irc mkc =>
                  finishAuthM5RecvOPK_withRoot false P k j o pk.2 pb.2 po.2 ut msg hst res? roC ca cb roC' irc mkc,
                fun ut hst ⟨res?, _, _, _, _⟩ => by
                  unfold finishAuthM5RecvOPK; dsimp only; cases res? with
                  | none => rfl | some r => rcases r with ⟨_, _, _, _⟩; dsimp only; cases findHonestPrincipal P hst.base.principals msg.hdr.ikAPk with | none => rfl | some _ => dsimp only; split <;> rfl,
                fun _ _ _ _ _ _ => rfl⟩
          | inr l =>
            dsimp only [opkRes?] at hOpk
            injection hOpk with hT; injection hT with _ hT2; injection hT2 with _ hFn; subst hFn
            refine ⟨fun ut hst res? roC ca cb roC' irc mkc =>
                finishAuthM5RecvNoOPK_withRoot false P k j l pk.2 pb.2 ut msg hst res? roC ca cb roC' irc mkc,
              fun ut hst ⟨res?, _, _, _, _⟩ => by
                unfold finishAuthM5RecvNoOPK; dsimp only; cases res? with
                | none => rfl | some r => rcases r with ⟨_, _, _, _⟩; dsimp only; cases findHonestPrincipal P hst.base.principals msg.hdr.ikAPk with | none => rfl | some _ => dsimp only; split <;> rfl,
              fun _ _ _ _ _ _ => rfl⟩
        have hOpkStep : ∀ c lazyB2 targetSrc sampRk,
            authM5B2RecvStep lazyB2 targetSrc sampRk P k j slot msg (withB2RootCache c bs) =
              if !(checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
                  msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
                  !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
                pure (.noneResp, withB2RootCache c bsBump)
              else match P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
              | none => pure (.noneResp, withB2RootCache c bsBump)
              | some ss =>
                let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
                  { k := k.val, j := j.val, pqspkPk := pb.2.pqspkPk, pqspkSk := pb.2.pqspkSk,
                    kemCt := msg.hdr.kemCt, kemSs := ss }
                let hstDecC := { (withB2RootCache c bs).tr.mst.hyb with
                  recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
                let bs0C : AuthM5B2TraceState S :=
                  { withB2RootCache c bs with tr := { (withB2RootCache c bs).tr with
                      mst := { (withB2RootCache c bs).tr.mst with hyb := hstDecC } } }
                let ut' := (checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
                  msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2
                evalAuthM5B2RecvSchedule lazyB2 targetSrc sampRk P bs0C k.val j.val pk.2 pb.2 opkPk?
                  (buildSecrets (P.x25519 pb.2.spkSk msg.hdr.ikAPk) (P.x25519 pk.2.secIKA0 msg.hdr.ekAPk)
                    (P.x25519 pb.2.spkSk msg.hdr.ekAPk) dh4? ss) msg >>= fun x =>
                let finR := finFn ut' hstDecC x.1
                pure (finR.1, { withB2RootCache c bs with
                  tr := { (withB2RootCache c bs).tr with mst := finR.2, respRecs := respRecs' },
                  recvCount := bs.recvCount + 1, nonB2RootKeys := x.2.1,
                  b2SrcRecs := x.2.2.1, b2RootHitAtRec := x.2.2.2 }) := by
          intro c lazyB2 targetSrc sampRk
          unfold authM5B2RecvStep; dsimp only [withB2RootCache]
          cases slot <;> (
            simp only [opkHdr?, isUsed] at h1 h2 h3 hP1 hP2
            simp only [h1, h2, h3, hP1, hP2, Bool.false_eq_true, ↓reduceIte]
            dsimp only [opkRes?] at hOpk
            first
            | (rw [hOpk]; dsimp only)
            | (injection hOpk with hT; injection hT with h1' hT2; injection hT2 with h2' h3'; subst h1' h2' h3')
            by_cases hC : (!(checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
                msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
                !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
            · simp only [hC, ↓reduceIte]; rfl
            · simp only [hC, Bool.false_eq_true, ↓reduceIte]
              cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt <;> rfl)
        by_cases h5 : (!(checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).1 ||
            !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk) = true
        · exact hEarly fun c lazyB2 targetSrc sampRk => by
            rw [hOpkStep c lazyB2 targetSrc sampRk]; simp only [h5, ↓reduceIte]
        cases hDec : P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
        | none =>
          exact hEarly fun c lazyB2 targetSrc sampRk => by
            rw [hOpkStep c lazyB2 targetSrc sampRk]; simp only [h5, hDec, Bool.false_eq_true, ↓reduceIte]
        | some ss =>
          let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
            { k := k.val, j := j.val, pqspkPk := pb.2.pqspkPk, pqspkSk := pb.2.pqspkSk,
              kemCt := msg.hdr.kemCt, kemSs := ss }
          let hstDec := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
          let bs0 : AuthM5B2TraceState S :=
            { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDec } } }
          let ut' := (checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2
          let kF : AuthM5B2RecvSchedRes S → AuthResponse × AuthM5B2TraceState S := fun x =>
            let finR := finFn ut' hstDec x.1
            (finR.1, { bs with
              tr := { bs.tr with mst := finR.2, respRecs := respRecs' },
              recvCount := bs.recvCount + 1, nonB2RootKeys := x.2.1,
              b2SrcRecs := x.2.2.1, b2RootHitAtRec := x.2.2.2 })
          refine Or.inr ⟨bs0, k.val, j.val, pk.2, pb.2, opkPk?,
            buildSecrets (P.x25519 pb.2.spkSk msg.hdr.ikAPk) (P.x25519 pk.2.secIKA0 msg.hdr.ekAPk)
              (P.x25519 pb.2.spkSk msg.hdr.ekAPk) dh4? ss,
            msg, kF, rfl, rfl, rfl, ?_, fun r => ⟨rfl, hFinProps.2.1 ut' hstDec r.1, rfl, rfl⟩,
            fun res? roC rrc irc mkc nb b2s b2h => by
              dsimp only [kF]; rw [hFinProps.1 ut' hstDec res? rrc bs.tr.mst.hyb.base.rootRoCache rrc roC irc mkc],
            fun res? roC ca cb irc mkc nb b2s b2h => by
              dsimp only [kF, withB2RootCache]
              rw [hFinProps.1 ut' hstDec res? ca bs.tr.mst.hyb.base.rootRoCache cb roC irc mkc]; exact ⟨rfl, rfl⟩,
            fun roC rrc irc mkc nb b2s b2h => by
              dsimp only [kF, withB2RootCache]
              exact Prod.ext (hFinProps.2.2 ut' hstDec roC rrc irc mkc)
                (by rw [hFinProps.1 ut' hstDec none rrc bs.tr.mst.hyb.base.rootRoCache bs.tr.mst.hyb.base.rootRoCache roC irc mkc])⟩
          intro c lazyB2 targetSrc sampRk
          dsimp only; rw [hOpkStep c lazyB2 targetSrc sampRk]; simp only [h5, hDec, Bool.false_eq_true, ↓reduceIte]
          refine bind_congr fun ⟨⟨res?, roC, rrc, irc, mkc⟩, nb, b2s, b2h⟩ => ?_
          dsimp only [kF, withB2RootCache]
          rw [hFinProps.1 ut' hstDec res? rrc c rrc roC irc mkc,
            ← hFinProps.1 ut' hstDec res? rrc bs.tr.mst.hyb.base.rootRoCache rrc roC irc mkc]

theorem authM5B2StepCore_recv_cases {S : Setup} (P : Primitives)
    (q : AuthQuery S) (hq : isAuthRecvQuery (S := S) (.inr q)) (bs : AuthM5B2TraceState S) :
    B2RecvStepCases P (fun lazyB2 targetSrc sampRk =>
      authM5B2StepCore lazyB2 targetSrc sampRk S P q) bs := by
  cases q with
  | recvOPK k j o msg => exact authM5B2RecvStep_cases P k j (.inl o) msg bs
  | recvNoOPK k j l msg => exact authM5B2RecvStep_cases P k j (.inr l) msg bs
  | _ => exact hq.elim

/-- Shared field-preservation lemma for `authM5B2SendStep` (reused in `BadRootRecvC`/`Mon`). -/
theorem authM5B2SendStep_pres_fields {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bs : AuthM5B2TraceState S) {x : AuthResponse × AuthM5B2TraceState S}
    (hx : x ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs)) :
    x.2.tr.mst.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
    x.2.recvCount = bs.recvCount ∧
    x.2.b2SrcHitLatched = bs.b2SrcHitLatched ∧
    x.2.b2SrcRecs = bs.b2SrcRecs ∧
    x.2.tr.mst.idealRootCache = bs.tr.mst.idealRootCache := by
  have hRefl : bs.tr.mst.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
      bs.recvCount = bs.recvCount ∧ bs.b2SrcHitLatched = bs.b2SrcHitLatched ∧
      bs.b2SrcRecs = bs.b2SrcRecs ∧ bs.tr.mst.idealRootCache = bs.tr.mst.idealRootCache :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hIte : ∀ {c : Bool} {a b : ProbComp (AuthResponse × AuthM5B2TraceState S)},
      x ∈ support (if c then a else b) →
      (c = true ∧ x ∈ support a) ∨ (c = false ∧ x ∈ support b) := fun {c} _ => by cases c <;> simp_all
  have hEarlyIf : ∀ {c : Bool} {m : ProbComp (AuthResponse × AuthM5B2TraceState S)},
      x ∈ support (if c then pure (.noneResp, bs) else m) →
      (x.2.tr.mst.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
       x.2.recvCount = bs.recvCount ∧ x.2.b2SrcHitLatched = bs.b2SrcHitLatched ∧
       x.2.b2SrcRecs = bs.b2SrcRecs ∧ x.2.tr.mst.idealRootCache = bs.tr.mst.idealRootCache) ∨
      x ∈ support m := fun h => by
    rcases hIte h with ⟨_, h⟩ | ⟨_, h⟩
    · rw [mem_support_pure_iff] at h; rw [h]; exact Or.inl hRefl
    · exact Or.inr h
  unfold authM5B2SendStep at hx; dsimp only at hx
  rcases hEarlyIf hx with h | hx; · exact h
  rcases hEarlyIf hx with h | hx; · exact h
  cases hF : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rw [hF, mem_support_pure_iff] at hx; rw [hx]; exact hRefl
  | some pu =>
    rw [hF] at hx; dsimp only at hx
    rcases hEarlyIf hx with h | hx; · exact h
    rcases hEarlyIf hx with h | hx; · exact h
    simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, _, _, _, _, _, _, hx⟩
    rcases hEarlyIf hx with h | hx; · exact h
    cases hE : P.kemEncaps bundle.pqspkB _ with
    | none => rw [hE, mem_support_pure_iff] at hx; rw [hx]; exact hRefl
    | some sc =>
      rw [hE] at hx; dsimp only at hx
      rcases hIte hx with ⟨hId, hx⟩ | ⟨hId, hx⟩
      · simp only [hId, ↓reduceIte, pure_bind, MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨dk, _, _, _, _, _, _, _, _, _, hx⟩
        cases hS : P.spqrInitSend dk.pqrKey _ with
        | none => rw [hS, mem_support_pure_iff] at hx; rw [hx]; exact hRefl
        | some _ =>
          rw [hS] at hx; dsimp only at hx
          simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
          rcases hx with ⟨_, _, rfl⟩; unfold finishAuthM5Send
          cases findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB <;> cases bundle.opkB? <;> exact hRefl
      · simp only [hId, Bool.false_eq_true, ↓reduceIte, pure_bind, MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨⟨dk, _⟩, _, _, _, hx⟩
        cases hS : P.spqrInitSend dk.pqrKey _ with
        | none => rw [hS, mem_support_pure_iff] at hx; rw [hx]; exact hRefl
        | some _ =>
          rw [hS] at hx; dsimp only at hx; rw [mem_support_pure_iff] at hx; rw [hx]; unfold finishAuthM5Send
          cases findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB <;> cases bundle.opkB? <;> exact hRefl

/-! ## Section 1: Projection from `runAuthM5B2Trace` to `runAuthM5G4Trace` -/

private theorem map_tr_authM5B2SendStep (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bs : AuthM5B2TraceState S) :
    Prod.map id AuthM5B2TraceState.tr <$> authM5B2SendStep S P sid u bundle m0 m1 bs =
      authM5G4TraceSendStep S P sid u bundle m0 m1 bs.tr := by
  have hIf : ∀ {α β : Type} (f : α → β) (c : Bool) (x1 y1 : α) (x2 y2 : β),
      (c = true → f x1 = x2) → (c = false → f y1 = y2) →
      f (if c then x1 else y1) = if c then x2 else y2 := by
    intro _ _ f c _ _ _ _ hT hF; cases c <;> [exact hF rfl; exact hT rfl]
  unfold authM5B2SendStep authM5G4TraceSendStep; dsimp only
  refine hIf _ _ _ _ _ _ (fun _ => rfl) fun _ => hIf _ _ _ _ _ _ (fun _ => rfl) fun _ => ?_
  cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rfl
  | some _ =>
    dsimp only
    cases findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB <;> (
      dsimp only [Option.elim]
      refine hIf _ _ _ _ _ _ (fun _ => rfl) fun _ => hIf _ _ _ _ _ _ (fun _ => rfl) fun _ => ?_
      simp only [map_bind]
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
        hIf _ _ _ _ _ _ (fun _ => rfl) fun _ => ?_
      cases P.kemEncaps bundle.pqspkB _ with
      | none => rfl
      | some _ =>
        dsimp only
        refine hIf _ _ _ _ _ _ (fun hId => ?_) (fun hId => ?_)
        · simp only [hId, ↓reduceIte, map_bind, pure_bind]
          refine bind_congr fun dk => bind_congr fun _ => bind_congr fun _ =>
            bind_congr fun _ => bind_congr fun _ => ?_
          cases P.spqrInitSend dk.pqrKey _ with
          | none => rfl
          | some _ => dsimp only; simp only [map_bind]; exact bind_congr fun _ => rfl
        · simp only [hId, Bool.false_eq_true, ↓reduceIte, map_bind, pure_bind]
          refine bind_congr fun dkp => bind_congr fun _ => ?_
          cases P.spqrInitSend dkp.1.pqrKey _ <;> rfl)

private theorem map_fst_evalAuthM5B2RecvSchedule_real {S : Setup} (P : Primitives)
    (bs : AuthM5B2TraceState S) (kVal jVal : ℕ) (kEntry : PrincipalEntry)
    (bEntry : SpkBundleEntry) (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    Prod.fst <$> evalAuthM5B2RecvSchedule false none sampleBytes32 P bs kVal jVal kEntry bEntry
        opkPk? secrets msg =
      evalAuthM5RecvSchedule .g4_fn P bs.tr.mst kEntry bEntry opkPk? secrets msg := by
  unfold evalAuthM5B2RecvSchedule evalAuthM5RecvSchedule
  dsimp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
    AuthM5Stage.forcedNone]
  cases bs.tr.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    dsimp only
    cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
    · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, map_pure]; exact bind_congr fun _ => by simp
    · simp only [↓reduceIte, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => simp
      | some _ => dsimp only; split <;> simp
  | none =>
    dsimp only
    have hNonB2 :
        Prod.fst <$> evalAuthM5B2RecvNonB2 P bs kEntry bEntry secrets msg =
        (evalHkdfOrRo true P bs.tr.mst.hyb.base.roCache secrets >>= fun x =>
          evalRootKdfOrRo true P bs.tr.mst.hyb.base.rootRoCache x.1.rootKey
              (P.x25519 bEntry.spkSk msg.ephAPk) >>= fun y =>
            match P.spqrInitRecv x.1.pqrKey msg.pqRatchetMsg with
            | none => pure (none, x.2, y.2, bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache)
            | some (_, spqrSalt?) =>
              match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed y.1.2) spqrSalt?)
                  (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
              | none => pure (none, x.2, y.2, bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache)
              | some pt => pure (some (x.1, y.1.1, P.chainKdfNext y.1.2, pt), x.2, y.2,
                  bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache)) := by
      unfold evalAuthM5B2RecvNonB2; simp only [map_bind]
      refine bind_congr fun dkp => bind_congr fun rkp => ?_
      cases P.spqrInitRecv dkp.1.pqrKey msg.pqRatchetMsg with
      | none => simp
      | some sp =>
        dsimp only
        cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed rkp.1.2) sp.2)
            (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt <;> simp
    cases findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
    | none => simp only [Option.bind_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hNonB2
    | some spH =>
      rcases spH with ⟨sIdx, sEntry⟩; dsimp only [Option.bind_some]
      by_cases hC : sEntry.corrupted = true
      · simp only [hC, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact hNonB2
      · have hCF : sEntry.corrupted = false := Bool.eq_false_iff.mpr hC
        simp only [hCF, Bool.not_false, Bool.true_and, ↓reduceIte,
          Bool.false_eq_true, pure_bind, evalHkdfOrRo, Bool.not_true]
        cases bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
        | some _ => simp only [pure_bind, map_bind]; exact bind_congr fun _ => by simp
        | none =>
          simp only [Option.none_beq_some, Bool.false_eq_true, ↓reduceIte, bind_assoc,
            pure_bind, map_bind]
          exact bind_congr fun _ => bind_congr fun _ => by simp

private theorem map_tr_authM5B2StepCore_real (S : Setup) (P : Primitives) (q : AuthQuery S)
    (bs : AuthM5B2TraceState S) :
    Prod.map id AuthM5B2TraceState.tr <$> authM5B2StepCore false none sampleBytes32 S P q bs =
      authM5G4TraceStep S P q bs.tr := by
  cases q with
  | sendOPK u i bundle m0 m1 =>
    unfold authM5B2StepCore authM5G4TraceStep; dsimp only
    split; · simp [Prod.map]
    exact map_tr_authM5B2SendStep S P (.sendOPK u i) u bundle m0 m1 bs
  | sendNoOPK u i bundle m0 m1 =>
    unfold authM5B2StepCore authM5G4TraceStep; dsimp only
    split; · simp [Prod.map]
    exact map_tr_authM5B2SendStep S P (.sendNoOPK u i) u bundle m0 m1 bs
  | recvOPK k j o msg =>
    unfold authM5B2StepCore authM5B2RecvStep authM5G4TraceStep authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split; · simp [Prod.map]
    split; · simp [Prod.map]
    split; · simp [Prod.map]
    cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp [Prod.map]
    | some pk =>
      cases bs.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp [Prod.map]
      | some pb =>
        cases bs.tr.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => simp [Prod.map]
        | some po =>
          dsimp only
          by_cases hC : po.2.consumed = true
          · simp [hC, Prod.map]
          · simp only [hC, Bool.false_eq_true, ↓reduceIte]
            split; · simp [Prod.map]
            cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
            | none => simp [Prod.map]
            | some ss =>
              dsimp only; simp only [bind_assoc, pure_bind]
              rw [map_bind, ← map_fst_evalAuthM5B2RecvSchedule_real P
                { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with
                  recvKemRecs := _ :: bs.tr.mst.hyb.recvKemRecs } } } }
                k.val j.val pk.2 pb.2 (some po.2.opkPk) _ msg, bind_map_left]
              simp only [map_pure]; exact bind_congr fun _ => rfl
  | recvNoOPK k j l msg =>
    unfold authM5B2StepCore authM5B2RecvStep authM5G4TraceStep authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split; · simp [Prod.map]
    split; · simp [Prod.map]
    split; · simp [Prod.map]
    cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
    | none => simp [Prod.map]
    | some pk =>
      cases bs.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
      | none => simp [Prod.map]
      | some pb =>
        dsimp only; split; · simp [Prod.map]
        cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with
        | none => simp [Prod.map]
        | some ss =>
          dsimp only; simp only [bind_assoc, pure_bind]
          rw [map_bind, ← map_fst_evalAuthM5B2RecvSchedule_real P
            { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with
              recvKemRecs := _ :: bs.tr.mst.hyb.recvKemRecs } } } }
            k.val j.val pk.2 pb.2 none _ msg, bind_map_left]
          simp only [map_pure]; exact bind_congr fun _ => rfl
  | corruptIK _ | roQuery _ | roRootQuery _ _ | initPrin _ | genSPK _ _ | genOPK _ _ _
    | registerKey _ | revealDhSecrets =>
    unfold authM5B2StepCore authM5G4TraceStep; simp only [map_bind]
    exact bind_congr fun _ => by simp [Prod.map]

private theorem simulateQ_map_tr_b2_real (S : Setup) (P : Primitives) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (bs : AuthM5B2TraceState S),
      Prod.map id AuthM5B2TraceState.tr <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5B2TraceState S) ProbComp) +
          pqxdhAuthM5B2ImplCore false none sampleBytes32 S P) oa).run bs =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthM5G4TraceState S) ProbComp) +
          pqxdhAuthM5G4TraceImpl S P) oa).run bs.tr := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro bs; simp [Prod.map]
  | query_bind t mx ih =>
    intro bs; rcases t with uq | gq
    · simp only [simulateQ_run_query_inl, map_bind]; exact bind_congr fun u => ih u bs
    · simp only [simulateQ_run_query_inr, map_bind]
      change (authM5B2StepCore false none sampleBytes32 S P gq bs >>= fun p =>
          Prod.map id AuthM5B2TraceState.tr <$> _) =
        (authM5G4TraceStep S P gq bs.tr >>= _)
      rw [← map_tr_authM5B2StepCore_real S P gq bs, bind_map_left]
      exact bind_congr fun p => ih p.1 p.2

theorem map_tr_runAuthM5B2Trace (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    (fun x => (x.1, x.2.1, x.2.2.tr)) <$> runAuthM5B2Trace S P A =
      runAuthM5G4Trace S P A := by
  unfold runAuthM5B2Trace runAuthM5B2TraceCore runAuthM5G4Trace; dsimp only
  rw [map_bind]; refine bind_congr fun secb => ?_
  rw [map_bind]
  have hSim := simulateQ_map_tr_b2_real S P A.run (AuthM5B2TraceState.empty S secb)
  change _ = ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (AuthM5G4TraceState S) ProbComp) +
    pqxdhAuthM5G4TraceImpl S P) A.run).run (AuthM5B2TraceState.empty S secb).tr >>=
    fun p => pure (secb, p.1, p.2))
  rw [← hSim, bind_map_left]; exact bind_congr fun _ => by simp [Prod.map]

/-! ## Section 2: Exact Lazy RO Discard Elimination (Stop-on-Hit) -/

private theorem rootCacheEq_cons_same {k v : Bytes × Bytes} {c1 c2 : RootCacheEntries}
    (hEq : RootCacheEq c1 c2) : RootCacheEq ((k, v) :: c1) ((k, v) :: c2) := by
  intro x; simp only [List.find?_cons]; cases (k == x) <;> [exact hEq x; rfl]

private theorem rootCacheEq_cons_swap {k1 k2 v1 v2 : Bytes × Bytes} {c1 c2 : RootCacheEntries}
    (hNe : k1 ≠ k2) (hEq : RootCacheEq c1 ((k2, v2) :: c2)) :
    RootCacheEq ((k1, v1) :: c1) ((k2, v2) :: (k1, v1) :: c2) := by
  intro x; simp only [List.find?_cons]
  cases h1 : (k1 == x)
  · cases h2 : (k2 == x) <;> (have hx := hEq x; simp only [List.find?_cons, h2] at hx; exact hx)
  · have h2 : (k2 == x) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hNe ((beq_iff_eq.mp h1).trans h.symm))
    simp only [h2]

private def DeferOrEqRel (kStar : Bytes × Bytes)
    (f : Bytes × Bytes → RootCacheEntries) (c2 : RootCacheEntries) : Prop :=
  ((∀ v, f v = (kStar, v) :: c2) ∧ c2.find? (fun p => p.1 == kStar) = none) ∨
  (∃ c1, (∀ v, f v = c1) ∧ RootCacheEq c1 c2)

private theorem deferOrEqRel_rootKdf (P : Primitives) (kStar : Bytes × Bytes)
    {β : Type} [MeasurableSpace β] (rk dh : Bytes)
    (f : Bytes × Bytes → RootCacheEntries) (c2 : RootCacheEntries) (hR : DeferOrEqRel kStar f c2)
    (kR : (Bytes × Bytes) × RootCacheEntries → ProbComp β)
    (hCont : ∀ out g c2', DeferOrEqRel kStar g c2' →
      𝒟[sampleRootPairM5 >>= fun v => kR (out, g v)] = 𝒟[kR (out, c2')]) :
    𝒟[sampleRootPairM5 >>= fun v => evalRootKdfOrRo true P (f v) rk dh >>= kR] =
      𝒟[evalRootKdfOrRo true P c2 rk dh >>= kR] := by
  have hEqK : ∀ out ca cb, RootCacheEq ca cb → 𝒟[kR (out, ca)] = 𝒟[kR (out, cb)] := by
    intro out ca cb hEq
    have h0 := hCont out (fun _ => ca) cb (Or.inr ⟨ca, fun _ => rfl, hEq⟩)
    rw [OracleComp.evalDist_bind_const] at h0; exact h0
  rcases hR with ⟨hf, hNone⟩ | ⟨c1, hf, hEq⟩
  · simp only [hf]
    unfold evalRootKdfOrRo
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
    by_cases hHit : kStar = (rk, dh)
    · subst hHit; simp only [beq_self_eq_true, hNone, pure_bind, bind_assoc, sampleRootPairM5]
    · simp only [beq_eq_false_iff_ne.mpr hHit]
      cases hF : c2.find? (fun p => p.1 == (rk, dh)) with
      | some p =>
        simp only [pure_bind]
        exact hCont p.2 (fun v => (kStar, v) :: c2) c2 (Or.inl ⟨fun _ => rfl, hNone⟩)
      | none =>
        simp only [bind_assoc, pure_bind]
        have hLhs :
            (sampleRootPairM5 >>= fun vStar => sampleBytes32 >>= fun r => sampleBytes32 >>= fun c =>
              kR ((r, c), ((rk, dh), (r, c)) :: (kStar, vStar) :: c2)) =
            (sampleRootPairM5 >>= fun vStar => sampleRootPairM5 >>= fun vNew =>
              kR (vNew, ((rk, dh), vNew) :: (kStar, vStar) :: c2)) := by
          unfold sampleRootPairM5; simp only [bind_assoc, pure_bind]
        have hRhs :
            (sampleBytes32 >>= fun r => sampleBytes32 >>= fun c => kR ((r, c), ((rk, dh), (r, c)) :: c2)) =
            (sampleRootPairM5 >>= fun vNew => kR (vNew, ((rk, dh), vNew) :: c2)) := by
          unfold sampleRootPairM5; simp only [bind_assoc, pure_bind]
        rw [hLhs, hRhs, OracleComp.evalDist_bind_bind_swap sampleRootPairM5 sampleRootPairM5]
        refine OracleComp.evalDist_bind_congr_of_support sampleRootPairM5 _ _ fun vNew _ => ?_
        have hNone' : (((rk, dh), vNew) :: c2).find? (fun p => p.1 == kStar) = none := by
          rw [List.find?_cons]; simp [beq_eq_false_iff_ne.mpr (Ne.symm hHit), hNone]
        refine (OracleComp.evalDist_bind_congr_of_support sampleRootPairM5 _ _ fun vStar _ =>
          hEqK vNew _ _ (rootCacheEq_cons_swap (Ne.symm hHit) (fun _ => rfl))).trans
          (hCont vNew (fun v => (kStar, v) :: ((rk, dh), vNew) :: c2) _ (Or.inl ⟨fun _ => rfl, hNone'⟩))
  · simp only [hf]; rw [OracleComp.evalDist_bind_const]
    unfold evalRootKdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hEq (rk, dh)]
    cases c2.find? (fun p => p.1 == (rk, dh)) with
    | some p => simp only [pure_bind]; exact hEqK p.2 c1 c2 hEq
    | none =>
      simp only [bind_assoc, pure_bind]
      refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun r _ =>
        OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun c _ =>
          hEqK (r, c) _ _ (rootCacheEq_cons_same hEq)

private abbrev RootCacheRelHyp (P : Primitives) (β : Type) [MeasurableSpace β]
    {γ : Type} (mu : ProbComp γ) (R : (γ → RootCacheEntries) → RootCacheEntries → Prop) : Prop :=
  ∀ rk dh f c2, R f c2 →
    ∀ (kR : (Bytes × Bytes) × RootCacheEntries → ProbComp β),
    (∀ out g c2', R g c2' → 𝒟[mu >>= fun v => kR (out, g v)] = 𝒟[kR (out, c2')]) →
    𝒟[mu >>= fun v => evalRootKdfOrRo true P (f v) rk dh >>= kR] =
      𝒟[evalRootKdfOrRo true P c2 rk dh >>= kR]

private abbrev runB2Stop {S : Setup} {α : Type} (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (P : Primitives)
    (oa : OracleComp (unifSpec + authSpec S) α) (bs : AuthM5B2TraceState S) :
    ProbComp (α × AuthM5B2TraceState S) :=
  (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (AuthM5B2TraceState S) ProbComp) +
    pqxdhAuthM5B2ImplStop lazyB2 targetSrc sampRk S P) oa).run bs

private theorem finishAuthM5Send_withRoot {S : Setup} (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry)
    (peerPrincipal? : Option (Nat × PrincipalEntry)) (isFreshPeer isIdealSend : Bool)
    (bundle : PreKeyBundleInput) (m0 m1 ekASk ekAPk ss kemCt ephASk ephAPk : Bytes)
    (spkHon opkHon pqspkHon : Bool) (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes)
    (mk : MessageKeys) (ad aeadCt msgPlain : Bytes) (roCache' : List (Bytes × DRKey))
    (ca cInA cb cInB : RootCacheEntries) (mst : AuthM5State S) :
    let mA := { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := cInA } } }
    let mB := { mst with hyb := { mst.hyb with base := { mst.hyb.base with rootRoCache := cInB } } }
    let resA := finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
      ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain roCache' ca mA
    let resB := finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
      ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon drKey rk1 ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain roCache' cb mB
    resA = (resB.1, { resB.2 with hyb := { resB.2.hyb with base := { resB.2.hyb.base with rootRoCache := ca } } }) ∧
    resA.2.hyb.base.rootRoCache = ca := by
  unfold finishAuthM5Send; cases peerPrincipal? <;> cases bundle.opkB? <;> exact ⟨rfl, rfl⟩

private theorem authM5B2SendStep_rootCacheRel {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    {γ β : Type} [MeasurableSpace β] (mu : ProbComp γ)
    (R : (γ → RootCacheEntries) → RootCacheEntries → Prop) (hRoot : RootCacheRelHyp P β mu R)
    (f : γ → RootCacheEntries) (c2 : RootCacheEntries) (hR : R f c2)
    (bs : AuthM5B2TraceState S) (k : AuthResponse × AuthM5B2TraceState S → ProbComp β)
    (hK : ∀ r (bs1 : γ → AuthM5B2TraceState S) (bs2 : AuthM5B2TraceState S) g c2',
      R g c2' → (∀ v, bs1 v = withB2RootCache (g v) bs2) →
      bs2.tr.mst.hyb.base.rootRoCache = c2' →
      𝒟[mu >>= fun v => k (r, bs1 v)] = 𝒟[k (r, bs2)]) :
    𝒟[mu >>= fun v => authM5B2SendStep S P sid u bundle m0 m1 (withB2RootCache (f v) bs) >>= k] =
      𝒟[authM5B2SendStep S P sid u bundle m0 m1 (withB2RootCache c2 bs) >>= k] := by
  have hEarly : 𝒟[mu >>= fun v => pure (.noneResp, withB2RootCache (f v) bs) >>= k] =
      𝒟[pure (.noneResp, withB2RootCache c2 bs) >>= k] := by
    simp only [pure_bind]; exact hK _ _ _ f c2 hR (fun _ => rfl) rfl
  have hIfE : ∀ (c : Bool) (t1 : γ → ProbComp (AuthResponse × AuthM5B2TraceState S))
      (t2 : ProbComp (AuthResponse × AuthM5B2TraceState S)),
      (c = false → 𝒟[mu >>= fun v => t1 v >>= k] = 𝒟[t2 >>= k]) →
      𝒟[mu >>= fun v => (if c then pure (.noneResp, withB2RootCache (f v) bs) else t1 v) >>= k] =
        𝒟[(if c then pure (.noneResp, withB2RootCache c2 bs) else t2) >>= k] := by
    intro c _ _ hF; cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hF rfl
    · simp only [↓reduceIte]; exact hEarly
  unfold authM5B2SendStep; dsimp only [withB2RootCache]
  refine hIfE _ _ _ fun _ => hIfE _ _ _ fun _ => ?_
  cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact hEarly
  | some pu =>
    dsimp only
    refine hIfE _ _ _ fun _ => hIfE _ _ _ fun _ => ?_
    simp only [bind_assoc]
    refine evalDist_swap_congr mu sampleScalar32 _ _ fun _ _ =>
      evalDist_swap_congr mu sampleCoins32 _ _ fun _ _ =>
      evalDist_swap_congr mu sampleScalar32 _ _ fun _ _ =>
      evalDist_swap_congr mu sampleCoins32 _ _ fun _ _ => hIfE _ _ _ fun _ => ?_
    cases P.kemEncaps bundle.pqspkB _ with
    | none => exact hEarly
    | some _ =>
      dsimp only
      let isFresh : Bool := (findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).elim false (fun p => !p.2.corrupted)
      by_cases hId : (isFresh || ((findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).isSome &&
        checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles bundle &&
        (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
          bs.tr.mst.hyb.base.opkEntries bundle).2.2)) = true
      · simp only [isFresh] at hId; simp only [hId, ↓reduceIte, bind_assoc, pure_bind]
        refine evalDist_swap_congr mu sampleDRKey96 _ _ fun dk _ =>
          evalDist_swap_congr mu sampleBytes32 _ _ fun _ _ =>
          evalDist_swap_congr mu sampleBytes32 _ _ fun _ _ =>
          evalDist_swap_congr mu sampleBytes32 _ _ fun _ _ =>
          evalDist_swap_congr mu sampleBytes32 _ _ fun _ _ => ?_
        cases P.spqrInitSend dk.pqrKey _ with
        | none => exact hEarly
        | some _ =>
          dsimp only; simp only [bind_assoc]
          refine evalDist_swap_congr mu sampleMessageKeys80 _ _ fun _ _ => ?_
          simp only [pure_bind]
          refine (OracleComp.evalDist_bind_congr_of_support mu _ _ fun v _ => ?_).trans
            (hK _ _ _ f c2 hR (fun _ => rfl) (finishAuthM5Send_withRoot P sid pu.2 _ _ _ bundle m0 m1
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c2 c2 c2 c2 bs.tr.mst).2)
          rw [(finishAuthM5Send_withRoot P sid pu.2 _ _ _ bundle m0 m1
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (f v) (f v) c2 c2 bs.tr.mst).1]; rfl
      · simp only [isFresh] at hId; simp only [hId, Bool.false_eq_true, ↓reduceIte, bind_assoc]
        refine evalDist_swap_congr mu (evalHkdfOrRo true P _ _) _ _ fun dkp _ => ?_
        refine (OracleComp.evalDist_bind_congr_of_support mu _ _ fun v _ => ?_).trans
          (hRoot dkp.1.rootKey _ f c2 hR _ ?_)
        · refine OracleComp.evalDist_bind_congr_of_support (evalRootKdfOrRo true P _ _ _) _ _ fun rkp _ => ?_
          simp only [pure_bind]
          cases P.spqrInitSend dkp.1.pqrKey _ with
          | none => rfl
          | some _ =>
            dsimp only; simp only [pure_bind]
            rw [(finishAuthM5Send_withRoot P sid pu.2 _ _ _ bundle m0 m1
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rkp.2 (f v) rkp.2 c2 bs.tr.mst).1,
              ← (finishAuthM5Send_withRoot P sid pu.2 _ _ _ bundle m0 m1
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rkp.2 c2 rkp.2 c2 bs.tr.mst).1]
        · intro out g c2' hR'
          simp only [pure_bind]
          cases P.spqrInitSend dkp.1.pqrKey _ with
          | none => simp only [pure_bind]; exact hK _ _ _ g c2' hR' (fun _ => rfl) rfl
          | some _ =>
            dsimp only; simp only [pure_bind]
            refine (OracleComp.evalDist_bind_congr_of_support mu _ _ fun v _ => ?_).trans
              (hK _ _ _ g c2' hR' (fun _ => rfl) (finishAuthM5Send_withRoot P sid pu.2 _ _ _ bundle m0 m1
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c2' c2 c2' c2 bs.tr.mst).2)
            rw [(finishAuthM5Send_withRoot P sid pu.2 _ _ _ bundle m0 m1
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (g v) c2 c2' c2 bs.tr.mst).1]; rfl

private theorem evalAuthM5B2RecvSchedule_lazy_rootCacheRel {S : Setup} (P : Primitives)
    (targetSrc : Option ℕ) (sampRk : ProbComp Bytes)
    {γ β : Type} [MeasurableSpace β] (mu : ProbComp γ)
    (R : (γ → RootCacheEntries) → RootCacheEntries → Prop) (hRoot : RootCacheRelHyp P β mu R)
    (f : γ → RootCacheEntries) (c2 : RootCacheEntries) (hR : R f c2)
    (bs0 : AuthM5B2TraceState S) (kVal jVal : ℕ) (kEntry : PrincipalEntry)
    (bEntry : SpkBundleEntry) (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (kR : AuthM5B2RecvSchedRes S → ProbComp β)
    (hKR : ∀ res? roC irc mkc nb b2s b2h g c2', R g c2' →
      𝒟[mu >>= fun v => kR ((res?, roC, g v, irc, mkc), nb, b2s, b2h)] =
        𝒟[kR ((res?, roC, c2', irc, mkc), nb, b2s, b2h)]) :
    𝒟[mu >>= fun v => evalAuthM5B2RecvSchedule true targetSrc sampRk P
        (withB2RootCache (f v) bs0) kVal jVal kEntry bEntry opkPk? secrets msg >>= kR] =
      𝒟[evalAuthM5B2RecvSchedule true targetSrc sampRk P
        (withB2RootCache c2 bs0) kVal jVal kEntry bEntry opkPk? secrets msg >>= kR] := by
  unfold evalAuthM5B2RecvSchedule; dsimp only [withB2RootCache]
  cases bs0.tr.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    dsimp only
    by_cases hEph : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) = true
    · simp only [hEph, ↓reduceIte, pure_bind]; exact hKR _ _ _ _ _ _ _ f c2 hR
    · simp only [hEph, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      refine evalDist_swap_congr mu (evalIdealRootCache _ _ _) _ _ fun _ _ => ?_
      simp only [pure_bind]; exact hKR _ _ _ _ _ _ _ f c2 hR
  | none =>
    dsimp only
    cases (findHonestPrincipal P bs0.tr.mst.hyb.base.principals msg.hdr.ikAPk).bind
        (fun (sIdx, sEntry) => if !sEntry.corrupted then some sIdx else none) with
    | some sIdx =>
      dsimp only
      cases bs0.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
      | some p =>
        simp only [pure_bind, ↓reduceIte, Bool.false_eq_true]
        exact hKR none bs0.tr.mst.hyb.base.roCache bs0.tr.mst.idealRootCache bs0.tr.mst.mkSaltCache
          bs0.nonB2RootKeys bs0.b2SrcRecs
          (if bs0.nonB2RootKeys.contains p.2.rootKey then bs0.recvCount :: bs0.b2RootHitAtRec else bs0.b2RootHitAtRec)
          f c2 hR
      | none =>
        by_cases hT : (targetSrc == some bs0.recvCount) = true
        · simp only [hT, ↓reduceIte, bind_assoc, pure_bind]
          exact evalDist_swap_congr mu sampRk _ _ fun rk _ =>
            evalDist_swap_congr mu sampleBytes32 _ _ fun ck _ =>
            evalDist_swap_congr mu sampleBytes32 _ _ fun pk _ =>
              hKR none ((secrets, { rootKey := rk, chainKey := ck, pqrKey := pk }) :: bs0.tr.mst.hyb.base.roCache)
                bs0.tr.mst.idealRootCache bs0.tr.mst.mkSaltCache bs0.nonB2RootKeys
                ({ srcSlot := bs0.recvCount, uIdx := sIdx, bKey := (kVal, jVal), secrets := secrets, rkStar := rk } :: bs0.b2SrcRecs)
                (if bs0.nonB2RootKeys.contains rk then bs0.recvCount :: bs0.b2RootHitAtRec else bs0.b2RootHitAtRec)
                f c2 hR
        · simp only [hT, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          exact evalDist_swap_congr mu sampleDRKey96 _ _ fun dk _ =>
            hKR none ((secrets, dk) :: bs0.tr.mst.hyb.base.roCache)
              bs0.tr.mst.idealRootCache bs0.tr.mst.mkSaltCache bs0.nonB2RootKeys
              ({ srcSlot := bs0.recvCount, uIdx := sIdx, bKey := (kVal, jVal), secrets := secrets, rkStar := dk.rootKey } :: bs0.b2SrcRecs)
              (if bs0.nonB2RootKeys.contains dk.rootKey then bs0.recvCount :: bs0.b2RootHitAtRec else bs0.b2RootHitAtRec)
              f c2 hR
    | none =>
      unfold evalAuthM5B2RecvNonB2; simp only [bind_assoc]
      refine evalDist_swap_congr mu (evalHkdfOrRo true P _ _) _ _ fun dkp _ =>
        hRoot dkp.1.rootKey _ f c2 hR _ fun _ g c2' hR' => by
          simp only [pure_bind]; exact hKR _ _ _ _ _ _ _ g c2' hR'

private theorem authM5B2StepCore_lazy_rootCacheRel {S : Setup} (P : Primitives)
    (targetSrc : Option ℕ) (sampRk : ProbComp Bytes) (q : AuthQuery S)
    {γ β : Type} [MeasurableSpace β] (mu : ProbComp γ)
    (R : (γ → RootCacheEntries) → RootCacheEntries → Prop) (hRoot : RootCacheRelHyp P β mu R)
    (f : γ → RootCacheEntries) (c2 : RootCacheEntries) (hR : R f c2)
    (bs : AuthM5B2TraceState S) (k : AuthResponse × AuthM5B2TraceState S → ProbComp β)
    (hK : ∀ r (bs1 : γ → AuthM5B2TraceState S) (bs2 : AuthM5B2TraceState S) g c2',
      R g c2' → (∀ v, bs1 v = withB2RootCache (g v) bs2) →
      bs2.tr.mst.hyb.base.rootRoCache = c2' →
      𝒟[mu >>= fun v => k (r, bs1 v)] = 𝒟[k (r, bs2)]) :
    𝒟[mu >>= fun v => authM5B2StepCore true targetSrc sampRk S P q (withB2RootCache (f v) bs) >>= k] =
      𝒟[authM5B2StepCore true targetSrc sampRk S P q (withB2RootCache c2 bs) >>= k] := by
  have hK0 : ∀ r (bs1 : γ → AuthM5B2TraceState S) (bs2 : AuthM5B2TraceState S),
      (∀ v, bs1 v = withB2RootCache (f v) bs2) → bs2.tr.mst.hyb.base.rootRoCache = c2 →
      𝒟[mu >>= fun v => k (r, bs1 v)] = 𝒟[k (r, bs2)] :=
    fun r bs1 bs2 h1 h2 => hK r bs1 bs2 f c2 hR h1 h2
  by_cases hRecv : isAuthRecvQuery (S := S) (.inr q)
  · rcases authM5B2StepCore_recv_cases P q hRecv bs with
      ⟨_, _, _, _, _, _, hEarly⟩ |
      ⟨bs0, kVal, jVal, kEntry, bEntry, opkPk?, secrets, msg, kF, _, _, _, hStep, _, hRC, hWith, _⟩
    · simp only [hEarly, pure_bind]; exact hK0 _ _ _ (fun _ => rfl) rfl
    · simp only [hStep, bind_assoc, pure_bind]
      refine evalAuthM5B2RecvSchedule_lazy_rootCacheRel P targetSrc sampRk mu R hRoot f c2 hR bs0
        kVal jVal kEntry bEntry opkPk? secrets msg _ fun res? roC irc mkc nb b2s b2h g c2' hR' => ?_
      have h12 : ∀ v, kF ((res?, roC, g v, irc, mkc), nb, b2s, b2h) =
          ((kF ((res?, roC, c2', irc, mkc), nb, b2s, b2h)).1,
           withB2RootCache (g v) (kF ((res?, roC, c2', irc, mkc), nb, b2s, b2h)).2) :=
        fun v => Prod.ext (hWith res? roC (g v) c2' irc mkc nb b2s b2h).1
          (hWith res? roC (g v) c2' irc mkc nb b2s b2h).2
      simp only [h12]
      exact hK _ _ _ g c2' hR' (fun _ => rfl) (hRC res? roC c2' irc mkc nb b2s b2h)
  · cases q with
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact (hRecv trivial).elim
    | sendOPK u i bundle m0 m1 =>
      unfold authM5B2StepCore; dsimp only [withB2RootCache]
      by_cases hOpt : bundle.opkB?.isNone = true
      · simp only [hOpt, ↓reduceIte, pure_bind]; exact hK0 _ _ _ (fun _ => rfl) rfl
      · simp only [hOpt, Bool.false_eq_true, ↓reduceIte]
        exact authM5B2SendStep_rootCacheRel P (.sendOPK u i) u bundle m0 m1 mu R hRoot f c2 hR bs k hK
    | sendNoOPK u i bundle m0 m1 =>
      unfold authM5B2StepCore; dsimp only [withB2RootCache]
      by_cases hOpt : bundle.opkB?.isSome = true
      · simp only [hOpt, ↓reduceIte, pure_bind]; exact hK0 _ _ _ (fun _ => rfl) rfl
      · simp only [hOpt, Bool.false_eq_true, ↓reduceIte]
        exact authM5B2SendStep_rootCacheRel P (.sendNoOPK u i) u bundle m0 m1 mu R hRoot f c2 hR bs k hK
    | roRootQuery rk dh =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, withB2RootCache,
        StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, pure_bind, bind_assoc]
      exact hRoot rk dh f c2 hR _ fun out g c2' hR' =>
        hK (.rootKdfResp out.1 out.2) _ _ g c2' hR' (fun _ => rfl) rfl
    | corruptIK u =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, withB2RootCache,
        StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) <;>
        (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; exact hK0 _ _ _ (fun _ => rfl) rfl)
    | initPrin u =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, withB2RootCache,
        StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      by_cases h1 : (bs.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact hK0 _ _ _ (fun _ => rfl) rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
        exact evalDist_swap_congr mu sampleScalar32 _ _ fun _ _ => hK0 _ _ _ (fun _ => rfl) rfl
    | genSPK u j =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, withB2RootCache,
        StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      by_cases h1 : (bs.tr.mst.hyb.base.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact hK0 _ _ _ (fun _ => rfl) rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp only [StateT.run_pure, pure_bind]; exact hK0 _ _ _ (fun _ => rfl) rfl
        | some _ =>
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, pure_bind, bind_assoc]
          exact evalDist_swap_congr mu sampleScalar32 _ _ fun _ _ =>
            evalDist_swap_congr mu sampleRandom64 _ _ fun _ _ =>
            evalDist_swap_congr mu (sampleKemKeyGen P) _ _ fun _ _ =>
            evalDist_swap_congr mu sampleRandom64 _ _ fun _ _ => hK0 _ _ _ (fun _ => rfl) rfl
    | genOPK u j o =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, withB2RootCache,
        StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      by_cases h1 : (bs.tr.mst.hyb.base.opkEntries.any (fun (idx, _) => idx == (u.val, j.val, o.val))) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind]; exact hK0 _ _ _ (fun _ => rfl) rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc]
        exact evalDist_swap_congr mu sampleScalar32 _ _ fun _ _ => hK0 _ _ _ (fun _ => rfl) rfl
    | registerKey sk =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, withB2RootCache,
        StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      cases registerAdvKey P bs.tr.mst.hyb.base.advKeys sk <;>
        (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]; exact hK0 _ _ _ (fun _ => rfl) rfl)
    | roQuery secrets =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true, withB2RootCache,
        StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, pure_bind, bind_assoc]
      exact evalDist_swap_congr mu (evalHkdfOrRo true P _ _) _ _ fun _ _ => hK0 _ _ _ (fun _ => rfl) rfl
    | revealDhSecrets =>
      unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, withB2RootCache,
        StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
      exact hK0 _ _ _ (fun _ => rfl) rfl

private theorem evalDist_simulateQ_b2_stop_rootCacheRel {S : Setup} (P : Primitives)
    (targetSrc : Option ℕ) (sampRk : ProbComp Bytes)
    {γ β : Type} [MeasurableSpace β] (mu : ProbComp γ)
    (R : (γ → RootCacheEntries) → RootCacheEntries → Prop) (hRoot : RootCacheRelHyp P β mu R) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (bs : AuthM5B2TraceState S) (f : γ → RootCacheEntries) (c2 : RootCacheEntries)
      (_hR : R f c2) (fin : α × AuthM5B2TraceState S → ProbComp β)
      (_hFin : ∀ a bs0 ca cb, fin (a, withB2RootCache ca bs0) = fin (a, withB2RootCache cb bs0)),
      𝒟[mu >>= fun v => runB2Stop true targetSrc sampRk P oa (withB2RootCache (f v) bs) >>= fin] =
      𝒟[runB2Stop true targetSrc sampRk P oa (withB2RootCache c2 bs) >>= fin] := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro bs f c2 _ fin hFin; simp only [runB2Stop, simulateQ_pure, StateT.run_pure, pure_bind]
    exact (OracleComp.evalDist_bind_congr_of_support mu _ _ fun v _ => by rw [hFin a bs (f v) c2]).trans
      (OracleComp.evalDist_bind_const mu _)
  | query_bind t mx ih =>
    intro bs f c2 hR fin hFin; rcases t with uq | gq
    · simp only [runB2Stop, simulateQ_run_query_inl, bind_assoc]
      exact evalDist_swap_congr mu _ _ _ fun u _ => ih u bs f c2 hR fin hFin
    · simp only [runB2Stop, simulateQ_run_query_inr, bind_assoc, pqxdhAuthM5B2ImplStop, StateT.run_mk,
        authM5B2StepStop]
      by_cases hStop : (!bs.b2RootHitAtRec.isEmpty) = true
      · have hS1 : ∀ v, (!(withB2RootCache (f v) bs).b2RootHitAtRec.isEmpty) = true := fun _ => hStop
        have hS2 : (!(withB2RootCache c2 bs).b2RootHitAtRec.isEmpty) = true := hStop
        simp only [hS1, hS2, ↓reduceIte, pure_bind]; exact ih .noneResp bs f c2 hR fin hFin
      · have hS1 : ∀ v, (!(withB2RootCache (f v) bs).b2RootHitAtRec.isEmpty) = false :=
          fun _ => Bool.eq_false_iff.mpr hStop
        have hS2 : (!(withB2RootCache c2 bs).b2RootHitAtRec.isEmpty) = false := Bool.eq_false_iff.mpr hStop
        simp only [hS1, hS2, Bool.false_eq_true, ↓reduceIte]
        refine authM5B2StepCore_lazy_rootCacheRel P targetSrc sampRk gq mu R hRoot f c2 hR bs _
          fun r bs1 bs2 g c2' hR' hAg hC2 => ?_
        have hL : (mu >>= fun v => runB2Stop true targetSrc sampRk P (mx r) (bs1 v) >>= fin) =
            (mu >>= fun v => runB2Stop true targetSrc sampRk P (mx r) (withB2RootCache (g v) bs2) >>= fin) :=
          bind_congr fun v => by rw [hAg v]
        have hRhs : withB2RootCache c2' bs2 = bs2 := by rw [← hC2]; rfl
        rw [hL, ← hRhs]; exact ih r bs2 g c2' hR' fin hFin

private theorem evalDist_simulateQ_b2_stop_real_eq_lazy {S : Setup} (P : Primitives) :
    ∀ {α β : Type} [MeasurableSpace β] (oa : OracleComp (unifSpec + authSpec S) α)
      (bs : AuthM5B2TraceState S) (fin : α × AuthM5B2TraceState S → ProbComp β)
      (_hFin : ∀ a bs0 ca cb, fin (a, withB2RootCache ca bs0) = fin (a, withB2RootCache cb bs0)),
      𝒟[runB2Stop false none sampleBytes32 P oa bs >>= fin] =
      𝒟[runB2Stop true none sampleBytes32 P oa bs >>= fin] := by
  intro α β _ oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _ _; simp only [runB2Stop, simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t mx ih =>
    intro bs fin hFin; rcases t with uq | gq
    · simp only [runB2Stop, simulateQ_run_query_inl, bind_assoc]
      exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun u _ => ih u bs fin hFin
    · simp only [runB2Stop, simulateQ_run_query_inr, bind_assoc, pqxdhAuthM5B2ImplStop, StateT.run_mk,
        authM5B2StepStop]
      by_cases hStop : (!bs.b2RootHitAtRec.isEmpty) = true
      · simp only [hStop, ↓reduceIte, pure_bind]; exact ih .noneResp bs fin hFin
      · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
        by_cases hR : isAuthRecvQuery (S := S) (.inr gq)
        · rcases authM5B2StepCore_recv_cases P gq hR bs with
            ⟨_, _, _, _, _, _, hEarly⟩ |
            ⟨bs0, kVal, jVal, kEntry, bEntry, opkPk?, secrets, msg, kF, _, _, hRC0, hStep, _, _, _, hB2F⟩
          · dsimp only at hEarly; rw [← withB2RootCache_self bs, hEarly, hEarly]; simp only [pure_bind]; exact ih _ _ fin hFin
          · dsimp only at hStep; rw [← withB2RootCache_self bs, hStep, hStep]
            have hBs0Self : withB2RootCache bs.tr.mst.hyb.base.rootRoCache bs0 = bs0 := by rw [← hRC0]; rfl
            rw [hBs0Self]; simp only [bind_assoc, pure_bind]
            unfold evalAuthM5B2RecvSchedule; dsimp only
            cases bs0.tr.mst.hyb.idealSessions.find?
                (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
            | some s =>
              dsimp only; split
              · simp only [pure_bind]; exact ih _ _ fin hFin
              · simp only [bind_assoc]
                exact OracleComp.evalDist_bind_congr_of_support (evalIdealRootCache _ _ _) _ _ fun _ _ => by
                  simp only [pure_bind]; exact ih _ _ fin hFin
            | none =>
              dsimp only
              cases (findHonestPrincipal P bs0.tr.mst.hyb.base.principals msg.hdr.ikAPk).bind
                  (fun (sIdx, sEntry) => if !sEntry.corrupted then some sIdx else none) with
              | some sIdx =>
                dsimp only
                have hStepDk : ∀ (dk : DRKey) (roC : List (Bytes × DRKey)) (wasMiss : Bool),
                    let srcRec : AuthM5B2SrcRec :=
                      { srcSlot := bs0.recvCount, uIdx := sIdx, bKey := (kVal, jVal),
                        secrets := secrets, rkStar := dk.rootKey }
                    let b2Src' := if wasMiss then srcRec :: bs0.b2SrcRecs else bs0.b2SrcRecs
                    let b2Hit' := if bs0.nonB2RootKeys.contains dk.rootKey then bs0.recvCount :: bs0.b2RootHitAtRec else bs0.b2RootHitAtRec
                    let mkR (rrc : RootCacheEntries) :=
                      ((none, roC, rrc, bs0.tr.mst.idealRootCache, bs0.tr.mst.mkSaltCache), bs0.nonB2RootKeys, b2Src', b2Hit')
                    𝒟[evalRootKdfOrRo true P bs0.tr.mst.hyb.base.rootRoCache dk.rootKey (P.x25519 bEntry.spkSk msg.ephAPk) >>=
                        fun p => runB2Stop false none sampleBytes32 P (mx (kF (mkR p.2)).1) (kF (mkR p.2)).2 >>= fin] =
                    𝒟[runB2Stop true none sampleBytes32 P (mx (kF (mkR bs0.tr.mst.hyb.base.rootRoCache)).1)
                        (kF (mkR bs0.tr.mst.hyb.base.rootRoCache)).2 >>= fin] := by
                  intro dk roC wasMiss srcRec b2Src' b2Hit' mkR
                  unfold evalRootKdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases hRF : bs0.tr.mst.hyb.base.rootRoCache.find?
                      (fun (inp, _) => inp == (dk.rootKey, P.x25519 bEntry.spkSk msg.ephAPk)) with
                  | some _ => simp only [pure_bind]; exact ih _ _ fin hFin
                  | none =>
                    simp only [bind_assoc, pure_bind]
                    have hIhStep :
                        𝒟[sampleBytes32 >>= fun r => sampleBytes32 >>= fun c =>
                            runB2Stop false none sampleBytes32 P
                              (mx (kF (mkR (((dk.rootKey, P.x25519 bEntry.spkSk msg.ephAPk), (r, c)) :: bs0.tr.mst.hyb.base.rootRoCache))).1)
                              (kF (mkR (((dk.rootKey, P.x25519 bEntry.spkSk msg.ephAPk), (r, c)) :: bs0.tr.mst.hyb.base.rootRoCache))).2 >>= fin] =
                        𝒟[sampleRootPairM5 >>= fun vStar =>
                            runB2Stop true none sampleBytes32 P (mx .noneResp)
                              (withB2RootCache (((dk.rootKey, P.x25519 bEntry.spkSk msg.ephAPk), vStar) :: bs0.tr.mst.hyb.base.rootRoCache)
                                (kF (mkR bs0.tr.mst.hyb.base.rootRoCache)).2) >>= fin] := by
                      unfold sampleRootPairM5; simp only [bind_assoc, pure_bind]
                      refine OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ =>
                        OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ => ?_
                      dsimp only [mkR]; rw [hB2F]; exact ih _ _ fin hFin
                    rw [hIhStep,
                      evalDist_simulateQ_b2_stop_rootCacheRel P none sampleBytes32 sampleRootPairM5
                        (DeferOrEqRel (dk.rootKey, P.x25519 bEntry.spkSk msg.ephAPk))
                        (deferOrEqRel_rootKdf P _) (mx .noneResp) _ _ _ (Or.inl ⟨fun _ => rfl, hRF⟩) fin hFin]
                    dsimp only [mkR]; rw [hB2F roC bs0.tr.mst.hyb.base.rootRoCache]; simp only [withB2RootCache_withB2RootCache]
                cases bs0.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
                | some p => simp only [pure_bind, bind_assoc, Bool.false_eq_true, ↓reduceIte]; exact hStepDk p.2 _ false
                | none =>
                  simp only [Option.none_beq_some, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
                  exact OracleComp.evalDist_bind_congr_of_support sampleDRKey96 _ _ fun dk _ => hStepDk dk _ true
              | none =>
                unfold evalAuthM5B2RecvNonB2; simp only [bind_assoc, pure_bind]
                exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ =>
                  OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ => ih _ _ fin hFin
        · have hSame : authM5B2StepCore false none sampleBytes32 S P gq bs =
              authM5B2StepCore true none sampleBytes32 S P gq bs := by
            cases gq <;> first | rfl | exact (hR trivial).elim
          rw [hSame]
          exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun p _ => ih p.1 p.2 fin hFin

theorem evalDist_runAuthM5B2TraceStop_eq_lazy {S : Setup} (P : Primitives) (A : AuthAdversary S)
    {β : Type} [MeasurableSpace β] (obs : Bool × Bool × AuthM5B2TraceState S → ProbComp β)
    (hObs : ∀ secb b' bs ca cb,
      obs (secb, b', withB2RootCache ca bs) = obs (secb, b', withB2RootCache cb bs)) :
    𝒟[runAuthM5B2TraceStop S P A >>= obs] = 𝒟[runAuthM5B2TraceStopLazy S P A >>= obs] := by
  unfold runAuthM5B2TraceStop runAuthM5B2TraceStopLazy runAuthM5B2TraceStopCore
  simp only [bind_assoc, pure_bind]
  exact OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ =>
    evalDist_simulateQ_b2_stop_real_eq_lazy P A.run (AuthM5B2TraceState.empty S secb)
      (fun p => obs (secb, p.1, p.2)) (fun b' bs ca cb => hObs secb b' bs ca cb)

/-! ## Section 3: Pre-sampling `rkStar` at a single source slot `srcSlot` (Stop-on-Hit) -/

private theorem authM5B2StepCore_recvCount_ge {S : Setup} (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (P : Primitives) (q : AuthQuery S) (bs : AuthM5B2TraceState S)
    {x : AuthResponse × AuthM5B2TraceState S}
    (hx : x ∈ support (authM5B2StepCore lazyB2 targetSrc sampRk S P q bs)) :
    bs.recvCount ≤ x.2.recvCount := by
  by_cases hR : isAuthRecvQuery (S := S) (.inr q)
  · rcases authM5B2StepCore_recv_cases P q hR bs with
      ⟨bsBump, _, _, _, hRc, _, hEarly⟩ | ⟨_, _, _, _, _, _, _, _, kF, _, _, _, hStep, hKF, _, _, _⟩
    · dsimp only at hEarly; rw [← withB2RootCache_self bs, hEarly, mem_support_pure_iff] at hx
      rcases hx with ⟨_, rfl⟩; dsimp only [withB2RootCache]; omega
    · dsimp only at hStep; rw [← withB2RootCache_self bs, hStep] at hx
      simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
      rcases hx with ⟨r, _, rfl⟩; rw [(hKF r).1]; exact Nat.le_succ _
  · cases q with
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact (hR trivial).elim
    | sendOPK u i bundle m0 m1 =>
      unfold authM5B2StepCore at hx; dsimp only at hx; split at hx
      · rw [mem_support_pure_iff] at hx; rcases hx with ⟨_, rfl⟩; exact Nat.le_refl _
      · rw [(authM5B2SendStep_pres_fields P (.sendOPK u i) u bundle m0 m1 bs hx).2.1]
    | sendNoOPK u i bundle m0 m1 =>
      unfold authM5B2StepCore at hx; dsimp only at hx; split at hx
      · rw [mem_support_pure_iff] at hx; rcases hx with ⟨_, rfl⟩; exact Nat.le_refl _
      · rw [(authM5B2SendStep_pres_fields P (.sendNoOPK u i) u bundle m0 m1 bs hx).2.1]
    | corruptIK _ | initPrin _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | roQuery _
      | roRootQuery _ _ | revealDhSecrets =>
      unfold authM5B2StepCore at hx
      simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; exact Nat.le_refl _

private theorem authM5B2StepCore_eq_of_ne_src {S : Setup} (lazyB2 : Bool) (srcSlot : ℕ)
    (sampRk : ProbComp Bytes) (P : Primitives) (q : AuthQuery S) (bs : AuthM5B2TraceState S)
    (hNe : bs.recvCount ≠ srcSlot) :
    authM5B2StepCore lazyB2 (some srcSlot) sampRk S P q bs =
      authM5B2StepCore lazyB2 none sampleBytes32 S P q bs := by
  by_cases hR : isAuthRecvQuery (S := S) (.inr q)
  · rcases authM5B2StepCore_recv_cases P q hR bs with
      ⟨_, _, _, _, _, _, hEarly⟩ | ⟨bs0, _, _, _, _, _, _, _, _, hRc0, _, _, hStep, _, _, _, _⟩
    · dsimp only at hEarly; rw [← withB2RootCache_self bs, hEarly, hEarly]
    · dsimp only at hStep; rw [← withB2RootCache_self bs, hStep, hStep]; congr 1
      have hBeq : (some srcSlot == some (withB2RootCache bs.tr.mst.hyb.base.rootRoCache bs0).recvCount) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hNe (hRc0.symm.trans (Option.some.inj h).symm))
      unfold evalAuthM5B2RecvSchedule
      simp only [hBeq, Option.none_beq_some, Bool.false_eq_true, ↓reduceIte]
  · cases q <;> first | rfl | exact (hR trivial).elim

private theorem simulateQ_b2_stop_eq_of_gt {S : Setup} (lazyB2 : Bool) (srcSlot : ℕ)
    (sampRk : ProbComp Bytes) (P : Primitives) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (bs : AuthM5B2TraceState S), srcSlot < bs.recvCount →
      runB2Stop lazyB2 (some srcSlot) sampRk P oa bs =
      runB2Stop lazyB2 none sampleBytes32 P oa bs := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro _ _; rfl
  | query_bind t mx ih =>
    intro bs hGt; rcases t with uq | gq
    · simp only [runB2Stop, simulateQ_run_query_inl]; exact bind_congr fun u => ih u bs hGt
    · simp only [runB2Stop, simulateQ_run_query_inr, pqxdhAuthM5B2ImplStop, StateT.run_mk, authM5B2StepStop]
      by_cases hStop : (!bs.b2RootHitAtRec.isEmpty) = true
      · simp only [hStop, ↓reduceIte, pure_bind]; exact ih .noneResp bs hGt
      · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
        rw [authM5B2StepCore_eq_of_ne_src lazyB2 srcSlot sampRk P gq bs (by omega)]
        exact bind_congr_of_support _ _ _ fun x hx =>
          ih x.1 x.2 (Nat.lt_of_lt_of_le hGt (authM5B2StepCore_recvCount_ge lazyB2 none sampleBytes32 P gq bs hx))

private theorem evalDist_preSample_b2_stop_rkStar_eq {S : Setup} (P : Primitives) (srcSlot : ℕ) :
    ∀ {α β : Type} [MeasurableSpace β] (oa : OracleComp (unifSpec + authSpec S) α)
      (bs : AuthM5B2TraceState S) (fin : α × AuthM5B2TraceState S → ProbComp β),
      𝒟[sampleBytes32 >>= fun rkStar => runB2Stop true (some srcSlot) (pure rkStar) P oa bs >>= fin] =
      𝒟[runB2Stop true none sampleBytes32 P oa bs >>= fin] := by
  intro α β _ oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _
    simp only [runB2Stop, simulateQ_pure, StateT.run_pure, pure_bind]
    exact OracleComp.evalDist_bind_const sampleBytes32 _
  | query_bind t mx ih =>
    intro bs fin
    by_cases hGt : srcSlot < bs.recvCount
    · exact (OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun rkStar _ => by
        rw [simulateQ_b2_stop_eq_of_gt true srcSlot (pure rkStar) P _ bs hGt]).trans
        (OracleComp.evalDist_bind_const sampleBytes32 _)
    · rcases t with uq | gq
      · simp only [runB2Stop, simulateQ_run_query_inl, bind_assoc]
        exact evalDist_swap_congr sampleBytes32 _ _ _ fun u _ => ih u bs fin
      · simp only [runB2Stop, simulateQ_run_query_inr, bind_assoc, pqxdhAuthM5B2ImplStop, StateT.run_mk,
          authM5B2StepStop]
        by_cases hStop : (!bs.b2RootHitAtRec.isEmpty) = true
        · simp only [hStop, ↓reduceIte, pure_bind]; exact ih .noneResp bs fin
        · simp only [hStop, Bool.false_eq_true, ↓reduceIte]
          by_cases hEqIdx : bs.recvCount = srcSlot
          · by_cases hR : isAuthRecvQuery (S := S) (.inr gq)
            · rcases authM5B2StepCore_recv_cases P gq hR bs with
                ⟨bsBump, _, _, _, hRc, _, hEarly⟩ |
                ⟨bs0, kVal, jVal, kEntry, bEntry, opkPk?, secrets, msg, kF, hRc0, _, _, hStep, hKF, _, _, _⟩
              · dsimp only at hEarly
                have hE1 : ∀ rkStar, authM5B2StepCore true (some srcSlot) (pure rkStar) S P gq bs =
                    pure (.noneResp, withB2RootCache bs.tr.mst.hyb.base.rootRoCache bsBump) :=
                  fun _ => hEarly bs.tr.mst.hyb.base.rootRoCache true (some srcSlot) _
                have hE2 : authM5B2StepCore true none sampleBytes32 S P gq bs =
                    pure (.noneResp, withB2RootCache bs.tr.mst.hyb.base.rootRoCache bsBump) :=
                  hEarly bs.tr.mst.hyb.base.rootRoCache true none sampleBytes32
                simp only [hE1, hE2, pure_bind]
                exact (OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun rkStar _ =>
                  congrArg (fun m => 𝒟[m >>= fin])
                    (simulateQ_b2_stop_eq_of_gt true srcSlot (pure rkStar) P _ _ (by dsimp [withB2RootCache]; omega))).trans
                  (OracleComp.evalDist_bind_const sampleBytes32 _)
              · dsimp only at hStep
                have hS1 : ∀ rkStar, authM5B2StepCore true (some srcSlot) (pure rkStar) S P gq bs =
                    evalAuthM5B2RecvSchedule true (some srcSlot) (pure rkStar) P
                      (withB2RootCache bs.tr.mst.hyb.base.rootRoCache bs0) kVal jVal kEntry bEntry
                      opkPk? secrets msg >>= fun r => pure (kF r) :=
                  fun _ => hStep bs.tr.mst.hyb.base.rootRoCache true (some srcSlot) _
                have hS2 : authM5B2StepCore true none sampleBytes32 S P gq bs =
                    evalAuthM5B2RecvSchedule true none sampleBytes32 P
                      (withB2RootCache bs.tr.mst.hyb.base.rootRoCache bs0) kVal jVal kEntry bEntry
                      opkPk? secrets msg >>= fun r => pure (kF r) :=
                  hStep bs.tr.mst.hyb.base.rootRoCache true none sampleBytes32
                simp only [hS1, hS2, bind_assoc, pure_bind]
                have hPost : ∀ rkStar r,
                    runB2Stop true (some srcSlot) (pure rkStar) P (mx (kF r).1) (kF r).2 >>= fin =
                    runB2Stop true none sampleBytes32 P (mx (kF r).1) (kF r).2 >>= fin :=
                  fun rkStar r => congrArg (fun m => m >>= fin)
                    (simulateQ_b2_stop_eq_of_gt true srcSlot (pure rkStar) P _ _ (by rw [(hKF r).1]; omega))
                have hConst : ∀ (c : ProbComp (AuthM5B2RecvSchedRes S)),
                    𝒟[sampleBytes32 >>= fun rkStar => c >>= fun r =>
                        runB2Stop true (some srcSlot) (pure rkStar) P (mx (kF r).1) (kF r).2 >>= fin] =
                    𝒟[c >>= fun r => runB2Stop true none sampleBytes32 P (mx (kF r).1) (kF r).2 >>= fin] :=
                  fun c => (OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun rkStar _ => by
                    congr 2; funext r; exact hPost rkStar r).trans (OracleComp.evalDist_bind_const sampleBytes32 _)
                unfold evalAuthM5B2RecvSchedule; dsimp only [withB2RootCache]
                cases bs0.tr.mst.hyb.idealSessions.find?
                    (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
                | some _ => dsimp only; exact hConst _
                | none =>
                  dsimp only
                  cases (findHonestPrincipal P bs0.tr.mst.hyb.base.principals msg.hdr.ikAPk).bind
                      (fun (sIdx, sEntry) => if !sEntry.corrupted then some sIdx else none) with
                  | none => exact hConst _
                  | some _ =>
                    dsimp only
                    have hRcEq : bs0.recvCount = srcSlot := hRc0.trans hEqIdx
                    simp only [hRcEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
                    cases bs0.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
                    | some _ =>
                      simp only [pure_bind]
                      exact (OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun rkStar _ =>
                        congrArg evalDist (hPost rkStar _)).trans (OracleComp.evalDist_bind_const sampleBytes32 _)
                    | none =>
                      have hSampDR : sampleDRKey96 =
                          (sampleBytes32 >>= fun rk => sampleBytes32 >>= fun ck =>
                            sampleBytes32 >>= fun pk => pure { rootKey := rk, chainKey := ck, pqrKey := pk }) := rfl
                      rw [hSampDR]; simp only [bind_assoc, pure_bind]
                      exact OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun rkStar _ =>
                        OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ =>
                        OracleComp.evalDist_bind_congr_of_support sampleBytes32 _ _ fun _ _ =>
                          congrArg evalDist (hPost rkStar _)
            · have hStep : ∀ rkStar, authM5B2StepCore true (some srcSlot) (pure rkStar) S P gq bs =
                  authM5B2StepCore true none sampleBytes32 S P gq bs :=
                fun _ => by cases gq <;> first | rfl | exact (hR trivial).elim
              simp only [hStep]
              exact evalDist_swap_congr sampleBytes32 _ _ _ fun p _ => ih p.1 p.2 fin
          · have hStep : ∀ rkStar, authM5B2StepCore true (some srcSlot) (pure rkStar) S P gq bs =
                authM5B2StepCore true none sampleBytes32 S P gq bs :=
              fun rkStar => authM5B2StepCore_eq_of_ne_src true srcSlot (pure rkStar) P gq bs hEqIdx
            simp only [hStep]
            exact evalDist_swap_congr sampleBytes32 _ _ _ fun p _ => ih p.1 p.2 fin

theorem evalDist_runAuthM5B2TraceStopLazy_eq_preSample {S : Setup} (P : Primitives)
    (A : AuthAdversary S) (srcSlot : ℕ) {β : Type} [MeasurableSpace β]
    (obs : Bool × Bool × AuthM5B2TraceState S → ProbComp β) :
    𝒟[sampleBytes32 >>= fun rkStar =>
        runAuthM5B2TraceStopCore true (some srcSlot) (pure rkStar) S P A >>= obs] =
      𝒟[runAuthM5B2TraceStopLazy S P A >>= obs] := by
  unfold runAuthM5B2TraceStopLazy runAuthM5B2TraceStopCore
  simp only [bind_assoc, pure_bind]
  exact evalDist_swap_congr sampleBytes32 ($ᵗ Bool) _ _ fun secb _ =>
    evalDist_preSample_b2_stop_rkStar_eq P srcSlot A.run (AuthM5B2TraceState.empty S secb)
      (fun p => obs (secb, p.1, p.2))

end Proofs.SignalPqxdh.Security

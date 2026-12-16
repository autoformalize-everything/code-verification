/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyHybrid -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.SaltKey -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.RoKemHopA
import Computational.Proofs.SignalPqxdh.Security.SigHopA
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5 one-key `Auth` post-`G3.5_send` hybrid games (`G3.5_send .. G5`)

Defines the stage-parameterised M5 one-key `Auth` hybrid oracle `pqxdhAuthM5Impl1Key` over
`AuthM5State S` (extending `AuthHybridState S` with `idealRootCache` keyed by `(s.sid, dhRatchet)`
and `mkSaltCache` keyed by `(s.sid, effectiveHkdfSaltBytes spqrSalt?)`), proves that stage
`.g3_5_send` coincides identically with `authFixedExpG3_5_1Key`, and proves that the `checkAuth =
false` `.g5` experiment has zero advantage.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security

namespace Proofs.SignalPqxdh.Security

/-! ## Stages and state -/

/-- Stages of the Audit M5 one-key `Auth` post-`G3.5_send` hybrid sequence. -/
inductive AuthM5Stage where
  | g3_5_send
  | g3_6_send
  | g3_7_send
  | g3_8_send
  | g4_fn
  | g5
  deriving DecidableEq, Repr

@[expose] def AuthM5Stage.idealRkSend : AuthM5Stage → Bool
  | .g3_5_send => false
  | _          => true

@[expose] def AuthM5Stage.idealCkSend : AuthM5Stage → Bool
  | .g3_5_send | .g3_6_send => false
  | _                       => true

@[expose] def AuthM5Stage.idealMkSend : AuthM5Stage → Bool
  | .g3_5_send | .g3_6_send | .g3_7_send => false
  | _                                    => true

@[expose] def AuthM5Stage.forcedNone : AuthM5Stage → Bool
  | .g4_fn | .g5 => true
  | _            => false

@[expose] def AuthM5Stage.idealFreshAead : AuthM5Stage → Bool
  | .g5 => true
  | _   => false

/-- Extended hybrid state for the M5 post-`G3.5_send` games. -/
structure AuthM5State (S : Setup) where
  hyb            : AuthHybridState S
  idealRootCache : List ((SessionId S × Bytes) × (Bytes × Bytes)) := []
  mkSaltCache    : List ((SessionId S × List.Vector UInt8 32) × MessageKeys) := []

@[expose] def AuthM5State.empty (S : Setup) (secb : Bool) : AuthM5State S :=
  { hyb := AuthHybridState.empty S secb }

/-- Lazy random oracle cache for Type (b1) `(s.sid, dhRatchet)` pairs under ideal send root keys. -/
@[expose] def evalIdealRootCache {S : Setup}
    (cache : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (sid : SessionId S) (dhRatchet : Bytes) :
    ProbComp ((Bytes × Bytes) × List ((SessionId S × Bytes) × (Bytes × Bytes))) :=
  match cache.find? (fun (k, _) => k == (sid, dhRatchet)) with
  | some (_, out) => pure (out, cache)
  | none => do
    let r ← sampleBytes32
    let c ← sampleBytes32
    pure ((r, c), ((sid, dhRatchet), (r, c)) :: cache)

/-- Lazy random oracle cache for Type (a) mismatched-salt `(s.sid, effSalt)` message keys. -/
@[expose] def evalMkSaltCache {S : Setup}
    (cache : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (sid : SessionId S) (effSalt : List.Vector UInt8 32) :
    ProbComp (MessageKeys × List ((SessionId S × List.Vector UInt8 32) × MessageKeys)) :=
  match cache.find? (fun (k, _) => k == (sid, effSalt)) with
  | some (_, mk) => pure (mk, cache)
  | none => do
    let mk ← sampleMessageKeys80
    pure (mk, ((sid, effSalt), mk) :: cache)

/-! ## Direct `ProbComp` M5 step functions -/

/-- Pure state update completing an accepted M5 `send` step. -/
@[expose] def finishAuthM5Send {S : Setup} (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry)
    (peerPrincipal? : Option (Nat × PrincipalEntry)) (isFreshPeer isIdealSend : Bool)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (ekASk ekAPk ss kemCt ephASk ephAPk : Bytes)
    (spkHon opkHon pqspkHon : Bool)
    (drKey : DRKey) (rk1 ck1_0 mkSeed ck1_1 : Bytes)
    (spqrSalt? : Option Bytes) (pqRatchetMsg : Bytes)
    (deriveMessageKeys : MessageKeys) (ad aeadCt msgPlain : Bytes)
    (roCache' : List (Bytes × DRKey))
    (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (mst : AuthM5State S) : AuthResponse × AuthM5State S :=
  let hst := mst.hyb
  let st := hst.base
  let hdr : HandshakeHdr := {
    ikAPk   := uEntry.ikAPk
    ekAPk   := ekAPk
    spkId   := bundle.spkId
    opkId?  := bundle.opkB?.map Prod.fst
    pqspkId := bundle.pqspkId
    kemCt   := kemCt
  }
  let wireMsg : PreKeyMsg := {
    hdr          := hdr
    ephAPk       := ephAPk
    pqRatchetMsg := pqRatchetMsg
    aeadCt       := aeadCt
  }
  let sessEntry : AuthInitiatorEntry S := {
    sid         := sid
    peerIkPk    := bundle.ikB
    peerSpkPk   := bundle.spkB
    peerOpkPk?  := bundle.opkB?.map Prod.snd
    peerPqspkPk := bundle.pqspkB
    spkHonest   := spkHon
    opkHonest   := opkHon
    pqspkHonest := pqspkHon
    ekASk       := ekASk
    ephASk      := ephASk
    fresh       := isFreshPeer
    challenged  := isFreshPeer && (m0 != m1)
  }
  let (sentOPK', sentNoOPK') :=
    match peerPrincipal?, bundle.opkB? with
    | some (_, pEntry), some (_, opkPk) =>
      let ev : SentOPKEvent := {
        a0 := uEntry.ikAPk, b0 := pEntry.ikAPk, sb := bundle.spkB, ob := opkPk,
        a1 := ekAPk, pk1 := bundle.pqspkB, ct := kemCt, m := msgPlain, matched := false
      }
      (ev :: st.sentOPKEvents, st.sentNoOPKEvents)
    | some (_, pEntry), none =>
      let ev : SentNoOPKEvent := {
        a0 := uEntry.ikAPk, b0 := pEntry.ikAPk, sb := bundle.spkB,
        a1 := ekAPk, pk1 := bundle.pqspkB, ct := kemCt, m := msgPlain, matched := false
      }
      (st.sentOPKEvents, ev :: st.sentNoOPKEvents)
    | none, _ => (st.sentOPKEvents, st.sentNoOPKEvents)
  let initRec : InitKemRecord S := {
    sid     := sid
    pqspkPk := bundle.pqspkB
    kemCt   := kemCt
    kemSs   := ss
  }
  let idealSessions' :=
    if isIdealSend then
      let idealEntry : IdealAuthSession S := {
        sid               := sid
        ikAPk             := uEntry.ikAPk
        peerIkPk          := bundle.ikB
        peerSpkPk         := bundle.spkB
        peerOpkPk?        := bundle.opkB?.map Prod.snd
        ekAPk             := ekAPk
        peerPqspkPk       := bundle.pqspkB
        kemCt             := kemCt
        ephAPk            := ephAPk
        spqrSalt?         := spqrSalt?
        pqRatchetMsg      := pqRatchetMsg
        ad                := ad
        aeadCt            := aeadCt
        msgPlain          := msgPlain
        drKey             := drKey
        rk1               := rk1
        ck1_0             := ck1_0
        mkSeed            := mkSeed
        ck1_1             := ck1_1
        deriveMessageKeys := deriveMessageKeys
      }
      idealEntry :: hst.idealSessions
    else
      hst.idealSessions
  let mst' : AuthM5State S :=
    { mst with
      hyb := { hst with
        base := { st with
          sessions         := sessEntry :: st.sessions
          usedSendSessions := sid :: st.usedSendSessions
          sentOPKEvents    := sentOPK'
          sentNoOPKEvents  := sentNoOPK'
          roCache          := roCache'
          rootRoCache      := rootRoCache' }
        initKemRecs   := initRec :: hst.initKemRecs
        idealSessions := idealSessions' } }
  let _ := P
  if peerPrincipal?.isSome then
    (.sendFreshResp wireMsg, mst')
  else
    (.sendUnfreshResp drKey rk1 ck1_1 wireMsg, mst')

/-- Direct `ProbComp` M5 `send` step (persists `roCache'` and `rootRoCache'` before `spqrInitSend`). -/
@[expose] def authM5SendStep (stage : AuthM5Stage) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) : ProbComp (AuthResponse × AuthM5State S) := do
  let hst := mst.hyb
  let st := hst.base
  if m0.length != m1.length then return (.noneResp, mst)
  if st.usedSendSessions.contains sid then return (.noneResp, mst)
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val)
    | return (.noneResp, mst)
  let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
  let isFreshPeer : Bool :=
    match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted
    | none             => false
  if !isFreshPeer && m0 != m1 then
    return (.noneResp, mst)
  let msgPlain :=
    if isFreshPeer then
      if stage.idealFreshAead then m0 else (if st.secb then m1 else m0)
    else
      m0
  if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return (.noneResp, mst)
  let ekASk ← sampleScalar32
  let kemCoins ← sampleCoins32
  let ephASk ← sampleScalar32
  let spqrCoins ← sampleCoins32
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return (.noneResp, mst)
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins
    | return (.noneResp, mst)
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
  let (drKey, roCache') ←
    if isIdealSend then do
      let dk ← sampleDRKey96
      pure (dk, st.roCache)
    else
      evalHkdfOrRo true P st.roCache secrets
  let ephAPk := P.x25519Base ephASk
  let dhRatchet := P.x25519 ephASk bundle.spkB
  let ((rk1, ck1_0), rootRoCache') ←
    if isIdealSend && stage.idealRkSend then do
      let r ← sampleBytes32
      let c ← sampleBytes32
      pure ((r, c), st.rootRoCache)
    else
      evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { hst with base := { st with roCache := roCache', rootRoCache := rootRoCache' } } }
  let (mkSeed, ck1_1) ←
    if isIdealSend && stage.idealCkSend then do
      let ms ← sampleBytes32
      let cn ← sampleBytes32
      pure (ms, cn)
    else
      pure (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)
  let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins
    | return (.noneResp, mstPersisted)
  let deriveMessageKeys ←
    if isIdealSend && stage.idealMkSend then
      sampleMessageKeys80
    else
      pure (P.deriveMsgKeys mkSeed spqrSalt?)
  let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
  let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
  return finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
    ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon
    drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain
    roCache' rootRoCache' mst

/-- Output of `evalAuthM5RecvSchedule`: optional accepted payload plus updated caches. -/
abbrev AuthM5RecvScheduleRes (S : Setup) :=
  Option (DRKey × Bytes × Bytes × Bytes) ×
    List (Bytes × DRKey) ×
    List ((Bytes × Bytes) × (Bytes × Bytes)) ×
    List ((SessionId S × Bytes) × (Bytes × Bytes)) ×
    List ((SessionId S × List.Vector UInt8 32) × MessageKeys)

/-- Four-branch M5 receive schedule (Type a, Type b1, Type b2, SubB). Always returns persisted
    `(roCache', rootRoCache', idealRootCache', mkSaltCache')` even on reject. -/
@[expose] def evalAuthM5RecvSchedule {S : Setup} (stage : AuthM5Stage) (P : Primitives)
    (mst : AuthM5State S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    ProbComp (AuthM5RecvScheduleRes S) := do
  let st := mst.hyb.base
  let senderPrincipal? := findHonestPrincipal P st.principals msg.hdr.ikAPk
  let isUncorruptedHonestSender : Bool :=
    match senderPrincipal? with
    | some (_, sEntry) => !sEntry.corrupted
    | none             => false
  let matchedSess? : Option (IdealAuthSession S) :=
    mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr)
  let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
  let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
  match matchedSess? with
  | some s =>
    let drKey := s.drKey
    let sameEph : Bool := P.pow8 msg.ephAPk == P.pow8 s.ephAPk
    if sameEph then
      let ((rk1, ck1_0), rootRoCache') ←
        if stage.idealRkSend then
          pure ((s.rk1, s.ck1_0), st.rootRoCache)
        else
          evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
      let (mkSeed, ck1_1) :=
        if stage.idealCkSend then (s.mkSeed, s.ck1_1)
        else (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return (none, st.roCache, rootRoCache', mst.idealRootCache, mst.mkSaltCache)
      | some (_pqrStB, spqrSalt?) =>
        if stage.forcedNone then
          if sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt then
            return (some (drKey, rk1, ck1_1, s.msgPlain),
              st.roCache, rootRoCache', mst.idealRootCache, mst.mkSaltCache)
          else
            return (none, st.roCache, rootRoCache', mst.idealRootCache, mst.mkSaltCache)
        else
          let (mk, mkSaltCache') ←
            if stage.idealMkSend then
              if sameSaltKey spqrSalt? s.spqrSalt? then
                pure (s.deriveMessageKeys, mst.mkSaltCache)
              else
                evalMkSaltCache mst.mkSaltCache s.sid (effectiveHkdfSaltBytes spqrSalt?)
            else
              pure (P.deriveMsgKeys mkSeed spqrSalt?, mst.mkSaltCache)
          match P.aeadDec mk ad msg.aeadCt with
          | none =>
            return (none, st.roCache, rootRoCache', mst.idealRootCache, mkSaltCache')
          | some pt =>
            return (some (drKey, rk1, ck1_1, pt),
              st.roCache, rootRoCache', mst.idealRootCache, mkSaltCache')
    else
      let ((rk1, ck1_0), rootRoCache', idealRootCache') ←
        if stage.idealRkSend then do
          let (out, irc') ← evalIdealRootCache mst.idealRootCache s.sid dhRatchet
          pure (out, st.rootRoCache, irc')
        else do
          let (out, rrc') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
          pure (out, rrc', mst.idealRootCache)
      if stage.forcedNone then
        return (none, st.roCache, rootRoCache', idealRootCache', mst.mkSaltCache)
      else
        let mkSeed := P.chainKdfSeed ck1_0
        let ck1_1 := P.chainKdfNext ck1_0
        match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
        | none =>
          return (none, st.roCache, rootRoCache', idealRootCache', mst.mkSaltCache)
        | some (_pqrStB, spqrSalt?) =>
          let mk := P.deriveMsgKeys mkSeed spqrSalt?
          match P.aeadDec mk ad msg.aeadCt with
          | none =>
            return (none, st.roCache, rootRoCache', idealRootCache', mst.mkSaltCache)
          | some pt =>
            return (some (drKey, rk1, ck1_1, pt),
              st.roCache, rootRoCache', idealRootCache', mst.mkSaltCache)
  | none =>
    let (drKey, roCache') ← evalHkdfOrRo true P st.roCache secrets
    let ((rk1, ck1_0), rootRoCache') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
    if isUncorruptedHonestSender && stage.forcedNone then
      return (none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache)
    else
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return (none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache)
      | some (_pqrStB, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk ad msg.aeadCt with
        | none =>
          return (none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache)
        | some pt =>
          return (some (drKey, rk1, ck1_1, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache)

/-- Pure state update completing an M5 `recvOPK` step (always persists caches). -/
@[expose] def finishAuthM5RecvOPK {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry : OpkEntry)
    (usedTriples' : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
    (hstDec : AuthHybridState S)
    (schedRes : AuthM5RecvScheduleRes S) : AuthResponse × AuthM5State S :=
  let st := hstDec.base
  let (res?, roCache', rootRoCache', idealRootCache', mkSaltCache') := schedRes
  match res? with
  | none =>
    (.noneResp,
      { hyb := { hstDec with base := { st with roCache := roCache', rootRoCache := rootRoCache' } }
        idealRootCache := idealRootCache'
        mkSaltCache := mkSaltCache' })
  | some (drKey, rk1, ck1_1, pt) =>
    let opkEntries' := st.opkEntries.map (fun (idx, e) =>
      if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
    match findHonestPrincipal P st.principals msg.hdr.ikAPk with
    | some (_, senderEntry) =>
      if !senderEntry.corrupted then
        let recvEv : RecvdOPKEvent := {
          bCorr := kEntry.corrupted, a0 := msg.hdr.ikAPk, b0 := kEntry.ikAPk,
          sb := bEntry.spkPk, ob := oEntry.opkPk, a1 := msg.hdr.ekAPk,
          pk1 := bEntry.pqspkPk, ct := msg.hdr.kemCt, m := pt
        }
        let (matchedOk, sentOPK') := consumeMatchingSentOPK P recvEv st.sentOPKEvents
        let wonAuth' := st.hasWonAuth || (checkAuth && !matchedOk)
        (.recvHonestResp,
          { hyb := { hstDec with
              base := { st with
                hasWonAuth        := wonAuth'
                opkEntries        := opkEntries'
                usedRecvOPK       := (k.val, j.val, o.val) :: st.usedRecvOPK
                seenKyberBaseKeys := usedTriples'
                sentOPKEvents     := sentOPK'
                recvdOPKEvents    := recvEv :: st.recvdOPKEvents
                roCache           := roCache'
                rootRoCache       := rootRoCache' } }
            idealRootCache := idealRootCache'
            mkSaltCache := mkSaltCache' })
      else
        (.recvHonestResp,
          { hyb := { hstDec with
              base := { st with
                opkEntries        := opkEntries'
                usedRecvOPK       := (k.val, j.val, o.val) :: st.usedRecvOPK
                seenKyberBaseKeys := usedTriples'
                roCache           := roCache'
                rootRoCache       := rootRoCache' } }
            idealRootCache := idealRootCache'
            mkSaltCache := mkSaltCache' })
    | none =>
      (.recvUnfreshResp drKey rk1 ck1_1 pt,
        { hyb := { hstDec with
            base := { st with
              opkEntries        := opkEntries'
              usedRecvOPK       := (k.val, j.val, o.val) :: st.usedRecvOPK
              seenKyberBaseKeys := usedTriples'
              roCache           := roCache'
              rootRoCache       := rootRoCache' } }
          idealRootCache := idealRootCache'
          mkSaltCache := mkSaltCache' })

/-- Pure state update completing an M5 `recvNoOPK` step (always persists caches). -/
@[expose] def finishAuthM5RecvNoOPK {S : Setup} (checkAuth : Bool) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (usedTriples' : List (Nat × KeyId × KeyId × Bytes)) (msg : PreKeyMsg)
    (hstDec : AuthHybridState S)
    (schedRes : AuthM5RecvScheduleRes S) : AuthResponse × AuthM5State S :=
  let st := hstDec.base
  let (res?, roCache', rootRoCache', idealRootCache', mkSaltCache') := schedRes
  match res? with
  | none =>
    (.noneResp,
      { hyb := { hstDec with base := { st with roCache := roCache', rootRoCache := rootRoCache' } }
        idealRootCache := idealRootCache'
        mkSaltCache := mkSaltCache' })
  | some (drKey, rk1, ck1_1, pt) =>
    match findHonestPrincipal P st.principals msg.hdr.ikAPk with
    | some (_, senderEntry) =>
      if !senderEntry.corrupted then
        let recvEv : RecvdNoOPKEvent := {
          bCorr := kEntry.corrupted, a0 := msg.hdr.ikAPk, b0 := kEntry.ikAPk,
          sb := bEntry.spkPk, a1 := msg.hdr.ekAPk,
          pk1 := bEntry.pqspkPk, ct := msg.hdr.kemCt, m := pt
        }
        let (matchedOk, sentNoOPK') := consumeMatchingSentNoOPK P recvEv st.sentNoOPKEvents
        let wonAuth' := st.hasWonAuth || (checkAuth && !matchedOk)
        (.recvHonestResp,
          { hyb := { hstDec with
              base := { st with
                hasWonAuth        := wonAuth'
                usedRecvNoOPK     := (k.val, j.val, l.val) :: st.usedRecvNoOPK
                seenKyberBaseKeys := usedTriples'
                sentNoOPKEvents   := sentNoOPK'
                recvdNoOPKEvents  := recvEv :: st.recvdNoOPKEvents
                roCache           := roCache'
                rootRoCache       := rootRoCache' } }
            idealRootCache := idealRootCache'
            mkSaltCache := mkSaltCache' })
      else
        (.recvHonestResp,
          { hyb := { hstDec with
              base := { st with
                usedRecvNoOPK     := (k.val, j.val, l.val) :: st.usedRecvNoOPK
                seenKyberBaseKeys := usedTriples'
                roCache           := roCache'
                rootRoCache       := rootRoCache' } }
            idealRootCache := idealRootCache'
            mkSaltCache := mkSaltCache' })
    | none =>
      (.recvUnfreshResp drKey rk1 ck1_1 pt,
        { hyb := { hstDec with
            base := { st with
              usedRecvNoOPK     := (k.val, j.val, l.val) :: st.usedRecvNoOPK
              seenKyberBaseKeys := usedTriples'
              roCache           := roCache'
              rootRoCache       := rootRoCache' } }
          idealRootCache := idealRootCache'
          mkSaltCache := mkSaltCache' })

/-- Direct `ProbComp` step for the M5 one-key `Auth` hybrid oracle. -/
@[expose] def authM5Step (stage : AuthM5Stage) (checkAuth : Bool)
    (S : Setup) (P : Primitives) (q : AuthQuery S) (mst : AuthM5State S) :
    ProbComp (AuthResponse × AuthM5State S) := do
  let hst := mst.hyb
  let st := hst.base
  if checkAuth && st.hasWonAuth then return (.noneResp, mst)
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then return (.noneResp, mst)
    authM5SendStep stage S P (.sendOPK u i) u bundle m0 m1 mst
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then return (.noneResp, mst)
    authM5SendStep stage S P (.sendNoOPK u i) u bundle m0 m1 mst
  | .recvOPK k j o msg =>
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, mst)
    if st.usedRecvOPK.contains (k.val, j.val, o.val) then return (.noneResp, mst)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, mst)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, mst)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, mst)
    let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
      | return (.noneResp, mst)
    if oEntry.consumed then return (.noneResp, mst)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then return (.noneResp, mst)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, mst)
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
    }
    let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
    let mstDec := { mst with hyb := hstDec }
    let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
    let dh4 := P.x25519 oEntry.opkSk msg.hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 (some dh4) ss
    let schedRes ← evalAuthM5RecvSchedule stage P mstDec kEntry bEntry (some oEntry.opkPk) secrets msg
    return finishAuthM5RecvOPK checkAuth P k j o kEntry bEntry oEntry usedTriples' msg hstDec schedRes
  | .recvNoOPK k j l msg =>
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == none &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, mst)
    if st.usedRecvNoOPK.contains (k.val, j.val, l.val) then return (.noneResp, mst)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, mst)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, mst)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, mst)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then return (.noneResp, mst)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, mst)
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
    }
    let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
    let mstDec := { mst with hyb := hstDec }
    let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 none ss
    let schedRes ← evalAuthM5RecvSchedule stage P mstDec kEntry bEntry none secrets msg
    return finishAuthM5RecvNoOPK checkAuth P k j l kEntry bEntry usedTriples' msg hstDec schedRes
  | q_other => do
    let (resp, st') ← (pqxdhAuthImpl1KeyG true checkAuth S P q_other).run st
    return (resp, { mst with hyb := { hst with base := st' } })

/-- Stage-parameterised M5 one-key `Auth` hybrid oracle. -/
@[expose] def pqxdhAuthM5Impl1Key (stage : AuthM5Stage) (checkAuth : Bool)
    (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5State S) ProbComp) :=
  fun q => StateT.mk (authM5Step stage checkAuth S P q)

/-- Finalization check for M5 experiments. -/
@[expose] def finalizeAuthM5 (S : Setup) (P : Primitives) (checkAuth : Bool)
    (secb b' : Bool) (finalSt : AuthM5State S) : ProbComp Bool := do
  let allChallengedClean := finalSt.hyb.base.sessions.all (fun s =>
    !s.challenged || authInitCorruptionClause P true finalSt.hyb.base.principals s)
  if hasEcPkCollisionAuth P finalSt.hyb || hasBadSigAuth finalSt.hyb ||
     hasKemPkCollisionAuth finalSt.hyb || hasBadKemShCrAuth P finalSt.hyb then
    $ᵗ Bool
  else if checkAuth && finalSt.hyb.base.hasWonAuth then
    return true
  else if !allChallengedClean then
    $ᵗ Bool
  else
    return (b' == secb)

@[expose] def authM5ExpWith (stage : AuthM5Stage) (checkAuth : Bool) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let initSt := AuthM5State.empty S secb
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
    pqxdhAuthM5Impl1Key stage checkAuth S P
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  finalizeAuthM5 S P checkAuth secb b' finalSt

@[expose] def authM5Exp (stage : AuthM5Stage) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ProbComp Bool :=
  authM5ExpWith stage true S P A

@[expose] noncomputable def authM5Adv (stage : AuthM5Stage) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ℝ :=
  (𝒟[authM5Exp stage S P A].boolBias).toReal

/-! ## Bridge at `.g3_5_send` to `authFixedExpG3_5_1Key` -/

private theorem stateT_bind_liftM {σ α β : Type} (m : ProbComp α) (f : α → StateT σ ProbComp β)
    (s : σ) : ((liftM m >>= f).run s) = (m >>= fun a => (f a).run s) := by
  simp [StateT.run_bind, StateT.run_monadLift]

private theorem map_ite_eq {α β : Type} (f : α → β) (c : Prop) [Decidable c]
    (a b : ProbComp α) (a' b' : ProbComp β) (h1 : f <$> a = a') (h2 : f <$> b = b') :
    f <$> (if c then a else b) = if c then a' else b' := by
  split_ifs <;> assumption

private theorem map_ite_run_eq {σ α β : Type} (f : α → β × σ) (c : Prop) [Decidable c]
    (a b : ProbComp α) (a' b' : StateT σ ProbComp β) (s : σ)
    (h1 : f <$> a = a'.run s) (h2 : f <$> b = b'.run s) :
    f <$> (if c then a else b) = (if c then a' else b').run s := by
  split_ifs <;> assumption

private theorem map_hyb_authM5SendStep_g3_5_send (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) :
    Prod.map id AuthM5State.hyb <$> authM5SendStep .g3_5_send S P sid u bundle m0 m1 mst =
      (runAuthHybridSendKosk .g3_5 true S P sid u bundle m0 m1).run mst.hyb := by
  unfold authM5SendStep runAuthHybridSendKosk
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only [AuthM5Stage.idealFreshAead, AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend,
    AuthM5Stage.idealMkSend, AuthHybridStage.idealFreshAead, AuthHybridStage.idealDrKey,
    AuthHybridStage.idealRk, AuthHybridStage.idealCk, AuthHybridStage.idealMsgKeys]
  have hRet : ∀ (r : AuthResponse) (h : AuthM5State S),
      Prod.map id AuthM5State.hyb <$> (pure (r, h) : ProbComp _) = (pure r : StateT (AuthHybridState S) ProbComp _).run h.hyb :=
    fun _ _ => by simp only [StateT.run_pure, map_pure, Prod.map, id_eq]
  iterate 2 (refine map_ite_run_eq _ _ _ _ _ _ _ (hRet _ _) ?_)
  cases mst.hyb.base.principals.find? _ with
  | none => exact hRet _ _
  | some _ =>
    dsimp only; iterate 2 (refine map_ite_run_eq _ _ _ _ _ _ _ (hRet _ _) ?_)
    iterate 4 (rw [stateT_bind_liftM, map_bind]; refine bind_congr fun _ => ?_)
    refine map_ite_run_eq _ _ _ _ _ _ _ (hRet _ _) ?_
    cases P.kemEncaps bundle.pqspkB _ with
    | none => exact hRet _ _
    | some _ =>
      dsimp only; simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      cases ((match findHonestPrincipal P mst.hyb.base.principals bundle.ikB with
          | some (_, pEntry) => !pEntry.corrupted | none => false) ||
        ((findHonestPrincipal P mst.hyb.base.principals bundle.ikB).isSome &&
          checkBundleSpkHonIdeal P mst.hyb.base.principals mst.hyb.base.spkBundles bundle &&
          (checkBundleProvenanceExact P mst.hyb.base.principals mst.hyb.base.spkBundles mst.hyb.base.opkEntries bundle).2.2))
      on_goal 1 =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        iterate 2 (rw [stateT_bind_liftM, map_bind]; refine bind_congr fun _ => ?_)
      on_goal 2 =>
        simp only [↓reduceIte]
        rw [stateT_bind_liftM, map_bind]; refine bind_congr fun _ => ?_
        rw [pure_bind, StateT.run_bind, StateT.run_pure, pure_bind, stateT_bind_liftM, map_bind]
        refine bind_congr fun _ => ?_
      all_goals (
        rw [StateT.run_bind, StateT.run_set, pure_bind, pure_bind, StateT.run_bind, StateT.run_pure, pure_bind]
        cases P.spqrInitSend _ _ with
        | none => exact hRet _ _
        | some _ =>
          dsimp only; rw [pure_bind, StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_set, pure_bind]
          unfold finishAuthM5Send; dsimp only
          cases (findHonestPrincipal P mst.hyb.base.principals bundle.ikB).isSome <;>
            (simp only [StateT.run_pure, map_pure, Prod.map, id_eq, Bool.false_eq_true, ↓reduceIte]; rfl))

private theorem evalAuthM5RecvSchedule_g3_5_send_eq {S : Setup} (P : Primitives)
    (mst : AuthM5State S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    (fun r => (r.1, r.2.1, r.2.2.1)) <$>
      evalAuthM5RecvSchedule .g3_5_send P mst kEntry bEntry opkPk? secrets msg =
    evalAuthHybridRecvSchedule .g3_5 true P mst.hyb kEntry bEntry opkPk? secrets msg := by
  dsimp only [evalAuthM5RecvSchedule, evalAuthHybridRecvSchedule,
    AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend,
    AuthM5Stage.forcedNone, AuthHybridStage.idealDrKey, AuthHybridStage.idealRk,
    AuthHybridStage.idealCk, AuthHybridStage.idealMsgKeys, AuthHybridStage.idealFreshAead,
    AuthHybridStage.idealUnmatchedRecvAead]
  simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  cases mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pure_bind, map_bind]
    refine bind_congr fun dkp => bind_congr fun rkp => ?_
    cases P.spqrInitRecv dkp.1.pqrKey msg.pqRatchetMsg with
    | none => simp
    | some sp => dsimp only; simp only [ite_self]; cases P.aeadDec _ _ msg.aeadCt <;> simp
  | some s =>
    simp only [Option.isSome_some, ↓reduceIte, pure_bind]
    split <;> (
      rw [map_bind]; refine bind_congr fun rkp => ?_
      cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => simp
      | some sp => dsimp only; simp only [ite_self]; cases P.aeadDec _ _ msg.aeadCt <;> simp)

private theorem map_hyb_pqxdhAuthM5Impl1Key_g3_5_send (S : Setup) (P : Primitives)
    (q : AuthQuery S) (mst : AuthM5State S) :
    Prod.map id AuthM5State.hyb <$>
      (pqxdhAuthM5Impl1Key .g3_5_send true S P q).run mst =
    (pqxdhAuthHybridKoskImpl1Key .g3_5 true true S P q).run mst.hyb := by
  change Prod.map id AuthM5State.hyb <$> authM5Step .g3_5_send true S P q mst = _
  unfold authM5Step pqxdhAuthHybridKoskImpl1Key
  rw [StateT.run_bind, StateT.run_get, pure_bind]; dsimp only
  cases hWon : mst.hyb.base.hasWonAuth with
  | true => simp [Prod.map]
  | false =>
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    cases q with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      dsimp only; split
      · simp only [StateT.run_pure, map_pure, Prod.map, id_eq]
      · exact map_hyb_authM5SendStep_g3_5_send S P _ u bundle m0 m1 mst
    | recvOPK k j o msg | recvNoOPK k j l msg =>
      dsimp only; iterate 3 (split; · simp [Prod.map])
      cases mst.hyb.base.principals.find? _ with | none => simp [Prod.map] | some pk =>
      cases mst.hyb.base.spkBundles.find? _ with | none => simp [Prod.map] | some pb =>
      try (cases mst.hyb.base.opkEntries.find? _ with | none => simp [Prod.map] | some _ => ?_)
      dsimp only; repeat (split; · simp [Prod.map])
      cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with | none => simp [Prod.map] | some ss =>
      dsimp only; rw [StateT.run_bind, StateT.run_set, pure_bind, stateT_bind_liftM, map_bind,
        ← evalAuthM5RecvSchedule_g3_5_send_eq P { mst with hyb := _ } pk.2 pb.2 _ _ msg, bind_map_left]
      refine bind_congr fun ⟨res?, _, _, _, _⟩ => ?_
      rw [StateT.run_bind, StateT.run_set, pure_bind]; dsimp only [finishAuthM5RecvOPK, finishAuthM5RecvNoOPK]
      cases res? with
      | none => simp [Prod.map, hWon]
      | some _ =>
        dsimp only; cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
        | none => simp [StateT.run_set, Prod.map, hWon]
        | some _ => dsimp only; split <;> simp [StateT.run_set, Prod.map, hWon]
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      unfold liftAuthBase
      rw [StateT.run_bind, StateT.run_get, pure_bind, stateT_bind_liftM, map_bind]
      exact bind_congr fun _ => by simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure, Prod.map, id_eq]

/-- Exact equality between `authM5Exp .g3_5_send` and `authFixedExpG3_5_1Key`. -/
theorem authM5Exp_g3_5_send_eq (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    authM5Exp .g3_5_send S P A = authFixedExpG3_5_1Key S P A := by
  rw [authFixedExpG3_5_1Key, authFixedExpAtStage_eq_authKoskExpAtStage1Key .g3_5 S P A rfl]
  unfold authM5Exp authM5ExpWith authKoskExpAtStage1Key finalizeAuthM5
  apply bind_congr; intro secb
  have hsim := _root_.Proofs.SignalPqxdh.Security.map_proj_simulateQ
    AuthM5State.hyb
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
      pqxdhAuthM5Impl1Key .g3_5_send true S P)
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthHybridState S) ProbComp) +
      pqxdhAuthHybridKoskImpl1Key .g3_5 true true S P)
    (fun q mst => by
      cases q with
      | inl uq => simp [QueryImpl.liftTarget, StateT.run_monadLift, Prod.map]
      | inr gq => exact map_hyb_pqxdhAuthM5Impl1Key_g3_5_send S P gq mst)
    A.run (AuthM5State.empty S secb)
  dsimp only [AuthM5State.empty] at hsim ⊢
  rw [← hsim, bind_map_left]
  refine bind_congr fun x => ?_
  dsimp only [Prod.map, id_eq]
  simp only [Bool.true_and]

theorem authM5Adv_g3_5_send_eq (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    authM5Adv .g3_5_send S P A = authFixedAdvG3_5_1Key S P A := by
  unfold authM5Adv authFixedAdvG3_5_1Key
  rw [authM5Exp_g3_5_send_eq]

/-! ## Zero advantage at `.g5` with `checkAuth = false` -/

/-- Erase `secb` to `false` in `AuthM5State S`. -/
@[expose] def clearSecbM5 {S : Setup} (mst : AuthM5State S) : AuthM5State S :=
  { mst with hyb := { mst.hyb with base := { mst.hyb.base with secb := false } } }

private theorem map_clearSecb_base (S : Setup) (P : Primitives)
    (q : AuthQuery S) (st : AuthState S)
    (hq : match q with
      | .sendOPK _ _ _ _ _ | .sendNoOPK _ _ _ _ _ | .recvOPK _ _ _ _ | .recvNoOPK _ _ _ _ => False
      | _ => True) :
    Prod.map id (fun s : AuthState S => { s with secb := false }) <$>
      (pqxdhAuthImpl1KeyG true false S P q).run st =
    (pqxdhAuthImpl1KeyG true false S P q).run { st with secb := false } := by
  unfold pqxdhAuthImpl1KeyG
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim hq
  | registerKey sk =>
    dsimp only; cases registerAdvKey P st.advKeys sk <;>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure, Prod.map, id_eq]
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, map_bind, map_pure]
    repeat' (first | split_ifs | split)
    all_goals (
      try simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind]
      repeat' (refine bind_congr fun _ => ?_)
      simp [Prod.map])

private theorem map_clearSecbM5_authM5SendStep_g5 (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) :
    Prod.map id clearSecbM5 <$> authM5SendStep .g5 S P sid u bundle m0 m1 mst =
      authM5SendStep .g5 S P sid u bundle m0 m1 (clearSecbM5 mst) := by
  unfold authM5SendStep
  dsimp only [clearSecbM5, AuthM5Stage.idealFreshAead, AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.idealMkSend]
  simp only [Bool.and_true, ↓reduceIte, ite_self]
  iterate 2 (refine map_ite_eq _ _ _ _ _ _ (by simp [Prod.map, clearSecbM5]) ?_)
  cases mst.hyb.base.principals.find? _ with | none => simp [Prod.map, clearSecbM5] | some _ =>
  dsimp only; iterate 2 (refine map_ite_eq _ _ _ _ _ _ (by simp [Prod.map, clearSecbM5]) ?_)
  iterate 4 (rw [map_bind]; refine bind_congr fun _ => ?_)
  refine map_ite_eq _ _ _ _ _ _ (by simp [Prod.map, clearSecbM5]) ?_
  cases P.kemEncaps bundle.pqspkB _ with | none => simp [Prod.map, clearSecbM5] | some _ =>
  dsimp only
  cases ((match findHonestPrincipal P mst.hyb.base.principals bundle.ikB with
      | some (_, pEntry) => !pEntry.corrupted | none => false) ||
    ((findHonestPrincipal P mst.hyb.base.principals bundle.ikB).isSome &&
      checkBundleSpkHonIdeal P mst.hyb.base.principals mst.hyb.base.spkBundles bundle &&
      (checkBundleProvenanceExact P mst.hyb.base.principals mst.hyb.base.spkBundles mst.hyb.base.opkEntries bundle).2.2))
  on_goal 1 => simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]; iterate 2 (rw [map_bind]; refine bind_congr fun _ => ?_)
  on_goal 2 => simp only [↓reduceIte, pure_bind]; iterate 5 (rw [map_bind]; refine bind_congr fun _ => ?_)
  all_goals
    cases P.spqrInitSend _ _ with | none => simp [Prod.map, clearSecbM5] | some _ =>
    try (rw [map_bind]; refine bind_congr fun _ => ?_)
    unfold finishAuthM5Send; dsimp only
    cases (findHonestPrincipal P mst.hyb.base.principals bundle.ikB).isSome <;>
      simp only [map_pure, Prod.map, id_eq, clearSecbM5, Bool.false_eq_true, ↓reduceIte]

private theorem map_clearSecbM5_pqxdhAuthM5Impl1Key_g5 (S : Setup) (P : Primitives)
    (q : AuthQuery S) (mst : AuthM5State S) :
    Prod.map id clearSecbM5 <$> (pqxdhAuthM5Impl1Key .g5 false S P q).run mst =
      (pqxdhAuthM5Impl1Key .g5 false S P q).run (clearSecbM5 mst) := by
  change Prod.map id clearSecbM5 <$> authM5Step .g5 false S P q mst = authM5Step .g5 false S P q (clearSecbM5 mst)
  unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split; · simp [Prod.map]
    exact map_clearSecbM5_authM5SendStep_g5 S P _ u bundle m0 m1 mst
  | recvOPK k j ol msg | recvNoOPK k j ol msg =>
    unfold clearSecbM5; dsimp only; iterate 3 (split; · simp [Prod.map])
    cases mst.hyb.base.principals.find? _ with | none => simp [Prod.map] | some _ =>
    cases mst.hyb.base.spkBundles.find? _ with | none => simp [Prod.map] | some pb =>
    try (cases mst.hyb.base.opkEntries.find? _ with | none => simp [Prod.map] | some _ => ?_)
    dsimp only; repeat (split; · simp [Prod.map])
    cases P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with | none => simp [Prod.map] | some _ =>
    rw [map_bind]; refine bind_congr fun ⟨res?, _, _, _, _⟩ => ?_
    dsimp only [finishAuthM5RecvOPK, finishAuthM5RecvNoOPK]
    cases res? with | none => simp [Prod.map] | some _ =>
    dsimp only; cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
    | none => simp [Prod.map]
    | some ps => dsimp only; cases ps.2.corrupted <;> simp [Prod.map]
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    dsimp only [clearSecbM5]
    rw [← map_clearSecb_base S P _ mst.hyb.base trivial, bind_map_left, map_bind]
    exact bind_congr fun _ => by simp only [map_pure, Prod.map, id_eq, clearSecbM5]

/-- Ideal branch of `.g5` (`checkAuth = false`), independent of `secb`. -/
@[expose] def authM5IdealBranch (S : Setup) (P : Primitives) (A : AuthAdversary S) : ProbComp Bool := do
  let initSt := AuthM5State.empty S false
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
    pqxdhAuthM5Impl1Key .g5 false S P
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  let allChallengedClean := finalSt.hyb.base.sessions.all (fun s =>
    !s.challenged || authInitCorruptionClause P true finalSt.hyb.base.principals s)
  if hasEcPkCollisionAuth P finalSt.hyb || hasBadSigAuth finalSt.hyb ||
     hasKemPkCollisionAuth finalSt.hyb || hasBadKemShCrAuth P finalSt.hyb ||
     !allChallengedClean then
    $ᵗ Bool
  else
    return b'

private theorem evalDist_uniformBool_beq (secb : Bool) :
    𝒟[do let z ← $ᵗ Bool; pure (secb == z)] = 𝒟[$ᵗ Bool] := by
  cases secb
  · simpa using ProbComp.evalDist_bind_not_uniformBool (fun z => (pure z : ProbComp Bool))
  · simp

theorem evalDist_authM5ExpWith_g5_false (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    𝒟[authM5ExpWith .g5 false S P A] =
      𝒟[do let secb ← $ᵗ Bool; let z ← authM5IdealBranch S P A; return (secb == z)] := by
  unfold authM5ExpWith authM5IdealBranch finalizeAuthM5
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  have hsim := _root_.Proofs.SignalPqxdh.Security.map_proj_simulateQ
    clearSecbM5
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
      pqxdhAuthM5Impl1Key .g5 false S P)
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
      pqxdhAuthM5Impl1Key .g5 false S P)
    (fun q mst => by
      cases q with
      | inl _ => simp [QueryImpl.liftTarget, StateT.run_monadLift, Prod.map]
      | inr gq => exact map_clearSecbM5_pqxdhAuthM5Impl1Key_g5 S P gq mst)
    A.run (AuthM5State.empty S secb)
  have hinit : clearSecbM5 (AuthM5State.empty S secb) = AuthM5State.empty S false := rfl
  rw [hinit] at hsim
  dsimp only
  rw [← hsim, bind_map_left, bind_assoc]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun x _ => ?_
  rcases x with ⟨b', st⟩
  simp only [Prod.map, id_eq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hIf : ∀ (a c : Bool),
      𝒟[if a = true then $ᵗ Bool else if !c = true then $ᵗ Bool else pure (b' == secb)] =
      𝒟[(if (a || !c) = true then $ᵗ Bool else pure b') >>= fun z => pure (secb == z)] := fun a c => by
    cases a <;> cases c
    · simp only [Bool.false_or, Bool.not_false, Bool.false_eq_true, ↓reduceIte]; exact (evalDist_uniformBool_beq secb).symm
    · simp only [Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
      congr 1; cases b' <;> cases secb <;> rfl
    · simp only [Bool.true_or, ↓reduceIte]; exact (evalDist_uniformBool_beq secb).symm
    · simp only [Bool.true_or, ↓reduceIte]; exact (evalDist_uniformBool_beq secb).symm
  exact hIf _ _

theorem authM5Adv_g5_noAuth_eq_zero (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    (𝒟[authM5ExpWith .g5 false S P A].boolBias).toReal = 0 := by
  rw [evalDist_authM5ExpWith_g5_false]
  have hIf :
      (do let secb ← $ᵗ Bool; let z ← authM5IdealBranch S P A; return (secb == z)) =
      (do let secb ← $ᵗ Bool
          let z ← if secb then authM5IdealBranch S P A else authM5IdealBranch S P A
          return (secb == z)) := by
    apply bind_congr; intro secb; cases secb <;> rfl
  rw [hIf, evalDist_boolBias_bind_uniformBool, Measure.boolDist_self, ENNReal.toReal_zero]

end Proofs.SignalPqxdh.Security

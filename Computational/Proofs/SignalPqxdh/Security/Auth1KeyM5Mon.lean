/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5BadRootRecvC -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5G4ToG5 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthPrfHmacHB -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.CollisionsB
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5 `G3.8_send → G4_fn` Up-to-Bad Coupling & Branch A / B Monitors

Defines the lightweight Branch-A forgery monitor (`runAuthM5MonA`) and the `unifCutoff`-parameterised
Branch-B no-hit forgery monitor (`runAuthM5MonB unifCutoff`), and proves the 6-way simultaneous
up-to-bad coupling `authM5_g3_8_to_monA_monB_le`:

```
|authM5Adv .g3_8_send S P A.1 - authM5Adv .g4_fn S P A.1| ≤
  2 * N_spk_tot * N_id * GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A) +
  2 * N_recv_tot * (q_roRoot + N_sess_tot) / 2^256 +
  2 * Pr[runAuthM5MonA S P A.1] +
  2 * Pr[runAuthM5MonB 0 S P A.1].
```
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## Section 1: Branch-A monitor (`runAuthM5MonA`) and Branch-B monitor (`runAuthM5MonB`) -/

/-- State for the Branch-A forgery monitor (`.g4_fn` responses + passive `mkSaltCache` update on
    Case A2 + sticky `forgedA`). -/
structure AuthM5MonAState (S : Setup) where
  mst     : AuthM5State S
  forgedA : Bool := false

@[expose] def AuthM5MonAState.empty (S : Setup) (secb : Bool) : AuthM5MonAState S :=
  { mst := AuthM5State.empty S secb }

/-- Receive schedule for `AuthM5MonAState`: mirrors `.g4_fn` responses, updates `mkSaltCache` on
    Case A2 identically to `.g3_8_send`, and flags any Case A1 non-replay or Case A2 forgery. -/
@[expose] def evalAuthM5MonARecvSchedule {S : Setup} (P : Primitives)
    (mst : AuthM5State S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    ProbComp (AuthM5RecvScheduleRes S × Bool) := do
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
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), false)
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? then
          if ad == s.ad && msg.aeadCt == s.aeadCt then
            return ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
              st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), false)
          else
            let fA := (P.aeadDec s.deriveMessageKeys ad msg.aeadCt).isSome
            return ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache), fA)
        else
          let (mk, mkSaltCache') ←
            evalMkSaltCache mst.mkSaltCache s.sid (effectiveHkdfSaltBytes spqrSalt?)
          let fA := (P.aeadDec mk ad msg.aeadCt).isSome
          return ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mkSaltCache'), fA)
    else
      let (_, irc') ← evalIdealRootCache mst.idealRootCache s.sid dhRatchet
      return ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache), false)
  | none =>
    let (drKey, roCache') ← evalHkdfOrRo true P st.roCache secrets
    let ((rk1, ck1_0), rootRoCache') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
    if isUncorruptedHonestSender then
      return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), false)
    else
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), false)
      | some (_pqrStB, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk ad msg.aeadCt with
        | none =>
          return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), false)
        | some pt =>
          return ((some (drKey, rk1, ck1_1, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache), false)

@[expose] def authM5MonAStep (S : Setup) (P : Primitives) (q : AuthQuery S)
    (mSt : AuthM5MonAState S) : ProbComp (AuthResponse × AuthM5MonAState S) := do
  let mst := mSt.mst
  let hst := mst.hyb
  let st := hst.base
  match q with
  | .recvOPK k j o msg =>
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, mSt)
    if st.usedRecvOPK.contains (k.val, j.val, o.val) then return (.noneResp, mSt)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, mSt)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, mSt)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, mSt)
    let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
      | return (.noneResp, mSt)
    if oEntry.consumed then return (.noneResp, mSt)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
      return (.noneResp, mSt)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, mSt)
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
    let (schedRes, fA) ←
      evalAuthM5MonARecvSchedule P mstDec kEntry bEntry (some oEntry.opkPk) secrets msg
    let (resp, mst') :=
      finishAuthM5RecvOPK false P k j o kEntry bEntry oEntry usedTriples' msg hstDec schedRes
    return (resp, { mst := mst', forgedA := mSt.forgedA || fA })
  | .recvNoOPK k j l msg =>
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == none &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, mSt)
    if st.usedRecvNoOPK.contains (k.val, j.val, l.val) then return (.noneResp, mSt)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, mSt)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, mSt)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, mSt)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
      return (.noneResp, mSt)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, mSt)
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
    let (schedRes, fA) ←
      evalAuthM5MonARecvSchedule P mstDec kEntry bEntry none secrets msg
    let (resp, mst') :=
      finishAuthM5RecvNoOPK false P k j l kEntry bEntry usedTriples' msg hstDec schedRes
    return (resp, { mst := mst', forgedA := mSt.forgedA || fA })
  | q_other =>
    let (resp, mst') ← authM5Step .g4_fn false S P q_other mst
    return (resp, { mSt with mst := mst' })

@[expose] def pqxdhAuthM5MonAImpl (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5MonAState S) ProbComp) :=
  fun q => StateT.mk (authM5MonAStep S P q)

@[expose] def runAuthM5MonA (S : Setup) (P : Primitives) (A : AuthAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonAState S) ProbComp) +
    pqxdhAuthM5MonAImpl S P
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5MonAState.empty S secb)
  return finalSt.forgedA

/-- State for the Branch-B no-hit forgery monitor, parameterised by `unifCutoff` (ideal sends with
    `sendCount < unifCutoff` replace the 8-byte AEAD tag with uniform `t.take 8`). -/
structure AuthM5MonBState (S : Setup) where
  mst           : AuthM5State S
  sendCount     : ℕ := 0
  recvCount     : ℕ := 0
  nonB2RootKeys : List Bytes := []
  forgedBNoHit  : Bool := false

@[expose] def AuthM5MonBState.empty (S : Setup) (secb : Bool) : AuthM5MonBState S :=
  { mst := AuthM5State.empty S secb }

/-- Send step for `AuthM5MonBState`: replaces ideal-send AEAD tags with `t.take 8` when
    `bSt.sendCount < unifCutoff`, records `drKey.rootKey` in `nonB2RootKeys` on non-ideal sends,
    and increments `sendCount` on every send call. -/
@[expose] def authM5MonBSendStep (unifCutoff : ℕ) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bSt : AuthM5MonBState S) : ProbComp (AuthResponse × AuthM5MonBState S) := do
  let mst := bSt.mst
  let hst := mst.hyb
  let st := hst.base
  let bBump : AuthM5MonBState S := { bSt with sendCount := bSt.sendCount + 1 }
  if m0.length != m1.length then return (.noneResp, bBump)
  if st.usedSendSessions.contains sid then return (.noneResp, bBump)
  let some (_, uEntry) := st.principals.find? (fun (idx, _) => idx == u.val)
    | return (.noneResp, bBump)
  let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
  let isFreshPeer : Bool :=
    match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted
    | none             => false
  if !isFreshPeer && m0 != m1 then return (.noneResp, bBump)
  let msgPlain := if isFreshPeer then (if st.secb then m1 else m0) else m0
  if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then
    return (.noneResp, bBump)
  let ekASk ← sampleScalar32
  let kemCoins ← sampleCoins32
  let ephASk ← sampleScalar32
  let spqrCoins ← sampleCoins32
  let sigPkB := resolveSigPk P st.principals bundle.ikB
  if !(P.sigVerify sigPkB (encodeEC bundle.spkB) bundle.spkSig &&
       P.sigVerify sigPkB (encodeKEM bundle.pqspkB) bundle.pqspkSig) then
    return (.noneResp, bBump)
  let some (ss, kemCt) := P.kemEncaps bundle.pqspkB kemCoins
    | return (.noneResp, bBump)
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
    if isIdealSend then do
      let r ← sampleBytes32
      let c ← sampleBytes32
      pure ((r, c), st.rootRoCache)
    else
      evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
  let nonB2' := if isIdealSend then bSt.nonB2RootKeys else drKey.rootKey :: bSt.nonB2RootKeys
  let mstPersisted : AuthM5State S :=
    { mst with hyb := { hst with base := { st with roCache := roCache', rootRoCache := rootRoCache' } } }
  let (mkSeed, ck1_1) ←
    if isIdealSend then do
      let ms ← sampleBytes32
      let cn ← sampleBytes32
      pure (ms, cn)
    else
      pure (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)
  let some (_pqrStA, spqrSalt?, pqRatchetMsg) := P.spqrInitSend drKey.pqrKey spqrCoins
    | return (.noneResp, { bBump with mst := mstPersisted, nonB2RootKeys := nonB2' })
  let deriveMessageKeys ←
    if isIdealSend then sampleMessageKeys80 else pure (P.deriveMsgKeys mkSeed spqrSalt?)
  let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
  let ct0 := P.aeadEnc deriveMessageKeys ad msgPlain
  let aeadCt ←
    if isIdealSend && bSt.sendCount < unifCutoff then do
      let t ← sampleBytes32
      pure (etmBody ct0 ++ t.take 8)
    else
      pure ct0
  let (resp, mst') := finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
    ekASk ekAPk ss kemCt ephASk ephAPk spkHon opkHon pqspkHon
    drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg deriveMessageKeys ad aeadCt msgPlain
    roCache' rootRoCache' mst
  return (resp, { bBump with mst := mst', nonB2RootKeys := nonB2' })

/-- Receive schedule for `AuthM5MonBState`: mirrors `.g4_fn` responses and sets `fB = true` on any
    Branch-B1 forgery or Branch-B2 forgery with `drKey.rootKey ∉ nonB2RootKeys`. -/
@[expose] def evalAuthM5MonBRecvSchedule {S : Setup} (P : Primitives)
    (bSt : AuthM5MonBState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    ProbComp (AuthM5RecvScheduleRes S × List Bytes × Bool) := do
  let mst := bSt.mst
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
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
          bSt.nonB2RootKeys, false)
      | some (_pqrStB, spqrSalt?) =>
        if sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt then
          return ((some (drKey, s.rk1, s.ck1_1, s.msgPlain),
            st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, false)
        else
          return ((none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache),
            bSt.nonB2RootKeys, false)
    else
      let ((_, ck1_0), irc') ← evalIdealRootCache mst.idealRootCache s.sid dhRatchet
      let fB : Bool :=
        match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
        | none => false
        | some (_, spqrSalt?) =>
          (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt).isSome
      return ((none, st.roCache, st.rootRoCache, irc', mst.mkSaltCache),
        bSt.nonB2RootKeys, fB)
  | none =>
    let (drKey, roCache') ← evalHkdfOrRo true P st.roCache secrets
    let ((rk1, ck1_0), rootRoCache') ← evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
    if isUncorruptedHonestSender then
      let fB : Bool :=
        if bSt.nonB2RootKeys.contains drKey.rootKey then false
        else
          match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
          | none => false
          | some (_, spqrSalt?) =>
            (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt).isSome
      return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
        bSt.nonB2RootKeys, fB)
    else
      let nonB2' := drKey.rootKey :: bSt.nonB2RootKeys
      let mkSeed := P.chainKdfSeed ck1_0
      let ck1_1 := P.chainKdfNext ck1_0
      match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
          nonB2', false)
      | some (_pqrStB, spqrSalt?) =>
        let mk := P.deriveMsgKeys mkSeed spqrSalt?
        match P.aeadDec mk ad msg.aeadCt with
        | none =>
          return ((none, roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', false)
        | some pt =>
          return ((some (drKey, rk1, ck1_1, pt),
            roCache', rootRoCache', mst.idealRootCache, mst.mkSaltCache),
            nonB2', false)

@[expose] def authM5MonBStep (unifCutoff : ℕ) (S : Setup) (P : Primitives) (q : AuthQuery S)
    (bSt : AuthM5MonBState S) : ProbComp (AuthResponse × AuthM5MonBState S) := do
  let mst := bSt.mst
  let hst := mst.hyb
  let st := hst.base
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then return (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
    authM5MonBSendStep unifCutoff S P (.sendOPK u i) u bundle m0 m1 bSt
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then return (.noneResp, { bSt with sendCount := bSt.sendCount + 1 })
    authM5MonBSendStep unifCutoff S P (.sendNoOPK u i) u bundle m0 m1 bSt
  | .recvOPK k j o msg =>
    let bBump : AuthM5MonBState S := { bSt with recvCount := bSt.recvCount + 1 }
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == some (UInt32.ofNat o.val) &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, bBump)
    if st.usedRecvOPK.contains (k.val, j.val, o.val) then return (.noneResp, bBump)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, bBump)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, bBump)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, bBump)
    let some (_, oEntry) := st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val))
      | return (.noneResp, bBump)
    if oEntry.consumed then return (.noneResp, bBump)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
      return (.noneResp, bBump)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, bBump)
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
    }
    let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
    let bDec : AuthM5MonBState S := { bSt with mst := { mst with hyb := hstDec } }
    let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
    let dh4 := P.x25519 oEntry.opkSk msg.hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 (some dh4) ss
    let (schedRes, nonB2', fB) ←
      evalAuthM5MonBRecvSchedule P bDec kEntry bEntry (some oEntry.opkPk) secrets msg
    let (resp, mst') :=
      finishAuthM5RecvOPK false P k j o kEntry bEntry oEntry usedTriples' msg hstDec schedRes
    return (resp,
      { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
        nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })
  | .recvNoOPK k j l msg =>
    let bBump : AuthM5MonBState S := { bSt with recvCount := bSt.recvCount + 1 }
    if !(msg.hdr.spkId == UInt32.ofNat j.val &&
         msg.hdr.pqspkId == UInt32.ofNat j.val &&
         msg.hdr.opkId? == none &&
         msg.hdr.ikAPk.length == 32 &&
         msg.hdr.ekAPk.length == 32 &&
         msg.ephAPk.length == 32) then
      return (.noneResp, bBump)
    if st.usedRecvNoOPK.contains (k.val, j.val, l.val) then return (.noneResp, bBump)
    if !koskSenderOk P st.principals st.advKeys msg.hdr.ikAPk then return (.noneResp, bBump)
    let some (_, kEntry) := st.principals.find? (fun (idx, _) => idx == k.val)
      | return (.noneResp, bBump)
    let some (_, bEntry) := st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      | return (.noneResp, bBump)
    let (replayOk, usedTriples') :=
      checkAndMarkKyberBaseKeySeen st.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
    if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
      return (.noneResp, bBump)
    let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (.noneResp, bBump)
    let rRec : _root_.SignalPqxdh.Security.RecvKemRecord := {
      k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
      pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss
    }
    let hstDec := { hst with recvKemRecs := rRec :: hst.recvKemRecs }
    let bDec : AuthM5MonBState S := { bSt with mst := { mst with hyb := hstDec } }
    let dh1 := P.x25519 bEntry.spkSk msg.hdr.ikAPk
    let dh2 := P.x25519 kEntry.secIKA0 msg.hdr.ekAPk
    let dh3 := P.x25519 bEntry.spkSk msg.hdr.ekAPk
    let secrets := buildSecrets dh1 dh2 dh3 none ss
    let (schedRes, nonB2', fB) ←
      evalAuthM5MonBRecvSchedule P bDec kEntry bEntry none secrets msg
    let (resp, mst') :=
      finishAuthM5RecvNoOPK false P k j l kEntry bEntry usedTriples' msg hstDec schedRes
    return (resp,
      { mst := mst', sendCount := bSt.sendCount, recvCount := bSt.recvCount + 1,
        nonB2RootKeys := nonB2', forgedBNoHit := bSt.forgedBNoHit || fB })
  | .roRootQuery rk dh =>
    let (resp, mst') ← authM5Step .g4_fn false S P (.roRootQuery rk dh) mst
    return (resp, { bSt with mst := mst', nonB2RootKeys := rk :: bSt.nonB2RootKeys })
  | q_other =>
    let (resp, mst') ← authM5Step .g4_fn false S P q_other mst
    return (resp, { bSt with mst := mst' })

@[expose] def pqxdhAuthM5MonBImpl (unifCutoff : ℕ) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthM5MonBState S) ProbComp) :=
  fun q => StateT.mk (authM5MonBStep unifCutoff S P q)

@[expose] def runAuthM5MonB (unifCutoff : ℕ) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ProbComp Bool := do
  let secb ← $ᵗ Bool
  let impl :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5MonBState S) ProbComp) +
    pqxdhAuthM5MonBImpl unifCutoff S P
  let (_, finalSt) ← (simulateQ impl A.run).run (AuthM5MonBState.empty S secb)
  return finalSt.forgedBNoHit

/-! ## Section 2: Helper measure inequalities, stickiness, and `ValidIdealAeadM5` -/

private theorem evalDist_bind_true_eq_probExpect_m {α : Type} (mx : ProbComp α)
    (f : α → ProbComp Bool) :
    𝒟[mx >>= f] {true} = probExpect mx (fun a => 𝒟[f a] {true}) := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
    Measurable.of_discrete.aemeasurable]
  rfl

private theorem evalDist_bind_true_le_sum5 {α : Type} (mx : ProbComp α)
    (f g h1 h2 h3 h4 : α → ProbComp Bool)
    (h : ∀ a ∈ support mx,
      𝒟[f a] {true} ≤
        𝒟[g a] {true} + 𝒟[h1 a] {true} + 𝒟[h2 a] {true} + 𝒟[h3 a] {true} + 𝒟[h4 a] {true}) :
    𝒟[mx >>= f] {true} ≤
      𝒟[mx >>= g] {true} + 𝒟[mx >>= h1] {true} + 𝒟[mx >>= h2] {true} +
      𝒟[mx >>= h3] {true} + 𝒟[mx >>= h4] {true} := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  simp_rw [evalDist_bind_true_eq_probExpect_m]
  have hAdd : ∀ p q : α → ℝ≥0∞, probExpect mx (fun a => p a + q a) = probExpect mx p + probExpect mx q :=
    fun _ _ => lintegral_add_left Measurable.of_discrete _
  refine (probExpect_mono_of_support mx _ _ h).trans_eq ?_
  rw [hAdd, hAdd, hAdd, hAdd]

private theorem evalDist_const_bind_eq {α : Type} (mx : ProbComp α) (b : ProbComp Bool) :
    𝒟[mx >>= fun _ => b] {true} = 𝒟[b] {true} :=
  congrArg (fun μ => μ {true}) (OracleComp.evalDist_bind_const mx b)

private theorem evalDist_bind_true_eq_const_of_support {α : Type} (c : ℝ≥0∞)
    (mx : ProbComp α) (f : α → ProbComp Bool) (h : ∀ a ∈ support mx, 𝒟[f a] {true} = c) :
    𝒟[mx >>= f] {true} = c := by
  rw [evalDist_bind_true_eq_probExpect_m]
  exact le_antisymm (probExpect_const_le_of_support mx _ _ (fun a ha => le_of_eq (h a ha)))
    ((probExpect_const mx c).symm.trans_le (probExpect_mono_of_support mx _ _ (fun a ha => by rw [h a ha])))

private theorem evalDist_unifBool_true :
    𝒟[($ᵗ Bool : ProbComp Bool)] {true} = (2 : ℝ≥0∞)⁻¹ := by
  simp [SampleableType.evalDist_uniformSample_singleton]

private theorem if_bind_comm_m {α : Type} (dir : Bool) (mx : ProbComp α)
    (f g : α → ProbComp Bool) :
    (if dir then mx >>= f else mx >>= g) = (mx >>= fun a => if dir then f a else g a) := by
  cases dir <;> rfl

private theorem sub_ite_one_m (Q : Prop) [Decidable Q] (n : ℕ) :
    (n - if Q then 1 else 0) = if Q then n - 1 else n := by
  split_ifs <;> omega

private theorem le_sum5_0 {x a b c d e : ℝ≥0∞} (h : x ≤ a) : x ≤ a + b + c + d + e :=
  h.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))

private theorem le_sum5_1 {x a b c d e : ℝ≥0∞} (h : x ≤ b) : x ≤ a + b + c + d + e :=
  h.trans (le_add_self.trans (le_self_add.trans (le_self_add.trans le_self_add)))

private theorem le_sum5_2 {x a b c d e : ℝ≥0∞} (h : x ≤ c) : x ≤ a + b + c + d + e :=
  h.trans (le_add_self.trans (le_self_add.trans le_self_add))

private theorem le_sum5_3 {x a b c d e : ℝ≥0∞} (h : x ≤ d) : x ≤ a + b + c + d + e :=
  h.trans (le_add_self.trans le_self_add)

private theorem le_sum5_4 {x a b c d e : ℝ≥0∞} (h : x ≤ e) : x ≤ a + b + c + d + e :=
  le_add_of_nonneg_of_le zero_le h

private theorem mem_support_ite_iff {α : Type} {c : Bool} {a b : ProbComp α} {x : α}
    (h : x ∈ support (if c then a else b)) :
    (c = true ∧ x ∈ support a) ∨ (c = false ∧ x ∈ support b) := by
  cases c <;> simp_all

private theorem mem_support_ite_elim {α : Type} {c : Bool} {t e : ProbComp α} {y : α}
    (h : y ∈ support (if c then t else e)) : y ∈ support t ∨ y ∈ support e :=
  (mem_support_ite_iff h).imp And.right And.right

private abbrev simRun {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + spec) α) (st : σ) : ProbComp (α × σ) :=
  (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl) oa).run st

private abbrev addRK {S : Setup} (h : AuthHybridState S)
    (r : _root_.SignalPqxdh.Security.RecvKemRecord) : AuthHybridState S :=
  { h with recvKemRecs := r :: h.recvKemRecs }

private theorem simRun_query_inl {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (uq : ℕ)
    (mx : (unifSpec + spec).Range (.inl uq) → OracleComp (unifSpec + spec) α) (st : σ) :
    simRun impl (liftM (OracleSpec.query (Sum.inl uq)) >>= mx) st =
      (($ᵗ Fin (uq + 1)) >>= fun u => simRun impl (mx u) st) := by
  simp only [simRun, simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
    OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map,
    QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply,
    bind_assoc, pure_bind]; rfl

private theorem simRun_query_inr {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (gq : ι)
    (mx : (unifSpec + spec).Range (.inr gq) → OracleComp (unifSpec + spec) α) (st : σ) :
    simRun impl (liftM (OracleSpec.query (Sum.inr gq)) >>= mx) st =
      ((impl gq).run st >>= fun x => simRun impl (mx x.1) x.2) := by
  simp only [simRun, simulateQ_bind, StateT.run_bind, simulateQ_query, QueryImpl.add_apply,
    OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map]; rfl

/-- Generic sticky-invariant evaluation theorem for `simulateQ`. -/
private theorem evalDist_simulateQ_const_of_inv {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (I : σ → Prop)
    (post : α × σ → ProbComp Bool) (c : ℝ≥0∞)
    (hStep : ∀ gq st, I st → ∀ x ∈ support ((impl gq).run st), I x.2)
    (hPost : ∀ a st, I st → 𝒟[post (a, st)] {true} = c) :
    ∀ (oa : OracleComp (unifSpec + spec) α) (st : σ), I st →
      𝒟[simRun impl oa st >>= post] {true} = c := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro st hI; rw [simRun, simulateQ_pure, StateT.run_pure, pure_bind]; exact hPost a st hI
  | query_bind t mx ih =>
    intro st hI
    rcases t with uq | gq
    · rw [simRun_query_inl, bind_assoc]
      exact evalDist_bind_true_eq_const_of_support c _ _ (fun u _ => ih u st hI)
    · rw [simRun_query_inr, bind_assoc]
      exact evalDist_bind_true_eq_const_of_support c _ _ (fun x hx =>
        ih x.1 x.2 (hStep gq st hI x hx))

private def ValidIdealAeadM5 {S : Setup} (P : Primitives) (hst : AuthHybridState S) : Prop :=
  ∀ s ∈ hst.idealSessions, s.aeadCt = P.aeadEnc s.deriveMessageKeys s.ad s.msgPlain

private theorem authM5State_ext {S : Setup} {a b : AuthM5State S}
    (h1 : a.hyb = b.hyb) (h2 : a.idealRootCache = b.idealRootCache)
    (h3 : a.mkSaltCache = b.mkSaltCache) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

private theorem forgedA_mono_step {S : Setup} (P : Primitives) (q : AuthQuery S)
    (mSt : AuthM5MonAState S) (hF : mSt.forgedA = true) :
    ∀ x ∈ support (authM5MonAStep S P q mSt), x.2.forgedA = true := by
  intro x hx
  cases q with
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    unfold authM5MonAStep at hx; dsimp only at hx
    repeat first
      | (rcases mem_support_ite_elim hx with h | hx; · rw [mem_support_pure_iff] at h; rw [h]; exact hF)
      | (split at hx; swap; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF)
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    rw [mem_support_pure_iff] at hx; rw [hx]; simp [hF]
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | initPrin _ | corruptIK _ | genSPK _ _
    | genOPK _ _ _ | registerKey _ | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold authM5MonAStep at hx; dsimp only at hx
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    rw [mem_support_pure_iff] at hx; rw [hx]; exact hF

private theorem forgedBNoHit_mono_sendStep {S : Setup} (unifCutoff : ℕ) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bSt : AuthM5MonBState S) (hF : bSt.forgedBNoHit = true) :
    ∀ x ∈ support (authM5MonBSendStep unifCutoff S P sid u bundle m0 m1 bSt),
      x.2.forgedBNoHit = true := by
  intro x hx
  unfold authM5MonBSendStep at hx; dsimp only at hx
  repeat first
    | (rcases mem_support_ite_elim hx with h | hx; · rw [mem_support_pure_iff] at h; rw [h]; exact hF)
    | (split at hx; swap; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF)
  simp only [MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨_, _, _, _, _, _, _, _, hx⟩
  rcases mem_support_ite_elim hx with h | hx
  · rw [mem_support_pure_iff] at h; rw [h]; exact hF
  cases hKem : P.kemEncaps bundle.pqspkB _ with
  | none => rw [hKem, mem_support_pure_iff] at hx; rw [hx]; exact hF
  | some sc =>
    rw [hKem] at hx; dsimp only at hx
    rcases mem_support_ite_iff hx with ⟨hId, hx⟩ | ⟨hId, hx⟩
    · simp only [hId, Bool.true_and, ↓reduceIte, pure_bind, MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨dk, _, _, _, _, _, _, _, _, _, hx⟩
      cases hSpqr : P.spqrInitSend dk.pqrKey _ with
      | none => rw [hSpqr, mem_support_pure_iff] at hx; rw [hx]; exact hF
      | some sp =>
        rw [hSpqr] at hx; dsimp only at hx; rw [MonadAttach.mem_support_bind] at hx
        rcases hx with ⟨_, _, hx⟩
        rcases mem_support_ite_elim hx with hx | hx
        · simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
          rcases hx with ⟨_, _, rfl⟩; exact hF
        · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF
    · simp only [hId, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind,
        MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨⟨dk, _⟩, _, _, _, hx⟩
      cases hSpqr : P.spqrInitSend dk.pqrKey _ with
      | none => rw [hSpqr, mem_support_pure_iff] at hx; rw [hx]; exact hF
      | some sp => rw [hSpqr] at hx; dsimp only at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hF

private theorem forgedBNoHit_mono_step {S : Setup} (unifCutoff : ℕ) (P : Primitives)
    (q : AuthQuery S) (bSt : AuthM5MonBState S) (hF : bSt.forgedBNoHit = true) :
    ∀ x ∈ support (authM5MonBStep unifCutoff S P q bSt), x.2.forgedBNoHit = true := by
  intro x hx
  cases q with
  | sendOPK _ _ bundle m0 m1 | sendNoOPK _ _ bundle m0 m1 =>
    unfold authM5MonBStep at hx; dsimp only at hx
    rcases mem_support_ite_elim hx with h | h
    · rw [mem_support_pure_iff] at h; rw [h]; exact hF
    · exact forgedBNoHit_mono_sendStep unifCutoff P _ _ bundle m0 m1 bSt hF x h
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    unfold authM5MonBStep at hx; dsimp only at hx
    repeat first
      | (rcases mem_support_ite_elim hx with h | hx; · rw [mem_support_pure_iff] at h; rw [h]; exact hF)
      | (split at hx; swap; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hF)
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    rw [mem_support_pure_iff] at hx; rw [hx]; simp [hF]
  | roRootQuery _ _ | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
    | registerKey _ | roQuery _ | revealDhSecrets =>
    unfold authM5MonBStep at hx; dsimp only at hx
    rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨_, _, hx⟩
    rw [mem_support_pure_iff] at hx; rw [hx]; exact hF

private theorem evalDist_b2_badDh1_eq_one {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
    (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S)
    (hT : OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT)
    (hRR : OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR)
    (hS : OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS)
    (hR : OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR)
    (hInv : AuthM5B2RunInv S b P remT remRR remS remR bs)
    (hDh : badAuthM5Dh1StrongLatched P b.q_total bs.tr = true) :
    𝒟[simRun (pqxdhAuthM5B2ImplCore false none sampleBytes32 S P) oa bs >>=
      fun p => pure (badAuthM5Dh1StrongLatched P b.q_total p.2.tr)] {true} = 1 :=
  evalDist_bind_true_eq_const_of_support 1 _ _ (fun y hy => by
    have hDhY := (simulateQ_authM5B2ImplCore_preserves_inv b P hP false none sampleBytes32 oa
      remT remRR remS remR bs hT hRR hS hR hInv y hy).2.2.2.1 hDh
    simp [hDhY])

/-- Any output state of `authM5SendStep` extends `mst.hyb` and preserves `ValidIdealAeadM5`. -/
private theorem authM5SendStep_ext_and_valid (stage : AuthM5Stage)
    (hRk : stage.idealRkSend = true) (hCk : stage.idealCkSend = true)
    (hMk : stage.idealMkSend = true) {S : Setup} (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) :
    ∀ x ∈ support (authM5SendStep stage S P sid u bundle m0 m1 mst),
      AuthHybridExtends P mst.hyb x.2.hyb ∧
      (ValidIdealAeadM5 P mst.hyb → ValidIdealAeadM5 P x.2.hyb) := by
  intro x hx
  have hRefl : AuthHybridExtends P mst.hyb mst.hyb ∧
      (ValidIdealAeadM5 P mst.hyb → ValidIdealAeadM5 P mst.hyb) :=
    ⟨AuthHybridExtends.refl P mst.hyb, id⟩
  have hReflRo : ∀ roC rrc,
      AuthHybridExtends P mst.hyb
        { mst.hyb with base := { mst.hyb.base with roCache := roC, rootRoCache := rrc } } ∧
      (ValidIdealAeadM5 P mst.hyb → ValidIdealAeadM5 P
        { mst.hyb with base := { mst.hyb.base with roCache := roC, rootRoCache := rrc } }) :=
    fun _ _ => ⟨⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
      List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩, id⟩
  unfold authM5SendStep at hx; dsimp only at hx
  repeat first
    | (rcases mem_support_ite_elim hx with h | hx; · rw [mem_support_pure_iff] at h; rw [h]; exact hRefl)
    | (split at hx; swap; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl)
  simp only [MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨_, _, _, _, _, _, _, _, hx⟩
  rcases mem_support_ite_elim hx with h | hx
  · rw [mem_support_pure_iff] at h; rw [h]; exact hRefl
  cases hKem : P.kemEncaps bundle.pqspkB _ with
  | none => rw [hKem, mem_support_pure_iff] at hx; rw [hx]; exact hRefl
  | some sc =>
    rw [hKem] at hx; dsimp only at hx
    have hFin : ∀ uE isF isId ek ekP ss ct eph ephP sH oH pH dk rk ck ms cn sq pq mk ad mp rc rrc,
        let res := finishAuthM5Send P sid uE
          (findHonestPrincipal P mst.hyb.base.principals bundle.ikB)
          isF isId bundle m0 m1 ek ekP ss ct eph ephP sH oH pH
          dk rk ck ms cn sq pq mk ad (P.aeadEnc mk ad mp) mp rc rrc mst
        AuthHybridExtends P mst.hyb res.2.hyb ∧
        (ValidIdealAeadM5 P mst.hyb → ValidIdealAeadM5 P res.2.hyb) := by
      intro _ _ isId _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      unfold finishAuthM5Send; dsimp only
      cases (findHonestPrincipal P mst.hyb.base.principals bundle.ikB).isSome <;>
      · refine ⟨⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
          List.Sublist.refl _, List.sublist_cons_self _ _, List.sublist_cons_self _ _,
          List.Sublist.refl _⟩, fun hV s hs => ?_⟩
        cases isId
        · exact hV s hs
        · rcases List.mem_cons.mp hs with rfl | hs'
          · rfl
          · exact hV s hs'
    rcases mem_support_ite_iff hx with ⟨hId, hx⟩ | ⟨hId, hx⟩
    · simp only [hId, hRk, hCk, hMk, Bool.true_and, ↓reduceIte, pure_bind,
        MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨dk, _, _, _, _, _, _, _, _, _, hx⟩
      cases hSpqr : P.spqrInitSend dk.pqrKey _ with
      | none => rw [hSpqr, mem_support_pure_iff] at hx; rw [hx]; exact hReflRo _ _
      | some sp =>
        rw [hSpqr] at hx; dsimp only at hx
        simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
        rcases hx with ⟨_, _, rfl⟩; exact hFin ..
    · simp only [hId, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind,
        MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨⟨dk, _⟩, _, _, _, hx⟩
      cases hSpqr : P.spqrInitSend dk.pqrKey _ with
      | none => rw [hSpqr, mem_support_pure_iff] at hx; rw [hx]; exact hReflRo _ _
      | some sp => rw [hSpqr] at hx; dsimp only at hx; rw [mem_support_pure_iff] at hx; rw [hx]; exact hFin ..

private theorem opkEntries_map_consumed_pow8 (P : Primitives)
    (entries : List ((ℕ × ℕ × ℕ) × OpkEntry)) (target : ℕ × ℕ × ℕ) :
    (entries.map (fun (idx, e) =>
      if idx == target then (idx, { e with consumed := true }) else (idx, e))).map
      (fun (_, e) => P.pow8 e.opkPk) =
    entries.map (fun (_, e) => P.pow8 e.opkPk) := by
  rw [List.map_map]
  exact List.map_congr_left (fun ⟨_, _⟩ _ => by dsimp only [Function.comp]; split_ifs <;> rfl)

private theorem authHybridExtends_of_eqs {S : Setup} {P : Primitives} {h1 h2 : AuthHybridState S}
    (hP : List.Sublist (h1.base.principals.map (fun (_, e) => P.pow8 e.ikAPk))
      (h2.base.principals.map (fun (_, e) => P.pow8 e.ikAPk)))
    (hS : List.Sublist h1.base.spkBundles h2.base.spkBundles)
    (hO : List.Sublist (h1.base.opkEntries.map (fun (_, e) => P.pow8 e.opkPk))
      (h2.base.opkEntries.map (fun (_, e) => P.pow8 e.opkPk)))
    (hSe : List.Sublist h1.base.sessions h2.base.sessions)
    (hI : List.Sublist h1.initKemRecs h2.initKemRecs)
    (hRe : List.Sublist h1.recvKemRecs h2.recvKemRecs) :
    AuthHybridExtends P h1 h2 :=
  ⟨hP, hS.map _, hO, hS.map _, hSe, hI, hRe⟩

private theorem finishAuthM5RecvOPK_props {S : Setup} (P : Primitives) (ch : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (kE : PrincipalEntry) (bE : SpkBundleEntry) (oE : OpkEntry)
    (usedT : List (ℕ × UInt32 × UInt32 × Bytes)) (msg : PreKeyMsg) (hst : AuthHybridState S)
    (res? : Option (DRKey × Bytes × Bytes × Bytes)) (rc rrc irc mkc mkc') :
    let f := finishAuthM5RecvOPK ch P k j o kE bE oE usedT msg hst (res?, rc, rrc, irc, mkc)
    let f' := finishAuthM5RecvOPK ch P k j o kE bE oE usedT msg hst (res?, rc, rrc, irc, mkc')
    f.1 = f'.1 ∧ f.2.hyb = f'.2.hyb ∧ f.2.idealRootCache = f'.2.idealRootCache ∧
    f.2.mkSaltCache = mkc ∧ f.2.hyb.idealSessions = hst.idealSessions ∧
    AuthHybridExtends P (finishAuthM5RecvOPK true P k j o kE bE oE usedT msg hst (none, rc, rrc, irc, mkc')).2.hyb f.2.hyb ∧
    AuthHybridExtends P hst f.2.hyb := by
  have hOpk := opkEntries_map_consumed_pow8 P hst.base.opkEntries (k.val, j.val, o.val)
  unfold finishAuthM5RecvOPK; dsimp only
  cases res? with
  | none =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, AuthHybridExtends.refl P _, ?_⟩
    exact authHybridExtends_of_eqs (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)
  | some tup =>
    rcases tup with ⟨_, _, _, _⟩; dsimp only
    cases findHonestPrincipal P hst.base.principals msg.hdr.ikAPk <;> (try dsimp only; split_ifs) <;>
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
      exact authHybridExtends_of_eqs (.refl _) (.refl _) (by simp only [hOpk]; exact .refl _) (.refl _) (.refl _) (.refl _)

private theorem finishAuthM5RecvNoOPK_props {S : Setup} (P : Primitives) (ch : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (kE : PrincipalEntry) (bE : SpkBundleEntry)
    (usedT : List (ℕ × UInt32 × UInt32 × Bytes)) (msg : PreKeyMsg) (hst : AuthHybridState S)
    (res? : Option (DRKey × Bytes × Bytes × Bytes)) (rc rrc irc mkc mkc') :
    let f := finishAuthM5RecvNoOPK ch P k j l kE bE usedT msg hst (res?, rc, rrc, irc, mkc)
    let f' := finishAuthM5RecvNoOPK ch P k j l kE bE usedT msg hst (res?, rc, rrc, irc, mkc')
    f.1 = f'.1 ∧ f.2.hyb = f'.2.hyb ∧ f.2.idealRootCache = f'.2.idealRootCache ∧
    f.2.mkSaltCache = mkc ∧ f.2.hyb.idealSessions = hst.idealSessions ∧
    AuthHybridExtends P (finishAuthM5RecvNoOPK true P k j l kE bE usedT msg hst (none, rc, rrc, irc, mkc')).2.hyb f.2.hyb ∧
    AuthHybridExtends P hst f.2.hyb := by
  unfold finishAuthM5RecvNoOPK; dsimp only
  cases res? with
  | none =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, AuthHybridExtends.refl P _, ?_⟩
    exact authHybridExtends_of_eqs (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)
  | some tup =>
    rcases tup with ⟨_, _, _, _⟩; dsimp only
    cases findHonestPrincipal P hst.base.principals msg.hdr.ikAPk <;> (try dsimp only; split_ifs) <;>
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
      exact authHybridExtends_of_eqs (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)

private theorem isAuthG3Abort_mono_authM5Step (stage : AuthM5Stage)
    (hRk : stage.idealRkSend = true) (hCk : stage.idealCkSend = true)
    (hMk : stage.idealMkSend = true) (checkAuth : Bool)
    {S : Setup} (P : Primitives) (q : AuthQuery S) (mst : AuthM5State S)
    (hAb : isAuthG3Abort P mst.hyb = true) :
    ∀ x ∈ support (authM5Step stage checkAuth S P q mst),
      isAuthG3Abort P x.2.hyb = true := by
  intro x hx
  have hRefl := AuthHybridExtends.refl P mst.hyb
  have hAddRK : ∀ rKem, AuthHybridExtends P mst.hyb (addRK mst.hyb rKem) := fun _ =>
    authHybridExtends_of_eqs (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) (List.sublist_cons_self _ _)
  have hOther : ∀ (q' : AuthQuery S) (r : AuthResponse) (st' : AuthState S),
      ¬isAuthSendQuery (.inr q') → ¬isAuthRecvQuery (.inr q') →
      (r, st') ∈ support ((pqxdhAuthImpl1KeyG true false S P q').run mst.hyb.base) →
      AuthHybridExtends P mst.hyb { mst.hyb with base := st' } := by
    intro q' r st' hNS hNR hq
    unfold pqxdhAuthImpl1KeyG at hq
    cases q' with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact (hNS trivial).elim
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact (hNR trivial).elim
    | initPrin u =>
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
      by_cases h1 : (mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hRefl
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, pure_bind,
          MonadAttach.mem_support_bind, mem_support_pure_iff] at hq
        rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
        exact authHybridExtends_of_eqs (List.sublist_cons_self _ _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)
    | genOPK u j o =>
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
      by_cases h1 : (mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hRefl
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, pure_bind,
          MonadAttach.mem_support_bind, mem_support_pure_iff] at hq
        rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
        exact authHybridExtends_of_eqs (.refl _) (.refl _) (List.sublist_cons_self _ _) (.refl _) (.refl _) (.refl _)
    | genSPK u j =>
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
      by_cases h1 : (mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
      · simp only [h1, ↓reduceIte, StateT.run_pure, mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hRefl
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at hq
        cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => simp only [hF, StateT.run_pure, mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hRefl
        | some _ =>
          simp only [hF, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, pure_bind, MonadAttach.mem_support_bind, mem_support_pure_iff] at hq
          rcases hq with ⟨_, _, _, _, _, _, _, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
          exact authHybridExtends_of_eqs (.refl _) (List.sublist_cons_self _ _) (.refl _) (.refl _) (.refl _) (.refl _)
    | corruptIK u =>
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
      cases hF : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [hF, StateT.run_pure, mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hRefl
      | some _ =>
        simp only [hF, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hq
        rw [(Prod.mk.inj hq).2]
        have hPMap : (mst.hyb.base.principals.map (fun (idx, e) =>
            if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))).map (fun (_, e) => P.pow8 e.ikAPk) =
            mst.hyb.base.principals.map (fun (_, e) => P.pow8 e.ikAPk) := by
          rw [List.map_map]; exact List.map_congr_left (fun ⟨_, _⟩ _ => by dsimp only [Function.comp]; split_ifs <;> rfl)
        exact authHybridExtends_of_eqs (hPMap ▸ .refl _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)
    | registerKey sk =>
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hq
      cases hR : registerAdvKey P mst.hyb.base.advKeys sk with
      | none => simp only [hR, StateT.run_pure, mem_support_pure_iff] at hq; rw [(Prod.mk.inj hq).2]; exact hRefl
      | some _ =>
        simp only [hR, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hq
        rw [(Prod.mk.inj hq).2]; exact authHybridExtends_of_eqs (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)
    | roQuery _ | roRootQuery _ _ =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, pure_bind,
        MonadAttach.mem_support_bind, mem_support_pure_iff] at hq
      rcases hq with ⟨_, _, hEq⟩; rw [(Prod.mk.inj hEq).2]
      exact authHybridExtends_of_eqs (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) (.refl _)
    | revealDhSecrets =>
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hq
      rw [(Prod.mk.inj hq).2]; exact hRefl
  have hExt : AuthHybridExtends P mst.hyb x.2.hyb := by
    unfold authM5Step at hx
    rcases mem_support_ite_elim hx with h | hx
    · rw [mem_support_pure_iff] at h; rw [h]; exact hRefl
    cases q with
    | sendOPK _ _ bundle m0 m1 | sendNoOPK _ _ bundle m0 m1 =>
      dsimp only at hx
      rcases mem_support_ite_elim hx with h | hx
      · rw [mem_support_pure_iff] at h; rw [h]; exact hRefl
      exact (authM5SendStep_ext_and_valid stage hRk hCk hMk P _ _ bundle m0 m1 mst x hx).1
    | recvOPK k j o msg =>
      dsimp only at hx
      repeat first
        | (rcases mem_support_ite_elim hx with h | hx; · rw [mem_support_pure_iff] at h; rw [h]; exact hRefl)
        | (split at hx; swap; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl)
      rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨res?, rc, rrc, irc, mkc⟩, _, hx⟩
      rw [mem_support_pure_iff] at hx; rw [hx]
      exact AuthHybridExtends.trans (hAddRK _)
        (finishAuthM5RecvOPK_props P checkAuth k j o _ _ _ _ msg _ res? rc rrc irc mkc mkc).2.2.2.2.2.2
    | recvNoOPK k j l msg =>
      dsimp only at hx
      repeat first
        | (rcases mem_support_ite_elim hx with h | hx; · rw [mem_support_pure_iff] at h; rw [h]; exact hRefl)
        | (split at hx; swap; · rw [mem_support_pure_iff] at hx; rw [hx]; exact hRefl)
      rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨res?, rc, rrc, irc, mkc⟩, _, hx⟩
      rw [mem_support_pure_iff] at hx; rw [hx]
      exact AuthHybridExtends.trans (hAddRK _)
        (finishAuthM5RecvNoOPK_props P checkAuth k j l _ _ _ msg _ res? rc rrc irc mkc mkc).2.2.2.2.2.2
    | initPrin _ | genOPK _ _ _ | genSPK _ _ | corruptIK _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      rw [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨⟨r, st'⟩, hq, hx⟩
      rw [mem_support_pure_iff] at hx; rw [hx]
      exact hOther _ r st' (by simp [isAuthSendQuery]) (by simp [isAuthRecvQuery]) hq
  exact isAuthG3Abort_mono_of_extends P hExt hAb

/-! ## Section 3: Six-way simultaneous up-to-bad coupling -/

private structure SixWaySyncM5 {S : Setup} (b : QueryBudget) (P : Primitives)
    (remT remRR remS remR : ℕ)
    (mst1 mst2 : AuthM5State S) (bs bsStop : AuthM5B2TraceState S)
    (monA : AuthM5MonAState S) (monB : AuthM5MonBState S) : Prop where
  mst1_eq_monA : mst1 = monA.mst
  hyb_2        : mst2.hyb = mst1.hyb
  irc_2        : mst2.idealRootCache = mst1.idealRootCache
  hyb_bs       : bs.tr.mst.hyb = mst1.hyb
  irc_bs       : bs.tr.mst.idealRootCache = mst1.idealRootCache
  bsStop_eq    : bsStop = bs
  hyb_monB     : monB.mst.hyb = mst1.hyb
  irc_monB     : monB.mst.idealRootCache = mst1.idealRootCache
  nonB2_eq     : monB.nonB2RootKeys = bs.nonB2RootKeys
  invB2        : AuthM5B2RunInv S b P remT remRR remS remR bs
  clean        : AuthCleanSessionInvM5 P S mst1
  validAead    : ValidIdealAeadM5 P mst1.hyb
  notAbort     : isAuthG3Abort P mst1.hyb = false
  notDh1       : badAuthM5Dh1StrongLatched P b.q_total bs.tr = false
  b2HitEmpty   : bs.b2RootHitAtRec.isEmpty = true
  notForgedA   : monA.forgedA = false
  notForgedB   : monB.forgedBNoHit = false

private structure SixWayConts (S : Setup) where
  k1    : AuthResponse × AuthM5State S → ProbComp Bool
  k2    : AuthResponse × AuthM5State S → ProbComp Bool
  kDh   : AuthResponse × AuthM5B2TraceState S → ProbComp Bool
  kStop : AuthResponse × AuthM5B2TraceState S → ProbComp Bool
  kA    : AuthResponse × AuthM5MonAState S → ProbComp Bool
  kB    : AuthResponse × AuthM5MonBState S → ProbComp Bool

private abbrev SixWayIneq (dir : Bool) (e1 e2 eDh eStop eA eB : ProbComp Bool) : Prop :=
  𝒟[if dir then e1 else e2] {true} ≤
    𝒟[if dir then e2 else e1] {true} + 𝒟[eDh] {true} + 𝒟[eStop] {true} +
    𝒟[eA] {true} + 𝒟[eB] {true}

private structure SixWayStepHyp {S : Setup} (b : QueryBudget) (P : Primitives) (dir : Bool)
    (q : AuthQuery S) (remT remRR remS remR : ℕ) (C : SixWayConts S) : Prop where
  hNext : ∀ r m1' m2' bs' bsS' mA' mB',
    SixWaySyncM5 b P remT
      (if isAuthRoRootQuery (S := S) (.inr q) then remRR - 1 else remRR)
      (if isAuthSendQuery (S := S) (.inr q) then remS - 1 else remS)
      (if isAuthRecvQuery (S := S) (.inr q) then remR - 1 else remR)
      m1' m2' bs' bsS' mA' mB' →
    SixWayIneq dir (C.k1 (r, m1')) (C.k2 (r, m2'))
      (C.kDh (r, bs')) (C.kStop (r, bsS')) (C.kA (r, mA')) (C.kB (r, mB'))
  hAbort1 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[C.k1 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹
  hAbort2 : ∀ r m', isAuthG3Abort P m'.hyb = true → 𝒟[C.k2 (r, m')] {true} = (2 : ℝ≥0∞)⁻¹
  hDh1 : ∀ r bs',
    AuthM5B2RunInv S b P remT
      (if isAuthRoRootQuery (S := S) (.inr q) then remRR - 1 else remRR)
      (if isAuthSendQuery (S := S) (.inr q) then remS - 1 else remS)
      (if isAuthRecvQuery (S := S) (.inr q) then remR - 1 else remR) bs' →
    badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true → 𝒟[C.kDh (r, bs')] {true} = 1
  hStop1 : ∀ r bsS',
    isAuthG3Abort P bsS'.tr.mst.hyb = false →
    badAuthM5Dh1StrongLatched P b.q_total bsS'.tr = false →
    (!bsS'.b2RootHitAtRec.isEmpty) = true → 𝒟[C.kStop (r, bsS')] {true} = 1
  hFA1 : ∀ r mA', mA'.forgedA = true → 𝒟[C.kA (r, mA')] {true} = 1
  hFB1 : ∀ r mB', mB'.forgedBNoHit = true → 𝒟[C.kB (r, mB')] {true} = 1

private theorem sixWaySyncM5_hasWon_false {S : Setup} {b : QueryBudget} {P : Primitives}
    {remT remRR remS remR : ℕ} {mst1 mst2 : AuthM5State S} {bs bsStop : AuthM5B2TraceState S}
    {monA : AuthM5MonAState S} {monB : AuthM5MonBState S}
    (h : SixWaySyncM5 b P remT remRR remS remR mst1 mst2 bs bsStop monA monB) :
    hasBadSigAuth mst1.hyb = false ∧ hasKemPkCollisionAuth mst1.hyb = false ∧
      mst1.hyb.base.hasWonAuth = false := by
  have hAb := h.notAbort
  unfold isAuthG3Abort at hAb; simp only [Bool.or_eq_false_iff] at hAb
  exact ⟨hAb.1.1.2, hAb.1.2, h.clean.no_false_win hAb.1.1.2 hAb.1.2⟩

private theorem sixWay_dispatch_le {S : Setup} {b : QueryBudget} {P : Primitives} {dir : Bool}
    {q : AuthQuery S} {remT remRR remS remR : ℕ} {C : SixWayConts S}
    (hC : SixWayStepHyp b P dir q remT remRR remS remR C)
    (r : AuthResponse) (m1' m2' : AuthM5State S) (bs' bsS' : AuthM5B2TraceState S)
    (mA' : AuthM5MonAState S) (mB' : AuthM5MonBState S)
    (hE1 : m1' = mA'.mst)
    (hE2 : m2'.hyb = m1'.hyb) (hI2 : m2'.idealRootCache = m1'.idealRootCache)
    (hEB : bs'.tr.mst.hyb = m1'.hyb) (hIB : bs'.tr.mst.idealRootCache = m1'.idealRootCache)
    (hBS : bsS' = bs')
    (hEM : mB'.mst.hyb = m1'.hyb) (hIM : mB'.mst.idealRootCache = m1'.idealRootCache)
    (hNB : mB'.nonB2RootKeys = bs'.nonB2RootKeys)
    (hInvB2' : AuthM5B2RunInv S b P remT
      (if isAuthRoRootQuery (S := S) (.inr q) then remRR - 1 else remRR)
      (if isAuthSendQuery (S := S) (.inr q) then remS - 1 else remS)
      (if isAuthRecvQuery (S := S) (.inr q) then remR - 1 else remR) bs')
    (hCl' : AuthCleanSessionInvM5 P S m1') (hVA' : ValidIdealAeadM5 P m1'.hyb) :
    SixWayIneq dir (C.k1 (r, m1')) (C.k2 (r, m2'))
      (C.kDh (r, bs')) (C.kStop (r, bsS')) (C.kA (r, mA')) (C.kB (r, mB')) := by
  by_cases hAb : isAuthG3Abort P m1'.hyb = true
  · have h1 := hC.hAbort1 r m1' hAb
    have h2 := hC.hAbort2 r m2' (by rw [hE2]; exact hAb)
    cases dir <;> simp only [SixWayIneq, ↓reduceIte, Bool.false_eq_true, h1, h2] <;>
      exact le_sum5_0 le_rfl
  have hAbF := Bool.eq_false_iff.mpr hAb
  by_cases hDh : badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true
  · unfold SixWayIneq; rw [hC.hDh1 r bs' hInvB2' hDh]; exact le_sum5_1 MeasureTheory.prob_le_one
  have hDhF := Bool.eq_false_iff.mpr hDh
  by_cases hHit : bs'.b2RootHitAtRec.isEmpty = false
  · unfold SixWayIneq
    rw [hC.hStop1 r bsS' (by rw [hBS, hEB]; exact hAbF) (by rw [hBS]; exact hDhF)
      (by rw [hBS, hHit]; rfl)]
    exact le_sum5_2 MeasureTheory.prob_le_one
  have hHitT := Bool.eq_true_of_not_eq_false hHit
  by_cases hA : mA'.forgedA = true
  · unfold SixWayIneq; rw [hC.hFA1 r mA' hA]; exact le_sum5_3 MeasureTheory.prob_le_one
  have hAF := Bool.eq_false_iff.mpr hA
  by_cases hB : mB'.forgedBNoHit = true
  · unfold SixWayIneq; rw [hC.hFB1 r mB' hB]; exact le_sum5_4 MeasureTheory.prob_le_one
  exact hC.hNext r m1' m2' bs' bsS' mA' mB'
    ⟨hE1, hE2, hI2, hEB, hIB, hBS, hEM, hIM, hNB, hInvB2', hCl', hVA',
      hAbF, hDhF, hHitT, hAF, Bool.eq_false_iff.mpr hB⟩

private theorem validIdealAead_of_same_ideal {S : Setup} {P : Primitives}
    {h1 h2 : AuthHybridState S} (hEq : h2.idealSessions = h1.idealSessions)
    (hV : ValidIdealAeadM5 P h1) : ValidIdealAeadM5 P h2 :=
  fun s hs => hV s (hEq ▸ hs)

private theorem authCleanSessionInvM5_of_hyb_eq {S : Setup} {P : Primitives}
    {m1 m2 : AuthM5State S} (hEq : m2.hyb = m1.hyb)
    (hC : AuthCleanSessionInvM5 P S m1) : AuthCleanSessionInvM5 P S m2 where
  bundles_canon    := hEq ▸ hC.bundles_canon
  bundles_nodup    := hEq ▸ hC.bundles_nodup
  principals_nodup := hEq ▸ hC.principals_nodup
  sessions_inv     := hEq ▸ hC.sessions_inv
  no_false_win     := hEq ▸ hC.no_false_win

private theorem authM5Step_g4_ignore_mkc_other (S : Setup) (P : Primitives)
    (q : AuthQuery S) (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q))
    (m1 m2 : AuthM5State S) (hH : m2.hyb = m1.hyb) :
    authM5Step .g4_fn false S P q m2 =
      (fun x => (x.1, { x.2 with idealRootCache := m2.idealRootCache,
                                 mkSaltCache := m2.mkSaltCache })) <$>
        authM5Step .g4_fn false S P q m1 := by
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact (hOther.2 trivial).elim
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold authM5Step
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hH, map_bind, map_pure]

private theorem finishAuthM5Send_hyb_map {S : Setup} (P : Primitives)
    (sid : SessionId S) (uE : PrincipalEntry) (pp : Option (ℕ × PrincipalEntry))
    (isF isId : Bool) (bundle : PreKeyBundleInput) (m0 m1 ek ekP ss ct eph ephP : Bytes)
    (sH oH pH : Bool) (dk : DRKey) (rk ck ms cn : Bytes) (sq : Option Bytes) (pq : Bytes)
    (mk : MessageKeys) (ad act mp : Bytes) (rc : List (Bytes × DRKey))
    (rrc : List ((Bytes × Bytes) × (Bytes × Bytes))) (m1St m2St : AuthM5State S)
    (hH : m1St.hyb = m2St.hyb) :
    finishAuthM5Send P sid uE pp isF isId bundle m0 m1 ek ekP ss ct eph ephP sH oH pH
      dk rk ck ms cn sq pq mk ad act mp rc rrc m1St =
    (fun x => (x.1, { x.2 with idealRootCache := m1St.idealRootCache,
                               mkSaltCache := m1St.mkSaltCache }))
      (finishAuthM5Send P sid uE pp isF isId bundle m0 m1 ek ekP ss ct eph ephP sH oH pH
        dk rk ck ms cn sq pq mk ad act mp rc rrc m2St) := by
  unfold finishAuthM5Send; rw [hH]; cases pp.isSome <;> rfl

private theorem if_map_eq {α β : Type} (f : α → β) (c : Bool) (t1 e1 : ProbComp β)
    (t2 e2 : ProbComp α) (ht : t1 = f <$> t2) (he : e1 = f <$> e2) :
    (if c then t1 else e1) = f <$> (if c then t2 else e2) := by
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption

private theorem if_map_eq_cond {α β : Type} (f : α → β) (c : Bool) (t1 e1 : ProbComp β)
    (t2 e2 : ProbComp α) (ht : c = true → t1 = f <$> t2) (he : c = false → e1 = f <$> e2) :
    (if c then t1 else e1) = f <$> (if c then t2 else e2) := by
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true]
  · exact he rfl
  · exact ht rfl

private theorem match_fresh_eq_elim (opt : Option (ℕ × PrincipalEntry)) :
    (match opt with | some (_, p) => !p.corrupted | none => false) =
    opt.elim false (fun p => !p.2.corrupted) := by
  cases opt <;> rfl

private theorem authM5MonBSendStep_zero_eq_map (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bs : AuthM5B2TraceState S) (bSt : AuthM5MonBState S)
    (hH : bSt.mst.hyb = bs.tr.mst.hyb) (hNB : bSt.nonB2RootKeys = bs.nonB2RootKeys) :
    authM5MonBSendStep 0 S P sid u bundle m0 m1 bSt =
      (fun x => (x.1, {
        mst := { x.2.tr.mst with idealRootCache := bSt.mst.idealRootCache,
                                 mkSaltCache := bSt.mst.mkSaltCache }
        sendCount := bSt.sendCount + 1, recvCount := bSt.recvCount
        nonB2RootKeys := x.2.nonB2RootKeys, forgedBNoHit := bSt.forgedBNoHit })) <$>
      authM5B2SendStep S P sid u bundle m0 m1 bs := by
  let f : AuthResponse × AuthM5B2TraceState S → AuthResponse × AuthM5MonBState S :=
    fun x => (x.1, {
      mst := { x.2.tr.mst with idealRootCache := bSt.mst.idealRootCache,
                               mkSaltCache := bSt.mst.mkSaltCache }
      sendCount := bSt.sendCount + 1, recvCount := bSt.recvCount
      nonB2RootKeys := x.2.nonB2RootKeys, forgedBNoHit := bSt.forgedBNoHit })
  have hPure : (pure (AuthResponse.noneResp,
      { bSt with sendCount := bSt.sendCount + 1, nonB2RootKeys := bs.nonB2RootKeys }) : ProbComp _) =
      f <$> pure (AuthResponse.noneResp, bs) := by
    rw [map_pure]; dsimp only [f]; congr 1; congr 1; congr 1; exact authM5State_ext hH rfl rfl
  change authM5MonBSendStep 0 S P sid u bundle m0 m1 bSt = f <$> authM5B2SendStep S P sid u bundle m0 m1 bs
  unfold authM5MonBSendStep authM5B2SendStep; dsimp only; rw [hH, hNB, match_fresh_eq_elim]
  refine if_map_eq f _ _ _ _ _ hPure (if_map_eq f _ _ _ _ _ hPure ?_)
  cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact hPure
  | some pu =>
    dsimp only; refine if_map_eq f _ _ _ _ _ hPure (if_map_eq f _ _ _ _ _ hPure ?_)
    simp only [map_bind]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
      if_map_eq f _ _ _ _ _ hPure ?_
    cases P.kemEncaps bundle.pqspkB _ with
    | none => exact hPure
    | some sc =>
      dsimp only
      generalize ((findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).elim false
          (fun p => !p.2.corrupted) ||
          ((findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).isSome &&
            checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles bundle &&
            (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
              bs.tr.mst.hyb.base.opkEntries bundle).2.2)) = isId
      cases isId
      · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, pure_bind]
        refine bind_congr fun drP => bind_congr fun _ => ?_
        cases P.spqrInitSend drP.1.pqrKey _ with
        | none => rw [map_pure]
        | some sp =>
          rcases sp with ⟨_, _, _⟩; dsimp only
          simp only [Nat.not_lt_zero, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, map_pure]
          dsimp only [f]; rw [finishAuthM5Send_hyb_map (hH := hH)]
      · simp only [↓reduceIte, map_bind, pure_bind]
        refine bind_congr fun dk => bind_congr fun _ => bind_congr fun _ =>
          bind_congr fun _ => bind_congr fun _ => ?_
        cases P.spqrInitSend dk.pqrKey _ with
        | none => rw [map_pure]
        | some sp =>
          rcases sp with ⟨_, _, _⟩; dsimp only; simp only [map_bind]
          refine bind_congr fun _ => ?_
          simp only [Nat.not_lt_zero, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, map_pure]
          dsimp only [f]; rw [finishAuthM5Send_hyb_map (hH := hH)]

private theorem authM5SendStep_g4_eq_map_b2 (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (bs : AuthM5B2TraceState S) (mst : AuthM5State S) (hH : mst.hyb = bs.tr.mst.hyb) :
    authM5SendStep .g4_fn S P sid u bundle m0 m1 mst =
      (fun x => (x.1, { x.2.tr.mst with idealRootCache := mst.idealRootCache,
                                        mkSaltCache := mst.mkSaltCache })) <$>
      authM5B2SendStep S P sid u bundle m0 m1 bs := by
  let f : AuthResponse × AuthM5B2TraceState S → AuthResponse × AuthM5State S :=
    fun x => (x.1, { x.2.tr.mst with idealRootCache := mst.idealRootCache,
                                     mkSaltCache := mst.mkSaltCache })
  have hPure : (pure (AuthResponse.noneResp, mst) : ProbComp _) = f <$> pure (.noneResp, bs) := by
    rw [map_pure]; exact congrArg pure (Prod.ext rfl (authM5State_ext hH rfl rfl))
  change authM5SendStep .g4_fn S P sid u bundle m0 m1 mst = f <$> authM5B2SendStep S P sid u bundle m0 m1 bs
  unfold authM5SendStep authM5B2SendStep; dsimp only
  simp only [AuthM5Stage.idealFreshAead, AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend,
    AuthM5Stage.idealMkSend, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  rw [hH]
  refine if_map_eq f _ _ _ _ _ hPure (if_map_eq f _ _ _ _ _ hPure ?_)
  cases bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact hPure
  | some pu =>
    dsimp only
    rcases Option.eq_none_or_eq_some
      (findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB) with hFP | ⟨_, hFP⟩ <;>
    · simp only [hFP, Option.elim_none, Option.elim_some]
      refine if_map_eq f _ _ _ _ _ hPure (if_map_eq f _ _ _ _ _ hPure ?_)
      simp only [map_bind]
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
        if_map_eq f _ _ _ _ _ hPure ?_
      cases P.kemEncaps bundle.pqspkB _ with
      | none => exact hPure
      | some sc =>
        dsimp only
        refine if_map_eq_cond f _ _ _ _ _ (fun hId => ?_) (fun hId => ?_)
        · simp only [hId, ↓reduceIte, map_bind, pure_bind]
          refine bind_congr fun dk => bind_congr fun _ => bind_congr fun _ =>
            bind_congr fun _ => bind_congr fun _ => ?_
          cases P.spqrInitSend dk.pqrKey _ with
          | none => rw [map_pure]
          | some sp =>
            rcases sp with ⟨_, _, _⟩; dsimp only; simp only [map_bind]
            refine bind_congr fun _ => ?_
            rw [map_pure]; dsimp only [f]; rw [finishAuthM5Send_hyb_map (hH := hH)]
        · simp only [hId, Bool.false_eq_true, ↓reduceIte, map_bind, pure_bind]
          refine bind_congr fun drP => bind_congr fun _ => ?_
          cases P.spqrInitSend drP.1.pqrKey _ with
          | none => rw [map_pure]
          | some sp =>
            rcases sp with ⟨_, _, _⟩; dsimp only
            rw [map_pure]; dsimp only [f]; rw [finishAuthM5Send_hyb_map (hH := hH)]

private theorem sixWay_step_basic_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (dir : Bool) (q : AuthQuery S)
    (hOther : ¬isAuthSendQuery (.inr q) ∧ ¬isAuthRecvQuery (.inr q))
    (remT remRR remS remR : ℕ)
    (mst1 mst2 : AuthM5State S) (bs bsStop : AuthM5B2TraceState S)
    (monA : AuthM5MonAState S) (monB : AuthM5MonBState S)
    (hSync : SixWaySyncM5 b P (remT + 1) remRR remS remR mst1 mst2 bs bsStop monA monB)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (C : SixWayConts S) (hC : SixWayStepHyp b P dir q remT remRR remS remR C) :
    SixWayIneq dir
      (authM5Step .g3_8_send true S P q mst1 >>= C.k1)
      (authM5Step .g4_fn false S P q mst2 >>= C.k2)
      (authM5B2StepCore false none sampleBytes32 S P q bs >>= C.kDh)
      (authM5B2StepStop false none sampleBytes32 S P q bsStop >>= C.kStop)
      (authM5MonAStep S P q monA >>= C.kA)
      (authM5MonBStep 0 S P q monB >>= C.kB) := by
  have ⟨hBadF, hColF, hWonF⟩ := sixWaySyncM5_hasWon_false hSync
  have hStopEq : authM5B2StepStop false none sampleBytes32 S P q bsStop =
      authM5B2StepCore false none sampleBytes32 S P q bs := by
    rw [hSync.bsStop_eq]; unfold authM5B2StepStop
    simp only [hSync.b2HitEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold SixWayIneq; rw [hStopEq]
  have hBasic :
      authM5Step .g3_8_send true S P q mst1 = authM5Step .g4_fn false S P q mst1 ∧
      authM5MonAStep S P q monA =
        (fun x => (x.1, { monA with mst := x.2 })) <$> authM5Step .g4_fn false S P q mst1 ∧
      ∀ x ∈ support (authM5Step .g4_fn false S P q mst1),
        x.2.hyb.idealSessions = mst1.hyb.idealSessions ∧ x.2.idealRootCache = mst1.idealRootCache := by
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact (hOther.2 trivial).elim
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
      | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      refine ⟨by unfold authM5Step; simp only [hWonF, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl,
        by unfold authM5MonAStep; dsimp only; rw [← hSync.mst1_eq_monA, map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl,
        fun x hx => by
          unfold authM5Step at hx
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind,
            mem_support_pure_iff] at hx
          rcases hx with ⟨_, _, rfl⟩; exact ⟨rfl, rfl⟩⟩
  rcases hBasic with ⟨h1Eq, hAEq, hPres⟩
  have h2Eq := authM5Step_g4_ignore_mkc_other S P q hOther mst1 mst2 hSync.hyb_2
  have hStepClean := (authM5Step_forcedNone_clean_and_eq .g4_fn rfl S P hP q mst1 hSync.clean hBadF hColF).2
  have hBsEq := authM5Step_g4_ignore_mkc_other S P q hOther mst1 bs.tr.mst hSync.hyb_bs
  have hMonBEq := authM5Step_g4_ignore_mkc_other S P q hOther mst1 monB.mst hSync.hyb_monB
  let fMst := fun (m : AuthM5State S) (x : AuthResponse × AuthM5State S) =>
    { x.2 with idealRootCache := m.idealRootCache, mkSaltCache := m.mkSaltCache }
  have hCoreWrap : ∃ (fBs : AuthResponse × AuthM5State S → AuthM5B2TraceState S)
      (fMB : AuthResponse × AuthM5State S → AuthM5MonBState S),
      authM5B2StepCore false none sampleBytes32 S P q bs =
        (fun x => (x.1, fBs x)) <$> authM5Step .g4_fn false S P q mst1 ∧
      authM5MonBStep 0 S P q monB =
        (fun x => (x.1, fMB x)) <$> authM5Step .g4_fn false S P q mst1 ∧
      (∀ x, (fBs x).tr.mst.hyb = x.2.hyb ∧
        (fBs x).tr.mst.idealRootCache = bs.tr.mst.idealRootCache ∧
        (fMB x).mst.hyb = x.2.hyb ∧ (fMB x).mst.idealRootCache = monB.mst.idealRootCache ∧
        (fMB x).nonB2RootKeys = (fBs x).nonB2RootKeys) := by
    have hMapStep : ∀ {α : Type} (m : ProbComp (AuthResponse × AuthM5State S))
        (g : AuthResponse × AuthM5State S → α),
        (m >>= fun x => pure (x.1, g x)) = (fun x => (x.1, g x)) <$> m :=
      fun _ _ => by rw [map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact (hOther.1 trivial).elim
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact (hOther.2 trivial).elim
    | corruptIK u =>
      refine ⟨fun x => { bs with
          tr := { bs.tr with
            mst := fMst bs.tr.mst x
            latchedDh1 := latchDh1M5ForPrincipal S P u.val bs.tr.mst.hyb.base
              bs.tr.advRoLog bs.tr.sendRecs bs.tr.respRecs bs.tr.latchedDh1 }
          b2SrcHitLatched := match bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
            | some (_, uEntry) =>
              if !uEntry.corrupted then
                ((bs.b2SrcRecs.filter (fun r =>
                  r.uIdx == u.val && bs.nonB2RootKeys.contains r.rkStar)).map (·.srcSlot)) ++ bs.b2SrcHitLatched
              else bs.b2SrcHitLatched
            | none => bs.b2SrcHitLatched },
        fun x => { monB with mst := fMst monB.mst x },
        by unfold authM5B2StepCore; dsimp only; rw [hBsEq, bind_map_left]; exact hMapStep _ _,
        by unfold authM5MonBStep; dsimp only; rw [hMonBEq, bind_map_left]; exact hMapStep _ _,
        fun _ => ⟨rfl, rfl, rfl, rfl, hSync.nonB2_eq⟩⟩
    | roQuery secrets =>
      refine ⟨fun x => { bs with tr := { bs.tr with mst := fMst bs.tr.mst x, advRoLog := secrets :: bs.tr.advRoLog } },
        fun x => { monB with mst := fMst monB.mst x },
        by unfold authM5B2StepCore; dsimp only; rw [hBsEq, bind_map_left]; exact hMapStep _ _,
        by unfold authM5MonBStep; dsimp only; rw [hMonBEq, bind_map_left]; exact hMapStep _ _,
        fun _ => ⟨rfl, rfl, rfl, rfl, hSync.nonB2_eq⟩⟩
    | roRootQuery rk dh =>
      refine ⟨fun x => { bs with tr := { bs.tr with mst := fMst bs.tr.mst x }, nonB2RootKeys := rk :: bs.nonB2RootKeys },
        fun x => { monB with mst := fMst monB.mst x, nonB2RootKeys := rk :: monB.nonB2RootKeys },
        by unfold authM5B2StepCore; dsimp only; rw [hBsEq, bind_map_left]; exact hMapStep _ _,
        by unfold authM5MonBStep; dsimp only; rw [hMonBEq, bind_map_left]; exact hMapStep _ _,
        fun _ => ⟨rfl, rfl, rfl, rfl, congrArg (rk :: ·) hSync.nonB2_eq⟩⟩
    | initPrin _ | genSPK _ _ | genOPK _ _ _ | registerKey _ | revealDhSecrets =>
      refine ⟨fun x => { bs with tr := { bs.tr with mst := fMst bs.tr.mst x } },
        fun x => { monB with mst := fMst monB.mst x },
        by unfold authM5B2StepCore; dsimp only; rw [hBsEq, bind_map_left]; exact hMapStep _ _,
        by unfold authM5MonBStep; dsimp only; rw [hMonBEq, bind_map_left]; exact hMapStep _ _,
        fun _ => ⟨rfl, rfl, rfl, rfl, hSync.nonB2_eq⟩⟩
  rcases hCoreWrap with ⟨fBs, fMB, hB2M, hMBM, hFields⟩
  rw [h1Eq, h2Eq, hB2M, hAEq, hMBM]; simp only [bind_map_left]; rw [if_bind_comm_m, if_bind_comm_m]
  refine evalDist_bind_true_le_sum5 (authM5Step .g4_fn false S P q mst1) _ _ _ _ _ _ (fun x hx => ?_)
  have hInvB2' := (authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 q
    remT remRR remS remR bs hSync.invB2 hRoRootPos hSendPos hRecvPos
    (by rw [hB2M, support_map]; exact Set.mem_image_of_mem _ hx)).1
  rw [sub_ite_one_m, sub_ite_one_m, sub_ite_one_m] at hInvB2'
  rcases hFields x with ⟨hFBH, hFBI, hFMH, hFMI, hFNB⟩
  rcases hPres x hx with ⟨hIdl, hIrc⟩
  exact sixWay_dispatch_le hC x.1 x.2 (fMst mst2 x) (fBs x) (fBs x) { monA with mst := x.2 } (fMB x)
    rfl rfl (hSync.irc_2.trans hIrc.symm)
    hFBH (hFBI.trans (hSync.irc_bs.trans hIrc.symm)) rfl
    hFMH (hFMI.trans (hSync.irc_monB.trans hIrc.symm)) hFNB
    hInvB2' (hStepClean x hx) (validIdealAead_of_same_ideal hIdl hSync.validAead)

private theorem sixWay_step_send_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (dir : Bool) (q : AuthQuery S)
    (hSendQ : isAuthSendQuery (.inr q))
    (remT remRR remS remR : ℕ)
    (mst1 mst2 : AuthM5State S) (bs bsStop : AuthM5B2TraceState S)
    (monA : AuthM5MonAState S) (monB : AuthM5MonBState S)
    (hSync : SixWaySyncM5 b P (remT + 1) remRR remS remR mst1 mst2 bs bsStop monA monB)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (C : SixWayConts S) (hC : SixWayStepHyp b P dir q remT remRR remS remR C) :
    SixWayIneq dir
      (authM5Step .g3_8_send true S P q mst1 >>= C.k1)
      (authM5Step .g4_fn false S P q mst2 >>= C.k2)
      (authM5B2StepCore false none sampleBytes32 S P q bs >>= C.kDh)
      (authM5B2StepStop false none sampleBytes32 S P q bsStop >>= C.kStop)
      (authM5MonAStep S P q monA >>= C.kA)
      (authM5MonBStep 0 S P q monB >>= C.kB) := by
  have ⟨hBadF, hColF, hWonF⟩ := sixWaySyncM5_hasWon_false hSync
  have hStopEq : authM5B2StepStop false none sampleBytes32 S P q bsStop =
      authM5B2StepCore false none sampleBytes32 S P q bs := by
    rw [hSync.bsStop_eq]; unfold authM5B2StepStop
    simp only [hSync.b2HitEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold SixWayIneq; rw [hStopEq]
  have hStepClean := (authM5Step_forcedNone_clean_and_eq .g4_fn rfl S P hP q mst1 hSync.clean hBadF hColF).2
  have hArm : ∀ (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
      (badOpt : Bool),
      (authM5Step .g3_8_send true S P q mst1 = if badOpt then pure (.noneResp, mst1) else authM5SendStep .g3_8_send S P sid u bundle m0 m1 mst1) →
      (authM5Step .g4_fn false S P q mst2 = if badOpt then pure (.noneResp, mst2) else authM5SendStep .g4_fn S P sid u bundle m0 m1 mst2) →
      (authM5B2StepCore false none sampleBytes32 S P q bs = if badOpt then pure (.noneResp, bs) else authM5B2SendStep S P sid u bundle m0 m1 bs) →
      (authM5MonAStep S P q monA = if badOpt then pure (.noneResp, monA) else (fun p => (p.1, { monA with mst := p.2 })) <$> authM5SendStep .g4_fn S P sid u bundle m0 m1 mst1) →
      (authM5MonBStep 0 S P q monB = if badOpt then pure (.noneResp, { monB with sendCount := monB.sendCount + 1 }) else authM5MonBSendStep 0 S P sid u bundle m0 m1 monB) →
      (authM5Step .g4_fn false S P q mst1 = if badOpt then pure (.noneResp, mst1) else authM5SendStep .g4_fn S P sid u bundle m0 m1 mst1) →
      SixWayIneq dir (authM5Step .g3_8_send true S P q mst1 >>= C.k1)
        (authM5Step .g4_fn false S P q mst2 >>= C.k2)
        (authM5B2StepCore false none sampleBytes32 S P q bs >>= C.kDh)
        (authM5B2StepCore false none sampleBytes32 S P q bs >>= C.kStop)
        (authM5MonAStep S P q monA >>= C.kA) (authM5MonBStep 0 S P q monB >>= C.kB) := by
    intro sid u bundle m0 m1 badOpt h1 h2 h3 h4 h5 h6
    cases badOpt
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4 h5 h6
      unfold SixWayIneq; rw [h1, h2, h3, h4, h5]
      have hG38 : authM5SendStep .g3_8_send S P sid u bundle m0 m1 mst1 =
          authM5SendStep .g4_fn S P sid u bundle m0 m1 mst1 := rfl
      have hM1 := authM5SendStep_g4_eq_map_b2 S P sid u bundle m0 m1 bs mst1 hSync.hyb_bs.symm
      have hM2 := authM5SendStep_g4_eq_map_b2 S P sid u bundle m0 m1 bs mst2
        (hSync.hyb_2.trans hSync.hyb_bs.symm)
      have hMB := authM5MonBSendStep_zero_eq_map S P sid u bundle m0 m1 bs monB
        (hSync.hyb_monB.trans hSync.hyb_bs.symm) hSync.nonB2_eq
      rw [hG38, hM1, hM2, hMB]; simp only [bind_map_left]; rw [if_bind_comm_m, if_bind_comm_m]
      refine evalDist_bind_true_le_sum5 (authM5B2SendStep S P sid u bundle m0 m1 bs) _ _ _ _ _ _
        (fun x hx => ?_)
      have hInvB2' := (authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 q
        remT remRR remS remR bs hSync.invB2 hRoRootPos hSendPos hRecvPos (h3 ▸ hx)).1
      rw [sub_ite_one_m, sub_ite_one_m, sub_ite_one_m] at hInvB2'
      let m1' : AuthM5State S :=
        { x.2.tr.mst with idealRootCache := mst1.idealRootCache, mkSaltCache := mst1.mkSaltCache }
      have hM1Sup : (x.1, m1') ∈ support (authM5SendStep .g4_fn S P sid u bundle m0 m1 mst1) := by
        rw [hM1, support_map]; exact Set.mem_image_of_mem _ hx
      exact sixWay_dispatch_le hC x.1 m1'
        { x.2.tr.mst with idealRootCache := mst2.idealRootCache, mkSaltCache := mst2.mkSaltCache }
        x.2 x.2 { monA with mst := m1' }
        { mst := { x.2.tr.mst with idealRootCache := monB.mst.idealRootCache,
                                   mkSaltCache := monB.mst.mkSaltCache }
          sendCount := monB.sendCount + 1, recvCount := monB.recvCount
          nonB2RootKeys := x.2.nonB2RootKeys, forgedBNoHit := monB.forgedBNoHit }
        rfl rfl hSync.irc_2 rfl
        ((authM5B2SendStep_pres_fields P sid u bundle m0 m1 bs hx).2.2.2.2.trans hSync.irc_bs)
        rfl rfl hSync.irc_monB rfl hInvB2'
        (hStepClean _ (h6 ▸ hM1Sup))
        ((authM5SendStep_ext_and_valid .g4_fn rfl rfl rfl P sid u bundle m0 m1 mst1 _ hM1Sup).2 hSync.validAead)
    · simp only [↓reduceIte] at h1 h2 h3 h4 h5
      unfold SixWayIneq; rw [h1, h2, h3, h4, h5]; simp only [pure_bind]
      have hInvB2' := (authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 q
        remT remRR remS remR bs hSync.invB2 hRoRootPos hSendPos hRecvPos (by rw [h3, mem_support_pure_iff])).1
      rw [sub_ite_one_m, sub_ite_one_m, sub_ite_one_m] at hInvB2'
      exact hC.hNext .noneResp mst1 mst2 bs bs monA { monB with sendCount := monB.sendCount + 1 }
        ⟨hSync.mst1_eq_monA, hSync.hyb_2, hSync.irc_2, hSync.hyb_bs, hSync.irc_bs, rfl,
          hSync.hyb_monB, hSync.irc_monB, hSync.nonB2_eq, hInvB2', hSync.clean, hSync.validAead,
          hSync.notAbort, hSync.notDh1, hSync.b2HitEmpty, hSync.notForgedA, hSync.notForgedB⟩
  cases q with
  | sendOPK u i bundle m0 m1 =>
    refine hArm (.sendOPK u i) u bundle m0 m1 bundle.opkB?.isNone
      (by unfold authM5Step; simp only [hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte])
      (by unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte])
      (by unfold authM5B2StepCore; dsimp only)
      (by unfold authM5MonAStep authM5Step; dsimp only; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          cases bundle.opkB?
          · simp only [Option.isNone_none, ↓reduceIte, pure_bind]
          · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
            rw [← hSync.mst1_eq_monA, map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl)
      (by unfold authM5MonBStep; dsimp only)
      (by unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte])
  | sendNoOPK u i bundle m0 m1 =>
    refine hArm (.sendNoOPK u i) u bundle m0 m1 bundle.opkB?.isSome
      (by unfold authM5Step; simp only [hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte])
      (by unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte])
      (by unfold authM5B2StepCore; dsimp only)
      (by unfold authM5MonAStep authM5Step; dsimp only; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          cases bundle.opkB?
          · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            rw [← hSync.mst1_eq_monA, map_eq_bind_pure_comp]; exact bind_congr fun _ => rfl
          · simp only [Option.isSome_some, ↓reduceIte, pure_bind])
      (by unfold authM5MonBStep; dsimp only)
      (by unfold authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte])
  | _ => exact (by simp [isAuthSendQuery] at hSendQ)

private theorem evalAuthM5RecvSchedule_g4_ignore_mkc {S : Setup} (P : Primitives)
    (mst1 mst2 : AuthM5State S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (hH : mst1.hyb = mst2.hyb) (hI : mst1.idealRootCache = mst2.idealRootCache) :
    evalAuthM5RecvSchedule .g4_fn P mst1 kEntry bEntry opkPk? secrets msg =
      (fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, mst1.mkSaltCache)) <$>
        evalAuthM5RecvSchedule .g4_fn P mst2 kEntry bEntry opkPk? secrets msg := by
  unfold evalAuthM5RecvSchedule
  simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.forcedNone,
    AuthM5Stage.idealMkSend, hH, hI]
  cases mst2.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    by_cases hE : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) = true
    · simp only [hE, ↓reduceIte, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => rw [map_pure]
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        cases (sameSaltKey spqrSalt? s.spqrSalt? &&
          firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg == s.ad &&
          msg.aeadCt == s.aeadCt) <;> simp only [Bool.false_eq_true, ↓reduceIte, map_pure]
    · simp only [Bool.eq_false_iff.mpr hE, Bool.false_eq_true, ↓reduceIte, pure_bind, map_bind, map_pure]
  | none =>
    simp only [map_bind]
    refine bind_congr fun ⟨drKey, _⟩ => bind_congr fun ⟨⟨_, _⟩, _⟩ => ?_
    refine if_map_eq _ _ _ _ _ _ (by rw [map_pure]) ?_
    cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
    | none => rw [map_pure]
    | some sp => rcases sp with ⟨_, _⟩; dsimp only; cases P.aeadDec _ _ _ <;> rw [map_pure]

private theorem sixWay_recvSchedule_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (dir : Bool)
    (q : AuthQuery S) (kVal jVal : ℕ) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (remT remRR remS remR : ℕ)
    (mst1 mst2 : AuthM5State S) (bs : AuthM5B2TraceState S)
    (monA : AuthM5MonAState S) (monB : AuthM5MonBState S)
    (hSync : SixWaySyncM5 b P (remT + 1) remRR remS remR mst1 mst2 bs bs monA monB)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (rKem : _root_.SignalPqxdh.Security.RecvKemRecord)
    (fin1 fin2 : AuthM5RecvScheduleRes S → AuthResponse × AuthM5State S)
    (finB2 : AuthM5B2RecvSchedRes S → AuthResponse × AuthM5B2TraceState S)
    (finA : AuthM5RecvScheduleRes S × Bool → AuthResponse × AuthM5MonAState S)
    (finB : AuthM5RecvScheduleRes S × List Bytes × Bool → AuthResponse × AuthM5MonBState S)
    (C : SixWayConts S) (hC : SixWayStepHyp b P dir q remT remRR remS remR C)
    (hFinAgree : ∀ res? rc rrc irc mkc1 nb b2s b2h fA fB,
      let sr1 : AuthM5RecvScheduleRes S := (res?, rc, rrc, irc, mkc1)
      let sr2 : AuthM5RecvScheduleRes S := (res?, rc, rrc, irc, mst2.mkSaltCache)
      let srB2 : AuthM5RecvScheduleRes S := (res?, rc, rrc, irc, bs.tr.mst.mkSaltCache)
      let srMB : AuthM5RecvScheduleRes S := (res?, rc, rrc, irc, monB.mst.mkSaltCache)
      let f1 := fin1 sr1; let f2 := fin2 sr2; let fB2 := finB2 (srB2, nb, b2s, b2h)
      let fMA := finA (sr1, fA); let fMB := finB (srMB, nb, fB)
      sr2 ∈ support (evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := addRK mst2.hyb rKem }
        kEntry bEntry opkPk? secrets msg) →
      (srB2, nb, b2s, b2h) ∈ support (evalAuthM5B2RecvSchedule false none sampleBytes32 P
        { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := addRK bs.tr.mst.hyb rKem } } }
        kVal jVal kEntry bEntry opkPk? secrets msg) →
      f1.1 = f2.1 ∧ fB2.1 = f2.1 ∧ fMA.1 = f2.1 ∧ fMB.1 = f2.1 ∧
      f1.2 = fMA.2.mst ∧
      f2.2.hyb = f1.2.hyb ∧ f2.2.idealRootCache = f1.2.idealRootCache ∧
      fB2.2.tr.mst.hyb = f1.2.hyb ∧ fB2.2.tr.mst.idealRootCache = f1.2.idealRootCache ∧
      fMB.2.mst.hyb = f1.2.hyb ∧ fMB.2.mst.idealRootCache = f1.2.idealRootCache ∧
      fMB.2.nonB2RootKeys = fB2.2.nonB2RootKeys ∧
      fMA.2.forgedA = fA ∧ fMB.2.forgedBNoHit = fB ∧
      AuthCleanSessionInvM5 P S f1.2 ∧ ValidIdealAeadM5 P f1.2.hyb ∧
      fB2 ∈ support (authM5B2StepCore false none sampleBytes32 S P q bs))
    (hAbFin : ∀ res1? res2? rc rrc irc mkc1,
      isAuthG3Abort P (fin1 (none, rc, rrc, irc, mkc1)).2.hyb = true →
      isAuthG3Abort P (fin1 (res1?, rc, rrc, irc, mkc1)).2.hyb = true ∧
      isAuthG3Abort P (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache)).2.hyb = true)
    (hB2HitField : ∀ res? rc rrc irc nb b2s b2h,
      (finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)).2.b2RootHitAtRec = b2h) :
    SixWayIneq dir
      (evalAuthM5RecvSchedule .g3_8_send P { mst1 with hyb := addRK mst1.hyb rKem } kEntry bEntry opkPk? secrets msg >>= fun r => C.k1 (fin1 r))
      (evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := addRK mst2.hyb rKem } kEntry bEntry opkPk? secrets msg >>= fun r => C.k2 (fin2 r))
      (evalAuthM5B2RecvSchedule false none sampleBytes32 P
        { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := addRK bs.tr.mst.hyb rKem } } }
        kVal jVal kEntry bEntry opkPk? secrets msg >>= fun r => C.kDh (finB2 r))
      (evalAuthM5B2RecvSchedule false none sampleBytes32 P
        { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := addRK bs.tr.mst.hyb rKem } } }
        kVal jVal kEntry bEntry opkPk? secrets msg >>= fun r => C.kStop (finB2 r))
      (evalAuthM5MonARecvSchedule P { monA.mst with hyb := addRK monA.mst.hyb rKem } kEntry bEntry opkPk? secrets msg >>= fun r => C.kA (finA r))
      (evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := addRK monB.mst.hyb rKem } } kEntry bEntry opkPk? secrets msg >>= fun r => C.kB (finB r)) := by
  let hstDec1 := addRK mst1.hyb rKem
  let ev1 := evalAuthM5RecvSchedule .g3_8_send P { mst1 with hyb := hstDec1 } kEntry bEntry opkPk? secrets msg
  let ev2 := evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := addRK mst2.hyb rKem } kEntry bEntry opkPk? secrets msg
  let evB2 := evalAuthM5B2RecvSchedule false none sampleBytes32 P
    { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := addRK bs.tr.mst.hyb rKem } } } kVal jVal kEntry bEntry opkPk? secrets msg
  let evA := evalAuthM5MonARecvSchedule P { monA.mst with hyb := addRK monA.mst.hyb rKem } kEntry bEntry opkPk? secrets msg
  let evB := evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := addRK monB.mst.hyb rKem } } kEntry bEntry opkPk? secrets msg
  change SixWayIneq dir (ev1 >>= fun r => C.k1 (fin1 r)) (ev2 >>= fun r => C.k2 (fin2 r))
    (evB2 >>= fun r => C.kDh (finB2 r)) (evB2 >>= fun r => C.kStop (finB2 r))
    (evA >>= fun r => C.kA (finA r)) (evB >>= fun r => C.kB (finB r))
  have hDec2Eq : addRK mst2.hyb rKem = hstDec1 := by dsimp only [hstDec1, addRK]; rw [hSync.hyb_2]
  have hDecBEq : addRK bs.tr.mst.hyb rKem = hstDec1 := by dsimp only [hstDec1, addRK]; rw [hSync.hyb_bs]
  have hDecAEq : addRK monA.mst.hyb rKem = hstDec1 := by dsimp only [hstDec1, addRK]; rw [← hSync.mst1_eq_monA]
  have hDecMEq : addRK monB.mst.hyb rKem = hstDec1 := by dsimp only [hstDec1, addRK]; rw [hSync.hyb_monB]
  have hMkcAEq : monA.mst.mkSaltCache = mst1.mkSaltCache := by rw [← hSync.mst1_eq_monA]
  have hIrcAEq : monA.mst.idealRootCache = mst1.idealRootCache := by rw [← hSync.mst1_eq_monA]
  have hCloseSync : ∀ res? rc rrc irc mkc1 nb b2s b2h fA fB,
      (res?, rc, rrc, irc, mst2.mkSaltCache) ∈ support ev2 →
      ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h) ∈ support evB2 →
      SixWayIneq dir
        (C.k1 (fin1 (res?, rc, rrc, irc, mkc1))) (C.k2 (fin2 (res?, rc, rrc, irc, mst2.mkSaltCache)))
        (C.kDh (finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)))
        (C.kStop (finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)))
        (C.kA (finA ((res?, rc, rrc, irc, mkc1), fA)))
        (C.kB (finB ((res?, rc, rrc, irc, monB.mst.mkSaltCache), nb, fB))) := by
    intro res? rc rrc irc mkc1 nb b2s b2h fA fB hSup2 hSupB2
    rcases hFinAgree res? rc rrc irc mkc1 nb b2s b2h fA fB hSup2 hSupB2 with
      ⟨hR1, hRB2, hRA, hRB, hM1A, hH2, hI2, hHB, hIB, hHM, hIM, hNB, _, _, hCl', hVA', hB2Step⟩
    have hInvB2' := (authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 q
      remT remRR remS remR bs hSync.invB2 hRoRootPos hSendPos hRecvPos hB2Step).1
    rw [sub_ite_one_m, sub_ite_one_m, sub_ite_one_m] at hInvB2'
    have hD := sixWay_dispatch_le hC (fin2 (res?, rc, rrc, irc, mst2.mkSaltCache)).1
      (fin1 (res?, rc, rrc, irc, mkc1)).2 (fin2 (res?, rc, rrc, irc, mst2.mkSaltCache)).2
      (finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)).2
      (finB2 ((res?, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)).2
      (finA ((res?, rc, rrc, irc, mkc1), fA)).2
      (finB ((res?, rc, rrc, irc, monB.mst.mkSaltCache), nb, fB)).2
      hM1A hH2 hI2 hHB hIB rfl hHM hIM hNB hInvB2' hCl' hVA'
    have hPair : ∀ {α : Type} (p : AuthResponse × α) (r : AuthResponse), p.1 = r → (r, p.2) = p :=
      fun _ _ h => Prod.ext h.symm rfl
    rw [hPair _ _ hR1, hPair _ _ hRB2, hPair _ _ hRA, hPair _ _ hRB] at hD; exact hD
  have hWinF : ∀ (isA : Bool) res1? res2? rc rrc irc mkc1 nb b2s b2h fOther,
      (none, rc, rrc, irc, mst2.mkSaltCache) ∈ support ev2 →
      ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h) ∈ support evB2 →
      SixWayIneq dir
        (C.k1 (fin1 (res1?, rc, rrc, irc, mkc1))) (C.k2 (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache)))
        (C.kDh (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)))
        (C.kStop (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)))
        (C.kA (finA ((none, rc, rrc, irc, mkc1), if isA then true else fOther)))
        (C.kB (finB ((none, rc, rrc, irc, monB.mst.mkSaltCache), nb, if isA then fOther else true))) := by
    intro isA _ _ rc rrc irc mkc1 nb b2s b2h fOther h2 hB2
    cases isA <;> simp only [↓reduceIte, Bool.false_eq_true]
    · have hFB := (hFinAgree none rc rrc irc mkc1 nb b2s b2h fOther true h2 hB2).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold SixWayIneq; rw [← Prod.mk.eta (p := finB _), hC.hFB1 _ _ hFB]
      exact le_sum5_4 MeasureTheory.prob_le_one
    · have hFA := (hFinAgree none rc rrc irc mkc1 nb b2s b2h true fOther h2 hB2).2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold SixWayIneq; rw [← Prod.mk.eta (p := finA _), hC.hFA1 _ _ hFA]
      exact le_sum5_3 MeasureTheory.prob_le_one
  have hWinB2Hit : ∀ res1? res2? rc rrc irc mkc1 nb b2s fA fB,
      let b2h := bs.recvCount :: bs.b2RootHitAtRec
      (none, rc, rrc, irc, mst2.mkSaltCache) ∈ support ev2 →
      ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h) ∈ support evB2 →
      SixWayIneq dir
        (C.k1 (fin1 (res1?, rc, rrc, irc, mkc1))) (C.k2 (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache)))
        (C.kDh (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)))
        (C.kStop (finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)))
        (C.kA (finA ((none, rc, rrc, irc, mkc1), fA)))
        (C.kB (finB ((none, rc, rrc, irc, monB.mst.mkSaltCache), nb, fB))) := by
    intro res1? res2? rc rrc irc mkc1 nb b2s fA fB b2h h2 hB2
    rcases hFinAgree none rc rrc irc mkc1 nb b2s b2h fA fB h2 hB2 with
      ⟨_, _, _, _, _, _, _, hHB, _, _, _, _, _, _, _, _, hB2Step⟩
    have hInvB2' := (authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 q
      remT remRR remS remR bs hSync.invB2 hRoRootPos hSendPos hRecvPos hB2Step).1
    rw [sub_ite_one_m, sub_ite_one_m, sub_ite_one_m] at hInvB2'
    let xB2 := finB2 ((none, rc, rrc, irc, bs.tr.mst.mkSaltCache), nb, b2s, b2h)
    by_cases hAb : isAuthG3Abort P xB2.2.tr.mst.hyb = true
    · obtain ⟨hAb1, hAb2⟩ := hAbFin res1? res2? rc rrc irc mkc1 (hHB ▸ hAb)
      have h1 := hC.hAbort1 (fin1 (res1?, rc, rrc, irc, mkc1)).1
        (fin1 (res1?, rc, rrc, irc, mkc1)).2 hAb1
      have h2' := hC.hAbort2 (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache)).1
        (fin2 (res2?, rc, rrc, irc, mst2.mkSaltCache)).2 hAb2
      cases dir <;> simp only [SixWayIneq, ↓reduceIte, Bool.false_eq_true, h1, h2'] <;>
        exact le_sum5_0 le_rfl
    · have hAbF := Bool.eq_false_iff.mpr hAb
      by_cases hDh : badAuthM5Dh1StrongLatched P b.q_total xB2.2.tr = true
      · unfold SixWayIneq; rw [hC.hDh1 _ _ hInvB2' hDh]; exact le_sum5_1 MeasureTheory.prob_le_one
      · unfold SixWayIneq
        rw [hC.hStop1 _ _ hAbF (Bool.eq_false_iff.mpr hDh) (by rw [hB2HitField]; rfl)]
        exact le_sum5_2 MeasureTheory.prob_le_one
  have hPureClose : ∀ res?,
      ev1 = pure (res?, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst1.mkSaltCache) →
      ev2 = pure (res?, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst2.mkSaltCache) →
      evB2 = pure ((res?, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, bs.tr.mst.mkSaltCache),
        bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec) →
      evA = pure ((res?, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst1.mkSaltCache), false) →
      evB = pure ((res?, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, monB.mst.mkSaltCache),
        bs.nonB2RootKeys, false) →
      SixWayIneq dir (ev1 >>= fun r => C.k1 (fin1 r)) (ev2 >>= fun r => C.k2 (fin2 r))
        (evB2 >>= fun r => C.kDh (finB2 r)) (evB2 >>= fun r => C.kStop (finB2 r))
        (evA >>= fun r => C.kA (finA r)) (evB >>= fun r => C.kB (finB r)) := by
    intro res? h1 h2 h3 h4 h5
    unfold SixWayIneq; rw [h1, h2, h3, h4, h5]; simp only [pure_bind]
    exact hCloseSync _ _ _ _ _ _ _ _ _ _ (by rw [h2, mem_support_pure_iff]) (by rw [h3, mem_support_pure_iff])
  let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
  let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
  let decRes : DRKey → Bytes → Bytes → Option (DRKey × Bytes × Bytes × Bytes) := fun drKey rk1 ck1_0 =>
    match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
    | none => none
    | some (_, spqrSalt?) => match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt with
      | none => none | some pt => some (drKey, rk1, P.chainKdfNext ck1_0, pt)
  have hDecMatch : ∀ {α : Type} (drKey : DRKey) (rk1 ck1_0 : Bytes)
      (wrap : Option (DRKey × Bytes × Bytes × Bytes) → α),
      (match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none => pure (wrap none)
      | some (_, spqrSalt?) => match P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
          (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
        | none => pure (wrap none)
        | some pt => pure (wrap (some (drKey, rk1, P.chainKdfNext ck1_0, pt)))) =
      (pure (wrap (decRes drKey rk1 ck1_0)) : ProbComp α) := by
    intro _ drKey rk1 ck1_0 _; dsimp only [decRes, ad]
    cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
    | none => rfl
    | some sq =>
      rcases sq with ⟨_, spqrSalt?⟩; dsimp only
      cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
        (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt <;> rfl
  have hCloseDec : ∀ (drKey : DRKey) (rk1 ck1_0 : Bytes) rc' rrc' irc' mkc1 nb b2s b2h,
      (none, rc', rrc', irc', mst2.mkSaltCache) ∈ support ev2 →
      ((none, rc', rrc', irc', bs.tr.mst.mkSaltCache), nb, b2s, b2h) ∈ support evB2 →
      SixWayIneq dir
        (C.k1 (fin1 (decRes drKey rk1 ck1_0, rc', rrc', irc', mkc1)))
        (C.k2 (fin2 (none, rc', rrc', irc', mst2.mkSaltCache)))
        (C.kDh (finB2 ((none, rc', rrc', irc', bs.tr.mst.mkSaltCache), nb, b2s, b2h)))
        (C.kStop (finB2 ((none, rc', rrc', irc', bs.tr.mst.mkSaltCache), nb, b2s, b2h)))
        (C.kA (finA ((none, rc', rrc', irc', mkc1), false)))
        (C.kB (finB ((none, rc', rrc', irc', monB.mst.mkSaltCache), nb,
          match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
          | none => false
          | some (_, spqrSalt?) => (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt).isSome))) := by
    intro drKey rk1 ck1_0 rc' rrc' irc' mkc1 nb b2s b2h h2 hB2
    dsimp only [decRes]
    cases hSpqr : P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
    | none => dsimp only; exact hCloseSync _ _ _ _ _ _ _ _ _ _ h2 hB2
    | some sp =>
      rcases sp with ⟨_, spqrSalt?⟩; dsimp only
      cases hDec : P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt with
      | none => simp only [Option.isSome_none]; exact hCloseSync _ _ _ _ _ _ _ _ _ _ h2 hB2
      | some _ => simp only [Option.isSome_some]; exact hWinF false _ _ _ _ _ _ _ _ _ _ h2 hB2
  cases hMatch : hstDec1.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    by_cases hEph : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) = true
    · let resG4 : Option (DRKey × Bytes × Bytes × Bytes) :=
        match P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
        | none => none
        | some (_, spqrSalt?) =>
          if sameSaltKey spqrSalt? s.spqrSalt? && ad == s.ad && msg.aeadCt == s.aeadCt then
            some (s.drKey, s.rk1, s.ck1_1, s.msgPlain)
          else none
      have hS2 : ev2 = pure (resG4, hstDec1.base.roCache, hstDec1.base.rootRoCache,
          mst1.idealRootCache, mst2.mkSaltCache) := by
        unfold ev2; rw [hDec2Eq]; unfold evalAuthM5RecvSchedule; rw [hSync.irc_2]
        simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.forcedNone,
          hMatch, hEph, ↓reduceIte, pure_bind, resG4, ad]
        cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
        | none => rfl | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> rfl
      have hSB2 : evB2 = pure ((resG4, hstDec1.base.roCache, hstDec1.base.rootRoCache,
          mst1.idealRootCache, bs.tr.mst.mkSaltCache),
          bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec) := by
        unfold evB2; rw [hDecBEq]; unfold evalAuthM5B2RecvSchedule; dsimp only; rw [hSync.irc_bs, hMatch]
        simp only [hEph, ↓reduceIte, resG4]; cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg <;> rfl
      have hSB : evB = pure ((resG4, hstDec1.base.roCache, hstDec1.base.rootRoCache,
          mst1.idealRootCache, monB.mst.mkSaltCache), bs.nonB2RootKeys, false) := by
        unfold evB; rw [hDecMEq]; unfold evalAuthM5MonBRecvSchedule; dsimp only
        rw [hSync.irc_monB, hSync.nonB2_eq, hMatch]; simp only [hEph, ↓reduceIte, resG4, ad]
        cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
        | none => rfl | some sp => rcases sp with ⟨_, _⟩; dsimp only; split_ifs <;> rfl
      cases hSpqr : P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none =>
        have hR : resG4 = none := by simp only [resG4, hSpqr]
        rw [hR] at hS2 hSB2 hSB
        exact hPureClose none
          (by unfold ev1 evalAuthM5RecvSchedule; simp only [AuthM5Stage.idealRkSend, hMatch, hEph, ↓reduceIte, pure_bind, hSpqr])
          hS2 hSB2
          (by unfold evA; rw [hDecAEq]; unfold evalAuthM5MonARecvSchedule; dsimp only; rw [hIrcAEq, hMkcAEq, hMatch]; simp only [hEph, ↓reduceIte, hSpqr])
          hSB
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩
        by_cases hSalt : sameSaltKey spqrSalt? s.spqrSalt? = true
        · have hS1 : ev1 = pure (match P.aeadDec s.deriveMessageKeys ad msg.aeadCt with
              | none => (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst1.mkSaltCache)
              | some pt => (some (s.drKey, s.rk1, s.ck1_1, pt), hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst1.mkSaltCache)) := by
            unfold ev1 evalAuthM5RecvSchedule
            simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.forcedNone,
              AuthM5Stage.idealMkSend, hMatch, hEph, ↓reduceIte, pure_bind, hSpqr, hSalt, Bool.false_eq_true]
            dsimp only [ad]; cases P.aeadDec s.deriveMessageKeys (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt <;> rfl
          have hSA_if : evA = if (ad == s.ad && msg.aeadCt == s.aeadCt) = true then
              pure ((some (s.drKey, s.rk1, s.ck1_1, s.msgPlain), hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst1.mkSaltCache), false)
            else pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst1.mkSaltCache),
              (P.aeadDec s.deriveMessageKeys ad msg.aeadCt).isSome) := by
            unfold evA; rw [hDecAEq]; unfold evalAuthM5MonARecvSchedule; dsimp only; rw [hIrcAEq, hMkcAEq, hMatch]
            simp only [hEph, ↓reduceIte, hSpqr, hSalt]; rfl
          by_cases hRep : (ad == s.ad && msg.aeadCt == s.aeadCt) = true
          · have hR : resG4 = some (s.drKey, s.rk1, s.ck1_1, s.msgPlain) := by
              simp only [resG4, hSpqr, hSalt, Bool.true_and, hRep, ↓reduceIte]
            rw [hR] at hS2 hSB2 hSB; simp only [hRep, ↓reduceIte] at hSA_if
            have hRepP := Bool.and_eq_true_iff.mp hRep
            have hDec : P.aeadDec s.deriveMessageKeys ad msg.aeadCt = some s.msgPlain := by
              rw [beq_iff_eq.mp hRepP.1, beq_iff_eq.mp hRepP.2,
                hSync.validAead s (List.mem_of_find?_eq_some hMatch)]
              exact hP.toWellFormedPrimitivesδ.aead_corr s.deriveMessageKeys s.ad s.msgPlain
            exact hPureClose _ (by simpa [hDec] using hS1) hS2 hSB2 hSA_if hSB
          · have hRepF := Bool.eq_false_iff.mpr hRep
            have hR : resG4 = none := by
              simp only [resG4, hSpqr, hSalt, Bool.true_and, hRepF, Bool.false_eq_true, ↓reduceIte]
            rw [hR] at hS2 hSB2 hSB; simp only [hRepF, Bool.false_eq_true, ↓reduceIte] at hSA_if
            cases hDec : P.aeadDec s.deriveMessageKeys ad msg.aeadCt with
            | none => exact hPureClose none (by simpa [hDec] using hS1) hS2 hSB2 (by simpa [hDec] using hSA_if) hSB
            | some pt =>
              unfold SixWayIneq; rw [hS1, hS2, hSB2, hSA_if, hSB]; simp only [hDec, Option.isSome_some, pure_bind]
              exact hWinF true _ _ _ _ _ _ _ _ _ _ (by rw [hS2, mem_support_pure_iff]) (by rw [hSB2, mem_support_pure_iff])
        · have hSaltF := Bool.eq_false_iff.mpr hSalt
          have hR : resG4 = none := by
            simp only [resG4, hSpqr, hSaltF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hR] at hS2 hSB2 hSB
          let mx := evalMkSaltCache mst1.mkSaltCache s.sid (effectiveHkdfSaltBytes spqrSalt?)
          have hS1 : ev1 = mx >>= fun (mk, mkc') => pure (match P.aeadDec mk ad msg.aeadCt with
              | none => (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mkc')
              | some pt => (some (s.drKey, s.rk1, s.ck1_1, pt), hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mkc')) := by
            unfold ev1 evalAuthM5RecvSchedule
            simp only [AuthM5Stage.idealRkSend, AuthM5Stage.idealCkSend, AuthM5Stage.forcedNone,
              AuthM5Stage.idealMkSend, hMatch, hEph, ↓reduceIte, pure_bind, hSpqr, hSaltF, Bool.false_eq_true]
            exact bind_congr fun ⟨mk, _⟩ => by dsimp only [ad]; cases P.aeadDec mk (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt <;> rfl
          have hSA : evA = mx >>= fun (mk, mkc') =>
              pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mkc'), (P.aeadDec mk ad msg.aeadCt).isSome) := by
            unfold evA; rw [hDecAEq]; unfold evalAuthM5MonARecvSchedule; dsimp only; rw [hIrcAEq, hMkcAEq, hMatch]
            simp only [hEph, ↓reduceIte, hSpqr, hSaltF, Bool.false_eq_true]; rfl
          have hSup2 : (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, mst2.mkSaltCache) ∈ support ev2 := by rw [hS2, mem_support_pure_iff]
          have hSupB2 : ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, mst1.idealRootCache, bs.tr.mst.mkSaltCache),
              bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec) ∈ support evB2 := by rw [hSB2, mem_support_pure_iff]
          unfold SixWayIneq; rw [hS1, hS2, hSB2, hSA, hSB]; simp only [bind_assoc, pure_bind]
          have hL : ∀ f1 e2, 𝒟[if dir then mx >>= f1 else e2] {true} = 𝒟[mx >>= fun p => if dir then f1 p else e2] {true} :=
            fun _ _ => by cases dir with | false => exact (evalDist_const_bind_eq mx _).symm | true => rfl
          have hR' : ∀ f1 e2, 𝒟[if dir then e2 else mx >>= f1] {true} = 𝒟[mx >>= fun p => if dir then e2 else f1 p] {true} :=
            fun _ _ => by cases dir with | false => rfl | true => exact (evalDist_const_bind_eq mx _).symm
          rw [hL, hR', ← evalDist_const_bind_eq mx (C.kDh _), ← evalDist_const_bind_eq mx (C.kStop _), ← evalDist_const_bind_eq mx (C.kB _)]
          refine evalDist_bind_true_le_sum5 mx _ _ _ _ _ _ (fun ⟨mk, _⟩ _ => ?_)
          cases hDec : P.aeadDec mk ad msg.aeadCt with
          | none => simp only [Option.isSome_none]; exact hCloseSync _ _ _ _ _ _ _ _ _ _ hSup2 hSupB2
          | some _ => simp only [Option.isSome_some]; exact hWinF true _ _ _ _ _ _ _ _ _ _ hSup2 hSupB2
    · have hEphF := Bool.eq_false_iff.mpr hEph
      let mx := evalIdealRootCache mst1.idealRootCache s.sid dhRatchet
      have hS1 : ev1 = mx >>= fun ((rk1, ck1_0), irc') =>
          pure (decRes s.drKey rk1 ck1_0, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', mst1.mkSaltCache) := by
        unfold ev1 evalAuthM5RecvSchedule; simp only [AuthM5Stage.forcedNone, hMatch, hEphF, Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact bind_congr fun ⟨⟨rk1, ck1_0⟩, irc'⟩ =>
          hDecMatch s.drKey rk1 ck1_0 (fun r => (r, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', mst1.mkSaltCache))
      have hS2 : ev2 = mx >>= fun (_, irc') => pure (none, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', mst2.mkSaltCache) := by
        unfold ev2; rw [hDec2Eq]; unfold evalAuthM5RecvSchedule; rw [hSync.irc_2]; simp only [AuthM5Stage.forcedNone, hMatch, hEphF, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl
      have hSB2 : evB2 = mx >>= fun (_, irc') => pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', bs.tr.mst.mkSaltCache),
          bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec) := by
        unfold evB2; rw [hDecBEq]; unfold evalAuthM5B2RecvSchedule; dsimp only; rw [hSync.irc_bs, hMatch]; simp only [hEphF, Bool.false_eq_true, ↓reduceIte]; rfl
      have hSA : evA = mx >>= fun (_, irc') => pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', mst1.mkSaltCache), false) := by
        unfold evA; rw [hDecAEq]; unfold evalAuthM5MonARecvSchedule; dsimp only; rw [hIrcAEq, hMkcAEq, hMatch]; simp only [hEphF, Bool.false_eq_true, ↓reduceIte]; rfl
      have hSB : evB = mx >>= fun ((_, ck1_0), irc') =>
          pure ((none, hstDec1.base.roCache, hstDec1.base.rootRoCache, irc', monB.mst.mkSaltCache), bs.nonB2RootKeys,
            match P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
            | none => false
            | some (_, spqrSalt?) => (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt).isSome) := by
        unfold evB; rw [hDecMEq]; unfold evalAuthM5MonBRecvSchedule; dsimp only; rw [hSync.irc_monB, hSync.nonB2_eq, hMatch]; simp only [hEphF, Bool.false_eq_true, ↓reduceIte]; rfl
      unfold SixWayIneq; rw [hS1, hS2, hSB2, hSA, hSB]; simp only [bind_assoc, pure_bind]; rw [if_bind_comm_m, if_bind_comm_m]
      refine evalDist_bind_true_le_sum5 mx _ _ _ _ _ _ (fun ⟨⟨rk1, ck1_0⟩, irc'⟩ hMx => ?_)
      exact hCloseDec s.drKey rk1 ck1_0 hstDec1.base.roCache hstDec1.base.rootRoCache irc'
        mst1.mkSaltCache bs.nonB2RootKeys bs.b2SrcRecs bs.b2RootHitAtRec
        (by rw [hS2, MonadAttach.mem_support_bind]; exact ⟨_, hMx, by rw [mem_support_pure_iff]⟩)
        (by rw [hSB2, MonadAttach.mem_support_bind]; exact ⟨_, hMx, by rw [mem_support_pure_iff]⟩)
  | none =>
    let mxPair := evalHkdfOrRo true P hstDec1.base.roCache secrets >>= fun p1 =>
      evalRootKdfOrRo true P hstDec1.base.rootRoCache p1.1.rootKey dhRatchet >>= fun p2 => pure (p1, p2)
    have hS1 : ev1 = mxPair >>= fun ((drKey, rc'), ((rk1, ck1_0), rrc')) =>
        pure (decRes drKey rk1 ck1_0, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache) := by
      unfold ev1 evalAuthM5RecvSchedule; dsimp only [mxPair]
      simp only [AuthM5Stage.forcedNone, hMatch, Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
        hDecMatch drKey rk1 ck1_0 (fun res? => (res?, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache))
    cases hBind : (findHonestPrincipal P hstDec1.base.principals msg.hdr.ikAPk).bind
        (fun (sIdx, sEntry) => if !sEntry.corrupted then some sIdx else none) with
    | none =>
      have hForceCases : findHonestPrincipal P hstDec1.base.principals msg.hdr.ikAPk = none ∨
          ∃ sp, findHonestPrincipal P hstDec1.base.principals msg.hdr.ikAPk = some sp ∧ sp.2.corrupted = true := by
        cases hFP : findHonestPrincipal P hstDec1.base.principals msg.hdr.ikAPk with
        | none => exact Or.inl rfl
        | some sp =>
          rw [hFP] at hBind; dsimp only [Option.bind_some] at hBind
          cases hC : sp.2.corrupted
          · simp only [hC, Bool.not_false, ↓reduceIte] at hBind; cases hBind
          · exact Or.inr ⟨sp, rfl, hC⟩
      have hS2 : ev2 = mxPair >>= fun ((drKey, rc'), ((rk1, ck1_0), rrc')) =>
          pure (decRes drKey rk1 ck1_0, rc', rrc', mst1.idealRootCache, mst2.mkSaltCache) := by
        unfold ev2; rw [hDec2Eq]; unfold evalAuthM5RecvSchedule; dsimp only [mxPair]; rw [hSync.irc_2]
        rcases hForceCases with hFP | ⟨sp, hFP, hCT⟩
        · simp only [AuthM5Stage.forcedNone, hMatch, hFP, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
            hDecMatch drKey rk1 ck1_0 (fun res? => (res?, rc', rrc', mst1.idealRootCache, mst2.mkSaltCache))
        · simp only [AuthM5Stage.forcedNone, hMatch, hFP, hCT, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
            hDecMatch drKey rk1 ck1_0 (fun res? => (res?, rc', rrc', mst1.idealRootCache, mst2.mkSaltCache))
      have hSB2 : evB2 = mxPair >>= fun ((drKey, rc'), ((rk1, ck1_0), rrc')) =>
          pure ((decRes drKey rk1 ck1_0, rc', rrc', mst1.idealRootCache, bs.tr.mst.mkSaltCache),
            drKey.rootKey :: bs.nonB2RootKeys, bs.b2SrcRecs, bs.b2RootHitAtRec) := by
        unfold evB2; rw [hDecBEq]; unfold evalAuthM5B2RecvSchedule evalAuthM5B2RecvNonB2; dsimp only [mxPair]
        rw [hSync.irc_bs, hMatch, hBind]; simp only [bind_assoc, pure_bind]; rfl
      have hSA : evA = mxPair >>= fun ((drKey, rc'), ((rk1, ck1_0), rrc')) =>
          pure ((decRes drKey rk1 ck1_0, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache), false) := by
        unfold evA; rw [hDecAEq]; unfold evalAuthM5MonARecvSchedule; dsimp only [mxPair]; rw [hIrcAEq, hMkcAEq, hMatch]
        rcases hForceCases with hFP | ⟨sp, hFP, hCT⟩
        · simp only [hFP, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
            hDecMatch drKey rk1 ck1_0 (fun res? => ((res?, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache), false))
        · simp only [hFP, hCT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
            hDecMatch drKey rk1 ck1_0 (fun res? => ((res?, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache), false))
      have hSB : evB = mxPair >>= fun ((drKey, rc'), ((rk1, ck1_0), rrc')) =>
          pure ((decRes drKey rk1 ck1_0, rc', rrc', mst1.idealRootCache, monB.mst.mkSaltCache), drKey.rootKey :: bs.nonB2RootKeys, false) := by
        unfold evB; rw [hDecMEq]; unfold evalAuthM5MonBRecvSchedule; dsimp only [mxPair]; rw [hSync.irc_monB, hSync.nonB2_eq, hMatch]
        rcases hForceCases with hFP | ⟨sp, hFP, hCT⟩
        · simp only [hFP, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
            hDecMatch drKey rk1 ck1_0 (fun res? => ((res?, rc', rrc', mst1.idealRootCache, monB.mst.mkSaltCache), drKey.rootKey :: bs.nonB2RootKeys, false))
        · simp only [hFP, hCT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun ⟨drKey, rc'⟩ => bind_congr fun ⟨⟨rk1, ck1_0⟩, rrc'⟩ =>
            hDecMatch drKey rk1 ck1_0 (fun res? => ((res?, rc', rrc', mst1.idealRootCache, monB.mst.mkSaltCache), drKey.rootKey :: bs.nonB2RootKeys, false))
      unfold SixWayIneq; rw [hS1, hS2, hSB2, hSA, hSB]; simp only [bind_assoc, pure_bind]; rw [if_bind_comm_m, if_bind_comm_m]
      refine evalDist_bind_true_le_sum5 mxPair _ _ _ _ _ _ (fun ⟨⟨drKey, rc'⟩, ⟨⟨rk1, ck1_0⟩, rrc'⟩⟩ hMx => ?_)
      exact hCloseSync _ _ _ _ _ _ _ _ _ _
        (by rw [hS2, MonadAttach.mem_support_bind]; exact ⟨_, hMx, by rw [mem_support_pure_iff]⟩)
        (by rw [hSB2, MonadAttach.mem_support_bind]; exact ⟨_, hMx, by rw [mem_support_pure_iff]⟩)
    | some sIdx =>
      obtain ⟨sp, hFP, hCF⟩ : ∃ sp, findHonestPrincipal P hstDec1.base.principals msg.hdr.ikAPk = some sp ∧ sp.2.corrupted = false := by
        cases hFP : findHonestPrincipal P hstDec1.base.principals msg.hdr.ikAPk with
        | none => rw [hFP] at hBind; cases hBind
        | some sp =>
          rw [hFP] at hBind; dsimp only [Option.bind_some] at hBind
          cases hC : sp.2.corrupted
          · exact ⟨sp, rfl, hC⟩
          · simp only [hC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBind; cases hBind
      have hS2 : ev2 = mxPair >>= fun ((_, rc'), (_, rrc')) =>
          pure (none, rc', rrc', mst1.idealRootCache, mst2.mkSaltCache) := by
        unfold ev2; rw [hDec2Eq]; unfold evalAuthM5RecvSchedule; dsimp only [mxPair]; rw [hSync.irc_2]
        simp only [AuthM5Stage.forcedNone, hMatch, hFP, hCF, Bool.not_false, Bool.and_true, ↓reduceIte, bind_assoc, pure_bind]
        exact bind_congr fun ⟨_, _⟩ => bind_congr fun ⟨⟨_, _⟩, _⟩ => rfl
      let wasMiss : Bool := (hstDec1.base.roCache.find? (fun (inp, _) => inp == secrets)).isNone
      let mkB2Src (rk : Bytes) : List AuthM5B2SrcRec :=
        if wasMiss then
          { srcSlot := bs.recvCount, uIdx := sIdx, bKey := (kVal, jVal),
            secrets := secrets, rkStar := rk } :: bs.b2SrcRecs
        else bs.b2SrcRecs
      have hSB2 : evB2 = mxPair >>= fun ((drKey, rc'), (_, rrc')) =>
          pure ((none, rc', rrc', mst1.idealRootCache, bs.tr.mst.mkSaltCache), bs.nonB2RootKeys,
            mkB2Src drKey.rootKey,
            (if bs.nonB2RootKeys.contains drKey.rootKey then bs.recvCount :: bs.b2RootHitAtRec else bs.b2RootHitAtRec)) := by
        unfold evB2; rw [hDecBEq]; unfold evalAuthM5B2RecvSchedule; dsimp only [mxPair, mkB2Src]; rw [hSync.irc_bs, hMatch, hBind]
        simp only [evalHkdfOrRo, Bool.not_true, Bool.false_eq_true, ↓reduceIte, wasMiss]
        cases hRoF : hstDec1.base.roCache.find? (fun (inp, _) => inp == secrets) with
        | none =>
          have hNeq : ((none : Option ℕ) == some bs.recvCount) = false := rfl
          simp only [hNeq, Option.isNone_none, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun _ => bind_congr fun ⟨⟨_, _⟩, _⟩ => rfl
        | some _ =>
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
          exact bind_congr fun ⟨⟨_, _⟩, _⟩ => rfl
      have hSA : evA = mxPair >>= fun ((_, rc'), (_, rrc')) =>
          pure ((none, rc', rrc', mst1.idealRootCache, mst1.mkSaltCache), false) := by
        unfold evA; rw [hDecAEq]; unfold evalAuthM5MonARecvSchedule; dsimp only [mxPair]; rw [hIrcAEq, hMkcAEq, hMatch]
        simp only [hFP, hCF, Bool.not_false, ↓reduceIte, bind_assoc, pure_bind]
        exact bind_congr fun ⟨_, _⟩ => bind_congr fun ⟨⟨_, _⟩, _⟩ => rfl
      have hSB : evB = mxPair >>= fun ((drKey, rc'), ((_, ck1_0), rrc')) =>
          pure ((none, rc', rrc', mst1.idealRootCache, monB.mst.mkSaltCache), bs.nonB2RootKeys,
            if bs.nonB2RootKeys.contains drKey.rootKey then false
            else match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
              | none => false
              | some (_, spqrSalt?) => (P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?) ad msg.aeadCt).isSome) := by
        unfold evB; rw [hDecMEq]; unfold evalAuthM5MonBRecvSchedule; dsimp only [mxPair]; rw [hSync.irc_monB, hSync.nonB2_eq, hMatch]
        simp only [hFP, hCF, Bool.not_false, ↓reduceIte, bind_assoc, pure_bind]
        exact bind_congr fun ⟨_, _⟩ => bind_congr fun ⟨⟨_, _⟩, _⟩ => rfl
      unfold SixWayIneq; rw [hS1, hS2, hSB2, hSA, hSB]; simp only [bind_assoc, pure_bind]; rw [if_bind_comm_m, if_bind_comm_m]
      refine evalDist_bind_true_le_sum5 mxPair _ _ _ _ _ _ (fun ⟨⟨drKey, rc'⟩, ⟨⟨rk1, ck1_0⟩, rrc'⟩⟩ hMx => ?_)
      have hSup2 : (none, rc', rrc', mst1.idealRootCache, mst2.mkSaltCache) ∈ support ev2 := by
        rw [hS2, MonadAttach.mem_support_bind]; exact ⟨_, hMx, by rw [mem_support_pure_iff]⟩
      have hSupB2 : ((none, rc', rrc', mst1.idealRootCache, bs.tr.mst.mkSaltCache), bs.nonB2RootKeys,
          mkB2Src drKey.rootKey,
          (if bs.nonB2RootKeys.contains drKey.rootKey then bs.recvCount :: bs.b2RootHitAtRec else bs.b2RootHitAtRec)) ∈ support evB2 := by
        rw [hSB2, MonadAttach.mem_support_bind]; exact ⟨_, hMx, by rw [mem_support_pure_iff]⟩
      by_cases hHit : bs.nonB2RootKeys.contains drKey.rootKey = true
      · simp only [hHit, ↓reduceIte] at hSupB2 ⊢
        exact hWinB2Hit (decRes drKey rk1 ck1_0) none rc' rrc' mst1.idealRootCache mst1.mkSaltCache bs.nonB2RootKeys _ false false hSup2 hSupB2
      · simp only [Bool.eq_false_iff.mpr hHit, Bool.false_eq_true, ↓reduceIte] at hSupB2 ⊢
        exact hCloseDec drKey rk1 ck1_0 rc' rrc' mst1.idealRootCache mst1.mkSaltCache bs.nonB2RootKeys _ _ hSup2 hSupB2

private theorem sixWay_recv_common_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (dir : Bool)
    (q : AuthQuery S) (kVal jVal : ℕ) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (remT remRR remS remR : ℕ)
    (mst1 mst2 : AuthM5State S) (bs bsStop : AuthM5B2TraceState S)
    (monA : AuthM5MonAState S) (monB : AuthM5MonBState S)
    (hSync : SixWaySyncM5 b P (remT + 1) remRR remS remR mst1 mst2 bs bsStop monA monB)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (rKem : _root_.SignalPqxdh.Security.RecvKemRecord)
    (respRecs' : List AuthRespRecord)
    (fin : Bool → AuthHybridState S → AuthM5RecvScheduleRes S → AuthResponse × AuthM5State S)
    (C : SixWayConts S) (hC : SixWayStepHyp b P dir q remT remRR remS remR C)
    (h1Eq : authM5Step .g3_8_send true S P q mst1 =
      evalAuthM5RecvSchedule .g3_8_send P { mst1 with hyb := addRK mst1.hyb rKem } kEntry bEntry opkPk? secrets msg >>=
        fun r => pure (fin true (addRK mst1.hyb rKem) r))
    (h2Eq : authM5Step .g4_fn false S P q mst2 =
      evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := addRK mst2.hyb rKem } kEntry bEntry opkPk? secrets msg >>=
        fun r => pure (fin false (addRK mst2.hyb rKem) r))
    (hB2Eq : authM5B2StepCore false none sampleBytes32 S P q bs =
      evalAuthM5B2RecvSchedule false none sampleBytes32 P
        { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := addRK bs.tr.mst.hyb rKem } } }
        kVal jVal kEntry bEntry opkPk? secrets msg >>= fun (schedRes, nonB2', b2Src', b2Hit') =>
        let (resp, mst') := fin false (addRK bs.tr.mst.hyb rKem) schedRes
        pure (resp, { bs with
          tr := { bs.tr with mst := mst', respRecs := respRecs' },
          recvCount := bs.recvCount + 1, nonB2RootKeys := nonB2', b2SrcRecs := b2Src', b2RootHitAtRec := b2Hit' }))
    (hAEq : authM5MonAStep S P q monA =
      evalAuthM5MonARecvSchedule P { monA.mst with hyb := addRK monA.mst.hyb rKem } kEntry bEntry opkPk? secrets msg >>=
        fun (schedRes, fA) =>
        let (resp, mst') := fin false (addRK monA.mst.hyb rKem) schedRes
        pure (resp, { mst := mst', forgedA := monA.forgedA || fA }))
    (hBEq : authM5MonBStep 0 S P q monB =
      evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := addRK monB.mst.hyb rKem } }
        kEntry bEntry opkPk? secrets msg >>= fun (schedRes, nonB2', fB) =>
        let (resp, mst') := fin false (addRK monB.mst.hyb rKem) schedRes
        pure (resp, {
          mst := mst', sendCount := monB.sendCount, recvCount := monB.recvCount + 1,
          nonB2RootKeys := nonB2', forgedBNoHit := monB.forgedBNoHit || fB }))
    (hCleanAndTF : ∀ res? rc rrc irc,
      (res?, rc, rrc, irc, mst1.mkSaltCache) ∈
        support (evalAuthM5RecvSchedule .g4_fn P { mst1 with hyb := addRK mst1.hyb rKem } kEntry bEntry opkPk? secrets msg) →
      AuthCleanSessionInvM5 P S (fin false (addRK mst1.hyb rKem) (res?, rc, rrc, irc, mst1.mkSaltCache)).2 ∧
      fin true (addRK mst1.hyb rKem) (res?, rc, rrc, irc, mst1.mkSaltCache) =
        fin false (addRK mst1.hyb rKem) (res?, rc, rrc, irc, mst1.mkSaltCache))
    (hFinProps : ∀ ch res? rc rrc irc mkc mkc',
      let f := fin ch (addRK mst1.hyb rKem) (res?, rc, rrc, irc, mkc)
      let f' := fin ch (addRK mst1.hyb rKem) (res?, rc, rrc, irc, mkc')
      f.1 = f'.1 ∧ f.2.hyb = f'.2.hyb ∧ f.2.idealRootCache = f'.2.idealRootCache ∧
      f.2.mkSaltCache = mkc ∧ f.2.hyb.idealSessions = mst1.hyb.idealSessions ∧
      AuthHybridExtends P (fin true (addRK mst1.hyb rKem) (none, rc, rrc, irc, mkc')).2.hyb f.2.hyb) :
    SixWayIneq dir
      (authM5Step .g3_8_send true S P q mst1 >>= C.k1)
      (authM5Step .g4_fn false S P q mst2 >>= C.k2)
      (authM5B2StepCore false none sampleBytes32 S P q bs >>= C.kDh)
      (authM5B2StepCore false none sampleBytes32 S P q bs >>= C.kStop)
      (authM5MonAStep S P q monA >>= C.kA)
      (authM5MonBStep 0 S P q monB >>= C.kB) := by
  let hstDec1 := addRK mst1.hyb rKem
  let hstDec2 := addRK mst2.hyb rKem
  let hstDecB := addRK bs.tr.mst.hyb rKem
  let hstDecA := addRK monA.mst.hyb rKem
  let hstDecM := addRK monB.mst.hyb rKem
  have hDec2Eq : hstDec2 = hstDec1 := by dsimp only [hstDec2, hstDec1, addRK]; rw [hSync.hyb_2]
  have hDecBEq : hstDecB = hstDec1 := by dsimp only [hstDecB, hstDec1, addRK]; rw [hSync.hyb_bs]
  have hDecAEq : hstDecA = hstDec1 := by dsimp only [hstDecA, hstDec1, addRK]; rw [← hSync.mst1_eq_monA]
  have hDecMEq : hstDecM = hstDec1 := by dsimp only [hstDecM, hstDec1, addRK]; rw [hSync.hyb_monB]
  let fin1 := fin true hstDec1
  let fin2 := fin false hstDec2
  let finB2 : AuthM5B2RecvSchedRes S → AuthResponse × AuthM5B2TraceState S :=
    fun (schedRes, nonB2', b2Src', b2Hit') =>
      let (resp, mst') := fin false hstDecB schedRes
      (resp, { bs with
        tr := { bs.tr with mst := mst', respRecs := respRecs' },
        recvCount := bs.recvCount + 1, nonB2RootKeys := nonB2',
        b2SrcRecs := b2Src', b2RootHitAtRec := b2Hit' })
  let finA : AuthM5RecvScheduleRes S × Bool → AuthResponse × AuthM5MonAState S :=
    fun (schedRes, fA) => let (resp, mst') := fin false hstDecA schedRes; (resp, { mst := mst', forgedA := monA.forgedA || fA })
  let finB : AuthM5RecvScheduleRes S × List Bytes × Bool → AuthResponse × AuthM5MonBState S :=
    fun (schedRes, nonB2', fB) =>
      let (resp, mst') := fin false hstDecM schedRes
      (resp, {
        mst := mst', sendCount := monB.sendCount, recvCount := monB.recvCount + 1,
        nonB2RootKeys := nonB2', forgedBNoHit := monB.forgedBNoHit || fB })
  unfold SixWayIneq; rw [h1Eq, h2Eq, hB2Eq, hAEq, hBEq]; simp only [bind_assoc, pure_bind]
  refine sixWay_recvSchedule_le b P hP dir q kVal jVal kEntry bEntry opkPk? secrets msg
    remT remRR remS remR mst1 mst2 bs monA monB
    ⟨hSync.mst1_eq_monA, hSync.hyb_2, hSync.irc_2, hSync.hyb_bs, hSync.irc_bs, rfl,
      hSync.hyb_monB, hSync.irc_monB, hSync.nonB2_eq, hSync.invB2, hSync.clean, hSync.validAead,
      hSync.notAbort, hSync.notDh1, hSync.b2HitEmpty, hSync.notForgedA, hSync.notForgedB⟩
    hRoRootPos hSendPos hRecvPos rKem fin1 fin2 finB2 finA finB C hC ?_ ?_ (fun _ _ _ _ _ _ _ => rfl)
  · intro res? rc rrc irc mkc1 nb b2s b2h fA fB sr1 sr2 srB2 srMB f1 f2 fB2 fMA fMB hSup2 hSupB2
    have hSup1 : (res?, rc, rrc, irc, mst1.mkSaltCache) ∈
        support (evalAuthM5RecvSchedule .g4_fn P { mst1 with hyb := hstDec1 } kEntry bEntry opkPk? secrets msg) := by
      rw [evalAuthM5RecvSchedule_g4_ignore_mkc P { mst1 with hyb := hstDec1 } { mst2 with hyb := hstDec2 }
        kEntry bEntry opkPk? secrets msg hDec2Eq.symm hSync.irc_2.symm, support_map]
      exact Set.mem_image_of_mem _ hSup2
    obtain ⟨hCl0, hTF0⟩ := hCleanAndTF res? rc rrc irc hSup1
    have hTFEq : fin true hstDec1 sr1 = fin false hstDec1 sr1 := by
      have h1 := hFinProps true res? rc rrc irc mkc1 mst1.mkSaltCache
      have h2 := hFinProps false res? rc rrc irc mkc1 mst1.mkSaltCache
      exact Prod.ext (h1.1.trans ((congrArg Prod.fst hTF0).trans h2.1.symm))
        (authM5State_ext
          (h1.2.1.trans ((congrArg (fun x => x.2.hyb) hTF0).trans h2.2.1.symm))
          (h1.2.2.1.trans ((congrArg (fun x => x.2.idealRootCache) hTF0).trans h2.2.2.1.symm))
          (h1.2.2.2.1.trans h2.2.2.2.1.symm))
    have hFP := hFinProps false res? rc rrc irc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_,
      authCleanSessionInvM5_of_hyb_eq
        (by dsimp only [f1, fin1, sr1]; rw [hTFEq]; exact (hFP mkc1 mst1.mkSaltCache).2.1) hCl0,
      validIdealAead_of_same_ideal
        (by dsimp only [f1, fin1, sr1]; rw [hTFEq]; exact (hFP mkc1 mkc1).2.2.2.2.1) hSync.validAead,
      by rw [hB2Eq, MonadAttach.mem_support_bind]; exact ⟨(srB2, nb, b2s, b2h), hSupB2, by rw [mem_support_pure_iff]⟩⟩
    all_goals dsimp only [f1, f2, fB2, fMA, fMB, fin1, fin2, finB2, finA, finB, sr1, sr2, srB2, srMB]
    all_goals first
      | (rw [hTFEq, hDecAEq])
      | (rw [hSync.notForgedA, Bool.false_or])
      | (rw [hSync.notForgedB, Bool.false_or])
      | (rw [hTFEq, hDec2Eq]; exact (hFP _ _).1)
      | (rw [hDecBEq, hDec2Eq]; exact (hFP _ _).1)
      | (rw [hDecAEq, hDec2Eq]; exact (hFP _ _).1)
      | (rw [hDecMEq, hDec2Eq]; exact (hFP _ _).1)
      | (rw [hTFEq, hDec2Eq]; exact (hFP _ _).2.1)
      | (rw [hTFEq, hDec2Eq]; exact (hFP _ _).2.2.1)
      | (rw [hTFEq, hDecBEq]; exact (hFP _ _).2.1)
      | (rw [hTFEq, hDecBEq]; exact (hFP _ _).2.2.1)
      | (rw [hTFEq, hDecMEq]; exact (hFP _ _).2.1)
      | (rw [hTFEq, hDecMEq]; exact (hFP _ _).2.2.1)
  · intro res1? res2? rc rrc irc mkc1 hAb
    refine ⟨isAuthG3Abort_mono_of_extends P (hFinProps true res1? rc rrc irc mkc1 mkc1).2.2.2.2.2 hAb, ?_⟩
    dsimp only [fin2]; rw [hDec2Eq]
    exact isAuthG3Abort_mono_of_extends P (hFinProps false res2? rc rrc irc mst2.mkSaltCache mkc1).2.2.2.2.2 hAb

/-- Unified receive-step decision tree shared by all five M5 receive implementations. -/
private def recvDispatch {S : Setup} {α : Type} (P : Primitives) (hyb : AuthHybridState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (slot : Fin S.N_opk ⊕ Fin S.N_no_opk) (msg : PreKeyMsg)
    (early : ProbComp α)
    (cont : PrincipalEntry → SpkBundleEntry → Option OpkEntry →
      List (ℕ × UInt32 × UInt32 × Bytes) → Bytes → ProbComp α) : ProbComp α := do
  let opkHdr? := match slot with | .inl o => some (UInt32.ofNat o.val) | .inr _ => none
  let isUsed := match slot with
    | .inl o => hyb.base.usedRecvOPK.contains (k.val, j.val, o.val)
    | .inr l => hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val)
  if !(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == opkHdr? && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32) then early
  else if isUsed then early
  else if !koskSenderOk P hyb.base.principals hyb.base.advKeys msg.hdr.ikAPk then early
  else
    let some (_, kEntry) := hyb.base.principals.find? (fun (idx, _) => idx == k.val) | early
    let some (_, bEntry) := hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) | early
    match slot with
    | .inl o =>
      let some (_, oEntry) := hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) | early
      if oEntry.consumed then early
      else
        let (replayOk, usedTriples') := checkAndMarkKyberBaseKeySeen hyb.base.seenKyberBaseKeys
          k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
        if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then early
        else
          let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | early
          cont kEntry bEntry (some oEntry) usedTriples' ss
    | .inr _ =>
      let (replayOk, usedTriples') := checkAndMarkKyberBaseKeySeen hyb.base.seenKyberBaseKeys
        k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
      if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then early
      else
        let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | early
        cont kEntry bEntry none usedTriples' ss

private abbrev RecvDispatchResult {S : Setup} (P : Primitives) (hyb : AuthHybridState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (slot : Fin S.N_opk ⊕ Fin S.N_no_opk) (msg : PreKeyMsg) : Prop :=
  (∀ {α : Type} (early : ProbComp α) cont, recvDispatch P hyb k j slot msg early cont = early) ∨
  (∃ (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry? : Option OpkEntry) (ss : Bytes),
    (k.val, kEntry) ∈ hyb.base.principals ∧
    ((k.val, j.val), bEntry) ∈ hyb.base.spkBundles ∧
    msg.hdr.spkId = UInt32.ofNat j.val ∧ msg.hdr.pqspkId = UInt32.ofNat j.val ∧
    (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ hyb.base.seenKyberBaseKeys ∧
    P.isCanonical msg.hdr.ekAPk = true ∧
    (match slot with | .inl _ => oEntry?.isSome = true | .inr _ => oEntry? = none) ∧
    ∀ {α : Type} (early : ProbComp α) cont,
      recvDispatch P hyb k j slot msg early cont =
        cont kEntry bEntry oEntry?
          ((k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: hyb.base.seenKyberBaseKeys) ss)

private theorem recvDispatch_cases {S : Setup} (P : Primitives) (hyb : AuthHybridState S)
    (k : Fin S.N_id) (j : Fin S.N_recv) (slot : Fin S.N_opk ⊕ Fin S.N_no_opk) (msg : PreKeyMsg) :
    RecvDispatchResult P hyb k j slot msg := by
  let opkHdr? := match slot with | .inl o => some (UInt32.ofNat o.val) | .inr _ => none
  let isUsed := match slot with
    | .inl o => hyb.base.usedRecvOPK.contains (k.val, j.val, o.val)
    | .inr l => hyb.base.usedRecvNoOPK.contains (k.val, j.val, l.val)
  by_cases h1 : (!(msg.hdr.spkId == UInt32.ofNat j.val && msg.hdr.pqspkId == UInt32.ofNat j.val &&
      msg.hdr.opkId? == opkHdr? && msg.hdr.ikAPk.length == 32 &&
      msg.hdr.ekAPk.length == 32 && msg.ephAPk.length == 32)) = true
  · exact Or.inl fun _ _ => by unfold recvDispatch; simp only [opkHdr?, h1, ↓reduceIte]
  have h1F := Bool.eq_false_iff.mpr h1
  by_cases h2 : isUsed = true
  · exact Or.inl fun _ _ => by unfold recvDispatch; simp only [opkHdr?, isUsed, h1F, h2, Bool.false_eq_true, ↓reduceIte]
  have h2F := Bool.eq_false_iff.mpr h2
  by_cases h3 : (!koskSenderOk P hyb.base.principals hyb.base.advKeys msg.hdr.ikAPk) = true
  · exact Or.inl fun _ _ => by unfold recvDispatch; simp only [opkHdr?, isUsed, h1F, h2F, h3, Bool.false_eq_true, ↓reduceIte]
  have h3F := Bool.eq_false_iff.mpr h3
  cases hK : hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => exact Or.inl fun _ _ => by unfold recvDispatch; simp only [opkHdr?, isUsed, h1F, h2F, h3F, hK, Bool.false_eq_true, ↓reduceIte]
  | some kPair =>
    rcases kPair with ⟨kIdx, kEntry⟩
    have hkMem : (k.val, kEntry) ∈ hyb.base.principals := by
      rw [← beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hK).1]; exact List.mem_of_find?_eq_some hK
    cases hB : hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => exact Or.inl fun _ _ => by unfold recvDispatch; simp only [opkHdr?, isUsed, h1F, h2F, h3F, hK, hB, Bool.false_eq_true, ↓reduceIte]
    | some bPair =>
      rcases bPair with ⟨bIdx, bEntry⟩
      have hbMem : ((k.val, j.val), bEntry) ∈ hyb.base.spkBundles := by
        rw [← beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hB).1]; exact List.mem_of_find?_eq_some hB
      have hG1P : msg.hdr.spkId = UInt32.ofNat j.val ∧ msg.hdr.pqspkId = UInt32.ofNat j.val := by
        simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h1F; exact ⟨h1F.1.1.1.1.1, h1F.1.1.1.1.2⟩
      let repPair := checkAndMarkKyberBaseKeySeen hyb.base.seenKyberBaseKeys k.val msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
      let repBad : Bool := !repPair.1 || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk
      have hFinish : ∀ (oE? : Option OpkEntry),
          (match slot with | .inl _ => oE?.isSome = true | .inr _ => oE? = none) →
          (∀ {α : Type} (early : ProbComp α) cont, recvDispatch P hyb k j slot msg early cont =
            if repBad then early else match P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
            | some ss => cont kEntry bEntry oE? repPair.2 ss | none => early) →
          RecvDispatchResult P hyb k j slot msg := by
        intro oE? hShape hEq
        by_cases hRep : repBad = true
        · exact Or.inl fun _ _ => by rw [hEq, hRep]; rfl
        have hRepF := Bool.eq_false_iff.mpr hRep
        cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => exact Or.inl fun _ _ => by rw [hEq, hRepF]; simp only [Bool.false_eq_true, ↓reduceIte, hDec]
        | some ss =>
          have hRP : repPair.1 = true ∧ P.isCanonical msg.hdr.ekAPk = true := by
            dsimp only [repBad] at hRepF; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hRepF
            exact ⟨hRepF.1.1, hRepF.1.2⟩
          have hNS : (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ hyb.base.seenKyberBaseKeys := by
            intro hM; have hR := hRP.1; dsimp only [repPair, checkAndMarkKyberBaseKeySeen] at hR; simp [hM] at hR
          have hUE : repPair.2 = (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: hyb.base.seenKyberBaseKeys := by
            dsimp only [repPair, checkAndMarkKyberBaseKeySeen]; simp [hNS]
          exact Or.inr ⟨kEntry, bEntry, oE?, ss, hkMem, hbMem, hG1P.1, hG1P.2, hNS, hRP.2, hShape,
            fun _ _ => by rw [hEq, hRepF, ← hUE]; simp only [Bool.false_eq_true, ↓reduceIte, hDec]⟩
      cases slot with
      | inl o =>
        cases hO : hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => exact Or.inl fun _ _ => by unfold recvDispatch; simp only [opkHdr?, isUsed, h1F, h2F, h3F, hK, hB, hO, Bool.false_eq_true, ↓reduceIte]
        | some oPair =>
          rcases oPair with ⟨_, oEntry⟩
          by_cases hCons : oEntry.consumed = true
          · exact Or.inl fun _ _ => by unfold recvDispatch; simp only [opkHdr?, isUsed, h1F, h2F, h3F, hK, hB, hO, hCons, Bool.false_eq_true, ↓reduceIte]
          have hConsF := Bool.eq_false_iff.mpr hCons
          exact hFinish (some oEntry) rfl fun _ _ => by
            unfold recvDispatch; simp only [opkHdr?, isUsed, h1F, h2F, h3F, hK, hB, hO, hConsF, Bool.false_eq_true, ↓reduceIte]
            cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt <;> rfl
      | inr l =>
        exact hFinish none rfl fun _ _ => by
          unfold recvDispatch; simp only [opkHdr?, isUsed, h1F, h2F, h3F, hK, hB, Bool.false_eq_true, ↓reduceIte]
          cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt <;> rfl

/-- Unified step-level coupling for both `recvOPK` (`.inl o`) and `recvNoOPK` (`.inr l`). -/
private theorem sixWay_step_recv_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (dir : Bool)
    (k : Fin S.N_id) (j : Fin S.N_recv) (slot : Fin S.N_opk ⊕ Fin S.N_no_opk) (msg : PreKeyMsg)
    (remT remRR remS remR : ℕ)
    (mst1 mst2 : AuthM5State S) (bs bsStop : AuthM5B2TraceState S)
    (monA : AuthM5MonAState S) (monB : AuthM5MonBState S)
    (hSync : SixWaySyncM5 b P (remT + 1) remRR remS remR mst1 mst2 bs bsStop monA monB)
    (q : AuthQuery S) (hq : q = match slot with | .inl o => .recvOPK k j o msg | .inr l => .recvNoOPK k j l msg)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    (C : SixWayConts S) (hC : SixWayStepHyp b P dir q remT remRR remS remR C) :
    SixWayIneq dir
      (authM5Step .g3_8_send true S P q mst1 >>= C.k1)
      (authM5Step .g4_fn false S P q mst2 >>= C.k2)
      (authM5B2StepCore false none sampleBytes32 S P q bs >>= C.kDh)
      (authM5B2StepStop false none sampleBytes32 S P q bsStop >>= C.kStop)
      (authM5MonAStep S P q monA >>= C.kA)
      (authM5MonBStep 0 S P q monB >>= C.kB) := by
  have ⟨hBadF, hColF, hWonF⟩ := sixWaySyncM5_hasWon_false hSync
  have hStopEq : authM5B2StepStop false none sampleBytes32 S P q bsStop =
      authM5B2StepCore false none sampleBytes32 S P q bs := by
    rw [hSync.bsStop_eq]; unfold authM5B2StepStop
    simp only [hSync.b2HitEmpty, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold SixWayIneq; rw [hStopEq]
  let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
  let respRecs' := if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then rRec :: bs.tr.respRecs else bs.tr.respRecs
  let bsBump : AuthM5B2TraceState S := { bs with tr := { bs.tr with respRecs := respRecs' }, recvCount := bs.recvCount + 1 }
  let bBump : AuthM5MonBState S := { monB with recvCount := monB.recvCount + 1 }
  have hHybA : monA.mst.hyb = mst1.hyb := by rw [← hSync.mst1_eq_monA]
  let mkRK (bE : SpkBundleEntry) (ss : Bytes) : _root_.SignalPqxdh.Security.RecvKemRecord :=
    { k := k.val, j := j.val, pqspkPk := bE.pqspkPk, pqspkSk := bE.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
  let mkSec (kE : PrincipalEntry) (bE : SpkBundleEntry) (oE? : Option OpkEntry) (ss : Bytes) :=
    buildSecrets (P.x25519 bE.spkSk msg.hdr.ikAPk) (P.x25519 kE.secIKA0 msg.hdr.ekAPk)
      (P.x25519 bE.spkSk msg.hdr.ekAPk) (oE?.map fun oE => P.x25519 oE.opkSk msg.hdr.ekAPk) ss
  let mkFin (ch : Bool) (kE : PrincipalEntry) (bE : SpkBundleEntry) (oE? : Option OpkEntry)
      (ut : List (ℕ × UInt32 × UInt32 × Bytes)) (hst : AuthHybridState S) (sr : AuthM5RecvScheduleRes S) :=
    match slot, oE? with
    | .inl o, some oE => finishAuthM5RecvOPK ch P k j o kE bE oE ut msg hst sr
    | .inr l, none => finishAuthM5RecvNoOPK ch P k j l kE bE ut msg hst sr
    | _, _ => (.noneResp, mst1)
  have hD1 : authM5Step .g3_8_send true S P q mst1 = recvDispatch P mst1.hyb k j slot msg (pure (.noneResp, mst1))
      (fun kE bE oE? ut ss =>
        evalAuthM5RecvSchedule .g3_8_send P { mst1 with hyb := addRK mst1.hyb (mkRK bE ss) }
          kE bE (oE?.map (·.opkPk)) (mkSec kE bE oE? ss) msg >>= fun r =>
          pure (mkFin true kE bE oE? ut (addRK mst1.hyb (mkRK bE ss)) r)) := by
    rw [hq]; cases slot <;> (unfold authM5Step recvDispatch; simp only [hWonF, Bool.true_and, Bool.false_eq_true, ↓reduceIte]; rfl)
  have hD2 : authM5Step .g4_fn false S P q mst2 = recvDispatch P mst1.hyb k j slot msg (pure (.noneResp, mst2))
      (fun kE bE oE? ut ss =>
        evalAuthM5RecvSchedule .g4_fn P { mst2 with hyb := addRK mst2.hyb (mkRK bE ss) }
          kE bE (oE?.map (·.opkPk)) (mkSec kE bE oE? ss) msg >>= fun r =>
          pure (mkFin false kE bE oE? ut (addRK mst2.hyb (mkRK bE ss)) r)) := by
    rw [hq]; cases slot <;> (unfold authM5Step recvDispatch; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hSync.hyb_2]; rfl)
  have hDB2 : authM5B2StepCore false none sampleBytes32 S P q bs = recvDispatch P mst1.hyb k j slot msg (pure (.noneResp, bsBump))
      (fun kE bE oE? ut ss =>
        evalAuthM5B2RecvSchedule false none sampleBytes32 P
          { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := addRK bs.tr.mst.hyb (mkRK bE ss) } } }
          k.val j.val kE bE (oE?.map (·.opkPk)) (mkSec kE bE oE? ss) msg >>= fun (sr, nb, b2s, b2h) =>
          let (resp, mst') := mkFin false kE bE oE? ut (addRK bs.tr.mst.hyb (mkRK bE ss)) sr
          pure (resp, { bs with
            tr := { bs.tr with mst := mst', respRecs := respRecs' },
            recvCount := bs.recvCount + 1, nonB2RootKeys := nb, b2SrcRecs := b2s, b2RootHitAtRec := b2h })) := by
    rw [hq]; cases slot with
    | inl o =>
      unfold authM5B2StepCore authM5B2RecvStep recvDispatch; dsimp only; rw [hSync.hyb_bs]
      refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_))
      cases mst1.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with | none => rfl | some _ =>
      cases mst1.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with | none => rfl | some _ =>
      cases mst1.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
      | none => rfl
      | some po => dsimp only; cases po.2.consumed <;> rfl
    | inr l => unfold authM5B2StepCore authM5B2RecvStep recvDispatch; dsimp only; rw [hSync.hyb_bs]; rfl
  have hDA : authM5MonAStep S P q monA = recvDispatch P mst1.hyb k j slot msg (pure (.noneResp, monA))
      (fun kE bE oE? ut ss =>
        evalAuthM5MonARecvSchedule P { monA.mst with hyb := addRK monA.mst.hyb (mkRK bE ss) }
          kE bE (oE?.map (·.opkPk)) (mkSec kE bE oE? ss) msg >>= fun (sr, fA) =>
          let (resp, mst') := mkFin false kE bE oE? ut (addRK monA.mst.hyb (mkRK bE ss)) sr
          pure (resp, { mst := mst', forgedA := monA.forgedA || fA })) := by
    rw [hq]; cases slot <;> (unfold authM5MonAStep recvDispatch; dsimp only; rw [hHybA]; rfl)
  have hDB : authM5MonBStep 0 S P q monB = recvDispatch P mst1.hyb k j slot msg (pure (.noneResp, bBump))
      (fun kE bE oE? ut ss =>
        evalAuthM5MonBRecvSchedule P { monB with mst := { monB.mst with hyb := addRK monB.mst.hyb (mkRK bE ss) } }
          kE bE (oE?.map (·.opkPk)) (mkSec kE bE oE? ss) msg >>= fun (sr, nb, fB) =>
          let (resp, mst') := mkFin false kE bE oE? ut (addRK monB.mst.hyb (mkRK bE ss)) sr
          pure (resp, {
            mst := mst', sendCount := monB.sendCount, recvCount := monB.recvCount + 1,
            nonB2RootKeys := nb, forgedBNoHit := monB.forgedBNoHit || fB })) := by
    rw [hq]; cases slot <;> (unfold authM5MonBStep recvDispatch; dsimp only; rw [hSync.hyb_monB]; rfl)
  rcases recvDispatch_cases P mst1.hyb k j slot msg with
    hEarlyAll | ⟨kEntry, bEntry, oEntry?, ss, hkMem, hbMem, hSpk, hPq, hNS, hCan, hOShape, hContAll⟩
  · rw [hEarlyAll] at hD1 hD2 hDB2 hDA hDB
    rw [hD1, hD2, hDB2, hDA, hDB]; simp only [pure_bind]
    have hInvB2' := (authM5B2StepCore_preserves_inv b P hP false none sampleBytes32 q
      remT remRR remS remR bs hSync.invB2 hRoRootPos hSendPos hRecvPos (by rw [hDB2, mem_support_pure_iff])).1
    rw [sub_ite_one_m, sub_ite_one_m, sub_ite_one_m] at hInvB2'
    exact sixWay_dispatch_le hC .noneResp mst1 mst2 bsBump bsBump monA bBump
      hSync.mst1_eq_monA hSync.hyb_2 hSync.irc_2 hSync.hyb_bs hSync.irc_bs rfl
      hSync.hyb_monB hSync.irc_monB hSync.nonB2_eq hInvB2' hSync.clean hSync.validAead
  · rw [hContAll] at hD1 hD2 hDB2 hDA hDB
    let ut' := (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: mst1.hyb.base.seenKyberBaseKeys
    refine sixWay_recv_common_le b P hP dir q k.val j.val kEntry bEntry (oEntry?.map (·.opkPk))
      (mkSec kEntry bEntry oEntry? ss) msg remT remRR remS remR mst1 mst2 bs bsStop monA monB
      hSync hRoRootPos hSendPos hRecvPos (mkRK bEntry ss) respRecs'
      (fun ch hst sr => mkFin ch kEntry bEntry oEntry? ut' hst sr) C hC hD1 hD2 hDB2 hDA hDB ?_ ?_
    · intro res? rc rrc irc hSup1
      cases slot with
      | inl o =>
        cases oEntry? with
        | none => simp at hOShape
        | some oE =>
          have hCA := authM5RecvOPK_preserves_cleanInv .g4_fn rfl false S P hP k j o msg mst1 hSync.clean
            kEntry bEntry oE hkMem hbMem hSpk hPq hNS hCan (addRK mst1.hyb (mkRK bEntry ss)) rfl rfl _ _ hSup1
          exact ⟨hCA.1, hCA.2 hBadF hColF hWonF⟩
      | inr l =>
        subst hOShape
        have hCA := authM5RecvNoOPK_preserves_cleanInv .g4_fn rfl false S P hP k j l msg mst1 hSync.clean
          kEntry bEntry hkMem hbMem hSpk hPq hNS hCan (addRK mst1.hyb (mkRK bEntry ss)) rfl rfl _ _ hSup1
        exact ⟨hCA.1, hCA.2 hBadF hColF hWonF⟩
    · intro ch res? rc rrc irc mkc mkc'
      cases slot with
      | inl o =>
        cases oEntry? with
        | none => simp at hOShape
        | some oE =>
          have hP := finishAuthM5RecvOPK_props P ch k j o kEntry bEntry oE ut' msg
            (addRK mst1.hyb (mkRK bEntry ss)) res? rc rrc irc mkc mkc'
          exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1⟩
      | inr l =>
        subst hOShape
        have hP := finishAuthM5RecvNoOPK_props P ch k j l kEntry bEntry ut' msg
          (addRK mst1.hyb (mkRK bEntry ss)) res? rc rrc irc mkc mkc'
        exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1⟩

private theorem simulateQ_sixWay_le {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (dir : Bool) (secb : Bool) :
    ∀ (oa : OracleComp (unifSpec + authSpec S) Bool)
      (remT remRR remS remR : ℕ)
      (mst1 mst2 : AuthM5State S) (bs bsStop : AuthM5B2TraceState S)
      (monA : AuthM5MonAState S) (monB : AuthM5MonBState S),
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT →
      OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR →
      OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS →
      OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR →
      SixWaySyncM5 b P remT remRR remS remR mst1 mst2 bs bsStop monA monB →
      SixWayIneq dir
        (simRun (pqxdhAuthM5Impl1Key .g3_8_send true S P) oa mst1 >>= fun p => finalizeAuthM5 S P true secb p.1 p.2)
        (simRun (pqxdhAuthM5Impl1Key .g4_fn false S P) oa mst2 >>= fun p => finalizeAuthM5 S P false secb p.1 p.2)
        (simRun (pqxdhAuthM5B2ImplCore false none sampleBytes32 S P) oa bs >>=
          fun p => pure (badAuthM5Dh1StrongLatched P b.q_total p.2.tr))
        (simRun (pqxdhAuthM5B2ImplStop false none sampleBytes32 S P) oa bsStop >>=
          fun p => pure (!isAuthG3Abort P p.2.tr.mst.hyb &&
            !badAuthM5Dh1StrongLatched P b.q_total p.2.tr && !p.2.b2RootHitAtRec.isEmpty))
        (simRun (pqxdhAuthM5MonAImpl S P) oa monA >>= fun p => pure p.2.forgedA)
        (simRun (pqxdhAuthM5MonBImpl 0 S P) oa monB >>= fun p => pure p.2.forgedBNoHit) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure b' =>
    intro remT remRR remS remR mst1 mst2 bs bsStop monA monB _ _ _ _ hSync
    have hWonF := (sixWaySyncM5_hasWon_false hSync).2.2
    have hFinEq : finalizeAuthM5 S P true secb b' mst1 = finalizeAuthM5 S P false secb b' mst2 := by
      unfold finalizeAuthM5; rw [hSync.hyb_2, hWonF]; simp only [Bool.true_and, Bool.false_and]
    unfold SixWayIneq
    simp only [simRun, simulateQ_pure, StateT.run_pure, pure_bind, hFinEq]
    cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] <;> exact le_sum5_0 le_rfl
  | query_bind t mx ih =>
    intro remT remRR remS remR mst1 mst2 bs bsStop monA monB hT hRR hS hR hSync
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hT hRR hS hR
    rcases t with uq | gq
    · unfold SixWayIneq
      simp only [simRun_query_inl, bind_assoc]; rw [if_bind_comm_m, if_bind_comm_m]
      refine evalDist_bind_true_le_sum5 ($ᵗ Fin (uq + 1)) _ _ _ _ _ _ (fun u _ => ?_)
      have hT' := hT.2 u; have hRR' := hRR.2 u; have hS' := hS.2 u; have hR' := hR.2 u
      simp only [isGameQuery, isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery,
        Bool.false_eq_true, ↓reduceIte] at hT' hRR' hS' hR'
      exact ih u remT remRR remS remR mst1 mst2 bs bsStop monA monB hT' hRR' hS' hR' hSync
    · have hTPos : 0 < remT := hT.1.resolve_left (fun h => h rfl)
      obtain ⟨remT', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : remT ≠ 0)
      have hRoRootPos : isAuthRoRootQuery (.inr gq) → 0 < remRR := fun h => hRR.1.resolve_left (fun hn => hn h)
      have hSendPos : isAuthSendQuery (.inr gq) → 0 < remS := fun h => hS.1.resolve_left (fun hn => hn h)
      have hRecvPos : isAuthRecvQuery (.inr gq) → 0 < remR := fun h => hR.1.resolve_left (fun hn => hn h)
      have hTCont : ∀ r, OracleComp.IsQueryBoundP (mx r) (fun q => isGameQuery q = true) remT' := fun r => by
        have hr := hT.2 r; have hG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
        simpa only [hG, ↓reduceIte, Nat.succ_sub_one] using hr
      let C : SixWayConts S := {
        k1 := fun x => simRun (pqxdhAuthM5Impl1Key .g3_8_send true S P) (mx x.1) x.2 >>= fun p => finalizeAuthM5 S P true secb p.1 p.2
        k2 := fun x => simRun (pqxdhAuthM5Impl1Key .g4_fn false S P) (mx x.1) x.2 >>= fun p => finalizeAuthM5 S P false secb p.1 p.2
        kDh := fun x => simRun (pqxdhAuthM5B2ImplCore false none sampleBytes32 S P) (mx x.1) x.2 >>=
          fun p => pure (badAuthM5Dh1StrongLatched P b.q_total p.2.tr)
        kStop := fun x => simRun (pqxdhAuthM5B2ImplStop false none sampleBytes32 S P) (mx x.1) x.2 >>=
          fun p => pure (!isAuthG3Abort P p.2.tr.mst.hyb &&
            !badAuthM5Dh1StrongLatched P b.q_total p.2.tr && !p.2.b2RootHitAtRec.isEmpty)
        kA := fun x => simRun (pqxdhAuthM5MonAImpl S P) (mx x.1) x.2 >>= fun p => pure p.2.forgedA
        kB := fun x => simRun (pqxdhAuthM5MonBImpl 0 S P) (mx x.1) x.2 >>= fun p => pure p.2.forgedBNoHit }
      have hAbort : ∀ (st : AuthM5Stage) (hRk : st.idealRkSend = true) (hCk : st.idealCkSend = true)
          (hMk : st.idealMkSend = true) (ch : Bool) r m', isAuthG3Abort P m'.hyb = true →
          𝒟[simRun (pqxdhAuthM5Impl1Key st ch S P) (mx r) m' >>= fun p => finalizeAuthM5 S P ch secb p.1 p.2] {true} = (2 : ℝ≥0∞)⁻¹ :=
        fun st hRk hCk hMk ch r m' hAb =>
          evalDist_simulateQ_const_of_inv (pqxdhAuthM5Impl1Key st ch S P)
            (fun m => isAuthG3Abort P m.hyb = true) (fun p => finalizeAuthM5 S P ch secb p.1 p.2) (2 : ℝ≥0∞)⁻¹
            (fun gq' s h => isAuthG3Abort_mono_authM5Step st hRk hCk hMk ch P gq' s h)
            (fun _ _ h => by unfold finalizeAuthM5; unfold isAuthG3Abort at h; simp only [h, ↓reduceIte, evalDist_unifBool_true])
            (mx r) m' hAb
      have hC : SixWayStepHyp b P dir gq remT' remRR remS remR C := {
        hNext := fun r m1' m2' bs' bsS' mA' mB' hSy =>
          ih r remT' _ _ _ m1' m2' bs' bsS' mA' mB' (hTCont r) (hRR.2 r) (hS.2 r) (hR.2 r) hSy
        hAbort1 := hAbort .g3_8_send rfl rfl rfl true
        hAbort2 := hAbort .g4_fn rfl rfl rfl false
        hDh1 := fun r bs' hInv hDh =>
          evalDist_b2_badDh1_eq_one b P hP (mx r) remT' _ _ _ bs' (hTCont r) (hRR.2 r) (hS.2 r) (hR.2 r) hInv hDh
        hStop1 := fun r bsS' hAb hDh hNE =>
          evalDist_simulateQ_const_of_inv (pqxdhAuthM5B2ImplStop false none sampleBytes32 S P)
            (fun s => isAuthG3Abort P s.tr.mst.hyb = false ∧
              badAuthM5Dh1StrongLatched P b.q_total s.tr = false ∧ (!s.b2RootHitAtRec.isEmpty) = true)
            (fun p => pure (!isAuthG3Abort P p.2.tr.mst.hyb &&
              !badAuthM5Dh1StrongLatched P b.q_total p.2.tr && !p.2.b2RootHitAtRec.isEmpty)) 1
            (fun _ _ h _ hx => by
              dsimp only [pqxdhAuthM5B2ImplStop, StateT.run_mk] at hx; unfold authM5B2StepStop at hx
              simp only [h.2.2, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact h)
            (fun _ _ h => by simp [h.1, h.2.1, h.2.2]) (mx r) bsS' ⟨hAb, hDh, hNE⟩
        hFA1 := fun r mA' hF =>
          evalDist_simulateQ_const_of_inv (pqxdhAuthM5MonAImpl S P)
            (fun m => m.forgedA = true) (fun p => pure p.2.forgedA) 1
            (fun gq' st h => forgedA_mono_step P gq' st h) (fun _ _ h => by simp [h]) (mx r) mA' hF
        hFB1 := fun r mB' hF =>
          evalDist_simulateQ_const_of_inv (pqxdhAuthM5MonBImpl 0 S P)
            (fun m => m.forgedBNoHit = true) (fun p => pure p.2.forgedBNoHit) 1
            (fun gq' st h => forgedBNoHit_mono_step 0 P gq' st h) (fun _ _ h => by simp [h]) (mx r) mB' hF }
      unfold SixWayIneq
      simp only [simRun_query_inr, bind_assoc,
        pqxdhAuthM5Impl1Key, pqxdhAuthM5B2ImplCore, pqxdhAuthM5B2ImplStop,
        pqxdhAuthM5MonAImpl, pqxdhAuthM5MonBImpl, StateT.run_mk]
      cases gq with
      | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
        exact sixWay_step_send_le b P hP dir _ (by simp [isAuthSendQuery]) remT' remRR remS remR
          mst1 mst2 bs bsStop monA monB hSync hRoRootPos hSendPos hRecvPos C hC
      | recvOPK k j o msg =>
        exact sixWay_step_recv_le b P hP dir k j (.inl o) msg remT' remRR remS remR
          mst1 mst2 bs bsStop monA monB hSync _ rfl hRoRootPos hSendPos hRecvPos C hC
      | recvNoOPK k j l msg =>
        exact sixWay_step_recv_le b P hP dir k j (.inr l) msg remT' remRR remS remR
          mst1 mst2 bs bsStop monA monB hSync _ rfl hRoRootPos hSendPos hRecvPos C hC
      | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
        | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
        exact sixWay_step_basic_le b P hP dir _ ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩
          remT' remRR remS remR mst1 mst2 bs bsStop monA monB hSync hRoRootPos hSendPos hRecvPos C hC

private theorem sixWaySyncM5_empty (S : Setup) (b : QueryBudget) (P : Primitives) (secb : Bool) :
    SixWaySyncM5 b P b.q_total b.q_roRoot S.N_send_tot S.N_recv_tot
      (AuthM5State.empty S secb) (AuthM5State.empty S secb)
      (AuthM5B2TraceState.empty S secb) (AuthM5B2TraceState.empty S secb)
      (AuthM5MonAState.empty S secb) (AuthM5MonBState.empty S secb) where
  mst1_eq_monA := rfl
  hyb_2        := rfl
  irc_2        := rfl
  hyb_bs       := rfl
  irc_bs       := rfl
  bsStop_eq    := rfl
  hyb_monB     := rfl
  irc_monB     := rfl
  nonB2_eq     := rfl
  invB2        := authM5B2RunInv_empty S b P secb
  clean        := authCleanSessionInvM5_empty P S secb
  validAead    := fun _ hs => nomatch hs
  notAbort     := by
    unfold isAuthG3Abort hasEcPkCollisionAuth allHonestEcPksAuth hasBadSigAuth hasKemPkCollisionAuth
      allHonestKemPksAuth hasBadKemShCrAuth _root_.SignalPqxdh.Security.hasBadKemShCrRecords
    simp [AuthM5State.empty, AuthHybridState.empty, AuthState.empty, HasAuthState.toAuthState,
      HasAuthState.toInitKemRecs, HasAuthState.toRecvKemRecs, hasDuplicateBytes]
  notDh1       := by
    unfold badAuthM5Dh1StrongLatched badAuthM5Dh1StrongLatchedAt
    simp [AuthM5B2TraceState.empty, AuthM5G4TraceState.empty, badAuthM5Dh1StrongAt,
      AuthM5State.empty, AuthHybridState.empty, AuthState.empty]
  b2HitEmpty   := rfl
  notForgedA   := rfl
  notForgedB   := rfl

/-! ## Section 4: Top-level `G3.8_send → G4_fn` monitor decomposition theorem -/

/-- Up-to-bad decomposition of `|authM5Adv .g3_8_send - authM5Adv .g4_fn|` into Case-A (`DH1`)
    `GapDhWithSign`, Case-B2 bad-root collision, Branch-A forgery monitor `runAuthM5MonA`,
    and Branch-B no-hit forgery monitor `runAuthM5MonB 0`. -/
theorem authM5_g3_8_to_monA_monB_le (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b) :
    |authM5Adv .g3_8_send S P A.1 - authM5Adv .g4_fn S P A.1| ≤
      2 * ((S.N_spk_tot : ℝ) * (S.N_id : ℝ) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A)) +
      2 * ((S.N_recv_tot : ℝ) * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256) +
      2 * (𝒟[runAuthM5MonA S P A.1] {true}).toReal +
      2 * (𝒟[runAuthM5MonB 0 S P A.1] {true}).toReal := by
  have hDir : ∀ dir : Bool,
      SixWayIneq dir (authM5ExpWith .g3_8_send true S P A.1) (authM5ExpWith .g4_fn false S P A.1)
        (runAuthM5B2Trace S P A.1 >>= fun p => pure (badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr))
        (runAuthM5B2TraceStop S P A.1 >>= fun p =>
          pure (!isAuthG3Abort P p.2.2.tr.mst.hyb &&
            !badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr && !p.2.2.b2RootHitAtRec.isEmpty))
        (runAuthM5MonA S P A.1) (runAuthM5MonB 0 S P A.1) := by
    intro dir
    unfold SixWayIneq authM5ExpWith runAuthM5B2Trace runAuthM5B2TraceCore runAuthM5B2TraceStop
      runAuthM5B2TraceStopCore runAuthM5MonA runAuthM5MonB
    simp only [bind_assoc, pure_bind]; rw [if_bind_comm_m, if_bind_comm_m]
    refine evalDist_bind_true_le_sum5 ($ᵗ Bool) _ _ _ _ _ _ (fun secb _ => ?_)
    exact simulateQ_sixWay_le b P hP dir secb A.1.run b.q_total b.q_roRoot S.N_send_tot S.N_recv_tot
      (AuthM5State.empty S secb) (AuthM5State.empty S secb)
      (AuthM5B2TraceState.empty S secb) (AuthM5B2TraceState.empty S secb)
      (AuthM5MonAState.empty S secb) (AuthM5MonBState.empty S secb)
      A.2.2.2.2.2.1 A.2.2.2.2.1 A.2.2.1 A.2.2.2.1 (sixWaySyncM5_empty S b P secb)
  have hDhBound :
      (𝒟[runAuthM5B2Trace S P A.1 >>= fun p =>
          pure (badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr)] {true}).toReal ≤
      (S.N_spk_tot : ℝ) * (S.N_id : ℝ) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhRecvAdv S b A) := by
    have hLe :
        𝒟[runAuthM5B2Trace S P A.1 >>= fun p => pure (badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr)] {true} ≤
        𝒟[runAuthM5G4Trace S P A.1 >>= fun x => pure (badAuthM5Dh1Latched P b.q_total x.2.2)] {true} := by
      rw [← map_tr_runAuthM5B2Trace S P A.1, bind_map_left,
        evalDist_bind_true_eq_probExpect, evalDist_bind_true_eq_probExpect]
      refine probExpect_mono_of_support _ _ _ (fun p _ => ?_)
      cases hS : badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr
      · simp
      · simp [badAuthM5Dh1StrongLatched_imp P b.q_total p.2.2.tr hS]
    exact (ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) hLe).trans
      (prob_badAuthM5Dh1Latched_le_gapDhWithSign S b P hP A)
  have hStopBound :
      (𝒟[runAuthM5B2TraceStop S P A.1 >>= fun p =>
          pure (!isAuthG3Abort P p.2.2.tr.mst.hyb &&
            !badAuthM5Dh1StrongLatched P b.q_total p.2.2.tr &&
            !p.2.2.b2RootHitAtRec.isEmpty)] {true}).toReal ≤
      (S.N_recv_tot : ℝ) * ((b.q_roRoot : ℝ) + (S.N_sess_tot : ℝ)) / (2 : ℝ) ^ 256 := by
    refine (ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.natCast_ne_top _⟩))
      (pow_ne_zero 256 (by norm_num))) (prob_b2RootHitStopStrong_le P hP A)).trans_eq ?_
    simp [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_add]
  have hG4Eq : authM5Adv .g4_fn S P A.1 = (𝒟[authM5ExpWith .g4_fn false S P A.1].boolBias).toReal := by
    unfold authM5Adv authM5Exp
    rw [evalDist_authM5ExpWith_forcedNone_checkAuth .g4_fn rfl S P hP A.1]
  rw [show authM5Adv .g3_8_send S P A.1 = (𝒟[authM5ExpWith .g3_8_send true S P A.1].boolBias).toReal from rfl, hG4Eq]
  have hBias := abs_sub_boolBias_toReal_le_two_mul_abs_sub
    (authM5ExpWith .g3_8_send true S P A.1) (authM5ExpWith .g4_fn false S P A.1)
  have hToRealDir : ∀ {e1 e2 c d e f : ProbComp Bool},
      𝒟[e1] {true} ≤ 𝒟[e2] {true} + 𝒟[c] {true} + 𝒟[d] {true} + 𝒟[e] {true} + 𝒟[f] {true} →
      (𝒟[e1] {true}).toReal - (𝒟[e2] {true}).toReal ≤
        (𝒟[c] {true}).toReal + (𝒟[d] {true}).toReal + (𝒟[e] {true}).toReal + (𝒟[f] {true}).toReal := by
    intro e1 e2 c d e f hLe
    have hNe : ∀ m : ProbComp Bool, 𝒟[m] {true} ≠ ⊤ := fun _ => MeasureTheory.measure_ne_top _ _
    have h1 := ENNReal.toReal_mono (by simp [hNe]) hLe
    rw [ENNReal.toReal_add (by simp [hNe]) (hNe f), ENNReal.toReal_add (by simp [hNe]) (hNe e),
      ENNReal.toReal_add (by simp [hNe]) (hNe d), ENNReal.toReal_add (hNe e2) (hNe c)] at h1
    linarith
  have hAbs := abs_sub_le_iff.mpr
    ⟨hToRealDir (by have h := hDir true; unfold SixWayIneq at h; simpa only [↓reduceIte] using h),
     hToRealDir (by have h := hDir false; unfold SixWayIneq at h; simpa only [Bool.false_eq_true, ↓reduceIte] using h)⟩
  linarith

end Proofs.SignalPqxdh.Security

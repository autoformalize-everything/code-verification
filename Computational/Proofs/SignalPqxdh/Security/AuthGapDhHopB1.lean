/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHop -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.RoKemHopB -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
import VCVio.EvalDist.Monad.Basic

/-!
# `Auth` hop `G0 → G3`: split-key hash collision simulation

Defines the `KemShCr` simulation `runAuthShCrSim` and bounds `badKemShCrProbAuth` by the sum of
per-index `KemShCr` advantages.
-/

public section

set_option autoImplicit false

open Classical
open scoped BigOperators ENNReal
open MeasureTheory
open SignalPqxdh
open SignalPqxdh.Security
open OracleComp

namespace Proofs.SignalPqxdh.Security

export _root_.SignalPqxdh.Security (InitKemRecord RecvKemRecord AuthShCrState isNoneAuthShCrResp runAuthShCrAcceptPrim genSpkTargetAuthPrim)

abbrev liftAuthShCrBase {S : Setup} {α : Type}
    (m : StateT (AuthState S) ProbComp α) : StateT (AuthShCrState S) ProbComp α :=
  liftShCrBase m

@[expose] def preCheckAuthSim (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : AuthState S) : Option (PrincipalEntry × Option (Nat × PrincipalEntry) × Bytes) :=
  if m0.length != m1.length then none
  else if st.usedSendSessions.contains sid then none
  else
    match st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => none
    | some (_, uEntry) =>
      let peerPrincipal? := findHonestPrincipal P st.principals bundle.ikB
      let isFreshPeer : Bool :=
        match peerPrincipal? with
        | some (_, pEntry) => !pEntry.corrupted
        | none             => false
      if !isFreshPeer && m0 != m1 then none
      else if !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle then none
      else
        let msgPlain := if isFreshPeer then (if st.secb then m1 else m0) else m0
        some (uEntry, peerPrincipal?, msgPlain)

@[expose] def finishAuthSimBase (S : Setup) (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uInfo : PrincipalEntry × Option (Nat × PrincipalEntry) × Bytes)
    (ekASk ephASk spqrCoins ss kemCt : Bytes)
    (st : AuthState S) : ProbComp (AuthResponse × Option (AuthState S)) := do
  let (uEntry, peerPrincipal?, msgPlain) := uInfo
  let isFreshPeer : Bool :=
    match peerPrincipal? with
    | some (_, pEntry) => !pEntry.corrupted
    | none             => false
  let ekAPk := P.x25519Base ekASk
  let dh1 := P.x25519 uEntry.secIKA0 bundle.spkB
  let dh2 := P.x25519 ekASk bundle.ikB
  let dh3 := P.x25519 ekASk bundle.spkB
  let dh4? := bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)
  let secrets := buildSecrets dh1 dh2 dh3 dh4? ss
  let (drKey, roCache') ← evalHkdfOrRo true P st.roCache secrets
  let ephAPk := P.x25519Base ephASk
  let dhRatchet := P.x25519 ephASk bundle.spkB
  let ((rk1, ck1_0), rootRoCache') ←
    evalRootKdfOrRo true P st.rootRoCache drKey.rootKey dhRatchet
  let mkSeed := P.chainKdfSeed ck1_0
  let ck1_1 := P.chainKdfNext ck1_0
  match P.spqrInitSend drKey.pqrKey spqrCoins with
  | none => return (.noneResp, none)
  | some (_pqrStA, spqrSalt?, pqRatchetMsg) =>
    let deriveMessageKeys := P.deriveMsgKeys mkSeed spqrSalt?
    let ad := firstMsgAD uEntry.ikAPk bundle.ikB ephAPk pqRatchetMsg
    let aeadCt := P.aeadEnc deriveMessageKeys ad msgPlain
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
    let (spkHon, opkHon, pqspkHon) :=
      match peerPrincipal? with
      | none => (false, false, false)
      | some (k, _) =>
        (st.spkBundles.any (fun ((u, _), b) => u == k && b.spkPk == bundle.spkB),
         false,
         st.spkBundles.any (fun ((u, _), b) => u == k && b.pqspkPk == bundle.pqspkB))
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
    let base' : AuthState S := { st with
      sessions         := sessEntry :: st.sessions
      usedSendSessions := sid :: st.usedSendSessions
      roCache          := roCache'
      rootRoCache      := rootRoCache' }
    let resp : AuthResponse :=
      if peerPrincipal?.isSome then .sendFreshResp wireMsg
      else .sendUnfreshResp drKey rk1 ck1_1 wireMsg
    return (resp, some base')

theorem finishAuthSimBase_spkBundles (S : Setup) (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uInfo : PrincipalEntry × Option (Nat × PrincipalEntry) × Bytes)
    (ekASk ephASk spqrCoins ss kemCt : Bytes)
    (st : AuthState S) (out : AuthResponse × Option (AuthState S))
    (hout : out ∈ support (finishAuthSimBase S P sid bundle m0 m1 uInfo ekASk ephASk spqrCoins ss
      kemCt st)) :
    ∀ base', out.2 = some base' → base'.spkBundles = st.spkBundles := by
  intro base' hbase
  unfold finishAuthSimBase at hout
  rcases uInfo with ⟨uEntry, peerPrincipal?, msgPlain⟩
  dsimp only at hout
  simp only [MonadAttach.mem_support_bind] at hout
  rcases hout with ⟨⟨drKey, roCache'⟩, _, ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩, _, hout⟩
  dsimp only at hout
  revert hout
  cases P.spqrInitSend drKey.pqrKey spqrCoins
  · intro hout
    simp only [support_pure, Set.mem_singleton_iff] at hout
    subst hout; cases hbase
  · rename_i spqrTriple
    rcases spqrTriple with ⟨_pqrStA, spqrSalt?, pqRatchetMsg⟩
    intro hout
    simp only [support_pure, Set.mem_singleton_iff] at hout
    subst hout
    injection hbase with h; subst h; rfl

theorem finishAuthSimBase_validAuthSim (S : Setup) (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uInfo : PrincipalEntry × Option (Nat × PrincipalEntry) × Bytes)
    (ekASk ephASk spqrCoins ss kemCt : Bytes)
    (st : AuthState S) (hV : ValidAuthSim S P st)
    (out : AuthResponse × Option (AuthState S))
    (hout : out ∈ support (finishAuthSimBase S P sid bundle m0 m1 uInfo ekASk ephASk spqrCoins ss
      kemCt st)) :
    ∀ base', out.2 = some base' → ValidAuthSim S P base' := by
  intro base' hbase
  unfold finishAuthSimBase at hout
  rcases uInfo with ⟨uEntry, peerPrincipal?, msgPlain⟩
  dsimp only at hout
  simp only [MonadAttach.mem_support_bind] at hout
  rcases hout with ⟨⟨drKey, roCache'⟩, _, ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩, _, hout⟩
  dsimp only at hout
  revert hout
  cases P.spqrInitSend drKey.pqrKey spqrCoins
  · intro hout
    simp only [support_pure, Set.mem_singleton_iff] at hout
    subst hout; cases hbase
  · rename_i spqrTriple
    rcases spqrTriple with ⟨_pqrStA, spqrSalt?, pqRatchetMsg⟩
    intro hout
    simp only [support_pure, Set.mem_singleton_iff] at hout
    subst hout
    injection hbase with h; subst h; exact hV

abbrev runAuthShCrSend (_checkG2 : Bool) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) :
    StateT (AuthShCrState S) ProbComp AuthResponse :=
  runShCrInitiate4 P AuthState.principals AuthResponse.noneResp
    (preCheckAuthSim S P sid u bundle m0 m1) sid bundle (finishAuthSimBase S P sid bundle m0 m1)

abbrev runAuthShCrGenSPK (embedTarget : Bool) (S : Setup) (P : Primitives)
    (u : Fin S.N_id) (j : Fin S.N_recv) :
    StateT (AuthShCrState S) ProbComp AuthResponse :=
  runShCrGenSPKGeneric embedTarget P AuthState.principals AuthState.spkBundles
    (fun st bs => { st with spkBundles := bs }) AuthResponse.noneResp AuthResponse.bundleResp u j

@[expose] def pqxdhAuthShCrSimImpl (embedTarget : Bool) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthShCrState S) ProbComp)
  | .genSPK u j => runAuthShCrGenSPK embedTarget S P u j
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure .noneResp
    else runAuthShCrSend embedTarget S P (.sendOPK u i) u bundle m0 m1
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure .noneResp
    else runAuthShCrSend embedTarget S P (.sendNoOPK u i) u bundle m0 m1
  | .recvOPK k j o msg =>
    runShCrAcceptGeneric P AuthState.spkBundles isNoneAuthShCrResp
      (pqxdhAuthSimImpl S P (.recvOPK k j o msg)) k j msg.hdr
  | .recvNoOPK k j l msg =>
    runShCrAcceptGeneric P AuthState.spkBundles isNoneAuthShCrResp
      (pqxdhAuthSimImpl S P (.recvNoOPK k j l msg)) k j msg.hdr
  | q_other => liftAuthShCrBase (pqxdhAuthSimImpl S P q_other)

@[expose] def runAuthShCrSim (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ProbComp (Bool × Bool × AuthShCrState S) := do
  let secb ← $ᵗ Bool
  let initSt : AuthShCrState S := { base := AuthState.empty S secb }
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (AuthShCrState S) ProbComp) + pqxdhAuthShCrSimImpl false S P
  let (b', finalHst) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalHst)

theorem postKem4_validAuthSim_and_recvKemRecs (S : Setup) (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uInfo : PrincipalEntry × Option (Nat × PrincipalEntry) × Bytes)
    (hst : AuthShCrState S) (ss kemCt : Bytes)
    (hV : ValidAuthSim S P hst.base) :
    ∀ y ∈ support (postKem4 sid bundle uInfo (finishAuthSimBase S P sid bundle m0 m1) hst ss kemCt),
      ValidAuthSim S P y.2.base ∧ y.2.recvKemRecs = hst.recvKemRecs := by
  intro y hy
  unfold postKem4 at hy
  simp only [MonadAttach.mem_support_bind, support_map, Set.mem_image] at hy
  rcases hy with ⟨ekASk, _, ephASk, _, spqrCoins, _, out, hout, rfl⟩
  rcases out with ⟨resp, none | base'⟩
  · exact ⟨hV, rfl⟩
  · exact ⟨finishAuthSimBase_validAuthSim S P sid bundle m0 m1 uInfo ekASk ephASk spqrCoins ss kemCt
      hst.base hV (resp, some base') hout base' rfl, rfl⟩

theorem simulateQ_genSpkTargetAuthPrim (S : Setup) (P : Primitives)
    (u : Fin S.N_id) (j : Fin S.N_recv) (hst : AuthShCrState S) :
    simulateQ (primBaseImpl P) ((genSpkTargetAuthPrim S u j).run hst) =
      (genSpkTargetGeneric P AuthState.principals AuthState.spkBundles
        (fun st bs => { st with spkBundles := bs })
        AuthResponse.noneResp AuthResponse.bundleResp u j).run hst := by
  dsimp only [genSpkTargetAuthPrim, genSpkTargetGeneric, StateT.run]
  split_ifs
  · rfl
  · cases hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => rfl
    | some p =>
      rcases p with ⟨_, uEntry⟩
      dsimp only
      simp only [simulateQ_bind, simulateQ_embedUnif, mkSpkBundlePair]
      congr 1

end Proofs.SignalPqxdh.Security
